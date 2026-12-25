"""Recompute a development sample from structural fields only, before reading any MPS."""
from hashlib import sha256
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "examples/p7/miplib"
INDEX = "https://miplib.zib.de/"
LIST_HASH = "0ee9758dba64bb1689cc121c794ee547992a046bcabe1cce9ea79158375dabd5"
FIELDS = ("name", "variables", "binaries", "integers", "continuous", "constraints", "nonzeros")
GROUPS = ("binary", "integer_with_nonbinary", "with_continuous")


class Table(HTMLParser):
    def __init__(self):
        super().__init__()
        self.rows = []
        self.cell = None

    def handle_starttag(self, tag, attrs):
        if tag == "tr":
            self.row = []
        if tag in ("th", "td"):
            self.cell = []

    def handle_data(self, data):
        if self.cell is not None:
            self.cell.append(data)

    def handle_endtag(self, tag):
        if tag in ("th", "td"):
            self.row.append("".join(self.cell).strip())
            self.cell = None
        if tag == "tr" and self.row:
            self.rows.append(self.row)


def read_index(directory):
    listing = (directory / "benchmark-v2.test").read_bytes()
    if sha256(listing).hexdigest() != LIST_HASH:
        raise ValueError("benchmark-v2.test version")
    files = listing.decode("ascii").splitlines()
    table = Table()
    table.feed((directory / "tag.html").read_text(encoding="utf8"))
    table.close()
    header = ["Instance", "Status", "Variables", "Binaries", "Integers", "Continuous",
              "Constraints", "Nonz."]
    if not table.rows or table.rows[0][:8] != header:
        raise ValueError("metadata schema")
    rows = []
    for cells in table.rows[1:]:
        if len(cells) < 8 or not re.fullmatch("[A-Za-z0-9_.+-]+", cells[0]):
            raise ValueError("instance metadata")
        n, b, i, c, m, nz = map(int, cells[2:8])
        if min(b, i, c, nz) < 0 or min(n, m) <= 0 or n != b + i + c:
            raise ValueError("inconsistent dimensions")
        rows.append((cells[0], n, b, i, c, m, nz))
    if len(set(files)) != 240 or sorted(files) != sorted(row[0]+".mps.gz" for row in rows):
        raise ValueError("benchmark membership")
    return sorted(rows)


def select(directory):
    rows = read_index(directory)
    groups = {group: [] for group in GROUPS}
    for row in rows:
        name, n, b, i, c, m, nz = row
        groups[GROUPS[2 if c else int(i > 0)]].append(row)
    strata = {}
    for group, members in groups.items():
        ranked = sorted(members, key=lambda r: (r[1], r[5], r[0]))
        strata[group] = dict(total=len(members),
                             within_dimensions=sum(r[1] <= 64 and r[5] <= 64 for r in ranked),
                             sample=[dict(zip(FIELDS, row)) for row in ranked[:2]])
    return dict(schema="orproof.dev.miplib.selection.v1", release="MIPLIB 2017 Benchmark v2",
                listing=INDEX+"downloads/benchmark-v2.test", listing_sha256=LIST_HASH,
                metadata=INDEX+"tag_benchmark.html", fields=list(FIELDS),
                metadata_sha256=sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest(),
                access="Public download for local evaluation. Redistribution rights not assumed. No models bundled.",
                selection="First two by variables, constraints, ASCII name in each stratum. No replacements.",
                scope="Development only. No unseen evaluation. Dimension checks alone do not imply support.",
                total=len(rows), over_columns=sum(r[1] > 64 for r in rows),
                over_rows=sum(r[5] > 64 for r in rows), strata=strata)


def main():
    print(json.dumps(select(Path(sys.argv[1])), indent=2))


if __name__ == "__main__":
    raise SystemExit(main())
