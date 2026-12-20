"""UflLib simple format. Use unit shipments to preserve one assignment per city."""
from dataclasses import dataclass
from hashlib import sha256
from pathlib import PurePosixPath
import re
import tarfile

from tests.p7.evidence import require


@dataclass(frozen=True)
class Uncapacitated:
    fixed: tuple
    costs: tuple

    @property
    def shape(self):
        return len(self.fixed),len(self.costs[0])

    def numeric(self):
        m,n = self.shape
        values = [m,n]
        for fee in self.fixed:
            values.extend((n,fee))
        for j in range(n):
            values.extend((1,*(row[j] for row in self.costs)))
        return (" ".join(map(str,values))+"\n").encode("ascii")

    def value(self, decision):
        """Check UFL semantics in source orientation, without calling the CAP evaluator."""
        m,n = self.shape
        require(type(decision) is dict and set(decision)=={"active","ship"},
                "/point","expected opening and assignment decisions")
        opened,ship = decision["active"],decision["ship"]
        require(type(opened) is list and len(opened)==m and type(ship) is list and len(ship)==m*n and
                all(type(x) is int and x in (0,1) for x in opened+ship),"/point","binary assignment")
        total = sum(f for f,o in zip(self.fixed,opened) if o)
        for j in range(n):
            chosen = [i for i in range(m) if ship[j*m+i]]
            require(len(chosen)==1 and opened[chosen[0]],f"/city/{j}","must use exactly one open facility")
            total += self.costs[chosen[0]][j]
        return total


def parse_simple(raw):
    require(0 < len(raw) <= 4*1024*1024,"/input","unsupported size")
    lines = raw.decode("ascii").strip().splitlines()
    require(len(lines)>=3 and re.fullmatch(r"FILE:\s*\S.*",lines[0].strip()),"/header","expected FILE name")

    def fields(line,count):
        data = line.split()
        require(len(data)==count and all(re.fullmatch(r"[0-9]{1,12}",t) for t in data),
                "/fields","wrong number of nonnegative integer fields")
        return tuple(map(int,data))

    m,n,zero = fields(lines[1],3)
    require(0<m<=128 and 0<n<=2048 and m*n<=65536 and zero==0 and len(lines)==m+2,
            "/dimensions","unsupported simple-format dimensions or trailing records")
    fixed, costs = [],[]
    for i,line in enumerate(lines[2:],1):
        row = fields(line,n+2)
        require(row[0]==i,f"/site/{i}","expected consecutive one-based sites")
        fixed.append(row[1])
        costs.append(row[2:])
    return Uncapacitated(tuple(fixed),tuple(costs))


def read_member(folder,item):
    """Read one pinned regular member. Never unpack names or follow links."""
    name = item["archive"]
    require(name in ("BildeKrarup.tgz","CLSA.tgz","CLSB.tgz","CLSC.tgz"),"/archive","unknown group")
    file = folder/name
    require(file.stat().st_size<=4*1024*1024 and sha256(file.read_bytes()).hexdigest()==item["archive_sha256"],
            "/archive","unexpected archive bytes")
    path = PurePosixPath(item["member"])
    require(not path.is_absolute() and ".." not in path.parts and "\\" not in item["member"],
            "/member","invalid path")
    with tarfile.open(file,mode="r:gz") as archive:
        matches = [entry for entry in archive if entry.name==item["member"]]
        require(len(matches)==1 and matches[0].isfile() and 0<matches[0].size<=4*1024*1024,
                "/member","expected one regular data member")
        with archive.extractfile(matches[0]) as handle:
            raw = handle.read()
    require(sha256(raw).hexdigest()==item["sha256"],"/member","input digest changed")
    return parse_simple(raw)
