"""Exact source pairs for replaying the public studies before the docs split.

Live checks always use the new freeze. Only historical receipt comparison
uses these pairs. A third revision must never inherit either identity.
"""
from tests.p7.evidence import compare, require

PREVIOUS = "5646235970dc27bb77f21eccef8b205180aef7436cd5c9059061a76252bb350d"
CURRENT = "8637c359ad46743e0a0da7148418774ce7a19bfc457ef2c113abd9b1ff5ea8c3"
PAIRS = {
    "checks/requirements.lock.json": (
        "672bb19c082b14878cec1084ea928611d0113e54447caa3cc083ce3b02500925",
        "f7ffede35249040567a70db5ef6332576b1904c579eb4944c0de92d8c946fc21",
    ),
    "tests/p7/unweighted.py": (
        "bd0b5f18e0bc4422ffb2cc555fc5c5da79f2c7b74088e2afb58006f32dac45a6",
        "21e2fe26955fee47d9a1324561d8c7767e2ddf200393499463d2563f8c1ea95b",
    ),
    "tests/p7/jobs.py": (
        "ca57b34557d50ea8b483bf8b62ea3ef1a3ed98266f0b14ecd2f3ee7b58ffe853",
        "edc87d20810ced9864b489fb20be1e4384eea382d08b67e14b8a3226c339be6f",
    ),
    "tests/p7/dispatch_search.py": (
        "6b6c0ba5029d1f361b977229f532f5de4cbe0d7b44f581dcf2df1cba293cfc81",
        "fa0102bd8ac57b97c1af8ed8f7cf90b11daa4e660b396eac736014b15ea34713",
    ),
    "tests/p7/jsp_replay.py": (
        "6789d00b0c96914d3bcacac57149eabe0096cea0aeba4356cf58e93657913b70",
        "965d6a6da2f8d5a33233b5410ef914a1d8ed34c988a90da4a455f196783c028e",
    ),
    "tests/p7/jsp_holdout.py": (
        "ffc965ca55a7ef47242d3951ad6bbbd6b698f16cc996dad0d641d607c312606c",
        "12c358a246dad61aa951a29a2948e9d10fbe0a24d6079860a11d4c173fa82706",
    ),
    "tests/p7/facility_pair.py": (
        "a439b062f5e1343c2a03dc3062fd563c056ffe65e8f8ae44cada4f52d2065781",
        "99ff30d17c3ac3ffbf7af33b0d0ed6e9754960e3f31d829b011b68aea1b5e35f",
    ),
    "tests/p7/facility_holdout.py": (
        "776ed98b48a6d9b0f02234691a0654201d6644d245386c4c7b3c88eb6839d160",
        "358e1bb35c338b94c890ce14561cc3f0acf11ec8ad9b29fad50f859e5adf1b1d",
    ),
}


def _previous(name, digest):
    if name not in PAIRS:
        return digest
    old, new = PAIRS[name]
    require(digest == new, "/source/"+name, "unreviewed source change")
    return old


def predecessor(files):
    """Rebuild the inventory to check against the original 401-file digest."""
    return {name: _previous(name, digest) for name, digest in files.items()}


def check_extension(current, name, recorded, baseline, path):
    entry = current["additions"].get(name)
    if baseline == PREVIOUS and current["baseline"] == CURRENT and entry is not None:
        entry = dict(entry, digest=_previous(name, entry["digest"]))
    compare(entry, recorded, path+name)


def replay_scope(live, saved):
    """Retain the recorded identity only for an exact match to the old protocol."""
    if type(saved) is dict and saved.get("baseline") == PREVIOUS and live["baseline"] == CURRENT:
        sources = {name: _previous(name if "/" in name else "tests/p7/"+name, value)
                   for name, value in live["sources"].items()}
        live = dict(live, baseline=PREVIOUS, sources=sources)
    compare(saved, live, "/scope")
    return live
