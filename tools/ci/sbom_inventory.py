# SPDX-License-Identifier: Apache-2.0
"""Version- and location-aware Syft inventory comparison, not a scan verdict."""
import argparse
from collections import Counter
import json
from pathlib import Path

MAX_BYTES = 64 * 1024 * 1024


def unique(pairs):
    value = {}
    for key, item in pairs:
        if key in value:
            raise ValueError("duplicate JSON key")
        value[key] = item
    return value


def inventory(path):
    with Path(path).open("rb") as stream:
        raw = stream.read(MAX_BYTES + 1)
    if not 0 < len(raw) <= MAX_BYTES:
        raise ValueError("invalid SBOM size")
    data = json.loads(raw, object_pairs_hook=unique)
    if type(data) is not dict or type(data.get("artifacts")) is not list or not data["artifacts"]:
        raise ValueError("missing or empty SBOM inventory")
    result = Counter()
    for row in data["artifacts"]:
        if type(row) is not dict:
            raise ValueError("invalid package record")
        fields = tuple(row.get(key) for key in ("type", "name", "version"))
        if not all(type(value) is str and value for value in fields):
            raise ValueError("invalid package identity")
        locations = row.get("locations")
        if type(locations) is not list or any(type(x) is not dict or type(x.get("path")) is not str or not x["path"] for x in locations):
            raise ValueError("invalid package locations")
        # Locations preserve manifest attribution; preserve package multiplicity.
        result[fields + (tuple(sorted({x["path"] for x in locations})),)] += 1
    return result


def compare(before, after):
    def rows(counter):
        return [{"type": key[0], "name": key[1], "version": key[2],
                 "locations": list(key[3]), "count": count}
                for key, count in sorted(counter.items())]
    return {"baseline_count": sum(before.values()), "current_count": sum(after.values()),
            "added": rows(after - before), "removed": rows(before - after)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline")
    parser.add_argument("current")
    args = parser.parse_args()
    print(json.dumps(compare(inventory(args.baseline), inventory(args.current)), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
