#!/usr/bin/env python3
"""check_sources.py [--tree FILE]

Has an open question of this goal been answered somewhere else? The problems `low_<n>_<r>` of level open say that
no circuit of s gates computes "the number of true inputs is r modulo 3" on n inputs, where s + 1 is the size of the
smallest circuit known: Knuth's conjecture for that case. A circuit of s gates or fewer would refute it. The known
circuits are kept in the repository of Kulikov, Pechenev and Slezkin as files named `mod3_<n>_<r>_size<gates>.ckt`.
This script lists that repository's files again and compares.

It prints one line for each open case. It exits 0 when the repository holds no circuit as small as a problem says
is impossible; 1 when it does (the conjecture has then been refuted there for that case, and the maintainer has to
say so); and 2 when the list could not be read or understood, which is not a clean bill. It also prints the commit
the repository's head is at. A proof of a lower bound in a paper is not a file of that repository; this check
cannot see one. With --tree it reads a saved copy of the list (the JSON that GitHub's API gives for a tree), which
is how it is tested. Standard library only."""
import glob, json, os, re, sys, urllib.request

REPO = "alexanderskulikov/circuit_improvement"
TREE = "https://api.github.com/repos/%s/git/trees/HEAD?recursive=1" % REPO
HERE = os.path.dirname(os.path.abspath(__file__))
def fetch(url):
    headers = {"User-Agent": "generic-client", "Accept": "application/vnd.github+json"}
    if os.environ.get("GITHUB_TOKEN"): headers["Authorization"] = "Bearer " + os.environ["GITHUB_TOKEN"]
    with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=60) as r:
        return r.read().decode("utf-8")


def main():
    asks = {}
    stm = open(os.path.join(HERE, "..", "Mod3", "Statements.lean"), encoding="utf-8").read()
    for path in sorted(glob.glob(os.path.join(HERE, "..", "proving-ground", "problems", "low_*.toml"))):
        text = open(path, encoding="utf-8").read()
        if not re.search(r'^level = "open"$', text, flags=re.M): continue
        pid = os.path.basename(path)[:-5]
        m = re.search(r"abbrev Mod3\.%s\.Statement : Prop :=\s*\n\s*¬ HasSize (\d+) \(mod3 (\d+)\) (\d+)" % re.escape(pid), stm)
        if not m:
            print("the statement of %s is not in the form this expects" % pid); return 2
        asks["mod3_%s_%s" % (m.group(1), m.group(2))] = int(m.group(3))
    if not asks:
        # Since 2026-12-29 no problem of this goal has the level open (a preprint claims the last ones): there is nothing to compare.
        print("no problem of this goal is labelled open: nothing to compare"); return 0
    try:
        i = sys.argv.index("--tree") if "--tree" in sys.argv else None
        tree = json.loads(open(sys.argv[i + 1], encoding="utf-8").read() if i else fetch(TREE))
    except Exception as e:
        print("the list could not be read: %s" % e); return 2
    sizes = {}
    for e in tree.get("tree", []):
        m = re.fullmatch(r"(?:.*/)?([A-Za-z0-9_]+?)_size(\d+)\.ckt", e.get("path", ""))
        if m: sizes.setdefault(m.group(1), []).append(int(m.group(2)))
    if tree.get("truncated") or len(sizes) < 30:
        print("the list was read but not understood: %d functions, truncated %s" % (len(sizes), tree.get("truncated"))); return 2
    print("the repository's head is at %s" % str(tree.get("sha"))[:8])
    moved = 0
    for fn, s in sorted(asks.items()):
        have = sorted(sizes.get(fn, []))
        state = "as stated"
        if have and have[0] <= s: state = "MOVED"; moved += 1
        elif not have: state = "no file there"
        print("%s: this goal says no circuit of %d gates exists, the repository's smallest has %s: %s" % (fn, s, have[0] if have else "none", state))
    print("%d of %d records moved" % (moved, len(asks)))
    return 1 if moved else 0


if __name__ == "__main__":
    sys.exit(main())
