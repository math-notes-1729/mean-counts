"""Check the release manifest, manuscript cross-references and finite computations."""
import argparse
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CHECKS = ("check_rows","check_energy","check_joint","check_marks","check_first_bridge",
          "check_local","integrate","layers","constant_exact","check_layers")

def require(b,msg):
    if not b:
        raise SystemExit(msg)

def manifest():
    seen = set()
    for line in (ROOT/"SHA256SUMS").read_text(encoding="utf8").splitlines():
        sig, name = line.split("  ",1)
        path = ROOT/name
        require(re.fullmatch("[a-zA-Z0-9_./-]+",name) and not PurePosixPath(name).is_absolute()
                and ".." not in PurePosixPath(name).parts and path.resolve().is_relative_to(ROOT)
                and name not in seen and path.is_file(), "Unexpected path: "+name)
        require(sha256(path.read_bytes()).hexdigest()==sig,"Digest mismatch: "+name)
        seen.add(name)
    required = {"CITATION.bib","citation.ris","citation.csl.json","verify.py","averages.tex","output/pdf/averages.pdf","README.md",
                "PROOF_GUIDE.md","SOURCES.md","checks/constant_exact.txt",
                "checks/first_bridge_expected.txt","CHECKS.txt","SEMANTICS.md","REVIEW.md",
                "lean-toolchain","formal/check.py","formal/CHECK.txt","formal/SOURCE.sha256"}
    required.update("checks/"+n+".py" for n in CHECKS)
    require(required<=seen, "Missing manifest entry")
    sources = (ROOT/"formal/SOURCE.sha256").read_text(encoding="utf8").splitlines()
    require(len(sources)==330 and len(set(sources))==330, "Incomplete source inventory")
    for entry in sources:
        sig, name = entry.split("  ", 1)
        require("formal/"+name in seen and sha256((ROOT/"formal"/name).read_bytes()).hexdigest()==sig,
                "Unverified formal file: "+name)
    print("PASS SHA-256 verification for",len(seen),"files",flush=True)

def manuscript():
    tex = (ROOT/"averages.tex").read_text(encoding="utf8")
    labels = re.findall(r"\\label\{([^}]+)\}",tex)
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}",tex)
    citations = re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}",tex)
    bibliography = re.findall(r"\\bibitem\{([^}]+)\}",tex)
    require(len(labels)==len(set(labels)) and set(refs)<=set(labels),"Unresolved reference")
    require(len(set(bibliography))==len(bibliography) and set(citations)==set(bibliography),
            "Bibliography mismatch")
    print("PASS manuscript labels, references, citations and sources:",
          len(labels),len(refs),len(citations),len(bibliography))

def run_checks():
    for name in CHECKS:
        path = ROOT/"checks"/(name+".py")
        out = subprocess.run([sys.executable,"-B","-S","-X","utf8",path.name],cwd=path.parent,
                             stdout=subprocess.PIPE,encoding="utf8",check=True).stdout
        if name in ("constant_exact","check_first_bridge"):
            f = "constant_exact.txt" if name=="constant_exact" else "first_bridge_expected.txt"
            require(out.splitlines()==(path.parent/f).read_text(encoding="utf8").splitlines(),
                    "Unexpected output in "+name)
        if name=="layers":
            require("I prime log coefficients" in out and "II prime log coefficients" in out,
                    "Missing slice evaluation")
        if name=="integrate":
            require("full ordered m=4 all [3.976483100343, 3.976483100344]" in out,
                    "Unexpected enclosure")
        if name=="check_layers":
            require(out.strip().endswith("PASS"),"Missing geometry check")
        print("PASS",path.relative_to(ROOT).as_posix())
        print(out.strip(),flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest-only",action="store_true")
    args=parser.parse_args()
    require(sys.version_info >= (3,10) and __debug__,"Use Python 3.10+ with assertions")
    manifest()
    manuscript()
    if not args.manifest_only:
        run_checks()
        print("PASS finite checks. Analytic estimates still require mathematical proof.")
