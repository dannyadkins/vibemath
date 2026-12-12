"""Verify the distribution and its recorded evidence, offline, with the standard library."""
from hashlib import sha256
from pathlib import Path
import argparse
import os
import re

if not __debug__:
    raise SystemExit("Assertions must be enabled")
root = Path(__file__).resolve().parents[1]
os.chdir(root)
here = Path("verification")
logs = here/"records"
formal = here/"frey_mazur"
manifest = Path("SHA256SUMS")
names = ("coleman","periods","surfaces","uniformity")
ignored = {".git",".lake","__pycache__",".DS_Store",".venv"}

def files():
    out={}
    for base,dirs,fs in os.walk("."):
        dirs[:] = [d for d in dirs if d not in ignored]
        for name in fs:
            p=Path(base)/name
            if name in ignored or p==manifest:continue
            assert not p.is_symlink(),p
            out[p.as_posix()]=sha256(p.read_bytes()).hexdigest()
    return out

def check_manifest():
    rows=manifest.read_text().splitlines()
    expected={f:h for h,f in [r.split("  ",1) for r in rows]}
    assert len(expected)==len(rows)
    actual=files()
    diff=[p for p in set(actual)|set(expected) if actual.get(p)!=expected.get(p)]
    if diff: raise ValueError("Changed inventory: "+repr(sorted(diff)))
    print(len(expected),"files match SHA-256.")

def reports(s):
    assert not re.search(r"warning:|error:|sorryAx|failed to|panicked|uncaught exception",s,re.I)
    assert "version 4.36.0," in s
    pairs=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M)
    for name,deps in pairs:
        assert not set(deps.split(", "))-{"","propext","Quot.sound","Classical.choice"},name
    return pairs

def proof_checks():
    main=sorted(formal.rglob("*.lean"))
    extras=sorted(p for name in ("descent","decision","kisin","interpolation","uniformity") for p in (here/name).glob("*.lean"))
    assert len(main)==169 and len(extras)==20
    submitted={Path(p) for p in files() if p.endswith(".lean")}
    assert submitted==set(main+extras),submitted.symmetric_difference(main+extras)
    for p in main+extras:
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b",p.read_text()),p
    combined=(logs/"coleman.txt").read_text()
    a=reports(combined)
    assert len(a)==874==sum(len(re.findall(r"^#print axioms ",p.read_text(),re.M)) for p in main)
    assert "Combined 169 sources" in combined
    assert combined.endswith("replaying ColemanVerification\nKernel replay passed for ColemanVerification\n")
    for key in ["Coleman.Siegel.coleman","Coleman.Siegel.tate","Coleman.Charts.FixedCount.ofCount",
                "Coleman.Siegel.colemanOfCount","Coleman.Siegel.tateOfCount",
                "Coleman.Criterion.coleman","Coleman.Criterion.tate",
                "Coleman.Chow.dimension","Coleman.Chow.algebraic",
                "Coleman.Chow.coleman","Coleman.Chow.tate",
                "Coleman.Identities.Data.natural","Coleman.Identities.Data.data",
                "Coleman.Automorphy.forms","Coleman.Cubical.realize",
                "Coleman.Identities.coleman","Coleman.Identities.tate"]:
        assert key in dict(a)
    sides=(logs/"companions.txt").read_text()
    b=reports(sides)
    assert len(b)==82==sum(len(re.findall(r"^#print axioms ",p.read_text(),re.M)) for p in extras)
    def modules(body,paths):
        for p in paths:
            key=".".join(p.relative_to(here).with_suffix("").parts)
            assert "replaying "+key+"\nKernel replay passed for "+key+"\n" in body,p
    modules(sides,extras)
    assert sides.count("Kernel replay passed for ")==len(extras)
    for key in ("PolarizationDescent.fixesHom","PeriodDecision.first_correct",
                "PeriodDecision.first_independent","PeriodDecision.constants",
                "PeriodDecision.Diagrams.fieldCriterion","Interpolation.interpolate",
                "GaloisSpan.index_bound",
                "IntegralFrobenius.Filtered.excludeFiltered","IntegralFrobenius.Surface.exclusion",
                "IntegralFrobenius.Symmetric.positiveSolution","IntegralFrobenius.Symmetric.traceObstruction",
                "IntegralFrobenius.Cube.exclusion","LocalWeights.project","LocalWeights.transfer",
                "LocalWeights.permute","LocalWeights.progression","LocalWeights.pairs",
                "EffectiveUniformity.descendCut","EffectiveUniformity.certificate",
                "EffectiveUniformity.excludes","EffectiveUniformity.finiteStage"):
        assert key in dict(b),key
    modular=logs/"modular.txt"
    if modular.exists():
        s=modular.read_text()
        modules(s,main)
        assert s.count("Kernel replay passed for ")==len(main)
        assert sorted(a)==sorted(reports(s))
        print("The separate 169-module replay agrees with the combined proof.")
    print("Recorded Lean checks cover 169 Coleman sources and twenty companion modules.")
    print(len(a)+len(b),"dependency reports use only the standard axiom allowlist.")

def references(src, name):
    """Check citation keys in the source, including multiline optional notes."""
    cited={x.strip() for group in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}",src)
           for x in group.split(",")}
    entries=re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}",src)
    assert len(entries)==len(set(entries)),(name,"duplicate bibliography key")
    assert cited<=set(entries),(name,"missing bibliography keys",sorted(cited-set(entries)))
    labels=re.findall(r"\\label\{([^}]+)\}",src)
    assert len(labels)==len(set(labels)),(name,"duplicate label")
    refs=set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}",src))
    assert refs<=set(labels),(name,"missing labels",sorted(refs-set(labels)))
    return len(cited)

def documents():
    keys=0
    text=(logs/"papers.txt").read_text()
    for n,k in zip(names,(11,13,19,8)):
        t=Path(n)/(n+".tex")
        assert t.with_suffix(".pdf").read_bytes().startswith(b"%PDF-")
        src=t.read_text()
        keys += references(src,n)
        assert f"{n} {k} pages, extracted layout text matches" in text
    tests=(logs/"tests.txt").read_text()
    assert tests.endswith("All eleven calculations passed.\n")
    assert "All 3650 proper nonzero subspaces fail in dimension 4 over F_7." in tests
    assert "All 8 lines pass in dimension 2 over F_7." in tests
    assert "The joint order is 144, of index 12." in tests
    assert "Tensor and shifted cone signs agree on 46422 differential terms." in tests
    assert "Checked 11538 symmetric cubes modulo 4, 5, 8 and 9" in tests
    assert "The largest projector denominator is attained in 36 interpolation examples." in tests
    assert "Descended 2384 separating equations from Q(sqrt(2))." in tests
    assert "Checked 1275 evaluation ranks on the conic" in tests
    assert "degree 6 equations 8 Vandermonde terms 5040 certificate and 9 negative controls passed" in tests
    count=0
    for file in [Path("README.md"),Path("CHECKS.md"),here/"README.md",here/"GEOMETRY.md",formal/"formal/SCOPE.md"]:
        for target in re.findall(r"\]\(([^()\n]+)\)",file.read_text()):
            if target.startswith(("https:","http:","#")):continue
            path,_,anchor=target.partition("#")
            fp=file.parent/path
            assert fp.exists(),(file,target)
            if anchor.startswith("L"):
                assert max(map(int,re.findall(r"\d+",anchor)))<=len(fp.read_text().splitlines()),target
            count+=1
    print(keys,"citation keys matched in the three manuscripts and supplement.")
    print(count,"local links resolve. Four paper records and eleven finite calculations present.")

def original(p):
    data=p.read_bytes()
    assert sha256(data).hexdigest()=="67d4daeeba9253703487c9841615dcdecb04a47f4baf911fb9728593e371ede4"
    before=data.decode()
    after=(formal/"PointInput.lean").read_text()
    start="set_option autoImplicit false"
    skip="theorem statement : Statement := sorry\n"
    assert before.count(skip)==1 and before[before.index(start):].replace(skip,"")==after[after.index(start):]
    print("Original counting definitions match after removing the unproved final assertion.")

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--original",type=Path,help="absolute path to the statement file")
    args=ap.parse_args()
    check_manifest()
    proof_checks()
    documents()
    if args.original: original(args.original)
