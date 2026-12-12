"""Repeat the calculations from sources, leaving the recorded logs untouched."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
    raise SystemExit("Enable Python assertions")
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"

def run(*args, **kw):
    subprocess.run(args, check=True, stderr=subprocess.STDOUT, **kw)

def tests():
    for name in ["frey_mazur/review/adversarial.py", "frey_mazur/review/collision_example.py",
                 "frey_mazur/formal/exact_tests.py", "decision/example.py",
                 "decision/diagrams.py",
                 "kisin/casimir.py", "kisin/powers.py", "kisin/orbit.py",
                 "uniformity/check.py", "uniformity/rows.py", "interpolation/example.py"]:
        print(name, flush=True)
        run(sys.executable,"-B",name)
    print("All eleven calculations passed.")

def lean(which):
    os.environ.setdefault("LEAN_NUM_THREADS","2")
    with TemporaryDirectory() as td:
        out=Path(td)
        paths=[s for s in os.environ["LEAN_PATH"].split(os.pathsep) if s
               and Path(s).resolve()!=(ROOT/".lake/build/lib/lean").resolve()]
        os.environ["LEAN_PATH"]=os.pathsep.join([td]+paths)
        run("lean","--version")
        if which=="coleman":
            source=out/"ColemanVerification.lean"
            run(sys.executable,"-B","frey_mazur/formal/combine.py",str(source))
            run("lean","-R",td,"-o",str(source.with_suffix(".olean")),str(source))
            run("leanchecker","-v",source.stem)
            print("Kernel replay passed for",source.stem)
            return
        if which=="companions":
            names = ["descent.Rigidity","decision.Stop","decision.PeriodIdeal","decision.Elimination",
                     "decision.Constants","decision.Diagrams",
                     "kisin.Specialization","kisin.Contraction","kisin.Filtered",
                     "kisin.Weights","kisin.Cycle","kisin.Surface","kisin.Symmetric","kisin.Cube",
                     "interpolation.Projection", "interpolation.Span",
                     "kisin.Orbit", "kisin.Progression",
                     "uniformity.Certificate", "uniformity.Cut"]
        else:
            recipe=Path("frey_mazur/formal/replay.sh").read_text()
            order=next(x.split()[3:] for x in recipe.splitlines() if x.startswith("for mod in "))
            names=["frey_mazur."+name for name in order]
            assert {Path(*m.split(".")).with_suffix(".lean") for m in names} == set(Path("frey_mazur").rglob("*.lean"))
        for name in names:
            p=Path(*name.split(".")).with_suffix(".lean")
            target=out/p.with_suffix(".olean")
            target.parent.mkdir(parents=True,exist_ok=True)
            print("Checking",p,flush=True)
            run("lean","-j","2","-o",str(target),str(p))
            run("leanchecker","-v",name)
            print("Kernel replay passed for",name,flush=True)

def papers():
    for name in ["coleman","periods","surfaces","uniformity"]:
        p=Path("..")/name/(name+".tex")
        with TemporaryDirectory() as td:
            r=subprocess.check_output(["tectonic","-o",td,str(p)],stderr=subprocess.STDOUT,text=True)
            assert not re.search(r"^(warning|error):",r,re.M),r
            def layout(q):
                return subprocess.check_output(["pdftotext","-layout",str(q),"-"],text=True)
            s=layout(p.with_suffix(".pdf"))
            assert s==layout((Path(td)/p.name).with_suffix(".pdf")),p
            assert "??" not in s and "\ufffd" not in s and "\f" in s
            assert not re.search(r"\[[^\[\]]{0,120}\?",s),(name,"unresolved PDF citation")
            print(name,s.count("\f"),"pages, extracted layout text matches",flush=True)

if __name__=="__main__":
    if sys.argv[1:]==["tests"]:tests()
    elif sys.argv[1:]==["papers"]:papers()
    elif sys.argv[1:] in [["coleman"],["companions"],["modules"]]:lean(sys.argv[1])
    else:raise SystemExit("Usage: python3 run.py tests|papers|coleman|companions|modules")
