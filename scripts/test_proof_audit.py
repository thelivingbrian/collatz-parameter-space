"""Exercise the default Lake target on a disposable project with no Atlas changes."""
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def check(root, expected_error=None):
    run = subprocess.run(["lake", "build"], cwd=root, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, timeout=120)
    if expected_error is None:
        if run.returncode or "Checked axiom dependencies in 3 modules" not in run.stdout:
            raise AssertionError(run.stdout)
    elif not run.returncode or expected_error not in run.stdout:
        raise AssertionError(f"Expected failure containing {expected_error!r}\n{run.stdout}")


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "scripts").mkdir()
        for path in ["lean-toolchain", "lakefile.lean", "scripts/CheckAxioms.lean"]:
            shutil.copyfile(ROOT / path, root / path)
        (root / "CollatzParameterSpace.lean").write_text("import Lean\n")
        atlas = root / "Atlas.lean"
        atlas.write_text("import CollatzParameterSpace\n")
        # No shared import list mentions this file.
        proof = root / "CollatzParameterSpace" / "New.lean"
        proof.parent.mkdir()
        for source, error in [
            ("theorem ok : True := by trivial", None),
            ("theorem bad : False := by sorry", "declaration uses 'sorry'"),
            ("set_option warningAsError false in\nprivate theorem bad : False := by admit",
             "forbidden axiom sorryAx"),
            ("axiom unproved : False", "forbidden axiom unproved"),
            ("theorem compiled : 2 + 2 = 4 := by native_decide", "forbidden axiom Lean.ofReduceBool"),
            ("theorem ok : 2 + 2 = 4 := by decide", None),
        ]:
            proof.write_text(f"import Lean\n{source}\n")
            check(root, error)
        atlas.write_text("import CollatzParameterSpace\naxiom bogus : False\n")
        check(root, "forbidden axiom bogus")
    print("Proof audit controls passed.")


if __name__ == "__main__":
    main()
