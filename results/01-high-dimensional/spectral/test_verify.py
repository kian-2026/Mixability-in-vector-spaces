"""Regression tests for the split spectral build. No Lean installation is needed."""
from contextlib import redirect_stdout
from importlib.util import module_from_spec, spec_from_file_location
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import DEFAULT, patch


spec = spec_from_file_location("spectral_verify", Path(__file__).with_name("verify.py"))
verify = module_from_spec(spec)
spec.loader.exec_module(verify)


class SplitBuildTest(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        self.build = root / "build"
        self.args = SimpleNamespace(project=root, build=self.build, source_only=False,
                                    target=verify.SHARP, lean=None, jobs=1, unsplit=False,
                                    fresh=False, plan=False)
        (root / "lean-toolchain").write_text(verify.LEAN)
        (root / "lake-manifest.json").write_text(json.dumps({
            "packages": [{"name": "mathlib", "rev": verify.MATHLIB}]}))
        cache = root / ".lake/packages/mathlib/.lake/build/lib/lean"
        cache.mkdir(parents=True)
        (cache / "Mathlib.olean").touch()
        source = root / "lean_14" / verify.rel(verify.LONG, ".lean")
        source.parent.mkdir(parents=True)
        source.write_text("noncomputable section\ndef K := 1\ntheorem coefficient_finite := by\n"
                          "  interval_cases d <;> norm_num [K]\ntheorem coefficient_tail_cubic := by\n")
        (root / "lean_14" / verify.rel(verify.SHARP, ".lean")).touch()
        graph = {verify.SHARP: [verify.LONG], verify.LONG: [], verify.NEAR: []}
        pins = {"files": {}, "kls500_objects": {}}
        mocks = patch.multiple(verify, SOURCE=root / "lean_14", source_graph=lambda: (graph, pins),
                               find_compiler=lambda _: root / "unused", subprocess=DEFAULT)
        self.process = mocks.start()["subprocess"]
        self.addCleanup(mocks.stop)

    def test_plan_includes_split_and_creates_nothing(self):
        self.args.plan = True
        with redirect_stdout(StringIO()) as output:
            verify.run(self.args)
        self.assertIn("61 modules, 0 exact cached dependency matches", output.getvalue())
        self.assertFalse(self.build.exists())
        self.assertFalse(self.process.mock_calls)

    def test_fresh_empty_directory_reaches_compiler(self):
        self.build.mkdir()
        self.args.fresh = True
        self.process.run.side_effect = RuntimeError("mock compiler reached")
        with redirect_stdout(StringIO()), self.assertRaisesRegex(RuntimeError, "mock compiler reached"):
            verify.run(self.args)
        self.process.run.assert_called_once()
        self.assertEqual(len(list((self.build / "finite").rglob("*.lean"))), 60)

    def test_fresh_rejects_nonempty_before_writing_fragments(self):
        self.build.mkdir()
        sentinel = self.build / "keep"
        sentinel.touch()
        self.args.fresh = True
        with self.assertRaisesRegex(RuntimeError, "--fresh requires an empty build directory"):
            verify.run(self.args)
        self.assertEqual(list(self.build.iterdir()), [sentinel])
        self.assertFalse(self.process.mock_calls)

    def test_plan_rejects_mismatched_existing_fragment(self):
        fragment = self.build / "finite/Fix4.lean"
        fragment.parent.mkdir(parents=True)
        fragment.write_text("stale")
        self.args.plan = True
        with self.assertRaisesRegex(RuntimeError, "Unexpected profile fragment Fix4"):
            verify.run(self.args)
        self.assertEqual(list(fragment.parent.iterdir()), [fragment])
        self.assertEqual(fragment.read_text(), "stale")
        self.assertFalse(self.process.mock_calls)


if __name__ == "__main__":
    unittest.main()
