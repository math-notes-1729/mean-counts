"""Shared definition of the semantic probes for both verification modes."""
import re

from schedule_build import build
import block_oracle, factor_oracle, critical_oracle, matrix_oracle
import window_oracle, cut_oracle, prime_oracle, cube_oracle, limits_oracle, oracle
import band_oracle, saving_oracle

SUITES = {
    "Semantics": (oracle.semantics_source, oracle.semantics),
    "Integral": (oracle.integral_source, oracle.integral_checks),
    "Block": (block_oracle.source, block_oracle.check),
    "Window": (window_oracle.source, window_oracle.check),
    "Cut": (cut_oracle.source, cut_oracle.check),
    "Factor": (factor_oracle.source, factor_oracle.check),
    "Critical": (critical_oracle.source, critical_oracle.check),
    "Matrix": (matrix_oracle.source, matrix_oracle.check),
    "Prime": (prime_oracle.source, prime_oracle.check),
    "Cube": (cube_oracle.source, cube_oracle.check),
    "Limits": (limits_oracle.source, limits_oracle.check),
    "Bands": (band_oracle.source, band_oracle.check),
    "Saving": (saving_oracle.source, saving_oracle.check),
}


def probes(names):
    return {key: SUITES[key][0]() for key in names}


def roots(tests):
    modules = set()
    for key, src in tests.items():
        imports = [line.strip() for line in src.splitlines() if line.lstrip().startswith("import ")]
        if not imports or not all(re.fullmatch(r"import +[a-zA-Z]\w*", s) for s in imports):
            raise ValueError(f"check generated imports in {key}")
        modules.update(s.split()[1] for s in imports)
    return sorted(modules)


def test_all(folder, run, jobs, tests):
    def execute(name):
        path = folder / ("Test" + name + ".lean")
        path.write_text(tests[name], encoding="utf8")
        return SUITES[name][1](run("-DwarningAsError=true", path.name))

    _, results = build({name: set() for name in tests}, jobs, execute)
    for name in tests:
        print(results[name], flush=True)
