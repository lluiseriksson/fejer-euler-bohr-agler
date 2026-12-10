import ast
import pathlib
import verify_m17_zero_float as v


FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "decimal", "mpmath"}
FORBIDDEN_CALLS = {"float", "complex"}


def audit_zero_float(path):
    src = pathlib.Path(path).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_lits = 0
    bad_calls = 0
    bad_imports = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in FORBIDDEN_CALLS:
                bad_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    bad_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                bad_imports.append(node.module)
    return (float_lits, bad_calls, bad_imports)


def test_ast_zero_float():
    res = audit_zero_float(v.__file__)
    assert res == (0, 0, []), f"AST_AUDIT failed: {res}"


def test_theorem1():
    r = v.verify_theorem1_fejer_euler_and_landau()
    assert r["G2"] == "89/64"
    assert r["G_at_cross_lt_3"] and r["G_at_cross_plus_1_gt_3"]


def test_theorem2():
    r = v.verify_theorem2_torus_and_hardy()
    assert r["L_3_4000_gt_169_100"]


def test_theorem3():
    r = v.verify_theorem3_bandlimited_and_besov()
    assert r["C_besov_hi_lt_165_10"]


def test_theorem4():
    r = v.verify_theorem4_bohr_agler()
    assert r["kurtosis_cases_checked"] == 8
    assert r["beats_knese_d10000_m9"]
    assert r["beats_knese_d100000_m11"]
