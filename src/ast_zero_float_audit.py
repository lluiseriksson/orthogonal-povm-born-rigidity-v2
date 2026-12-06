#!/usr/bin/env python3
"""AST auditor enforcing strict zero-float hygiene in exact_verify.py."""
from __future__ import annotations

import ast
from pathlib import Path

FORBIDDEN_CALLS = {"float", "complex", "evalf", "N", "round"}
FORBIDDEN_IMPORTS = {"numpy", "scipy", "math.isclose", "decimal", "mpmath"}


def audit_file(path: Path) -> list[str]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: float/complex literal {node.value!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"line {node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                violations.append(f"line {node.lineno}: forbidden method .{node.func.attr}()")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in FORBIDDEN_IMPORTS:
                    violations.append(f"line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if mod in FORBIDDEN_IMPORTS:
                violations.append(f"line {node.lineno}: forbidden import-from {mod}")
    return violations


def main() -> int:
    target = Path(__file__).resolve().parent / "exact_verify.py"
    violations = audit_file(target)
    if violations:
        print("ZERO-FLOAT AST AUDIT FAILED:")
        for v in violations:
            print("  -", v)
        return 1
    print(f"ZERO-FLOAT AST AUDIT PASSED: {target.name} (0 float literals, 0 float calls, 0 numerical imports)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
