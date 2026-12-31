"""Dependency-free validation of the schema vocabulary used by uniform-cert-v1."""

from __future__ import annotations

import json
import re
from functools import cache
from pathlib import Path
from typing import Any

from .numbers import parse_canonical_rational


@cache
def schema() -> dict[str, Any]:
    path = Path(__file__).resolve().parents[2] / "schemas" / "uniform-cert-v1.schema.json"
    if not path.is_file():
        from uniform_lab.resources import load_schema

        return load_schema(path.name)
    result: dict[str, Any] = json.loads(path.read_text(encoding="utf-8"))
    return result


def validate(value: Any, rule: dict[str, Any] | None = None, path: str = "$") -> None:
    """Check structural constraints. The verifier separately checks conditional claims."""
    if rule is None:
        rule = schema()
    if "$ref" in rule:
        key = rule["$ref"].split("/")[-1]
        if key == "rational_number":
            parse_canonical_rational(value, field=path)
            return
        validate(value, schema()["$defs"][key], path)
        return
    if "oneOf" in rule:
        # The alternatives have disjoint types or exact-number tags.
        for option in rule["oneOf"]:
            if "$ref" in option:
                if not isinstance(value, dict):
                    continue
                name = option["$ref"].split("/")[-1]
                if name == "rational_number" and value.get("kind") != "rational":
                    continue
                if name == "algebraic_sturm_number" and value.get("kind") != "algebraic_sturm":
                    continue
            elif (
                type(value)
                is not {"null": type(None), "array": list, "object": dict}[option["type"]]
            ):
                continue
            validate(value, option, path)
            return
        raise ValueError(f"{path}: invalid variant")
    if "const" in rule and (value != rule["const"] or type(value) is not type(rule["const"])):
        raise ValueError(f"{path}: wrong constant")
    if "enum" in rule and value not in rule["enum"]:
        raise ValueError(f"{path}: invalid enum")
    kind = rule.get("type")
    if kind is None:
        return
    if isinstance(kind, list):
        if value is None:
            return
        kind = "string"
    if (
        type(value)
        is not {
            "object": dict,
            "array": list,
            "string": str,
            "boolean": bool,
            "integer": int,
            "null": type(None),
        }[kind]
    ):
        raise ValueError(f"{path}: expected {kind}")
    if kind == "object" and isinstance(value, dict):
        for name in rule.get("required", ()):
            if name not in value:
                raise ValueError(f"{path}: missing {name}")
        for k, v in value.items():
            sub = rule.get("properties", {}).get(k, rule.get("additionalProperties", True))
            if sub is False:
                raise ValueError(f"{path}: additionalProperties=false forbids {k!r}")
            if sub is not True:
                validate(v, sub, f"{path}.{k}")
    if kind == "array" and isinstance(value, list):
        if not rule.get("minItems", 0) <= len(value) <= rule.get("maxItems", len(value)):
            raise ValueError(f"{path}: invalid array size")
        for i, v in enumerate(value):
            validate(v, rule["items"], f"{path}[{i}]")
    if (
        kind == "string"
        and isinstance(value, str)
        and (
            len(value) < rule.get("minLength", 0)
            or ("pattern" in rule and not re.fullmatch(rule["pattern"], value))
        )
    ):
        raise ValueError(f"{path}: invalid string")
    if kind == "integer" and value < rule.get("minimum", value):
        raise ValueError(f"{path}: below minimum")


def unique(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    data = dict(pairs)
    if len(data) != len(pairs):
        raise ValueError("duplicate JSON key")
    return data
