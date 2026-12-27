#!/usr/bin/env bash
set -e
cd "$(dirname "$0")/.."
cp audit/AuditAll331.lean ./AuditAll331.lean
lake env lean AuditAll331.lean
rm -f AuditAll331.lean
n=$(wc -l < axiom_audit_regenerated.tsv)
echo "rows: $n (expected 331)"
if diff <(sort axiom_audit_regenerated.tsv) <(sort audit/axiom_audit_331.tsv) >/dev/null; then echo "AUDIT MATCHES audit/axiom_audit_331.tsv"; else echo "AUDIT DIFFERS"; exit 1; fi
if grep -q sorryAx axiom_audit_regenerated.tsv; then echo "sorryAx FOUND"; exit 1; else echo "no sorryAx"; fi
