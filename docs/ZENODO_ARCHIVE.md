# Zenodo Archival Metadata & Release Instructions

UNIFORM includes machine-readable archival metadata in both
[`CITATION.cff`](../CITATION.cff) and [`.zenodo.json`](../.zenodo.json) so that
GitHub releases automatically mint versioned and concept DOIs on Zenodo once the
repository owner enables the GitHub–Zenodo integration.

## One-Time Manual Repository Owner Steps

1. Sign in at <https://zenodo.org> using your GitHub account.
2. Navigate to **Account → GitHub** (<https://zenodo.org/account/settings/github/>).
3. Flip the toggle **ON** for `Hardonian/UNIFORM`.
4. Draft and publish a GitHub Release tag (e.g., `v1.0.0`) from `main` after
   merging the reference-grade formalization PR.
5. Zenodo automatically reads `.zenodo.json`, archives the source tarball, and
   mints both a **version DOI** and a **concept DOI**.
6. Record the minted concept DOI in `CITATION.cff` (`identifiers` / `doi`) and
   add the Zenodo DOI badge to `README.md`.

## Archival Verification Checklist

Before cutting a Zenodo-archived release tag, verify locally:

```bash
cd lean && lake build Uniform UniformTest
lake env leanchecker Uniform.Audit.Interface Uniform.Audit.RationalCertificate
cd ..
python scripts/check_lean_axioms.py --json
python scripts/check_statement_lock.py
python scripts/check_blueprint.py
python scripts/check_secrets.py
```
