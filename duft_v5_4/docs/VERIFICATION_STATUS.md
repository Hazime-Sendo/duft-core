# Verification status (what is and is not established)
Classes are not interchangeable: *self-verification* (same executor/environment); *same code, other environment*; *audit of stored records*; *independent implementation*; *third-party replication*; *formal proof*.

| item | status | basis |
|---|---|---|
| 18-point validated-enclosure certification (fixed gamma) | reproduced, Ubuntu (same executor as authoring) | Python 3.13.18, python-flint 0.9.0; stored in `results/v53_cert_audit.json`; re-run from the fixed input gives identical enclosure strings and minimum margin 1.5056204276120389e-5 |
| pytest regression (16) | passed, Ubuntu (same executor) | `results/pytest.log` |
| other environment (Google Colab) | executed on Google Colab (A-006 package layout, run e88041f7…), integrated verdict PASS; evidence archive included and its SHA-256 verified | `results/colab_a006_evidence/` (same code, other environment; not an independent implementation; the repository runner itself has not been run on Colab) |
| GitHub Actions (tag v2.0.0, run 46218537108) | new 18-point certification and pytest 16/16 executed on GitHub-hosted runner, integrated verdict PASS | Python 3.12.16 (not the 3.13.18 reference); same code, third environment; not an independent implementation |
| audit of stored records by a different party | done for documents/assets and recomputation of the stored 18-point records | not an independent re-execution of the ODE integration |
| independent algorithm | mpmath interval arithmetic (naive box), certifies 9 of 18 points, sides agree | same executor as authoring; not a third-party implementation |
| exact-rational checks | Taylor coefficients, gamma hex/exact, signs, margins, radii | same executor |
| third-party replication, external expert review, formal proof | **not done** | — |
No result here should be read as more than its class allows.
