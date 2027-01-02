# Proposed v2.0.0 stability policy

This policy applies at general availability. It does not announce a release.

* Preserve the public names, parameter order, universe parameters and meanings
  of Game, CorrelationDevice, PrivateCorrelationDevice and SturmCert throughout
  the 2.x series. New helpers may be additive. Keep compatibility aliases for
  renamed declarations and compile old examples on every release.
* Announce a deprecation in the changelog with its replacement, migration example
  and earliest removal version. Retain the old interface through at least one
  minor release and remove it only at the next major version. Treat proof
  assumptions, normalization changes and new required fields as breaking changes.
* Keep uniform-cert-v1 independently replayable. uniform-cert-v2 is an additive
  claim record with lifecycle evidence and statement hashes. A v2 record alone
  never establishes mathematical truth. Consumers must check the actual witness,
  theorem statement and kernel evidence before relying on a claimed tier.
* Run the statement lock and kernel audit before publishing. The existing lock
  covers a subset of the interface. Review other signatures explicitly.
  Document urgent verifier corrections and retain negative regression fixtures.
