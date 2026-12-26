# Security and trust boundaries

## 1. Running experiments

Treat external programs, proof sources, build steps and solver inputs as untrusted. Use disposable workspaces with limited permissions and resource limits. Keep secrets and personal files out of reach. Verify published input digests before replay. This research preview has no production support commitment.

## 2. Reporting a concern

Use the repository's private vulnerability reporting option if available. Otherwise ask the maintainer for a private contact channel without posting sensitive details. Never include credentials, private datasets or working exploits in public issues. In a private report, include the commit, affected command, impact and a minimal sanitized reproducer.
