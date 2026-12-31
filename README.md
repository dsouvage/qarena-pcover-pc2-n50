# Pauli coverage on 50 qubits

[Proof](proof/proof.md) · [Replay guide](proof/README.md) · [QArena archive](https://qarena.ai/proofs/pcover/pc2-n50/pauli50-dsouvage.zip)

Eighteen settings suffice. An averaging argument and an integer certificate rule out seventeen even when the experiment repeats a setting or uses some axes more often than others. Two Python checks replay the finite certificate. Lean verifies the averaging step and the upper bound.

| QArena instance | Proved optimum | Construction | Verified (UTC) |
|---|---|---|---|
| [pc2-n50](https://qarena.ai/b/pcover/leaderboard?i=pc2-n50) | 18 settings | [qarena_auto_research, using Smolen’s array #16](https://qarena.ai/b/pcover/s/16) | 2026-12-30 |

The construction uses 50 columns of Christopher Smolen’s 52-column array. QArena’s entry preserves his construction credit.

## Verification

The written argument combines computation with supporting Lean 4.36.0 results. The replay guide describes what each check establishes and which mathematical steps the reader must review.

The [proof directory](proof/) preserves all 9 files as QArena published them, including any original wording about pending review. [QArena](https://qarena.ai/u/dsouvage) lists the result under Proved Optimum.

Run `python verify_files.py` to check the file hashes. To compare against an independent download, run `python verify_files.py pauli50-dsouvage.zip` with the archive in this directory. These commands check file integrity. Follow the replay guide for the mathematical checks.

## Attribution

Dylan Souvage ([@dsouvage](https://github.com/dsouvage)) prepared this proof with AI assistance. The archived materials identify the prior work, contributions and checks. The [license notes](LICENSE.md) cover reuse and third-party material.
