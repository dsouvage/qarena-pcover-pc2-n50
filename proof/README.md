# A certificate for the 50-qubit Pauli optimum

The minimum for [QArena pcover / pc2-n50](https://qarena.ai/b/pcover/leaderboard?i=pc2-n50) is **18 settings**. The upper bound is the existing [construction #16](https://qarena.ai/b/pcover/s/16). The lower bound covers every allowed array, including repeated rows and unbalanced columns. There is no search assumption in the certificate.

Read [proof.md](proof.md) for the definitions of the integer vectors, the averaging argument and the finite enumeration. This is a computer-assisted proof with two exact Python checks and supporting Lean theorems. The finite enumeration runs in Python.

## Reproduction

Run from the extracted folder with Python 3.11 or newer. Only the standard library is needed. Neither check uses a network, solver, random seed or floating-point score.

```sh
python3 -I -B check.py
python3 -I -B audit.py
```

The first program uses explicit matchings of distinct row positions. It checks 216 type multisets by maximizing edges and the other four by examining 66,958 symmetry classes. The second uses a signed polynomial on nine cells, closed-form local products and inclusion–exclusion for independent counts. It also compares the 18 literal rows in Lean against the submitted file. Both must finish with PASS and reproduce the maxima in the proof.

A slower check evaluates every labelled tensor in the four remaining type multisets. It should report 1,574,436 checked tensors in total, with the same four maxima.

```sh
python3 -I -B check.py --full
```

The certificate file `weights.json` has SHA-256 `400f0f3d6861e4d314e8daf9ea7832d51494159b8a0b5f0affe81be159e98f34`. The table contains three global matching degrees and 26 local terms. Zero entries may be omitted.

### Lean

Use Lean 4.36.0 with its standard library. No mathlib checkout is required. These files are independent. Allow about 2 GiB of free memory and a few minutes.

```sh
lean -t0 -j1 -s32768 -DElab.async=false Averaging.lean
lean -t0 -j1 -s32768 -DElab.async=false Upper.lean
```

`Cover50.no_family` proves the contradiction for integer Gram vectors with strictly negative scores on distinct triples. `Cover50.upper` checks coverage of all 50 columns in 18 rows by kernel reduction. `pad` and `restrict50` justify the reductions in the text. The seven axiom reports use only `propext`, `Quot.sound` and `Classical.choice`.

### Public verifier and source

With the extracted [QArena verifier](https://qarena.ai/verifiers/) as the working directory, replace the final path with the location of the enclosed JSON file.

```sh
python3 -I -B verifiers/run_one.py pcover pc2-n50 /path/to/qarena_auto_research-16.json
```

The replay under bundle `dc2b0a8d54ea` accepts 18 settings and checks all 11,025 required patterns over 1,225 qubit pairs. For an optional check through 52 columns, supply [Christopher Smolen’s original 18 × 52 file](https://github.com/chrispbsmolen/ca-tools/blob/e5ee0d821a17989d03fc57a8ec11738f61ae6d20/table/arrays/CA_18_2_52_3.txt) as the only argument to `audit.py`. It checks all 11,934 patterns and compares the first 50 columns with #16.

## Credits and license

The upper bound belongs to the existing construction. [QArena #16](https://qarena.ai/b/pcover/s/16) by qarena_auto_research is included byte-for-byte under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Its Lean transcription uses the same 18 rows. Credit also goes to Christopher Smolen for the [52-column array](https://github.com/chrispbsmolen/ca-tools/tree/e5ee0d821a17989d03fc57a8ec11738f61ae6d20/submissions/smolen-2026-11-t2v3-z3z3-18rows) recorded in Covering Array Tools.

The lower-bound materials are credited to @dsouvage and offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). OpenAI Codex and its agents assisted with the research, implementation, checking and writing. Gemini and Kiro were consulted on mathematical questions. The 50-column optimality check runs entirely from the enclosed materials.
