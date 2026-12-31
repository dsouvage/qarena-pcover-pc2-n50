# Eighteen Pauli settings are necessary and sufficient on 50 qubits

**QArena** [pcover / pc2-n50](https://qarena.ai/b/pcover/leaderboard?i=pc2-n50)

**Lower bound and certificate** @dsouvage with AI assistance

**Upper bound** Christopher Smolen, [18 rows on 52 columns](https://github.com/chrispbsmolen/ca-tools/blob/e5ee0d821a17989d03fc57a8ec11738f61ae6d20/submissions/smolen-2026-11-t2v3-z3z3-18rows/HOW.md), and [qarena_auto_research #16](https://qarena.ai/b/pcover/s/16)

## Result

In a ternary array let every pair of columns exhibit all nine ordered symbol pairs. An array on 50 columns needs **at least 18 rows**. The measured value in QArena is the number of settings, one per row. The score has no secondary component. This proves optimality under the full coverage rule, including repeated settings.

The first 50 columns of Smolen’s array, with 0, 1, 2 changed to X, Y, Z, give precisely the settings in #16. The enclosed copy attains 18 and retains the submitter’s credit. Keeping 51 or all 52 of Smolen’s columns gives the same upper bound. Conversely any array with at least 50 columns restricts to one on 50. Thus the argument gives CAN(2, k, 3) = 18 for k = 50, 51 and 52. The package checks the QArena case directly.

The [December 29 table](https://github.com/chrispbsmolen/ca-tools/blob/e5ee0d821a17989d03fc57a8ec11738f61ae6d20/table/ca_frame.csv) lists 15 as the lower bound at the 52-column step. Its reference is [Kokkala et al.](https://doi.org/10.1002/jcd.21671). This comparison describes that snapshot and does not establish priority.

## Reduction to a finite certificate

Appending arbitrary settings preserves coverage, so it suffices to exclude 17 rows. Suppose 50 columns exist on 17 indexed row positions. Regard the columns as partitions into three labelled blocks. Each block in a column must meet all three blocks of another column and therefore has size at least three. Sort the three block sizes in each column and label the symbols 0, 1, 2 in this order. Break equal-size ties arbitrarily.

The ten possible **types** are

```
(3,3,11) (3,4,10) (3,5,9) (3,6,8) (3,7,7)
(4,4,9)  (4,5,8)  (4,6,7) (5,5,7) (5,6,6)
```

Write 557 and 566 for the last two types. We give one vector V(i) per column and a second family W(i,j) indexed by an anchor column i and a neighbour j. Set W(i,i) = 0. Write

```
G(i,j)   = ⟨V(i), V(j)⟩
H(i,j,k) = ⟨W(i,j), W(i,k)⟩
D        = 14,112,000
```

The vectors have integer entries. We only ever compute their inner products. Different families of coordinates are concatenated, so their contributions add. A positive integer multiplicity means that many copies of a coordinate.

For two distinct indices define

```
E(i,j) = 2D [G(i,i) + G(j,j)] + 196D G(i,j)
       + H(i,j,j) + H(j,i,i).
```

For three distinct indices define the symmetric score

```
S(i,j,k) = E(i,j) + E(j,k) + E(k,i)
         + 96 [H(i,j,k) + H(j,k,i) + H(k,i,j)].
```

**The finite certificate checks S < 0 for every possible triple.** Here is why that is enough.

Sum S over all 50 × 49 × 48 ordered triples of distinct indices. Each of the three cyclic terms contributes equally. Each ordered edge occurs with 48 choices for the remaining index. In the edge sum, each G(i,i) occurs with total coefficient 4D × 49 = 196D. The two local diagonal terms provide exactly the missing j = k terms of the local sum because 2 × 48 = 96. Thus

```
Σ S = 144 [ 196D ‖Σᵢ V(i)‖² + 2 Σᵢ ‖Σⱼ W(i,j)‖² ] ≥ 0.
```

This contradicts strict negativity. `Cover50.no_family` in [Averaging.lean](Averaging.lean) proves this implication for arbitrary integer vector families. In the Lean statement a common coordinate list for the various anchors can be obtained by zero padding.

## Global vectors on disjoint row pairs

For d = 2, 3, 4 use one coordinate for every matching of d disjoint unordered pairs of distinct row positions. Orient each pair by smaller position first. In a column put sign +1 on 01, 12 and 20, sign −1 on their reversals and zero on equal symbols.

If any sign is zero, that column has coordinate zero. Otherwise each pair omits one symbol. Let p be the three counts of omitted symbols. The coordinate is the product of signs times the integer at

```
weights.json → pairs → d → sorted type → p.
```

The type key is space-separated. The three counts of p are concatenated digits. Absent weights are zero. These tables already incorporate the desired multiplicity factors.

Reversing any row pair changes both coordinate signs, preserving their product. The order of pairs is immaterial. Thus simultaneous row permutations preserve G. Any allowed symbol permutation σ within one column changes its product of signs by sign(σ)^d. The table transforms by exactly the same factor, checked in `make_bank`. Therefore equal-size tie choices do not affect G.

To compute G from the nine joint counts, expand them to a representative list of 17 pairs of symbols. The function `matching` recursively adds disjoint row pairs in increasing order of their smaller endpoints. Larger endpoints already used are marked. It adds the current contribution at sizes two, three and four. This visits every matching with a nonzero product once. Encoding p in base 5 is injective since d ≤ 4.

## Local vectors around a fixed anchor

Set W(i,j) to zero unless i and j are distinct and both types belong to {557, 566}. The following construction uses **both** labellings of the two equal-size blocks of i, in separate coordinates. For each labelling, form the 3 × 3 table M of counts for (i,j), with i indexing rows. Of the two possible labellings of the equal-size blocks of j, take the one minimizing the reversed row-major list of M lexicographically. This choice uses only i and j. If the lists tie, either labelling gives the same vector as explained below.

Each block of i has n positions. For this block define four families of vectors built from column j, labelled as above. Write x(r,u) for the indicator that j has symbol u at position r. For an unordered row pair e = {r,s} with r < s put Δ(e,u) = x(r,u) − x(s,u).

| Kind | Symbol index | Coordinates on the block |
|---|---|---|
| 0 | None | The scalar 1 |
| 1 | u | Δ(e,u) for every unordered pair e |
| 2 | u | Δ(e,u) Δ(f,u) for every unordered set of two disjoint pairs, each coordinate repeated 2n times |
| 3 | None | For each increasing triple of row positions, the sign of its three symbols as a permutation of 0, 1, 2, or zero on a repetition. Repeat each coordinate n times |

For example, kind 2 with n = 5 has 15 disjoint pair sets and 10 copies of each, for every symbol index. Copy counts are part of the chosen vectors. They require no projection or spectral identity.

Each object in `anchors` supplies an anchor type, a three-digit kind string, a positive copy count and a table. For each symbol-index tuple u of kinds 1 or 2, in block order, take the tensor product of the three indicated vectors. Call this vector T(u). Kinds 0 and 3 have a single choice. Use the nine entries of M, concatenated in row-major order, as the key into `rows`. These entries are single digits because each block contains at most seven positions. A missing key means the zero vector.

The selected table entry A has one row per u in lexicographic order. For each column h of A form

```
Σᵤ A[u,h] T(u).
```

Concatenate these vectors across h, repeat according to `copies`, then concatenate across table objects of this anchor type and the two anchor labellings. This finishes W(i,j).

Swapping equal-size neighbour labels permutes the symbol indices and contributes a factor −1 for each occurrence of kind 3. When M is tied, `read_local` checks precisely this signed permutation on A. The resulting vector is unchanged. Relabelling the anchor only exchanges its two coordinate families. Simultaneous row permutations within a block permute coordinates, possibly changing a pair orientation or the parity of a triple. Each sign change affects both vectors in an inner product equally.

The function `vectors` computes the inner products of the four families by direct enumeration on a block. The positions are reconstructed from the joint counts of the two neighbours within that block. The tensor product inner product is the product of the three block inner products. The multiplier for a pair of symbol-index tuples u,v is the copy count times the dot product of rows A[u] and B[v]. This is the contraction implemented by `weights` and `dot`. For a self product the joint table within each block is diagonal.

## Exhausting the triples

A pair table of distinct columns is a positive 3 × 3 integer matrix with total 17. Subtracting one from each entry leaves a weak composition of 8 into nine parts. All 12,870 such compositions are generated. Exactly 690 give row and column sums in sorted order, spanning all 100 ordered type pairs.

If at least one of three column types lies outside {557, 566}, every cross term H(i,j,k) vanishes. Bound the score by the sum of the three separately maximized edge values for those types. The checker tries all 216 such type multisets. It finds the largest upper bound to be **−45715862330171594241049600**. Maximizing the edges independently is safe even when the maximizing pair tables cannot occur together.

For the four remaining type multisets let a,b,c be the three sorted types in lexicographic order. A triple is represented by a 3 × 3 × 3 array of joint counts. Its layers for the first column are X, Y, Z. The layer totals are the three entries of a. In each layer the row and column sums must all be positive, because the first column must cover every pair with each of the others. The checker generates all such layers by weak compositions and indexes the possible last layers by their six margins. For each X,Y the missing margins are b,c minus those of X and Y. Every compatible Z occurs in this bucket. The last condition is that X + Y + Z be entrywise positive, expressing coverage between the two neighbours. These tests are necessary and sufficient. Each resulting tensor can be expanded by repeating each row pattern the indicated number of times.

| Types | Labelled tensors | Symmetry classes | Largest score |
|---|---:|---:|---:|
| 557 557 557 | 254,071 | 5,901 | −20942837471388145590627840 |
| 557 557 566 | 323,511 | 20,914 | −28073263993488144267262720 |
| 557 566 566 | 425,004 | 27,350 | −24313327759318926943905920 |
| 566 566 566 | 571,850 | 12,793 | −17603268599465424608328960 |

The default check evaluates one representative per orbit under equal-size symbol swaps and permutations of equal-type columns. These preserve the score by the invariances above and cyclic symmetry with symmetric inner products. The `--full` run scores all 1,574,436 labelled tensors. Both give the same four maxima. All are strictly negative. This completes the contradiction and the lower bound.

## Scope of verification

The discovery step optimized a collection of Gram matrices numerically. The proof needs only the integer tables. [check.py](check.py) reconstructs the full finite case analysis with exact arithmetic. [Averaging.lean](Averaging.lean) checks the summation and contradiction given the negative scores. [Upper.lean](Upper.lean) checks the attaining array, padding and restriction. The translation of the integer vectors into the finite checker and the execution of that checker are the computer-assisted parts outside Lean.
