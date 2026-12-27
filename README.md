# Branching posterior experiments for the Ingleton violation

This branch is a standalone Lean 4.37.1 project. The [paper and entropy certificates](https://github.com/jacobalansussman/ingleton-certificates/tree/main) are maintained separately. The comparison concerns eleven statements in the namespace Ingleton. No registry endorsement or formal verification of the full probabilistic theorem is claimed.

## What the statements say

A node of a conditional resampling experiment records the successive numbers of columns retained after posterior draws. An earlier node may have several continuations. Quantities already observed must agree between them. In the code the root is 0 and the other indices are the decimal encodings of decreasing words, such as 642 and 6432. These two paths agree through 64. In all six certificates the digits lie between 2 and 8.

The common variables in the projection are eps, a, b and theta. All hypotheses on a scalar history are explicit linear inequalities in a linearly ordered commutative ring. For each of the following rows the assertion is

$$u_1 a+u_3\theta \le u_0\varepsilon+u_2 b.$$

| Lean name | Terms | u0 | u1 | u2 | u3 |
|---|---:|---:|---:|---:|---:|
| tree1 | 79 | 15107400 | 279000 | 469800 | 2136600 |
| tree2 | 78 | 21571200 | 396720 | 665280 | 3060000 |
| tree3 | 79 | 11570094 | 210582 | 349470 | 1648782 |
| tree4 | 80 | 33669675 | 591975 | 947475 | 4853475 |
| tree5 | 55 | 5470200 | 89400 | 131400 | 787800 |
| tree6 | 77 | 3395548800 | 42802200 | 50538600 | 424506600 |

The scalar projection uses one variable for each shared prefix. Each proof multiplies the listed slacks by positive natural coefficients, adds them and normalizes the identity. In the entropy argument these rows come from a shared experiment and exchangeability. The term tree6 cuts out a point that survived every separate history length.

The other five claims cover the numerical comparison and a bounded recursion. The Stage coordinates are S, R, a, b, e and h in the paper, written s, u, a, b, e and h here. The inputs to Transfer and PairBound retain dependence m. The first inequality compares successive stages. The second is the weighted inequality between an initial stage and one later stage.

- step compares incoming and outgoing potentials under the four transfer constraints.
- escape proves a positive discrepancy forces unbounded linear growth.
- remainder derives the coefficient inequality while retaining a first-stage loss, using boundedness, an Archimedean property, transfer and the two-stage inequality.
- closure discards a nonnegative loss and obtains the reduced rational coefficient.
- comparison proves this coefficient is strictly smaller than the preceding single-branch refinement by integer cross multiplication.

The six projections and the recursion are proved separately. The link between them uses the weighted entropy table certificates and analytic constructions in the paper. The exact unrestricted maximum is open.

## Reproduction

The Challenge module has intentional placeholders. Solution contains the proofs. Audit prints their dependencies. The project imports only Std.

```sh
sh check.sh
python3 check-exports.py
sh check.sh --comparator
```

The last command requires a Linux host capable of running the Comparator sandbox. The export check compares all eleven target declarations in verified mode and checks the solution export with three other readers. These local checks do not constitute a registry verdict. The configuration path is `comparator.json`.

Jacob Sussman directed the project. OpenAI ChatGPT contributed substantially to the mathematics, program generation, formalization and writing.

## Code license

Copyright 2026 Jacob Sussman. The Lean code and verification scripts in this standalone Palomar project are licensed under the [Apache License, Version 2.0](LICENSE) (SPDX identifier Apache-2.0). See [NOTICE](NOTICE) for attribution.

The paper, companion manuscripts and separate Prove2Me project are outside the scope of this code license.
