# Branching posterior experiments and an upper bound for the Ingleton violation

[Read the paper (PDF)](paper/Ingleton-Branches.pdf) · [LaTeX source](paper/main.tex) · [Pinned proof data](https://github.com/jacobalansussman/ingleton-certificates/tree/6a1ed6bae6d88e24b035f7ffdac76c9823278744)

Research manuscript by Jacob A. Sussman, with substantial mathematical, computational and editorial assistance from OpenAI ChatGPT.

The proposed universal coefficient is

$$c=\frac{2026682205273378436466139814219397}{13806389863733270559903892756303718}<0.146793059248391.$$

For finite variables the claim is $V\le cJ$, where

$$V=I(A;B)-I(A;B\mid C)-I(A;B\mid D)-I(C;D),$$
$$J=I(C;AB\mid D)+I(D;AB\mid C).$$

The exact supremum of $V/H(ABCD)$ remains open. No matching entropic construction is claimed. The exact optimum in Section 6 concerns a scalar model and two parameter intervals.

## Where to start

- [The weighted certificates](BranchTrees) use a branching experiment to keep earlier measurements fixed across different continuations.
- [The Lean project](lean) verifies six scalar projections and five comparison and recursion statements. The [standalone project](https://github.com/jacobalansussman/ingleton-certificates/tree/palomar) has the object of comparison at its root.
- [The finite-law project](prove2me) supplies 26 checked statements and a separate open target. It includes a proof of the information allocation inequality from the entropy hypotheses and a quantitative finite-horizon argument.
- [Analytic background](companions) includes the supporting manuscripts. Start with the current article for the corrected history argument.
- [Verification](checks) records local kernel and certificate checks. An arithmetic check presupposes that the entropy inequalities it combines are valid. The analytic construction remains open to independent review.

## Reproducing the checks

Use Python 3.10 or later with assertions enabled. These scripts require only the standard library.

```sh
python3 -I BranchTrees/verify.py
python3 -I BranchTrees/alignment.py
```

The first command checks each scalar projection, the rational endpoint witnesses, the two weighted stages and their dependence correction. The second parses the Lean statements and compares all 448 rows to the named scalar forms. The infinite-tree extension is a mathematical argument in Section 6.

For the separate scalar project with Lean 4.37.1 on PATH, use the following.

```sh
sh lean/check.sh
python3 lean/check-exports.py
```

The finite-law project has its own pinned Mathlib dependency and [build instructions](prove2me/README.md). Its open target is deliberately excluded from the default proof build.

## Scope and corrections

The coefficient improves on [the 5/34 certificate](https://github.com/OpenRSI-Foundation/physics-commons/issues/1438). The denominator refinement in [the independent review](https://github.com/OpenRSI-Foundation/physics-commons/issues/1675) is material prior work. The manuscript gives the comparison on the same denominator.

The previously proposed combined transition in NineColumns and Ledger is withdrawn. Current verification uses the corrected transition. The Ledger subdirectory supplies only linear-form utilities. Archived arguments are identified explicitly in the article. No journal review, formal registry approval or verification of the full entropy proof is implied.
