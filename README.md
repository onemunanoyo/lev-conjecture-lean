# Lev's conjecture on random partial sums

A Lean proof of the original expectation limit. The proof was developed by **GPT-6.3 Astra (OpenAI)**, then machine-checked in Lean 4 with Mathlib. An independent replay rebuilt the project sources from scratch. This repository does not claim priority or peer review.

## Statement

Let $G$ be any finite abelian group, $n=|G|$, and $x_1,\ldots,x_n$ a uniformly random ordering of all elements of $G$. If $N$ is the number of distinct values among $x_1,x_1+x_2,\ldots,x_1+\cdots+x_n$, then

$$
\frac{\mathbb{E}[N]}{n}\longrightarrow 1-e^{-1}\quad(n\to\infty),
$$

uniformly over the choice of $G$. The empty prefix is excluded; the full prefix is included. This is the expectation conjecture of [Lev (2006)](https://doi.org/10.1016/j.ejc.2005.03.003), restated as equation (1.1) in [Berend, Mamana and Robinson, arXiv:2612.22191v1](https://arxiv.org/html/2612.22191v1#S1).

The target in the proof is uniform and independent of the ordering. The fixed target equal to the sum of all group elements is always visited at the final prefix, so its miss probability is zero. See [FixedTarget.lean](FixedTarget.lean) and its [clean replay](checks/fixed-target-replay.log).

## Read or verify

- Human-readable proof: [PDF](paper.pdf) / [LaTeX source](paper.tex).
- [Main.lean](Main.lean): the final theorems, LevSpec.lev and LevSpec.lev_uniform.
- [Spec.lean](Spec.lean) fixes the model. [Raw.lean](Raw.lean) states it independently as a finite sum over all full bijections and proves that exact statement from the final theorem.
- [Clean replay log](checks/replay.log), [independent replay](checks/independent-replay.log), and [SHA-256 checksums](SHA256SUMS).

The final theorems depend only on Lean's standard propext, Classical.choice, and Quot.sound. There is no sorry, native computation oracle, moment hypothesis left in the final theorem, or restriction to special group families. Refined mean corrections and variance are not part of this formalization.

### Reproduce locally

Use Lean **4.28.0** and Mathlib at commit **8f9d9cff6bd728b17a24e163c9402775d9e6a365**.

    git clone --branch v4.28.0 --depth 1 https://github.com/leanprover-community/mathlib4.git
    (cd mathlib4 && lake exe cache get)
    bash replay.sh ./mathlib4 /tmp/lev-lean-replay.log

The [Lean proof workflow](.github/workflows/lean.yml) downloads the pinned dependencies, builds the project sources into a fresh directory using --trust=0, and checks both the theorem and its axiom dependencies. It does not use the checked-in transcripts in place of running Lean.
