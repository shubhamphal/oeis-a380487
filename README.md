# Superlinear Primorial Record Density and Refutation of the Periodic Divisibility Conjecture for OEIS A380487

This repository provides a complete, self-contained Lean 4 negative resolution of the periodic divisibility conjecture for [OEIS sequence A380487](https://oeis.org/A380487) (posed by Torlach Rush on January 24, 2025), together with the asymptotic anatomy of the quotient record sequence and the companion 14-page AMS paper in [`paper/oeis_a380487.pdf`](paper/oeis_a380487.pdf) ([LaTeX source](paper/oeis_a380487.tex)).

## Mathematical summary

For an integer $n \ge 2$, let $\mathrm{rad}(n) = \prod_{p \mid n} p$ be its squarefree kernel and $\mathrm{sopf}(n) = \sum_{p \mid n} p$ be the sum of its distinct prime factors. Let $\mathcal{D} = \{n \ge 2 : \mathrm{sopf}(n) \mid \mathrm{rad}(n)\}$ ([OEIS A086486](https://oeis.org/A086486)), put $q(n) = \mathrm{rad}(n) / \mathrm{sopf}(n)$, and let $\mathcal{S} = \{n \in \mathcal{D} : q(m) < q(n) \text{ for all } m \in \mathcal{D} \text{ with } m < n\}$ be the set of strict quotient record-holders, enumerated with offset $1$ as $a(1) < a(2) < a(3) < \cdots$ ($2, 30, 70, 105, 231, 627, 805, 1122, \ldots$; [OEIS A380487](https://oeis.org/A380487), with record quotients in [OEIS A381844](https://oeis.org/A381844)). Rush conjectured that there exists a positive integer $m$ such that $a(k) \mid a(k + m)$ for all $k \ge 1$.

Over only two Mathlib imports (`Mathlib.Data.Nat.Nth` and `Mathlib.NumberTheory.Bertrand`), using exclusively elementary combinatorial and dyadic Chebyshev arguments without the prime number theorem, sieve theory, exponential sums, or computational reflection, we refute this conjecture unconditionally and establish the following results:

1. **Superlinear primorial record density** (`OeisA380487.squarefree_of_S`, `OeisA380487.record_count_primorial_lower`, `OeisA380487.infinite_S`, `OeisA380487.a_strictMono`): Writing $P_K = \prod_{i < K} p_i$ for the $K$-th primorial, every $n \in \mathcal{S}$ is squarefree, $\mathcal{S}$ is infinite, $a$ is strictly increasing on $\{k \ge 1\}$, and combining equal-sum climbing-product ladders of prime subsets, positive-density injective three-factor smooth squarefree targets, and a two-regime Richert prime subset-sum decomposition yields an absolute constant $c_0 > 0$ and threshold $K_0$ such that $|\mathcal{S} \cap [1, P_K)| \ge c_0 K \log K / (\log \log K)^4$ for all $K \ge K_0$.
2. **Refutation of periodic divisibility and superlinear divisibility-chain growth** (`OeisA380487.divisibility_chain_superlinear`, `OeisA380487.infinitely_many_nondiv_along_ap`, `OeisA380487.oeis_a380487`): Every infinite divisibility chain $a(f(0)) \mid a(f(1)) \mid \cdots$ along strictly increasing indices $f(0) \ge 1$ satisfies $f(r) \ge c_1 r \log r / (\log \log r)^4$ for all sufficiently large $r$ (with $c_1 = c_0 / 16$); along every arithmetic progression $k_0 + r m$ ($m \ge 1$, $k_0 \ge 1$), consecutive divisibility $a(k_0 + r m) \mid a(k_0 + (r + 1) m)$ fails for infinitely many $r$; and no positive integer $m$ satisfies $a(k) \mid a(k + m)$ for all $k \ge 1$.
3. **Sharp extremal quotient order and divergence of $\omega(a(k))$** (`OeisA380487.maxQuotient_upper`, `OeisA380487.maxQuotient_sharp_infinitely_often`, `OeisA380487.omega_tendsto_atTop`): There exist absolute constants $C, c > 0$ such that $q(n) \le C X \log \log X / (\log X)^2$ for all $X \ge 16$ and $n \in \mathcal{D}$ with $n \le X$, while $q(n) \ge c n \log \log n / (\log n)^2$ holds for arbitrarily large records $n \in \mathcal{S}$; moreover $\omega(a(k)) \to \infty$ as $k \to \infty$.

## Repository layout

- `OeisA380487.lean` (6,447 lines): Complete, self-contained formalization (namespace `OeisA380487`, 102 declarations: 7 public definitions, 10 public theorems, 85 private declarations) over two Mathlib imports, with zero `sorry`, zero `decide` or `native_decide`, zero heartbeat overrides, and strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` (93 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution interface verifying all ten exported theorems via [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/oeis_a380487.tex`, `paper/oeis_a380487.pdf`: Self-contained 14-page AMS mathematical paper aligned declaration-by-declaration with `OeisA380487.lean`.
- `formalization.yaml`: Palomar `v0.4` formalization manifest.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean `v4.35.0-rc2` and Mathlib build configuration.

## Building and verifying

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and license

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License 2.0](LICENSE).
