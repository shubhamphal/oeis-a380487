module

public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

namespace OeisA380487

/-- Product of the distinct prime factors of `n` divided by their sum (natural division). -/
def q (n : ℕ) : ℕ := (∏ p ∈ n.primeFactors, p) / (∑ p ∈ n.primeFactors, p)

/-- `n ≥ 2` and the sum of distinct prime factors of `n` divides their product. -/
def D (n : ℕ) : Prop := 2 ≤ n ∧ (∑ p ∈ n.primeFactors, p) ∣ (∏ p ∈ n.primeFactors, p)

/-- Record membership for OEIS A380487: `D n` holds and `q n` exceeds `q m` for all `m < n`
satisfying `D m`. -/
def S (n : ℕ) : Prop := D n ∧ ∀ m, m < n → D m → q m < q n

/-- The sequence OEIS A380487 with offset `1`: `a k` is the `k`-th record number. -/
noncomputable def a (k : ℕ) : ℕ := Nat.nth S (k - 1)

/-- The `i`-th prime number (`0`-indexed: `nthPrime 0 = 2`, `nthPrime 1 = 3`, ...). -/
noncomputable def nthPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- The product `P_K = ∏_{i < K} p_i` of the first `K` prime numbers. -/
noncomputable def primorialIdx (K : ℕ) : ℕ := ∏ i ∈ Finset.range K, nthPrime i

/-- The sum `S_K = ∑_{i < K} p_i` of the first `K` prime numbers. -/
noncomputable def primeSumIdx (K : ℕ) : ℕ := ∑ i ∈ Finset.range K, nthPrime i

/-- Every term belonging to OEIS A380487 is squarefree. -/
theorem squarefree_of_S {n : ℕ} (hS : S n) : Squarefree n := by
  sorry

/-- Universal sharp-order upper bound on `q(n)`: there exists `C > 0` such that every `D`-number
`n ≤ X` (`X ≥ 16`) satisfies `q(n) ≤ C · X log(log X) / (log X)²`. -/
theorem maxQuotient_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X → ∀ n : ℕ, n ≤ X → D n →
      (q n : ℝ) ≤ C * (X : ℝ) * Real.log (Real.log (X : ℝ)) / (Real.log (X : ℝ)) ^ 2 := by
  sorry

/-- Superlinear primorial record density: for all sufficiently large `K`, the interval
`[1, P_K)` contains at least `c · K log K / (log(log K))⁴` terms of OEIS A380487. -/
theorem record_count_primorial_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      c * (K : ℝ) * Real.log (K : ℝ) / (Real.log (Real.log (K : ℝ))) ^ 4 ≤
        (Nat.card {n : ℕ | 1 ≤ n ∧ n < primorialIdx K ∧ S n} : ℝ) := by
  sorry

/-- The record set `S` defining OEIS A380487 is infinite. -/
theorem infinite_S : (Set.ofPred S).Infinite := by
  sorry

/-- The sequence `a` of OEIS A380487 is strictly increasing on `{k : ℕ | 1 ≤ k}`. -/
theorem a_strictMono : StrictMonoOn a (Set.Ici 1) := by
  sorry

/-- Sharpness of `maxQuotient_upper`: there exists `c > 0` such that infinitely many records
`n ∈ S` satisfy `q(n) ≥ c · n log(log n) / (log n)²`. -/
theorem maxQuotient_sharp_infinitely_often :
    ∃ c : ℝ, 0 < c ∧ ∀ X₀ : ℕ, ∃ n : ℕ, X₀ ≤ n ∧ S n ∧
      c * (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 2 ≤ (q n : ℝ) := by
  sorry

/-- The number of distinct prime factors `ω(a(k))` of the `k`-th term of OEIS A380487 tends to
infinity as `k → ∞`. -/
theorem omega_tendsto_atTop :
    Filter.Tendsto (fun k : ℕ => (a k).primeFactors.card) Filter.atTop Filter.atTop := by
  sorry

/-- Superlinear index growth of every infinite divisibility chain in OEIS A380487. -/
theorem divisibility_chain_superlinear :
    ∃ c : ℝ, 0 < c ∧ ∀ f : ℕ → ℕ, StrictMono f → 1 ≤ f 0 →
      (∀ r : ℕ, a (f r) ∣ a (f (r + 1))) →
      ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
        c * (r : ℝ) * Real.log (r : ℝ) / (Real.log (Real.log (r : ℝ))) ^ 4 ≤ (f r : ℝ) := by
  sorry

/-- Along every arithmetic progression of indices `k₀ + r m` (`m ≥ 1`, `k₀ ≥ 1`), consecutive
divisibility `a(k₀ + r m) ∣ a(k₀ + (r + 1) m)` fails infinitely often. -/
theorem infinitely_many_nondiv_along_ap (m k₀ : ℕ) (hm : 0 < m) (hk₀ : 1 ≤ k₀) :
    {r : ℕ | ¬ a (k₀ + r * m) ∣ a (k₀ + (r + 1) * m)}.Infinite := by
  sorry

/-- Refutation of the OEIS A380487 conjecture: there is no positive integer `m` such that
`a(k) ∣ a(k + m)` for all `k ≥ 1`. -/
theorem oeis_a380487 : ¬ ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + m) := by
  sorry

end OeisA380487

end
