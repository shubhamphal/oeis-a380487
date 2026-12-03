module

public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-!
# Refutation of the Periodic Divisibility Conjecture for OEIS A380487

For an integer `n ≥ 2`, let `rad(n) = ∏_{p ∈ n.primeFactors} p` be its squarefree kernel and
`sopf(n) = ∑_{p ∈ n.primeFactors} p` be the sum of its distinct prime factors. OEIS sequence
`A380487` (Torlach Rush, January 2025) lists in increasing order the integers `n ≥ 2` such that
`sopf(n) ∣ rad(n)` (OEIS `A086486`) and the quotient `q(n) = rad(n) / sopf(n)` strictly exceeds
`q(m)` for every smaller `m` with `sopf(m) ∣ rad(m)` (with record quotients recorded in `A381844`).
With offset `1` (`a(1) = 2, a(2) = 30, a(3) = 70, a(4) = 105, ...`), the entry conjectures that
there exists a positive integer `m` such that `a(k) ∣ a(k + m)` for all `k ≥ 1`.

We disprove this conjecture unconditionally by elementary combinatorial and analytic number theory,
and establish the asymptotic anatomy of the record sequence:
1. Every record `n ∈ S` is squarefree, so any infinite divisibility chain `a(f(0)) ∣ a(f(1)) ∣ ⋯`
   along strictly increasing indices satisfies `ω(a(f(r))) ≥ r + 1`, forcing `a(f(r)) ≥ P_{r+1}`
   (the product of the first `r + 1` primes) and `|S ∩ [1, P_{r+1})| < f(r)`. In particular, any
   fixed-shift divisibility `a(k) ∣ a(k + m)` — even eventually along a single arithmetic
   progression `k₀ + r m` — forces `|S ∩ [1, P_K)| = O(K)`.
2. Using elementary dyadic Chebyshev estimates, we prove the universal extremal quotient bound
   `q(n) ≤ C · X log(log X) / (log X)²` for all `n ≤ X` with `D(n)` (`X ≥ 16`), prove that this
   order is attained up to a constant factor by infinitely many records `n ∈ S`, and show that
   `ω(a(k)) → ∞` as `k → ∞`.
3. Combining Markov-pigeonhole selection of disjoint bounded-gap prime pairs with residue-aligned
   climbing-product prime swaps, injective three-factor smooth squarefree targets, and a two-regime
   Richert prime subset-sum decomposition, we prove the superlinear primorial record density bound
   `|S ∩ [1, P_K)| ≥ c · K log K / (log(log K))⁴` for all sufficiently large `K`. Consequently,
   every infinite divisibility chain in `A380487` grows at least as `c · r log r / (log(log r))⁴`,
   every arithmetic progression of indices fails consecutive divisibility infinitely often, and no
   positive shift `m` satisfies `a(k) ∣ a(k + m)` for all `k ≥ 1`.
-/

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

/-! ### Section 1: Arithmetic of `D` and `S` and the divisibility-chain obstruction -/

private def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private def sopf (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p

private lemma q_eq (n : ℕ) : q n = rad n / sopf n := rfl

private lemma coprime_prod_right {p : ℕ} {G : Finset ℕ}
    (h : ∀ r ∈ G, Nat.Coprime p r) : Nat.Coprime p (∏ r ∈ G, r) := by
  induction G using Finset.cons_induction with
  | empty => simp
  | cons r H hr ih =>
    rw [Finset.prod_cons]
    exact (h r (Finset.mem_cons_self r H)).mul_right
      (ih fun x hx => h x (Finset.mem_cons_of_mem hx))

private lemma exists_fiber_ge {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → β} {k : ℕ} (hf : ∀ a ∈ s, f a ∈ t) (ht : t.Nonempty)
    (hk : t.card * k ≤ s.card) :
    ∃ b ∈ t, k ≤ (s.filter (fun a => f a = b)).card := by
  classical
  by_contra hnot
  push Not at hnot
  have hpw : (t : Set β).PairwiseDisjoint (fun b => s.filter (fun a => f a = b)) := by
    intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  have hbi : t.biUnion (fun b => s.filter (fun a => f a = b)) = s := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨_, _, ha, _⟩ => ha, fun ha => ⟨f a, hf a ha, ha, rfl⟩⟩
  have hsum_eq : ∑ b ∈ t, (s.filter (fun a => f a = b)).card = s.card := by
    rw [← Finset.card_biUnion hpw, hbi]
  have hlt : ∑ b ∈ t, (s.filter (fun a => f a = b)).card < ∑ _b ∈ t, k :=
    Finset.sum_lt_sum_of_nonempty ht fun b hb => hnot b hb
  rw [hsum_eq, Finset.sum_const, smul_eq_mul] at hlt
  omega

private lemma D_iff (n : ℕ) : D n ↔ 2 ≤ n ∧ sopf n ∣ rad n := Iff.rfl

private lemma primeFactors_nonempty_of_two_le {n : ℕ} (hn : 2 ≤ n) : n.primeFactors.Nonempty := by
  refine ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), n.minFac_dvd, by omega⟩⟩

private lemma sopf_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < sopf n := by
  obtain ⟨p, hp⟩ := primeFactors_nonempty_of_two_le hn
  exact lt_of_lt_of_le (Nat.prime_of_mem_primeFactors hp).pos
    (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hp)

private lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma two_le_rad_of_two_le {n : ℕ} (hn : 2 ≤ n) : 2 ≤ rad n := by
  obtain ⟨p, hp⟩ := primeFactors_nonempty_of_two_le hn
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hdvd : p ∣ rad n := Finset.dvd_prod_of_mem _ hp
  exact le_trans hp2 (Nat.le_of_dvd (rad_pos n) hdvd)

private lemma rad_dvd (n : ℕ) : rad n ∣ n :=
  Nat.prod_primeFactors_dvd n

private lemma rad_le_of_pos {n : ℕ} (hn : 0 < n) : rad n ≤ n :=
  Nat.le_of_dvd hn (rad_dvd n)

private lemma primeFactors_prod_primes {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) :
    (∏ p ∈ F, p).primeFactors = F := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons p G hp ih =>
    have hp' : p.Prime := hF p (Finset.mem_cons_self p G)
    have hG : ∀ r ∈ G, r.Prime := fun r hr => hF r (Finset.mem_cons_of_mem hr)
    have hcop : Nat.Coprime p (∏ r ∈ G, r) :=
      coprime_prod_right fun r hr =>
        (hp'.coprime_iff_not_dvd).mpr fun hdvd =>
          hp (((Nat.prime_dvd_prime_iff_eq hp' (hG r hr)).mp hdvd) ▸ hr)
    rw [Finset.prod_cons, hcop.primeFactors_mul, hp'.primeFactors, ih hG,
      Finset.cons_eq_insert, Finset.singleton_union]

private lemma squarefree_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n)
    (hm : Squarefree m) (hn : Squarefree n) : Squarefree (m * n) :=
  squarefree_mul_iff.mpr ⟨Nat.coprime_iff_isRelPrime.mp h, hm, hn⟩

private lemma exists_prime_sq_dvd_of_not_squarefree {n : ℕ} (h : ¬ Squarefree n) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n := by
  rw [Squarefree] at h
  push Not at h
  obtain ⟨x, hxx, hnu⟩ := h
  have hx1 : x ≠ 1 := fun hx => hnu (hx ▸ isUnit_one)
  refine ⟨x.minFac, Nat.minFac_prime hx1, ?_⟩
  rw [sq]
  exact dvd_trans (mul_dvd_mul (Nat.minFac_dvd x) (Nat.minFac_dvd x)) hxx

private lemma squarefree_prod_primes {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) :
    Squarefree (∏ p ∈ F, p) := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons p G hp ih =>
    have hp' : p.Prime := hF p (Finset.mem_cons_self p G)
    have hG : ∀ r ∈ G, r.Prime := fun r hr => hF r (Finset.mem_cons_of_mem hr)
    have hcop : Nat.Coprime p (∏ r ∈ G, r) :=
      coprime_prod_right fun r hr =>
        (hp'.coprime_iff_not_dvd).mpr fun hdvd =>
          hp (((Nat.prime_dvd_prime_iff_eq hp' (hG r hr)).mp hdvd) ▸ hr)
    rw [Finset.prod_cons]
    exact squarefree_mul_of_coprime hcop hp'.squarefree (ih hG)

private lemma rad_eq_of_squarefree {n : ℕ} (hsq : Squarefree n) (hn : n ≠ 0) : rad n = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1; simp [rad]
    · have hp : n.minFac.Prime := Nat.minFac_prime h1
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      set p := n.minFac
      rw [hm] at hsq hn ⊢
      have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
      have hndvd : ¬ p ∣ m := fun hpm => by
        obtain ⟨k, rfl⟩ := hpm
        exact hp.not_isUnit (hsq p ⟨k, by ring⟩)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hndvd
      have hmsq : Squarefree m := hsq.squarefree_of_dvd (dvd_mul_left m p)
      have hmlt : m < n := by
        rw [hm]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      have hpf : (p * m).primeFactors = insert p m.primeFactors := by
        rw [hcop.primeFactors_mul, hp.primeFactors, Finset.singleton_union]
      have hp_not : p ∉ m.primeFactors := fun h => hndvd (Nat.dvd_of_mem_primeFactors h)
      unfold rad
      rw [hpf, Finset.prod_insert hp_not]
      exact congrArg (p * ·) (ih m hmlt hmsq hm0)

private lemma primeFactors_rad (n : ℕ) : (rad n).primeFactors = n.primeFactors :=
  primeFactors_prod_primes fun _ hp => Nat.prime_of_mem_primeFactors hp

private lemma rad_eq_of_D_and_S {n : ℕ} (hS : S n) : rad n = n := by
  have hn2 : 2 ≤ n := hS.1.1
  have hle : rad n ≤ n := rad_le_of_pos (by omega)
  rcases hle.eq_or_lt with heq | hlt
  · exact heq
  · have hpf : (rad n).primeFactors = n.primeFactors := primeFactors_rad n
    have hDr : D (rad n) := by
      refine ⟨two_le_rad_of_two_le hn2, ?_⟩
      simpa only [hpf] using hS.1.2
    have hqr : q (rad n) = q n := by simp only [q, hpf]
    exact absurd (hqr ▸ hS.2 (rad n) hlt hDr) (lt_irrefl _)

/-- Every term belonging to OEIS A380487 is squarefree. -/
theorem squarefree_of_S {n : ℕ} (hS : S n) : Squarefree n := by
  rw [← rad_eq_of_D_and_S hS]
  exact squarefree_prod_primes fun _ hp => Nat.prime_of_mem_primeFactors hp

private lemma card_primeFactors_ne_two_of_D {n : ℕ} (hD : D n) : n.primeFactors.card ≠ 2 := by
  intro hcard
  rw [Finset.card_eq_two] at hcard
  obtain ⟨p, r, hpr, hpf⟩ := hcard
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (hpf ▸ Finset.mem_insert_self p {r})
  have hr : r.Prime := Nat.prime_of_mem_primeFactors
    (hpf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r))
  have hdvd : p + r ∣ p * r := by
    have h := hD.2
    rwa [hpf, Finset.sum_pair hpr, Finset.prod_pair hpr] at h
  have hcop_p : Nat.Coprime (p + r) p := by
    rw [Nat.coprime_self_add_left, Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact fun h => hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)
  have hdvd_r : p + r ∣ r := hcop_p.dvd_of_dvd_mul_left hdvd
  have hle : p + r ≤ r := Nat.le_of_dvd hr.pos hdvd_r
  exact absurd hp.pos (by omega)

private lemma D_of_finset_primes {F : Finset ℕ} (hne : F.Nonempty) (hF : ∀ p ∈ F, p.Prime)
    (hdvd : (∑ p ∈ F, p) ∣ ∏ p ∈ F, p) :
    D (∏ p ∈ F, p) ∧ q (∏ p ∈ F, p) = (∏ p ∈ F, p) / (∑ p ∈ F, p) := by
  have hpf : (∏ p ∈ F, p).primeFactors = F := primeFactors_prod_primes hF
  have hpos : 0 < ∏ p ∈ F, p := Finset.prod_pos fun p hp => (hF p hp).pos
  obtain ⟨p₀, hp₀⟩ := hne
  have h2 : 2 ≤ ∏ p ∈ F, p :=
    le_trans (hF p₀ hp₀).two_le (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem _ hp₀))
  refine ⟨⟨h2, ?_⟩, ?_⟩
  · simpa only [hpf] using hdvd
  · simp only [q, hpf]

private lemma mul_q_eq_rad_of_D {n : ℕ} (hD : D n) : q n * sopf n = rad n :=
  Nat.div_mul_cancel hD.2

private lemma q_pos_of_D {n : ℕ} (hD : D n) : 0 < q n := by
  have h := mul_q_eq_rad_of_D hD
  have hr := rad_pos n
  rcases Nat.eq_zero_or_pos (q n) with h0 | hpos
  · rw [h0, zero_mul] at h; omega
  · exact hpos

private lemma q_le_self_of_D {n : ℕ} (hD : D n) : q n ≤ n :=
  le_trans (Nat.div_le_self _ _) (rad_le_of_pos (by have := hD.1; omega))

/-- If `w₂ > w₁` belongs to `D` and its quotient strictly beats every `D`-number `≤ w₁`, then the
half-open interval `(w₁, w₂]` contains a record `n ∈ S` with `q w₂ ≤ q n`. -/
private lemma exists_record_in_Ioc {w₁ w₂ : ℕ} (_hw : w₁ < w₂) (hDw : D w₂)
    (hbeat : ∀ n, n ≤ w₁ → D n → q n < q w₂) :
    ∃ n, w₁ < n ∧ n ≤ w₂ ∧ S n ∧ q w₂ ≤ q n := by
  classical
  let cand : Finset ℕ := (Finset.Icc 2 w₂).filter D
  have hmem : w₂ ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hDw.1, le_rfl⟩, hDw⟩
  let img : Finset ℕ := cand.image q
  have himg : img.Nonempty := ⟨q w₂, Finset.mem_image_of_mem q hmem⟩
  let qMax : ℕ := img.max' himg
  have hqw_le : q w₂ ≤ qMax := Finset.le_max' img (q w₂) (Finset.mem_image_of_mem q hmem)
  have hex : ∃ n, n ∈ cand ∧ q n = qMax := by
    have hm : qMax ∈ img := Finset.max'_mem img himg
    rcases Finset.mem_image.mp hm with ⟨n, hn, hqn⟩
    exact ⟨n, hn, hqn⟩
  set n₀ : ℕ := Nat.find hex
  have hspec : n₀ ∈ cand ∧ q n₀ = qMax := Nat.find_spec hex
  obtain ⟨hn₀_mem, hn₀_q⟩ := hspec
  obtain ⟨hn₀_icc, hn₀_D⟩ := Finset.mem_filter.mp hn₀_mem
  have hn₀_le : n₀ ≤ w₂ := (Finset.mem_Icc.mp hn₀_icc).2
  have hn₀_gt : w₁ < n₀ := by
    by_contra hle
    have hlt : q n₀ < q w₂ := hbeat n₀ (by omega) hn₀_D
    omega
  have hn₀_S : S n₀ := by
    refine ⟨hn₀_D, fun m hm hDm => ?_⟩
    have hm_mem : m ∈ cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hDm.1, by omega⟩, hDm⟩
    have hqm_le : q m ≤ qMax := Finset.le_max' img (q m) (Finset.mem_image_of_mem q hm_mem)
    have hqm_ne : q m ≠ qMax := fun heq => Nat.find_min hex hm ⟨hm_mem, heq⟩
    omega
  exact ⟨n₀, hn₀_gt, hn₀_le, hn₀_S, by omega⟩

private lemma nthPrime_prime (i : ℕ) : (nthPrime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nthPrime_pos (i : ℕ) : 0 < nthPrime i :=
  (nthPrime_prime i).pos

private lemma two_le_nthPrime (i : ℕ) : 2 ≤ nthPrime i :=
  (nthPrime_prime i).two_le

private lemma add_two_le_nthPrime (i : ℕ) : i + 2 ≤ nthPrime i := by
  induction i with
  | zero =>
    have h := two_le_nthPrime 0
    omega
  | succ i ih =>
    have hlt : nthPrime i < nthPrime (i + 1) := nthPrime_strictMono (Nat.lt_succ_self i)
    omega

private lemma primorialIdx_pos (K : ℕ) : 0 < primorialIdx K :=
  Finset.prod_pos fun i _ => nthPrime_pos i

private lemma primorialIdx_mono {j k : ℕ} (hjk : j ≤ k) : primorialIdx j ≤ primorialIdx k :=
  Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hjk)
    fun i _ _ => nthPrime_pos i

/-- Any finite set of `K` or more primes has product at least `primorialIdx K` and sum at least
`primeSumIdx K`. -/
private lemma nthPrime_le_sorted_primes' {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) :
    ∀ i (hi : i < (F.sort (· ≤ ·)).length),
      nthPrime i ≤ (F.sort (· ≤ ·)).get ⟨i, hi⟩ := by
  set L := F.sort (· ≤ ·)
  have hnd : L.Nodup := F.sort_nodup (· ≤ ·)
  have hpw : L.Pairwise (· ≤ ·) := F.pairwise_sort (· ≤ ·)
  intro i hi
  induction i with
  | zero =>
    have hmem : L.get ⟨0, hi⟩ ∈ F := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem L ⟨0, hi⟩)
    have hc : 0 < Nat.count Nat.Prime 3 := by
      rw [Nat.count_succ, if_pos Nat.prime_two]; omega
    have hle : nthPrime 0 < 3 := Nat.nth_lt_of_lt_count hc
    exact le_trans (by omega : nthPrime 0 ≤ 2) (hF _ hmem).two_le
  | succ i ih =>
    have hi' : i < L.length := Nat.lt_of_succ_lt hi
    have hprev : nthPrime i ≤ L.get ⟨i, hi'⟩ := ih hi'
    have hle : L.get ⟨i, hi'⟩ ≤ L.get ⟨i + 1, hi⟩ :=
      List.Pairwise.rel_get_of_lt hpw (Nat.lt_succ_self i)
    have hne : L.get ⟨i, hi'⟩ ≠ L.get ⟨i + 1, hi⟩ :=
      (List.Nodup.get_inj_iff hnd).not.mpr (by simp)
    set qNext := L.get ⟨i + 1, hi⟩
    have hmem : qNext ∈ F := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem L ⟨i + 1, hi⟩)
    have hpr : qNext.Prime := hF _ hmem
    have hci : Nat.count Nat.Prime (nthPrime i) = i :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
    have h1 : Nat.count Nat.Prime (nthPrime i + 1) = i + 1 := by
      rw [Nat.count_succ, if_pos (nthPrime_prime i), hci]
    have hc_le : i + 1 ≤ Nat.count Nat.Prime qNext :=
      h1 ▸ Nat.count_monotone Nat.Prime (by omega : nthPrime i + 1 ≤ qNext)
    have hc_lt : i + 1 < Nat.count Nat.Prime (qNext + 1) := by
      rw [Nat.count_succ, if_pos hpr]; omega
    have hlt_succ : nthPrime (i + 1) < qNext + 1 := Nat.nth_lt_of_lt_count hc_lt
    omega

private lemma primorialIdx_le_prod_primes {F : Finset ℕ} {K : ℕ}
    (hF : ∀ p ∈ F, p.Prime) (hK : K ≤ F.card) :
    primorialIdx K ≤ ∏ p ∈ F, p := by
  set L := F.sort (· ≤ ·)
  have hlen : L.length = F.card := Finset.length_sort (· ≤ ·)
  have hK' : K ≤ L.length := hlen ▸ hK
  have hnd : L.Nodup := F.sort_nodup (· ≤ ·)
  let fn : ℕ → ℕ := fun i => if h : i < L.length then L.get ⟨i, h⟩ else 0
  let G : Finset ℕ := (Finset.range K).image fn
  have hsub : G ⊆ F := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hiL : i < L.length := lt_of_lt_of_le (Finset.mem_range.mp hi) hK'
    dsimp only [fn]; rw [dif_pos hiL]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.get_mem L ⟨i, hiL⟩)
  have hinj : Set.InjOn fn (Finset.range K) := by
    intro i hi j hj hij
    have hiL : i < L.length := lt_of_lt_of_le (Finset.mem_range.mp hi) hK'
    have hjL : j < L.length := lt_of_lt_of_le (Finset.mem_range.mp hj) hK'
    dsimp only [fn] at hij; rw [dif_pos hiL, dif_pos hjL] at hij
    exact Fin.mk.inj ((List.Nodup.get_inj_iff hnd).mp hij)
  calc primorialIdx K
      = ∏ i ∈ Finset.range K, nthPrime i := rfl
    _ ≤ ∏ i ∈ Finset.range K, fn i := by
        refine Finset.prod_le_prod' fun i hi => ?_
        have hiL : i < L.length := lt_of_lt_of_le (Finset.mem_range.mp hi) hK'
        dsimp only [fn]; rw [dif_pos hiL]
        exact nthPrime_le_sorted_primes' hF i hiL
    _ = ∏ p ∈ G, p := (Finset.prod_image (f := id) hinj).symm
    _ ≤ ∏ p ∈ F, p :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => (hF p hp).pos

private lemma primeSumIdx_le_sum_primes {F : Finset ℕ} {K : ℕ}
    (hF : ∀ p ∈ F, p.Prime) (hK : K ≤ F.card) :
    primeSumIdx K ≤ ∑ p ∈ F, p := by
  set L := F.sort (· ≤ ·)
  have hlen : L.length = F.card := Finset.length_sort (· ≤ ·)
  have hK' : K ≤ L.length := hlen ▸ hK
  have hnd : L.Nodup := F.sort_nodup (· ≤ ·)
  let fn : ℕ → ℕ := fun i => if h : i < L.length then L.get ⟨i, h⟩ else 0
  let G : Finset ℕ := (Finset.range K).image fn
  have hsub : G ⊆ F := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hiL : i < L.length := lt_of_lt_of_le (Finset.mem_range.mp hi) hK'
    dsimp only [fn]; rw [dif_pos hiL]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.get_mem L ⟨i, hiL⟩)
  have hinj : Set.InjOn fn (Finset.range K) := by
    intro i hi j hj hij
    have hiL : i < L.length := lt_of_lt_of_le (Finset.mem_range.mp hi) hK'
    have hjL : j < L.length := lt_of_lt_of_le (Finset.mem_range.mp hj) hK'
    dsimp only [fn] at hij; rw [dif_pos hiL, dif_pos hjL] at hij
    exact Fin.mk.inj ((List.Nodup.get_inj_iff hnd).mp hij)
  calc primeSumIdx K
      = ∑ i ∈ Finset.range K, nthPrime i := rfl
    _ ≤ ∑ i ∈ Finset.range K, fn i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hiL : i < L.length := lt_of_lt_of_le (Finset.mem_range.mp hi) hK'
        dsimp only [fn]; rw [dif_pos hiL]
        exact nthPrime_le_sorted_primes' hF i hiL
    _ = ∑ p ∈ G, p := (Finset.sum_image (f := id) hinj).symm
    _ ≤ ∑ p ∈ F, p := Finset.sum_le_sum_of_subset hsub

/-- Any infinite divisibility chain along `a` forces `r + 1` distinct prime factors at step `r`
and bounds the primorial record count by `f r`. -/
private lemma divisibility_chain_bound [DecidablePred S] (hinf : (Set.ofPred S).Infinite)
    {f : ℕ → ℕ}
    (hf : StrictMono f) (hf0 : 1 ≤ f 0) (hdvd : ∀ r : ℕ, a (f r) ∣ a (f (r + 1))) (r : ℕ) :
    ((Finset.Ico 1 (primorialIdx (r + 1))).filter S).card < f r := by
  have hfpos : ∀ t, 1 ≤ f t := fun t => le_trans hf0 (hf.monotone (Nat.zero_le t))
  have ha_S : ∀ t, S (a (f t)) := fun t => by
    simpa only [a] using Nat.nth_mem_of_infinite hinf (f t - 1)
  have ha_lt : ∀ t, a (f t) < a (f (t + 1)) := fun t => by
    have h1 := hfpos t
    have h2 : f t < f (t + 1) := hf (Nat.lt_succ_self t)
    exact Nat.nth_strictMono hinf (by omega : f t - 1 < f (t + 1) - 1)
  have hcard : ∀ t, t + 1 ≤ (a (f t)).primeFactors.card := by
    intro t
    induction t with
    | zero =>
      obtain ⟨p, hp⟩ := primeFactors_nonempty_of_two_le (ha_S 0).1.1
      exact Finset.card_pos.mpr ⟨p, hp⟩
    | succ t ih =>
      have hSt := ha_S t
      have hSt1 := ha_S (t + 1)
      have hpos1 : (a (f (t + 1))) ≠ 0 := by have := hSt1.1.1; omega
      have hsub : (a (f t)).primeFactors ⊆ (a (f (t + 1))).primeFactors :=
        Nat.primeFactors_mono (hdvd t) hpos1
      have hne : (a (f t)).primeFactors ≠ (a (f (t + 1))).primeFactors := by
        intro heq
        have heq_rad : rad (a (f t)) = rad (a (f (t + 1))) := by simp only [rad, heq]
        rw [rad_eq_of_D_and_S hSt, rad_eq_of_D_and_S hSt1] at heq_rad
        exact absurd heq_rad (ha_lt t).ne
      have hssub : (a (f t)).primeFactors ⊂ (a (f (t + 1))).primeFactors :=
        lt_of_le_of_ne hsub hne
      have hlt_c := Finset.card_lt_card hssub
      omega
  have hprim_le : primorialIdx (r + 1) ≤ a (f r) := by
    rw [← rad_eq_of_D_and_S (ha_S r)]
    exact primorialIdx_le_prod_primes (fun _ hp => Nat.prime_of_mem_primeFactors hp) (hcard r)
  have hsub_range : (Finset.Ico 1 (primorialIdx (r + 1))).filter S ⊆
      (Finset.range (a (f r))).filter S := by
    intro x hx
    obtain ⟨hxico, hxS⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hxico).2
      hprim_le), hxS⟩
  have hcnt : ((Finset.range (a (f r))).filter S).card = f r - 1 := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite hinf (f r - 1)
  have hle : ((Finset.Ico 1 (primorialIdx (r + 1))).filter S).card ≤ f r - 1 :=
    hcnt ▸ Finset.card_le_card hsub_range
  have hfr := hfpos r
  omega

/-! ### Section 2: Elementary dyadic Chebyshev bounds and prime-index estimates -/

private def dyadicPrimes (x : ℕ) : Finset ℕ :=
  (Finset.Ioc x (2 * x)).filter Nat.Prime

private lemma mem_dyadicPrimes {x p : ℕ} :
    p ∈ dyadicPrimes x ↔ (x < p ∧ p ≤ 2 * x) ∧ p.Prime := by
  simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_Ioc]

/-- Elementary factorization upper bound on `x.centralBinom` keeping the contribution of primes in
`(x, 2x]`. -/
private lemma centralBinom_le_mul_dyadic {x : ℕ} (hx : 2 < x) :
    x.centralBinom ≤
      (2 * x) ^ Nat.sqrt (2 * x) * 4 ^ (2 * x / 3) * (2 * x) ^ (dyadicPrimes x).card := by
  have hx0 : 0 < x := by omega
  have h2x1 : 1 ≤ 2 * x := by omega
  let f : ℕ → ℕ := fun p => p ^ x.centralBinom.factorization p
  let A : Finset ℕ := (Finset.range (2 * x / 3 + 1)).filter Nat.Prime
  have hcb : x.centralBinom = (∏ p ∈ A, f p) * ∏ p ∈ dyadicPrimes x, f p := by
    have hdisj : Disjoint A (dyadicPrimes x) := by
      rw [Finset.disjoint_left]
      intro p hpA hpD
      have h1 : p < 2 * x / 3 + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hpA).1
      have h2 : x < p := (mem_dyadicPrimes.mp hpD).1.1
      omega
    rw [← Finset.prod_union hdisj, ← x.prod_pow_factorization_centralBinom]
    refine (Finset.prod_subset ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_union.mp hp with hpA | hpD
      · have h1 : p < 2 * x / 3 + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hpA).1
        exact Finset.mem_range.mpr (by omega)
      · have h1 : p ≤ 2 * x := (mem_dyadicPrimes.mp hpD).1.2
        exact Finset.mem_range.mpr (by omega)
    · intro p hp hnot
      have hple : p ≤ 2 * x := by have := Finset.mem_range.mp hp; omega
      by_cases hpr : p.Prime
      · have hnotA : ¬ p < 2 * x / 3 + 1 := fun h =>
          hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hpr⟩))
        have hnotD : ¬ x < p := fun h =>
          hnot (Finset.mem_union_right _ (mem_dyadicPrimes.mpr ⟨⟨h, hple⟩, hpr⟩))
        have hpx : p ≤ x := by omega
        have h3p : 2 * x < 3 * p := by omega
        change p ^ x.centralBinom.factorization p = 1
        rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hx hpx h3p, pow_zero]
      · change p ^ x.centralBinom.factorization p = 1
        rw [Nat.factorization_eq_zero_of_not_prime x.centralBinom hpr, pow_zero]
  rw [hcb]
  refine Nat.mul_le_mul ?_ ?_
  · rw [← Finset.prod_filter_mul_prod_filter_not A (· ≤ Nat.sqrt (2 * x))]
    refine Nat.mul_le_mul ?_ ?_
    · calc ∏ p ∈ A.filter (· ≤ Nat.sqrt (2 * x)), f p
          ≤ ∏ _p ∈ A.filter (· ≤ Nat.sqrt (2 * x)), (2 * x) :=
            Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
        _ = (2 * x) ^ (A.filter (· ≤ Nat.sqrt (2 * x))).card := Finset.prod_const _
        _ ≤ (2 * x) ^ Nat.sqrt (2 * x) := by
            refine Nat.pow_le_pow_right h2x1 ?_
            have hsub : A.filter (· ≤ Nat.sqrt (2 * x)) ⊆ Finset.Icc 1 (Nat.sqrt (2 * x)) := by
              intro p hp
              obtain ⟨hpA, hps⟩ := Finset.mem_filter.mp hp
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hpA).2.pos, hps⟩
            simpa using Finset.card_le_card hsub
    · calc ∏ p ∈ A.filter (fun p => ¬ p ≤ Nat.sqrt (2 * x)), f p
          ≤ ∏ p ∈ A.filter (fun p => ¬ p ≤ Nat.sqrt (2 * x)), p := by
            refine Finset.prod_le_prod' fun p hp => ?_
            obtain ⟨hpA, hps⟩ := Finset.mem_filter.mp hp
            have hpr : p.Prime := (Finset.mem_filter.mp hpA).2
            have hf1 : x.centralBinom.factorization p ≤ 1 :=
              Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hps))
            exact le_trans (Nat.pow_le_pow_right hpr.pos hf1) (pow_one p).le
        _ ≤ ∏ p ∈ A, p :=
            Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
              fun p hp _ => (Finset.mem_filter.mp hp).2.pos
        _ ≤ 4 ^ (2 * x / 3) := primorial_le_four_pow (2 * x / 3)
  · calc ∏ p ∈ dyadicPrimes x, f p
        ≤ ∏ _p ∈ dyadicPrimes x, (2 * x) :=
          Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
      _ = (2 * x) ^ (dyadicPrimes x).card := Finset.prod_const _

private lemma three_mul_log_sqrt_le_pow :
    ∀ b : ℕ, 14 ≤ b → 3 * (b + 3) * (2 ^ ((b + 3) / 2) + 1) ≤ 2 ^ b := by
  intro b hb
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hsmall : b ≤ 17
    · interval_cases b <;> norm_num
    · have hrec := ih (b - 2) (by omega) (by omega)
      have hdiv : (b + 3) / 2 = (b - 2 + 3) / 2 + 1 := by omega
      have hpow : 2 ^ b = 4 * 2 ^ (b - 2) := by
        calc 2 ^ b = 2 ^ (b - 2) * 2 ^ 2 := by rw [← pow_add]; congr 1; omega
          _ = 4 * 2 ^ (b - 2) := by ring
      rw [hdiv, pow_succ, hpow]
      set u := 2 ^ ((b - 2 + 3) / 2)
      have hu : 1 ≤ u := Nat.one_le_pow _ _ (by omega)
      have h1 : 3 * (b + 3) * (u * 2 + 1) ≤ 4 * (3 * (b - 2 + 3) * (u + 1)) := by
        have h2 : 3 * (b + 3) ≤ 2 * (3 * (b - 2 + 3)) := by omega
        have h3 : u * 2 + 1 ≤ 2 * (u + 1) := by omega
        calc 3 * (b + 3) * (u * 2 + 1)
            ≤ (2 * (3 * (b - 2 + 3))) * (2 * (u + 1)) := Nat.mul_le_mul h2 h3
          _ = 4 * (3 * (b - 2 + 3) * (u + 1)) := by ring
      exact le_trans h1 (Nat.mul_le_mul_left 4 hrec)

/-- Elementary dyadic Chebyshev lower bound: for all `x ≥ 16384`, the interval `(x, 2x]` contains
at least `x / (3 (⌊log₂(2x)⌋ + 1))` primes. -/
private lemma dyadicPrimes_card_lower {x : ℕ} (hx : 16384 ≤ x) :
    x ≤ 3 * (Nat.log 2 (2 * x) + 1) * (dyadicPrimes x).card := by
  set b := Nat.log 2 x
  set L := Nat.log 2 (2 * x) + 1
  set c := (dyadicPrimes x).card
  have hb13 : 14 ≤ b := by
    have := Nat.log_mono_right (b := 2) hx
    have h14 : Nat.log 2 16384 = 14 := by
      rw [show (16384 : ℕ) = 2 ^ 14 by norm_num, Nat.log_pow (by omega)]
    omega
  have hxb : 2 ^ b ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hxlt : x < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by omega) x
  have h2xL : 2 * x ≤ 2 ^ L := le_of_lt (Nat.lt_pow_succ_log_self (by omega) (2 * x))
  have hLb : L ≤ b + 2 := by
    have : 2 * x < 2 ^ (b + 2) := by rw [pow_succ]; omega
    have hlog : Nat.log 2 (2 * x) < b + 2 :=
      (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr this
    omega
  have hsqrt : Nat.sqrt (2 * x) ≤ 2 ^ ((b + 3) / 2) := by
    refine Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr ?_)
    have h1 : 2 * x < 2 ^ (b + 2) := by rw [pow_succ]; omega
    have h2 : 2 ^ (b + 2) ≤ (2 ^ ((b + 3) / 2)) ^ 2 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (2 ^ ((b + 3) / 2)) ^ 2 ≤ (2 ^ ((b + 3) / 2) + 1) ^ 2 :=
      Nat.pow_le_pow_left (Nat.le_succ _) 2
    exact lt_of_lt_of_le h1 (le_trans h2 h3)
  have h4 : 2 ^ (2 * x) < 2 ^ (L + L * Nat.sqrt (2 * x) + 2 * (2 * x / 3) + L * c) := by
    have hlow : 4 ^ x < x * x.centralBinom := Nat.four_pow_lt_mul_centralBinom x (by omega)
    have hcb := centralBinom_le_mul_dyadic (by omega : 2 < x)
    calc 2 ^ (2 * x)
        = 4 ^ x := by rw [pow_mul]; norm_num
      _ < x * x.centralBinom := hlow
      _ ≤ 2 ^ L * ((2 ^ L) ^ Nat.sqrt (2 * x) * 4 ^ (2 * x / 3) * (2 ^ L) ^ c) := by
          refine Nat.mul_le_mul (by omega) (le_trans hcb ?_)
          exact Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.pow_le_pow_left h2xL _) le_rfl)
            (Nat.pow_le_pow_left h2xL _)
      _ = 2 ^ (L + L * Nat.sqrt (2 * x) + 2 * (2 * x / 3) + L * c) := by
          rw [show (4 : ℕ) ^ (2 * x / 3) = 2 ^ (2 * (2 * x / 3)) by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]]
          simp only [← pow_mul, ← pow_add]
          ring_nf
  have hexp : 2 * x < L + L * Nat.sqrt (2 * x) + 2 * (2 * x / 3) + L * c :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h4
  have hrem : 3 * L * (Nat.sqrt (2 * x) + 1) ≤ x := by
    calc 3 * L * (Nat.sqrt (2 * x) + 1)
        ≤ 3 * (b + 3) * (2 ^ ((b + 3) / 2) + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ 2 ^ b := three_mul_log_sqrt_le_pow b hb13
      _ ≤ x := hxb
  have hLdist : L + L * Nat.sqrt (2 * x) = L * (Nat.sqrt (2 * x) + 1) := by ring
  have h3 : 2 * x < 3 * (L * (Nat.sqrt (2 * x) + 1)) + 3 * (L * c) := by omega
  linarith

private lemma dyadicPrimes_card_ge_div {x : ℕ} (hx : 16384 ≤ x) :
    x / (4 * Nat.log 2 x) ≤ (dyadicPrimes x).card := by
  have h := dyadicPrimes_card_lower hx
  have hb : 14 ≤ Nat.log 2 x := by
    have := Nat.log_mono_right (b := 2) hx
    have h14 : Nat.log 2 16384 = 14 := by
      rw [show (16384 : ℕ) = 2 ^ 14 by norm_num, Nat.log_pow (by omega)]
    omega
  have hlog2 : Nat.log 2 (2 * x) = Nat.log 2 x + 1 := by
    rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
  have hle : 3 * (Nat.log 2 (2 * x) + 1) ≤ 4 * Nat.log 2 x := by omega
  have h' : x ≤ 4 * Nat.log 2 x * (dyadicPrimes x).card :=
    le_trans h (Nat.mul_le_mul_right _ hle)
  exact Nat.div_le_of_le_mul h'

private lemma log_mul_sqrt_le_pow :
    ∀ b : ℕ, 6 ≤ b → b * 2 ^ ((b + 2) / 2) ≤ 2 * 2 ^ b := by
  intro b hb
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hsmall : b ≤ 8
    · interval_cases b <;> norm_num
    · have hrec := ih (b - 2) (by omega) (by omega)
      have hdiv : (b + 2) / 2 = (b - 2 + 2) / 2 + 1 := by omega
      have hpow : 2 ^ b = 4 * 2 ^ (b - 2) := by
        calc 2 ^ b = 2 ^ (b - 2) * 2 ^ 2 := by rw [← pow_add]; congr 1; omega
          _ = 4 * 2 ^ (b - 2) := by ring
      rw [hdiv, pow_succ, hpow]
      have h1 : b ≤ 2 * (b - 2) := by omega
      calc b * (2 ^ ((b - 2 + 2) / 2) * 2)
          ≤ (2 * (b - 2)) * (2 ^ ((b - 2 + 2) / 2) * 2) := Nat.mul_le_mul_right _ h1
        _ = 4 * ((b - 2) * 2 ^ ((b - 2 + 2) / 2)) := by ring
        _ ≤ 4 * (2 * 2 ^ (b - 2)) := Nat.mul_le_mul_left 4 hrec
        _ = 2 * (4 * 2 ^ (b - 2)) := by ring

/-- Elementary Chebyshev upper bound: for `x ≥ 64`, `π(x) ≤ 7 x / ⌊log₂ x⌋`. -/
private lemma primes_le_card_upper {x : ℕ} (hx : 64 ≤ x) :
    Nat.log 2 x * ((Finset.range (x + 1)).filter Nat.Prime).card ≤ 8 * x := by
  set b := Nat.log 2 x
  have hb6 : 6 ≤ b := by
    have := Nat.log_mono_right hx (b := 2)
    have h6 : Nat.log 2 64 = 6 := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, Nat.log_pow (by omega)]
    omega
  have hxb : 2 ^ b ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hxlt : x < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by omega) x
  set s := Nat.sqrt x
  let P := (Finset.range (x + 1)).filter Nat.Prime
  let P₁ := P.filter (· ≤ s)
  let P₂ := P.filter (fun p => ¬ p ≤ s)
  have hsplit : P.card = P₁.card + P₂.card :=
    (Finset.card_filter_add_card_filter_not (· ≤ s)).symm
  have hP₁ : P₁.card ≤ s := by
    have hsub : P₁ ⊆ Finset.Icc 1 s := fun p hp => by
      obtain ⟨hpP, hps⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hpP).2.pos, hps⟩
    simpa using Finset.card_le_card hsub
  have hs_ge : 2 ^ (b / 2) ≤ s := by
    refine Nat.le_sqrt.mpr ?_
    rw [← sq, ← pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hxb
  have hs_le : s ≤ 2 ^ ((b + 2) / 2) := by
    refine Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr ?_)
    have h2 : 2 ^ (b + 1) ≤ (2 ^ ((b + 2) / 2)) ^ 2 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    exact lt_of_lt_of_le hxlt (le_trans h2 (Nat.pow_le_pow_left (Nat.le_succ _) 2))
  have hpow : 2 ^ ((b / 2) * P₂.card) ≤ 2 ^ (2 * x) := by
    calc 2 ^ ((b / 2) * P₂.card)
        = (2 ^ (b / 2)) ^ P₂.card := pow_mul 2 (b / 2) P₂.card
      _ ≤ ∏ p ∈ P₂, p := by
          rw [← Finset.prod_const]
          refine Finset.prod_le_prod' fun p hp => ?_
          have hgt : s < p := not_le.mp (Finset.mem_filter.mp hp).2
          omega
      _ ≤ ∏ p ∈ P, p :=
          Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
            fun p hp _ => (Finset.mem_filter.mp hp).2.pos
      _ ≤ 4 ^ x := primorial_le_four_pow x
      _ = 2 ^ (2 * x) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hP₂_exp : (b / 2) * P₂.card ≤ 2 * x :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
  have hP₂ : b * P₂.card ≤ 6 * x := by
    have : b ≤ 3 * (b / 2) := by omega
    calc b * P₂.card ≤ 3 * ((b / 2) * P₂.card) := by
          simpa [mul_assoc] using Nat.mul_le_mul_right P₂.card this
      _ ≤ 3 * (2 * x) := Nat.mul_le_mul_left 3 hP₂_exp
      _ = 6 * x := by ring
  have hP₁' : b * P₁.card ≤ 2 * x := by
    calc b * P₁.card ≤ b * s := Nat.mul_le_mul_left b hP₁
      _ ≤ b * 2 ^ ((b + 2) / 2) := Nat.mul_le_mul_left b hs_le
      _ ≤ 2 * 2 ^ b := log_mul_sqrt_le_pow b hb6
      _ ≤ 2 * x := Nat.mul_le_mul_left 2 hxb
  rw [hsplit, mul_add]
  omega

private lemma nthPrime_lower {m : ℕ} (hm : 64 ≤ m) :
    m * Nat.log 2 m ≤ 8 * nthPrime m := by
  set p := nthPrime m
  have hpm : m ≤ p := by have := add_two_le_nthPrime m; omega
  have hp64 : 64 ≤ p := by omega
  have hcnt : m + 1 = ((Finset.range (p + 1)).filter Nat.Prime).card := by
    rw [← Nat.count_eq_card_filter_range, Nat.count_succ, if_pos (nthPrime_prime m)]
    have hc : Nat.count Nat.Prime p = m :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime m
    rw [hc]
  have hup := primes_le_card_upper hp64
  rw [← hcnt] at hup
  have hlog : Nat.log 2 m ≤ Nat.log 2 p := Nat.log_mono_right hpm
  calc m * Nat.log 2 m ≤ Nat.log 2 p * (m + 1) := by
        rw [mul_comm m]; exact Nat.mul_le_mul hlog (by omega)
    _ ≤ 8 * p := hup

private lemma nthPrime_upper {m : ℕ} (hm : 1024 ≤ m) :
    nthPrime m ≤ 24 * m * Nat.log 2 m := by
  set b := Nat.log 2 m
  have hb10 : 10 ≤ b := by
    have := Nat.log_mono_right hm (b := 2)
    have h10 : Nat.log 2 1024 = 10 := by
      rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.log_pow (by omega)]
    omega
  set x := 12 * m * b
  have hx : 16384 ≤ x := by
    have : 12 * 1024 * 10 ≤ 12 * m * b :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 12 hm) hb10
    omega
  have hd := dyadicPrimes_card_lower hx
  have hlt_pow : 2 * x < 2 ^ (3 * b - 1) := by
    have hm_lt : m < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by omega) m
    have hb_lt : 24 * b < 2 ^ (2 * b - 2) := by
      have h1 : b + 5 ≤ 2 * b - 2 := by omega
      have h2 : 24 * b < 2 ^ (b + 5) := by
        rw [pow_add]
        have : b < 2 ^ b := Nat.lt_two_pow_self
        have : (2 ^ 5 : ℕ) = 32 := by norm_num
        omega
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) h1)
    calc 2 * x = m * (24 * b) := by ring
      _ < 2 ^ (b + 1) * 2 ^ (2 * b - 2) :=
          Nat.mul_lt_mul_of_lt_of_le hm_lt hb_lt.le (by positivity)
      _ = 2 ^ (3 * b - 1) := by rw [← pow_add]; congr 1; omega
  have hlog : Nat.log 2 (2 * x) + 1 ≤ 3 * b - 1 := by
    have := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt_pow
    omega
  have hcard : m < (dyadicPrimes x).card := by
    by_contra hle
    push Not at hle
    have h1 : 3 * (Nat.log 2 (2 * x) + 1) * (dyadicPrimes x).card ≤ 3 * (3 * b - 1) * m :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 hlog) hle
    have h2 : 12 * m * b ≤ 3 * (3 * b - 1) * m := le_trans hd h1
    have h3 : 3 * (3 * b - 1) < 12 * b := by omega
    have h4 : 3 * (3 * b - 1) * m < 12 * b * m := Nat.mul_lt_mul_of_pos_right h3 (by omega)
    linarith
  have hsub : dyadicPrimes x ⊆ (Finset.range (2 * x + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨⟨_, h2⟩, hpr⟩ := mem_dyadicPrimes.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
  have hcnt : m < Nat.count Nat.Prime (2 * x + 1) := by
    rw [Nat.count_eq_card_filter_range]
    exact lt_of_lt_of_le hcard (Finset.card_le_card hsub)
  have hnth : nthPrime m < 2 * x + 1 := Nat.nth_lt_of_lt_count hcnt
  have : 2 * x = 24 * m * b := by ring
  omega

private lemma primeSumIdx_lower {m : ℕ} (hm : 128 ≤ m) :
    m ^ 2 * Nat.log 2 m ≤ 64 * primeSumIdx m := by
  have hm2 : 64 ≤ m / 2 := by omega
  have hsub : ∑ i ∈ Finset.Ico (m / 2) m, nthPrime i ≤ primeSumIdx m := by
    refine Finset.sum_le_sum_of_subset fun i hi => ?_
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  have hcard : m ≤ 2 * (Finset.Ico (m / 2) m).card := by rw [Nat.card_Ico]; omega
  have hp : (m / 2) * Nat.log 2 (m / 2) ≤ 8 * nthPrime (m / 2) := nthPrime_lower hm2
  have hlog : Nat.log 2 m ≤ Nat.log 2 (m / 2) + 1 := by
    have h2m : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hpos : 1 ≤ Nat.log 2 m := Nat.log_pos (by omega) (by omega)
    have hpow : 2 ^ (Nat.log 2 m - 1) ≤ m / 2 := by
      have : 2 * 2 ^ (Nat.log 2 m - 1) = 2 ^ Nat.log 2 m := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      omega
    have hle := Nat.le_log_of_pow_le (by omega : 1 < 2) hpow
    omega
  have hb7 : 7 ≤ Nat.log 2 m := by
    have := Nat.log_mono_right hm (b := 2)
    have h7 : Nat.log 2 128 = 7 := by
      rw [show (128 : ℕ) = 2 ^ 7 by norm_num, Nat.log_pow (by omega)]
    omega
  have hsum : (Finset.Ico (m / 2) m).card * nthPrime (m / 2) ≤ primeSumIdx m := by
    refine le_trans ?_ hsub
    have : (Finset.Ico (m / 2) m).card * nthPrime (m / 2) =
        ∑ _i ∈ Finset.Ico (m / 2) m, nthPrime (m / 2) := by simp
    rw [this]
    exact Finset.sum_le_sum fun i hi => nthPrime_strictMono.monotone (Finset.mem_Ico.mp hi).1
  have h2 : m * Nat.log 2 m ≤ 24 * nthPrime (m / 2) := by
    have h17 : 8 * m ≤ 17 * (m / 2) := by omega
    have hlog' : 17 * Nat.log 2 m ≤ 24 * Nat.log 2 (m / 2) := by omega
    have h8 : 8 * (m * Nat.log 2 m) ≤ 24 * (8 * nthPrime (m / 2)) := by
      calc 8 * (m * Nat.log 2 m) = (8 * m) * Nat.log 2 m := by ring
        _ ≤ (17 * (m / 2)) * Nat.log 2 m := Nat.mul_le_mul_right _ h17
        _ = (m / 2) * (17 * Nat.log 2 m) := by ring
        _ ≤ (m / 2) * (24 * Nat.log 2 (m / 2)) := Nat.mul_le_mul_left _ hlog'
        _ = 24 * ((m / 2) * Nat.log 2 (m / 2)) := by ring
        _ ≤ 24 * (8 * nthPrime (m / 2)) := Nat.mul_le_mul_left 24 hp
    omega
  calc m ^ 2 * Nat.log 2 m
      = m * (m * Nat.log 2 m) := by ring
    _ ≤ (2 * (Finset.Ico (m / 2) m).card) * (24 * nthPrime (m / 2)) :=
        Nat.mul_le_mul hcard h2
    _ = 48 * ((Finset.Ico (m / 2) m).card * nthPrime (m / 2)) := by ring
    _ ≤ 48 * primeSumIdx m := Nat.mul_le_mul_left 48 hsum
    _ ≤ 64 * primeSumIdx m := by omega

private lemma primeSumIdx_upper {m : ℕ} (hm : 1024 ≤ m) :
    primeSumIdx m ≤ 24 * m ^ 2 * Nat.log 2 m := by
  calc primeSumIdx m
      = ∑ i ∈ Finset.range m, nthPrime i := rfl
    _ ≤ ∑ _i ∈ Finset.range m, nthPrime m :=
        Finset.sum_le_sum fun i hi =>
          nthPrime_strictMono.monotone (Finset.mem_range.mp hi).le
    _ = m * nthPrime m := by simp
    _ ≤ m * (24 * m * Nat.log 2 m) := Nat.mul_le_mul_left m (nthPrime_upper hm)
    _ = 24 * m ^ 2 * Nat.log 2 m := by ring

private lemma primeSumIdx_mono {j k : ℕ} (hjk : j ≤ k) : primeSumIdx j ≤ primeSumIdx k :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hjk)

private lemma three_mul_primeSumIdx_le (h : ℕ) : 3 * primeSumIdx h ≤ primeSumIdx (3 * h) := by
  have h1 : primeSumIdx h ≤ ∑ i ∈ Finset.range h, nthPrime (h + i) :=
    Finset.sum_le_sum fun i _ => nthPrime_strictMono.monotone (by omega)
  have h2 : primeSumIdx h ≤ ∑ i ∈ Finset.range h, nthPrime (2 * h + i) :=
    Finset.sum_le_sum fun i _ => nthPrime_strictMono.monotone (by omega)
  have hsplit : primeSumIdx (3 * h) = primeSumIdx h +
      (∑ i ∈ Finset.range h, nthPrime (h + i)) +
      (∑ i ∈ Finset.range h, nthPrime (2 * h + i)) := by
    simp only [primeSumIdx]
    rw [show 3 * h = 2 * h + h by ring, Finset.sum_range_add,
      show 2 * h = h + h by ring, Finset.sum_range_add]
  omega

private lemma primorialIdx_ge_half_pow (k : ℕ) : (k / 2) ^ (k / 2) ≤ primorialIdx k := by
  have hsub : ∏ i ∈ Finset.Ico (k / 2) k, nthPrime i ≤ primorialIdx k :=
    Finset.prod_le_prod_of_subset_of_one_le'
      (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
      fun i _ _ => nthPrime_pos i
  have hcard : k / 2 ≤ (Finset.Ico (k / 2) k).card := by rw [Nat.card_Ico]; omega
  rcases Nat.eq_zero_or_pos (k / 2) with h0 | hpos
  · rw [h0, pow_zero]; exact primorialIdx_pos k
  · calc (k / 2) ^ (k / 2)
        ≤ (k / 2) ^ (Finset.Ico (k / 2) k).card := Nat.pow_le_pow_right hpos hcard
      _ = ∏ _i ∈ Finset.Ico (k / 2) k, (k / 2) := (Finset.prod_const _).symm
      _ ≤ ∏ i ∈ Finset.Ico (k / 2) k, nthPrime i :=
          Finset.prod_le_prod' fun i hi =>
            le_trans (Finset.mem_Ico.mp hi).1 (le_trans (by omega) (add_two_le_nthPrime i))
      _ ≤ primorialIdx k := hsub

private lemma two_pow_le_primorialIdx (k : ℕ) : 2 ^ k ≤ primorialIdx k := by
  calc 2 ^ k = ∏ _i ∈ Finset.range k, 2 := by simp
    _ ≤ ∏ i ∈ Finset.range k, nthPrime i := Finset.prod_le_prod' fun i _ => two_le_nthPrime i

private lemma primorialIdx_le_four_pow (k : ℕ) : primorialIdx k ≤ 4 ^ nthPrime k := by
  refine le_trans ?_ (primorial_le_four_pow (nthPrime k))
  let G : Finset ℕ := (Finset.range k).image nthPrime
  have hinj : Set.InjOn nthPrime (Finset.range k) :=
    fun _ _ _ _ h => nthPrime_strictMono.injective h
  have hpeq : ∏ p ∈ G, p = primorialIdx k := Finset.prod_image (f := id) hinj
  rw [← hpeq]
  refine Finset.prod_le_prod_of_subset_of_one_le' ?_ fun p hp _ =>
    (Finset.mem_filter.mp hp).2.pos
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (nthPrime_strictMono.monotone (Finset.mem_range.mp hi).le)),
    nthPrime_prime i⟩

/-! ### Section 3: Sharp universal upper bound on the quotient `q(n)` -/

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have h2 : (5 / 6 : ℝ) ^ 6 * Real.exp 1 ≤ 1 := by
    calc (5 / 6 : ℝ) ^ 6 * Real.exp 1
        ≤ Real.exp (-1 / 6) ^ 6 * Real.exp 1 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h1 6) (Real.exp_nonneg 1)
      _ = Real.exp ((6 : ℕ) * (-1 / 6 : ℝ) + 1) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ = 1 := by norm_num
  linarith [Real.exp_pos 1]

private def cQuot : ℕ := 1000000

private lemma log2_ge_20_of_ge {m : ℕ} (hm : 2 ^ 20 ≤ m) : 20 ≤ Nat.log 2 m := by
  simpa only [Nat.log_pow (by omega : 1 < 2)] using Nat.log_mono_right (b := 2) hm

/-- Near-primorial universal quotient bound: whenever `m ≥ 2 ^ 20` and `w ≥ P_{⌊m/2⌋}`, every
`D`-number `n ≤ w` satisfies `q n * S_m ≤ cQuot * w`. -/
private lemma quotient_le_near_primorial {m w n : ℕ} (hm : 2 ^ 20 ≤ m)
    (hw : primorialIdx (m / 2) ≤ w) (hn : n ≤ w) (hD : D n) :
    q n * primeSumIdx m ≤ cQuot * w := by
  have hr_le : rad n ≤ w := le_trans (rad_le_of_pos (by have := hD.1; omega)) hn
  have hmul : q n * sopf n = rad n := mul_q_eq_rad_of_D hD
  by_cases hcard : m / 16 ≤ n.primeFactors.card
  · have hs_ge : primeSumIdx (m / 16) ≤ sopf n :=
      primeSumIdx_le_sum_primes (fun _ hp => Nat.prime_of_mem_primeFactors hp) hcard
    have hm16 : 128 ≤ m / 16 := by omega
    have hlow := primeSumIdx_lower hm16
    have hup := primeSumIdx_upper (by omega : 1024 ≤ m)
    have hb20 : 20 ≤ Nat.log 2 m := log2_ge_20_of_ge hm
    have hlog16 : Nat.log 2 m ≤ 2 * Nat.log 2 (m / 16) := by
      have hpow : 2 ^ (Nat.log 2 m - 4) ≤ m / 16 := by
        have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
        have h2 : 16 * 2 ^ (Nat.log 2 m - 4) = 2 ^ Nat.log 2 m := by
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add,
            show 4 + (Nat.log 2 m - 4) = Nat.log 2 m by omega]
        omega
      have := Nat.le_log_of_pow_le (by omega : 1 < 2) hpow
      omega
    have hratio : primeSumIdx m ≤ cQuot * primeSumIdx (m / 16) := by
      have h1 : m ≤ 17 * (m / 16) := by omega
      have h2 : m ^ 2 ≤ 289 * (m / 16) ^ 2 := by nlinarith
      have h3 : 24 * m ^ 2 * Nat.log 2 m ≤ 24 * 289 * 2 * ((m / 16) ^ 2 * Nat.log 2 (m / 16)) := by
        nlinarith
      have h4 : 24 * 289 * 2 * 64 ≤ cQuot := by simp only [cQuot]; norm_num
      nlinarith
    calc q n * primeSumIdx m
        ≤ q n * (cQuot * primeSumIdx (m / 16)) := Nat.mul_le_mul_left _ hratio
      _ ≤ q n * (cQuot * sopf n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs_ge)
      _ = cQuot * (q n * sopf n) := by ring
      _ = cQuot * rad n := by rw [hmul]
      _ ≤ cQuot * w := Nat.mul_le_mul_left _ hr_le
  · push Not at hcard
    by_cases hs : primeSumIdx m ≤ sopf n
    · calc q n * primeSumIdx m
          ≤ q n * sopf n := Nat.mul_le_mul_left _ hs
        _ = rad n := hmul
        _ ≤ w := hr_le
        _ ≤ cQuot * w := Nat.le_mul_of_pos_left w (by simp [cQuot])
    · push Not at hs
      have hSm_pos : 1 ≤ primeSumIdx m :=
        lt_of_lt_of_le (nthPrime_pos 0)
          (Finset.single_le_sum (f := nthPrime) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega)))
      have hrad_pow : rad n ≤ primeSumIdx m ^ (m / 16) := by
        calc rad n
            = ∏ p ∈ n.primeFactors, p := rfl
          _ ≤ ∏ _p ∈ n.primeFactors, primeSumIdx m :=
              Finset.prod_le_prod' fun p hp =>
                le_trans (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hp) hs.le
          _ = primeSumIdx m ^ n.primeFactors.card := Finset.prod_const _
          _ ≤ primeSumIdx m ^ (m / 16) := Nat.pow_le_pow_right hSm_pos hcard.le
      have hSm_cube : primeSumIdx m ≤ m ^ 3 := by
        have hup := primeSumIdx_upper (by omega : 1024 ≤ m)
        have hlog : 24 * Nat.log 2 m ≤ m := by
          set b := Nat.log 2 m
          have hb20 : 20 ≤ b := by
            have := Nat.log_mono_right hm (b := 2)
            rw [Nat.log_pow (by omega)] at this
            exact this
          have hmb : 2 ^ b ≤ m := Nat.pow_log_le_self 2 (by omega)
          have h24 : 24 * b ≤ 2 ^ b := by
            have : b < 2 ^ (b - 5) := by
              have hrec : ∀ t : ℕ, 20 ≤ t → t < 2 ^ (t - 5) := by
                intro t ht
                induction t, ht using Nat.le_induction with
                | base => norm_num
                | succ t ht ih =>
                  rw [show t + 1 - 5 = (t - 5) + 1 by omega, pow_succ]
                  omega
              exact hrec b hb20
            have h32 : 32 * 2 ^ (b - 5) = 2 ^ b := by
              rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add,
                show 5 + (b - 5) = b by omega]
            omega
          exact le_trans h24 hmb
        calc primeSumIdx m ≤ 24 * m ^ 2 * Nat.log 2 m := hup
          _ = m ^ 2 * (24 * Nat.log 2 m) := by ring
          _ ≤ m ^ 2 * m := Nat.mul_le_mul_left _ hlog
          _ = m ^ 3 := by ring
      have hpow_le : primeSumIdx m ^ (m / 16 + 1) ≤ primorialIdx (m / 2) := by
        set b := Nat.log 2 m
        have hb20 : 20 ≤ b := by
          have := Nat.log_mono_right hm (b := 2)
          rw [Nat.log_pow (by omega)] at this
          exact this
        have hxb : 2 ^ b ≤ m := Nat.pow_log_le_self 2 (by omega)
        have hxlt : m < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by omega) m
        have hm4 : 2 ^ (b - 3) ≤ m / 2 / 2 := by
          have : 8 * 2 ^ (b - 3) = 2 ^ b := by
            rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, show 3 + (b - 3) = b by omega]
          omega
        have hexp : 3 * (b + 1) * (m / 16 + 1) ≤ (b - 3) * (m / 2 / 2) := by
          have h3 : 27 * (m / 16 + 1) ≤ 7 * (m / 2 / 2) := by omega
          have h4 : 7 * (b + 1) ≤ 9 * (b - 3) := by omega
          have h5 : 7 * (3 * (b + 1) * (m / 16 + 1)) ≤ 7 * ((b - 3) * (m / 2 / 2)) := by
            calc 7 * (3 * (b + 1) * (m / 16 + 1))
                = 3 * (7 * (b + 1)) * (m / 16 + 1) := by ring
              _ ≤ 3 * (9 * (b - 3)) * (m / 16 + 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h4)
              _ = (b - 3) * (27 * (m / 16 + 1)) := by ring
              _ ≤ (b - 3) * (7 * (m / 2 / 2)) := Nat.mul_le_mul_left _ h3
              _ = 7 * ((b - 3) * (m / 2 / 2)) := by ring
          omega
        calc primeSumIdx m ^ (m / 16 + 1)
            ≤ (m ^ 3) ^ (m / 16 + 1) := Nat.pow_le_pow_left hSm_cube _
          _ ≤ ((2 ^ (b + 1)) ^ 3) ^ (m / 16 + 1) :=
              Nat.pow_le_pow_left (Nat.pow_le_pow_left hxlt.le 3) _
          _ = 2 ^ (3 * (b + 1) * (m / 16 + 1)) := by simp only [← pow_mul]; ring_nf
          _ ≤ 2 ^ ((b - 3) * (m / 2 / 2)) := Nat.pow_le_pow_right (by omega) hexp
          _ = (2 ^ (b - 3)) ^ (m / 2 / 2) := pow_mul 2 (b - 3) (m / 2 / 2)
          _ ≤ (m / 2 / 2) ^ (m / 2 / 2) := Nat.pow_le_pow_left hm4 _
          _ ≤ primorialIdx (m / 2) := primorialIdx_ge_half_pow (m / 2)
      have hq_le : q n ≤ rad n := Nat.div_le_self _ _
      calc q n * primeSumIdx m
          ≤ rad n * primeSumIdx m := Nat.mul_le_mul_right _ hq_le
        _ ≤ primeSumIdx m ^ (m / 16) * primeSumIdx m := Nat.mul_le_mul_right _ hrad_pow
        _ = primeSumIdx m ^ (m / 16 + 1) := (pow_succ _ _).symm
        _ ≤ primorialIdx (m / 2) := hpow_le
        _ ≤ w := hw
        _ ≤ cQuot * w := Nat.le_mul_of_pos_left w (by simp [cQuot])

/-- Universal sharp-order upper bound on `q(n)`: there exists `C > 0` such that every `D`-number
`n ≤ X` (`X ≥ 16`) satisfies `q(n) ≤ C · X log(log X) / (log X)²`. -/
theorem maxQuotient_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X → ∀ n : ℕ, n ≤ X → D n →
      (q n : ℝ) ≤ C * (X : ℝ) * Real.log (Real.log (X : ℝ)) / (Real.log (X : ℝ)) ^ 2 := by
  have hexK : ∃ K : ℕ, K = 2 ^ 20 := ⟨2 ^ 20, rfl⟩
  rcases hexK with ⟨K₁, hK₁⟩
  have hexX : ∃ X₀ : ℕ, X₀ = max 16 (primorialIdx K₁) := ⟨_, rfl⟩
  rcases hexX with ⟨X₁, hX₁⟩
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog16_pos : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
  have hll16_pos : (0 : ℝ) < Real.log (Real.log 16) := by
    refine Real.log_pos ?_
    have : (1 : ℝ) < Real.log 3 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      exact exp_one_lt_three
    exact lt_of_lt_of_le this (Real.log_le_log (by norm_num) (by norm_num))
  have hexCs : ∃ cs : ℝ, 0 < cs ∧
      (Real.log (X₁ : ℝ)) ^ 2 ≤ cs * Real.log (Real.log 16) := by
    refine ⟨(Real.log (X₁ : ℝ)) ^ 2 / Real.log (Real.log 16) + 1, by positivity, ?_⟩
    rw [add_mul, one_mul, div_mul_cancel₀ _ hll16_pos.ne']
    linarith
  rcases hexCs with ⟨C_small, hCs_pos, hCs_spec⟩
  have hexCb : ∃ cb : ℝ, 0 < cb ∧
      (cQuot : ℝ) * (64 * 20000 / Real.log 2) ≤ cb :=
    ⟨(cQuot : ℝ) * (64 * 20000 / Real.log 2) + 1, by positivity, by linarith⟩
  rcases hexCb with ⟨C_big, hCb_pos, hCb_spec⟩
  refine ⟨max C_small C_big, lt_max_of_lt_left hCs_pos, fun X hX n hn hD => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_ge : Real.log 16 ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hlogX_pos : (0 : ℝ) < Real.log (X : ℝ) := lt_of_lt_of_le hlog16_pos hlogX_ge
  have hllX_ge : Real.log (Real.log 16) ≤ Real.log (Real.log (X : ℝ)) :=
    Real.log_le_log hlog16_pos hlogX_ge
  have hllX_pos : (0 : ℝ) < Real.log (Real.log (X : ℝ)) := lt_of_lt_of_le hll16_pos hllX_ge
  by_cases hsmall : X < X₁
  · have hqX : (q n : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans (q_le_self_of_D hD) hn
    have hlogX_le : Real.log (X : ℝ) ≤ Real.log (X₁ : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast hsmall.le)
    have h1 : (Real.log (X : ℝ)) ^ 2 ≤ C_small * Real.log (Real.log (X : ℝ)) :=
      le_trans (pow_le_pow_left₀ hlogX_pos.le hlogX_le 2)
        (le_trans hCs_spec (mul_le_mul_of_nonneg_left hllX_ge hCs_pos.le))
    rw [le_div_iff₀ (sq_pos_of_pos hlogX_pos)]
    calc (q n : ℝ) * (Real.log (X : ℝ)) ^ 2
        ≤ (X : ℝ) * (C_small * Real.log (Real.log (X : ℝ))) :=
          mul_le_mul hqX h1 (sq_nonneg _) hX_pos.le
      _ = C_small * (X : ℝ) * Real.log (Real.log (X : ℝ)) := by ring
      _ ≤ max C_small C_big * (X : ℝ) * Real.log (Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hX_pos.le) hllX_pos.le
  · push Not at hsmall
    have hX_ge_K₁ : primorialIdx K₁ ≤ X := le_trans (by rw [hX₁]; exact le_max_right _ _) hsmall
    have hex : ∃ j : ℕ, X < primorialIdx j :=
      ⟨X + 1, lt_of_lt_of_le (lt_trans (Nat.lt_succ_self X) Nat.lt_two_pow_self)
        (two_pow_le_primorialIdx (X + 1))⟩
    set j := Nat.find hex
    have hj_gt : X < primorialIdx j := Nat.find_spec hex
    have hj_gt_K₁ : K₁ < j := by
      by_contra hle
      exact absurd (le_trans (primorialIdx_mono (by omega)) hX_ge_K₁) (not_le.mpr hj_gt)
    set m := j - 1
    have hm_ge : 2 ^ 20 ≤ m := by omega
    have hm_le : primorialIdx m ≤ X := by
      by_contra hlt
      exact Nat.find_min hex (by omega : m < j) (by omega)
    have hm_gt : X < primorialIdx (m + 1) := by
      simpa only [show m + 1 = j by omega] using hj_gt
    have hq_nat : q n * primeSumIdx m ≤ cQuot * X :=
      quotient_le_near_primorial hm_ge
        (le_trans (primorialIdx_mono (Nat.div_le_self m 2)) hm_le) hn hD
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hlogX_upper : Real.log (X : ℝ) ≤ 96 * (m : ℝ) * (Nat.log 2 m : ℝ) := by
      have h4 : (X : ℝ) ≤ (4 : ℝ) ^ nthPrime (m + 1) := by
        exact_mod_cast le_trans hm_gt.le (primorialIdx_le_four_pow (m + 1))
      have hp_up : nthPrime (m + 1) ≤ 48 * m * Nat.log 2 m := by
        have hu := nthPrime_upper (by omega : 1024 ≤ m + 1)
        have hlm : Nat.log 2 (m + 1) ≤ Nat.log 2 m + 1 := by
          have : m + 1 < 2 ^ (Nat.log 2 m + 2) := by
            have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
            rw [pow_succ]; omega
          have := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr this
          omega
        have hb20 : 20 ≤ Nat.log 2 m := log2_ge_20_of_ge hm_ge
        have : 24 * (m + 1) * (Nat.log 2 m + 1) ≤ 48 * m * Nat.log 2 m := by nlinarith
        exact le_trans hu (le_trans (Nat.mul_le_mul_left _ hlm) this)
      calc Real.log (X : ℝ)
          ≤ Real.log ((4 : ℝ) ^ nthPrime (m + 1)) := Real.log_le_log hX_pos h4
        _ = (nthPrime (m + 1) : ℝ) * Real.log 4 := Real.log_pow 4 _
        _ ≤ (48 * (m : ℝ) * (Nat.log 2 m : ℝ)) * 2 := by
            refine mul_le_mul ?_ hlog4 (Real.log_nonneg (by norm_num)) (by positivity)
            exact_mod_cast hp_up
        _ = 96 * (m : ℝ) * (Nat.log 2 m : ℝ) := by ring
    have hlogX_lower : (m : ℝ) ≤ 4 * Real.log (X : ℝ) := by
      have h2m : (2 : ℝ) ^ m ≤ (X : ℝ) := by
        exact_mod_cast le_trans (two_pow_le_primorialIdx m) hm_le
      have hl : (m : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
        simpa only [Real.log_pow] using Real.log_le_log (by positivity) h2m
      have hlog2_ge : (1 / 4 : ℝ) ≤ Real.log 2 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have he4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h1 := exp_one_lt_three
        by_contra hgt
        have : (2 : ℝ) ^ 4 < Real.exp (1 / 4 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ (by linarith) (by norm_num) (by omega)
        linarith
      nlinarith
    have hlogm_le : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (Real.log (X : ℝ)) + 2 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have : 0 < m := by omega
        exact_mod_cast this
      have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
      have h1 : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
        simpa only [Real.log_pow] using Real.log_le_log (by positivity) hpow
      have h2 : Real.log (m : ℝ) ≤ Real.log (4 * Real.log (X : ℝ)) :=
        Real.log_le_log hm_pos hlogX_lower
      have h3 : Real.log (4 * Real.log (X : ℝ)) = Real.log 4 + Real.log (Real.log (X : ℝ)) :=
        Real.log_mul (by norm_num) hlogX_pos.ne'
      linarith
    have hll_big : (2 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have hm20 : (1048576 : ℝ) ≤ 4 * Real.log (X : ℝ) := by
        have hm' : 1048576 ≤ m := by omega
        exact le_trans (by exact_mod_cast hm') hlogX_lower
      refine (Real.le_log_iff_exp_le hlogX_pos).mpr ?_
      have h1 := exp_one_lt_three
      have h0 := Real.exp_pos 1
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hlogm_le' : (Nat.log 2 m : ℝ) * Real.log 2 ≤ 2 * Real.log (Real.log (X : ℝ)) := by
      linarith
    have hSm_ge : (Real.log (X : ℝ)) ^ 2 ≤
        64 * 20000 / Real.log 2 * (primeSumIdx m : ℝ) * Real.log (Real.log (X : ℝ)) := by
      have hSm_nat : (m : ℝ) ^ 2 * (Nat.log 2 m : ℝ) ≤ 64 * (primeSumIdx m : ℝ) := by
        exact_mod_cast primeSumIdx_lower (by omega : 128 ≤ m)
      have hnn : (0 : ℝ) ≤ (m : ℝ) ^ 2 * (Nat.log 2 m : ℝ) := by positivity
      calc (Real.log (X : ℝ)) ^ 2
          ≤ (96 * (m : ℝ) * (Nat.log 2 m : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlogX_pos.le hlogX_upper 2
        _ = 9216 * ((m : ℝ) ^ 2 * (Nat.log 2 m : ℝ)) *
              ((Nat.log 2 m : ℝ) * Real.log 2) / Real.log 2 := by
            have hne := hlog2_pos.ne'; field_simp; ring
        _ ≤ 10000 * (64 * (primeSumIdx m : ℝ)) *
              (2 * Real.log (Real.log (X : ℝ))) / Real.log 2 := by
            refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
            have hA : 9216 * ((m : ℝ) ^ 2 * (Nat.log 2 m : ℝ)) ≤
                10000 * (64 * (primeSumIdx m : ℝ)) := by linarith
            exact mul_le_mul hA hlogm_le' (by positivity) (by positivity)
        _ = 64 * 20000 / Real.log 2 * (primeSumIdx m : ℝ) * Real.log (Real.log (X : ℝ)) := by
            ring
    have hq_real : (q n : ℝ) * (primeSumIdx m : ℝ) ≤ (cQuot : ℝ) * (X : ℝ) := by
      exact_mod_cast hq_nat
    have hfac_pos : (0 : ℝ) ≤ 64 * 20000 / Real.log 2 * Real.log (Real.log (X : ℝ)) :=
      mul_nonneg (div_nonneg (by norm_num) hlog2_pos.le) hllX_pos.le
    rw [le_div_iff₀ (sq_pos_of_pos hlogX_pos)]
    calc (q n : ℝ) * (Real.log (X : ℝ)) ^ 2
        ≤ (q n : ℝ) * (64 * 20000 / Real.log 2 * (primeSumIdx m : ℝ) *
            Real.log (Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_left hSm_ge (Nat.cast_nonneg (q n))
      _ = ((q n : ℝ) * (primeSumIdx m : ℝ)) *
            (64 * 20000 / Real.log 2 * Real.log (Real.log (X : ℝ))) := by ring
      _ ≤ ((cQuot : ℝ) * (X : ℝ)) *
            (64 * 20000 / Real.log 2 * Real.log (Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_right hq_real hfac_pos
      _ = ((cQuot : ℝ) * (64 * 20000 / Real.log 2)) *
            ((X : ℝ) * Real.log (Real.log (X : ℝ))) := by ring
      _ ≤ max C_small C_big * ((X : ℝ) * Real.log (Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_trans hCb_spec (le_max_right _ _))
            (mul_nonneg hX_pos.le hllX_pos.le)
      _ = max C_small C_big * (X : ℝ) * Real.log (Real.log (X : ℝ)) := by ring

/-! ### Section 4: Equal-sum climbing-product family of prime subsets -/

/-- By Markov's inequality and pigeonhole on consecutive prime pairs in `(2^b, 2^{b+1}]`,
there is an even gap `h₀ ∈ [2, 20 b]` realized by `s = 2^b / (200 b³)` strictly ordered disjoint
prime pairs. -/
private lemma exists_disjoint_prime_pairs {b : ℕ} (hb : 32 ≤ b) :
    ∃ (h₀ : ℕ) (p : ℕ → ℕ),
      Even h₀ ∧ 2 ≤ h₀ ∧ h₀ ≤ 20 * b ∧
      (∀ i < 2 ^ b / (200 * b ^ 3),
        (p i).Prime ∧ (p i + h₀).Prime ∧ 2 ^ b < p i ∧ p i + h₀ ≤ 2 * 2 ^ b) ∧
      (∀ i j, i < j → j < 2 ^ b / (200 * b ^ 3) → p i + h₀ < p j) := by
  set y := 2 ^ b
  set s := y / (200 * b ^ 3)
  have hy16384 : 16384 ≤ y := by
    calc (16384 : ℕ) = 2 ^ 14 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
  have hlogy : Nat.log 2 y = b := @Nat.log_pow 2 (by omega) b
  have hP : y / (4 * b) ≤ (dyadicPrimes y).card := by
    simpa only [hlogy] using dyadicPrimes_card_ge_div hy16384
  set L := (dyadicPrimes y).sort (· ≤ ·)
  have hLlen : L.length = (dyadicPrimes y).card := Finset.length_sort (· ≤ ·)
  have hLnd : L.Nodup := (dyadicPrimes y).sort_nodup (· ≤ ·)
  have hLpw : L.Pairwise (· ≤ ·) := (dyadicPrimes y).pairwise_sort (· ≤ ·)
  have hLlt : ∀ {u v : ℕ} (hu : u < L.length) (hv : v < L.length), u < v →
      L.get ⟨u, hu⟩ < L.get ⟨v, hv⟩ := by
    intro u v hu hv huv
    exact lt_of_le_of_ne (List.Pairwise.rel_get_of_lt hLpw huv)
      ((List.Nodup.get_inj_iff hLnd).not.mpr (by simp [huv.ne]))
  have hLmem : ∀ {u : ℕ} (hu : u < L.length), L.get ⟨u, hu⟩ ∈ dyadicPrimes y := fun hu =>
    (Finset.mem_sort (· ≤ ·)).mp (List.get_mem L ⟨_, hu⟩)
  set t := L.length / 2
  have hy_big : 200 * b ^ 3 ≤ y := by
    have hrec : ∀ n : ℕ, 32 ≤ n → 200 * n ^ 3 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [pow_succ]
        have h1 : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
          have : 4 ≤ n := by omega
          nlinarith [sq_nonneg n]
        calc 200 * (n + 1) ^ 3 ≤ 200 * (2 * n ^ 3) := Nat.mul_le_mul_left 200 h1
          _ = 2 * (200 * n ^ 3) := by ring
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ n * 2 := mul_comm _ _
    exact hrec b hb
  have ht_ge : y ≤ 10 * b * t := by
    have h1 : y / (4 * b) ≤ L.length := hLlen ▸ hP
    have h2 : 40 * b ≤ y := by
      have : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega)
      nlinarith
    have hd := Nat.div_add_mod y (4 * b)
    have hm := Nat.mod_lt y (show 0 < 4 * b by omega)
    have hL2 : L.length ≤ 2 * t + 1 := by omega
    nlinarith
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have : t = 0 := by omega
    rw [this, mul_zero] at ht_ge
    omega
  let lo : ℕ → ℕ := fun k => if h : 2 * k < L.length then L.get ⟨2 * k, h⟩ else 0
  let hi : ℕ → ℕ := fun k => if h : 2 * k + 1 < L.length then L.get ⟨2 * k + 1, h⟩ else 0
  let gap : ℕ → ℕ := fun k => hi k - lo k
  have hpair : ∀ {k : ℕ}, k < t →
      (lo k).Prime ∧ (hi k).Prime ∧ y < lo k ∧ lo k < hi k ∧ hi k ≤ 2 * y ∧ Even (gap k) := by
    intro k hk
    have h0 : 2 * k < L.length := by omega
    have h1 : 2 * k + 1 < L.length := by omega
    have hm0 := mem_dyadicPrimes.mp (hLmem h0)
    have hm1 := mem_dyadicPrimes.mp (hLmem h1)
    have hlo : lo k = L.get ⟨2 * k, h0⟩ := dif_pos h0
    have hhi : hi k = L.get ⟨2 * k + 1, h1⟩ := dif_pos h1
    have hlt : lo k < hi k := by rw [hlo, hhi]; exact hLlt h0 h1 (by omega)
    have hodd0 : Odd (lo k) := by
      rw [hlo]; exact hm0.2.odd_of_ne_two (by have := hm0.1.1; omega)
    have hodd1 : Odd (hi k) := by
      rw [hhi]; exact hm1.2.odd_of_ne_two (by have := hm1.1.1; omega)
    have hev : Even (gap k) := by
      obtain ⟨u, hu⟩ := hodd0
      obtain ⟨v, hv⟩ := hodd1
      refine ⟨v - u, ?_⟩
      dsimp only [gap]; omega
    rw [← hlo] at hm0
    rw [← hhi] at hm1
    exact ⟨hm0.2, hm1.2, hm0.1.1, hlt, hm1.1.2, hev⟩
  have hord : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → k₂ < t → hi k₁ < lo k₂ := by
    intro k₁ k₂ h12 h2t
    have ha : 2 * k₁ + 1 < L.length := by omega
    have hb' : 2 * k₂ < L.length := by omega
    simp only [hi, lo, dif_pos ha, dif_pos hb']
    exact hLlt ha hb' (by omega)
  have hsum_gap : ∑ k ∈ Finset.range t, gap k ≤ y := by
    have hrec : ∀ m : ℕ, 1 ≤ m → m ≤ t → ∑ k ∈ Finset.range m, gap k ≤ hi (m - 1) - y := by
      intro m hm1 hmt
      induction m, hm1 using Nat.le_induction with
      | base =>
        simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, gap]
        have hp0 := hpair (by omega : 0 < t)
        omega
      | succ m hm1 ih =>
        rw [Finset.sum_range_succ]
        have hprev := ih (by omega)
        have hstep : hi (m - 1) < lo m := hord (by omega) (by omega)
        have hpm := hpair (by omega : m < t)
        have hsub1 : m + 1 - 1 = m := by omega
        rw [hsub1]
        have hgm : gap m = hi m - lo m := rfl
        omega
    have h1 := hrec t ht_pos le_rfl
    have h2 := (hpair (by omega : t - 1 < t)).2.2.2.2.1
    omega
  let Tsmall : Finset ℕ := (Finset.range t).filter (fun k => gap k ≤ 20 * b)
  let Tbig : Finset ℕ := (Finset.range t).filter (fun k => ¬ gap k ≤ 20 * b)
  have hsplit : t = Tsmall.card + Tbig.card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range t)
      (p := fun k => gap k ≤ 20 * b)
    change Tsmall.card + Tbig.card = (Finset.range t).card at h
    rw [Finset.card_range] at h; exact h.symm
  have hbig_sum : (20 * b) * Tbig.card ≤ y := by
    calc (20 * b) * Tbig.card
        = ∑ _k ∈ Tbig, (20 * b) := by simp [mul_comm]
      _ ≤ ∑ k ∈ Tbig, gap k := Finset.sum_le_sum fun k hk => by
          have := (Finset.mem_filter.mp hk).2; omega
      _ ≤ ∑ k ∈ Finset.range t, gap k := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ y := hsum_gap
  have hsmall_card : y ≤ 20 * b * Tsmall.card := by nlinarith
  let H : Finset ℕ := (Finset.Icc 1 (10 * b)).image (2 * ·)
  have hHcard : H.card ≤ 10 * b := by
    refine le_trans Finset.card_image_le ?_
    simp
  have hmaps : ∀ k ∈ Tsmall, gap k ∈ H := by
    intro k hk
    obtain ⟨hkr, hkg⟩ := Finset.mem_filter.mp hk
    obtain ⟨_, _, _, hlt, _, hev⟩ := hpair (Finset.mem_range.mp hkr)
    obtain ⟨r, hr⟩ := hev
    refine Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨by dsimp [gap] at hr; omega,
      by omega⟩, by omega⟩
  have hHne : H.Nonempty := ⟨2, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
    by norm_num⟩⟩
  have hpig_in : H.card * s ≤ Tsmall.card := by
    have hs_mul : (200 * b ^ 3) * s ≤ y := Nat.mul_div_le y (200 * b ^ 3)
    have h1 : 20 * b * (H.card * s) ≤ 20 * b * Tsmall.card := by
      calc 20 * b * (H.card * s)
          ≤ 20 * b * ((10 * b) * s) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right s hHcard)
        _ = 200 * b ^ 2 * s := by ring
        _ ≤ 200 * b ^ 3 * s := by
            refine Nat.mul_le_mul_right s ?_
            have : b ^ 2 ≤ b ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
            linarith
        _ ≤ y := hs_mul
        _ ≤ 20 * b * Tsmall.card := hsmall_card
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  obtain ⟨h₀, hh₀H, hfib⟩ :=
    exists_fiber_ge hmaps hHne hpig_in
  rcases Finset.mem_image.mp hh₀H with ⟨r₀, hr₀, rfl⟩
  obtain ⟨hr₀1, hr₀2⟩ := Finset.mem_Icc.mp hr₀
  set F := Tsmall.filter (fun k => gap k = 2 * r₀)
  set FL := F.sort (· ≤ ·)
  have hFLlen : s ≤ FL.length := by rw [Finset.length_sort]; exact hfib
  have hFLnd : FL.Nodup := F.sort_nodup (· ≤ ·)
  have hFLpw : FL.Pairwise (· ≤ ·) := F.pairwise_sort (· ≤ ·)
  let p : ℕ → ℕ := fun i => if h : i < FL.length then lo (FL.get ⟨i, h⟩) else 0
  refine ⟨2 * r₀, p, even_two_mul r₀, by omega, by omega, ?_, ?_⟩
  · intro i his
    have hiL : i < FL.length := lt_of_lt_of_le his hFLlen
    have hmem : FL.get ⟨i, hiL⟩ ∈ F := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem FL ⟨i, hiL⟩)
    obtain ⟨hmemT, hgap⟩ := Finset.mem_filter.mp hmem
    have hkt : FL.get ⟨i, hiL⟩ < t := Finset.mem_range.mp (Finset.mem_filter.mp hmemT).1
    obtain ⟨hp0, hp1, hylo, hlt, hhi2, _⟩ := hpair hkt
    have hpi : p i = lo (FL.get ⟨i, hiL⟩) := dif_pos hiL
    have hsum : p i + 2 * r₀ = hi (FL.get ⟨i, hiL⟩) := by
      rw [hpi]; dsimp only [gap] at hgap; omega
    exact ⟨hpi ▸ hp0, hsum ▸ hp1, hpi ▸ hylo, hsum ▸ hhi2⟩
  · intro i j hij hjs
    have hiL : i < FL.length := lt_of_lt_of_le (lt_trans hij hjs) hFLlen
    have hjL : j < FL.length := lt_of_lt_of_le hjs hFLlen
    have hmemi : FL.get ⟨i, hiL⟩ ∈ F := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem FL ⟨i, hiL⟩)
    have hmemj : FL.get ⟨j, hjL⟩ ∈ F := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem FL ⟨j, hjL⟩)
    obtain ⟨hmemTi, hgapi⟩ := Finset.mem_filter.mp hmemi
    have hkti : FL.get ⟨i, hiL⟩ < t := Finset.mem_range.mp (Finset.mem_filter.mp hmemTi).1
    have hktj : FL.get ⟨j, hjL⟩ < t :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmemj).1).1
    have hlt_k : FL.get ⟨i, hiL⟩ < FL.get ⟨j, hjL⟩ :=
      lt_of_le_of_ne (List.Pairwise.rel_get_of_lt hFLpw hij)
        ((List.Nodup.get_inj_iff hFLnd).not.mpr (by simp [hij.ne]))
    have hlt_i := (hpair hkti).2.2.2.1
    have hpi : p i = lo (FL.get ⟨i, hiL⟩) := dif_pos hiL
    have hpj : p j = lo (FL.get ⟨j, hjL⟩) := dif_pos hjL
    have hsum : p i + 2 * r₀ = hi (FL.get ⟨i, hiL⟩) := by
      rw [hpi]; dsimp only [gap] at hgapi; omega
    rw [hsum, hpj]
    exact hord hlt_k hktj

/-- Pigeonhole on residue classes modulo `h₀` inside `(2^c, 2^{c+1}]` yields `R'` pairwise disjoint
`h₀`-element prime blocks, each having sum divisible by `h₀`. -/
private lemma exists_residue_prime_blocks {c h₀ : ℕ} (hc : 64 ≤ c)
    (hh2 : 2 ≤ h₀) (hhup : h₀ ≤ 40 * c) :
    let R' := 2 ^ c / (400 * h₀ * (2 * c) ^ 3)
    ∃ G : ℕ → Finset ℕ,
      1 ≤ R' ∧
      (∀ ν < R', (G ν).card = h₀) ∧
      (∀ ν < R', ∀ r ∈ G ν, r.Prime ∧ 2 ^ c < r ∧ r ≤ 2 * 2 ^ c) ∧
      (∀ μ ν, μ < ν → ν < R' → Disjoint (G μ) (G ν)) ∧
      (∀ ν < R', h₀ ∣ ∑ r ∈ G ν, r) := by
  set z := 2 ^ c
  set b := 2 * c
  set R' := z / (400 * h₀ * b ^ 3)
  have hden_pos : 0 < 400 * h₀ * b ^ 3 := by positivity
  have hden_le : 400 * h₀ * b ^ 3 ≤ z := by
    have h1 : 400 * h₀ * b ^ 3 ≤ 128000 * c ^ 4 := by
      calc 400 * h₀ * (2 * c) ^ 3
          ≤ 400 * (40 * c) * (8 * c ^ 3) := by
            refine Nat.mul_le_mul (Nat.mul_le_mul_left 400 hhup) (by ring_nf; rfl)
        _ = 128000 * c ^ 4 := by ring
    have hrec : ∀ n : ℕ, 64 ≤ n → 128000 * n ^ 4 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [pow_succ]
        have h1 : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by
          have hn2 : 64 * n ≤ n ^ 2 := by nlinarith
          have hn3 : 64 * n ^ 2 ≤ n ^ 3 := by nlinarith
          have hn4 : 64 * n ^ 3 ≤ n ^ 4 := by nlinarith
          linarith
        calc 128000 * (n + 1) ^ 4 ≤ 128000 * (2 * n ^ 4) := Nat.mul_le_mul_left _ h1
          _ = 2 * (128000 * n ^ 4) := by ring
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ n * 2 := mul_comm _ _
    exact le_trans h1 (hrec c hc)
  have hR'1 : 1 ≤ R' := (Nat.one_le_div_iff hden_pos).mpr hden_le
  have hz16384 : 16384 ≤ z :=
    le_trans (by norm_num : 16384 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by omega) (by omega))
  have hlogz : Nat.log 2 z = c := @Nat.log_pow 2 (by omega) c
  have hP : z / (2 * b) ≤ (dyadicPrimes z).card := by
    simpa only [hlogz, show 4 * c = 2 * b by ring] using dyadicPrimes_card_ge_div hz16384
  have hmaps : ∀ r ∈ dyadicPrimes z, r % h₀ ∈ Finset.range h₀ := fun r _ =>
    Finset.mem_range.mpr (Nat.mod_lt r (by omega))
  have hne : (Finset.range h₀).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hpig : (Finset.range h₀).card * (h₀ * R') ≤ (dyadicPrimes z).card := by
    rw [Finset.card_range]
    refine le_trans ?_ hP
    refine Nat.le_div_iff_mul_le (by positivity) |>.mpr ?_
    have hmul : (400 * h₀ * b ^ 3) * R' ≤ z := Nat.mul_div_le z _
    have hcoeff : h₀ * (h₀ * R') * (2 * b) ≤ (400 * h₀ * b ^ 3) * R' := by
      have hh' : h₀ ≤ 20 * b := by omega
      have hb1 : 1 ≤ b := by omega
      have h2 : 2 * h₀ * b ≤ 400 * b ^ 3 := by
        calc 2 * h₀ * b ≤ 2 * (20 * b) * b := by nlinarith
          _ = 40 * b ^ 2 := by ring
          _ ≤ 400 * b ^ 2 := by nlinarith
          _ ≤ 400 * b ^ 3 := Nat.mul_le_mul_left 400 (Nat.pow_le_pow_right hb1 (by omega))
      calc h₀ * (h₀ * R') * (2 * b)
          = (2 * h₀ * b) * (h₀ * R') := by ring
        _ ≤ (400 * b ^ 3) * (h₀ * R') := Nat.mul_le_mul_right _ h2
        _ = (400 * h₀ * b ^ 3) * R' := by ring
    exact le_trans hcoeff hmul
  obtain ⟨res, _, hfib⟩ :=
    exists_fiber_ge hmaps hne hpig
  set A := (dyadicPrimes z).filter (fun r => r % h₀ = res)
  set AL := A.sort (· ≤ ·)
  have hALlen : h₀ * R' ≤ AL.length := by rw [Finset.length_sort]; exact hfib
  have hALnd : AL.Nodup := A.sort_nodup (· ≤ ·)
  let getA : ℕ → ℕ := fun idx => if h : idx < AL.length then AL.get ⟨idx, h⟩ else 0
  have hinjA : Set.InjOn getA (Finset.range (h₀ * R')) := by
    intro u hu v hv huv
    have huL : u < AL.length := lt_of_lt_of_le (Finset.mem_range.mp hu) hALlen
    have hvL : v < AL.length := lt_of_lt_of_le (Finset.mem_range.mp hv) hALlen
    simp only [getA, dif_pos huL, dif_pos hvL] at huv
    exact Fin.mk.inj ((List.Nodup.get_inj_iff hALnd).mp huv)
  let G : ℕ → Finset ℕ := fun ν => (Finset.Ico (ν * h₀) ((ν + 1) * h₀)).image getA
  have hIco_sub : ∀ {ν : ℕ}, ν < R' →
      (Finset.Ico (ν * h₀) ((ν + 1) * h₀) : Set ℕ) ⊆ Finset.range (h₀ * R') := by
    intro ν hν u hu
    have hu2 : u < (ν + 1) * h₀ := (Finset.mem_Ico.mp hu).2
    have hle : (ν + 1) * h₀ ≤ h₀ * R' := by rw [mul_comm h₀]; exact Nat.mul_le_mul_right h₀ hν
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_lt_of_le hu2 hle))
  refine ⟨G, hR'1, ?_, ?_, ?_, ?_⟩
  · intro ν hν
    rw [Finset.card_image_of_injOn (hinjA.mono (hIco_sub hν)), Nat.card_Ico,
        add_mul, one_mul, add_tsub_cancel_left]
  · intro ν hν r hr
    rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
    have huL : u < AL.length :=
      lt_of_lt_of_le (Finset.mem_range.mp (hIco_sub hν hu)) hALlen
    have hmA : AL.get ⟨u, huL⟩ ∈ A := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem AL ⟨u, huL⟩)
    obtain ⟨⟨h1, h2⟩, hpr⟩ := mem_dyadicPrimes.mp (Finset.mem_filter.mp hmA).1
    simp only [getA, dif_pos huL]
    exact ⟨hpr, h1, h2⟩
  · intro μ ν hμν hν
    rw [Finset.disjoint_left]
    intro r hrμ hrν
    rcases Finset.mem_image.mp hrμ with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hrν with ⟨v, hv, hvu⟩
    have heq : u = v := hinjA (hIco_sub (lt_trans hμν hν) hu) (hIco_sub hν hv) hvu.symm
    have hu2 := (Finset.mem_Ico.mp hu).2
    have hv1 := (Finset.mem_Ico.mp hv).1
    have hle : (μ + 1) * h₀ ≤ ν * h₀ := Nat.mul_le_mul_right h₀ hμν
    omega
  · intro ν hν
    have hmod : ∀ r ∈ G ν, r % h₀ = res := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
      have huL : u < AL.length :=
        lt_of_lt_of_le (Finset.mem_range.mp (hIco_sub hν hu)) hALlen
      have hmA : AL.get ⟨u, huL⟩ ∈ A := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem AL ⟨u, huL⟩)
      simpa only [getA, dif_pos huL] using (Finset.mem_filter.mp hmA).2
    have hsum_mod : (∑ r ∈ G ν, r) % h₀ = ((G ν).card * res) % h₀ := by
      rw [Finset.sum_nat_mod]
      have : ∑ r ∈ G ν, r % h₀ = ∑ _r ∈ G ν, res := Finset.sum_congr rfl hmod
      rw [this, Finset.sum_const, smul_eq_mul]
    have hcard : (G ν).card = h₀ := by
      rw [Finset.card_image_of_injOn (hinjA.mono (hIco_sub hν)), Nat.card_Ico,
        add_mul, one_mul, add_tsub_cancel_left]
    exact Nat.dvd_of_mod_eq_zero (by rw [hsum_mod, hcard, Nat.mul_mod_right])

/-- Master equal-sum climbing-product ladder: at scale `c ≥ 64` (`z = 2^c`, `y = 2^{2c}`, `b = 2c`),
constructs `R' + 1` subsets `U 0, ..., U R'` of `Padd ∪ Ppairs` with identical prime sum `Δ₁`
and products increasing by at least `cQuot + 1` at each step. -/
private lemma exists_equal_sum_prime_ladder {c : ℕ} (hc : 64 ≤ c) :
    let b := 2 * c
    let z := 2 ^ c
    let y := 2 ^ b
    ∃ (h₀ R' Δ₁ Cstar : ℕ) (Padd Ppairs : Finset ℕ) (U : ℕ → Finset ℕ),
      2 ≤ h₀ ∧ h₀ ≤ 20 * b ∧
      1 ≤ R' ∧ R' = z / (400 * h₀ * b ^ 3) ∧
      (∀ r ∈ Padd, r.Prime ∧ z < r ∧ r ≤ 2 * z) ∧
      400 * b ^ 3 * Padd.card ≤ z ∧
      (∀ r ∈ Ppairs, r.Prime ∧ y < r ∧ r ≤ 2 * y) ∧
      100 * b ^ 3 * Ppairs.card ≤ y ∧
      Δ₁ ≤ 2 * y ^ 2 ∧
      0 < Cstar ∧
      (∀ ν ≤ R', U ν ⊆ Padd ∪ Ppairs ∧ ∑ r ∈ U ν, r = Δ₁ ∧ (U ν).card ≤ 2 * y) ∧
      ∏ r ∈ U 0, r = Cstar ∧
      ∏ r ∈ U R', r ≤ Cstar * (2 * z) ^ (h₀ * R') ∧
      (∀ ν < R', (cQuot + 1) * ∏ r ∈ U ν, r ≤ ∏ r ∈ U (ν + 1), r) := by
  set b := 2 * c
  set z := 2 ^ c
  set y := 2 ^ b
  have hy_eq : z * z = y := by simp only [z, y, b, ← pow_add, two_mul]
  obtain ⟨h₀, p, _, hh2, hhup, hpspec, hpord⟩ :=
    exists_disjoint_prime_pairs (b := b) (by omega)
  set s := y / (200 * b ^ 3)
  obtain ⟨G, hR'1, hGcard, hGmem, hGdisj, hGdvd⟩ :=
    exists_residue_prime_blocks hc hh2 (by omega : h₀ ≤ 40 * c)
  set R' := z / (400 * h₀ * b ^ 3)
  let E : ℕ → ℕ := fun ν => ∑ μ ∈ Finset.range ν, ∑ r ∈ G μ, r
  let d : ℕ → ℕ := fun ν => E ν / h₀
  have hEdvd : ∀ {ν}, ν ≤ R' → d ν * h₀ = E ν := fun hν =>
    Nat.div_mul_cancel
      (Finset.dvd_sum fun μ hμ => hGdvd μ (lt_of_lt_of_le (Finset.mem_range.mp hμ) hν))
  have hE_R' : E R' ≤ s := by
    have h1 : E R' ≤ 2 * z * (h₀ * R') := by
      calc E R' ≤ ∑ _μ ∈ Finset.range R', (h₀ * (2 * z)) := by
            refine Finset.sum_le_sum fun μ hμ => ?_
            have hμ' := Finset.mem_range.mp hμ
            calc ∑ r ∈ G μ, r ≤ ∑ _r ∈ G μ, (2 * z) :=
                  Finset.sum_le_sum fun r hr => (hGmem μ hμ' r hr).2.2
              _ = h₀ * (2 * z) := by rw [Finset.sum_const, hGcard μ hμ', smul_eq_mul]
        _ = R' * (h₀ * (2 * z)) := by simp
        _ = 2 * z * (h₀ * R') := by ring
    have h2 : (400 * b ^ 3) * (h₀ * R') ≤ z := by
      have hmd : 400 * h₀ * b ^ 3 * R' ≤ z := Nat.mul_div_le z (400 * h₀ * b ^ 3)
      rwa [show (400 * b ^ 3) * (h₀ * R') = 400 * h₀ * b ^ 3 * R' by ring]
    have h3 : (200 * b ^ 3) * E R' ≤ y := by
      have : 2 * ((200 * b ^ 3) * E R') ≤ 2 * y := by
        calc 2 * ((200 * b ^ 3) * E R')
            = (400 * b ^ 3) * E R' := by ring
          _ ≤ (400 * b ^ 3) * (2 * z * (h₀ * R')) := Nat.mul_le_mul_left _ h1
          _ = 2 * z * ((400 * b ^ 3) * (h₀ * R')) := by ring
          _ ≤ 2 * z * z := Nat.mul_le_mul_left _ h2
          _ = 2 * y := by rw [mul_assoc, hy_eq]
      omega
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])
  have hd_mono : ∀ {μ ν}, μ ≤ ν → d μ ≤ d ν := fun hμν =>
    Nat.div_le_div_right (Finset.sum_le_sum_of_subset (Finset.range_mono hμν))
  have hd_le_s : ∀ {ν}, ν ≤ R' → d ν ≤ s := fun hν =>
    le_trans (hd_mono hν) (le_trans (Nat.div_le_self _ _) hE_R')
  have hd_step : ∀ {ν}, ν < R' → d (ν + 1) - d ν ≤ 2 * z := by
    intro ν hν
    have hsub : (d (ν + 1) - d ν) * h₀ = ∑ r ∈ G ν, r := by
      rw [Nat.sub_mul, hEdvd hν, hEdvd hν.le]
      simp only [E, Finset.sum_range_succ, add_tsub_cancel_left]
    have hup : ∑ r ∈ G ν, r ≤ (2 * z) * h₀ := by
      calc ∑ r ∈ G ν, r ≤ ∑ _r ∈ G ν, (2 * z) :=
            Finset.sum_le_sum fun r hr => (hGmem ν hν r hr).2.2
        _ = (2 * z) * h₀ := by rw [Finset.sum_const, hGcard ν hν, smul_eq_mul, mul_comm]
    exact Nat.le_of_mul_le_mul_right (hsub ▸ hup) (by omega)
  let addPart : ℕ → Finset ℕ := fun ν => (Finset.range ν).biUnion G
  let loPart : ℕ → Finset ℕ := fun ν => (Finset.range (d ν)).image p
  let hiPart : ℕ → Finset ℕ := fun ν => (Finset.Ico (d ν) s).image (fun i => p i + h₀)
  let U : ℕ → Finset ℕ := fun ν => addPart ν ∪ (loPart ν ∪ hiPart ν)
  let Padd : Finset ℕ := addPart R'
  let Ppairs : Finset ℕ := (Finset.range s).image p ∪ (Finset.range s).image (fun i => p i + h₀)
  have h2z_lt_y : 2 * z < y := by
    have : 2 < z :=
      lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
    nlinarith
  have hp_inj : Set.InjOn p (Finset.range s) := by
    intro i hi j hj hij
    have his := Finset.mem_range.mp hi
    have hjs := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := hpord i j hlt hjs; omega
    · rfl
    · have := hpord j i hgt his; omega
  have hph_inj : Set.InjOn (fun i => p i + h₀) (Finset.range s) := by
    intro i hi j hj hij
    dsimp only at hij
    exact hp_inj hi hj (by omega)
  have hdisj_add : ∀ {ν}, ν ≤ R' → Disjoint (addPart ν) (loPart ν ∪ hiPart ν) := by
    intro ν hν
    rw [Finset.disjoint_left]
    intro r hrA hrB
    rcases Finset.mem_biUnion.mp hrA with ⟨μ, hμ, hrG⟩
    have hrle : r ≤ 2 * z := (hGmem μ (lt_of_lt_of_le (Finset.mem_range.mp hμ) hν) r hrG).2.2
    have hrgt : y < r := by
      rcases Finset.mem_union.mp hrB with hL | hH
      · rcases Finset.mem_image.mp hL with ⟨i, hi, rfl⟩
        exact (hpspec i (lt_of_lt_of_le (Finset.mem_range.mp hi) (hd_le_s hν))).2.2.1
      · rcases Finset.mem_image.mp hH with ⟨i, hi, rfl⟩
        have := (hpspec i (Finset.mem_Ico.mp hi).2).2.2.1; omega
    omega
  have hdisj_lohi : ∀ {ν}, ν ≤ R' → Disjoint (loPart ν) (hiPart ν) := by
    intro ν hν
    rw [Finset.disjoint_left]
    intro r hrL hrH
    rcases Finset.mem_image.mp hrL with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hrH with ⟨j, hj, hji⟩
    have hij : i < j := lt_of_lt_of_le (Finset.mem_range.mp hi) (Finset.mem_Ico.mp hj).1
    have hlt := hpord i j hij (Finset.mem_Ico.mp hj).2
    omega
  have hG_pw : ∀ {ν}, ν ≤ R' → (Finset.range ν : Set ℕ).PairwiseDisjoint G := by
    intro ν hν μ hμ κ hκ hne
    have hμ' : μ < R' := lt_of_lt_of_le (Finset.mem_range.mp hμ) hν
    have hκ' : κ < R' := lt_of_lt_of_le (Finset.mem_range.mp hκ) hν
    rcases lt_trichotomy μ κ with hlt | rfl | hgt
    · exact hGdisj μ κ hlt hκ'
    · exact absurd rfl hne
    · exact (hGdisj κ μ hgt hμ').symm
  let Δ₁ : ℕ := ∑ i ∈ Finset.range s, (p i + h₀)
  let Cstar : ℕ := ∏ i ∈ Finset.range s, (p i + h₀)
  have hPadd_mem : ∀ r ∈ Padd, r.Prime ∧ z < r ∧ r ≤ 2 * z := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨μ, hμ, hrG⟩
    exact hGmem μ (Finset.mem_range.mp hμ) r hrG
  have hPadd_card : Padd.card = h₀ * R' := by
    rw [Finset.card_biUnion (hG_pw le_rfl)]
    calc ∑ μ ∈ Finset.range R', (G μ).card
        = ∑ _μ ∈ Finset.range R', h₀ := Finset.sum_congr rfl fun μ hμ =>
            hGcard μ (Finset.mem_range.mp hμ)
      _ = h₀ * R' := by simp [mul_comm]
  have hPadd_bound : 400 * b ^ 3 * Padd.card ≤ z := by
    rw [hPadd_card, show 400 * b ^ 3 * (h₀ * R') = (400 * h₀ * b ^ 3) * R' by ring]
    exact Nat.mul_div_le z _
  have hPpairs_mem : ∀ r ∈ Ppairs, r.Prime ∧ y < r ∧ r ≤ 2 * y := by
    intro r hr
    rcases Finset.mem_union.mp hr with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
      obtain ⟨hpr, _, hylo, hhi2⟩ := hpspec i (Finset.mem_range.mp hi)
      exact ⟨hpr, hylo, by omega⟩
    · rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
      obtain ⟨_, hpr, hylo, hhi2⟩ := hpspec i (Finset.mem_range.mp hi)
      exact ⟨hpr, by omega, hhi2⟩
  have hPpairs_bound : 100 * b ^ 3 * Ppairs.card ≤ y := by
    have hc_le : Ppairs.card ≤ 2 * s := by
      calc Ppairs.card
          ≤ ((Finset.range s).image p).card +
              ((Finset.range s).image (fun i => p i + h₀)).card := Finset.card_union_le _ _
        _ ≤ s + s := by
            have h1 : ((Finset.range s).image p).card ≤ (Finset.range s).card :=
              Finset.card_image_le
            have h2 : ((Finset.range s).image (fun i => p i + h₀)).card ≤ (Finset.range s).card :=
              Finset.card_image_le
            simp only [Finset.card_range] at h1 h2; omega
        _ = 2 * s := (two_mul s).symm
    calc 100 * b ^ 3 * Ppairs.card
        ≤ 100 * b ^ 3 * (2 * s) := Nat.mul_le_mul_left _ hc_le
      _ = (200 * b ^ 3) * s := by ring
      _ ≤ y := Nat.mul_div_le y _
  have hΔ₁_le : Δ₁ ≤ 2 * y ^ 2 := by
    have hs_le : s ≤ y := Nat.div_le_self _ _
    calc Δ₁ ≤ ∑ _i ∈ Finset.range s, (2 * y) :=
          Finset.sum_le_sum fun i hi => (hpspec i (Finset.mem_range.mp hi)).2.2.2
      _ = s * (2 * y) := by simp
      _ ≤ y * (2 * y) := Nat.mul_le_mul_right _ hs_le
      _ = 2 * y ^ 2 := by ring
  have hCstar_pos : 0 < Cstar :=
    Finset.prod_pos fun i hi => (hpspec i (Finset.mem_range.mp hi)).2.1.pos
  have hU0_prod : ∏ r ∈ U 0, r = Cstar := by
    have hd0 : d 0 = 0 := by simp [d, E]
    simp only [U, addPart, loPart, hiPart, hd0, Finset.range_zero, Finset.biUnion_empty,
      Finset.image_empty, Finset.empty_union, Nat.Ico_zero_eq_range]
    exact Finset.prod_image hph_inj
  have hU_prod : ∀ {ν}, ν ≤ R' →
      ∏ r ∈ U ν, r = (∏ μ ∈ Finset.range ν, ∏ r ∈ G μ, r) *
        ((∏ i ∈ Finset.range (d ν), p i) * ∏ i ∈ Finset.Ico (d ν) s, (p i + h₀)) := by
    intro ν hν
    have hsub1 : (Finset.range (d ν) : Set ℕ) ⊆ Finset.range s := by
      intro i hi
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hi) (hd_le_s hν)))
    have hsub2 : (Finset.Ico (d ν) s : Set ℕ) ⊆ Finset.range s := by
      intro i hi
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
    rw [Finset.prod_union (hdisj_add hν), Finset.prod_union (hdisj_lohi hν),
      Finset.prod_biUnion (hG_pw hν), Finset.prod_image (hp_inj.mono hsub1),
      Finset.prod_image (hph_inj.mono hsub2)]
  refine ⟨h₀, R', Δ₁, Cstar, Padd, Ppairs, U, hh2, hhup, hR'1, rfl,
    hPadd_mem, hPadd_bound, hPpairs_mem, hPpairs_bound, hΔ₁_le, hCstar_pos, ?_,
    hU0_prod, ?_, ?_⟩
  · intro ν hν
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rcases Finset.mem_union.mp hr with hA | hB
      · refine Finset.mem_union_left _ ?_
        rcases Finset.mem_biUnion.mp hA with ⟨μ, hμ, hrG⟩
        exact Finset.mem_biUnion.mpr
          ⟨μ, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hμ) hν), hrG⟩
      · refine Finset.mem_union_right _ ?_
        rcases Finset.mem_union.mp hB with hL | hH
        · rcases Finset.mem_image.mp hL with ⟨i, hi, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem p
            (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (hd_le_s hν))))
        · rcases Finset.mem_image.mp hH with ⟨i, hi, rfl⟩
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => p j + h₀)
            (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2))
    · have hsub1 : (Finset.range (d ν) : Set ℕ) ⊆ Finset.range s := fun i hi =>
        Finset.mem_coe.mpr (Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hi) (hd_le_s hν)))
      have hsub2 : (Finset.Ico (d ν) s : Set ℕ) ⊆ Finset.range s := fun i hi =>
        Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
      rw [Finset.sum_union (hdisj_add hν), Finset.sum_union (hdisj_lohi hν),
        Finset.sum_biUnion (hG_pw hν), Finset.sum_image (hp_inj.mono hsub1),
        Finset.sum_image (hph_inj.mono hsub2)]
      have hEeq : ∑ μ ∈ Finset.range ν, ∑ r ∈ G μ, r = d ν * h₀ := (hEdvd hν).symm
      have hsplit : Δ₁ = (∑ i ∈ Finset.range (d ν), p i) + d ν * h₀ +
          ∑ i ∈ Finset.Ico (d ν) s, (p i + h₀) := by
        dsimp only [Δ₁]
        rw [← Finset.sum_range_add_sum_Ico _ (hd_le_s hν), Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [hEeq, hsplit]; ring
    · have hsub : U ν ⊆ Padd ∪ Ppairs := by
        intro r hr
        rcases Finset.mem_union.mp hr with hA | hB
        · rcases Finset.mem_biUnion.mp hA with ⟨μ, hμ, hrG⟩
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨μ, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hμ) hν), hrG⟩)
        · rcases Finset.mem_union.mp hB with hL | hH
          · rcases Finset.mem_image.mp hL with ⟨i, hi, rfl⟩
            exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p
              (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (hd_le_s hν)))))
          · rcases Finset.mem_image.mp hH with ⟨i, hi, rfl⟩
            exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem (fun j => p j + h₀)
                (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)))
      have hb1 : 1 ≤ b ^ 3 := Nat.one_le_pow 3 b (by omega)
      have hca : Padd.card ≤ z := by nlinarith
      have hcp : Ppairs.card ≤ y := by nlinarith
      calc (U ν).card ≤ (Padd ∪ Ppairs).card := Finset.card_le_card hsub
        _ ≤ Padd.card + Ppairs.card := Finset.card_union_le _ _
        _ ≤ 2 * y := by omega
  · rw [hU_prod le_rfl]
    have hadd_prod : ∏ μ ∈ Finset.range R', ∏ r ∈ G μ, r ≤ (2 * z) ^ (h₀ * R') := by
      calc ∏ μ ∈ Finset.range R', ∏ r ∈ G μ, r
          ≤ ∏ _μ ∈ Finset.range R', (2 * z) ^ h₀ := by
            refine Finset.prod_le_prod' fun μ hμ => ?_
            have hμ' := Finset.mem_range.mp hμ
            calc ∏ r ∈ G μ, r ≤ ∏ _r ∈ G μ, (2 * z) :=
                  Finset.prod_le_prod' fun r hr => (hGmem μ hμ' r hr).2.2
              _ = (2 * z) ^ h₀ := by rw [Finset.prod_const, hGcard μ hμ']
        _ = ((2 * z) ^ h₀) ^ R' := by rw [Finset.prod_const, Finset.card_range]
        _ = (2 * z) ^ (h₀ * R') := (pow_mul _ _ _).symm
    have hpair_prod :
        (∏ i ∈ Finset.range (d R'), p i) * ∏ i ∈ Finset.Ico (d R') s, (p i + h₀) ≤ Cstar := by
      dsimp only [Cstar]
      rw [← Finset.prod_range_mul_prod_Ico _ (hd_le_s le_rfl)]
      exact Nat.mul_le_mul_right _ (Finset.prod_le_prod' fun i _ => Nat.le_add_right _ _)
    rw [mul_comm Cstar]
    exact Nat.mul_le_mul hadd_prod hpair_prod
  · intro ν hν
    rw [hU_prod hν.le, hU_prod hν, Finset.prod_range_succ]
    have hdle : d ν ≤ d (ν + 1) := hd_mono (Nat.le_succ ν)
    have hd1s : d (ν + 1) ≤ s := hd_le_s hν
    have hsplit_lo : ∏ i ∈ Finset.range (d (ν + 1)), p i =
        (∏ i ∈ Finset.range (d ν), p i) * ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), p i :=
      (Finset.prod_range_mul_prod_Ico p hdle).symm
    have hsplit_hi : ∏ i ∈ Finset.Ico (d ν) s, (p i + h₀) =
        (∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), (p i + h₀)) *
          ∏ i ∈ Finset.Ico (d (ν + 1)) s, (p i + h₀) :=
      (Finset.prod_Ico_consecutive (fun i => p i + h₀) hdle hd1s).symm
    rw [hsplit_lo, hsplit_hi]
    have hcore : (cQuot + 1) * ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), (p i + h₀) ≤
        (∏ r ∈ G ν, r) * ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), p i := by
      have hG_ge : y ≤ ∏ r ∈ G ν, r := by
        calc y = z ^ 2 := by rw [sq, hy_eq]
          _ ≤ z ^ h₀ := Nat.pow_le_pow_right (by positivity) hh2
          _ = ∏ _r ∈ G ν, z := by rw [Finset.prod_const, hGcard ν hν]
          _ ≤ ∏ r ∈ G ν, r := Finset.prod_le_prod' fun r hr => (hGmem ν hν r hr).2.1.le
      have hratio_real : (∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), (p i + h₀ : ℝ)) ≤
          3 * ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), (p i : ℝ) := by
        have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
        have hstep_real : ∀ i ∈ Finset.Ico (d ν) (d (ν + 1)),
            (p i + h₀ : ℝ) ≤ Real.exp ((h₀ : ℝ) / (y : ℝ)) * (p i : ℝ) := by
          intro i hi
          have hpi_gt : (y : ℝ) < (p i : ℝ) := by
            exact_mod_cast (hpspec i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hd1s)).2.2.1
          have hpi_pos : (0 : ℝ) < (p i : ℝ) := lt_trans hy_pos hpi_gt
          have h1 : (h₀ : ℝ) / (p i : ℝ) ≤ (h₀ : ℝ) / (y : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg h₀) hy_pos hpi_gt.le
          have h2 : 1 + (h₀ : ℝ) / (p i : ℝ) ≤ Real.exp ((h₀ : ℝ) / (y : ℝ)) := by
            have he := Real.add_one_le_exp ((h₀ : ℝ) / (y : ℝ))
            linarith
          calc (p i + h₀ : ℝ) = (1 + (h₀ : ℝ) / (p i : ℝ)) * (p i : ℝ) := by field_simp
            _ ≤ Real.exp ((h₀ : ℝ) / (y : ℝ)) * (p i : ℝ) :=
                mul_le_mul_of_nonneg_right h2 hpi_pos.le
        have hexp_le : Real.exp ((h₀ : ℝ) / (y : ℝ)) ^ (d (ν + 1) - d ν) ≤ 3 := by
          rw [← Real.exp_nat_mul]
          have hnum_nat : (d (ν + 1) - d ν) * h₀ ≤ y := by
            have h1 : (d (ν + 1) - d ν) * h₀ ≤ 2 * z * (20 * b) :=
              Nat.mul_le_mul (hd_step hν) hhup
            have h2 : 80 * c ≤ z := by
              have hrec : ∀ n : ℕ, 64 ≤ n → 80 * n ≤ 2 ^ n := by
                intro n hn
                induction n, hn using Nat.le_induction with
                | base => norm_num
                | succ n hn ih => rw [pow_succ]; omega
              exact hrec c hc
            calc (d (ν + 1) - d ν) * h₀ ≤ 2 * z * (20 * (2 * c)) := h1
              _ = z * (80 * c) := by ring
              _ ≤ z * z := Nat.mul_le_mul_left z h2
              _ = y := hy_eq
          have hle1 : ((d (ν + 1) - d ν : ℕ) : ℝ) * ((h₀ : ℝ) / (y : ℝ)) ≤ 1 := by
            rw [mul_div_assoc', div_le_one hy_pos]
            exact_mod_cast hnum_nat
          exact le_trans (Real.exp_le_exp.mpr hle1) (by linarith [exp_one_lt_three])
        calc ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), (p i + h₀ : ℝ)
            ≤ ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)),
                (Real.exp ((h₀ : ℝ) / (y : ℝ)) * (p i : ℝ)) :=
              by gcongr with i hi; exact hstep_real i hi
          _ = Real.exp ((h₀ : ℝ) / (y : ℝ)) ^ (d (ν + 1) - d ν) *
                ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), (p i : ℝ) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
          _ ≤ 3 * ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), (p i : ℝ) :=
              mul_le_mul_of_nonneg_right hexp_le
                (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      have hratio_nat : ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), (p i + h₀) ≤
          3 * ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), p i := by
        exact_mod_cast hratio_real
      have hy_cQ : 3 * (cQuot + 1) ≤ y := by
        calc 3 * (cQuot + 1) ≤ 2 ^ 128 := by simp only [cQuot]; norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      calc (cQuot + 1) * ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), (p i + h₀)
          ≤ (cQuot + 1) * (3 * ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), p i) :=
            Nat.mul_le_mul_left _ hratio_nat
        _ = (3 * (cQuot + 1)) * ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), p i := by ring
        _ ≤ y * ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), p i := Nat.mul_le_mul_right _ hy_cQ
        _ ≤ (∏ r ∈ G ν, r) * ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), p i :=
            Nat.mul_le_mul_right _ hG_ge
    set common := (∏ μ ∈ Finset.range ν, ∏ r ∈ G μ, r) *
      (∏ i ∈ Finset.range (d ν), p i) * ∏ i ∈ Finset.Ico (d (ν + 1)) s, (p i + h₀)
    calc (cQuot + 1) *
          ((∏ μ ∈ Finset.range ν, ∏ r ∈ G μ, r) *
            ((∏ i ∈ Finset.range (d ν), p i) *
              ((∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), (p i + h₀)) *
                ∏ i ∈ Finset.Ico (d (ν + 1)) s, (p i + h₀))))
        = common * ((cQuot + 1) * ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), (p i + h₀)) := by ring
      _ ≤ common * ((∏ r ∈ G ν, r) * ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), p i) :=
          Nat.mul_le_mul_left common hcore
      _ = ((∏ μ ∈ Finset.range ν, ∏ r ∈ G μ, r) * ∏ r ∈ G ν, r) *
            (((∏ i ∈ Finset.range (d ν), p i) * ∏ i ∈ Finset.Ico (d ν) (d (ν + 1)), p i) *
              ∏ i ∈ Finset.Ico (d (ν + 1)) s, (p i + h₀)) := by ring

/-! ### Section 5: Two-regime Richert prime subset-sum decomposition -/

private def basePrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 29}

private def baseMod : ℕ := 14804790

private lemma basePrimes_prime : ∀ p ∈ basePrimes, p.Prime := by
  intro p hp
  simp only [basePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma basePrimes_le : ∀ p ∈ basePrimes, p ≤ 29 := by
  intro p hp
  simp only [basePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma prime_dvd_baseMod_iff {p : ℕ} (hp : p.Prime) :
    p ∣ baseMod ↔ p ∈ basePrimes := by
  have hprod : baseMod = ∏ r ∈ basePrimes, r := by
    simp only [baseMod, basePrimes]; norm_num
  constructor
  · intro hdvd
    have hmem : p ∈ baseMod.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hdvd, by simp [baseMod]⟩
    rwa [hprod, primeFactors_prod_primes basePrimes_prime] at hmem
  · intro hmem
    rw [hprod]
    exact Finset.dvd_prod_of_mem _ hmem

private lemma subset_sum_insert_step {S : Finset ℕ} {B q : ℕ}
    (hcov : ∀ n, 7 ≤ n → n ≤ B → ∃ F ⊆ S, ∑ p ∈ F, p = n)
    (hq_not : q ∉ S) (hq_le : q + 6 ≤ B) :
    ∀ n, 7 ≤ n → n ≤ B + q → ∃ F ⊆ insert q S, ∑ p ∈ F, p = n := by
  intro n hn7 hnBq
  by_cases hnB : n ≤ B
  · obtain ⟨F, hFS, hsum⟩ := hcov n hn7 hnB
    exact ⟨F, Finset.Subset.trans hFS (Finset.subset_insert q S), hsum⟩
  · obtain ⟨F, hFS, hsum⟩ := hcov (n - q) (by omega) (by omega)
    have hqF : q ∉ F := fun h => hq_not (hFS h)
    refine ⟨insert q F, Finset.insert_subset_insert q hFS, ?_⟩
    rw [Finset.sum_insert hqF, hsum]; omega

private lemma basePrimes_subset_sum :
    ∀ n, 7 ≤ n → n ≤ 80 → ∃ F ⊆ basePrimes, ∑ p ∈ F, p = n := by
  have h5 : ∀ n, 7 ≤ n → n ≤ 21 → ∃ F ⊆ ({2, 3, 5, 7, 11} : Finset ℕ), ∑ p ∈ F, p = n := by
    intro n hn7 hn21
    have hsub : ∀ F : Finset ℕ, (∀ x ∈ F, x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 11) →
        F ⊆ ({2, 3, 5, 7, 11} : Finset ℕ) := by
      intro F hF x hx; rcases hF x hx with rfl | rfl | rfl | rfl | rfl <;> simp
    interval_cases n
    · exact ⟨{7}, hsub _ (by simp), by norm_num⟩
    · exact ⟨{3, 5}, hsub _ (by simp), by norm_num⟩
    · exact ⟨{2, 7}, hsub _ (by simp), by norm_num⟩
    · exact ⟨{3, 7}, hsub _ (by simp), by norm_num⟩
    · exact ⟨{11}, hsub _ (by simp), by norm_num⟩
    · exact ⟨{5, 7}, hsub _ (by simp), by norm_num⟩
    · exact ⟨{2, 11}, hsub _ (by simp), by norm_num⟩
    · exact ⟨{3, 11}, hsub _ (by simp), by norm_num⟩
    · exact ⟨{3, 5, 7}, hsub _ (by simp), by norm_num⟩
    · exact ⟨{5, 11}, hsub _ (by simp), by norm_num⟩
    · exact ⟨{2, 3, 5, 7}, hsub _ (by simp), by norm_num⟩
    · exact ⟨{7, 11}, hsub _ (by simp), by norm_num⟩
    · exact ⟨{3, 5, 11}, hsub _ (by simp), by norm_num⟩
    · exact ⟨{2, 7, 11}, hsub _ (by simp), by norm_num⟩
    · exact ⟨{3, 7, 11}, hsub _ (by simp), by norm_num⟩
  have h6 := subset_sum_insert_step h5 (q := 13) (by norm_num) (by omega)
  have h7 := subset_sum_insert_step h6 (q := 17) (by norm_num) (by omega)
  have h8 := subset_sum_insert_step h7 (q := 29) (by norm_num) (by omega)
  intro n hn7 hn80
  obtain ⟨F, hF, hsum⟩ := h8 n hn7 (by omega)
  refine ⟨F, Finset.Subset.trans hF ?_, hsum⟩
  intro x hx
  simp only [basePrimes, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  omega

/-- Dyadic Richert regime: builds a pool of at most `14 + 2 * jMax` available primes `≤ 2^{jMax+1}`
whose subset sums cover every integer in `[7, 4 · 2^{jMax+1}]`. -/
private lemma dyadic_richert_cover {jMax : ℕ} {forb : Finset ℕ} (hjMax : 5 ≤ jMax)
    (hbase : Disjoint basePrimes forb)
    (hdyad : ∀ j, 5 ≤ j → j ≤ jMax → 2 ≤ ((dyadicPrimes (2 ^ j)).filter (· ∉ forb)).card)
    (htop : 6 ≤ ((dyadicPrimes (2 ^ jMax)).filter (· ∉ forb)).card) :
    ∀ n, 7 ≤ n → n ≤ 4 * 2 ^ (jMax + 1) →
      ∃ F : Finset ℕ, (∀ p ∈ F, p.Prime ∧ p ≤ 2 ^ (jMax + 1) ∧ p ∉ forb) ∧
        F.card ≤ 14 + 2 * jMax ∧ ∑ p ∈ F, p = n := by
  have hchain : ∀ j, 5 ≤ j → j ≤ jMax →
      ∃ (S : Finset ℕ) (B : ℕ),
        (∀ p ∈ S, p.Prime ∧ p ≤ 2 ^ j ∧ p ∉ forb) ∧
        S.card ≤ 8 + 2 * (j - 5) ∧
        2 ^ (j + 1) + 6 ≤ B ∧
        (∀ n, 7 ≤ n → n ≤ B → ∃ F ⊆ S, ∑ p ∈ F, p = n) := by
    intro j hj5 hjj
    induction j, hj5 using Nat.le_induction with
    | base =>
      refine ⟨basePrimes, 80, ?_, ?_, by norm_num, basePrimes_subset_sum⟩
      · intro p hp
        exact ⟨basePrimes_prime p hp, le_trans (basePrimes_le p hp) (by norm_num),
          Finset.disjoint_left.mp hbase hp⟩
      · simp only [basePrimes]
        repeat refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
        simp
    | succ j hj5 ih =>
      obtain ⟨S, B, hS, hScard, hB, hcov⟩ := ih (by omega)
      set D' := (dyadicPrimes (2 ^ j)).filter (· ∉ forb)
      have h2 : 1 < D'.card := lt_of_lt_of_le (by omega : 1 < 2) (hdyad j hj5 (by omega))
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp h2
      obtain ⟨⟨hq₁_lo, hq₁_hi⟩, hq₁_pr⟩ := mem_dyadicPrimes.mp (Finset.mem_filter.mp hq₁).1
      obtain ⟨⟨hq₂_lo, hq₂_hi⟩, hq₂_pr⟩ := mem_dyadicPrimes.mp (Finset.mem_filter.mp hq₂).1
      have hq₁_nf : q₁ ∉ forb := (Finset.mem_filter.mp hq₁).2
      have hq₂_nf : q₂ ∉ forb := (Finset.mem_filter.mp hq₂).2
      have hq₁_nS : q₁ ∉ S := fun h => absurd (hS q₁ h).2.1 (by omega)
      have hq₂_nS : q₂ ∉ insert q₁ S := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hne.symm, fun h => absurd (hS q₂ h).2.1 (by omega)⟩
      have h2j1 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
      have hcov1 := subset_sum_insert_step hcov hq₁_nS (by omega)
      have hcov2 := subset_sum_insert_step hcov1 hq₂_nS (by omega)
      refine ⟨insert q₂ (insert q₁ S), B + q₁ + q₂, ?_, ?_, ?_, hcov2⟩
      · intro p hp
        simp only [Finset.mem_insert] at hp
        rcases hp with rfl | rfl | hpS
        · exact ⟨hq₂_pr, by omega, hq₂_nf⟩
        · exact ⟨hq₁_pr, by omega, hq₁_nf⟩
        · obtain ⟨hpr, hle, hnf⟩ := hS p hpS
          exact ⟨hpr, le_trans hle (by omega), hnf⟩
      · have hc1 : (insert q₂ (insert q₁ S)).card ≤ S.card + 2 := by
          exact le_trans (Finset.card_insert_le _ _)
            (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
        omega
      · have : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [pow_succ]; ring
        omega
  obtain ⟨S₀, B₀, hS₀, hS₀_card, hB₀, hcov₀⟩ := hchain jMax hjMax le_rfl
  set Dtop := (dyadicPrimes (2 ^ jMax)).filter (· ∉ forb)
  obtain ⟨T, hTD, hTcard⟩ := Finset.exists_subset_card_eq htop
  have haddT : ∀ (U : Finset ℕ), U ⊆ Dtop →
      ∃ B : ℕ, B₀ + U.card * 2 ^ jMax ≤ B ∧
        (∀ n, 7 ≤ n → n ≤ B → ∃ F ⊆ U ∪ S₀, ∑ p ∈ F, p = n) := by
    intro U hUD
    induction U using Finset.cons_induction with
    | empty =>
      refine ⟨B₀, by simp, fun n h1 h2 => ?_⟩
      simpa only [Finset.empty_union] using hcov₀ n h1 h2
    | cons q V hqV ih =>
      obtain ⟨B, hB, hcov⟩ := ih (Finset.Subset.trans (Finset.subset_cons hqV) hUD)
      have hqD : q ∈ Dtop := hUD (Finset.mem_cons_self q V)
      obtain ⟨⟨hq_lo, hq_hi⟩, _⟩ := mem_dyadicPrimes.mp (Finset.mem_filter.mp hqD).1
      have hqn : q ∉ V ∪ S₀ := by
        simp only [Finset.mem_union, not_or]
        exact ⟨hqV, fun h => absurd (hS₀ q h).2.1 (by omega)⟩
      have h2j1 : 2 * 2 ^ jMax = 2 ^ (jMax + 1) := by rw [pow_succ]; ring
      have hcov' := subset_sum_insert_step hcov hqn (by omega)
      refine ⟨B + q, ?_, fun n h1 h2 => ?_⟩
      · rw [Finset.card_cons, add_mul, one_mul]; omega
      · simpa only [Finset.cons_eq_insert, Finset.insert_union] using hcov' n h1 h2
  obtain ⟨Bfin, hBfin, hcov_fin⟩ := haddT T hTD
  have hBfin_ge : 4 * 2 ^ (jMax + 1) ≤ Bfin := by
    rw [hTcard] at hBfin
    have : 2 ^ (jMax + 1) = 2 * 2 ^ jMax := by rw [pow_succ]; ring
    omega
  intro n hn7 hnle
  obtain ⟨F, hFS, hsum⟩ := hcov_fin n hn7 (le_trans hnle hBfin_ge)
  refine ⟨F, ?_, ?_, hsum⟩
  · intro p hp
    rcases Finset.mem_union.mp (hFS hp) with hpT | hpS
    · have hpD := hTD hpT
      obtain ⟨⟨_, hhi⟩, hpr⟩ := mem_dyadicPrimes.mp (Finset.mem_filter.mp hpD).1
      have : 2 * 2 ^ jMax = 2 ^ (jMax + 1) := by rw [pow_succ]; ring
      exact ⟨hpr, by omega, (Finset.mem_filter.mp hpD).2⟩
    · obtain ⟨hpr, hle, hnf⟩ := hS₀ p hpS
      have : 2 ^ jMax ≤ 2 ^ (jMax + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact ⟨hpr, le_trans hle this, hnf⟩
  · calc F.card ≤ (T ∪ S₀).card := Finset.card_le_card hFS
      _ ≤ T.card + S₀.card := Finset.card_union_le _ _
      _ ≤ 14 + 2 * jMax := by omega

/-- Greedy quarter-halving reduction from `w` down to `B₀` avoiding any forbidden set `forb` and
all previously selected primes. -/
private lemma greedy_richert_reduce {B₀ : ℕ} (hB₀ : 14 ≤ B₀) :
    ∀ (k w : ℕ) (forb : Finset ℕ),
      7 ≤ w → w < 2 ^ k * B₀ →
      (∀ (u : ℕ) (acc : Finset ℕ), B₀ < u → u ≤ w → acc.card ≤ 3 * k →
        ∃ q ∈ dyadicPrimes (u / 4), q ∉ forb ∧ q ∉ acc) →
      ∃ (G : Finset ℕ) (rem : ℕ),
        (∀ q ∈ G, q.Prime ∧ B₀ / 4 < q ∧ q ≤ w / 2 ∧ q ∉ forb) ∧
        G.card ≤ 3 * k ∧
        7 ≤ rem ∧ rem ≤ B₀ ∧
        w = rem + ∑ q ∈ G, q := by
  have hone : ∀ {u B : ℕ} {forb acc : Finset ℕ},
      14 ≤ B → B < u →
      (∃ q ∈ dyadicPrimes (u / 4), q ∉ forb ∧ q ∉ acc) →
      ∃ q, q.Prime ∧ B / 4 < q ∧ q ≤ u / 2 ∧ q ∉ forb ∧ q ∉ acc ∧
        7 ≤ u - q ∧ 4 * (u - q) ≤ 3 * u ∧ u = (u - q) + q := by
    intro u B forb acc hB hBu ⟨q, hqD, hqF, hqA⟩
    obtain ⟨⟨hlo, hhi⟩, hpr⟩ := mem_dyadicPrimes.mp hqD
    exact ⟨q, hpr, by omega, by omega, hqF, hqA, by omega, by omega, by omega⟩
  intro k
  induction k with
  | zero =>
    intro w forb hw7 hwlt _
    simp only [pow_zero, one_mul] at hwlt
    exact ⟨∅, w, by simp, by simp, hw7, hwlt.le, by simp⟩
  | succ k ih =>
    intro w forb hw7 hwlt hstep
    by_cases hw0 : w ≤ B₀
    · exact ⟨∅, w, by simp, by simp, hw7, hw0, by simp⟩
    push Not at hw0
    obtain ⟨q₁, hq₁p, hq₁lo, hq₁hi, hq₁f, _, hw₁7, hw₁le, hw₁eq⟩ :=
      hone hB₀ hw0 (hstep w ∅ hw0 le_rfl (by simp))
    set w₁ := w - q₁
    by_cases hw1 : w₁ ≤ B₀
    · refine ⟨{q₁}, w₁, ?_, by simp; omega, hw₁7, hw1, by simpa using hw₁eq⟩
      intro q hq; rw [Finset.mem_singleton.mp hq]; exact ⟨hq₁p, hq₁lo, hq₁hi, hq₁f⟩
    push Not at hw1
    obtain ⟨q₂, hq₂p, hq₂lo, hq₂hi, hq₂f, hq₂a, hw₂7, hw₂le, hw₂eq⟩ :=
      hone hB₀ hw1 (hstep w₁ {q₁} hw1 (by omega) (by simp; omega))
    set w₂ := w₁ - q₂
    have hq₂ne₁ : q₂ ≠ q₁ := by simpa using hq₂a
    by_cases hw2 : w₂ ≤ B₀
    · refine ⟨{q₂, q₁}, w₂, ?_, ?_, hw₂7, hw2, ?_⟩
      · intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact ⟨hq₂p, hq₂lo, by omega, hq₂f⟩
        · exact ⟨hq₁p, hq₁lo, hq₁hi, hq₁f⟩
      · refine le_trans (Finset.card_insert_le _ _) (by simp; omega)
      · rw [Finset.sum_pair hq₂ne₁]; omega
    push Not at hw2
    have hcard12 : ({q₂, q₁} : Finset ℕ).card ≤ 3 * (k + 1) :=
      le_trans (Finset.card_insert_le _ _) (by simp; omega)
    obtain ⟨q₃, hq₃p, hq₃lo, hq₃hi, hq₃f, hq₃a, hw₃7, hw₃le, hw₃eq⟩ :=
      hone hB₀ hw2 (hstep w₂ {q₂, q₁} hw2 (by omega) hcard12)
    set w₃ := w₂ - q₃
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq₃a
    have hw₃_lt : w₃ < 2 ^ k * B₀ := by
      have h64 : 64 * w₃ ≤ 27 * w := by omega
      have hwlt' : w < 2 * (2 ^ k * B₀) := by rwa [pow_succ', mul_assoc] at hwlt
      omega
    let forb' : Finset ℕ := insert q₃ (insert q₂ (insert q₁ forb))
    have hstep' : ∀ (u : ℕ) (acc : Finset ℕ), B₀ < u → u ≤ w₃ → acc.card ≤ 3 * k →
        ∃ q ∈ dyadicPrimes (u / 4), q ∉ forb' ∧ q ∉ acc := by
      intro u acc huB huw hacc
      let acc' : Finset ℕ := insert q₃ (insert q₂ (insert q₁ acc))
      have hacc' : acc'.card ≤ 3 * (k + 1) := by
        dsimp only [acc']
        have h1 := Finset.card_insert_le q₃ (insert q₂ (insert q₁ acc))
        have h2 := Finset.card_insert_le q₂ (insert q₁ acc)
        have h3 := Finset.card_insert_le q₁ acc
        omega
      obtain ⟨q, hqD, hqF, hqA⟩ := hstep u acc' huB (by omega) hacc'
      simp only [acc', Finset.mem_insert, not_or] at hqA
      refine ⟨q, hqD, ?_, hqA.2.2.2⟩
      simp only [forb', Finset.mem_insert, not_or]
      exact ⟨hqA.1, hqA.2.1, hqA.2.2.1, hqF⟩
    obtain ⟨G', rem, hG', hG'card, hrem7, hremB, hrem_eq⟩ :=
      ih w₃ forb' hw₃7 hw₃_lt hstep'
    have hq₁nG : q₁ ∉ G' := fun h => (hG' q₁ h).2.2.2 (by simp [forb'])
    have hq₂nG : q₂ ∉ insert q₁ G' := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hq₂ne₁, fun h => (hG' q₂ h).2.2.2 (by simp [forb'])⟩
    have hq₃nG : q₃ ∉ insert q₂ (insert q₁ G') := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hq₃a.1, hq₃a.2, fun h => (hG' q₃ h).2.2.2 (by simp [forb'])⟩
    refine ⟨insert q₃ (insert q₂ (insert q₁ G')), rem, ?_, ?_, hrem7, hremB, ?_⟩
    · intro q hq
      simp only [Finset.mem_insert] at hq
      rcases hq with rfl | rfl | rfl | hqG
      · exact ⟨hq₃p, hq₃lo, by omega, hq₃f⟩
      · exact ⟨hq₂p, hq₂lo, by omega, hq₂f⟩
      · exact ⟨hq₁p, hq₁lo, hq₁hi, hq₁f⟩
      · obtain ⟨hp, hlo, hhi, hnf⟩ := hG' q hqG
        have hnf₀ : q ∉ forb := fun h => hnf (by simp [forb', h])
        exact ⟨hp, hlo, by omega, hnf₀⟩
    · have h1 := Finset.card_insert_le q₃ (insert q₂ (insert q₁ G'))
      have h2 := Finset.card_insert_le q₂ (insert q₁ G')
      have h3 := Finset.card_insert_le q₁ G'
      omega
    · rw [Finset.sum_insert hq₃nG, Finset.sum_insert hq₂nG, Finset.sum_insert hq₁nG]
      omega


private lemma log2_div_self_step {d t : ℕ} (hd : 16 ≤ d) (ht : t ≤ 2 ^ (d / 2)) :
    t * d < 2 ^ d := by
  have hd_lt : d < 2 ^ (d - d / 2) := by
    have hrec : ∀ n : ℕ, 16 ≤ n → n < 2 ^ (n - n / 2) := by
      intro n hn
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hs : n ≤ 17
        · interval_cases n <;> norm_num
        · have hprev := ih (n - 2) (by omega) (by omega)
          have hsub : n - n / 2 = (n - 2 - (n - 2) / 2) + 1 := by omega
          rw [hsub, pow_succ]; omega
    exact hrec d hd
  calc t * d < 2 ^ (d / 2) * 2 ^ (d - d / 2) :=
        Nat.mul_lt_mul_of_le_of_lt ht hd_lt (by positivity)
    _ = 2 ^ d := by rw [← pow_add, show d / 2 + (d - d / 2) = d by omega]

/-- Combined two-regime Richert decomposition of the shared deficit `w ∈ [7, p_{m-1} + 6]`. -/
private lemma exists_richert_shared {K m L c w : ℕ} {Padd Ppairs Mpf : Finset ℕ}
    (hL : L = Nat.log 2 K) (hL64 : 64 ≤ L) (hc : 64 ≤ c)
    (hcL : 2 * c ≤ L) (hc_big : 640 * L * c ≤ 2 ^ (c / 2))
    (hm_lo : K / 3 < m) (hm_hi : m ≤ K)
    (hPadd_mem : ∀ r ∈ Padd, r.Prime ∧ 2 ^ c < r ∧ r ≤ 2 * 2 ^ c)
    (hPadd_card : 400 * (2 * c) ^ 3 * Padd.card ≤ 2 ^ c)
    (hPpairs_mem : ∀ r ∈ Ppairs, r.Prime ∧ 2 ^ (2 * c) < r ∧ r ≤ 2 * 2 ^ (2 * c))
    (hPpairs_card : 100 * (2 * c) ^ 3 * Ppairs.card ≤ 2 ^ (2 * c))
    (hMcard : Mpf.card ≤ 3 * L)
    (hMbase : Disjoint basePrimes Mpf)
    (hMdyad : ∀ j, 5 ≤ j → j ≤ c / 2 → 2 ≤ ((dyadicPrimes (2 ^ j)).filter (· ∉ Mpf)).card)
    (hw7 : 7 ≤ w) (hw_hi : w ≤ nthPrime (m - 1) + 6) :
    ∃ T : Finset ℕ,
      (∀ r ∈ T, r.Prime ∧ r < nthPrime (m - 1)) ∧
      Disjoint T (Mpf ∪ (Padd ∪ Ppairs)) ∧
      T.card ≤ 8 * L ∧
      ∏ r ∈ T, r ≤ K ^ (16 * L) ∧
      ∑ r ∈ T, r = w := by
  have hKpos : 0 < K := by
    exact Nat.pos_of_ne_zero fun hk0 => by simp [hk0] at hL; omega
  have hKL : 2 ^ L ≤ K := by rw [hL]; exact Nat.pow_log_le_self 2 (by omega)
  have hK1024 : 1024 ≤ K :=
    le_trans (by norm_num : 1024 ≤ 2 ^ 10)
      (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hKL)
  set jMax := c / 2
  set b := 2 * c
  set z := 2 ^ c
  set y := 2 ^ b
  set B₀ := 4 * 2 ^ (jMax + 1)
  let forb : Finset ℕ := Mpf ∪ (Padd ∪ Ppairs)
  have h2j_lt_z : 2 ^ (jMax + 1) < z :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hforb_small : ∀ {r : ℕ}, r ≤ 2 ^ (jMax + 1) → (r ∈ forb ↔ r ∈ Mpf) := by
    intro r hr
    simp only [forb, Finset.mem_union]
    refine ⟨fun h => ?_, Or.inl⟩
    rcases h with hM | hA | hP
    · exact hM
    · exact absurd (hPadd_mem r hA).2.1 (by omega)
    · have : z < y := Nat.pow_lt_pow_right (by omega) (by omega)
      exact absurd (hPpairs_mem r hP).2.1 (by omega)
  have hbase_forb : Disjoint basePrimes forb := by
    rw [Finset.disjoint_left]
    intro r hr hrf
    have hrle : r ≤ 2 ^ (jMax + 1) :=
      le_trans (basePrimes_le r hr)
        (le_trans (by norm_num : 29 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega)))
    exact Finset.disjoint_left.mp hMbase hr ((hforb_small hrle).mp hrf)
  have hfilt_eq : ∀ j, j ≤ jMax →
      (dyadicPrimes (2 ^ j)).filter (· ∉ forb) = (dyadicPrimes (2 ^ j)).filter (· ∉ Mpf) := by
    intro j hj
    refine Finset.filter_congr fun r hr => ?_
    have hrle : r ≤ 2 ^ (jMax + 1) := by
      have h1 : r ≤ 2 ^ (j + 1) := by
        rw [pow_succ, mul_comm]; exact (mem_dyadicPrimes.mp hr).1.2
      exact le_trans h1 (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hj))
    exact not_congr (hforb_small hrle)
  have hdyad_forb : ∀ j, 5 ≤ j → j ≤ jMax →
      2 ≤ ((dyadicPrimes (2 ^ j)).filter (· ∉ forb)).card := by
    intro j hj5 hjj; rw [hfilt_eq j hjj]; exact hMdyad j hj5 hjj
  have htop_forb : 6 ≤ ((dyadicPrimes (2 ^ jMax)).filter (· ∉ forb)).card := by
    rw [hfilt_eq jMax le_rfl]
    have h2j_16384 : 16384 ≤ 2 ^ jMax :=
      le_trans (by norm_num : 16384 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by omega) (by omega))
    have hd := dyadicPrimes_card_ge_div h2j_16384
    rw [Nat.log_pow (by omega)] at hd
    have hcard_ge : 3 * L + 6 ≤ (dyadicPrimes (2 ^ jMax)).card := by
      refine le_trans ?_ hd
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      have : (3 * L + 6) * (4 * jMax) ≤ 640 * L * c := by
        have hjc : jMax ≤ c := Nat.div_le_self c 2
        nlinarith
      exact le_trans this hc_big
    have hsplit := Finset.card_filter_add_card_filter_not (s := dyadicPrimes (2 ^ jMax)) (· ∉ Mpf)
    have hbad : ((dyadicPrimes (2 ^ jMax)).filter (fun r => ¬ r ∉ Mpf)).card ≤ Mpf.card := by
      refine Finset.card_le_card fun r hr => ?_
      have := (Finset.mem_filter.mp hr).2
      simpa using this
    omega
  have hp_lt_K2 : nthPrime (m - 1) + 6 < K ^ 2 := by
    have hm1_le : m - 1 ≤ K := by omega
    have hp1 : nthPrime (m - 1) ≤ nthPrime K := nthPrime_strictMono.monotone hm1_le
    have hp2 : nthPrime K ≤ 24 * K * L := by rw [hL]; exact nthPrime_upper (by omega)
    have h24L : 24 * L + 6 < K := by
      have hrec : ∀ n : ℕ, 64 ≤ n → 24 * n + 6 < 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ n hn ih => rw [pow_succ]; omega
      exact lt_of_lt_of_le (hrec L hL64) hKL
    nlinarith
  set kSteps := 2 * L + 2
  have hw_pow : w < 2 ^ kSteps * B₀ := by
    have hK_lt : K < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by omega) K
    have hK2 : K ^ 2 < 2 ^ kSteps := by
      calc K ^ 2 < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hK_lt (by omega)
        _ = 2 ^ kSteps := by rw [← pow_mul]; congr 1; omega
    have hBpos : 1 ≤ B₀ := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
    calc w < K ^ 2 := lt_of_le_of_lt hw_hi hp_lt_K2
      _ < 2 ^ kSteps := hK2
      _ ≤ 2 ^ kSteps * B₀ := Nat.le_mul_of_pos_right _ hBpos
  have hstep : ∀ (u : ℕ) (acc : Finset ℕ), B₀ < u → u ≤ w → acc.card ≤ 3 * kSteps →
      ∃ r ∈ dyadicPrimes (u / 4), r ∉ forb ∧ r ∉ acc := by
    intro u acc huB _ hacc
    set x := u / 4
    have hx_ge : 2 ^ (jMax + 1) ≤ x := by omega
    have hx16384 : 16384 ≤ x :=
      le_trans (by norm_num : 16384 ≤ 2 ^ 14)
        (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hx_ge)
    set d := Nat.log 2 x
    have hd_ge : jMax + 1 ≤ d := by
      simpa only [Nat.log_pow (by omega : 1 < 2)] using Nat.log_mono_right (b := 2) hx_ge
    have hxd : 2 ^ d ≤ x := Nat.pow_log_le_self 2 (by omega)
    have hdx_pos : 0 < 4 * d := by omega
    have hDcard : x / (4 * d) ≤ (dyadicPrimes x).card := dyadicPrimes_card_ge_div hx16384
    have hpart1 : Mpf.card + acc.card < x / (16 * d) := by
      have hma : Mpf.card + acc.card + 1 ≤ 10 * L + 1 := by omega
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
      refine le_trans (Nat.mul_le_mul_right _ hma) ?_
      have h160 : (10 * L + 1) * (16 * d) ≤ 320 * L * d := by
        calc (10 * L + 1) * (16 * d) ≤ (20 * L) * (16 * d) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = 320 * L * d := by ring
      refine le_trans h160 (le_of_lt ?_)
      by_cases hdb : d ≤ b
      · calc 320 * L * d ≤ 320 * L * (2 * c) := Nat.mul_le_mul_left _ hdb
          _ = 640 * L * c := by ring
          _ ≤ 2 ^ jMax := hc_big
          _ < 2 ^ (jMax + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
          _ ≤ x := hx_ge
      · have h320L : 320 * L ≤ 2 ^ (d / 2) := by
          refine le_trans (by calc 320 * L ≤ 640 * L * 1 := by omega
              _ ≤ 640 * L * c := Nat.mul_le_mul_left _ (by omega))
            (le_trans hc_big (Nat.pow_le_pow_right (by omega) (by omega)))
        exact lt_of_lt_of_le (log2_div_self_step (by omega) h320L) hxd
    have hpart2 : ((dyadicPrimes x).filter (· ∈ Padd)).card ≤ x / (16 * d) := by
      by_cases hxz : 2 * x ≤ z
      · have hemp : (dyadicPrimes x).filter (· ∈ Padd) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro r hr hrA
          have := (mem_dyadicPrimes.mp hr).1.2
          have := (hPadd_mem r hrA).2.1
          omega
        simp [hemp]
      · refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
        have hle_c : ((dyadicPrimes x).filter (· ∈ Padd)).card ≤ Padd.card :=
          Finset.card_le_card fun _ hr => (Finset.mem_filter.mp hr).2
        by_cases hdb2 : d ≤ b ^ 2
        · have hb16 : 16 * b ^ 2 ≤ 200 * b ^ 3 := by
            calc 16 * b ^ 2 ≤ 200 * b ^ 2 := Nat.mul_le_mul_right _ (by omega)
              _ ≤ 200 * b ^ 3 := Nat.mul_le_mul_left 200
                  (Nat.pow_le_pow_right (by omega) (by omega))
          have h200 : 200 * b ^ 3 * Padd.card ≤ x := by
            have : 2 * (200 * b ^ 3 * Padd.card) ≤ 2 * x := by
              calc 2 * (200 * b ^ 3 * Padd.card) = 400 * b ^ 3 * Padd.card := by ring
                _ ≤ z := hPadd_card
                _ ≤ 2 * x := by omega
            omega
          calc ((dyadicPrimes x).filter (· ∈ Padd)).card * (16 * d)
              ≤ Padd.card * (16 * b ^ 2) := Nat.mul_le_mul hle_c (Nat.mul_le_mul_left 16 hdb2)
            _ ≤ Padd.card * (200 * b ^ 3) := Nat.mul_le_mul_left _ hb16
            _ = 200 * b ^ 3 * Padd.card := mul_comm _ _
            _ ≤ x := h200
        · have hz_half : 16 * z ≤ 2 ^ (d / 2) := by
            rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
            refine Nat.pow_le_pow_right (by omega) ?_
            have h4c : 4 * c * c < d := by
              have : b ^ 2 = 4 * c * c := by dsimp only [b]; ring
              omega
            have hc2 : 64 * c ≤ c * c := Nat.mul_le_mul_right c hc
            have h4c' : 4 * (c * c) < d := by simpa only [mul_assoc] using h4c
            omega
          have hpc : Padd.card ≤ z :=
            le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega)
              (Nat.one_le_pow 3 b (by omega)))) hPadd_card
          calc ((dyadicPrimes x).filter (· ∈ Padd)).card * (16 * d)
              ≤ z * (16 * d) := Nat.mul_le_mul_right _ (le_trans hle_c hpc)
            _ = (16 * z) * d := by ring
            _ ≤ x := le_trans (log2_div_self_step (by omega) hz_half).le hxd
    have hpart3 : ((dyadicPrimes x).filter (· ∈ Ppairs)).card ≤ x / (16 * d) := by
      by_cases hxy : 2 * x ≤ y
      · have hemp : (dyadicPrimes x).filter (· ∈ Ppairs) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro r hr hrP
          have := (mem_dyadicPrimes.mp hr).1.2
          have := (hPpairs_mem r hrP).2.1
          omega
        simp [hemp]
      · refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
        have hle_c : ((dyadicPrimes x).filter (· ∈ Ppairs)).card ≤ Ppairs.card :=
          Finset.card_le_card fun _ hr => (Finset.mem_filter.mp hr).2
        by_cases hdb2 : d ≤ b ^ 2
        · have hb16 : 16 * b ^ 2 ≤ 50 * b ^ 3 := by
            calc 16 * b ^ 2 ≤ 50 * b ^ 2 := Nat.mul_le_mul_right _ (by omega)
              _ ≤ 50 * b ^ 3 := Nat.mul_le_mul_left 50
                  (Nat.pow_le_pow_right (by omega) (by omega))
          have h50 : 50 * b ^ 3 * Ppairs.card ≤ x := by
            have : 2 * (50 * b ^ 3 * Ppairs.card) ≤ 2 * x := by
              calc 2 * (50 * b ^ 3 * Ppairs.card) = 100 * b ^ 3 * Ppairs.card := by ring
                _ ≤ y := hPpairs_card
                _ ≤ 2 * x := by omega
            omega
          calc ((dyadicPrimes x).filter (· ∈ Ppairs)).card * (16 * d)
              ≤ Ppairs.card * (16 * b ^ 2) := Nat.mul_le_mul hle_c (Nat.mul_le_mul_left 16 hdb2)
            _ ≤ Ppairs.card * (50 * b ^ 3) := Nat.mul_le_mul_left _ hb16
            _ = 50 * b ^ 3 * Ppairs.card := mul_comm _ _
            _ ≤ x := h50
        · have hy_half : 16 * y ≤ 2 ^ (d / 2) := by
            rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
            refine Nat.pow_le_pow_right (by omega) ?_
            have h4c : 4 * c * c < d := by
              have : b ^ 2 = 4 * c * c := by dsimp only [b]; ring
              omega
            have hc2 : 64 * c ≤ c * c := Nat.mul_le_mul_right c hc
            have h4c' : 4 * (c * c) < d := by simpa only [mul_assoc] using h4c
            dsimp only [b]; omega
          have hpc : Ppairs.card ≤ y :=
            le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega)
              (Nat.one_le_pow 3 b (by omega)))) hPpairs_card
          calc ((dyadicPrimes x).filter (· ∈ Ppairs)).card * (16 * d)
              ≤ y * (16 * d) := Nat.mul_le_mul_right _ (le_trans hle_c hpc)
            _ = (16 * y) * d := by ring
            _ ≤ x := le_trans (log2_div_self_step (by omega) hy_half).le hxd
    classical
    let bad : Finset ℕ := (dyadicPrimes x).filter (fun r => r ∈ forb ∨ r ∈ acc)
    have hbad_lt : bad.card < (dyadicPrimes x).card := by
      have hsub : bad ⊆ Mpf ∪ acc ∪
          ((dyadicPrimes x).filter (· ∈ Padd) ∪ (dyadicPrimes x).filter (· ∈ Ppairs)) := by
        intro r hr
        obtain ⟨hrD, hcond⟩ := Finset.mem_filter.mp hr
        simp only [forb, Finset.mem_union, Finset.mem_filter] at hcond ⊢
        rcases hcond with (hM | hA | hP) | hAc
        · exact Or.inl (Or.inl hM)
        · exact Or.inr (Or.inl ⟨hrD, hA⟩)
        · exact Or.inr (Or.inr ⟨hrD, hP⟩)
        · exact Or.inl (Or.inr hAc)
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_union_le (Mpf ∪ acc)
        ((dyadicPrimes x).filter (· ∈ Padd) ∪ (dyadicPrimes x).filter (· ∈ Ppairs))
      have hc3 := Finset.card_union_le Mpf acc
      have hc4 := Finset.card_union_le ((dyadicPrimes x).filter (· ∈ Padd))
        ((dyadicPrimes x).filter (· ∈ Ppairs))
      have hsum_div : 3 * (x / (16 * d)) ≤ x / (4 * d) := by
        refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
        have := Nat.mul_div_le x (16 * d)
        linarith
      omega
    have hgood_pos : 0 < ((dyadicPrimes x).filter (fun r => ¬ (r ∈ forb ∨ r ∈ acc))).card := by
      have := Finset.card_filter_add_card_filter_not (s := dyadicPrimes x)
        (fun r => r ∈ forb ∨ r ∈ acc)
      change bad.card + _ = _ at this
      omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hgood_pos
    obtain ⟨hrD, hrn⟩ := Finset.mem_filter.mp hr
    push Not at hrn
    exact ⟨r, hrD, hrn⟩
  have hB₀14 : 14 ≤ B₀ := by
    have : 2 ^ 5 ≤ 2 ^ (jMax + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨G, rem, hG, hGcard, hrem7, hremB, hweq⟩ :=
    greedy_richert_reduce hB₀14 kSteps w forb hw7 hw_pow hstep
  obtain ⟨F, hF, hFcard, hFsum⟩ :=
    dyadic_richert_cover (by omega : 5 ≤ jMax) hbase_forb hdyad_forb htop_forb rem hrem7 hremB
  have hdisjFG : Disjoint F G := by
    rw [Finset.disjoint_left]
    intro r hrF hrG
    have h1 := (hF r hrF).2.1
    have h2 := (hG r hrG).2.1
    have : B₀ / 4 = 2 ^ (jMax + 1) := by dsimp [B₀]; omega
    omega
  have hpm_big : 2 ^ (jMax + 1) < nthPrime (m - 1) := by
    have h1 : 2 ^ (jMax + 1) < 2 ^ L := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : 2 ^ L ≤ K := by rw [hL]; exact Nat.pow_log_le_self 2 (by omega)
    have h3 : K / 3 ≤ m - 1 := by omega
    have h4 := nthPrime_lower (m := m - 1) (by omega)
    have h5 : 24 ≤ Nat.log 2 (m - 1) := by
      have h26 : 2 ^ 26 ≤ K := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hKL
      have h24 : 2 ^ 24 ≤ m - 1 := by
        have : 4 * 2 ^ 24 = 2 ^ 26 := by norm_num
        omega
      simpa only [Nat.log_pow (by omega : 1 < 2)] using Nat.log_mono_right (b := 2) h24
    have h6 : 24 * (m - 1) ≤ (m - 1) * Nat.log 2 (m - 1) := by
      rw [mul_comm 24]; exact Nat.mul_le_mul_left _ h5
    have h7 : 3 * (m - 1) ≤ nthPrime (m - 1) := by omega
    have h8 : 2 * 2 ^ (jMax + 1) ≤ K :=
      le_trans (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)) h2
    omega
  have hTcard : (F ∪ G).card ≤ 8 * L :=
    le_trans (Finset.card_union_le F G) (by omega)
  have hTlt : ∀ r ∈ F ∪ G, r.Prime ∧ r < nthPrime (m - 1) := by
    intro r hr
    rcases Finset.mem_union.mp hr with hrF | hrG
    · exact ⟨(hF r hrF).1, lt_of_le_of_lt (hF r hrF).2.1 hpm_big⟩
    · obtain ⟨hpr, _, hrhi, _⟩ := hG r hrG
      have : 7 ≤ nthPrime (m - 1) := by have := add_two_le_nthPrime (m - 1); omega
      exact ⟨hpr, by omega⟩
  refine ⟨F ∪ G, hTlt, ?_, hTcard, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro r hr hrf
    rcases Finset.mem_union.mp hr with hrF | hrG
    · exact (hF r hrF).2.2 hrf
    · exact (hG r hrG).2.2.2 hrf
  · calc ∏ r ∈ F ∪ G, r
        ≤ ∏ _r ∈ F ∪ G, K ^ 2 :=
          Finset.prod_le_prod' fun r hr =>
            le_of_lt (lt_trans (by have := (hTlt r hr).2; omega) hp_lt_K2)
      _ = (K ^ 2) ^ (F ∪ G).card := Finset.prod_const _
      _ ≤ (K ^ 2) ^ (8 * L) := Nat.pow_le_pow_right (by positivity) hTcard
      _ = K ^ (16 * L) := by rw [← pow_mul]; ring_nf
  · rw [Finset.sum_union hdisjFG, hFsum, ← hweq]

/-! ### Section 6: Positive density of good primorial indices via smooth squarefree triples -/

private lemma exists_three_dyadic_primes {j : ℕ} (hj : 5 ≤ j) :
    ∃ p₁ p₂ p₃ : ℕ,
      p₁ ∈ dyadicPrimes (2 ^ j) ∧ p₂ ∈ dyadicPrimes (2 ^ j) ∧ p₃ ∈ dyadicPrimes (2 ^ j) ∧
      p₁ < p₂ ∧ p₂ < p₃ := by
  have hmk : ∀ {x p : ℕ}, x < p → p ≤ 2 * x → p.Prime → p ∈ dyadicPrimes x :=
    fun h1 h2 hp => mem_dyadicPrimes.mpr ⟨⟨h1, h2⟩, hp⟩
  by_cases hs : j ≤ 13
  · interval_cases j
    · exact ⟨37, 41, 43, hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num), by omega, by omega⟩
    · exact ⟨67, 71, 73, hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num), by omega, by omega⟩
    · exact ⟨131, 137, 139, hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num), by omega, by omega⟩
    · exact ⟨257, 263, 269, hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num), by omega, by omega⟩
    · exact ⟨521, 523, 541, hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num), by omega, by omega⟩
    · exact ⟨1031, 1033, 1039, hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num), by omega, by omega⟩
    · exact ⟨2053, 2063, 2069, hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num), by omega, by omega⟩
    · exact ⟨4099, 4111, 4127, hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num), by omega, by omega⟩
    · exact ⟨8209, 8219, 8221, hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num),
        hmk (by norm_num) (by norm_num) (by norm_num), by omega, by omega⟩
  · have hj14 : 14 ≤ j := by omega
    have hx : 16384 ≤ 2 ^ j :=
      le_trans (by norm_num : 16384 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by omega) hj14)
    have hcard : 3 ≤ (dyadicPrimes (2 ^ j)).card := by
      have hd := dyadicPrimes_card_ge_div hx
      have hlj : Nat.log 2 (2 ^ j) = j := @Nat.log_pow 2 (by omega) j
      rw [hlj] at hd
      refine le_trans ?_ hd
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      have hrec : ∀ n : ℕ, 14 ≤ n → 3 * (4 * n) ≤ 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ n hn ih => rw [pow_succ]; omega
      exact hrec j hj14
    set L := (dyadicPrimes (2 ^ j)).sort (· ≤ ·)
    have hlen : 3 ≤ L.length := by rw [Finset.length_sort]; exact hcard
    have hnd : L.Nodup := (dyadicPrimes (2 ^ j)).sort_nodup (· ≤ ·)
    have hpw : L.Pairwise (· ≤ ·) := (dyadicPrimes (2 ^ j)).pairwise_sort (· ≤ ·)
    have h0 : 0 < L.length := by omega
    have h1 : 1 < L.length := by omega
    have h2 : 2 < L.length := by omega
    have hlt01 : L.get ⟨0, h0⟩ < L.get ⟨1, h1⟩ :=
      lt_of_le_of_ne
        (List.Pairwise.rel_get_of_lt hpw (show (⟨0, h0⟩ : Fin L.length) < ⟨1, h1⟩ by simp))
        ((List.Nodup.get_inj_iff hnd).not.mpr (by simp))
    have hlt12 : L.get ⟨1, h1⟩ < L.get ⟨2, h2⟩ :=
      lt_of_le_of_ne
        (List.Pairwise.rel_get_of_lt hpw (show (⟨1, h1⟩ : Fin L.length) < ⟨2, h2⟩ by simp))
        ((List.Nodup.get_inj_iff hnd).not.mpr (by simp))
    exact ⟨L.get ⟨0, h0⟩, L.get ⟨1, h1⟩, L.get ⟨2, h2⟩,
      (Finset.mem_sort (· ≤ ·)).mp (List.get_mem L ⟨0, h0⟩),
      (Finset.mem_sort (· ≤ ·)).mp (List.get_mem L ⟨1, h1⟩),
      (Finset.mem_sort (· ≤ ·)).mp (List.get_mem L ⟨2, h2⟩),
      hlt01, hlt12⟩

private lemma card_filter_dvd_prog {A d t₀ N : ℕ} (_hd : 0 < d) (hcop : Nat.Coprime d A) :
    ((Finset.Ico t₀ (t₀ + N)).filter (fun t => d ∣ A * t + 1)).card ≤ N / d + 1 := by
  set F := (Finset.Ico t₀ (t₀ + N)).filter (fun t => d ∣ A * t + 1)
  by_cases hne : F.Nonempty
  · set u₀ := F.min' hne
    have hu₀ : u₀ ∈ F := Finset.min'_mem F hne
    have hu₀_dvd : d ∣ A * u₀ + 1 := (Finset.mem_filter.mp hu₀).2
    have hu₀_lo : t₀ ≤ u₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu₀).1).1
    let g : ℕ → ℕ := fun t => (t - u₀) / d
    have hmaps : ∀ t ∈ F, g t ∈ Finset.range (N / d + 1) := by
      intro t ht
      have ht_hi : t < t₀ + N := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).2
      have hsub : t - u₀ < N := Nat.sub_lt_left_of_lt_add (Finset.min'_le F t ht)
        (lt_of_lt_of_le ht_hi (Nat.add_le_add_right hu₀_lo N))
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsub.le))
    have hinj : Set.InjOn g F := by
      intro t₁ ht₁ t₂ ht₂ hgt
      have hge1 : u₀ ≤ t₁ := Finset.min'_le F t₁ ht₁
      have hge2 : u₀ ≤ t₂ := Finset.min'_le F t₂ ht₂
      have hdvd1 : d ∣ t₁ - u₀ := by
        have h1 : d ∣ A * t₁ + 1 := (Finset.mem_filter.mp ht₁).2
        have h2 : d ∣ (A * t₁ + 1) - (A * u₀ + 1) := Nat.dvd_sub h1 hu₀_dvd
        have h3 : (A * t₁ + 1) - (A * u₀ + 1) = A * (t₁ - u₀) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [h3] at h2
        exact hcop.dvd_of_dvd_mul_left h2
      have hdvd2 : d ∣ t₂ - u₀ := by
        have h1 : d ∣ A * t₂ + 1 := (Finset.mem_filter.mp ht₂).2
        have h2 : d ∣ (A * t₂ + 1) - (A * u₀ + 1) := Nat.dvd_sub h1 hu₀_dvd
        have h3 : (A * t₂ + 1) - (A * u₀ + 1) = A * (t₂ - u₀) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [h3] at h2
        exact hcop.dvd_of_dvd_mul_left h2
      have heq : t₁ - u₀ = t₂ - u₀ := by
        rw [← Nat.div_mul_cancel hdvd1, ← Nat.div_mul_cancel hdvd2]
        exact congrArg (· * d) hgt
      omega
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn g hmaps hinj
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma sum_inv_sq_tail (M : ℕ) :
    ∑ n ∈ Finset.Icc 17 M, (1 / ((n : ℝ) ^ 2)) ≤ 1 / 16 := by
  by_cases hM : M < 17
  · have : Finset.Icc 17 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; norm_num
  · have htel : ∀ k : ℕ, 17 ≤ k →
        ∑ n ∈ Finset.Icc 17 k, (1 / ((n : ℝ) ^ 2)) ≤ 1 / 16 - 1 / (k : ℝ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rw [Finset.Icc_self, Finset.sum_singleton]; norm_num
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
        have hstep : 1 / ((k + 1 : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / (k + 1 : ℝ) := by
          rw [div_sub_div _ _ hk_pos.ne' hk1_pos.ne',
            div_le_div_iff₀ (sq_pos_of_pos hk1_pos) (mul_pos hk_pos hk1_pos)]
          nlinarith
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith
    have h := htel M (by omega)
    have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

private lemma sum_inv_four_pow (jMax : ℕ) :
    ∑ j ∈ Finset.Icc 5 jMax, (3 / ((4 : ℝ) ^ j)) ≤ 1 / 256 := by
  by_cases hj : jMax < 5
  · have : Finset.Icc 5 jMax = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; norm_num
  · have htel : ∀ k, 5 ≤ k →
        ∑ j ∈ Finset.Icc 5 k, (3 / ((4 : ℝ) ^ j)) = 1 / 256 - 1 / ((4 : ℝ) ^ k) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton]; norm_num
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
        field_simp; ring
    rw [htel jMax (by omega)]
    have : (0 : ℝ) ≤ 1 / ((4 : ℝ) ^ jMax) := by positivity
    linarith

private def isGoodD1 (Ppool : Finset ℕ) (jMax d : ℕ) : Prop :=
  Nat.Coprime d baseMod ∧ Squarefree d ∧ (∀ r ∈ Ppool, ¬ r ∣ d) ∧
    ∀ j, 5 ≤ j → j ≤ jMax → 2 ≤ ((dyadicPrimes (2 ^ j)).filter (fun r => ¬ r ∣ d)).card

/-- At least `2^a / (8 · baseMod)` integers in `[2^a, 2^{a+1})` satisfy `isGoodD1`. -/
private lemma goodD1_dyadic_card {Ppool : Finset ℕ} {jMax a : ℕ}
    [DecidablePred (isGoodD1 Ppool jMax)] (ha : 64 ≤ a) (_hjMax : 5 ≤ jMax)
    (hP_prime : ∀ r ∈ Ppool, r.Prime ∧ 30 ≤ r)
    (hP_sum : ∑ r ∈ Ppool, (1 / (r : ℝ)) ≤ 1 / 8)
    (hP_card : Ppool.card ≤ 2 ^ (a / 2))
    (hj_le : 3 * jMax ≤ 2 ^ (a / 2)) :
    2 ^ a / (8 * baseMod) ≤ ((Finset.Ico (2 ^ a) (2 ^ (a + 1))).filter
      (isGoodD1 Ppool jMax)).card := by
  classical
  have hMpos : 0 < baseMod := by simp [baseMod]
  set t₀ := 2 ^ a / baseMod + 1
  set N := 2 ^ a / (2 * baseMod)
  have h2a_big : 2 ^ 64 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  have hN_ge : 2 ^ (a - 25) ≤ N := by
    have : 2 * baseMod ≤ 2 ^ 25 := by simp only [baseMod]; norm_num
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    calc 2 ^ (a - 25) * (2 * baseMod)
        ≤ 2 ^ (a - 25) * 2 ^ 25 := Nat.mul_le_mul_left _ this
      _ = 2 ^ a := by rw [← pow_add, show a - 25 + 25 = a by omega]
  have hhalf_small : 64 * 2 ^ (a / 2 + 1) ≤ N := by
    refine le_trans ?_ hN_ge
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hprog_in : ∀ t ∈ Finset.Ico t₀ (t₀ + N),
      baseMod * t + 1 ∈ Finset.Ico (2 ^ a) (2 ^ (a + 1)) := by
    intro t ht
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ht
    have h1 : 2 ^ a < baseMod * t₀ := by
      dsimp only [t₀]; rw [mul_add, mul_one]
      have := Nat.div_add_mod (2 ^ a) baseMod
      have := Nat.mod_lt (2 ^ a) hMpos
      omega
    have h2 : baseMod * (t₀ + N) + 1 < 2 ^ (a + 1) := by
      have ha1 : baseMod * (2 ^ a / baseMod) ≤ 2 ^ a := Nat.mul_div_le _ _
      have ha2 : 2 * baseMod * N ≤ 2 ^ a := Nat.mul_div_le _ _
      have ha3 : 2 * baseMod + 2 < 2 ^ a :=
        lt_of_lt_of_le (by simp only [baseMod]; norm_num : 2 * baseMod + 2 < 2 ^ 64) h2a_big
      have h2a_eq : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [pow_succ]; ring
      have ha2' : baseMod * N + baseMod * N ≤ 2 ^ a := by
        calc baseMod * N + baseMod * N = 2 * baseMod * N := by ring
          _ ≤ 2 ^ a := ha2
      have ht0' : baseMod * (t₀ + N) = baseMod * (2 ^ a / baseMod) + baseMod + baseMod * N := by
        dsimp only [t₀]; ring
      rw [h2a_eq, ht0']
      have hbm : baseMod < baseMod * N + 1 := by
        have hN1 : 1 ≤ N := (Nat.one_le_div_iff (by simp [baseMod])).mpr (by omega)
        exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hN1) (Nat.lt_succ_self _)
      omega
    have hmt1 : baseMod * t₀ ≤ baseMod * t := Nat.mul_le_mul_left _ hlo
    have hmt2 : baseMod * t < baseMod * (t₀ + N) := Nat.mul_lt_mul_of_pos_left hhi hMpos
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hcop_all : ∀ t, Nat.Coprime (baseMod * t + 1) baseMod := fun t => by simp
  set sMax := 2 ^ (a / 2 + 1)
  have hsMax_sq : 2 ^ (a + 1) ≤ sMax ^ 2 := by
    dsimp only [sMax]; rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  let Bsq : Finset ℕ := (Finset.Ico t₀ (t₀ + N)).filter
    (fun t => ¬ Squarefree (baseMod * t + 1))
  let Bpool : Finset ℕ := (Finset.Ico t₀ (t₀ + N)).filter
    (fun t => ∃ r ∈ Ppool, r ∣ baseMod * t + 1)
  let Bdyad : Finset ℕ := (Finset.Ico t₀ (t₀ + N)).filter
    (fun t => ∃ j ∈ Finset.Icc 5 jMax,
      ((dyadicPrimes (2 ^ j)).filter (fun r => ¬ r ∣ baseMod * t + 1)).card < 2)
  have hBsq_le : (Bsq.card : ℝ) ≤ (N : ℝ) / 16 + (sMax : ℝ) := by
    let Psq : Finset ℕ := (Finset.Icc 17 sMax).filter (fun p => p.Prime ∧ p ≠ 17 ∧ p ≠ 29)
    have hsub : Bsq ⊆ Psq.biUnion
        (fun p => (Finset.Ico t₀ (t₀ + N)).filter (fun t => p ^ 2 ∣ baseMod * t + 1)) := by
      intro t ht
      obtain ⟨htI, hnsq⟩ := Finset.mem_filter.mp ht
      obtain ⟨p, hp, hpp⟩ := exists_prime_sq_dvd_of_not_squarefree hnsq
      rw [sq] at hpp
      have hndvdM : ¬ p ∣ baseMod := fun hM => by
        have h1 : p ∣ baseMod * t + 1 := dvd_trans (dvd_mul_left p p) hpp
        have h2 : p ∣ (baseMod * t + 1) - baseMod * t :=
          Nat.dvd_sub h1 (dvd_mul_of_dvd_left hM t)
        exact hp.not_dvd_one (by simpa using h2)
      have hnb : p ∉ basePrimes := fun hb => hndvdM ((prime_dvd_baseMod_iff hp).mpr hb)
      have hp17 : 17 ≤ p ∧ p ≠ 17 ∧ p ≠ 29 := by
        refine ⟨?_, fun h => hnb (by simp [basePrimes, h]), fun h => hnb (by simp [basePrimes, h])⟩
        by_contra hlt
        have hp2 := hp.two_le
        interval_cases p <;> norm_num at hp <;> exact hnb (by simp [basePrimes])
      have hple : p ≤ sMax := by
        have hlt2 : baseMod * t + 1 < 2 ^ (a + 1) := (Finset.mem_Ico.mp (hprog_in t htI)).2
        have hp2_le : p * p ≤ sMax * sMax :=
          le_trans (Nat.le_of_dvd (by omega) hpp) (le_trans hlt2.le (by simpa [sq] using hsMax_sq))
        nlinarith
      exact Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp17.1, hple⟩, hp, hp17.2⟩,
          Finset.mem_filter.mpr ⟨htI, by simpa [sq] using hpp⟩⟩
    have hnat : Bsq.card ≤ ∑ p ∈ Psq, (N / p ^ 2 + 1) := by
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, hpr, hne17, hne29⟩ := Finset.mem_filter.mp hp
      have hp17 : 17 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hcop : Nat.Coprime p baseMod := hpr.coprime_iff_not_dvd.mpr fun h => by
        have hb := (prime_dvd_baseMod_iff hpr).mp h
        simp only [basePrimes, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with h | h | h | h | h | h | h | h <;> omega
      exact card_filter_dvd_prog (by positivity) (hcop.pow_left 2)
    calc (Bsq.card : ℝ)
        ≤ ∑ p ∈ Psq, (((N / p ^ 2 : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
      _ ≤ ∑ p ∈ Psq, ((N : ℝ) * (1 / ((p : ℝ) ^ 2)) + 1) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have : ((N / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((p : ℝ) ^ 2) :=
            Nat.cast_div_le.trans (by simp)
          linarith [show (N : ℝ) / ((p : ℝ) ^ 2) = (N : ℝ) * (1 / ((p : ℝ) ^ 2)) by ring]
      _ = (N : ℝ) * (∑ p ∈ Psq, (1 / ((p : ℝ) ^ 2))) + (Psq.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (N : ℝ) * (1 / 16) + (sMax : ℝ) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)) ?_
          · exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by positivity) (sum_inv_sq_tail sMax)
          · have h1 : Psq.card ≤ (Finset.Icc 17 sMax).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            have h2 : (Finset.Icc 17 sMax).card ≤ sMax := by simp
            exact_mod_cast le_trans h1 h2
      _ = (N : ℝ) / 16 + (sMax : ℝ) := by ring
  have hBpool_le : (Bpool.card : ℝ) ≤ (N : ℝ) / 8 + (sMax : ℝ) := by
    have hsub : Bpool ⊆ Ppool.biUnion
        (fun r => (Finset.Ico t₀ (t₀ + N)).filter (fun t => r ∣ baseMod * t + 1)) := by
      intro t ht
      obtain ⟨htI, r, hrP, hrd⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_biUnion.mpr ⟨r, hrP, Finset.mem_filter.mpr ⟨htI, hrd⟩⟩
    have hnat : Bpool.card ≤ ∑ r ∈ Ppool, (N / r + 1) := by
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
      refine Finset.sum_le_sum fun r hr => ?_
      obtain ⟨hpr, hr30⟩ := hP_prime r hr
      have hcop : Nat.Coprime r baseMod := hpr.coprime_iff_not_dvd.mpr fun h =>
        absurd (basePrimes_le r ((prime_dvd_baseMod_iff hpr).mp h)) (by omega)
      exact card_filter_dvd_prog hpr.pos hcop
    calc (Bpool.card : ℝ)
        ≤ ∑ r ∈ Ppool, (((N / r : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
      _ ≤ ∑ r ∈ Ppool, ((N : ℝ) * (1 / (r : ℝ)) + 1) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have : ((N / r : ℕ) : ℝ) ≤ (N : ℝ) / (r : ℝ) := Nat.cast_div_le
          linarith [show (N : ℝ) / (r : ℝ) = (N : ℝ) * (1 / (r : ℝ)) by ring]
      _ = (N : ℝ) * (∑ r ∈ Ppool, (1 / (r : ℝ))) + (Ppool.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (N : ℝ) * (1 / 8) + (sMax : ℝ) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hP_sum (Nat.cast_nonneg N)) ?_
          have : Ppool.card ≤ sMax :=
            le_trans hP_card (Nat.pow_le_pow_right (by omega) (by omega))
          exact_mod_cast this
      _ = (N : ℝ) / 8 + (sMax : ℝ) := by ring
  have hBdyad_le : (Bdyad.card : ℝ) ≤ (N : ℝ) / 256 + (sMax : ℝ) := by
    let BdyadJ : ℕ → Finset ℕ := fun j => (Finset.Ico t₀ (t₀ + N)).filter
      (fun t => ((dyadicPrimes (2 ^ j)).filter (fun r => ¬ r ∣ baseMod * t + 1)).card < 2)
    have hsub : Bdyad ⊆ (Finset.Icc 5 jMax).biUnion BdyadJ := by
      intro t ht
      simp only [Bdyad, Finset.mem_filter] at ht
      rcases ht with ⟨htI, j, hj, hlt⟩
      exact Finset.mem_biUnion.mpr ⟨j, hj,
        Finset.mem_filter.mpr ⟨htI, by convert hlt using 2⟩⟩
    have hj_bound : ∀ j ∈ Finset.Icc 5 jMax, (BdyadJ j).card ≤ 3 * (N / 4 ^ j + 1) := by
      intro j hj
      have hj5 : 5 ≤ j := (Finset.mem_Icc.mp hj).1
      obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h12, h23⟩ := exists_three_dyadic_primes hj5
      have hpair_sub : BdyadJ j ⊆
          ((Finset.Ico t₀ (t₀ + N)).filter (fun t => p₁ * p₂ ∣ baseMod * t + 1)) ∪
          (((Finset.Ico t₀ (t₀ + N)).filter (fun t => p₁ * p₃ ∣ baseMod * t + 1)) ∪
           ((Finset.Ico t₀ (t₀ + N)).filter (fun t => p₂ * p₃ ∣ baseMod * t + 1))) := by
        intro t ht
        obtain ⟨htI, hlt⟩ := Finset.mem_filter.mp ht
        set m := baseMod * t + 1
        have hpr1 := (mem_dyadicPrimes.mp hp₁).2
        have hpr2 := (mem_dyadicPrimes.mp hp₂).2
        have hpr3 := (mem_dyadicPrimes.mp hp₃).2
        have hmul_dvd : ∀ {u v : ℕ}, u.Prime → v.Prime → u < v → u ∣ m → v ∣ m → u * v ∣ m :=
          fun hu hv huv hdu hdv =>
            (hu.coprime_iff_not_dvd.mpr fun h =>
              absurd ((Nat.prime_dvd_prime_iff_eq hu hv).mp h) huv.ne).mul_dvd_of_dvd_of_dvd hdu hdv
        have htwo : (p₁ ∣ m ∧ p₂ ∣ m) ∨ (p₁ ∣ m ∧ p₃ ∣ m) ∨ (p₂ ∣ m ∧ p₃ ∣ m) := by
          by_contra hnot
          have htwo_not : (¬ p₁ ∣ m ∧ ¬ p₂ ∣ m) ∨ (¬ p₁ ∣ m ∧ ¬ p₃ ∣ m) ∨
              (¬ p₂ ∣ m ∧ ¬ p₃ ∣ m) := by tauto
          have h2le : 2 ≤ ((dyadicPrimes (2 ^ j)).filter (fun r => ¬ r ∣ m)).card := by
            rcases htwo_not with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Finset.one_lt_card.mpr ⟨p₁, Finset.mem_filter.mpr ⟨hp₁, ha⟩,
                p₂, Finset.mem_filter.mpr ⟨hp₂, hb⟩, h12.ne⟩
            · exact Finset.one_lt_card.mpr ⟨p₁, Finset.mem_filter.mpr ⟨hp₁, ha⟩,
                p₃, Finset.mem_filter.mpr ⟨hp₃, hb⟩, (lt_trans h12 h23).ne⟩
            · exact Finset.one_lt_card.mpr ⟨p₂, Finset.mem_filter.mpr ⟨hp₂, ha⟩,
                p₃, Finset.mem_filter.mpr ⟨hp₃, hb⟩, h23.ne⟩
          omega
        simp only [Finset.mem_union, Finset.mem_filter]
        rcases htwo with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨htI, hmul_dvd hpr1 hpr2 h12 ha hb⟩
        · exact Or.inr (Or.inl ⟨htI, hmul_dvd hpr1 hpr3 (lt_trans h12 h23) ha hb⟩)
        · exact Or.inr (Or.inr ⟨htI, hmul_dvd hpr2 hpr3 h23 ha hb⟩)
      have hone_pair : ∀ {u v : ℕ}, u ∈ dyadicPrimes (2 ^ j) → v ∈ dyadicPrimes (2 ^ j) →
          ((Finset.Ico t₀ (t₀ + N)).filter (fun t => u * v ∣ baseMod * t + 1)).card ≤
            N / 4 ^ j + 1 := by
        intro u v hu hv
        obtain ⟨⟨hulo, _⟩, hupr⟩ := mem_dyadicPrimes.mp hu
        obtain ⟨⟨hvlo, _⟩, hvpr⟩ := mem_dyadicPrimes.mp hv
        have h32 : 32 ≤ 2 ^ j :=
            le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) hj5)
        have hcu : Nat.Coprime u baseMod := hupr.coprime_iff_not_dvd.mpr fun h =>
          absurd (basePrimes_le u ((prime_dvd_baseMod_iff hupr).mp h)) (by omega)
        have hcv : Nat.Coprime v baseMod := hvpr.coprime_iff_not_dvd.mpr fun h =>
          absurd (basePrimes_le v ((prime_dvd_baseMod_iff hvpr).mp h)) (by omega)
        have h4j : 4 ^ j ≤ u * v := by
          calc 4 ^ j = 2 ^ j * 2 ^ j := by
                rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, two_mul, pow_add]
            _ ≤ u * v := Nat.mul_le_mul hulo.le hvlo.le
        exact le_trans (card_filter_dvd_prog (mul_pos hupr.pos hvpr.pos) (hcu.mul_left hcv))
          (Nat.add_le_add_right (Nat.div_le_div_left h4j (by positivity)) 1)
      have hc1 := Finset.card_le_card hpair_sub
      have hc2 := Finset.card_union_le
        ((Finset.Ico t₀ (t₀ + N)).filter (fun t => p₁ * p₂ ∣ baseMod * t + 1))
        (((Finset.Ico t₀ (t₀ + N)).filter (fun t => p₁ * p₃ ∣ baseMod * t + 1)) ∪
         ((Finset.Ico t₀ (t₀ + N)).filter (fun t => p₂ * p₃ ∣ baseMod * t + 1)))
      have hc3 := Finset.card_union_le
        ((Finset.Ico t₀ (t₀ + N)).filter (fun t => p₁ * p₃ ∣ baseMod * t + 1))
        ((Finset.Ico t₀ (t₀ + N)).filter (fun t => p₂ * p₃ ∣ baseMod * t + 1))
      have hb1 := hone_pair hp₁ hp₂
      have hb2 := hone_pair hp₁ hp₃
      have hb3 := hone_pair hp₂ hp₃
      omega
    have hnat : Bdyad.card ≤ ∑ j ∈ Finset.Icc 5 jMax, (3 * (N / 4 ^ j) + 3) :=
      le_trans (Finset.card_le_card hsub)
        (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun j hj => by
          have := hj_bound j hj; omega))
    calc (Bdyad.card : ℝ)
        ≤ ∑ j ∈ Finset.Icc 5 jMax, (3 * ((N / 4 ^ j : ℕ) : ℝ) + 3) := by exact_mod_cast hnat
      _ ≤ ∑ j ∈ Finset.Icc 5 jMax, ((N : ℝ) * (3 / ((4 : ℝ) ^ j)) + 3) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have : ((N / 4 ^ j : ℕ) : ℝ) ≤ (N : ℝ) / ((4 : ℝ) ^ j) := by
            simpa using (Nat.cast_div_le (m := N) (n := 4 ^ j) (α := ℝ))
          linarith [show 3 * ((N : ℝ) / ((4 : ℝ) ^ j)) = (N : ℝ) * (3 / ((4 : ℝ) ^ j)) by ring]
      _ = (N : ℝ) * (∑ j ∈ Finset.Icc 5 jMax, (3 / ((4 : ℝ) ^ j))) +
            3 * ((Finset.Icc 5 jMax).card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm 3]
      _ ≤ (N : ℝ) * (1 / 256) + (sMax : ℝ) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left (sum_inv_four_pow jMax) (Nat.cast_nonneg N)) ?_
          have h1 : 3 * (Finset.Icc 5 jMax).card ≤ 3 * jMax := by simp
          have h2 : 3 * jMax ≤ sMax :=
            le_trans hj_le (Nat.pow_le_pow_right (by omega) (by omega))
          exact_mod_cast le_trans h1 h2
      _ = (N : ℝ) / 256 + (sMax : ℝ) := by ring
  let Tgood : Finset ℕ := (Finset.Ico t₀ (t₀ + N)).filter
    (fun t => isGoodD1 Ppool jMax (baseMod * t + 1))
  have hcover : Finset.Ico t₀ (t₀ + N) ⊆ Tgood ∪ (Bsq ∪ (Bpool ∪ Bdyad)) := by
    intro t ht
    by_cases hg : isGoodD1 Ppool jMax (baseMod * t + 1)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hg⟩)
    · refine Finset.mem_union_right _ ?_
      by_cases h1 : Squarefree (baseMod * t + 1)
      · by_cases h2 : ∀ r ∈ Ppool, ¬ r ∣ baseMod * t + 1
        · have h3 : ∃ j ∈ Finset.Icc 5 jMax,
              ((dyadicPrimes (2 ^ j)).filter (fun r => ¬ r ∣ baseMod * t + 1)).card < 2 := by
            by_contra hall
            push Not at hall
            refine hg ⟨hcop_all t, h1, h2, fun j hj5 hjj => ?_⟩
            convert hall j (Finset.mem_Icc.mpr ⟨hj5, hjj⟩) using 2
          refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          simp only [Bdyad, Finset.mem_filter]
          obtain ⟨j, hj, hlt⟩ := h3
          exact ⟨ht, j, hj, by convert hlt using 2⟩
        · push Not at h2
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨ht, h2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h1⟩)
  have hTgood_real : (N : ℝ) / 2 ≤ (Tgood.card : ℝ) := by
    have hnat : N ≤ Tgood.card + Bsq.card + Bpool.card + Bdyad.card := by
      have hc0 : N = (Finset.Ico t₀ (t₀ + N)).card := by simp
      have hc1 := Finset.card_le_card hcover
      have hc2 := Finset.card_union_le Tgood (Bsq ∪ (Bpool ∪ Bdyad))
      have hc3 := Finset.card_union_le Bsq (Bpool ∪ Bdyad)
      have hc4 := Finset.card_union_le Bpool Bdyad
      omega
    have hreal : (N : ℝ) ≤ (Tgood.card : ℝ) + (Bsq.card : ℝ) + (Bpool.card : ℝ) +
        (Bdyad.card : ℝ) := by exact_mod_cast hnat
    have hs_real : 64 * (sMax : ℝ) ≤ (N : ℝ) := by exact_mod_cast hhalf_small
    linarith
  have hTgood_le : Tgood.card ≤
      ((Finset.Ico (2 ^ a) (2 ^ (a + 1))).filter (isGoodD1 Ppool jMax)).card := by
    convert Finset.card_le_card_of_injOn (fun t => baseMod * t + 1) ?_ ?_
    · intro t ht
      obtain ⟨htI, hg⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hprog_in t htI, hg⟩
    · intro t₁ _ t₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hMpos (Nat.succ.inj heq)
  have hdiv : 2 ^ a / (8 * baseMod) ≤ Tgood.card := by
    have h2T : N ≤ 2 * Tgood.card :=
      by exact_mod_cast (by linarith : (N : ℝ) ≤ 2 * (Tgood.card : ℝ))
    have : 2 ^ a / (8 * baseMod) ≤ N / 2 := by
      dsimp only [N]
      rw [Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_left (by omega) (by positivity)
    omega
  exact le_trans hdiv hTgood_le

private def cGoodDen : ℕ := 19327352832 * baseMod

private lemma cGoodDen_pos : 0 < cGoodDen := by simp [cGoodDen, baseMod]

/-- Positive-density construction of primorial indices `m ∈ (⌊K/3⌋, K]` admitting a smooth
squarefree target `M` just below `S_m - Δ₁ - 7`. -/
private lemma exists_good_indices {K L c Δ₁ : ℕ} {Ppool : Finset ℕ}
    (hL : L = Nat.log 2 K) (hL400 : 400 ≤ L) (hc : 64 ≤ c)
    (h2c_small : 4 * c ≤ L / 16)
    (hP_prime : ∀ r ∈ Ppool, r.Prime ∧ 30 ≤ r ∧ r ≤ 2 * 2 ^ (2 * c))
    (hP_sum : ∑ r ∈ Ppool, (1 / (r : ℝ)) ≤ 1 / 8)
    (hP_card : Ppool.card ≤ 2 * 2 ^ (2 * c))
    (hΔ₁ : Δ₁ ≤ 2 * (2 ^ (2 * c)) ^ 2) :
    ∃ G : Finset ℕ,
      G ⊆ Finset.Ioc (K / 3) K ∧
      K ≤ cGoodDen * G.card ∧
      ∀ m ∈ G, ∃ M : ℕ,
        Squarefree M ∧ 2 ≤ M ∧
        (∀ r ∈ M.primeFactors, r < nthPrime (K / 3)) ∧
        Disjoint M.primeFactors Ppool ∧
        Disjoint basePrimes M.primeFactors ∧
        (∀ j, 5 ≤ j → j ≤ c / 2 →
          2 ≤ ((dyadicPrimes (2 ^ j)).filter (· ∉ M.primeFactors)).card) ∧
        M + Δ₁ + 7 ≤ primeSumIdx m ∧
        7 ≤ primeSumIdx m - Δ₁ - M ∧
        primeSumIdx m - Δ₁ - M ≤ nthPrime (m - 1) + 6 := by
  classical
  have hKpos : 0 < K := by
    exact Nat.pos_of_ne_zero fun hk0 => by simp [hk0] at hL; omega
  have hKL : 2 ^ L ≤ K := by rw [hL]; exact Nat.pow_log_le_self 2 (by omega)
  have hK1024 : 1024 ≤ K :=
    le_trans (by norm_num : 1024 ≤ 2 ^ 10)
      (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hKL)
  have hKlt : K < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by omega) K
  set q16 := L / 16
  have hq16 : 25 ≤ q16 := by omega
  set jMax := c / 2
  let Aidx : Finset ℕ := Finset.Ico (8 * q16) (9 * q16)
  let Eidx : Finset ℕ := Finset.Ico (10 * q16) (11 * q16)
  let D1set : ℕ → Finset ℕ := fun a =>
    (Finset.Ico (2 ^ a) (2 ^ (a + 1))).filter (isGoodD1 Ppool jMax)
  let D1all : Finset ℕ := Aidx.biUnion D1set
  let D2all : Finset ℕ := Eidx.biUnion (fun e => dyadicPrimes (2 ^ e))
  have hD1_pw : (Aidx : Set ℕ).PairwiseDisjoint D1set := by
    intro a₁ _ a₂ _ hne
    change Disjoint (D1set a₁) (D1set a₂)
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    obtain ⟨h1lo, h1hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hd₁).1
    obtain ⟨h2lo, h2hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hd₂).1
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exact absurd (lt_of_lt_of_le h1hi (Nat.pow_le_pow_right (by omega) hlt)) (by omega)
    · exact hne rfl
    · exact absurd (lt_of_lt_of_le h2hi (Nat.pow_le_pow_right (by omega) hgt)) (by omega)
  have hD2_pw : (Eidx : Set ℕ).PairwiseDisjoint (fun e => dyadicPrimes (2 ^ e)) := by
    intro e₁ _ e₂ _ hne
    change Disjoint (dyadicPrimes (2 ^ e₁)) (dyadicPrimes (2 ^ e₂))
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    obtain ⟨⟨h1lo, h1hi⟩, _⟩ := mem_dyadicPrimes.mp hr₁
    obtain ⟨⟨h2lo, h2hi⟩, _⟩ := mem_dyadicPrimes.mp hr₂
    rcases lt_trichotomy e₁ e₂ with hlt | rfl | hgt
    · have : 2 * 2 ^ e₁ ≤ 2 ^ e₂ := by
        rw [show 2 * 2 ^ e₁ = 2 ^ (e₁ + 1) by rw [pow_succ]; ring]
        exact Nat.pow_le_pow_right (by omega) hlt
      omega
    · exact hne rfl
    · have : 2 * 2 ^ e₂ ≤ 2 ^ e₁ := by
        rw [show 2 * 2 ^ e₂ = 2 ^ (e₂ + 1) by rw [pow_succ]; ring]
        exact Nat.pow_le_pow_right (by omega) hgt
      omega
  have hD1_sum : (L : ℝ) / (1024 * (baseMod : ℝ)) ≤ ∑ d₁ ∈ D1all, (1 / (d₁ : ℝ)) := by
    rw [Finset.sum_biUnion hD1_pw]
    have hper' : ∀ a ∈ Aidx, (1 : ℝ) / (32 * (baseMod : ℝ)) ≤ ∑ d₁ ∈ D1set a, (1 / (d₁ : ℝ)) := by
      intro a ha
      have ha_lo : 8 * q16 ≤ a := (Finset.mem_Ico.mp ha).1
      have h2c_a : 2 * 2 ^ (2 * c) ≤ 2 ^ (a / 2) := by
        rw [show 2 * 2 ^ (2 * c) = 2 ^ (2 * c + 1) by rw [pow_succ]; ring]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hj_a : 3 * jMax ≤ 2 ^ (a / 2) :=
        le_trans (le_trans (by omega : 3 * jMax ≤ 2 * c)
          (le_trans Nat.lt_two_pow_self.le (by omega))) h2c_a
      have hcard := goodD1_dyadic_card (Ppool := Ppool) (jMax := jMax) (a := a)
        (by omega) (by omega) (fun r hr => ⟨(hP_prime r hr).1, (hP_prime r hr).2.1⟩)
        hP_sum (le_trans hP_card h2c_a) hj_a
      have h1 : 2 ^ a ≤ 16 * baseMod * (D1set a).card := by
        have h8 : 8 * baseMod ≤ 2 ^ a :=
          le_trans (by simp only [baseMod]; norm_num : 8 * baseMod ≤ 2 ^ 60)
            (Nat.pow_le_pow_right (by omega) (by omega))
        have : 2 ^ a ≤ 16 * baseMod * (2 ^ a / (8 * baseMod)) := by
          have hd := Nat.div_add_mod (2 ^ a) (8 * baseMod)
          have hm := Nat.mod_lt (2 ^ a) (show 0 < 8 * baseMod by simp [baseMod])
          have hq1 : 1 ≤ 2 ^ a / (8 * baseMod) :=
            (Nat.one_le_div_iff (by simp [baseMod])).mpr h8
          calc 2 ^ a = 8 * baseMod * (2 ^ a / (8 * baseMod)) + 2 ^ a % (8 * baseMod) := hd.symm
            _ ≤ 8 * baseMod * (2 ^ a / (8 * baseMod)) + 8 * baseMod * 1 := by omega
            _ ≤ 8 * baseMod * (2 ^ a / (8 * baseMod)) +
                8 * baseMod * (2 ^ a / (8 * baseMod)) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ hq1) _
            _ = 16 * baseMod * (2 ^ a / (8 * baseMod)) := by ring
        exact le_trans this (Nat.mul_le_mul_left _ hcard)
      have hcard_ge : (2 : ℝ) ^ a / (16 * (baseMod : ℝ)) ≤ ((D1set a).card : ℝ) := by
        rw [div_le_iff₀ (by simp [baseMod])]
        have hr : (2 : ℝ) ^ a ≤ 16 * (baseMod : ℝ) * ((D1set a).card : ℝ) := by exact_mod_cast h1
        linarith only [hr]
      calc (1 : ℝ) / (32 * (baseMod : ℝ))
          = ((2 : ℝ) ^ a / (16 * (baseMod : ℝ))) * (1 / (2 : ℝ) ^ (a + 1)) := by
            rw [pow_succ, div_mul_div_comm, mul_one, mul_left_comm _ ((2 : ℝ) ^ a),
              div_mul_cancel_left₀ (pow_ne_zero a two_ne_zero)]; ring
        _ ≤ ((D1set a).card : ℝ) * (1 / (2 : ℝ) ^ (a + 1)) :=
            mul_le_mul_of_nonneg_right hcard_ge (by positivity)
        _ = ∑ _d₁ ∈ D1set a, (1 / (2 : ℝ) ^ (a + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ d₁ ∈ D1set a, (1 / (d₁ : ℝ)) := Finset.sum_le_sum fun d₁ hd₁ => by
            obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hd₁).1
            have hd_pos : (0 : ℝ) < (d₁ : ℝ) := by
              exact_mod_cast (Nat.pow_pos (by omega)).trans_le hlo
            exact one_div_le_one_div_of_le hd_pos (by exact_mod_cast hhi.le)
    have hq_ge : (L : ℝ) ≤ 32 * (q16 : ℝ) := by
      have : L ≤ 32 * q16 := by omega
      exact_mod_cast this
    have hAc : Aidx.card = q16 := by simp only [Aidx, Nat.card_Ico]; omega
    calc (L : ℝ) / (1024 * (baseMod : ℝ))
        ≤ (q16 : ℝ) * (1 / (32 * (baseMod : ℝ))) := by
          rw [mul_one_div, show (1024 : ℝ) * baseMod = 32 * (32 * baseMod) by ring,
            div_mul_eq_div_div_swap, div_le_iff₀ (by norm_num)]
          exact (div_le_div_of_nonneg_right hq_ge (by simp [baseMod])).trans_eq (by ring)
      _ = ∑ _a ∈ Aidx, (1 / (32 * (baseMod : ℝ))) := by
          rw [Finset.sum_const, hAc, nsmul_eq_mul]
      _ ≤ ∑ a ∈ Aidx, ∑ d₁ ∈ D1set a, (1 / (d₁ : ℝ)) := Finset.sum_le_sum hper'
  have hD2_sum : (1 : ℝ) / 512 ≤ ∑ d₂ ∈ D2all, (1 / (d₂ : ℝ)) := by
    rw [Finset.sum_biUnion hD2_pw]
    have hper : ∀ e ∈ Eidx, (1 : ℝ) / (16 * (L : ℝ)) ≤
        ∑ d₂ ∈ dyadicPrimes (2 ^ e), (1 / (d₂ : ℝ)) := by
      intro e he
      obtain ⟨helo, hehi⟩ := Finset.mem_Ico.mp he
      have hx : 16384 ≤ 2 ^ e :=
        le_trans (by norm_num : 16384 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by omega) (by omega))
      have hd := dyadicPrimes_card_ge_div hx
      rw [Nat.log_pow (by omega)] at hd
      have h1 : 2 ^ e ≤ 8 * L * (dyadicPrimes (2 ^ e)).card := by
        have h4e : 4 * e ≤ 3 * L := by omega
        have h8 : 4 * e ≤ 2 ^ e :=
          le_trans (by omega : 4 * e ≤ 4 * 11 * q16)
            (le_trans (by
              have hrec : ∀ n : ℕ, 25 ≤ n → 44 * n ≤ 2 ^ (10 * n) := by
                intro n hn
                induction n, hn using Nat.le_induction with
                | base => norm_num
                | succ n hn ih =>
                  rw [show 10 * (n + 1) = 10 * n + 10 by ring, pow_add]; omega
              exact hrec q16 hq16) (Nat.pow_le_pow_right (by omega) helo))
        have hdiv : 2 ^ e ≤ 8 * e * (2 ^ e / (4 * e)) := by
          have hd' := Nat.div_add_mod (2 ^ e) (4 * e)
          have hm' := Nat.mod_lt (2 ^ e) (show 0 < 4 * e by omega)
          have hq1 : 1 ≤ 2 ^ e / (4 * e) := (Nat.one_le_div_iff (by omega)).mpr h8
          have h41 : 4 * e * 1 ≤ 4 * e * (2 ^ e / (4 * e)) := Nat.mul_le_mul_left _ hq1
          linarith only [hd', hm', h41]
        have h8e : 8 * e ≤ 8 * L := by omega
        have : 2 ^ e ≤ 8 * L * (dyadicPrimes (2 ^ e)).card :=
          le_trans hdiv (Nat.mul_le_mul h8e hd)
        exact this
      have hcard_ge : (2 : ℝ) ^ e / (8 * (L : ℝ)) ≤ ((dyadicPrimes (2 ^ e)).card : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        rw [mul_comm]; exact_mod_cast h1
      calc (1 : ℝ) / (16 * (L : ℝ))
          = ((2 : ℝ) ^ e / (8 * (L : ℝ))) * (1 / (2 * (2 : ℝ) ^ e)) := by
            rw [div_mul_div_comm, mul_one, ← mul_assoc, mul_comm _ ((2 : ℝ) ^ e),
              div_mul_cancel_left₀ (pow_ne_zero e two_ne_zero)]; ring
        _ ≤ ((dyadicPrimes (2 ^ e)).card : ℝ) * (1 / (2 * (2 : ℝ) ^ e)) :=
            mul_le_mul_of_nonneg_right hcard_ge (by positivity)
        _ = ∑ _d₂ ∈ dyadicPrimes (2 ^ e), (1 / (2 * (2 : ℝ) ^ e)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ d₂ ∈ dyadicPrimes (2 ^ e), (1 / (d₂ : ℝ)) := Finset.sum_le_sum fun d₂ hd₂ => by
            obtain ⟨⟨_, hhi⟩, hpr⟩ := mem_dyadicPrimes.mp hd₂
            have hpos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast hpr.pos
            exact one_div_le_one_div_of_le hpos (by exact_mod_cast hhi)
    have hEc : Eidx.card = q16 := by simp only [Eidx, Nat.card_Ico]; omega
    have hq_ge : (L : ℝ) ≤ 32 * (q16 : ℝ) := by exact_mod_cast (by omega : L ≤ 32 * q16)
    calc (1 : ℝ) / 512
        ≤ (q16 : ℝ) * (1 / (16 * (L : ℝ))) := by
          rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith only [hq_ge]
      _ = ∑ _e ∈ Eidx, (1 / (16 * (L : ℝ))) := by rw [Finset.sum_const, hEc, nsmul_eq_mul]
      _ ≤ ∑ e ∈ Eidx, ∑ d₂ ∈ dyadicPrimes (2 ^ e), (1 / (d₂ : ℝ)) := Finset.sum_le_sum hper
  let Xof : ℕ × ℕ → ℕ := fun pair =>
    (primeSumIdx K - Δ₁ - 7) / (2 * (pair.1 * pair.2))
  let triples : Finset (Σ _ : ℕ × ℕ, ℕ) :=
    (D1all ×ˢ D2all).sigma (fun pair => dyadicPrimes (Xof pair))
  let prodMap : (Σ _ : ℕ × ℕ, ℕ) → ℕ := fun t => t.1.1 * t.1.2 * t.2
  have hSK_low : K ^ 2 * L ≤ 64 * primeSumIdx K := by
    rw [hL]; exact primeSumIdx_lower (by omega)
  have hSK_up : primeSumIdx K ≤ 24 * K ^ 2 * L := by
    rw [hL]; exact primeSumIdx_upper (by omega)
  have hΔ_tiny : Δ₁ + 7 ≤ K := by
    have h1 : 2 * (2 ^ (2 * c)) ^ 2 + 7 ≤ 2 ^ (4 * c + 2) := by
      rw [← pow_mul, show 2 * c * 2 = 4 * c by ring, pow_add]
      have : 8 ≤ 2 ^ (4 * c) :=
        le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
      have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
      rw [h4]; omega
    exact le_trans (by omega) (le_trans h1
      (le_trans (Nat.pow_le_pow_right (by omega) (by omega : 4 * c + 2 ≤ L)) hKL))
  have hpair_bounds : ∀ {pair : ℕ × ℕ}, pair ∈ D1all ×ˢ D2all →
      1 ≤ pair.1 ∧ pair.1 < 2 ^ (9 * q16) ∧
      2 ^ (10 * q16) < pair.2 ∧ pair.2 ≤ 2 ^ (11 * q16 + 1) ∧ pair.2.Prime ∧
      2 ^ (18 * q16) ≤ pair.1 * pair.2 ∧ pair.1 * pair.2 ≤ 2 ^ (20 * q16 + 1) ∧
      isGoodD1 Ppool jMax pair.1 := by
    intro pair hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rcases Finset.mem_biUnion.mp h1 with ⟨a, ha, hd₁⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨e, he, hd₂⟩
    obtain ⟨halo, hahi⟩ := Finset.mem_Ico.mp ha
    obtain ⟨helo, hehi⟩ := Finset.mem_Ico.mp he
    obtain ⟨hd₁I, hd₁g⟩ := Finset.mem_filter.mp hd₁
    obtain ⟨hd₁lo, hd₁hi⟩ := Finset.mem_Ico.mp hd₁I
    obtain ⟨⟨hd₂lo, hd₂hi⟩, hd₂p⟩ := mem_dyadicPrimes.mp hd₂
    have h1_ge : 2 ^ (8 * q16) ≤ pair.1 :=
      le_trans (Nat.pow_le_pow_right (by omega) halo) hd₁lo
    have h1_lt : pair.1 < 2 ^ (9 * q16) :=
      lt_of_lt_of_le hd₁hi (Nat.pow_le_pow_right (by omega) hahi)
    have h2_gt : 2 ^ (10 * q16) < pair.2 :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) helo) hd₂lo
    have h2_le : pair.2 ≤ 2 ^ (11 * q16 + 1) := by
      have h1' : pair.2 ≤ 2 ^ (e + 1) := by rw [pow_succ, mul_comm]; exact hd₂hi
      exact le_trans h1' (Nat.pow_le_pow_right (by omega) (by omega))
    refine ⟨lt_of_lt_of_le (by positivity) h1_ge, h1_lt, h2_gt, h2_le, hd₂p, ?_, ?_, hd₁g⟩
    · calc 2 ^ (18 * q16) = 2 ^ (8 * q16) * 2 ^ (10 * q16) := by rw [← pow_add]; ring_nf
        _ ≤ pair.1 * pair.2 := Nat.mul_le_mul h1_ge h2_gt.le
    · calc pair.1 * pair.2 ≤ 2 ^ (9 * q16) * 2 ^ (11 * q16 + 1) :=
            Nat.mul_le_mul h1_lt.le h2_le
        _ = 2 ^ (20 * q16 + 1) := by rw [← pow_add]; ring_nf
  have hX_bounds : ∀ {pair : ℕ × ℕ}, pair ∈ D1all ×ˢ D2all →
      2 ^ (11 * q16 + 1) < Xof pair ∧
      primeSumIdx K ≤ 3 * (pair.1 * pair.2) * Xof pair ∧
      2 * Xof pair < nthPrime (K / 3) ∧
      primeSumIdx (K / 3) < pair.1 * pair.2 * Xof pair := by
    intro pair hp
    obtain ⟨_, _, _, _, _, hplo, hphi, _⟩ := hpair_bounds hp
    have hprod_lt_K2 : 12 * (pair.1 * pair.2) * 2 ^ (11 * q16 + 2) ≤ K ^ 2 := by
      calc 12 * (pair.1 * pair.2) * 2 ^ (11 * q16 + 2)
          ≤ 2 ^ 4 * 2 ^ (20 * q16 + 1) * 2 ^ (11 * q16 + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hphi) le_rfl
        _ = 2 ^ (31 * q16 + 7) := by rw [← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = (2 ^ L) ^ 2 := by rw [← pow_mul, mul_comm]
        _ ≤ K ^ 2 := Nat.pow_le_pow_left hKL 2
    have hSK_ge_prod : 24 * (pair.1 * pair.2) * 2 ^ (11 * q16 + 2) ≤ primeSumIdx K := by
      have h1 : 64 * (24 * (pair.1 * pair.2) * 2 ^ (11 * q16 + 2)) ≤ K ^ 2 * L := by
        rw [show 64 * (24 * (pair.1 * pair.2) * 2 ^ (11 * q16 + 2)) =
          128 * (12 * (pair.1 * pair.2) * 2 ^ (11 * q16 + 2)) by ring, mul_comm (K ^ 2) L]
        exact Nat.mul_le_mul (by omega) hprod_lt_K2
      exact Nat.le_of_mul_le_mul_left (h1.trans hSK_low) (by omega)
    have hnum_ge : 5 * primeSumIdx K ≤ 6 * (primeSumIdx K - Δ₁ - 7) := by
      have : K ^ 2 * 64 ≤ 64 * primeSumIdx K := (Nat.mul_le_mul_left _ (by omega)).trans hSK_low
      have : 6 * K ≤ K ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right K (by omega)
      omega
    have hp12_pos : 0 < pair.1 * pair.2 :=
      lt_of_lt_of_le (Nat.zero_lt_of_lt (Nat.one_lt_pow (by omega) (by omega))) hplo
    have hX_gt : 2 ^ (11 * q16 + 1) < Xof pair := by
      dsimp only [Xof]
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
      have h1p : 1 ≤ 2 ^ (11 * q16 + 1) := Nat.one_le_pow _ _ (by omega)
      calc (2 ^ (11 * q16 + 1) + 1) * (2 * (pair.1 * pair.2))
          ≤ (2 * 2 ^ (11 * q16 + 1)) * (2 * (pair.1 * pair.2)) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (pair.1 * pair.2) * (2 * 2 ^ (11 * q16 + 1)) := by ring
        _ = 2 * (pair.1 * pair.2) * 2 ^ (11 * q16 + 2) := by rw [pow_succ]; ring
        _ ≤ 6 * (pair.1 * pair.2) * 2 ^ (11 * q16 + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ ≤ primeSumIdx K - Δ₁ - 7 := by
            have h24 : 6 * (6 * (pair.1 * pair.2) * 2 ^ (11 * q16 + 2)) ≤
                6 * (primeSumIdx K - Δ₁ - 7) :=
              le_trans (by
                calc 6 * (6 * (pair.1 * pair.2) * 2 ^ (11 * q16 + 2))
                    = 36 * ((pair.1 * pair.2) * 2 ^ (11 * q16 + 2)) := by ring
                  _ ≤ 120 * ((pair.1 * pair.2) * 2 ^ (11 * q16 + 2)) :=
                      Nat.mul_le_mul_right _ (by omega)
                  _ = 5 * (24 * (pair.1 * pair.2) * 2 ^ (11 * q16 + 2)) := by ring)
                (le_trans (Nat.mul_le_mul_left 5 hSK_ge_prod) hnum_ge)
            exact Nat.le_of_mul_le_mul_left h24 (by omega)
    have h3 : primeSumIdx K ≤ 3 * (pair.1 * pair.2) * Xof pair := by
      have hdiv := Nat.div_add_mod (primeSumIdx K - Δ₁ - 7) (2 * (pair.1 * pair.2))
      have hmod :=
        Nat.mod_lt (primeSumIdx K - Δ₁ - 7) (show 0 < 2 * (pair.1 * pair.2) by omega)
      change 2 * (pair.1 * pair.2) * Xof pair + _ = _ at hdiv
      have hΔ_pd : Δ₁ + 7 ≤ 2 * (pair.1 * pair.2) := by
        have h1 : Δ₁ + 7 ≤ 2 * 2 ^ (4 * c) + 7 := Nat.add_le_add_right
          (by simpa [← pow_mul, show 2 * c * 2 = 4 * c by ring] using hΔ₁) 7
        have h2 : 2 * 2 ^ (4 * c) + 7 ≤ 2 ^ (18 * q16) := by
          have hpow : 2 ^ (4 * c + 2) ≤ 2 ^ (18 * q16) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h1c : 7 ≤ 2 ^ (4 * c) := le_trans (by norm_num : 7 ≤ 2 ^ 4)
            (Nat.pow_le_pow_right (by omega) (by omega))
          rw [pow_add] at hpow; norm_num at hpow; omega
        exact le_trans (le_trans h1 h2) (by omega)
      have hsum3 : 2 * (pair.1 * pair.2) * Xof pair + (pair.1 * pair.2) * Xof pair =
          3 * (pair.1 * pair.2) * Xof pair := by ring
      have hX4 : 4 ≤ Xof pair := le_of_lt (lt_of_le_of_lt
        (le_trans (by norm_num : 4 ≤ 2 ^ 2)
          (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 11 * q16 + 1))) hX_gt)
      have h4pd : 4 * (pair.1 * pair.2) ≤ (pair.1 * pair.2) * Xof pair := by
        simpa [mul_comm] using Nat.mul_le_mul_left (pair.1 * pair.2) hX4
      omega
    have h2X_lt : 2 * Xof pair < nthPrime (K / 3) := by
      have h2X_le : 2 * Xof pair * (pair.1 * pair.2) ≤ primeSumIdx K := by
        have hmd := Nat.mul_div_le (primeSumIdx K - Δ₁ - 7) (2 * (pair.1 * pair.2))
        change 2 * (pair.1 * pair.2) * Xof pair ≤ _ at hmd
        have heq : 2 * Xof pair * (pair.1 * pair.2) = 2 * (pair.1 * pair.2) * Xof pair := by ring
        rw [heq]; exact le_trans hmd (by omega)
      have hpK3 : (K / 3) * Nat.log 2 (K / 3) ≤ 8 * nthPrime (K / 3) :=
        nthPrime_lower (by omega)
      have hlogK3 : L - 2 ≤ Nat.log 2 (K / 3) := by
        refine Nat.le_log_of_pow_le (by omega) ?_
        have : 4 * 2 ^ (L - 2) = 2 ^ L := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (L - 2) = L by omega]
        omega
      have hgap : 768 * K < 2 ^ (18 * q16) := by
        calc 768 * K < 2 ^ 10 * 2 ^ (L + 1) :=
              Nat.mul_lt_mul_of_le_of_lt (by norm_num) hKlt (by positivity)
          _ = 2 ^ (L + 11) := by rw [← pow_add, add_comm 10]
          _ ≤ 2 ^ (18 * q16) := Nat.pow_le_pow_right (by omega) (by omega)
      have hK_le4 : K * L ≤ 4 * ((K / 3) * Nat.log 2 (K / 3)) := by
        have h1 : 3 * K ≤ 10 * (K / 3) := by omega
        have h2 : 10 * L ≤ 12 * Nat.log 2 (K / 3) := by omega
        have h12 := Nat.mul_le_mul h1 h2
        have : 30 * (K * L) ≤ 120 * ((K / 3) * Nat.log 2 (K / 3)) := by
          calc 30 * (K * L) = (3 * K) * (10 * L) := by ring
            _ ≤ (10 * (K / 3)) * (12 * Nat.log 2 (K / 3)) := h12
            _ = 120 * ((K / 3) * Nat.log 2 (K / 3)) := by ring
        omega
      have hbig : 24 * K ^ 2 * L < nthPrime (K / 3) * 2 ^ (18 * q16) := by
        have h32 : K * L ≤ 32 * nthPrime (K / 3) := by omega
        calc 24 * K ^ 2 * L = 24 * K * (K * L) := by ring
          _ ≤ 24 * K * (32 * nthPrime (K / 3)) := Nat.mul_le_mul_left _ h32
          _ = nthPrime (K / 3) * (768 * K) := by ring
          _ < nthPrime (K / 3) * 2 ^ (18 * q16) :=
              Nat.mul_lt_mul_of_pos_left hgap (nthPrime_pos _)
      have hchain : 2 * Xof pair * 2 ^ (18 * q16) < nthPrime (K / 3) * 2 ^ (18 * q16) :=
        lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ hplo) (le_trans h2X_le hSK_up)) hbig
      exact Nat.lt_of_mul_lt_mul_right hchain
    have hSK3 : primeSumIdx (K / 3) < pair.1 * pair.2 * Xof pair := by
      have h3S : 3 * primeSumIdx (K / 3) ≤ primeSumIdx K :=
        le_trans (three_mul_primeSumIdx_le (K / 3)) (primeSumIdx_mono (by omega))
      have hdiv := Nat.div_add_mod (primeSumIdx K - Δ₁ - 7) (2 * (pair.1 * pair.2))
      have hmod :=
        Nat.mod_lt (primeSumIdx K - Δ₁ - 7) (show 0 < 2 * (pair.1 * pair.2) by omega)
      change 2 * (pair.1 * pair.2) * Xof pair + _ = _ at hdiv
      have hX6 : 6 ≤ Xof pair := le_of_lt (lt_of_le_of_lt
        (le_trans (by norm_num : 6 ≤ 2 ^ 3)
          (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 11 * q16 + 1))) hX_gt)
      have h6pd : 6 * (pair.1 * pair.2) ≤ pair.1 * pair.2 * Xof pair := by
        simpa [mul_comm] using Nat.mul_le_mul_left (pair.1 * pair.2) hX6
      have h3pd : 3 * (pair.1 * pair.2 * Xof pair) =
          2 * (pair.1 * pair.2) * Xof pair + pair.1 * pair.2 * Xof pair := by ring
      omega
    exact ⟨hX_gt, h3, h2X_lt, hSK3⟩
  have hinj : Set.InjOn prodMap triples := by
    rintro ⟨⟨d₁, d₂⟩, u₁⟩ ht₁ ⟨⟨d₁', d₂'⟩, u₁'⟩ ht₂ heq
    obtain ⟨hp₁, hu₁⟩ := Finset.mem_sigma.mp ht₁
    obtain ⟨hp₂, hu₂⟩ := Finset.mem_sigma.mp ht₂
    dsimp only [prodMap] at heq
    obtain ⟨hd₁_1, hd₁_hi, hd₂_lo, hd₂_hi, hd₂_p, _, _, _⟩ := hpair_bounds hp₁
    obtain ⟨hd₁'_1, hd₁'_hi, hd₂'_lo, hd₂'_hi, hd₂'_p, _, _, _⟩ := hpair_bounds hp₂
    have hu₁_gt : d₂ < u₁ := lt_of_le_of_lt hd₂_hi
      (lt_trans (hX_bounds hp₁).1 (mem_dyadicPrimes.mp hu₁).1.1)
    have hu₁'_gt : d₂' < u₁' := lt_of_le_of_lt hd₂'_hi
      (lt_trans (hX_bounds hp₂).1 (mem_dyadicPrimes.mp hu₂).1.1)
    have hu₁_p : u₁.Prime := (mem_dyadicPrimes.mp hu₁).2
    have hu₁'_p : u₁'.Prime := (mem_dyadicPrimes.mp hu₂).2
    have hd₂_gt : d₁ < d₂ :=
      lt_of_lt_of_le hd₁_hi (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hd₂_lo.le)
    have hd₂'_gt : d₁' < d₂' :=
      lt_of_lt_of_le hd₁'_hi (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hd₂'_lo.le)
    have hu_eq : u₁ = u₁' := by
      rcases lt_trichotomy u₁ u₁' with hlt | he | hgt
      · have hdvd : u₁' ∣ (d₁ * d₂) * u₁ := heq ▸ dvd_mul_left u₁' (d₁' * d₂')
        have hnd1 : ¬ u₁' ∣ d₁ :=
          Nat.not_dvd_of_pos_of_lt hd₁_1 (lt_trans (lt_trans hd₂_gt hu₁_gt) hlt)
        have hnd2 : ¬ u₁' ∣ d₂ := Nat.not_dvd_of_pos_of_lt hd₂_p.pos (lt_trans hu₁_gt hlt)
        have hndu : ¬ u₁' ∣ u₁ := Nat.not_dvd_of_pos_of_lt hu₁_p.pos hlt
        rcases hu₁'_p.dvd_mul.mp hdvd with h12 | hu
        · rcases hu₁'_p.dvd_mul.mp h12 with h1 | h2
          · exact absurd h1 hnd1
          · exact absurd h2 hnd2
        · exact absurd hu hndu
      · exact he
      · have hdvd : u₁ ∣ (d₁' * d₂') * u₁' := heq.symm ▸ dvd_mul_left u₁ (d₁ * d₂)
        have hnd1 : ¬ u₁ ∣ d₁' :=
          Nat.not_dvd_of_pos_of_lt hd₁'_1 (lt_trans (lt_trans hd₂'_gt hu₁'_gt) hgt)
        have hnd2 : ¬ u₁ ∣ d₂' := Nat.not_dvd_of_pos_of_lt hd₂'_p.pos (lt_trans hu₁'_gt hgt)
        have hndu : ¬ u₁ ∣ u₁' := Nat.not_dvd_of_pos_of_lt hu₁'_p.pos hgt
        rcases hu₁_p.dvd_mul.mp hdvd with h12 | hu
        · rcases hu₁_p.dvd_mul.mp h12 with h1 | h2
          · exact absurd h1 hnd1
          · exact absurd h2 hnd2
        · exact absurd hu hndu
    subst hu_eq
    have heq2 : d₁ * d₂ = d₁' * d₂' := Nat.eq_of_mul_eq_mul_right hu₁_p.pos heq
    have hd₂_eq : d₂ = d₂' := by
      rcases lt_trichotomy d₂ d₂' with hlt | he | hgt
      · have hdvd : d₂' ∣ d₁ * d₂ := heq2 ▸ dvd_mul_left d₂' d₁'
        rcases hd₂'_p.dvd_mul.mp hdvd with h1 | h2
        · exact absurd h1 (Nat.not_dvd_of_pos_of_lt hd₁_1 (lt_trans hd₂_gt hlt))
        · exact absurd h2 (Nat.not_dvd_of_pos_of_lt hd₂_p.pos hlt)
      · exact he
      · have hdvd : d₂ ∣ d₁' * d₂' := heq2.symm ▸ dvd_mul_left d₂ d₁
        rcases hd₂_p.dvd_mul.mp hdvd with h1 | h2
        · exact absurd h1 (Nat.not_dvd_of_pos_of_lt hd₁'_1 (lt_trans hd₂'_gt hgt))
        · exact absurd h2 (Nat.not_dvd_of_pos_of_lt hd₂'_p.pos hgt)
    subst hd₂_eq
    have hd₁_eq : d₁ = d₁' := Nat.eq_of_mul_eq_mul_right hd₂_p.pos heq2
    subst hd₁_eq
    rfl
  set Mset := triples.image prodMap
  have hMset_card : (primeSumIdx K : ℝ) / (12582912 * (baseMod : ℝ)) ≤ (Mset.card : ℝ) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_sigma, Nat.cast_sum]
    have hper : ∀ pair ∈ D1all ×ˢ D2all,
        (primeSumIdx K : ℝ) / (24 * (L : ℝ)) * ((1 / (pair.1 : ℝ)) * (1 / (pair.2 : ℝ))) ≤
          ((dyadicPrimes (Xof pair)).card : ℝ) := by
      intro pair hp
      obtain ⟨hXgt, h3X, h2Xlt, _⟩ := hX_bounds hp
      obtain ⟨hp1, _, hp2, _, _, _, _, _⟩ := hpair_bounds hp
      have hX16384 : 16384 ≤ Xof pair :=
        le_trans (by norm_num : 16384 ≤ 2 ^ 14)
          (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hXgt.le)
      have hd := dyadicPrimes_card_lower hX16384
      have hlogX : Nat.log 2 (2 * Xof pair) + 1 ≤ 2 * L := by
        have hlt : 2 * Xof pair < 2 ^ (2 * L) := by
          have hpK : nthPrime (K / 3) ≤ 24 * K * L :=
            le_trans (nthPrime_strictMono.monotone (Nat.div_le_self K 3))
              (by rw [hL]; exact nthPrime_upper (by omega))
          have h24 : 24 * L < K := by
            have hrec : ∀ n : ℕ, 64 ≤ n → 24 * n < 2 ^ n := by
              intro n hn
              induction n, hn using Nat.le_induction with
              | base => norm_num
              | succ n hn ih => rw [pow_succ]; omega
            exact lt_of_lt_of_le (hrec L (by omega)) hKL
          have h24' : 24 * K * L < 2 ^ (2 * L) := by
            calc 24 * K * L = K * (24 * L) := by ring
              _ < 2 ^ (L + 1) * 2 ^ (L - 1) := by
                  refine Nat.mul_lt_mul_of_lt_of_le hKlt ?_ (by positivity)
                  have hrec2 : ∀ n : ℕ, 64 ≤ n → 24 * n ≤ 2 ^ (n - 1) := by
                    intro n hn
                    induction n, hn using Nat.le_induction with
                    | base => norm_num
                    | succ n hn ih =>
                      rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]; omega
                  exact hrec2 L (by omega)
              _ = 2 ^ (2 * L) := by rw [← pow_add]; congr 1; omega
          exact lt_of_lt_of_le h2Xlt (le_trans hpK h24'.le)
        have := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
        omega
      have hnat : primeSumIdx K ≤ 24 * L * (pair.1 * pair.2) * (dyadicPrimes (Xof pair)).card := by
        have h1 : Xof pair ≤ 6 * L * (dyadicPrimes (Xof pair)).card :=
          le_trans hd (Nat.mul_le_mul_right _ (by omega))
        calc primeSumIdx K ≤ 3 * (pair.1 * pair.2) * Xof pair := h3X
          _ ≤ 3 * (pair.1 * pair.2) * (6 * L * (dyadicPrimes (Xof pair)).card) :=
              Nat.mul_le_mul_left _ h1
          _ = 18 * L * (pair.1 * pair.2) * (dyadicPrimes (Xof pair)).card := by ring
          _ = (pair.1 * pair.2) * L * 18 * (dyadicPrimes (Xof pair)).card := by ring
          _ ≤ (pair.1 * pair.2) * L * 24 * (dyadicPrimes (Xof pair)).card :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          _ = 24 * L * (pair.1 * pair.2) * (dyadicPrimes (Xof pair)).card := by ring
      have hpos_d : (0 : ℝ) < 24 * (L : ℝ) * ((pair.1 : ℝ) * (pair.2 : ℝ)) := by
        have : 0 < pair.2 := (hpair_bounds hp).2.2.2.2.1.pos
        positivity
      have heq_lhs : (primeSumIdx K : ℝ) / (24 * (L : ℝ)) *
          ((1 / (pair.1 : ℝ)) * (1 / (pair.2 : ℝ))) =
          (primeSumIdx K : ℝ) / (24 * (L : ℝ) * ((pair.1 : ℝ) * (pair.2 : ℝ))) := by
        rw [div_mul_div_comm, div_mul_div_comm, mul_one, mul_one]
      rw [heq_lhs, div_le_iff₀ hpos_d]
      have hnat_r : (primeSumIdx K : ℝ) ≤
          ((dyadicPrimes (Xof pair)).card : ℝ) *
            (24 * (L : ℝ) * ((pair.1 : ℝ) * (pair.2 : ℝ))) := by
        have hr : (primeSumIdx K : ℝ) ≤
            24 * (L : ℝ) * ((pair.1 : ℝ) * (pair.2 : ℝ)) *
              ((dyadicPrimes (Xof pair)).card : ℝ) := by exact_mod_cast hnat
        linarith only [hr]
      exact hnat_r
    have hprod_sum : ∑ pair ∈ D1all ×ˢ D2all, ((1 / (pair.1 : ℝ)) * (1 / (pair.2 : ℝ))) =
        (∑ d₁ ∈ D1all, (1 / (d₁ : ℝ))) * ∑ d₂ ∈ D2all, (1 / (d₂ : ℝ)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    calc (primeSumIdx K : ℝ) / (12582912 * (baseMod : ℝ))
        = (primeSumIdx K : ℝ) / (24 * (L : ℝ)) *
            (((L : ℝ) / (1024 * (baseMod : ℝ))) * (1 / 512)) := by
          rw [div_mul_div_comm, div_mul_div_comm, mul_one, mul_comm (24 : ℝ) L, mul_assoc (L : ℝ),
            mul_comm _ (L : ℝ), mul_div_mul_left _ _ hLpos.ne']; ring
      _ ≤ (primeSumIdx K : ℝ) / (24 * (L : ℝ)) *
            ((∑ d₁ ∈ D1all, (1 / (d₁ : ℝ))) * ∑ d₂ ∈ D2all, (1 / (d₂ : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hD1_sum hD2_sum (by positivity)
              (Finset.sum_nonneg fun _ _ => by positivity))
            (by positivity)
      _ = ∑ pair ∈ D1all ×ˢ D2all,
            ((primeSumIdx K : ℝ) / (24 * (L : ℝ)) *
              ((1 / (pair.1 : ℝ)) * (1 / (pair.2 : ℝ)))) := by
          rw [← hprod_sum, Finset.mul_sum]
      _ ≤ ∑ pair ∈ D1all ×ˢ D2all, ((dyadicPrimes (Xof pair)).card : ℝ) :=
          Finset.sum_le_sum hper
  have hM_range : ∀ M ∈ Mset,
      primeSumIdx (K / 3) < M ∧ M + Δ₁ + 7 ≤ primeSumIdx K := by
    intro M hM
    rcases Finset.mem_image.mp hM with ⟨⟨pair, u₁⟩, ht, rfl⟩
    obtain ⟨hp, hu⟩ := Finset.mem_sigma.mp ht
    dsimp only at hp hu
    obtain ⟨⟨hulo, huhi⟩, _⟩ := mem_dyadicPrimes.mp hu
    obtain ⟨_, _, _, hSK3⟩ := hX_bounds hp
    dsimp only [prodMap]
    have hpb := hpair_bounds hp
    have hp12 : 0 < pair.1 * pair.2 := Nat.mul_pos hpb.1 hpb.2.2.2.2.1.pos
    refine ⟨lt_trans hSK3 (Nat.mul_lt_mul_of_pos_left hulo hp12), ?_⟩
    have h1 : pair.1 * pair.2 * u₁ ≤ 2 * (pair.1 * pair.2) * Xof pair := by
      calc pair.1 * pair.2 * u₁ ≤ pair.1 * pair.2 * (2 * Xof pair) :=
            Nat.mul_le_mul_left _ huhi
        _ = 2 * (pair.1 * pair.2) * Xof pair := by ring
    have h2 : 2 * (pair.1 * pair.2) * Xof pair ≤ primeSumIdx K - Δ₁ - 7 :=
      Nat.mul_div_le _ _
    have hle := le_trans h1 h2
    have hSK_gt : Δ₁ + 7 ≤ primeSumIdx K := by
      have hkk : 64 * K ≤ K ^ 2 * L := by
        calc 64 * K = K * (64 * 1) := by ring
          _ ≤ K * (K * L) := Nat.mul_le_mul_left K (Nat.mul_le_mul (by omega) (by omega))
          _ = K ^ 2 * L := by ring
      omega
    omega
  let idxOf : ℕ → ℕ := fun M =>
    if h : ∃ m, M + Δ₁ + 7 ≤ primeSumIdx m then Nat.find h else 0
  have hidx_spec : ∀ M ∈ Mset,
      idxOf M ∈ Finset.Ioc (K / 3) K ∧
      M + Δ₁ + 7 ≤ primeSumIdx (idxOf M) ∧
      primeSumIdx (idxOf M - 1) < M + Δ₁ + 7 := by
    intro M hM
    obtain ⟨hlo, hhi⟩ := hM_range M hM
    have hex : ∃ m, M + Δ₁ + 7 ≤ primeSumIdx m := ⟨K, hhi⟩
    set m := Nat.find hex
    have hidx : idxOf M = m := dif_pos hex
    rw [hidx]
    have hm_spec : M + Δ₁ + 7 ≤ primeSumIdx m := Nat.find_spec hex
    have hm_le : m ≤ K := Nat.find_min' hex hhi
    have hm_gt : K / 3 < m := by
      by_contra hle
      have := primeSumIdx_mono (show m ≤ K / 3 by omega)
      omega
    have hm_prev : primeSumIdx (m - 1) < M + Δ₁ + 7 := by
      by_contra hge
      exact Nat.find_min hex (by omega : m - 1 < m) (by omega)
    exact ⟨Finset.mem_Ioc.mpr ⟨hm_gt, hm_le⟩, hm_spec, hm_prev⟩
  let G : Finset ℕ := Mset.image idxOf
  have hGsub : G ⊆ Finset.Ioc (K / 3) K := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨M, hM, rfl⟩
    exact (hidx_spec M hM).1
  have hGcard : K ≤ cGoodDen * G.card := by
    have hfib_le : Mset.card ≤ G.card * (24 * K * L) := by
      have hbi : Mset = G.biUnion (fun m => Mset.filter (fun M => idxOf M = m)) := by
        ext M; simp only [G, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun h => ⟨idxOf M, ⟨M, h, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      calc Mset.card
          ≤ ∑ m ∈ G, (Mset.filter (fun M => idxOf M = m)).card := by
            conv_lhs => rw [hbi]
            exact Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ G, (24 * K * L) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmI := hGsub hm
            obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hmI
            have hpm : primeSumIdx m = primeSumIdx (m - 1) + nthPrime (m - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega]
              exact Finset.sum_range_succ nthPrime (m - 1)
            have hinj_shift : Set.InjOn (fun M => M + Δ₁ + 7)
                (Mset.filter (fun M => idxOf M = m)) := fun _ _ _ _ h => by
                  dsimp only at h; omega
            have hmaps_shift : ∀ M ∈ Mset.filter (fun M => idxOf M = m),
                M + Δ₁ + 7 ∈ Finset.Ioc (primeSumIdx (m - 1)) (primeSumIdx m) := by
              intro M hMf
              obtain ⟨hM, rfl⟩ := Finset.mem_filter.mp hMf
              exact Finset.mem_Ioc.mpr ⟨(hidx_spec M hM).2.2, (hidx_spec M hM).2.1⟩
            have hc1 := Finset.card_le_card_of_injOn _ hmaps_shift hinj_shift
            rw [Nat.card_Ioc, hpm, add_tsub_cancel_left] at hc1
            exact le_trans hc1 (le_trans (nthPrime_strictMono.monotone (by omega : m - 1 ≤ K))
              (by rw [hL]; exact nthPrime_upper (by omega)))
        _ = G.card * (24 * K * L) := by simp
    have hreal : (K : ℝ) ≤ (cGoodDen : ℝ) * (G.card : ℝ) := by
      have h1 : (K : ℝ) ^ 2 * (L : ℝ) ≤ 64 * (primeSumIdx K : ℝ) := by exact_mod_cast hSK_low
      have h2 : (Mset.card : ℝ) ≤ (G.card : ℝ) * (24 * (K : ℝ) * (L : ℝ)) := by
        exact_mod_cast hfib_le
      have hMp : (0 : ℝ) < (baseMod : ℝ) := by simp [baseMod]
      have hKL_pos : (0 : ℝ) < (K : ℝ) * (L : ℝ) := by positivity
      have hmul : (K : ℝ) * ((K : ℝ) * (L : ℝ)) ≤
          19327352832 * (baseMod : ℝ) * (G.card : ℝ) * ((K : ℝ) * (L : ℝ)) := by
        have h3 : (K : ℝ) ^ 2 * (L : ℝ) / (64 * 12582912 * (baseMod : ℝ)) ≤ (Mset.card : ℝ) := by
          refine le_trans ?_ hMset_card
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1m := mul_le_mul_of_nonneg_right h1
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12582912) hMp.le)
          linarith only [h1m]
        rw [div_le_iff₀ (by positivity)] at h3
        have h4 := mul_le_mul_of_nonneg_right h2
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64 * 12582912) hMp.le)
        linarith only [h3, h4]
      have hK_le : (K : ℝ) ≤ 19327352832 * (baseMod : ℝ) * (G.card : ℝ) :=
        le_of_mul_le_mul_right hmul hKL_pos
      simpa only [cGoodDen, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hK_le
    exact_mod_cast hreal
  refine ⟨G, hGsub, hGcard, fun m hm => ?_⟩
  rcases Finset.mem_image.mp hm with ⟨M, hM, rfl⟩
  obtain ⟨hmI, hm_hi, hm_lo⟩ := hidx_spec M hM
  obtain ⟨hmlo_K, hmhi_K⟩ := Finset.mem_Ioc.mp hmI
  rcases Finset.mem_image.mp hM with ⟨⟨⟨d₁, d₂⟩, u₁⟩, ht, rfl⟩
  obtain ⟨hp, hu⟩ := Finset.mem_sigma.mp ht
  dsimp only at hp hu
  dsimp only [prodMap] at hmI
  obtain ⟨hmlo_K', _⟩ := Finset.mem_Ioc.mp hmI
  obtain ⟨hd₁_1, hd₁_hi, hd₂_lo, hd₂_hi, hd₂_p, _, _, hd₁_good⟩ := hpair_bounds hp
  obtain ⟨hXgt, _, h2Xlt, _⟩ := hX_bounds hp
  obtain ⟨⟨hulo, huhi⟩, hu₁_p⟩ := mem_dyadicPrimes.mp hu
  dsimp only [prodMap] at hm_hi hm_lo ⊢
  have hd₂_gt : d₁ < d₂ :=
    lt_of_lt_of_le hd₁_hi (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hd₂_lo.le)
  have hu₁_gt : d₂ < u₁ := lt_of_le_of_lt hd₂_hi (lt_trans hXgt hulo)
  have hcop12 : Nat.Coprime d₁ d₂ :=
    (hd₂_p.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd₁_1 hd₂_gt)).symm
  have hcop12u : Nat.Coprime (d₁ * d₂) u₁ :=
    (hu₁_p.coprime_iff_not_dvd.mpr fun h => by
      rcases hu₁_p.dvd_mul.mp h with h1 | h2
      · exact Nat.not_dvd_of_pos_of_lt hd₁_1 (lt_trans hd₂_gt hu₁_gt) h1
      · exact Nat.not_dvd_of_pos_of_lt hd₂_p.pos hu₁_gt h2).symm
  have hpf : (d₁ * d₂ * u₁).primeFactors = insert u₁ (insert d₂ d₁.primeFactors) := by
    rw [hcop12u.primeFactors_mul, hcop12.primeFactors_mul, hd₂_p.primeFactors, hu₁_p.primeFactors]
    ext r; simp [or_left_comm]
  have hsq : Squarefree (d₁ * d₂ * u₁) :=
    squarefree_mul_of_coprime hcop12u
      (squarefree_mul_of_coprime hcop12 hd₁_good.2.1 hd₂_p.squarefree) hu₁_p.squarefree
  have h2M : 2 ≤ d₁ * d₂ * u₁ :=
    le_trans hu₁_p.two_le (Nat.le_mul_of_pos_left u₁ (Nat.mul_pos (by omega) hd₂_p.pos))
  have hpm_eq : primeSumIdx (idxOf (d₁ * d₂ * u₁)) =
      primeSumIdx (idxOf (d₁ * d₂ * u₁) - 1) + nthPrime (idxOf (d₁ * d₂ * u₁) - 1) := by
    have hpos_i : 0 < idxOf (d₁ * d₂ * u₁) := lt_of_le_of_lt (Nat.zero_le _) hmlo_K'
    conv_lhs => rw [show idxOf (d₁ * d₂ * u₁) = (idxOf (d₁ * d₂ * u₁) - 1) + 1 by omega]
    exact Finset.sum_range_succ nthPrime _
  have hu₁_lt_p : u₁ < nthPrime (K / 3) := lt_of_le_of_lt huhi h2Xlt
  refine ⟨d₁ * d₂ * u₁, hsq, h2M, ?_, ?_, ?_, ?_, hm_hi, by omega, by omega⟩
  · intro r hr
    rw [hpf] at hr
    simp only [Finset.mem_insert] at hr
    rcases hr with rfl | rfl | hrd₁
    · exact hu₁_lt_p
    · exact lt_trans hu₁_gt hu₁_lt_p
    · have : r ≤ d₁ := Nat.le_of_dvd hd₁_1 (Nat.dvd_of_mem_primeFactors hrd₁)
      exact lt_trans (lt_of_le_of_lt this (lt_trans hd₂_gt hu₁_gt)) hu₁_lt_p
  · rw [Finset.disjoint_left]
    intro r hrM hrP
    have hr_small : r < d₂ := by
      have h1 := (hP_prime r hrP).2.2
      have h2 : 2 * 2 ^ (2 * c) < 2 ^ (10 * q16) := by
        rw [show 2 * 2 ^ (2 * c) = 2 ^ (2 * c + 1) by rw [pow_succ]; ring]
        exact Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    rw [hpf] at hrM
    simp only [Finset.mem_insert] at hrM
    rcases hrM with rfl | rfl | hrd₁
    · omega
    · omega
    · exact hd₁_good.2.2.1 r hrP (Nat.dvd_of_mem_primeFactors hrd₁)
  · rw [Finset.disjoint_left]
    intro r hrb hrM
    have hr29 : r ≤ 29 := basePrimes_le r hrb
    have h29_lt : 29 < d₂ :=
      lt_of_lt_of_le (by norm_num : 29 < 2 ^ 10)
        (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hd₂_lo.le)
    rw [hpf] at hrM
    simp only [Finset.mem_insert] at hrM
    rcases hrM with rfl | rfl | hrd₁
    · omega
    · omega
    · have hdvdM : r ∣ baseMod := (prime_dvd_baseMod_iff (basePrimes_prime r hrb)).mpr hrb
      have hg1 : d₁.gcd baseMod = 1 := hd₁_good.1
      exact (basePrimes_prime r hrb).not_dvd_one
        (hg1 ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hrd₁) hdvdM)
  · intro j hj5 hjj
    have heq_f : (dyadicPrimes (2 ^ j)).filter (· ∉ (d₁ * d₂ * u₁).primeFactors) =
        (dyadicPrimes (2 ^ j)).filter (fun r => ¬ r ∣ d₁) := by
      refine Finset.filter_congr fun r hr => ?_
      obtain ⟨⟨_, hrhi⟩, hrpr⟩ := mem_dyadicPrimes.mp hr
      have hr_lt : r < d₂ := by
        have h1 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
        have h2 : 2 ^ (j + 1) < 2 ^ (10 * q16) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      rw [hpf]
      have hd₁0 : d₁ ≠ 0 := by omega
      simp only [Finset.mem_insert, Nat.mem_primeFactors, hrpr, hd₁0, ne_eq,
        not_false_eq_true, true_and, and_true, not_or]
      exact ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
    rw [heq_f]
    exact hd₁_good.2.2.2 j hj5 hjj

/-! ### Section 7: Cross-block record assembly and superlinear primorial record density -/

/-- From any finite set `G` of natural numbers and step `Δ ≥ 1`, extracts a `Δ`-separated subset
`G' ⊆ G` of size at least `|G| / (2 Δ)`. -/
private lemma exists_spaced_subset (G : Finset ℕ) {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ G' ⊆ G, G.card ≤ 2 * Δ * G'.card ∧
      ∀ x ∈ G', ∀ y ∈ G', x < y → x + Δ ≤ y := by
  classical
  let Geven : Finset ℕ := G.filter (fun x => (x / Δ) % 2 = 0)
  let Godd : Finset ℕ := G.filter (fun x => ¬ (x / Δ) % 2 = 0)
  have hsplit : Geven.card + Godd.card = G.card :=
    Finset.card_filter_add_card_filter_not _
  have hhalf : ∃ (p : ℕ) (G₀ : Finset ℕ), G₀ ⊆ G ∧ G.card ≤ 2 * G₀.card ∧
      ∀ x ∈ G₀, (x / Δ) % 2 = p := by
    by_cases h : Godd.card ≤ Geven.card
    · exact ⟨0, Geven, Finset.filter_subset _ _, by omega,
        fun x hx => (Finset.mem_filter.mp hx).2⟩
    · refine ⟨1, Godd, Finset.filter_subset _ _, by omega, fun x hx => ?_⟩
      have := (Finset.mem_filter.mp hx).2; omega
  obtain ⟨par, G₀, hG₀sub, hG₀card, hG₀par⟩ := hhalf
  let Q : Finset ℕ := G₀.image (· / Δ)
  let pick : ℕ → ℕ := fun u =>
    if h : (G₀.filter (fun x => x / Δ = u)).Nonempty then
      (G₀.filter (fun x => x / Δ = u)).min' h
    else 0
  let G' : Finset ℕ := Q.image pick
  have hpick_spec : ∀ u ∈ Q, pick u ∈ G₀ ∧ pick u / Δ = u := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    have hne : (G₀.filter (fun y => y / Δ = x / Δ)).Nonempty :=
      ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    have hm : pick (x / Δ) ∈ G₀.filter (fun y => y / Δ = x / Δ) := by
      simpa only [pick, dif_pos hne] using Finset.min'_mem _ hne
    exact Finset.mem_filter.mp hm
  have hpick_inj : Set.InjOn pick Q := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [← (hpick_spec u₁ hu₁).2, ← (hpick_spec u₂ hu₂).2, heq]
  have hG'card : G'.card = Q.card := Finset.card_image_of_injOn hpick_inj
  have hG₀_le : G₀.card ≤ Δ * Q.card := by
    have hbi : G₀ = Q.biUnion (fun u => G₀.filter (fun x => x / Δ = u)) := by
      ext x; simp only [Q, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun h => ⟨x / Δ, ⟨x, h, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    calc G₀.card
        ≤ ∑ u ∈ Q, (G₀.filter (fun x => x / Δ = u)).card := by
          exact le_of_eq_of_le (congrArg Finset.card hbi) Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Q, Δ := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hsub : G₀.filter (fun x => x / Δ = u) ⊆ Finset.Ico (u * Δ) ((u + 1) * Δ) := by
            intro x hx
            have hxu : x / Δ = u := (Finset.mem_filter.mp hx).2
            have hd := Nat.div_add_mod x Δ
            have hm := Nat.mod_lt x hΔ
            rw [hxu, mul_comm Δ u] at hd
            rw [add_mul, one_mul]
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          simpa [Nat.card_Ico, add_mul] using Finset.card_le_card hsub
      _ = Δ * Q.card := by simp [mul_comm]
  refine ⟨G', ?_, by rw [hG'card]; nlinarith, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    exact hG₀sub (hpick_spec u hu).1
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    obtain ⟨hx0, hxu⟩ := hpick_spec u hu
    obtain ⟨hy0, hyv⟩ := hpick_spec v hv
    have huv : u < v := by
      have hle : u ≤ v := hxu ▸ hyv ▸ Nat.div_le_div_right hxy.le
      exact lt_of_le_of_ne hle fun heq => by subst heq; exact hxy.ne rfl
    have hpar : u % 2 = v % 2 := by rw [← hxu, ← hyv, hG₀par _ hx0, hG₀par _ hy0]
    have huv2 : u + 2 ≤ v := by omega
    have hx_lt : pick u < (u + 1) * Δ := by
      have hd := Nat.div_add_mod (pick u) Δ
      have hm := Nat.mod_lt (pick u) hΔ
      rw [hxu, mul_comm Δ u] at hd; rw [add_mul, one_mul]; omega
    have hy_ge : v * Δ ≤ pick v := by
      have hd := Nat.div_add_mod (pick v) Δ
      rw [hyv, mul_comm Δ v] at hd; omega
    have h2 : (u + 2) * Δ ≤ v * Δ := Nat.mul_le_mul_right Δ huv2
    rw [add_mul] at h2; rw [add_mul, one_mul] at hx_lt; omega

/-- Single-block record generator: at a good index `m`, constructs `R'` distinct elements of `S`
inside `(w₀, w_{R'}]` together with explicit two-sided bounds on `w₀` and `w_{R'}` and a sharp
quotient witness at the top step. -/
private lemma block_records_of_good_index {K m L c h₀ R' Δ₁ Cstar M : ℕ}
    {Padd Ppairs : Finset ℕ} {U : ℕ → Finset ℕ}
    (hL : L = Nat.log 2 K) (hL400 : 400 ≤ L) (hc : 64 ≤ c)
    (hcL : 2 * c ≤ L) (hc_big : 640 * L * c ≤ 2 ^ (c / 2))
    (h2y_small : 4 * 2 ^ (2 * c) + 20 * L ≤ K / 3)
    (hm_lo : K / 3 < m) (hm_hi : m ≤ K)
    (hR'1 : 1 ≤ R')
    (hPadd_mem : ∀ r ∈ Padd, r.Prime ∧ 2 ^ c < r ∧ r ≤ 2 * 2 ^ c)
    (hPadd_card : 400 * (2 * c) ^ 3 * Padd.card ≤ 2 ^ c)
    (hPpairs_mem : ∀ r ∈ Ppairs, r.Prime ∧ 2 ^ (2 * c) < r ∧ r ≤ 2 * 2 ^ (2 * c))
    (hPpairs_card : 100 * (2 * c) ^ 3 * Ppairs.card ≤ 2 ^ (2 * c))
    (_hCstar_pos : 0 < Cstar)
    (hU_spec : ∀ ν ≤ R',
      U ν ⊆ Padd ∪ Ppairs ∧ ∑ r ∈ U ν, r = Δ₁ ∧ (U ν).card ≤ 2 * 2 ^ (2 * c))
    (hU0 : ∏ r ∈ U 0, r = Cstar)
    (hUR' : ∏ r ∈ U R', r ≤ Cstar * (2 * 2 ^ c) ^ (h₀ * R'))
    (hUstep : ∀ ν < R', (cQuot + 1) * ∏ r ∈ U ν, r ≤ ∏ r ∈ U (ν + 1), r)
    (hMsq : Squarefree M) (hM2 : 2 ≤ M)
    (hM_lt : ∀ r ∈ M.primeFactors, r < nthPrime (K / 3))
    (hM_pool : Disjoint M.primeFactors (Padd ∪ Ppairs))
    (hM_base : Disjoint basePrimes M.primeFactors)
    (hM_dyad : ∀ j, 5 ≤ j → j ≤ c / 2 →
      2 ≤ ((dyadicPrimes (2 ^ j)).filter (· ∉ M.primeFactors)).card)
    (hM_sum : M + Δ₁ + 7 ≤ primeSumIdx m)
    (hw7 : 7 ≤ primeSumIdx m - Δ₁ - M)
    (hw_hi : primeSumIdx m - Δ₁ - M ≤ nthPrime (m - 1) + 6) :
    ∃ (wLo wHi : ℕ) (Rec : Finset ℕ),
      wLo < wHi ∧
      wHi * Cstar ≤ primorialIdx m ∧
      primorialIdx m ≤ (wLo + 1) * (K ^ (16 * L) * Cstar * (2 * 2 ^ c) ^ (h₀ * R')) ∧
      Rec.card = R' ∧
      (∀ n ∈ Rec, wLo < n ∧ n ≤ wHi ∧ S n) ∧
      (∃ n ∈ Rec, primorialIdx (m / 2) ≤ n ∧ n ≤ primeSumIdx m * (q n + 1)) := by
  have hKpos : 0 < K := by
    exact Nat.pos_of_ne_zero fun hk0 => by simp [hk0] at hL; omega
  have hKL_blk : 2 ^ L ≤ K := by rw [hL]; exact Nat.pow_log_le_self 2 (by omega)
  have hK1024 : 1024 ≤ K :=
    le_trans (by norm_num : 1024 ≤ 2 ^ 10)
      (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hKL_blk)
  have hMcard : M.primeFactors.card ≤ 3 * L := by
    have h2pow : 2 ^ M.primeFactors.card ≤ M := by
      have h1 : 2 ^ M.primeFactors.card ≤ rad M := by
        calc 2 ^ M.primeFactors.card = ∏ _p ∈ M.primeFactors, 2 := by simp
          _ ≤ ∏ p ∈ M.primeFactors, p :=
              Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      exact le_trans h1 (rad_le_of_pos (by omega))
    have hM_lt_pow : M < 2 ^ (3 * L) := by
      have h1 : M < primeSumIdx K :=
        lt_of_lt_of_le (by omega) (le_trans hM_sum (primeSumIdx_mono hm_hi))
      have h2 : primeSumIdx K ≤ 24 * K ^ 2 * L := by rw [hL]; exact primeSumIdx_upper (by omega)
      have hKlt : K < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by omega) K
      have h24L : 24 * L < 2 ^ (L - 2) := by
        have hrec : ∀ n : ℕ, 64 ≤ n → 24 * n < 2 ^ (n - 2) := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ n hn ih =>
            rw [show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ]; omega
        exact hrec L (by omega)
      calc M < 24 * K ^ 2 * L := lt_of_lt_of_le h1 h2
        _ = K ^ 2 * (24 * L) := by ring
        _ < (2 ^ (L + 1)) ^ 2 * 2 ^ (L - 2) :=
            Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left hKlt (by omega)) h24L.le (by positivity)
        _ = 2 ^ (3 * L) := by rw [← pow_mul, ← pow_add]; congr 1; omega
    exact le_of_lt
      ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt h2pow hM_lt_pow))
  obtain ⟨T, hTpr, hTdisj, hTcard, hTprod, hTsum⟩ :=
    exists_richert_shared hL (by omega) hc hcL hc_big
      hm_lo hm_hi hPadd_mem hPadd_card hPpairs_mem hPpairs_card
      hMcard hM_base hM_dyad hw7 hw_hi
  let PmSet : Finset ℕ := (Finset.range m).image nthPrime
  have hPm_prime : ∀ r ∈ PmSet, r.Prime := by
    intro r hr; rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩; exact nthPrime_prime i
  have hPm_mem_of_lt : ∀ {r : ℕ}, r.Prime → r < nthPrime (m - 1) → r ∈ PmSet := by
    intro r hr hlt
    have hi_eq : nthPrime (Nat.count Nat.Prime r) = r := Nat.nth_count hr
    refine Finset.mem_image.mpr ⟨Nat.count Nat.Prime r, Finset.mem_range.mpr ?_, hi_eq⟩
    have hlt_i : Nat.count Nat.Prime r < m - 1 := by
      by_contra hge
      have := nthPrime_strictMono.monotone (show m - 1 ≤ Nat.count Nat.Prime r by omega)
      omega
    omega
  have hPm_prod : ∏ r ∈ PmSet, r = primorialIdx m :=
    Finset.prod_image (f := id) fun _ _ _ _ h => nthPrime_strictMono.injective h
  have hPm_sum : ∑ r ∈ PmSet, r = primeSumIdx m :=
    Finset.sum_image (f := id) fun _ _ _ _ h => nthPrime_strictMono.injective h
  have hPm_card : PmSet.card = m := by
    rw [Finset.card_image_of_injOn (fun _ _ _ _ h => nthPrime_strictMono.injective h),
      Finset.card_range]
  have hT_sub : T ⊆ PmSet := fun r hr => hPm_mem_of_lt (hTpr r hr).1 (hTpr r hr).2
  have hpool_sub : Padd ∪ Ppairs ⊆ PmSet := by
    intro r hr
    have hpr_le : r.Prime ∧ r ≤ 2 * 2 ^ (2 * c) := by
      rcases Finset.mem_union.mp hr with hA | hP
      · obtain ⟨hp, _, hhi⟩ := hPadd_mem r hA
        exact ⟨hp, le_trans hhi (Nat.mul_le_mul_left 2
          (Nat.pow_le_pow_right (by omega) (by omega)))⟩
      · exact ⟨(hPpairs_mem r hP).1, (hPpairs_mem r hP).2.2⟩
    have hlt : r < nthPrime (m - 1) := by
      have : m - 1 ≥ K / 3 := by omega
      have := add_two_le_nthPrime (m - 1)
      omega
    exact hPm_mem_of_lt hpr_le.1 hlt
  let Fset : ℕ → Finset ℕ := fun i => PmSet \ (T ∪ U (R' - i))
  let w : ℕ → ℕ := fun i => ∏ r ∈ Fset i, r
  have hTU_disj : ∀ {i}, i ≤ R' → Disjoint T (U (R' - i)) := fun {i} hi =>
    Finset.disjoint_of_subset_right
      (Finset.Subset.trans (hU_spec (R' - i) (by omega)).1 (Finset.subset_union_right)) hTdisj
  have hTU_sub : ∀ {i}, i ≤ R' → T ∪ U (R' - i) ⊆ PmSet := fun {i} hi =>
    Finset.union_subset hT_sub (Finset.Subset.trans (hU_spec (R' - i) (by omega)).1 hpool_sub)
  have hw_mul : ∀ {i}, i ≤ R' →
      w i * ((∏ r ∈ T, r) * ∏ r ∈ U (R' - i), r) = primorialIdx m := by
    intro i hi
    rw [← Finset.prod_union (hTU_disj hi), Finset.prod_sdiff (hTU_sub hi), hPm_prod]
  have hw_ge_half : ∀ {i}, i ≤ R' → primorialIdx (m / 2) ≤ w i := by
    intro i hi
    refine primorialIdx_le_prod_primes (fun r hr => hPm_prime r (Finset.sdiff_subset hr)) ?_
    rw [Finset.card_sdiff_of_subset (hTU_sub hi), hPm_card]
    have h1 := Finset.card_union_le T (U (R' - i))
    have h2 := (hU_spec (R' - i) (by omega)).2.2
    omega
  have hw_sum : ∀ {i}, i ≤ R' → ∑ r ∈ Fset i, r = M := by
    intro i hi
    have hadd := Finset.sum_sdiff (hTU_sub hi) (f := id)
    change (∑ r ∈ Fset i, r) + ∑ r ∈ T ∪ U (R' - i), r = ∑ r ∈ PmSet, r at hadd
    rw [hPm_sum, Finset.sum_union (hTU_disj hi), hTsum, (hU_spec (R' - i) (by omega)).2.1] at hadd
    omega
  have hM_eq_rad : ∏ r ∈ M.primeFactors, r = M :=
    rad_eq_of_squarefree hMsq (by omega)
  have hw_Dq : ∀ {i}, i ≤ R' → D (w i) ∧ q (w i) = w i / M := by
    intro i hi
    have hMsub : M.primeFactors ⊆ Fset i := by
      intro r hr
      have hpr := Nat.prime_of_mem_primeFactors hr
      have hlt : r < nthPrime (m - 1) :=
        lt_of_lt_of_le (hM_lt r hr) (nthPrime_strictMono.monotone (by omega))
      refine Finset.mem_sdiff.mpr ⟨hPm_mem_of_lt hpr hlt, ?_⟩
      simp only [Finset.mem_union, not_or]
      refine ⟨fun hT => Finset.disjoint_left.mp hTdisj hT (Finset.mem_union_left _ hr),
        fun hU => Finset.disjoint_left.mp hM_pool hr ((hU_spec (R' - i) (by omega)).1 hU)⟩
    have hdvd : (∑ r ∈ Fset i, r) ∣ w i := by
      rw [hw_sum hi, ← hM_eq_rad]
      exact Finset.prod_dvd_prod_of_subset M.primeFactors (Fset i) id hMsub
    have hne : (Fset i).Nonempty := by
      obtain ⟨r, hr⟩ := primeFactors_nonempty_of_two_le hM2
      exact ⟨r, hMsub hr⟩
    obtain ⟨hD, hq⟩ :=
      D_of_finset_primes hne (fun r hr => hPm_prime r (Finset.sdiff_subset hr)) hdvd
    rw [hw_sum hi] at hq
    exact ⟨hD, hq⟩
  have hw_step : ∀ {i}, i < R' → (cQuot + 1) * w i ≤ w (i + 1) := by
    intro i hi
    have hidx : R' - (i + 1) + 1 = R' - i := by omega
    have hUs := hUstep (R' - (i + 1)) (by omega)
    rw [hidx] at hUs
    have hm1 := hw_mul hi.le
    have hm2 := hw_mul (show i + 1 ≤ R' by omega)
    set PT := ∏ r ∈ T, r
    set PU0 := ∏ r ∈ U (R' - (i + 1)), r
    set PU1 := ∏ r ∈ U (R' - i), r
    have hPT_pos : 0 < PT := Finset.prod_pos fun r hr => (hTpr r hr).1.pos
    have hPU0_pos : 0 < PU0 := Finset.prod_pos fun r hr => by
      rcases Finset.mem_union.mp ((hU_spec (R' - (i + 1)) (by omega)).1 hr) with hA | hP
      · exact (hPadd_mem r hA).1.pos
      · exact (hPpairs_mem r hP).1.pos
    have hmul : (cQuot + 1) * w i * (PT * PU0) ≤ w (i + 1) * (PT * PU0) := by
      calc (cQuot + 1) * w i * (PT * PU0)
          = w i * PT * ((cQuot + 1) * PU0) := by ring
        _ ≤ w i * PT * PU1 := Nat.mul_le_mul_left _ hUs
        _ = primorialIdx m := by linarith [show w i * PT * PU1 = w i * (PT * PU1) by ring]
        _ = w (i + 1) * (PT * PU0) := hm2.symm
    exact Nat.le_of_mul_le_mul_right hmul (mul_pos hPT_pos hPU0_pos)
  have hw_lt : ∀ {i}, i < R' → w i < w (i + 1) := by
    intro i hi
    have hs := hw_step hi
    have hw_pos : 0 < w i := lt_of_lt_of_le (primorialIdx_pos _) (hw_ge_half hi.le)
    have : 2 ≤ cQuot + 1 := by simp [cQuot]
    nlinarith
  have hw_mono : ∀ {i j}, i ≤ j → j ≤ R' → w i ≤ w j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact le_trans (ih (by omega)) (hw_lt (by omega)).le
  have hsm_lt_w : ∀ {i}, i ≤ R' → primeSumIdx m < w i := by
    intro i hi
    refine lt_of_lt_of_le ?_ (hw_ge_half hi)
    have h1 : primeSumIdx m ≤ 24 * m ^ 2 * Nat.log 2 m := primeSumIdx_upper (by omega)
    have h2 : 24 * m ^ 2 * Nat.log 2 m < m ^ 3 := by
      have h24lt : 24 * L + 24 < m := by
        have hKL : 2 ^ L ≤ K := by rw [hL]; exact Nat.pow_log_le_self 2 (by omega)
        have hrec : ∀ n : ℕ, 64 ≤ n → 72 * n + 72 < 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ n hn ih => rw [pow_succ]; omega
        have h72 := hrec L (by omega)
        omega
      have hm2_pos : 0 < m ^ 2 := Nat.pow_pos (by omega)
      have h24m_pos : 0 < 24 * m ^ 2 := Nat.mul_pos (by omega) hm2_pos
      calc 24 * m ^ 2 * Nat.log 2 m ≤ 24 * m ^ 2 * L :=
            Nat.mul_le_mul_left _ (by rw [hL]; exact Nat.log_mono_right hm_hi)
        _ < 24 * m ^ 2 * (L + 1) := Nat.mul_lt_mul_of_pos_left (by omega) h24m_pos
        _ = m ^ 2 * (24 * L + 24) := by ring
        _ < m ^ 2 * m := Nat.mul_lt_mul_of_pos_left h24lt hm2_pos
        _ = m ^ 3 := by ring
    have h3 : m ^ 3 ≤ (m / 2 / 2) ^ (m / 2 / 2) := by
      have hm4 : 16 ≤ m / 2 / 2 := by omega
      calc m ^ 3 ≤ (5 * (m / 2 / 2)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 5 ^ 3 * (m / 2 / 2) ^ 3 := by ring
        _ ≤ (m / 2 / 2) ^ 3 * (m / 2 / 2) ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 3)
        _ = (m / 2 / 2) ^ 6 := by ring
        _ ≤ (m / 2 / 2) ^ (m / 2 / 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (le_trans h3 (primorialIdx_ge_half_pow (m / 2))))
  have hrec_step : ∀ i < R', ∃ n, w i < n ∧ n ≤ w (i + 1) ∧ S n ∧ q (w (i + 1)) ≤ q n := by
    intro i hi
    have hi1 : i + 1 ≤ R' := by omega
    obtain ⟨hDw1, hqw1⟩ := hw_Dq hi1
    refine exists_record_in_Ioc (hw_lt hi) hDw1 fun n hn hDn => ?_
    have hm20 : 2 ^ 20 ≤ m := by
      have h22 : 2 ^ 22 ≤ K := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hKL_blk
      have : 4 * 2 ^ 20 = 2 ^ 22 := by norm_num
      omega
    have hqn_up : q n * primeSumIdx m ≤ cQuot * w i :=
      quotient_le_near_primorial hm20 (hw_ge_half hi.le) hn hDn
    have hqw1_mul : q (w (i + 1)) * M = w (i + 1) := by
      rw [hqw1]
      have hsum_eq := hw_sum hi1
      have hpf : (w (i + 1)).primeFactors = Fset (i + 1) :=
        primeFactors_prod_primes fun r hr => hPm_prime r (Finset.sdiff_subset hr)
      have hdvd := hDw1.2
      rw [hpf, hsum_eq] at hdvd
      exact Nat.div_mul_cancel hdvd
    have hgt : cQuot * w i < q (w (i + 1)) * primeSumIdx m := by
      calc cQuot * w i < (cQuot + 1) * w i := by
            have hwi_pos : 0 < w i := lt_of_le_of_lt (Nat.zero_le _) (hsm_lt_w hi.le)
            rw [add_mul, one_mul]; omega
        _ ≤ w (i + 1) := hw_step hi
        _ = q (w (i + 1)) * M := hqw1_mul.symm
        _ < q (w (i + 1)) * primeSumIdx m :=
            Nat.mul_lt_mul_of_pos_left (by omega) (q_pos_of_D hDw1)
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hqn_up hgt)
  choose recFn hrecFn using fun (i : Fin R') => hrec_step i.1 i.2
  have hrec_inj : Function.Injective recFn := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have h1 := (hrecFn i).2.1
      have h2 := hw_mono (show i.1 + 1 ≤ j.1 by omega) j.2.le
      have h3 := (hrecFn j).1
      omega
    · exact Fin.ext heq
    · have h1 := (hrecFn j).2.1
      have h2 := hw_mono (show j.1 + 1 ≤ i.1 by omega) i.2.le
      have h3 := (hrecFn i).1
      omega
  let Rec : Finset ℕ := Finset.univ.image recFn
  have hRec_card : Rec.card = R' := by
    rw [Finset.card_image_of_injective _ hrec_inj, Finset.card_fin]
  refine ⟨w 0, w R', Rec, lt_of_lt_of_le (hw_lt (by omega : 0 < R')) (hw_mono hR'1 le_rfl),
    ?_, ?_, hRec_card, ?_, ?_⟩
  · have hmR := hw_mul (le_rfl : R' ≤ R')
    rw [Nat.sub_self, hU0] at hmR
    have hPT1 : 1 ≤ ∏ r ∈ T, r := Finset.prod_pos fun r hr => (hTpr r hr).1.pos
    calc w R' * Cstar ≤ w R' * ((∏ r ∈ T, r) * Cstar) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hPT1)
      _ = primorialIdx m := hmR
  · have hm0 := hw_mul (Nat.zero_le R')
    rw [Nat.sub_zero] at hm0
    calc primorialIdx m
        = w 0 * ((∏ r ∈ T, r) * ∏ r ∈ U R', r) := hm0.symm
      _ ≤ (w 0 + 1) * (K ^ (16 * L) * (Cstar * (2 * 2 ^ c) ^ (h₀ * R'))) :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul hTprod hUR')
      _ = (w 0 + 1) * (K ^ (16 * L) * Cstar * (2 * 2 ^ c) ^ (h₀ * R')) := by ring
  · intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
    obtain ⟨hlo, hhi, hSn, _⟩ := hrecFn i
    exact ⟨lt_of_le_of_lt (hw_mono (Nat.zero_le i.1) i.2.le) hlo,
      le_trans hhi (hw_mono (by omega : i.1 + 1 ≤ R') le_rfl), hSn⟩
  · let iTop : Fin R' := ⟨R' - 1, by omega⟩
    have hi1 : iTop.1 + 1 = R' := by dsimp [iTop]; omega
    obtain ⟨hlo, hhi, _, hqle⟩ := hrecFn iTop
    rw [hi1] at hhi hqle
    refine ⟨recFn iTop, Finset.mem_image_of_mem recFn (Finset.mem_univ iTop),
      le_trans (hw_ge_half (by omega)) hlo.le, ?_⟩
    obtain ⟨_, hqwR⟩ := hw_Dq (le_rfl : R' ≤ R')
    have hdiv : w R' < M * (q (w R') + 1) := by
      rw [hqwR]
      have hd := Nat.div_add_mod (w R') M
      have hm' := Nat.mod_lt (w R') (by omega : 0 < M)
      rw [mul_add, mul_one]; omega
    calc recFn iTop ≤ w R' := hhi
      _ ≤ M * (q (w R') + 1) := hdiv.le
      _ ≤ primeSumIdx m * (q (recFn iTop) + 1) :=
          Nat.mul_le_mul (by omega) (by omega)

/-- Discrete primorial record lower bound in natural numbers (with `L = ⌊log₂ K⌋` and
`ℓ = ⌊log₂ L⌋`), driving `record_count_primorial_lower` and
`maxQuotient_sharp_infinitely_often`. -/
private lemma primorial_records_nat_lower [DecidablePred S] :
    ∃ (D₀ K₀ : ℕ), 0 < D₀ ∧ 400 ≤ Nat.log 2 K₀ ∧
      ∀ K : ℕ, K₀ ≤ K →
        (K * Nat.log 2 K ≤ D₀ * (Nat.log 2 (Nat.log 2 K)) ^ 4 *
          ((Finset.Ico 1 (primorialIdx K)).filter S).card) ∧
        (∃ n : ℕ, primorialIdx (K / 6) ≤ n ∧ n < primorialIdx K ∧ S n ∧
          n ≤ primeSumIdx K * (q n + 1)) := by
  let D₀ : ℕ := 10240 * cGoodDen
  have hD₀ : 0 < D₀ := mul_pos (by norm_num) cGoodDen_pos
  have hexK₀ : ∃ K₀ : ℕ, 2 ^ 20 ≤ Nat.log 2 K₀ :=
    ⟨2 ^ (2 ^ 20), by rw [Nat.log_pow (by omega)]⟩
  obtain ⟨K₀, hK₀_log⟩ := hexK₀
  have hK₀_400 : 400 ≤ Nat.log 2 K₀ := le_trans (by norm_num : 400 ≤ 2 ^ 20) hK₀_log
  refine ⟨D₀, K₀, hD₀, hK₀_400, fun K hK => ?_⟩
  set L := Nat.log 2 K
  set ℓ := Nat.log 2 L
  have hL_ge : 2 ^ 20 ≤ L := le_trans hK₀_log (Nat.log_mono_right hK)
  have hL400 : 400 ≤ L := le_trans hK₀_400 (Nat.log_mono_right hK)
  have hKpos : 0 < K := by
    exact Nat.pos_of_ne_zero fun hk0 => by simp [hk0, L] at hL400
  have hℓ_ge : 20 ≤ ℓ := by
    simpa only [Nat.log_pow (by omega : 1 < 2)] using Nat.log_mono_right (b := 2) hL_ge
  clear hL_ge hK₀_log
  have hL_pow : 2 ^ ℓ ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt : L < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by omega) L
  have hK_pow : 2 ^ L ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hell_sq_le_L : 64 * ℓ ^ 2 ≤ L := by
    refine le_trans ?_ hL_pow
    have hrec : ∀ n : ℕ, 20 ≤ n → 64 * n ^ 2 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [pow_succ]
        have h1 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
        calc 64 * (n + 1) ^ 2 ≤ 64 * (2 * n ^ 2) := Nat.mul_le_mul_left 64 h1
          _ = 2 * (64 * n ^ 2) := by ring
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ n * 2 := mul_comm _ _
    exact hrec ℓ hℓ_ge
  set c := 4 * ℓ ^ 2
  set b := 2 * c
  set z := 2 ^ c
  set y := 2 ^ b
  have hc64 : 64 ≤ c := by dsimp [c]; nlinarith
  have h2c_q16 : 4 * c ≤ L / 16 := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    have hrec2 : ∀ n : ℕ, 20 ≤ n → 256 * n ^ 2 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [pow_succ]
        have h1 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
        calc 256 * (n + 1) ^ 2 ≤ 2 * (256 * n ^ 2) := by nlinarith
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ n * 2 := mul_comm _ _
    calc 4 * c * 16 = 256 * ℓ ^ 2 := by dsimp only [c]; ring
      _ ≤ 2 ^ ℓ := hrec2 ℓ hℓ_ge
      _ ≤ L := hL_pow
  have hcL : 2 * c ≤ L := by omega
  have hc_big : 640 * L * c ≤ 2 ^ (c / 2) := by
    have h1 : 640 < 2 ^ 10 := by norm_num
    have h2 : c < 2 ^ (ℓ + 2) := by
      dsimp only [c]
      have : ℓ ^ 2 < 2 ^ ℓ := by
        have hrec3 : ∀ n : ℕ, 20 ≤ n → n ^ 2 < 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ n hn ih =>
            rw [pow_succ]
            have hnn : 20 * n ≤ n * n := Nat.mul_le_mul_right n hn
            have hstep : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by
              calc (n + 1) ^ 2 = n * n + (2 * n + 1) := by ring
                _ ≤ n * n + 20 * n := by omega
                _ ≤ n * n + n * n := Nat.add_le_add_left hnn _
                _ = 2 * n ^ 2 := by ring
            calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := hstep
              _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih (by omega)
              _ = 2 ^ n * 2 := mul_comm _ _
        exact hrec3 ℓ hℓ_ge
      rw [show ℓ + 2 = 2 + ℓ by ring, pow_add]; norm_num; omega
    calc 640 * L * c ≤ 2 ^ 10 * 2 ^ (ℓ + 1) * 2 ^ (ℓ + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1.le hL_lt.le) h2.le
      _ = 2 ^ (2 * ℓ + 13) := by simp only [← pow_add]; ring_nf
      _ ≤ 2 ^ (c / 2) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          have : c / 2 = 2 * ℓ ^ 2 := by dsimp [c]; omega
          nlinarith
  have h2y_small : 4 * y + 20 * L ≤ K / 3 := by
    have h1 : 4 * y = 2 ^ (b + 2) := by
      change 4 * 2 ^ b = 2 ^ (b + 2); rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, add_comm]
    have h2 : b + 2 ≤ L - 4 := by
      have : b = 8 * ℓ ^ 2 := by dsimp only [b, c]; ring
      omega
    have h3 : 4 * y ≤ 2 ^ (L - 4) := h1 ▸ Nat.pow_le_pow_right (by omega) h2
    have h4 : 20 * L ≤ 2 ^ (L - 4) := by
      have hrec : ∀ n : ℕ, 64 ≤ n → 20 * n ≤ 2 ^ (n - 4) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ n hn ih =>
          rw [show n + 1 - 4 = (n - 4) + 1 by omega, pow_succ]; omega
      exact hrec L (by omega)
    have h5 : 16 * 2 ^ (L - 4) = 2 ^ L := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, show 4 + (L - 4) = L by omega]
    omega
  obtain ⟨h₀, R', Δ₁, Cstar, Padd, Ppairs, U, hh2, hhup, hR'1, hR'eq,
    hPadd_mem, hPadd_card, hPpairs_mem, hPpairs_card, hΔ₁_le, hCstar_pos,
    hU_spec, hU0, hUR', hUstep⟩ := exists_equal_sum_prime_ladder hc64
  let Ppool : Finset ℕ := Padd ∪ Ppairs
  have hP_prime : ∀ r ∈ Ppool, r.Prime ∧ 30 ≤ r ∧ r ≤ 2 * y := by
    intro r hr
    have hz30 : 30 ≤ z :=
      le_trans (by norm_num : 30 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
    have hzy : z ≤ y := Nat.pow_le_pow_right (by omega) (by omega)
    rcases Finset.mem_union.mp hr with hA | hP
    · obtain ⟨hp, hlo, hhi⟩ := hPadd_mem r hA
      exact ⟨hp, le_trans hz30 hlo.le, le_trans hhi (Nat.mul_le_mul_left 2 hzy)⟩
    · obtain ⟨hp, hlo, hhi⟩ := hPpairs_mem r hP
      exact ⟨hp, le_trans (le_trans hz30 hzy) hlo.le, hhi⟩
  have hP_sum : ∑ r ∈ Ppool, (1 / (r : ℝ)) ≤ 1 / 8 := by
    have hs1 : ∑ r ∈ Padd, (1 / (r : ℝ)) ≤ 1 / 16 := by
      calc ∑ r ∈ Padd, (1 / (r : ℝ))
          ≤ ∑ _r ∈ Padd, (1 / (z : ℝ)) := Finset.sum_le_sum fun r hr =>
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hPadd_mem r hr).2.1.le)
        _ = (Padd.card : ℝ) / (z : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ 1 / 16 := by
            rw [div_le_iff₀ (by positivity)]
            have hb3_pos : 1 ≤ b ^ 3 := Nat.one_le_pow 3 b (by omega)
            have h16_400 : 16 ≤ 400 * b ^ 3 :=
              le_trans (by omega : 16 ≤ 400 * 1) (Nat.mul_le_mul_left 400 hb3_pos)
            have : 16 * Padd.card ≤ z :=
              le_trans (Nat.mul_le_mul_right _ h16_400) hPadd_card
            have hr : (16 : ℝ) * (Padd.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast this
            linarith
    have hs2 : ∑ r ∈ Ppairs, (1 / (r : ℝ)) ≤ 1 / 16 := by
      calc ∑ r ∈ Ppairs, (1 / (r : ℝ))
          ≤ ∑ _r ∈ Ppairs, (1 / (y : ℝ)) := Finset.sum_le_sum fun r hr =>
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hPpairs_mem r hr).2.1.le)
        _ = (Ppairs.card : ℝ) / (y : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ 1 / 16 := by
            rw [div_le_iff₀ (by positivity)]
            have hb3_pos : 1 ≤ b ^ 3 := Nat.one_le_pow 3 b (by omega)
            have h16_100 : 16 ≤ 100 * b ^ 3 :=
              le_trans (by omega : 16 ≤ 100 * 1) (Nat.mul_le_mul_left 100 hb3_pos)
            have : 16 * Ppairs.card ≤ y :=
              le_trans (Nat.mul_le_mul_right _ h16_100) hPpairs_card
            have hr : (16 : ℝ) * (Ppairs.card : ℝ) ≤ (y : ℝ) := by exact_mod_cast this
            linarith
    calc ∑ r ∈ Ppool, (1 / (r : ℝ))
        ≤ (∑ r ∈ Padd, (1 / (r : ℝ))) + ∑ r ∈ Ppairs, (1 / (r : ℝ)) :=
          by
            classical
            have hun := Finset.sum_union_inter (s₁ := Padd) (s₂ := Ppairs)
              (f := fun r : ℕ => (1 / (r : ℝ)))
            have hnn : (0 : ℝ) ≤ ∑ r ∈ Padd ∩ Ppairs, (1 / (r : ℝ)) :=
              Finset.sum_nonneg fun _ _ => by positivity
            linarith
      _ ≤ 1 / 8 := by linarith
  have hP_card : Ppool.card ≤ 2 * y := by
    have h1 : Padd.card ≤ z := le_trans (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (by omega) (Nat.one_le_pow 3 b (by omega)))) hPadd_card
    have h2 : Ppairs.card ≤ y := le_trans (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (by omega) (Nat.one_le_pow 3 b (by omega)))) hPpairs_card
    have h3 : z ≤ y := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans (Finset.card_union_le Padd Ppairs) (by omega)
  obtain ⟨G, hGsub, hGcard, hGspec⟩ :=
    exists_good_indices rfl hL400 hc64 h2c_q16 hP_prime hP_sum hP_card hΔ₁_le
  have hblock : ∀ m ∈ G,
      ∃ (wLo wHi : ℕ) (Rec : Finset ℕ),
        wLo < wHi ∧
        wHi * Cstar ≤ primorialIdx m ∧
        primorialIdx m ≤ (wLo + 1) * (K ^ (16 * L) * Cstar * (2 * z) ^ (h₀ * R')) ∧
        Rec.card = R' ∧
        (∀ n ∈ Rec, wLo < n ∧ n ≤ wHi ∧ S n) ∧
        (∃ n ∈ Rec, primorialIdx (m / 2) ≤ n ∧ n ≤ primeSumIdx m * (q n + 1)) := by
    intro m hm
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp (hGsub hm)
    obtain ⟨M, hMsq, hM2, hMlt, hMp, hMb, hMd, hMs, hw7, hwhi⟩ := hGspec m hm
    exact block_records_of_good_index rfl hL400 hc64 hcL hc_big h2y_small
      hmlo hmhi hR'1 hPadd_mem hPadd_card hPpairs_mem hPpairs_card hCstar_pos
      hU_spec hU0 hUR' hUstep hMsq hM2 hMlt hMp hMb hMd hMs hw7 hwhi
  set Δm := h₀ * R' * b / L + 1
  obtain ⟨G', hG'sub, hG'card, hG'sep⟩ := exists_spaced_subset G (Δ := Δm) (Nat.succ_pos _)
  have hh₀R'_big : L ^ 3 ≤ h₀ * R' := by
    have h1 : 800 * b ^ 3 * (h₀ * R') ≥ z := by
      have hd := Nat.div_add_mod z (400 * h₀ * b ^ 3)
      have hm := Nat.mod_lt z
        (show 0 < 400 * h₀ * b ^ 3 from Nat.mul_pos (by omega) (Nat.one_le_pow 3 b (by omega)))
      rw [← hR'eq] at hd
      have h400 : 400 * h₀ * b ^ 3 ≤ 400 * h₀ * b ^ 3 * R' :=
        Nat.le_mul_of_pos_right _ hR'1
      have h800 : 400 * h₀ * b ^ 3 * R' + 400 * h₀ * b ^ 3 * R' =
          800 * b ^ 3 * (h₀ * R') := by ring
      omega
    have h2 : 800 * b ^ 3 * L ^ 3 ≤ z := by
      have hb_pow : 800 * b ^ 3 ≤ 2 ^ (3 * ℓ + 20) := by
        have : b = 8 * ℓ ^ 2 := by dsimp [b, c]; ring
        have hℓ2 : ℓ ^ 2 < 2 ^ ℓ := by
          have hrec3 : ∀ n : ℕ, 20 ≤ n → n ^ 2 < 2 ^ n := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ n hn ih =>
              rw [pow_succ]
              have hnn : 20 * n ≤ n * n := Nat.mul_le_mul_right n hn
              calc (n + 1) ^ 2 = n * n + (2 * n + 1) := by ring
                _ ≤ n * n + n * n := Nat.add_le_add_left (by omega) _
                _ = 2 * n ^ 2 := by ring
                _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih (by omega)
                _ = 2 ^ n * 2 := mul_comm _ _
          exact hrec3 ℓ hℓ_ge
        calc 800 * b ^ 3 = 800 * 512 * (ℓ ^ 2) ^ 3 := by rw [this]; ring
          _ ≤ 2 ^ 20 * (2 ^ ℓ) ^ 3 :=
              Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hℓ2.le 3)
          _ = 2 ^ (3 * ℓ + 20) := by rw [← pow_mul, ← pow_add]; ring_nf
      calc 800 * b ^ 3 * L ^ 3
          ≤ 2 ^ (3 * ℓ + 20) * (2 ^ (ℓ + 1)) ^ 3 :=
            Nat.mul_le_mul hb_pow (Nat.pow_le_pow_left hL_lt.le 3)
        _ = 2 ^ (6 * ℓ + 23) := by simp only [← pow_mul, ← pow_add]; ring_nf
        _ ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) (by
            have h20 : 20 * ℓ ≤ ℓ * ℓ := Nat.mul_le_mul_right ℓ hℓ_ge
            have hc_eq : c = 4 * (ℓ * ℓ) := by dsimp [c]; ring
            omega)
    exact Nat.le_of_mul_le_mul_left (le_trans h2 h1) (by positivity)
  clear hPadd_mem hPadd_card hPpairs_mem hPpairs_card hP_sum hP_card hΔ₁_le hR'eq
  let wLo' : {m // m ∈ G} → ℕ := fun x => (hblock x.1 x.2).choose
  let wHi' : {m // m ∈ G} → ℕ := fun x => (hblock x.1 x.2).choose_spec.choose
  let Rec' : {m // m ∈ G} → Finset ℕ := fun x => (hblock x.1 x.2).choose_spec.choose_spec.choose
  have hspec' : ∀ x : {m // m ∈ G},
      wLo' x < wHi' x ∧
      wHi' x * Cstar ≤ primorialIdx x.1 ∧
      primorialIdx x.1 ≤ (wLo' x + 1) * (K ^ (16 * L) * Cstar * (2 * z) ^ (h₀ * R')) ∧
      (Rec' x).card = R' ∧
      (∀ n ∈ Rec' x, wLo' x < n ∧ n ≤ wHi' x ∧ S n) ∧
      (∃ n ∈ Rec' x, primorialIdx (x.1 / 2) ≤ n ∧ n ≤ primeSumIdx x.1 * (q n + 1)) :=
    fun x => (hblock x.1 x.2).choose_spec.choose_spec.choose_spec
  have hcross : ∀ x y : {m // m ∈ G}, x.1 + Δm ≤ y.1 → wHi' x < wLo' y + 1 := by
    intro x y hxy
    have hx_hi := (hspec' x).2.1
    have hy_lo := (hspec' y).2.2.1
    have hxy_le : x.1 ≤ y.1 := le_trans (Nat.le_add_right x.1 Δm) hxy
    have hprim_ratio : primorialIdx x.1 * 2 ^ ((L - 2) * Δm) ≤ primorialIdx y.1 := by
      have hsplit : primorialIdx y.1 =
          primorialIdx x.1 * ∏ i ∈ Finset.Ico x.1 y.1, nthPrime i :=
        (Finset.prod_range_mul_prod_Ico nthPrime hxy_le).symm
      rw [hsplit]
      refine Nat.mul_le_mul_left _ ?_
      have hx_gt : K / 3 < x.1 := (Finset.mem_Ioc.mp (hGsub x.2)).1
      have h2L2 : 2 ^ (L - 2) ≤ K / 3 := by
        have : 4 * 2 ^ (L - 2) = 2 ^ L := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (L - 2) = L by omega]
        omega
      calc 2 ^ ((L - 2) * Δm)
          = (2 ^ (L - 2)) ^ Δm := pow_mul 2 (L - 2) Δm
        _ ≤ (2 ^ (L - 2)) ^ (Finset.Ico x.1 y.1).card :=
            Nat.pow_le_pow_right (by positivity) (by rw [Nat.card_Ico]; omega)
        _ = ∏ _i ∈ Finset.Ico x.1 y.1, 2 ^ (L - 2) := (Finset.prod_const _).symm
        _ ≤ ∏ i ∈ Finset.Ico x.1 y.1, nthPrime i := Finset.prod_le_prod' fun i hi =>
            le_trans h2L2 (le_trans hx_gt.le
              (le_trans (Finset.mem_Ico.mp hi).1 (by have := add_two_le_nthPrime i; omega)))
    have hpow_gt : K ^ (16 * L) * (2 * z) ^ (h₀ * R') < 2 ^ ((L - 2) * Δm) := by
      have hK_lt : K < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) K
      have h1 : K ^ (16 * L) * (2 * z) ^ (h₀ * R') ≤
          2 ^ ((L + 1) * (16 * L) + (c + 1) * (h₀ * R')) := by
        have h2z : 2 * z = 2 ^ (c + 1) := by dsimp [z]; rw [pow_succ]; ring
        have hp1 : K ^ (16 * L) ≤ 2 ^ ((L + 1) * (16 * L)) := by
          rw [pow_mul 2 (L + 1) (16 * L)]; exact Nat.pow_le_pow_left hK_lt.le _
        have hp2 : (2 * z) ^ (h₀ * R') = 2 ^ ((c + 1) * (h₀ * R')) := by
          rw [h2z, pow_mul 2 (c + 1) (h₀ * R')]
        rw [pow_add, ← hp2]
        exact Nat.mul_le_mul hp1 le_rfl
      refine lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by omega) ?_)
      have hΔ_mul : h₀ * R' * b < L * Δm := by
        dsimp only [Δm]
        have hd := Nat.div_add_mod (h₀ * R' * b) L
        have hm := Nat.mod_lt (h₀ * R' * b) (by omega : 0 < L)
        rw [mul_add, mul_one]; omega
      have h78 : 7 * L ≤ 8 * (L - 2) := by omega
      have hLΔ : 7 * (h₀ * R' * b) < 8 * ((L - 2) * Δm) := by
        calc 7 * (h₀ * R' * b) < 7 * (L * Δm) := Nat.mul_lt_mul_of_pos_left hΔ_mul (by omega)
          _ = (7 * L) * Δm := by ring
          _ ≤ (8 * (L - 2)) * Δm := Nat.mul_le_mul_right Δm h78
          _ = 8 * ((L - 2) * Δm) := by ring
      have hb2c : b = 2 * c := rfl
      have hgap : 8 * ((L + 1) * (16 * L) + (c + 1) * (h₀ * R')) ≤ 7 * (h₀ * R' * (2 * c)) := by
        have hc1 : 8 * (c + 1) ≤ 10 * c := by omega
        have hrem : 8 * ((L + 1) * (16 * L)) ≤ 4 * c * (h₀ * R') := by
          have hl1 : 8 * ((L + 1) * (16 * L)) ≤ 4 * L ^ 3 := by
            calc 8 * ((L + 1) * (16 * L)) = (32 * (L + 1)) * (4 * L) := by ring
              _ ≤ (L * L) * (4 * L) := Nat.mul_le_mul_right _
                  (le_trans (by omega : 32 * (L + 1) ≤ 400 * L) (Nat.mul_le_mul_right L hL400))
              _ = 4 * L ^ 3 := by ring
          have hl2 : 4 * L ^ 3 ≤ 4 * c * L ^ 3 := by
            calc 4 * L ^ 3 = 4 * 1 * L ^ 3 := by ring
              _ ≤ 4 * c * L ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (by omega))
          exact le_trans (le_trans hl1 hl2) (Nat.mul_le_mul_left (4 * c) hh₀R'_big)
        have h10 : 8 * ((c + 1) * (h₀ * R')) ≤ 10 * c * (h₀ * R') := by
          calc 8 * ((c + 1) * (h₀ * R')) = (8 * (c + 1)) * (h₀ * R') := by ring
            _ ≤ (10 * c) * (h₀ * R') := Nat.mul_le_mul_right _ hc1
            _ = 10 * c * (h₀ * R') := by ring
        calc 8 * ((L + 1) * (16 * L) + (c + 1) * (h₀ * R'))
            = 8 * ((L + 1) * (16 * L)) + 8 * ((c + 1) * (h₀ * R')) := by ring
          _ ≤ 4 * c * (h₀ * R') + 10 * c * (h₀ * R') := Nat.add_le_add hrem h10
          _ = 7 * (h₀ * R' * b) := by rw [hb2c]; ring
      have hlt8 := lt_of_le_of_lt hgap hLΔ
      omega
    have hmul : wHi' x * (Cstar * (K ^ (16 * L) * (2 * z) ^ (h₀ * R'))) <
        (wLo' y + 1) * (Cstar * (K ^ (16 * L) * (2 * z) ^ (h₀ * R'))) := by
      have hwHi_pos : 0 < wHi' x := by have := (hspec' x).1; omega
      calc wHi' x * (Cstar * (K ^ (16 * L) * (2 * z) ^ (h₀ * R')))
          = (wHi' x * Cstar) * (K ^ (16 * L) * (2 * z) ^ (h₀ * R')) := by ring
        _ < (wHi' x * Cstar) * 2 ^ ((L - 2) * Δm) :=
            Nat.mul_lt_mul_of_pos_left hpow_gt (mul_pos hwHi_pos hCstar_pos)
        _ ≤ primorialIdx x.1 * 2 ^ ((L - 2) * Δm) := Nat.mul_le_mul_right _ hx_hi
        _ ≤ primorialIdx y.1 := hprim_ratio
        _ ≤ (wLo' y + 1) * (K ^ (16 * L) * Cstar * (2 * z) ^ (h₀ * R')) := hy_lo
        _ = (wLo' y + 1) * (Cstar * (K ^ (16 * L) * (2 * z) ^ (h₀ * R'))) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  let G'sub : Finset {m // m ∈ G} := G'.attach.map
    ⟨fun x => ⟨x.1, hG'sub x.2⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  have hG'sub_card : G'sub.card = G'.card := by simp [G'sub]
  have hRec_pw : (G'sub : Set {m // m ∈ G}).PairwiseDisjoint Rec' := by
    intro x hx y hy hne
    change Disjoint (Rec' x) (Rec' y)
    have hx' : x.1 ∈ G' := by
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.2
    have hy' : y.1 ∈ G' := by
      rcases Finset.mem_map.mp hy with ⟨a, _, rfl⟩; exact a.2
    have hval_ne : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    rw [Finset.disjoint_left]
    intro n hnx hny
    obtain ⟨hnx_lo, hnx_hi, _⟩ := (hspec' x).2.2.2.2.1 n hnx
    obtain ⟨hny_lo, hny_hi, _⟩ := (hspec' y).2.2.2.2.1 n hny
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · have := hcross x y (hG'sep x.1 hx' y.1 hy' hlt); omega
    · exact hval_ne heq
    · have := hcross y x (hG'sep y.1 hy' x.1 hx' hgt); omega
  let AllRec : Finset ℕ := G'sub.biUnion Rec'
  have hAll_sub : AllRec ⊆ (Finset.Ico 1 (primorialIdx K)).filter S := by
    intro n hn
    rcases Finset.mem_biUnion.mp hn with ⟨x, _, hnx⟩
    obtain ⟨_, hn_hi, hSn⟩ := (hspec' x).2.2.2.2.1 n hnx
    have hx_le : x.1 ≤ K := (Finset.mem_Ioc.mp (hGsub x.2)).2
    have hn_lt : n < primorialIdx K := by
      have hw_hi := (hspec' x).2.1
      have hC2 : 2 ≤ Cstar := by
        rw [← hU0]
        have h1 : 1 ≤ (U 0).card := by
          by_contra h0
          have hemp : U 0 = ∅ := Finset.card_eq_zero.mp (by omega)
          have hsum0 := (hU_spec 0 (Nat.zero_le R')).2.1
          rw [hemp, Finset.sum_empty] at hsum0
          have hsum1 := (hU_spec 1 hR'1).2.1
          have hsub1 := (hU_spec 1 hR'1).1
          have hne1 : (U 1).Nonempty := by
            by_contra he
            have hemp1 := Finset.not_nonempty_iff_eq_empty.mp he
            have hst := hUstep 0 (by omega)
            rw [hemp, hemp1, Finset.prod_empty] at hst
            simp [cQuot] at hst
          obtain ⟨r, hr⟩ := hne1
          have hrpos : 0 < r := (hP_prime r (hsub1 hr)).1.pos
          have hle1 : r ≤ ∑ x ∈ U 1, x :=
            Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hr
          omega
        obtain ⟨r, hr⟩ := Finset.card_pos.mp h1
        exact le_trans (hP_prime r ((hU_spec 0 (Nat.zero_le R')).1 hr)).1.two_le
          (Nat.le_of_dvd (by rw [hU0]; exact hCstar_pos) (Finset.dvd_prod_of_mem _ hr))
      have hw_pos : 0 < wHi' x := by have := (hspec' x).1; omega
      have hlt_m : wHi' x < primorialIdx x.1 :=
        lt_of_lt_of_le (lt_mul_of_one_lt_right hw_pos (by omega)) hw_hi
      exact lt_of_le_of_lt hn_hi (lt_of_lt_of_le hlt_m (primorialIdx_mono hx_le))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by have := hSn.1.1; omega, hn_lt⟩, hSn⟩
  have hAll_card : AllRec.card = G'.card * R' := by
    rw [Finset.card_biUnion hRec_pw]
    calc ∑ x ∈ G'sub, (Rec' x).card
        = ∑ _x ∈ G'sub, R' := Finset.sum_congr rfl fun x _ => (hspec' x).2.2.2.1
      _ = G'.card * R' := by simp [hG'sub_card]
  have hmain_nat : K * L ≤ D₀ * ℓ ^ 4 * ((Finset.Ico 1 (primorialIdx K)).filter S).card := by
    have hrec_ge : G'.card * R' ≤ ((Finset.Ico 1 (primorialIdx K)).filter S).card :=
      hAll_card ▸ Finset.card_le_card hAll_sub
    have hΔ_le : L * Δm ≤ 2 * (h₀ * R' * b) := by
      dsimp only [Δm]
      rw [mul_add, mul_one]
      have h1 : L * (h₀ * R' * b / L) ≤ h₀ * R' * b := Nat.mul_div_le _ _
      have h2 : L ≤ h₀ * R' * b := by
        have hb1 : 1 ≤ b := by omega
        have hL3 : L ≤ L ^ 3 := Nat.le_self_pow (by omega) L
        exact le_trans (le_trans hL3 hh₀R'_big) (Nat.le_mul_of_pos_right _ hb1)
      omega
    have hh₀b : h₀ * b ≤ 1280 * ℓ ^ 4 := by
      have hb_eq : b = 8 * ℓ ^ 2 := by dsimp [b, c]; ring
      calc h₀ * b ≤ (20 * b) * b := Nat.mul_le_mul_right b hhup
        _ = 1280 * ℓ ^ 4 := by rw [hb_eq]; ring
    calc K * L ≤ (cGoodDen * G.card) * L := Nat.mul_le_mul_right L hGcard
      _ ≤ (cGoodDen * (2 * Δm * G'.card)) * L :=
          Nat.mul_le_mul_right L (Nat.mul_le_mul_left _ hG'card)
      _ = 2 * cGoodDen * G'.card * (L * Δm) := by ring
      _ ≤ 2 * cGoodDen * G'.card * (2 * (h₀ * R' * b)) := Nat.mul_le_mul_left _ hΔ_le
      _ = 4 * cGoodDen * (h₀ * b) * (G'.card * R') := by ring
      _ ≤ 4 * cGoodDen * (1280 * ℓ ^ 4) * ((Finset.Ico 1 (primorialIdx K)).filter S).card :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hh₀b) hrec_ge
      _ ≤ D₀ * ℓ ^ 4 * ((Finset.Ico 1 (primorialIdx K)).filter S).card :=
          Nat.mul_le_mul_right _ (by
            calc 4 * cGoodDen * (1280 * ℓ ^ 4) = 5120 * (cGoodDen * ℓ ^ 4) := by ring
              _ ≤ 10240 * (cGoodDen * ℓ ^ 4) := Nat.mul_le_mul_right _ (by omega)
              _ = D₀ * ℓ ^ 4 := by dsimp only [D₀]; ring)
  have hGne : G.Nonempty := Finset.card_pos.mp (by
    by_contra h0
    have : G.card = 0 := by omega
    rw [this, mul_zero] at hGcard; omega)
  obtain ⟨m₀, hm₀⟩ := hGne
  let x₀ : {m // m ∈ G} := ⟨m₀, hm₀⟩
  obtain ⟨n₀, hn₀_mem, hn₀_lo, hn₀_q⟩ := (hspec' x₀).2.2.2.2.2
  obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp (hGsub hm₀)
  have hn₀_in : n₀ ∈ (Finset.Ico 1 (primorialIdx K)).filter S := by
    obtain ⟨_, hn_hi, hSn⟩ := (hspec' x₀).2.2.2.2.1 n₀ hn₀_mem
    have hw_hi := (hspec' x₀).2.1
    have hlt_K : n₀ < primorialIdx K := by
      have hC2 : 2 ≤ Cstar := by
        obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < (U 0).card by
          by_contra h0
          have hemp : U 0 = ∅ := Finset.card_eq_zero.mp (by omega)
          have hs0 := (hU_spec 0 (Nat.zero_le R')).2.1
          rw [hemp, Finset.sum_empty] at hs0
          have hne1 : (U 1).Nonempty := by
            by_contra he
            have hst := hUstep 0 (by omega)
            rw [hemp, Finset.not_nonempty_iff_eq_empty.mp he, Finset.prod_empty] at hst
            simp [cQuot] at hst
          obtain ⟨r, hr⟩ := hne1
          have hrpos : 0 < r := (hP_prime r ((hU_spec 1 hR'1).1 hr)).1.pos
          have hle1 : r ≤ ∑ x ∈ U 1, x :=
            Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hr
          have hs1 := (hU_spec 1 hR'1).2.1
          omega)
        rw [← hU0]
        exact le_trans (hP_prime r ((hU_spec 0 (Nat.zero_le R')).1 hr)).1.two_le
          (Nat.le_of_dvd (by rw [hU0]; exact hCstar_pos) (Finset.dvd_prod_of_mem _ hr))
      have hw_pos : 0 < wHi' x₀ := by have := (hspec' x₀).1; omega
      exact lt_of_le_of_lt hn_hi
        (lt_of_lt_of_le (lt_of_lt_of_le (lt_mul_of_one_lt_right hw_pos (by omega)) hw_hi)
          (primorialIdx_mono hmhi))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by have := hSn.1.1; omega, hlt_K⟩, hSn⟩
  refine ⟨hmain_nat, n₀,
    le_trans (primorialIdx_mono (by omega : K / 6 ≤ m₀ / 2)) hn₀_lo,
    (Finset.mem_Ico.mp (Finset.mem_filter.mp hn₀_in).1).2,
    (Finset.mem_filter.mp hn₀_in).2,
    le_trans hn₀_q (Nat.mul_le_mul_right _ (primeSumIdx_mono hmhi))⟩

/-- Superlinear primorial record density: for all sufficiently large `K`, the interval
`[1, P_K)` contains at least `c · K log K / (log(log K))⁴` terms of OEIS A380487. -/
theorem record_count_primorial_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      c * (K : ℝ) * Real.log (K : ℝ) / (Real.log (Real.log (K : ℝ))) ^ 4 ≤
        (Nat.card {n : ℕ | 1 ≤ n ∧ n < primorialIdx K ∧ S n} : ℝ) := by
  classical
  obtain ⟨D₀, K₀, hD₀, hK₀, hspec⟩ := primorial_records_nat_lower
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 := Real.add_one_le_exp (1 / 2 : ℝ)
    have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  let c : ℝ := (Real.log 2) ^ 4 / (32 * (D₀ : ℝ) * Real.log 2)
  refine ⟨c, by positivity, K₀, fun K hK => ?_⟩
  obtain ⟨hnat, _⟩ := hspec K hK
  set L := Nat.log 2 K
  set ℓ := Nat.log 2 L
  set cnt := ((Finset.Ico 1 (primorialIdx K)).filter S).card
  have hcard_eq : Nat.card {n : ℕ | 1 ≤ n ∧ n < primorialIdx K ∧ S n} = cnt := by
    have hset : {n : ℕ | 1 ≤ n ∧ n < primorialIdx K ∧ S n} =
        (((Finset.Ico 1 (primorialIdx K)).filter S : Finset ℕ) : Set ℕ) := by
      ext n; simp [Finset.mem_Ico, and_assoc]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hcard_eq]
  have hL400 : 400 ≤ L := le_trans hK₀ (Nat.log_mono_right hK)
  have hKpos : 0 < K := by
    exact Nat.pos_of_ne_zero fun hk0 => by simp [hk0, L] at hL400
  have hℓ8 : 8 ≤ ℓ := by
    have : 2 ^ 8 ≤ L := by omega
    simpa only [Nat.log_pow (by omega : 1 < 2)] using Nat.log_mono_right (b := 2) this
  have hlogK_le : Real.log (K : ℝ) ≤ 2 * (L : ℝ) * Real.log 2 := by
    have hlt : (K : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by omega : 1 < 2) K).le
    have h1 : Real.log (K : ℝ) ≤ ((L : ℝ) + 1) * Real.log 2 := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hlt
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    nlinarith
  have hlogK_ge : (L : ℝ) * Real.log 2 ≤ Real.log (K : ℝ) := by
    have hle : (2 : ℝ) ^ L ≤ (K : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show K ≠ 0 by omega)
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hle
  have hllK_ge : (ℓ : ℝ) * Real.log 2 ≤ 2 * Real.log (Real.log (K : ℝ)) := by
    have hle : (2 : ℝ) ^ ℓ ≤ (L : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h1 : (ℓ : ℝ) * Real.log 2 ≤ Real.log (L : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hle
    have h2 : Real.log (L : ℝ) + Real.log (Real.log 2) ≤ Real.log (Real.log (K : ℝ)) := by
      rw [← Real.log_mul (by positivity) hlog2_pos.ne']
      exact Real.log_le_log (by positivity) hlogK_ge
    have h3 : -(2 : ℝ) ≤ Real.log (Real.log 2) := by
      rw [Real.le_log_iff_exp_le hlog2_pos]
      have hlog2_ge : (1 / 4 : ℝ) ≤ Real.log 2 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        by_contra hgt
        have : (2 : ℝ) ^ 4 < Real.exp (1 / 4 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ (by linarith) (by norm_num) (by omega)
        linarith [exp_one_lt_three]
      have he2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4e : (4 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        have hprod : Real.exp (-2 : ℝ) * Real.exp 2 = 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (-2 : ℝ)]
      linarith
    have hℓ_r : (8 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ8
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      by_contra hgt
      have : (2 : ℝ) ^ 2 < Real.exp (1 / 2 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by omega)
      linarith [exp_one_lt_three]
    nlinarith
  have hllK_pos : (0 : ℝ) < Real.log (Real.log (K : ℝ)) := by
    have : (0 : ℝ) < (ℓ : ℝ) * Real.log 2 := by
      have : 0 < ℓ := by omega
      positivity
    linarith
  have hpow4 : ((ℓ : ℝ) * Real.log 2) ^ 4 ≤ 16 * (Real.log (Real.log (K : ℝ))) ^ 4 := by
    calc ((ℓ : ℝ) * Real.log 2) ^ 4
        ≤ (2 * Real.log (Real.log (K : ℝ))) ^ 4 := pow_le_pow_left₀ (by positivity) hllK_ge 4
      _ = 16 * (Real.log (Real.log (K : ℝ))) ^ 4 := by ring
  have hnat_r : (K : ℝ) * (L : ℝ) ≤ (D₀ : ℝ) * (ℓ : ℝ) ^ 4 * (cnt : ℝ) := by
    exact_mod_cast hnat
  rw [div_le_iff₀ (pow_pos hllK_pos 4)]
  have hD_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  calc c * (K : ℝ) * Real.log (K : ℝ)
      ≤ c * (K : ℝ) * (2 * (L : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlogK_le (by positivity)
    _ = (Real.log 2) ^ 4 / (16 * (D₀ : ℝ)) * ((K : ℝ) * (L : ℝ)) := by
        dsimp only [c]; field_simp; ring
    _ ≤ (Real.log 2) ^ 4 / (16 * (D₀ : ℝ)) * ((D₀ : ℝ) * (ℓ : ℝ) ^ 4 * (cnt : ℝ)) :=
        mul_le_mul_of_nonneg_left hnat_r (by positivity)
    _ = (cnt : ℝ) * (((ℓ : ℝ) * Real.log 2) ^ 4 / 16) := by field_simp
    _ ≤ (cnt : ℝ) * (Real.log (Real.log (K : ℝ))) ^ 4 :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg cnt)

/-! ### Section 8: Infinitude, extremal sharpness, prime-factor growth, and main disproof -/

/-- The record set `S` defining OEIS A380487 is infinite. -/
theorem infinite_S : (Set.ofPred S).Infinite := by
  classical
  obtain ⟨D₀, K₀, _, hK₀, hspec⟩ := primorial_records_nat_lower
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℕ, 2 ^ 20 ≤ Nat.log 2 K₂ :=
    ⟨2 ^ (2 ^ 20), by rw [Nat.log_pow (by omega)]⟩
  set K := max (max K₀ K₂) (D₀ * (B + 2))
  have hKK₀ : K₀ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKK₂ : K₂ ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨hnat, _⟩ := hspec K hKK₀
  set L := Nat.log 2 K
  set ℓ := Nat.log 2 L
  have hL400 : 400 ≤ L := le_trans hK₀ (Nat.log_mono_right hKK₀)
  have hL20 : 2 ^ 20 ≤ L := le_trans hK₂ (Nat.log_mono_right hKK₂)
  have hKpos : 0 < K := by
    exact Nat.pos_of_ne_zero fun hk0 => by simp [hk0, L] at hL400
  have hsub : (Finset.Ico 1 (primorialIdx K)).filter S ⊆ Finset.range (B + 1) := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hB (Finset.mem_filter.mp hn).2))
  have hcnt : ((Finset.Ico 1 (primorialIdx K)).filter S).card ≤ B + 1 := by
    simpa using Finset.card_le_card hsub
  have hℓ4_lt : ℓ ^ 4 < L := by
    have hℓ_ge : 8 ≤ ℓ := by
      have : 2 ^ 8 ≤ L := by omega
      simpa only [Nat.log_pow (by omega : 1 < 2)] using Nat.log_mono_right (b := 2) this
    have hLp : 2 ^ ℓ ≤ L := Nat.pow_log_le_self 2 (by omega)
    have hℓ20 : 20 ≤ ℓ := by
      simpa only [Nat.log_pow (by omega : 1 < 2)] using Nat.log_mono_right (b := 2) hL20
    clear hL20 hK₂
    have hrec : ∀ n : ℕ, 20 ≤ n → n ^ 4 < 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [pow_succ]
        have h1 : 20 * n ^ 3 ≤ n ^ 4 := by
          calc 20 * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) hn
            _ = n ^ 4 := (pow_succ' n 3).symm
        have h2 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : n ≤ n ^ 3 := Nat.le_self_pow (by omega) n
        have h4 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
        have hexp : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
        have hst : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by omega
        calc (n + 1) ^ 4 ≤ 2 * n ^ 4 := hst
          _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih (by omega)
          _ = 2 ^ n * 2 := mul_comm _ _
    exact lt_of_lt_of_le (hrec ℓ hℓ20) hLp
  have hKB : D₀ * (B + 1) < K := by
    have : D₀ * (B + 2) ≤ K := le_max_right _ _
    have hD1 : 1 ≤ D₀ := by
      by_contra h0
      have : D₀ = 0 := by omega
      rw [this, zero_mul, zero_mul] at hnat
      have : 0 < K * L := by
        have : 0 < K := hKpos
        positivity
      omega
    nlinarith
  have hcontra : K * L < D₀ * (B + 1) * L := by
    have h1 : D₀ * ℓ ^ 4 * ((Finset.Ico 1 (primorialIdx K)).filter S).card ≤
        D₀ * ℓ ^ 4 * (B + 1) := Nat.mul_le_mul_left _ hcnt
    have h2 : D₀ * ℓ ^ 4 * (B + 1) = D₀ * (B + 1) * ℓ ^ 4 := by ring
    have h3 : D₀ * (B + 1) * ℓ ^ 4 < D₀ * (B + 1) * L := by
      by_cases h0 : D₀ = 0
      · subst h0; simp at hnat; omega
      · exact Nat.mul_lt_mul_of_pos_left hℓ4_lt (by positivity)
    omega
  exact absurd (Nat.lt_of_mul_lt_mul_right hcontra) (by omega)

/-- The sequence `a` of OEIS A380487 is strictly increasing on `{k : ℕ | 1 ≤ k}`. -/
theorem a_strictMono : StrictMonoOn a (Set.Ici 1) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  have h1 : 1 ≤ k₁ := hk₁
  have h2 : 1 ≤ k₂ := hk₂
  exact Nat.nth_strictMono infinite_S (by omega : k₁ - 1 < k₂ - 1)

/-- Sharpness of `maxQuotient_upper`: there exists `c > 0` such that infinitely many records
`n ∈ S` satisfy `q(n) ≥ c · n log(log n) / (log n)²`. -/
theorem maxQuotient_sharp_infinitely_often :
    ∃ c : ℝ, 0 < c ∧ ∀ X₀ : ℕ, ∃ n : ℕ, X₀ ≤ n ∧ S n ∧
      c * (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 2 ≤ (q n : ℝ) := by
  classical
  obtain ⟨_, K₀, _, hK₀, hspec⟩ := primorial_records_nat_lower
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := Real.log 2 / 98304
  refine ⟨c, by positivity, fun X₀ => ?_⟩
  set K := max K₀ (6 * (X₀ + 1))
  obtain ⟨_, n, hn_lo, hn_hi, hSn, hn_q⟩ := hspec K (le_max_left _ _)
  have hL400 : 400 ≤ Nat.log 2 K := le_trans hK₀ (Nat.log_mono_right (le_max_left _ _))
  have hKpos : 0 < K := Nat.pos_of_ne_zero fun hk0 => by simp [hk0] at hL400
  have hK_ge1024 : 1024 ≤ K :=
    le_trans (by norm_num : 1024 ≤ 2 ^ 10)
      (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_log_le_self 2 (by omega)))
  have hn_ge_2pow : 2 ^ (K / 6) ≤ n := le_trans (two_pow_le_primorialIdx (K / 6)) hn_lo
  have hn_X₀ : X₀ ≤ n := by
    have h1 : X₀ + 1 ≤ K / 6 := by have := le_max_right K₀ (6 * (X₀ + 1)); omega
    exact le_trans (le_trans (by omega) Nat.lt_two_pow_self.le)
      (le_trans (Nat.pow_le_pow_right (by omega) h1) hn_ge_2pow)
  set L := Nat.log 2 K
  have hn_pos : (0 : ℝ) < (n : ℝ) := by have := hSn.1.1; positivity
  have hlogn_ge : ((K / 6 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have hr : (2 : ℝ) ^ (K / 6) ≤ (n : ℝ) := by exact_mod_cast hn_ge_2pow
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hr
  have hK6_ge : (K : ℝ) ≤ 7 * ((K / 6 : ℕ) : ℝ) := by
    exact_mod_cast (show K ≤ 7 * (K / 6) by omega)
  have hlogn_K : (K : ℝ) * Real.log 2 ≤ 7 * Real.log (n : ℝ) := by nlinarith
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by
    have : (0 : ℝ) < (K : ℝ) := by
      have : 0 < K := hKpos
      exact_mod_cast this
    nlinarith
  have hlogn_big : (16 : ℝ) ≤ Real.log (n : ℝ) := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      by_contra hgt
      have : (2 : ℝ) ^ 2 < Real.exp (1 / 2 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by omega)
      linarith [exp_one_lt_three]
    have hK_r : (400 : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (le_trans (by norm_num : 400 ≤ 1024) hK_ge1024)
    nlinarith
  have hlln_ge : (0 : ℝ) < Real.log (Real.log (n : ℝ)) :=
    Real.log_pos (by linarith)
  have hlln_le : (L : ℝ) * Real.log 2 ≤ 2 * Real.log (Real.log (n : ℝ)) := by
    have hle : (2 : ℝ) ^ L ≤ (K : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h1 : (L : ℝ) * Real.log 2 ≤ Real.log (K : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hle
    have h2 : Real.log (K : ℝ) ≤ Real.log (7 / Real.log 2 * Real.log (n : ℝ)) := by
      refine Real.log_le_log (by
        have : 0 < K := hKpos
        exact_mod_cast this) ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      linarith
    have h3 : Real.log (7 / Real.log 2 * Real.log (n : ℝ)) =
        Real.log (7 / Real.log 2) + Real.log (Real.log (n : ℝ)) :=
      Real.log_mul (by positivity) hlogn_pos.ne'
    have h4 : Real.log (7 / Real.log 2) ≤ 4 := by
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        by_contra hgt
        have : (2 : ℝ) ^ 2 < Real.exp (1 / 2 : ℝ) ^ 2 :=
          pow_lt_pow_left₀ (by linarith) (by norm_num) (by omega)
        linarith [exp_one_lt_three]
      have h14 : 7 / Real.log 2 ≤ 14 := by
        rw [div_le_iff₀ hlog2_pos]; linarith
      have he4 : (14 : ℝ) ≤ Real.exp 4 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h2e 4
        rw [← Real.exp_nat_mul] at this
        norm_num at this; linarith
      exact (Real.log_le_iff_le_exp (by positivity)).mpr (le_trans h14 he4)
    have hL_r : (400 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL400
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      by_contra hgt
      have : (2 : ℝ) ^ 2 < Real.exp (1 / 2 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by omega)
      linarith [exp_one_lt_three]
    nlinarith
  have hlln_up : Real.log (Real.log (n : ℝ)) ≤ 2 * (L : ℝ) * Real.log 2 := by
    have hn_4 : (n : ℝ) ≤ (4 : ℝ) ^ nthPrime K := by
      exact_mod_cast le_trans hn_hi.le (primorialIdx_le_four_pow K)
    have hpK : nthPrime K ≤ 24 * K * L := nthPrime_upper (by omega)
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have hln_up : Real.log (n : ℝ) ≤ 48 * (K : ℝ) * (L : ℝ) := by
      calc Real.log (n : ℝ) ≤ Real.log ((4 : ℝ) ^ nthPrime K) := Real.log_le_log hn_pos hn_4
        _ = (nthPrime K : ℝ) * Real.log 4 := Real.log_pow 4 _
        _ ≤ (24 * (K : ℝ) * (L : ℝ)) * 2 :=
            mul_le_mul (by exact_mod_cast hpK) hlog4 (Real.log_nonneg (by norm_num)) (by positivity)
        _ = 48 * (K : ℝ) * (L : ℝ) := by ring
    have h48KL : 48 * (K : ℝ) * (L : ℝ) ≤ (2 : ℝ) ^ (2 * L) := by
      have hKlt : K < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) K
      have h48L : 48 * L ≤ 2 ^ (L - 1) := by
        have hrec : ∀ t : ℕ, 64 ≤ t → 48 * t ≤ 2 ^ (t - 1) := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => norm_num
          | succ t ht ih =>
            rw [show t + 1 - 1 = (t - 1) + 1 by omega, pow_succ]; omega
        exact hrec L (by omega)
      have hnat : 48 * K * L ≤ 2 ^ (2 * L) := by
        calc 48 * K * L = K * (48 * L) := by ring
          _ ≤ 2 ^ (L + 1) * 2 ^ (L - 1) := Nat.mul_le_mul hKlt.le h48L
          _ = 2 ^ (2 * L) := by rw [← pow_add]; congr 1; omega
      exact_mod_cast hnat
    simpa [Real.log_pow, mul_assoc] using
      Real.log_le_log hlogn_pos (le_trans hln_up h48KL)
  let _ := hlln_le
  have hq_ge : (n : ℝ) ≤ 2 * (primeSumIdx K : ℝ) * (q n : ℝ) := by
    have hq1 : 1 ≤ q n := q_pos_of_D hSn.1
    have : n ≤ 2 * primeSumIdx K * q n := by nlinarith
    exact_mod_cast this
  have hSK_le : (primeSumIdx K : ℝ) ≤ 24 * (K : ℝ) ^ 2 * (L : ℝ) := by
    exact_mod_cast primeSumIdx_upper (by omega)
  have hSK_log : 2 * (primeSumIdx K : ℝ) * Real.log (Real.log (n : ℝ)) ≤
      98304 / Real.log 2 * (Real.log (n : ℝ)) ^ 2 := by
    have hSK_mul : 2 * (primeSumIdx K : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        48 * (K : ℝ) ^ 2 * (L : ℝ) * (2 * (L : ℝ) * Real.log 2) := by
      have h1 : 2 * (primeSumIdx K : ℝ) ≤ 48 * (K : ℝ) ^ 2 * (L : ℝ) := by linarith
      exact mul_le_mul h1 hlln_up hlln_ge.le (by positivity)
    -- log n;
    -- actually log n ≥ (K/6) * log(K/6) (from primorialIdx_ge_half_pow).
    have hlogn_strong : (K : ℝ) * (L : ℝ) * Real.log 2 ≤ 32 * Real.log (n : ℝ) := by
      have hp_half : ((K / 6 / 2) : ℕ) ^ (K / 6 / 2) ≤ n :=
        le_trans (primorialIdx_ge_half_pow (K / 6)) hn_lo
      have h2L4 : 2 ^ (L - 4) ≤ K / 6 / 2 := by
        have hKp : 2 ^ L ≤ K := Nat.pow_log_le_self 2 (by omega)
        have : 16 * 2 ^ (L - 4) = 2 ^ L := by
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, show 4 + (L - 4) = L by omega]
        omega
      have hpow : (2 : ℝ) ^ ((L - 4) * (K / 6 / 2)) ≤ (n : ℝ) := by
        have hnat : 2 ^ ((L - 4) * (K / 6 / 2)) ≤ n := by
          rw [pow_mul]
          exact le_trans (Nat.pow_le_pow_left h2L4 _) hp_half
        exact_mod_cast hnat
      have hl : (((L - 4) * (K / 6 / 2) : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
      have hnat_kl : K * L ≤ 32 * ((L - 4) * (K / 6 / 2)) := by
        have h1 : K ≤ 13 * (K / 6 / 2) := by omega
        have h2 : 13 * L ≤ 32 * (L - 4) := by omega
        calc K * L ≤ (13 * (K / 6 / 2)) * L := Nat.mul_le_mul_right L h1
          _ = (K / 6 / 2) * (13 * L) := by ring
          _ ≤ (K / 6 / 2) * (32 * (L - 4)) := Nat.mul_le_mul_left _ h2
          _ = 32 * ((L - 4) * (K / 6 / 2)) := by ring
      have hkl_r : (K : ℝ) * (L : ℝ) ≤ 32 * (((L - 4) * (K / 6 / 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat_kl
      nlinarith
    have hsq_kl : ((K : ℝ) * (L : ℝ) * Real.log 2) ^ 2 ≤ 1024 * (Real.log (n : ℝ)) ^ 2 := by
      calc ((K : ℝ) * (L : ℝ) * Real.log 2) ^ 2
          ≤ (32 * Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hlogn_strong 2
        _ = 1024 * (Real.log (n : ℝ)) ^ 2 := by ring
    have h1 : 2 * (primeSumIdx K : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        96 / Real.log 2 * ((K : ℝ) * (L : ℝ) * Real.log 2) ^ 2 := by
      have h2 : 48 * (K : ℝ) ^ 2 * (L : ℝ) * (2 * (L : ℝ) * Real.log 2) =
          96 / Real.log 2 * ((K : ℝ) * (L : ℝ) * Real.log 2) ^ 2 := by
        field_simp; ring
      linarith
    calc 2 * (primeSumIdx K : ℝ) * Real.log (Real.log (n : ℝ))
        ≤ 96 / Real.log 2 * ((K : ℝ) * (L : ℝ) * Real.log 2) ^ 2 := h1
      _ ≤ 96 / Real.log 2 * (1024 * (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_kl (by positivity)
      _ = 98304 / Real.log 2 * (Real.log (n : ℝ)) ^ 2 := by ring
  refine ⟨n, hn_X₀, hSn, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hlogn_pos)]
  have h1 : (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
      (q n : ℝ) * (2 * (primeSumIdx K : ℝ) * Real.log (Real.log (n : ℝ))) := by
    have := mul_le_mul_of_nonneg_right hq_ge hlln_ge.le
    linarith
  have h2 : (q n : ℝ) * (2 * (primeSumIdx K : ℝ) * Real.log (Real.log (n : ℝ))) ≤
      (q n : ℝ) * (98304 / Real.log 2 * (Real.log (n : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left hSK_log (Nat.cast_nonneg (q n))
  have h3 : c * ((n : ℝ) * Real.log (Real.log (n : ℝ))) ≤ (q n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    have hc_pos : 0 < c := by positivity
    have hmul := mul_le_mul_of_nonneg_left (le_trans h1 h2) hc_pos.le
    have hcancel : c * ((q n : ℝ) * (98304 / Real.log 2 * (Real.log (n : ℝ)) ^ 2)) =
        (q n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      dsimp only [c]; field_simp
    linarith
  linarith

private lemma exists_near_primorial_u2 {K L u₁ top sTop N t₀ : ℕ}
    (hL120 : 120 ≤ L) (hKL : 2 ^ L ≤ K) (hK1 : 1 ≤ K)
    (hu₁_pr : u₁.Prime) (hu₁_lo : 200 * K < u₁)
    (htop_lo : K * L ≤ 30000 * top)
    (hN : N = 8 * (sTop + 200))
    (hsTop : sTop = Nat.sqrt top)
    (hprog : ∀ t ∈ Finset.Ico t₀ (t₀ + N),
      top - baseMod * (N + 2) ≤ baseMod * t + 1 ∧ baseMod * t + 1 ≤ top) :
    ∃ u₂ : ℕ, top - baseMod * (N + 2) ≤ u₂ ∧ u₂ ≤ top ∧
      isGoodD1 {u₁} (2 * Nat.log 2 L + 20) u₂ := by
  classical
  let _ := hK1
  let Bsq : Finset ℕ := (Finset.Ico t₀ (t₀ + N)).filter
    (fun t => ¬ Squarefree (baseMod * t + 1))
  let Bu₁ : Finset ℕ := (Finset.Ico t₀ (t₀ + N)).filter
    (fun t => u₁ ∣ baseMod * t + 1)
  let Bdy : Finset ℕ := (Finset.Ico t₀ (t₀ + N)).filter
    (fun t => ∃ j ∈ Finset.Icc 5 (2 * Nat.log 2 L + 20),
      ((dyadicPrimes (2 ^ j)).filter (fun p => ¬ p ∣ baseMod * t + 1)).card < 2)
  have hBu₁ : (Bu₁.card : ℝ) ≤ (N : ℝ) / 2 + 1 := by
    have hcu : Nat.Coprime u₁ baseMod := hu₁_pr.coprime_iff_not_dvd.mpr fun h =>
      absurd (basePrimes_le u₁ ((prime_dvd_baseMod_iff hu₁_pr).mp h)) (by omega)
    have hc : Bu₁.card ≤ N / 2 + 1 :=
      le_trans (card_filter_dvd_prog (t₀ := t₀) (N := N) hu₁_pr.pos hcu)
        (Nat.add_le_add_right (Nat.div_le_div_left hu₁_pr.two_le (by omega)) 1)
    have h2 : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self N 2
    have hcr : (Bu₁.card : ℝ) ≤ ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hc
    linarith
  have hBsq : (Bsq.card : ℝ) ≤ (N : ℝ) / 16 + (sTop : ℝ) := by
    let Psq : Finset ℕ := (Finset.Icc 17 sTop).filter (fun p => p.Prime ∧ p ≠ 17 ∧ p ≠ 29)
    have hsub : Bsq ⊆ Psq.biUnion
        (fun p => (Finset.Ico t₀ (t₀ + N)).filter (fun t => p ^ 2 ∣ baseMod * t + 1)) := by
      intro t ht
      obtain ⟨htI, hnsq⟩ := Finset.mem_filter.mp ht
      obtain ⟨p, hp, hpp⟩ := exists_prime_sq_dvd_of_not_squarefree hnsq
      rw [sq] at hpp
      have hnb : p ∉ basePrimes := fun hb => by
        have hM := (prime_dvd_baseMod_iff hp).mpr hb
        have h2 := Nat.dvd_sub (dvd_trans (dvd_mul_left p p) hpp) (dvd_mul_of_dvd_left hM t)
        exact hp.not_dvd_one (by simpa using h2)
      have hp17 : 17 ≤ p ∧ p ≠ 17 ∧ p ≠ 29 := by
        refine ⟨?_, fun h => hnb (by simp [basePrimes, h]),
          fun h => hnb (by simp [basePrimes, h])⟩
        by_contra hlt
        have := hp.two_le
        interval_cases p <;> norm_num at hp <;> exact hnb (by simp [basePrimes])
      exact Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp17.1,
          by rw [hsTop]; exact Nat.le_sqrt.mpr
              (le_trans (Nat.le_of_dvd (by omega) hpp) (hprog t htI).2)⟩, hp, hp17.2⟩,
          Finset.mem_filter.mpr ⟨htI, by simpa [sq] using hpp⟩⟩
    have hnat : Bsq.card ≤ ∑ p ∈ Psq, (N / p ^ 2 + 1) :=
      le_trans (Finset.card_le_card hsub)
        (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun p hp => by
          obtain ⟨hpI, hpr, hne17, hne29⟩ := Finset.mem_filter.mp hp
          have hp17 := (Finset.mem_Icc.mp hpI).1
          have hcop : Nat.Coprime p baseMod := hpr.coprime_iff_not_dvd.mpr fun h => by
            have hb := (prime_dvd_baseMod_iff hpr).mp h
            simp only [basePrimes, Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with h | h | h | h | h | h | h | h <;> omega
          exact card_filter_dvd_prog (by positivity) (hcop.pow_left 2)))
    calc (Bsq.card : ℝ) ≤ ∑ p ∈ Psq, (((N / p ^ 2 : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
      _ ≤ ∑ p ∈ Psq, ((N : ℝ) * (1 / ((p : ℝ) ^ 2)) + 1) := Finset.sum_le_sum fun p _ => by
          have : ((N / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((p : ℝ) ^ 2) := by
            by_cases hp0 : p = 0
            · simp [hp0]
            · rw [le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self N (p ^ 2)
          linarith [show (N : ℝ) / ((p : ℝ) ^ 2) = (N : ℝ) * (1 / ((p : ℝ) ^ 2)) by ring]
      _ = (N : ℝ) * (∑ p ∈ Psq, (1 / ((p : ℝ) ^ 2))) + (Psq.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (N : ℝ) * (1 / 16) + (sTop : ℝ) := add_le_add
          (mul_le_mul_of_nonneg_left
            (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by positivity) (sum_inv_sq_tail sTop))
            (Nat.cast_nonneg N))
          (by
            have h1 : Psq.card ≤ (Finset.Icc 17 sTop).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            have h2 : (Finset.Icc 17 sTop).card ≤ sTop := by simp
            exact_mod_cast le_trans h1 h2)
      _ = (N : ℝ) / 16 + (sTop : ℝ) := by ring
  have hBdy : (Bdy.card : ℝ) ≤ (N : ℝ) / 256 + (sTop : ℝ) := by
    let BdyJ : ℕ → Finset ℕ := fun j => (Finset.Ico t₀ (t₀ + N)).filter
      (fun t => ((dyadicPrimes (2 ^ j)).filter (fun p => ¬ p ∣ baseMod * t + 1)).card < 2)
    have hsub : Bdy ⊆ (Finset.Icc 5 (2 * Nat.log 2 L + 20)).biUnion BdyJ := fun t ht => by
      simp only [Bdy, Finset.mem_filter] at ht
      rcases ht with ⟨htI, j, hj, hlt⟩
      exact Finset.mem_biUnion.mpr ⟨j, hj,
        Finset.mem_filter.mpr ⟨htI, by convert hlt using 2⟩⟩
    have hjb : ∀ j ∈ Finset.Icc 5 (2 * Nat.log 2 L + 20),
        (BdyJ j).card ≤ 3 * (N / 4 ^ j) + 3 := by
      intro j hj
      have hj5 : 5 ≤ j := (Finset.mem_Icc.mp hj).1
      obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h12, h23⟩ := exists_three_dyadic_primes hj5
      have hone : ∀ {u v : ℕ}, u ∈ dyadicPrimes (2 ^ j) → v ∈ dyadicPrimes (2 ^ j) →
          ((Finset.Ico t₀ (t₀ + N)).filter (fun t => u * v ∣ baseMod * t + 1)).card ≤
            N / 4 ^ j + 1 := by
        intro u v hu hv
        obtain ⟨⟨hulo, _⟩, hup⟩ := mem_dyadicPrimes.mp hu
        obtain ⟨⟨hvlo, _⟩, hvp⟩ := mem_dyadicPrimes.mp hv
        have h32 : 32 ≤ 2 ^ j :=
          le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) hj5)
        have hcu : Nat.Coprime u baseMod := hup.coprime_iff_not_dvd.mpr fun h =>
          absurd (basePrimes_le u ((prime_dvd_baseMod_iff hup).mp h)) (by omega)
        have hcv : Nat.Coprime v baseMod := hvp.coprime_iff_not_dvd.mpr fun h =>
          absurd (basePrimes_le v ((prime_dvd_baseMod_iff hvp).mp h)) (by omega)
        have h4j : 4 ^ j ≤ u * v := by
          calc 4 ^ j = 2 ^ j * 2 ^ j := by
                rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, two_mul, pow_add]
            _ ≤ u * v := Nat.mul_le_mul hulo.le hvlo.le
        exact le_trans (card_filter_dvd_prog (mul_pos hup.pos hvp.pos) (hcu.mul_left hcv))
          (Nat.add_le_add_right (Nat.div_le_div_left h4j (by positivity)) 1)
      have hpsub : BdyJ j ⊆
          ((Finset.Ico t₀ (t₀ + N)).filter (fun t => p₁ * p₂ ∣ baseMod * t + 1)) ∪
          (((Finset.Ico t₀ (t₀ + N)).filter (fun t => p₁ * p₃ ∣ baseMod * t + 1)) ∪
           ((Finset.Ico t₀ (t₀ + N)).filter (fun t => p₂ * p₃ ∣ baseMod * t + 1))) := by
        intro t ht
        obtain ⟨htI, hlt⟩ := Finset.mem_filter.mp ht
        set m := baseMod * t + 1
        have hpr1 := (mem_dyadicPrimes.mp hp₁).2
        have hpr2 := (mem_dyadicPrimes.mp hp₂).2
        have hpr3 := (mem_dyadicPrimes.mp hp₃).2
        have hmd : ∀ {u v}, u.Prime → v.Prime → u < v → u ∣ m → v ∣ m → u * v ∣ m :=
          fun hu hv huv h1 h2 => (hu.coprime_iff_not_dvd.mpr fun h =>
            huv.ne ((Nat.prime_dvd_prime_iff_eq hu hv).mp h)).mul_dvd_of_dvd_of_dvd h1 h2
        have htwo : (p₁ ∣ m ∧ p₂ ∣ m) ∨ (p₁ ∣ m ∧ p₃ ∣ m) ∨ (p₂ ∣ m ∧ p₃ ∣ m) := by
          by_contra hn
          have h2n : (¬ p₁ ∣ m ∧ ¬ p₂ ∣ m) ∨ (¬ p₁ ∣ m ∧ ¬ p₃ ∣ m) ∨
              (¬ p₂ ∣ m ∧ ¬ p₃ ∣ m) := by
            by_cases d1 : p₁ ∣ m
            · by_cases d2 : p₂ ∣ m
              · exact absurd (Or.inl ⟨d1, d2⟩) hn
              · by_cases d3 : p₃ ∣ m
                · exact absurd (Or.inr (Or.inl ⟨d1, d3⟩)) hn
                · exact Or.inr (Or.inr ⟨d2, d3⟩)
            · by_cases d2 : p₂ ∣ m
              · by_cases d3 : p₃ ∣ m
                · exact absurd (Or.inr (Or.inr ⟨d2, d3⟩)) hn
                · exact Or.inr (Or.inl ⟨d1, d3⟩)
              · exact Or.inl ⟨d1, d2⟩
          have hge2 : 2 ≤ ((dyadicPrimes (2 ^ j)).filter (fun p => ¬ p ∣ m)).card := by
            rcases h2n with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Finset.one_lt_card.mpr ⟨p₁, Finset.mem_filter.mpr ⟨hp₁, ha⟩,
                p₂, Finset.mem_filter.mpr ⟨hp₂, hb⟩, h12.ne⟩
            · exact Finset.one_lt_card.mpr ⟨p₁, Finset.mem_filter.mpr ⟨hp₁, ha⟩,
                p₃, Finset.mem_filter.mpr ⟨hp₃, hb⟩, (lt_trans h12 h23).ne⟩
            · exact Finset.one_lt_card.mpr ⟨p₂, Finset.mem_filter.mpr ⟨hp₂, ha⟩,
                p₃, Finset.mem_filter.mpr ⟨hp₃, hb⟩, h23.ne⟩
          omega
        simp only [Finset.mem_union, Finset.mem_filter]
        rcases htwo with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨htI, hmd hpr1 hpr2 h12 ha hb⟩
        · exact Or.inr (Or.inl ⟨htI, hmd hpr1 hpr3 (lt_trans h12 h23) ha hb⟩)
        · exact Or.inr (Or.inr ⟨htI, hmd hpr2 hpr3 h23 ha hb⟩)
      have c1 := Finset.card_le_card hpsub
      have c2 := Finset.card_union_le
        ((Finset.Ico t₀ (t₀ + N)).filter (fun t => p₁ * p₂ ∣ baseMod * t + 1))
        (((Finset.Ico t₀ (t₀ + N)).filter (fun t => p₁ * p₃ ∣ baseMod * t + 1)) ∪
         ((Finset.Ico t₀ (t₀ + N)).filter (fun t => p₂ * p₃ ∣ baseMod * t + 1)))
      have c3 := Finset.card_union_le
        ((Finset.Ico t₀ (t₀ + N)).filter (fun t => p₁ * p₃ ∣ baseMod * t + 1))
        ((Finset.Ico t₀ (t₀ + N)).filter (fun t => p₂ * p₃ ∣ baseMod * t + 1))
      have b1 := hone hp₁ hp₂; have b2 := hone hp₁ hp₃; have b3 := hone hp₂ hp₃
      omega
    have hnat : Bdy.card ≤ ∑ j ∈ Finset.Icc 5 (2 * Nat.log 2 L + 20), (3 * (N / 4 ^ j) + 3) :=
      le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le
        (Finset.sum_le_sum hjb))
    calc (Bdy.card : ℝ)
        ≤ ∑ j ∈ Finset.Icc 5 (2 * Nat.log 2 L + 20), (3 * ((N / 4 ^ j : ℕ) : ℝ) + 3) := by
          exact_mod_cast hnat
      _ ≤ ∑ j ∈ Finset.Icc 5 (2 * Nat.log 2 L + 20), ((N : ℝ) * (3 / ((4 : ℝ) ^ j)) + 3) :=
          Finset.sum_le_sum fun j _ => by
            have : ((N / 4 ^ j : ℕ) : ℝ) ≤ (N : ℝ) / ((4 : ℝ) ^ j) := by
              simpa using (Nat.cast_div_le (m := N) (n := 4 ^ j) (α := ℝ))
            linarith [show 3 * ((N : ℝ) / ((4 : ℝ) ^ j)) =
              (N : ℝ) * (3 / ((4 : ℝ) ^ j)) by ring]
      _ = (N : ℝ) * (∑ j ∈ Finset.Icc 5 (2 * Nat.log 2 L + 20), (3 / ((4 : ℝ) ^ j))) +
            3 * ((Finset.Icc 5 (2 * Nat.log 2 L + 20)).card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul, mul_comm 3]
      _ ≤ (N : ℝ) * (1 / 256) + (sTop : ℝ) := add_le_add
          (mul_le_mul_of_nonneg_left
            (sum_inv_four_pow (2 * Nat.log 2 L + 20)) (Nat.cast_nonneg N))
          (by
            have hc1 : 3 * (Finset.Icc 5 (2 * Nat.log 2 L + 20)).card ≤
                3 * (2 * Nat.log 2 L + 20) := by simp
            have hc2 : 3 * (2 * Nat.log 2 L + 20) ≤ sTop := by
              have hll : Nat.log 2 L ≤ L := Nat.log_le_self 2 L
              have hLs : 3 * (2 * L + 20) ≤ sTop := by
                rw [hsTop]; refine Nat.le_sqrt.mpr ?_
                have hrec : ∀ n : ℕ, 120 ≤ n → 270000 * (2 * n + 20) ^ 2 ≤ 2 ^ n := by
                  intro n hn
                  induction n, hn using Nat.le_induction with
                  | base => norm_num
                  | succ n hn ih =>
                    rw [pow_succ]
                    have hnn : 120 * n ≤ n * n := Nat.mul_le_mul_right n hn
                    have hst : (2 * (n + 1) + 20) ^ 2 ≤ 2 * (2 * n + 20) ^ 2 := by
                      have e1 : (2 * (n + 1) + 20) ^ 2 =
                          4 * (n * n) + 88 * n + 484 := by ring
                      have e2 : 2 * (2 * n + 20) ^ 2 =
                          8 * (n * n) + 160 * n + 800 := by ring
                      omega
                    calc 270000 * (2 * (n + 1) + 20) ^ 2
                        ≤ 270000 * (2 * (2 * n + 20) ^ 2) := Nat.mul_le_mul_left _ hst
                      _ = (270000 * (2 * n + 20) ^ 2) * 2 := by ring
                      _ ≤ 2 ^ n * 2 := Nat.mul_le_mul_right 2 ih
                have h30 : (3 * (2 * L + 20)) * (3 * (2 * L + 20)) * 30000 ≤ 30000 * top := by
                  calc (3 * (2 * L + 20)) * (3 * (2 * L + 20)) * 30000
                      = 270000 * (2 * L + 20) ^ 2 := by ring
                    _ ≤ 2 ^ L := hrec L (by omega)
                    _ ≤ K := hKL
                    _ ≤ K * L := Nat.le_mul_of_pos_right K (by omega)
                    _ ≤ 30000 * top := htop_lo
                rw [mul_comm _ 30000] at h30
                exact Nat.le_of_mul_le_mul_left h30 (by omega)
              omega
            exact_mod_cast le_trans hc1 hc2)
      _ = (N : ℝ) / 256 + (sTop : ℝ) := by ring
  have hlt_N : Bsq.card + Bu₁.card + Bdy.card < N := by
    have hNr : (N : ℝ) = 8 * ((sTop : ℝ) + 200) := by rw [hN]; push_cast; ring
    have hr' : (Bsq.card : ℝ) + (Bu₁.card : ℝ) + (Bdy.card : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast hr'
  have hne : ((Finset.Ico t₀ (t₀ + N)) \ (Bsq ∪ (Bu₁ ∪ Bdy))).Nonempty := by
    refine Finset.card_pos.mp ?_
    have c1 := Finset.le_card_sdiff (Bsq ∪ (Bu₁ ∪ Bdy)) (Finset.Ico t₀ (t₀ + N))
    have c2 := Finset.card_union_le Bsq (Bu₁ ∪ Bdy)
    have c3 := Finset.card_union_le Bu₁ Bdy
    rw [Nat.card_Ico, add_tsub_cancel_left] at c1
    omega
  obtain ⟨t, ht⟩ := hne
  obtain ⟨htI, hnot⟩ := Finset.mem_sdiff.mp ht
  simp only [Finset.mem_union, Bsq, Bu₁, Bdy, Finset.mem_filter, htI, true_and, not_or,
    not_exists] at hnot
  have hsq_ok : Squarefree (baseMod * t + 1) := of_not_not hnot.1
  refine ⟨baseMod * t + 1, (hprog t htI).1, (hprog t htI).2,
    by simp, hsq_ok, ?_, fun j hj5 hj32 => ?_⟩
  · intro x hx; rw [Finset.mem_singleton.mp hx]; exact hnot.2.1
  · have hj_raw := hnot.2.2 j
    have hj_mem : j ∈ Finset.Icc 5 (2 * Nat.log 2 L + 20) := Finset.mem_Icc.mpr ⟨hj5, hj32⟩
    have hj_ok : 2 ≤ ((dyadicPrimes (2 ^ j)).filter
        (fun p => ¬ p ∣ baseMod * t + 1)).card := by
      by_contra hlt
      exact hj_raw ⟨hj_mem, Nat.lt_of_not_le hlt⟩
    convert hj_ok using 2

/-- Near-primorial `D`-number construction at every large index `K`: for any `r ≥ 1` and
`K ≥ 2 ^ (4000 * r)`, produces a `D`-number `w ≤ P_K` retaining at least `K - ⌊K / (8 r)⌋` prime
factors with `sopf(w) < S_K`. -/
private lemma exists_near_full_primorial_D {r K : ℕ} (hr : 1 ≤ r) (hL_ge : 4000 * r ≤ Nat.log 2 K) :
    ∃ w : ℕ, w ≤ primorialIdx K ∧ D w ∧
      primorialIdx (K - K / (8 * r)) ≤ q w * primeSumIdx K := by
  classical
  set L := Nat.log 2 K
  have hL4000 : 4000 ≤ L := by omega
  have hKpos : 0 < K := by
    exact Nat.pos_of_ne_zero fun hk0 => by simp [hk0, L] at hL4000
  have hKL : 2 ^ L ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hKlt : K < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) K
  have hK1024 : 1024 ≤ K :=
    le_trans (by norm_num : 1024 ≤ 2 ^ 10)
      (le_trans (Nat.pow_le_pow_right (by omega) (by omega : 10 ≤ L)) hKL)
  obtain ⟨u₁, hu₁_pr, hu₁_lo, hu₁_hi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (200 * K) (by omega)
  have hpK_low : K * L ≤ 8 * nthPrime K := nthPrime_lower (by omega)
  have hSK_low : K ^ 2 * L ≤ 64 * primeSumIdx K := primeSumIdx_lower (by omega)
  have hSK_up : primeSumIdx K ≤ 24 * K ^ 2 * L := primeSumIdx_upper (by omega)
  have hu₁_lt_pK : u₁ < nthPrime K := by
    have : 400 * 8 * K < K * L := by nlinarith
    omega
  set top := (primeSumIdx K - 81) / u₁
  have htop_up : top < nthPrime (K - 1) := by
    have hp1 : (K - 1) * Nat.log 2 (K - 1) ≤ 8 * nthPrime (K - 1) := nthPrime_lower (by omega)
    have hlog1 : L - 1 ≤ Nat.log 2 (K - 1) := by
      refine Nat.le_log_of_pow_le (by omega) ?_
      have : 2 * 2 ^ (L - 1) = 2 ^ L := by
        rw [← pow_succ', show L - 1 + 1 = L by omega]
      omega
    have h1 : top * (200 * K) ≤ 24 * K ^ 2 * L :=
      le_trans (Nat.mul_le_mul_left top hu₁_lo.le)
        (le_trans (le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)) hSK_up)
    have h2 : 200 * top ≤ 24 * (K * L) :=
      Nat.le_of_mul_le_mul_right (by linarith : 200 * top * K ≤ 24 * (K * L) * K) (by omega)
    have h3 : 100 * (K * L) ≤ 102 * ((K - 1) * Nat.log 2 (K - 1)) := by
      have ha : 100 * K ≤ 101 * (K - 1) := by omega
      have hb : 101 * L ≤ 102 * Nat.log 2 (K - 1) := by omega
      have hab := Nat.mul_le_mul ha hb
      have : 101 * (100 * (K * L)) ≤ 101 * (102 * ((K - 1) * Nat.log 2 (K - 1))) := by
        calc 101 * (100 * (K * L)) = (100 * K) * (101 * L) := by ring
          _ ≤ (101 * (K - 1)) * (102 * Nat.log 2 (K - 1)) := hab
          _ = 101 * (102 * ((K - 1) * Nat.log 2 (K - 1))) := by ring
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have htop1 : 20000 * top ≤ 24 * (102 * (8 * nthPrime (K - 1))) := by
      calc 20000 * top = 100 * (200 * top) := by ring
        _ ≤ 100 * (24 * (K * L)) := Nat.mul_le_mul_left 100 h2
        _ = 24 * (100 * (K * L)) := by ring
        _ ≤ 24 * (102 * ((K - 1) * Nat.log 2 (K - 1))) := Nat.mul_le_mul_left 24 h3
        _ ≤ 24 * (102 * (8 * nthPrime (K - 1))) :=
            Nat.mul_le_mul_left 24 (Nat.mul_le_mul_left 102 hp1)
    have hpos1 : 0 < nthPrime (K - 1) := nthPrime_pos _
    omega
  have hu₁_lt_pK1 : u₁ < nthPrime (K - 1) := by
    have hp1 : (K - 1) * Nat.log 2 (K - 1) ≤ 8 * nthPrime (K - 1) := nthPrime_lower (by omega)
    have hlog1 : L - 1 ≤ Nat.log 2 (K - 1) := by
      refine Nat.le_log_of_pow_le (by omega) ?_
      have : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ', show L - 1 + 1 = L by omega]
      omega
    have hkl : 8 * (400 * K) < (K - 1) * Nat.log 2 (K - 1) := by
      calc 8 * (400 * K) = 3200 * K := by ring
        _ < 3900 * (K - 1) := by omega
        _ ≤ (K - 1) * (L - 1) := by
            rw [mul_comm 3900]; exact Nat.mul_le_mul_left _ (by omega)
        _ ≤ (K - 1) * Nat.log 2 (K - 1) := Nat.mul_le_mul_left _ hlog1
    omega
  have htop_lo : K * L ≤ 30000 * top := by
    have hd := Nat.div_add_mod (primeSumIdx K - 81) u₁
    have hm := Nat.mod_lt (primeSumIdx K - 81) hu₁_pr.pos
    change u₁ * top + _ = _ at hd
    have h1 : primeSumIdx K ≤ 400 * K * (top + 1) + 81 := by
      have hut : u₁ * top + (primeSumIdx K - 81) % u₁ < u₁ * (top + 1) := by
        rw [mul_add, mul_one]; omega
      have hu4 : u₁ * (top + 1) ≤ 400 * K * (top + 1) :=
        Nat.mul_le_mul_right _ (by omega : u₁ ≤ 400 * K)
      omega
    have h2 : K * L ≤ 64 * 401 * (top + 1) := by
      refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < K)
      calc K * L * K = K ^ 2 * L := by ring
        _ ≤ 64 * primeSumIdx K := hSK_low
        _ ≤ 64 * (400 * K * (top + 1) + 81) := Nat.mul_le_mul_left 64 h1
        _ ≤ 64 * (401 * K * (top + 1)) := Nat.mul_le_mul_left 64 (by
            have h81 : 81 ≤ K * (top + 1) :=
              le_trans (by omega : 81 ≤ K) (Nat.le_mul_of_pos_right K (Nat.succ_pos top))
            have h401 : 400 * K * (top + 1) + K * (top + 1) = 401 * K * (top + 1) := by ring
            omega)
        _ = 64 * 401 * (top + 1) * K := by ring
    have hK30k : 30000 ≤ K :=
      le_trans (by norm_num : 30000 ≤ 2 ^ 15)
        (le_trans (Nat.pow_le_pow_right (by omega) (by omega : 15 ≤ L)) hKL)
    have hKL_big : 30000 * 10 ≤ K * L := Nat.mul_le_mul hK30k (by omega : 10 ≤ L)
    omega
  have hlog_top100 : 100 ≤ Nat.log 2 top := by
    refine Nat.le_log_of_pow_le (by omega) ?_
    have h1 : 2 ^ 100 * 30000 ≤ 2 ^ 120 := by norm_num
    have h2 : 2 ^ 100 * 30000 ≤ 30000 * top :=
      le_trans h1 (le_trans (le_trans (Nat.pow_le_pow_right (by omega) (by omega : 120 ≤ L)) hKL)
        (le_trans (Nat.le_mul_of_pos_right K (by omega)) htop_lo))
    rw [mul_comm] at h2
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  set a := Nat.log 2 top - 1
  have ha60 : 60 ≤ a := by
    have : 100 ≤ Nat.log 2 top := hlog_top100
    omega
  have htop_pos : 0 < top := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlog_top100
  have h2a1_le : 2 ^ (a + 1) ≤ top := by
    rw [show a + 1 = Nat.log 2 top by omega]
    exact Nat.pow_log_le_self 2 htop_pos.ne'
  have htop_lt_4 : top < 4 * 2 ^ a := by
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) top
    have : 2 ^ (Nat.log 2 top + 1) = 4 * 2 ^ a := by
      rw [show Nat.log 2 top + 1 = a + 2 by omega, pow_add]; ring
    omega
  set sTop := Nat.sqrt top
  set N := 8 * (sTop + 200)
  have hMN_lt : baseMod * (N + 2) < top := by
    have htop_big : (32 * baseMod) ^ 2 ≤ top :=
      le_trans (by simp only [baseMod]; norm_num : (32 * baseMod) ^ 2 ≤ 2 ^ 100)
        (le_trans (Nat.pow_le_pow_right (by omega) hlog_top100)
          (Nat.pow_log_le_self 2 (by omega)))
    have hs_ge : 32 * baseMod ≤ sTop := Nat.le_sqrt.mpr (by simpa [sq] using htop_big)
    have hss : sTop * sTop ≤ top := Nat.sqrt_le top
    have h1 : baseMod * (N + 2) < 16 * baseMod * sTop := by simp only [baseMod] at *; omega
    have h2 : 16 * baseMod * sTop ≤ sTop * sTop :=
      Nat.mul_le_mul_right sTop (by simp only [baseMod] at hs_ge ⊢; omega)
    exact lt_of_lt_of_le h1 (le_trans h2 hss)
  set t₀ := top / baseMod - N
  have hprog : ∀ t ∈ Finset.Ico t₀ (t₀ + N),
      top - baseMod * (N + 2) ≤ baseMod * t + 1 ∧ baseMod * t + 1 ≤ top := by
    intro t ht
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ht
    have hd := Nat.div_add_mod top baseMod
    have hm := Nat.mod_lt top (by simp [baseMod] : 0 < baseMod)
    have hN2le : N + 2 ≤ top / baseMod :=
      (Nat.le_div_iff_mul_le (by simp [baseMod])).mpr
        (by rw [mul_comm]; exact hMN_lt.le)
    have htN : t₀ + N = top / baseMod := Nat.sub_add_cancel (le_trans (Nat.le_add_right N 2) hN2le)
    have h1 : baseMod * (t + 1) ≤ baseMod * (top / baseMod) :=
      Nat.mul_le_mul_left _ (by omega)
    have h1' : baseMod * t + baseMod ≤ top :=
      le_trans (by simpa [mul_add] using h1) (Nat.mul_div_le top baseMod)
    have h3 : baseMod * t₀ + baseMod * N = baseMod * (top / baseMod) := by rw [← mul_add, htN]
    have h4 : baseMod * t₀ ≤ baseMod * t := Nat.mul_le_mul_left _ hlo
    have hbm2 : baseMod * (N + 2) = baseMod * N + 2 * baseMod := by ring
    have hbm_pos : 1 ≤ baseMod := by simp [baseMod]
    exact ⟨by omega, by omega⟩
  obtain ⟨u₂, hu₂_lo, hu₂_hi, hu₂_good⟩ :=
    exists_near_primorial_u2 (by omega) hKL hKpos hu₁_pr hu₁_lo htop_lo (N := N) (sTop := sTop)
      rfl rfl hprog
  set M := u₁ * u₂
  have hcop_u : Nat.Coprime u₁ u₂ :=
    hu₁_pr.coprime_iff_not_dvd.mpr (hu₂_good.2.2.1 u₁ (Finset.mem_singleton_self u₁))
  have hMsq : Squarefree M :=
    squarefree_mul_of_coprime hcop_u hu₁_pr.squarefree hu₂_good.2.1
  have hu₂_pos : 0 < u₂ := by omega
  have hM2 : 2 ≤ M := le_trans hu₁_pr.two_le (Nat.le_mul_of_pos_right u₁ hu₂_pos)
  have hM_le : M + 81 ≤ primeSumIdx K := by
    have hu21 : M ≤ primeSumIdx K - 81 := by
      rw [show M = u₂ * u₁ from mul_comm u₁ u₂]
      exact le_trans (Nat.mul_le_mul_right u₁ hu₂_hi) (Nat.div_mul_le_self _ _)
    have h81 : 81 < primeSumIdx K := by
      have : 64 * 82 ≤ K ^ 2 * L := by
        calc 64 * 82 ≤ 1024 * 1024 * 1 := by norm_num
          _ ≤ K * K * L := Nat.mul_le_mul (Nat.mul_le_mul hK1024 hK1024) (by omega)
          _ = K ^ 2 * L := by ring
      omega
    omega
  set Δ := primeSumIdx K - M
  have hsTop_le : sTop ≤ K / 2 ^ 60 := by
    refine Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr ?_)
    have htop_le : top ≤ K * L := by
      have : top * (200 * K) ≤ 24 * K ^ 2 * L :=
        le_trans (Nat.mul_le_mul_left top hu₁_lo.le)
          (le_trans (le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)) hSK_up)
      have h200 : 200 * top ≤ 24 * (K * L) :=
        Nat.le_of_mul_le_mul_right
          (show 200 * top * K ≤ 24 * (K * L) * K by
            calc 200 * top * K = top * (200 * K) := by ring
              _ ≤ 24 * K ^ 2 * L := this
              _ = 24 * (K * L) * K := by ring) hKpos
      omega
    have h284 : 2 ^ 124 * L < K := by
      have hrec : ∀ n : ℕ, 140 ≤ n → 2 ^ 124 * n < 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ n hn ih => rw [pow_succ]; omega
      exact lt_of_lt_of_le (hrec L (by omega)) hKL
    have h1 : 2 ^ 122 * (K * L) < K * K := by
      calc 2 ^ 122 * (K * L) = K * (2 ^ 122 * L) := by ring
        _ < K * K := Nat.mul_lt_mul_of_pos_left (by omega) hKpos
    have h2 : K ≤ 2 ^ 61 * (K / 2 ^ 60 + 1) := by
      have hd := Nat.div_add_mod K (2 ^ 60)
      have hm := Nat.mod_lt K (show 0 < 2 ^ 60 by norm_num)
      omega
    have h3 : K * K ≤ 2 ^ 122 * (K / 2 ^ 60 + 1) ^ 2 := by
      calc K * K ≤ (2 ^ 61 * (K / 2 ^ 60 + 1)) * (2 ^ 61 * (K / 2 ^ 60 + 1)) :=
            Nat.mul_le_mul h2 h2
        _ = 2 ^ 122 * (K / 2 ^ 60 + 1) ^ 2 := by ring
    have hlt82 : 2 ^ 122 * (K * L) < 2 ^ 122 * (K / 2 ^ 60 + 1) ^ 2 := lt_of_lt_of_le h1 h3
    exact lt_of_le_of_lt htop_le (Nat.lt_of_mul_lt_mul_left hlt82)
  have hΔ_up : Δ ≤ K * (K / 2 ^ 10) := by
    have hd := Nat.div_add_mod (primeSumIdx K - 81) u₁
    have hm := Nat.mod_lt (primeSumIdx K - 81) hu₁_pr.pos
    change u₁ * top + _ = _ at hd
    have hsub : u₁ * (top - u₂) ≤ u₁ * (baseMod * (N + 2)) :=
      Nat.mul_le_mul_left u₁ (by omega)
    rw [Nat.mul_sub_left_distrib] at hsub
    have hMN : baseMod * (N + 2) ≤ K / 2 ^ 20 := by
      have hbm : baseMod ≤ 2 ^ 24 := by simp only [baseMod]; norm_num
      have hK80 : 2 ^ 80 ≤ K :=
        le_trans (Nat.pow_le_pow_right (by omega) (by omega : 80 ≤ L)) hKL
      have hN1 : N + 2 ≤ 8 * (K / 2 ^ 60) + 1602 := by dsimp only [N]; omega
      have hq50 : 1602 ≤ 8 * (K / 2 ^ 60) := by
        have h80 : 201 * 2 ^ 60 ≤ 2 ^ 80 := by norm_num
        have h201 : 201 ≤ K / 2 ^ 60 :=
          (Nat.le_div_iff_mul_le (by norm_num)).mpr (le_trans h80 hK80)
        omega
      refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
      calc baseMod * (N + 2) * 2 ^ 20
          ≤ (2 ^ 24 * (16 * (K / 2 ^ 60))) * 2 ^ 20 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hbm (by omega))
        _ = (K / 2 ^ 60) * 2 ^ 48 := by ring
        _ ≤ (K / 2 ^ 60) * 2 ^ 60 := Nat.mul_le_mul_left _ (by norm_num)
        _ ≤ K := Nat.div_mul_le_self K (2 ^ 60)
    have h1 : Δ ≤ 81 + u₁ + u₁ * (K / 2 ^ 20) := by
      have : u₁ * (baseMod * (N + 2)) ≤ u₁ * (K / 2 ^ 20) := Nat.mul_le_mul_left u₁ hMN
      have hM_comm : M = u₁ * u₂ := rfl
      omega
    have hu400 : u₁ ≤ 400 * K := by omega
    have hK40 : 2 ^ 40 ≤ K :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega : 40 ≤ L)) hKL
    calc Δ ≤ 81 + u₁ + u₁ * (K / 2 ^ 20) := h1
      _ ≤ 81 + 400 * K + 400 * K * (K / 2 ^ 20) :=
          Nat.add_le_add (Nat.add_le_add_left hu400 81) (Nat.mul_le_mul_right _ hu400)
      _ = 81 + K * (400 + 400 * (K / 2 ^ 20)) := by ring
      _ ≤ K * 1 + K * (400 + 400 * (K / 2 ^ 20)) := Nat.add_le_add_right (by omega) _
      _ = K * (401 + 400 * (K / 2 ^ 20)) := by ring
      _ ≤ K * (K / 2 ^ 10) := Nat.mul_le_mul_left K (by
          refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
          have h1k : 1 ≤ K / 2 ^ 20 := (Nat.one_le_div_iff (by norm_num)).mpr
            (le_trans (by norm_num : 2 ^ 20 ≤ 2 ^ 40) hK40)
          calc (401 + 400 * (K / 2 ^ 20)) * 2 ^ 10
              ≤ (801 * (K / 2 ^ 20)) * 2 ^ 10 := Nat.mul_le_mul_right _ (by omega)
            _ = (K / 2 ^ 20) * (801 * 2 ^ 10) := by ring
            _ ≤ (K / 2 ^ 20) * 2 ^ 20 := Nat.mul_le_mul_left _ (by norm_num)
            _ ≤ K := Nat.div_mul_le_self K (2 ^ 20))
  have hΔ2_glob : Δ ≤ K * (401 * (baseMod * (N + 4))) := by
    have hd := Nat.div_add_mod (primeSumIdx K - 81) u₁
    have hm := Nat.mod_lt (primeSumIdx K - 81) hu₁_pr.pos
    change u₁ * top + _ = _ at hd
    have hsub2 : u₁ * (top - u₂) ≤ u₁ * (baseMod * (N + 2)) :=
      Nat.mul_le_mul_left u₁ (by omega)
    rw [Nat.mul_sub_left_distrib] at hsub2
    have hbm1 : 1 ≤ baseMod := by simp [baseMod]
    have hΔ_raw : Δ ≤ 81 + u₁ + u₁ * (baseMod * (N + 2)) := by
      have h1u : u₁ * top ≤ u₁ * u₂ + u₁ * (baseMod * (N + 2)) := by
        have hts : u₁ * top - u₁ * u₂ ≤ u₁ * (baseMod * (N + 2)) := hsub2
        omega
      have hM_def : M = u₁ * u₂ := rfl
      omega
    have hu400 : u₁ ≤ 400 * K := by omega
    calc Δ ≤ 81 + 400 * K + 400 * K * (baseMod * (N + 2)) :=
          le_trans hΔ_raw (Nat.add_le_add (Nat.add_le_add_left hu400 81)
            (Nat.mul_le_mul_right _ hu400))
      _ ≤ K + 400 * K + 400 * K * (baseMod * (N + 2)) :=
          Nat.add_le_add_right (Nat.add_le_add_right (by omega : 81 ≤ K) (400 * K)) _
      _ = K * (401 + 400 * (baseMod * (N + 2))) := by ring
      _ ≤ K * (401 * (baseMod * (N + 4))) := Nat.mul_le_mul_left K (by
          calc 401 + 400 * (baseMod * (N + 2))
              ≤ 401 * (baseMod * 2) + 401 * (baseMod * (N + 2)) :=
                Nat.add_le_add (Nat.le_mul_of_pos_right 401 (by omega))
                  (Nat.mul_le_mul_right _ (by omega))
            _ = 401 * (baseMod * (N + 4)) := by ring)
  have hΔ_r : 64 * r * Δ ≤ K * (K / 2) := by
    have h64r : 64 * r ≤ L := by omega
    have hsTop_r : 64 * r * (401 * (baseMod * (N + 4))) ≤ K / 2 := by
      have htop_le : top ≤ K * L := by
        have : top * (200 * K) ≤ 24 * K ^ 2 * L :=
          le_trans (Nat.mul_le_mul_left top hu₁_lo.le)
            (le_trans (le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)) hSK_up)
        have h200 : 200 * top ≤ 24 * (K * L) :=
          Nat.le_of_mul_le_mul_right (by
            calc 200 * top * K = top * (200 * K) := by ring
              _ ≤ 24 * K ^ 2 * L := this
              _ = 24 * (K * L) * K := by ring) hKpos
        omega
      have hs_pow : sTop ≤ 2 ^ (L / 2 + L / 8) := by
        refine Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr ?_)
        have hKL_pow : K * L < 2 ^ (2 * (L / 2 + L / 8)) := by
          have hLpow : L < 2 ^ (L / 8) := by
            have hrec : ∀ n : ℕ, 120 ≤ n → n < 2 ^ (n / 8) := by
              intro n hn
              induction n using Nat.strong_induction_on with
              | h n ih =>
                by_cases hs : n ≤ 127
                · interval_cases n <;> norm_num
                · have hp := ih (n - 8) (by omega) (by omega)
                  rw [show n / 8 = (n - 8) / 8 + 1 by omega, pow_succ]; omega
            exact hrec L (by omega)
          calc K * L < 2 ^ (L + 1) * 2 ^ (L / 8) :=
                Nat.mul_lt_mul_of_lt_of_lt hKlt hLpow
            _ = 2 ^ (L + 1 + L / 8) := (pow_add 2 _ _).symm
            _ ≤ 2 ^ (2 * (L / 2 + L / 8)) := Nat.pow_le_pow_right (by omega) (by omega)
        exact lt_of_le_of_lt htop_le (lt_of_lt_of_le hKL_pow (by
          rw [mul_comm 2, pow_mul]; exact Nat.pow_le_pow_left (Nat.le_succ _) 2))
      have hL_pow : L ≤ 2 ^ (L / 8) := by
        have hrec : ∀ n : ℕ, 120 ≤ n → n ≤ 2 ^ (n / 8) := by
          intro n hn
          induction n using Nat.strong_induction_on with
          | h n ih =>
            by_cases hs : n ≤ 127
            · interval_cases n <;> norm_num
            · have hp := ih (n - 8) (by omega) (by omega)
              rw [show n / 8 = (n - 8) / 8 + 1 by omega, pow_succ]; omega
        exact hrec L (by omega)
      have hconst : 401 * baseMod * 16 ≤ 2 ^ 40 := by simp only [baseMod]; norm_num
      have hN16 : N + 4 ≤ 16 * sTop := by
        have hs200 : 201 ≤ sTop :=
          Nat.le_sqrt.mpr (le_trans (by norm_num : 201 * 201 ≤ 2 ^ 20)
            (le_trans (Nat.pow_le_pow_right (by omega) (by omega : 20 ≤ Nat.log 2 top))
              (Nat.pow_log_le_self 2 htop_pos.ne')))
        dsimp only [N]; omega
      calc 64 * r * (401 * (baseMod * (N + 4)))
          ≤ L * (401 * baseMod * (16 * sTop)) := by
            refine Nat.mul_le_mul h64r ?_
            calc 401 * (baseMod * (N + 4)) = 401 * baseMod * (N + 4) := by ring
              _ ≤ 401 * baseMod * (16 * sTop) := Nat.mul_le_mul_left _ hN16
        _ = (401 * baseMod * 16) * L * sTop := by ring
        _ ≤ 2 ^ 40 * 2 ^ (L / 8) * 2 ^ (L / 2 + L / 8) :=
            Nat.mul_le_mul (Nat.mul_le_mul hconst hL_pow) hs_pow
        _ = 2 ^ (40 + L / 8 + (L / 2 + L / 8)) := by simp only [← pow_add]
        _ ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ K / 2 := by
            have : 4 * 2 ^ (L - 2) = 2 ^ L := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (L - 2) = L by omega]
            omega
    calc 64 * r * Δ ≤ 64 * r * (K * (401 * (baseMod * (N + 4)))) := Nat.mul_le_mul_left _ hΔ2_glob
      _ = K * (64 * r * (401 * (baseMod * (N + 4)))) := by ring
      _ ≤ K * (K / 2) := Nat.mul_le_mul_left K hsTop_r
  let _ := hΔ_up
  let PkSet : Finset ℕ := (Finset.range K).image nthPrime
  have hPk_prime : ∀ p ∈ PkSet, p.Prime := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact nthPrime_prime i
  have hM_sub : M.primeFactors ⊆ PkSet := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hlt : p < nthPrime (K - 1) := by
      rw [hcop_u.primeFactors_mul, hu₁_pr.primeFactors] at hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · rw [Finset.mem_singleton.mp h1]; exact hu₁_lt_pK1
      · exact lt_of_le_of_lt
          (le_trans (Nat.le_of_dvd hu₂_pos (Nat.dvd_of_mem_primeFactors h2)) hu₂_hi) htop_up
    refine Finset.mem_image.mpr ⟨Nat.count Nat.Prime p, Finset.mem_range.mpr ?_, Nat.nth_count hpr⟩
    have : Nat.count Nat.Prime p < K - 1 := by
      by_contra hge
      have hm1 := nthPrime_strictMono.monotone (show K - 1 ≤ Nat.count Nat.Prime p by omega)
      have hm2 : nthPrime (Nat.count Nat.Prime p) = p := Nat.nth_count hpr
      omega
    omega
  have hMcard : M.primeFactors.card ≤ 3 * L := by
    have h2p : 2 ^ M.primeFactors.card ≤ M :=
      le_trans (by calc 2 ^ M.primeFactors.card = ∏ _p ∈ M.primeFactors, 2 := by simp
        _ ≤ rad M := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        (rad_le_of_pos (by omega))
    have h24L : 24 * L < 2 ^ (L - 2) := by
      have hrec : ∀ n : ℕ, 64 ≤ n → 24 * n < 2 ^ (n - 2) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ n hn ih =>
          rw [show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ]; omega
      exact hrec L (by omega)
    have hMlt : M < 2 ^ (3 * L) := by
      calc M < primeSumIdx K := by omega
        _ ≤ K ^ 2 * (24 * L) := by linarith
        _ < (2 ^ (L + 1)) ^ 2 * 2 ^ (L - 2) :=
            Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left hKlt (by omega)) h24L.le (by positivity)
        _ = 2 ^ (3 * L) := by rw [← pow_mul, ← pow_add]; congr 1; omega
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt h2p hMlt))
  -- Peel large primes from High = {p_i : K/2 ≤ i < K} \ M.primeFactors until rem ∈ [7, p_{K-1} + 6]
  let High : Finset ℕ := ((Finset.Ico (K / 2) K).image nthPrime) \ M.primeFactors
  have hHigh_range : ∀ p ∈ High, K / 2 ≤ p ∧ p ≤ nthPrime (K - 1) := by
    intro p hp
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hp).1 with ⟨i, hi, rfl⟩
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
    exact ⟨le_trans hlo (by have := add_two_le_nthPrime i; omega),
      nthPrime_strictMono.monotone (by omega)⟩
  have hpeel : ∀ (U : Finset ℕ) (rem : ℕ),
      (∀ p ∈ U, K / 2 ≤ p ∧ p ≤ nthPrime (K - 1)) →
      nthPrime (K - 1) + 7 ≤ rem → rem ≤ U.card * (K / 2) →
      ∃ V ⊆ U, ∑ p ∈ V, p ≤ rem ∧ 7 ≤ rem - ∑ p ∈ V, p ∧
        rem - ∑ p ∈ V, p ≤ nthPrime (K - 1) + 6 := by
    intro U
    induction U using Finset.cons_induction with
    | empty => intro rem _ h1 h2; simp at h2; omega
    | cons p W hpW ih =>
      intro rem hrng hlo hhi
      obtain ⟨hplo, hphi⟩ := hrng p (Finset.mem_cons_self p W)
      by_cases hdone : rem - p ≤ nthPrime (K - 1) + 6
      · exact ⟨{p}, Finset.singleton_subset_iff.mpr (Finset.mem_cons_self p W),
          by simpa using (show p ≤ rem by omega), by simpa using (show 7 ≤ rem - p by omega),
          by simpa using hdone⟩
      · rw [Finset.card_cons, add_mul, one_mul] at hhi
        obtain ⟨V, hVW, hvle, hv7, hvhi⟩ :=
          ih (rem - p) (fun x hx => hrng x (Finset.mem_cons_of_mem hx)) (by omega) (by omega)
        have hpV : p ∉ V := fun h => hpW (hVW h)
        refine ⟨insert p V, ?_, ?_, ?_, ?_⟩
        · rw [Finset.cons_eq_insert]; exact Finset.insert_subset_insert p hVW
        · rw [Finset.sum_insert hpV]; omega
        · rw [Finset.sum_insert hpV]; omega
        · rw [Finset.sum_insert hpV]; omega
  obtain ⟨V, hVH, hVle, hrem7, hrem_hi⟩ :
      ∃ V ⊆ High, ∑ p ∈ V, p ≤ Δ ∧ 7 ≤ Δ - ∑ p ∈ V, p ∧
        Δ - ∑ p ∈ V, p ≤ nthPrime (K - 1) + 6 := by
    by_cases hs : Δ ≤ nthPrime (K - 1) + 6
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp; omega, by simpa using hs⟩
    · have hHcard : K / 3 ≤ High.card := by
        have c1 := Finset.le_card_sdiff M.primeFactors ((Finset.Ico (K / 2) K).image nthPrime)
        rw [Finset.card_image_of_injOn (fun _ _ _ _ h => nthPrime_strictMono.injective h),
          Nat.card_Ico] at c1
        have h3L : 3 * L < K / 12 := by
          have hrec : ∀ n : ℕ, 64 ≤ n → 36 * n + 36 < 2 ^ n := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ n hn ih => rw [pow_succ]; omega
          have h36 : 36 * L + 36 < K := lt_of_lt_of_le (hrec L (by omega)) hKL
          omega
        calc K / 3 ≤ K - K / 2 - K / 12 := by omega
          _ ≤ K - K / 2 - M.primeFactors.card :=
              Nat.sub_le_sub_left (le_trans hMcard h3L.le) _
          _ ≤ High.card := c1
      have hΔ_H : Δ ≤ High.card * (K / 2) := by
        have h64Δ : 64 * Δ ≤ K * (K / 2) :=
          le_trans (by
            calc 64 * Δ = 64 * 1 * Δ := by ring
              _ ≤ 64 * r * Δ := Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 64 hr)) hΔ_r
        have h1 : 64 * Δ ≤ 64 * ((K / 64 + 1) * (K / 2)) :=
          le_trans h64Δ (by
            calc K * (K / 2) ≤ (64 * (K / 64 + 1)) * (K / 2) :=
                  Nat.mul_le_mul_right _ (by omega)
              _ = 64 * ((K / 64 + 1) * (K / 2)) := by ring)
        exact le_trans (Nat.le_of_mul_le_mul_left h1 (by omega))
          (Nat.mul_le_mul_right _ (by omega : K / 64 + 1 ≤ High.card))
      exact hpeel High Δ hHigh_range (by omega) hΔ_H
  have hVcard : V.card * (K / 2) ≤ Δ := by
    calc V.card * (K / 2) = ∑ _p ∈ V, (K / 2) := by simp
      _ ≤ ∑ p ∈ V, p := Finset.sum_le_sum fun p hp => (hHigh_range p (hVH hp)).1
      _ ≤ Δ := hVle
  have hVcard_small : 16 * r * V.card ≤ K := by
    have : 64 * r * (V.card * (K / 2)) ≤ K * (K / 2) :=
      le_trans (Nat.mul_le_mul_left _ hVcard) hΔ_r
    have hk2 : 0 < K / 2 := by omega
    have h64v : 64 * r * V.card ≤ K :=
      Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using this) hk2
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right r (by omega))) h64v
  -- writes rem = Δ - ∑ p ∈ V, p disjointly from M.primeFactors ∪ V.
  have hVcard_pow : V.card ≤ K / 2 ^ 16 := by
    have htop_le : top ≤ K * L := by
      have : top * (200 * K) ≤ 24 * K ^ 2 * L :=
        le_trans (Nat.mul_le_mul_left top hu₁_lo.le)
          (le_trans (le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)) hSK_up)
      have h200 : 200 * top ≤ 24 * (K * L) :=
        Nat.le_of_mul_le_mul_right
          (show 200 * top * K ≤ 24 * (K * L) * K by
            calc 200 * top * K = top * (200 * K) := by ring
              _ ≤ 24 * K ^ 2 * L := this
              _ = 24 * (K * L) * K := by ring) hKpos
      omega
    have hMN : 401 * (baseMod * (N + 4)) ≤ K / 2 ^ 18 := by
      have : baseMod ≤ 2 ^ 24 := by simp only [baseMod]; norm_num
      have hK80 : 2 ^ 80 ≤ K :=
        le_trans (Nat.pow_le_pow_right (by omega) (by omega : 80 ≤ L)) hKL
      have hN1 : N + 4 ≤ 8 * (K / 2 ^ 60) + 1604 := by dsimp only [N]; omega
      have hq50 : 1604 ≤ 8 * (K / 2 ^ 60) := by
        have h80 : 201 * 2 ^ 60 ≤ 2 ^ 80 := by norm_num
        have h201 : 201 ≤ K / 2 ^ 60 :=
          (Nat.le_div_iff_mul_le (by norm_num)).mpr (le_trans h80 hK80)
        omega
      refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
      calc 401 * (baseMod * (N + 4)) * 2 ^ 18
          ≤ 401 * (2 ^ 24 * (16 * (K / 2 ^ 60))) * 2 ^ 18 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 401
              (Nat.mul_le_mul (by simp only [baseMod]; norm_num) (by omega)))
        _ = (K / 2 ^ 60) * (401 * 2 ^ 24 * 16 * 2 ^ 18) := by ring
        _ ≤ (K / 2 ^ 60) * 2 ^ 60 := Nat.mul_le_mul_left _ (by norm_num)
        _ ≤ K := Nat.div_mul_le_self K (2 ^ 60)
    have hΔ2 : Δ ≤ K * (K / 2 ^ 18) :=
      le_trans hΔ2_glob (Nat.mul_le_mul_left K hMN)
    have h1 : V.card * (K / 2) ≤ K * (K / 2 ^ 18) := le_trans hVcard hΔ2
    have h2 : K ≤ 3 * (K / 2) := by omega
    have h3 : V.card * (K / 2) ≤ 3 * (K / 2 ^ 18) * (K / 2) :=
      le_trans h1 (by
        calc K * (K / 2 ^ 18) ≤ (3 * (K / 2)) * (K / 2 ^ 18) := Nat.mul_le_mul_right _ h2
          _ = 3 * (K / 2 ^ 18) * (K / 2) := by ring)
    have h4 : V.card ≤ 3 * (K / 2 ^ 18) := Nat.le_of_mul_le_mul_right h3 (by omega)
    refine le_trans h4 ((Nat.le_div_iff_mul_le (by norm_num)).mpr ?_)
    calc 3 * (K / 2 ^ 18) * 2 ^ 16 ≤ (K / 2 ^ 18) * 2 ^ 18 := by omega
      _ ≤ K := Nat.div_mul_le_self K (2 ^ 18)
  set rem := Δ - ∑ p ∈ V, p
  have hlogL11 : 11 ≤ Nat.log 2 L := by
    refine Nat.le_log_of_pow_le (by omega) ?_
    exact le_trans (by norm_num : 2 ^ 11 ≤ 4000) hL4000
  set j₀ := 2 * Nat.log 2 L + 20
  have hj₀_ge : 31 ≤ j₀ := by
    have : 11 ≤ Nat.log 2 L := by
      have : 2 ^ 11 ≤ L := by omega
      simpa only [Nat.log_pow (by omega : 1 < 2)] using Nat.log_mono_right (b := 2) this
    omega
  have h2j₀_lt : 2 ^ (j₀ + 1) < K / 2 := by
    have h2l : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
    have hrec : ∀ n : ℕ, 11 ≤ n → 2 * n + 23 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih => rw [pow_succ]; omega
    have h1 : j₀ + 3 ≤ L := by have := hrec (Nat.log 2 L) (by omega); omega
    have h2 : 4 * 2 ^ (j₀ + 1) ≤ 2 ^ L := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let forb : Finset ℕ := M.primeFactors ∪ V
  have hforb_small : ∀ {p : ℕ}, p ≤ 2 ^ (j₀ + 1) → (p ∈ forb ↔ p ∈ u₂.primeFactors) := by
    intro p hp
    have hMpf : M.primeFactors = insert u₁ u₂.primeFactors := by
      rw [hcop_u.primeFactors_mul, hu₁_pr.primeFactors, Finset.singleton_union]
    simp only [forb, hMpf, Finset.mem_union, Finset.mem_insert]
    refine ⟨fun h => ?_, fun h => Or.inl (Or.inr h)⟩
    rcases h with (rfl | hu₂p) | hVp
    · omega
    · exact hu₂p
    · exact absurd (hHigh_range p (hVH hVp)).1 (by omega)
  have hbase_f : Disjoint basePrimes forb := by
    rw [Finset.disjoint_left]
    intro p hpb hpf
    have hple : p ≤ 2 ^ (j₀ + 1) :=
      le_trans (basePrimes_le p hpb)
        (le_trans (by norm_num : 29 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega)))
    have hu₂p := (hforb_small hple).mp hpf
    have hg1 : u₂.gcd baseMod = 1 := hu₂_good.1
    exact (basePrimes_prime p hpb).not_dvd_one
      (hg1 ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hu₂p)
        ((prime_dvd_baseMod_iff (basePrimes_prime p hpb)).mpr hpb))
  have hdyad_f : ∀ j, 5 ≤ j → j ≤ j₀ →
      2 ≤ ((dyadicPrimes (2 ^ j)).filter (· ∉ forb)).card := by
    intro j hj5 hjj
    have heq : (dyadicPrimes (2 ^ j)).filter (· ∉ forb) =
        (dyadicPrimes (2 ^ j)).filter (fun p => ¬ p ∣ u₂) := by
      refine Finset.filter_congr fun p hp => ?_
      obtain ⟨⟨_, hhi⟩, hpr⟩ := mem_dyadicPrimes.mp hp
      have hple : p ≤ 2 ^ (j₀ + 1) := by
        have h2j : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
        exact le_trans (h2j ▸ hhi) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hforb_small hple, Nat.mem_primeFactors]
      simp [hpr, show u₂ ≠ 0 by omega]
    rw [heq]; exact hu₂_good.2.2.2 j hj5 hjj
  set jMax := 2 * Nat.log 2 L + 20
  have h2jm_lt : 2 ^ (jMax + 1) < K / 2 := by
    have h2l : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
    have hrec : ∀ n : ℕ, 11 ≤ n → 2 * 2 * n + 23 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih => rw [pow_succ]; omega
    have h1 : jMax + 3 ≤ L := by have := hrec (Nat.log 2 L) (by omega); omega
    have h2 : 4 * 2 ^ (jMax + 1) ≤ 2 ^ L := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hbig_j : ∀ j, j₀ ≤ j → j ≤ jMax →
      6 ≤ ((dyadicPrimes (2 ^ j)).filter (· ∉ forb)).card := by
    intro j hjj₀ hjjm
    have h16384 : 16384 ≤ 2 ^ j :=
      le_trans (by norm_num : 16384 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by omega) (by omega))
    have hd := dyadicPrimes_card_ge_div h16384
    rw [Nat.log_pow (by omega)] at hd
    have hno_V : (dyadicPrimes (2 ^ j)).filter (· ∉ forb) =
        (dyadicPrimes (2 ^ j)).filter (· ∉ M.primeFactors) := by
      refine Finset.filter_congr fun p hp => ?_
      have hhi := (mem_dyadicPrimes.mp hp).1.2
      have hlt : p < K / 2 := by
        have h1 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
        have h2 : 2 ^ (j + 1) ≤ 2 ^ (jMax + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp only [forb, Finset.mem_union, not_or, and_iff_left_iff_imp]
      exact fun _ hVp => absurd (hHigh_range p (hVH hVp)).1 (by omega)
    rw [hno_V]
    have hLlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by omega) L
    have h1 : 3 * L + 6 ≤ 2 ^ (Nat.log 2 L + 3) := by
      rw [show Nat.log 2 L + 3 = 2 + (Nat.log 2 L + 1) by ring, pow_add]; norm_num; omega
    have h2 : 4 * j ≤ 2 ^ (j - (Nat.log 2 L + 3)) := by
      set t := Nat.log 2 L
      have ht11 : 11 ≤ t := by omega
      by_cases ht20 : t ≤ 20
      · calc 4 * j ≤ 4 * (2 * 20 + 20) := by omega
          _ ≤ 2 ^ 17 := by norm_num
          _ ≤ 2 ^ (j - (t + 3)) := Nat.pow_le_pow_right (by omega) (by omega)
      · have hrec2 : ∀ n : ℕ, 20 ≤ n → 4 * (2 * n + 20) ≤ 2 ^ (17 + (n - 20)) := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ n hn ih =>
            rw [show 17 + (n + 1 - 20) = (17 + (n - 20)) + 1 by omega, pow_succ]; omega
        -- At j = j₀ = t + 20, j - (t+3) = 17, so use t + 20 + (t - 20): need j = j₀ only if 4*j₀ ≤
        -- 2^17.
        -- Better: define j₀ := Nat.log 2 L + Nat.log 2 (Nat.log 2 L) + 20? Even simpler: jMax = j₀.
        exact le_trans (by omega : 4 * j ≤ 4 * (2 * t + 20))
          (le_trans (hrec2 t (by omega)) (Nat.pow_le_pow_right (by omega) (by omega)))
    have hge : 3 * L + 6 ≤ (dyadicPrimes (2 ^ j)).card :=
      le_trans ((Nat.le_div_iff_mul_le (by omega)).mpr (calc
        (3 * L + 6) * (4 * j) ≤ 2 ^ (Nat.log 2 L + 3) * 2 ^ (j - (Nat.log 2 L + 3)) :=
          Nat.mul_le_mul h1 h2
        _ = 2 ^ j := by
          rw [← pow_add, show Nat.log 2 L + 3 + (j - (Nat.log 2 L + 3)) = j by omega])) hd
    have hsp := Finset.card_filter_add_card_filter_not (s := dyadicPrimes (2 ^ j))
      (· ∉ M.primeFactors)
    have hbd : ((dyadicPrimes (2 ^ j)).filter (fun p => ¬ p ∉ M.primeFactors)).card ≤
        M.primeFactors.card := Finset.card_le_card fun p hp => by
      have := (Finset.mem_filter.mp hp).2; simpa using this
    omega
  have hdyad_all : ∀ j, 5 ≤ j → j ≤ jMax →
      2 ≤ ((dyadicPrimes (2 ^ j)).filter (· ∉ forb)).card := fun j hj5 hjj =>
    if h : j ≤ j₀ then hdyad_f j hj5 h
    else le_trans (by omega) (hbig_j j (by omega) hjj)
  set B₀ := 4 * 2 ^ (jMax + 1)
  set kSteps := 2 * L + 2
  have hrem_pow : rem < 2 ^ kSteps * B₀ := by
    have hp1 : nthPrime (K - 1) ≤ 24 * K * L :=
      le_trans (nthPrime_strictMono.monotone (by omega : K - 1 ≤ K))
        (nthPrime_upper (by omega))
    have h24L : 24 * L + 6 < K := by
      have hrec : ∀ n : ℕ, 64 ≤ n → 24 * n + 6 < 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ n hn ih => rw [pow_succ]; omega
      exact lt_of_lt_of_le (hrec L (by omega)) hKL
    have hK2 : K ^ 2 < 2 ^ kSteps := by
      calc K ^ 2 < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hKlt (by omega)
        _ = 2 ^ kSteps := by rw [← pow_mul]; congr 1; omega
    have hB1 : 1 ≤ B₀ := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
    calc rem ≤ nthPrime (K - 1) + 6 := hrem_hi
      _ ≤ 24 * K * L + 6 := by omega
      _ < K * K := by
          calc 24 * K * L + 6 < 24 * K * L + K := Nat.add_lt_add_left (by omega) _
            _ = K * (24 * L + 1) := by ring
            _ < K * K := Nat.mul_lt_mul_of_pos_left (by omega) hKpos
      _ = K ^ 2 := (sq K).symm
      _ < 2 ^ kSteps := hK2
      _ ≤ 2 ^ kSteps * B₀ := Nat.le_mul_of_pos_right _ hB1
  have hstep : ∀ (u : ℕ) (acc : Finset ℕ), B₀ < u → u ≤ rem → acc.card ≤ 3 * kSteps →
      ∃ p ∈ dyadicPrimes (u / 4), p ∉ forb ∧ p ∉ acc := by
    intro u acc huB _ hacc
    set x := u / 4
    have hx_ge : 2 ^ (jMax + 1) ≤ x := by omega
    have hx16384 : 16384 ≤ x :=
      le_trans (by norm_num : 16384 ≤ 2 ^ 14)
        (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hx_ge)
    set d := Nat.log 2 x
    have hd_ge : jMax + 1 ≤ d := by
      simpa only [Nat.log_pow (by omega : 1 < 2)] using Nat.log_mono_right (b := 2) hx_ge
    have hxd : 2 ^ d ≤ x := Nat.pow_log_le_self 2 (by omega)
    have hDc : x / (4 * d) ≤ (dyadicPrimes x).card := dyadicPrimes_card_ge_div hx16384
    have hp1 : M.primeFactors.card + acc.card < x / (8 * d) := by
      have hma : M.primeFactors.card + acc.card + 1 ≤ 10 * L + 1 := by omega
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
      refine le_trans (Nat.mul_le_mul_right _ hma) ?_
      have h1 : (10 * L + 1) * (8 * d) ≤ 160 * L * d := by
        calc (10 * L + 1) * (8 * d) ≤ (20 * L) * (8 * d) := Nat.mul_le_mul_right _ (by omega)
          _ = 160 * L * d := by ring
      have h2 : 160 * L ≤ 2 ^ (d / 2) := by
        have hLlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by omega) L
        calc 160 * L ≤ 2 ^ 8 * 2 ^ (Nat.log 2 L + 1) :=
              Nat.mul_le_mul (by norm_num) hLlt.le
          _ = 2 ^ (Nat.log 2 L + 9) := by rw [← pow_add]; ring_nf
          _ ≤ 2 ^ (d / 2) := Nat.pow_le_pow_right (by omega) (by dsimp [jMax] at hd_ge; omega)
      exact le_trans h1 (lt_of_lt_of_le (log2_div_self_step (by omega) h2) hxd).le
    have hp2 : ((dyadicPrimes x).filter (· ∈ V)).card ≤ x / (8 * d) := by
      by_cases hxK : 2 * x < K / 2
      · have hemp : (dyadicPrimes x).filter (· ∈ V) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hp hpV
          have := (mem_dyadicPrimes.mp hp).1.2
          have := (hHigh_range p (hVH hpV)).1
          omega
        simp [hemp]
      · refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
        have hvc : ((dyadicPrimes x).filter (· ∈ V)).card ≤ V.card :=
          Finset.card_le_card fun _ hp => (Finset.mem_filter.mp hp).2
        have hx4 : K ≤ 5 * x := by omega
        have hd_le : d ≤ 2 * L + 2 := by
          have : x < 2 ^ (2 * L + 3) := by
            have : x < 2 ^ kSteps := by
              have hrem_lt : rem < K ^ 2 := by
                have hp1' : nthPrime (K - 1) ≤ 24 * K * L :=
                  le_trans (nthPrime_strictMono.monotone (by omega : K - 1 ≤ K))
                    (nthPrime_upper (by omega))
                have h24L : 24 * L + 6 < K := by
                  have hrec : ∀ n : ℕ, 64 ≤ n → 24 * n + 6 < 2 ^ n := by
                    intro n hn
                    induction n, hn using Nat.le_induction with
                    | base => norm_num
                    | succ n hn ih => rw [pow_succ]; omega
                  exact lt_of_lt_of_le (hrec L (by omega)) hKL
                calc rem ≤ 24 * K * L + 6 := by omega
                  _ < 24 * K * L + K := Nat.add_lt_add_left (by omega) _
                  _ = K * (24 * L + 1) := by ring
                  _ < K * K := Nat.mul_lt_mul_of_pos_left (by omega) hKpos
                  _ = K ^ 2 := (sq K).symm
              have hK2 : K ^ 2 < 2 ^ kSteps := by
                calc K ^ 2 < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hKlt (by omega)
                  _ = 2 ^ kSteps := by rw [← pow_mul]; congr 1; omega
              exact lt_of_le_of_lt (by omega : x ≤ rem) (lt_trans hrem_lt hK2)
            exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
          have := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr this; omega
        -- Use V.card ≤ K / 2 ^ 16; if d ≤ 2 ^ 10 then V.card * 8 * d ≤ x; in fact V.card ≤ K / (32
        have hV_L : V.card * (80 * L) ≤ K := by
          have hs_L : 80 * L * (401 * (baseMod * (N + 4))) ≤ K / 2 := by
            have htop_le : top ≤ K * L := by
              have ht0 : top * (200 * K) ≤ 24 * K ^ 2 * L :=
                le_trans (Nat.mul_le_mul_left top hu₁_lo.le)
                  (le_trans (le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)) hSK_up)
              have h200 : 200 * top ≤ 24 * (K * L) :=
                Nat.le_of_mul_le_mul_right (by
                  calc 200 * top * K = top * (200 * K) := by ring
                    _ ≤ 24 * K ^ 2 * L := ht0
                    _ = 24 * (K * L) * K := by ring) hKpos
              omega
            have hLpow : L < 2 ^ (L / 8) := by
              have hrec : ∀ m : ℕ, 15 ≤ m → 8 * m + 8 < 2 ^ m := by
                intro m hm
                induction m, hm using Nat.le_induction with
                | base => norm_num
                | succ m hm ih => rw [pow_succ]; omega
              exact lt_trans (by omega : L < 8 * (L / 8) + 8) (hrec (L / 8) (by omega))
            have hs_pow : sTop ≤ 2 ^ (L / 2 + L / 8) := by
              refine Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr ?_)
              have hKL_pow : K * L < 2 ^ (2 * (L / 2 + L / 8)) :=
                lt_of_lt_of_le (by rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hKlt hLpow)
                  (Nat.pow_le_pow_right (by omega)
                    (by omega : L + 1 + L / 8 ≤ 2 * (L / 2 + L / 8)))
              exact lt_of_le_of_lt htop_le (lt_of_lt_of_le hKL_pow
                (by rw [mul_comm 2, pow_mul]; exact Nat.pow_le_pow_left (Nat.le_succ _) 2))
            have hN16 : N + 4 ≤ 16 * sTop := by
              have hs201 : 201 ≤ sTop :=
                Nat.le_sqrt.mpr (le_trans (by norm_num : 201 * 201 ≤ 2 ^ 20)
                  (le_trans (Nat.pow_le_pow_right (by omega) (by omega : 20 ≤ Nat.log 2 top))
                    (Nat.pow_log_le_self 2 htop_pos.ne')))
              dsimp only [N]; omega
            calc 80 * L * (401 * (baseMod * (N + 4)))
                = 80 * L * (401 * baseMod * (N + 4)) := by ring
              _ ≤ 80 * L * (401 * baseMod * (16 * sTop)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hN16)
              _ = (80 * 401 * baseMod * 16) * L * sTop := by ring
              _ ≤ 2 ^ 44 * 2 ^ (L / 8) * 2 ^ (L / 2 + L / 8) :=
                  Nat.mul_le_mul (Nat.mul_le_mul (by simp [baseMod]) hLpow.le) hs_pow
              _ = 2 ^ (44 + L / 8 + (L / 2 + L / 8)) := by simp only [← pow_add]
              _ ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by omega) (by omega)
              _ ≤ K / 2 := by
                  have : 4 * 2 ^ (L - 2) = 2 ^ L := by
                    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (L - 2) = L by omega]
                  omega
          have hmul : V.card * (80 * L) * (K / 2) ≤ K * (K / 2) := by
            calc V.card * (80 * L) * (K / 2) = 80 * L * (V.card * (K / 2)) := by ring
              _ ≤ 80 * L * (K * (401 * (baseMod * (N + 4)))) :=
                  Nat.mul_le_mul_left _ (le_trans hVcard hΔ2_glob)
              _ = K * (80 * L * (401 * (baseMod * (N + 4)))) := by ring
              _ ≤ K * (K / 2) := Nat.mul_le_mul_left K hs_L
          exact Nat.le_of_mul_le_mul_right hmul (by omega)
        have h8d : 4 * (8 * d) ≤ 80 * L := by omega
        have hvc : ((dyadicPrimes x).filter (· ∈ V)).card ≤ V.card :=
          Finset.card_le_card fun _ hr => (Finset.mem_filter.mp hr).2
        have h4x : 4 * (V.card * (8 * d)) ≤ 4 * x + 3 := by
          calc 4 * (V.card * (8 * d)) = V.card * (4 * (8 * d)) := by ring
            _ ≤ V.card * (80 * L) := Nat.mul_le_mul_left _ h8d
            _ ≤ K := hV_L
            _ ≤ 4 * x + 3 := by omega
        calc ((dyadicPrimes x).filter (· ∈ V)).card * (8 * d)
            ≤ V.card * (8 * d) := Nat.mul_le_mul_right _ hvc
          _ ≤ x := by omega
    let bad : Finset ℕ := (dyadicPrimes x).filter (fun p => p ∈ forb ∨ p ∈ acc)
    have hbad_lt : bad.card < (dyadicPrimes x).card := by
      have hsub : bad ⊆ (M.primeFactors ∪ acc) ∪ (dyadicPrimes x).filter (· ∈ V) := by
        intro p hp
        obtain ⟨hpD, hc⟩ := Finset.mem_filter.mp hp
        simp only [forb, Finset.mem_union, Finset.mem_filter] at hc ⊢
        rcases hc with (hM | hV) | hA
        · exact Or.inl (Or.inl hM)
        · exact Or.inr ⟨hpD, hV⟩
        · exact Or.inl (Or.inr hA)
      have c1 := Finset.card_le_card hsub
      have c2 := Finset.card_union_le (M.primeFactors ∪ acc) ((dyadicPrimes x).filter (· ∈ V))
      have c3 := Finset.card_union_le M.primeFactors acc
      have h2div : 2 * (x / (8 * d)) ≤ x / (4 * d) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by
          calc 2 * (x / (8 * d)) * (4 * d) = x / (8 * d) * (8 * d) := by ring
            _ ≤ x := Nat.div_mul_le_self x (8 * d))
      omega
    have hgpos : 0 < ((dyadicPrimes x).filter (fun p => ¬ (p ∈ forb ∨ p ∈ acc))).card := by
      have h := Finset.card_filter_add_card_filter_not (s := dyadicPrimes x)
        (fun p => p ∈ forb ∨ p ∈ acc)
      change bad.card + _ = _ at h; omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hgpos
    obtain ⟨hpD, hpn⟩ := Finset.mem_filter.mp hp
    push Not at hpn
    exact ⟨p, hpD, hpn⟩
  have hB14 : 14 ≤ B₀ := by
    have : 2 ^ 5 ≤ 2 ^ (jMax + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
  obtain ⟨Gr, rem₂, hGr, hGrcard, hrem₂7, hrem₂B, hremeq⟩ :=
    greedy_richert_reduce hB14 kSteps rem forb hrem7 hrem_pow hstep
  obtain ⟨Fr, hFr, hFrcard, hFrsum⟩ :=
    dyadic_richert_cover (by omega : 5 ≤ jMax) hbase_f hdyad_all (hbig_j jMax (by omega) le_rfl)
      rem₂ hrem₂7 hrem₂B
  let _ := hVcard_pow
  have hFG_disj : Disjoint Fr Gr := by
    rw [Finset.disjoint_left]
    intro p hpF hpG
    have := (hFr p hpF).2.1; have := (hGr p hpG).2.1
    have : B₀ / 4 = 2 ^ (jMax + 1) := by dsimp [B₀]; omega
    omega
  have hFG_V : Disjoint (Fr ∪ Gr) V := by
    rw [Finset.disjoint_left]
    intro p hp hpV
    have hfv : p ∈ forb := Finset.mem_union_right _ hpV
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact (hFr p h1).2.2 hfv
    · exact (hGr p h2).2.2.2 hfv
  have hFG_M : Disjoint (Fr ∪ Gr) M.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp hpM
    have hfm : p ∈ forb := Finset.mem_union_left _ hpM
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact (hFr p h1).2.2 hfm
    · exact (hGr p h2).2.2.2 hfm
  let T : Finset ℕ := (Fr ∪ Gr) ∪ V
  have hT_Pk : T ⊆ PkSet := by
    intro p hp
    rcases Finset.mem_union.mp hp with hFG | hVp
    · have hpr_lt : p.Prime ∧ p < nthPrime (K - 1) := by
        rcases Finset.mem_union.mp hFG with h1 | h2
        · obtain ⟨hpr, hle, _⟩ := hFr p h1
          have := add_two_le_nthPrime (K - 1)
          exact ⟨hpr, by omega⟩
        · obtain ⟨hpr, _, hhi, _⟩ := hGr p h2
          have := add_two_le_nthPrime (K - 1)
          exact ⟨hpr, by omega⟩
      refine Finset.mem_image.mpr
        ⟨Nat.count Nat.Prime p, Finset.mem_range.mpr ?_, Nat.nth_count hpr_lt.1⟩
      have : Nat.count Nat.Prime p < K - 1 := by
        by_contra hge
        have hle' := nthPrime_strictMono.monotone (Nat.le_of_not_lt hge)
        rw [show nthPrime (Nat.count Nat.Prime p) = p from Nat.nth_count hpr_lt.1] at hle'
        exact not_lt_of_ge hle' hpr_lt.2
      omega
    · rcases Finset.mem_image.mp (Finset.mem_sdiff.mp (hVH hVp)).1 with ⟨i, hi, rfl⟩
      exact Finset.mem_image_of_mem nthPrime (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
  let Wset : Finset ℕ := PkSet \ T
  have hM_W : M.primeFactors ⊆ Wset := by
    intro p hp
    refine Finset.mem_sdiff.mpr ⟨hM_sub hp, fun hT => ?_⟩
    rcases Finset.mem_union.mp hT with hFG | hVp
    · exact Finset.disjoint_left.mp hFG_M hFG hp
    · exact (Finset.mem_sdiff.mp (hVH hVp)).2 hp
  have hW_sum : ∑ p ∈ Wset, p = M := by
    have hadd := Finset.sum_sdiff hT_Pk (f := id)
    change (∑ p ∈ Wset, p) + ∑ p ∈ T, p = ∑ p ∈ PkSet, p at hadd
    have hPks : ∑ p ∈ PkSet, p = primeSumIdx K :=
      Finset.sum_image (f := id) fun _ _ _ _ h => nthPrime_strictMono.injective h
    rw [hPks, Finset.sum_union hFG_V, Finset.sum_union hFG_disj, hFrsum,
      ← hremeq, Nat.sub_add_cancel hVle] at hadd
    have hMleS : M ≤ primeSumIdx K := le_trans (Nat.le_add_right M 81) hM_le
    exact Nat.add_right_cancel (hadd.trans (by rw [add_comm M, Nat.sub_add_cancel hMleS]))
  have hW_dvd : (∑ p ∈ Wset, p) ∣ ∏ p ∈ Wset, p := by
    rw [hW_sum, ← rad_eq_of_squarefree hMsq (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hM2))]
    exact Finset.prod_dvd_prod_of_subset M.primeFactors Wset id hM_W
  obtain ⟨p₀, hp₀⟩ := primeFactors_nonempty_of_two_le hM2
  obtain ⟨hDw, hqw⟩ := D_of_finset_primes ⟨p₀, hM_W hp₀⟩
    (fun p hp => hPk_prime p (Finset.sdiff_subset hp)) hW_dvd
  refine ⟨∏ p ∈ Wset, p, ?_, hDw, ?_⟩
  · calc ∏ p ∈ Wset, p ≤ ∏ p ∈ PkSet, p :=
          Finset.prod_le_prod_of_subset_of_one_le' Finset.sdiff_subset
            fun p hp _ => (hPk_prime p hp).pos
      _ = primorialIdx K :=
          Finset.prod_image (f := id) fun _ _ _ _ h => nthPrime_strictMono.injective h
  · have hqmul : q (∏ p ∈ Wset, p) * M = ∏ p ∈ Wset, p := by
      rw [hqw, hW_sum]; rw [hW_sum] at hW_dvd; exact Nat.div_mul_cancel hW_dvd
    have hTcard : T.card ≤ K / (8 * r) := by
      have c1 := Finset.card_union_le (Fr ∪ Gr) V
      have c2 := Finset.card_union_le Fr Gr
      have hFGc : Fr.card + Gr.card ≤ 10 * L := by
        have hll : 2 * Nat.log 2 L ≤ L := by
          have hrec : ∀ m : ℕ, 11 ≤ m → 2 * m ≤ 2 ^ m := by
            intro m hm; induction m, hm using Nat.le_induction with
            | base => norm_num
            | succ m hm ih => rw [pow_succ]; omega
          exact le_trans (hrec (Nat.log 2 L) hlogL11)
            (Nat.pow_log_le_self 2 (Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hL4000)))
        have hf1 : Fr.card ≤ 14 + 2 * (2 * Nat.log 2 L + 20) := hFrcard
        have hg1 : Gr.card ≤ 3 * (2 * (L + 1)) := hGrcard
        have h4 : 4000 ≤ L := hL4000
        clear * - hll h4 hf1 hg1; omega
      have h10L : 16 * r * (10 * L) ≤ K := by
        have h1 : 16 * r ≤ L := by omega
        have hrec : ∀ n : ℕ, 120 ≤ n → 10 * n ^ 2 + 16 ≤ 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ n hn ih =>
            rw [pow_succ]
            have hnn : 120 * n ≤ n * n := Nat.mul_le_mul_right n hn
            have hst : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by
              have e1 : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
              have e2 : 2 * n ^ 2 = 2 * (n * n) := by ring
              omega
            calc 10 * (n + 1) ^ 2 + 16 ≤ 10 * (2 * n ^ 2) + 32 :=
                  Nat.add_le_add (Nat.mul_le_mul_left 10 hst) (by omega)
              _ = (10 * n ^ 2 + 16) * 2 := by ring
              _ ≤ 2 ^ n * 2 := Nat.mul_le_mul_right 2 ih
        have h10sq : 16 * r * (10 * L) ≤ 10 * L ^ 2 := by
          calc 16 * r * (10 * L) = (16 * r) * (10 * L) := rfl
            _ ≤ L * (10 * L) := Nat.mul_le_mul_right _ h1
            _ = 10 * L ^ 2 := by ring
        exact le_trans h10sq (le_trans (by have := hrec L (by omega); omega) hKL)
      refine (Nat.le_div_iff_mul_le (Nat.mul_pos (by norm_num) hr)).mpr ?_
      have hTc : T.card ≤ V.card + 10 * L := by
        simpa only [add_comm _ V.card] using
          le_trans c1 (Nat.add_le_add_right (le_trans c2 hFGc) V.card)
      calc T.card * (8 * r)
          ≤ (V.card + 10 * L) * (8 * r) := Nat.mul_le_mul_right _ hTc
        _ = 8 * r * V.card + 8 * r * (10 * L) := by ring
        _ ≤ K := by
            have h2k : 2 * (8 * r * V.card + 8 * r * (10 * L)) ≤ 2 * K := by
              calc 2 * (8 * r * V.card + 8 * r * (10 * L))
                  = 16 * r * V.card + 16 * r * (10 * L) := by ring
                _ ≤ K + K := Nat.add_le_add hVcard_small h10L
                _ = 2 * K := (two_mul K).symm
            exact Nat.le_of_mul_le_mul_left h2k Nat.zero_lt_two
    have hWge : primorialIdx (K - K / (8 * r)) ≤ ∏ p ∈ Wset, p := by
      refine primorialIdx_le_prod_primes (fun p hp => hPk_prime p (Finset.sdiff_subset hp)) ?_
      rw [Finset.card_sdiff_of_subset hT_Pk,
        Finset.card_image_of_injOn (fun _ _ _ _ h => nthPrime_strictMono.injective h),
        Finset.card_range]
      exact Nat.sub_le_sub_left hTcard K
    calc primorialIdx (K - K / (8 * r)) ≤ ∏ p ∈ Wset, p := hWge
      _ = q (∏ p ∈ Wset, p) * M := hqmul.symm
      _ ≤ q (∏ p ∈ Wset, p) * primeSumIdx K :=
          Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right M 81) hM_le)

/-- The number of distinct prime factors `ω(a(k))` of the `k`-th term of OEIS A380487 tends to
infinity as `k → ∞`. -/
theorem omega_tendsto_atTop :
    Filter.Tendsto (fun k : ℕ => (a k).primeFactors.card) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro r
  set r₁ := max r 1
  have hr₁ : 1 ≤ r₁ := le_max_right r 1
  have hexK₁ : ∃ K₁ : ℕ, 4000 * r₁ ≤ Nat.log 2 K₁ :=
    ⟨2 ^ (4000 * r₁), by rw [Nat.log_pow (by omega)]⟩
  obtain ⟨K₁, hK₁_log⟩ := hexK₁
  refine ⟨primorialIdx K₁ + 2, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hSk : S (a k) := by simpa only [a] using Nat.nth_mem_of_infinite infinite_S (k - 1)
  have hak_gt : primorialIdx K₁ < a k := by
    have hge : k - 1 ≤ a k := by
      dsimp only [a]
      generalize k - 1 = t
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih =>
        exact Nat.succ_le_of_lt
          (lt_of_le_of_lt ih (Nat.nth_strictMono infinite_S (Nat.lt_succ_self t)))
    omega
  have hex : ∃ j, a k ≤ primorialIdx j :=
    ⟨a k, le_trans Nat.lt_two_pow_self.le (two_pow_le_primorialIdx (a k))⟩
  set j := Nat.find hex
  have hj_le : a k ≤ primorialIdx j := Nat.find_spec hex
  have hj_gt : K₁ < j := by
    by_contra hle
    exact absurd (le_trans hj_le (primorialIdx_mono (by omega))) (not_le.mpr hak_gt)
  set K := j - 1
  have hK_ge : K₁ ≤ K := by omega
  have hK_lt : primorialIdx K < a k := by
    by_contra hge
    exact Nat.find_min hex (by omega : K < j) (by omega)
  have hK_hi : a k ≤ primorialIdx (K + 1) := by simpa only [show K + 1 = j by omega] using hj_le
  have hK_log : 4000 * r₁ ≤ Nat.log 2 K := le_trans hK₁_log (Nat.log_mono_right hK_ge)
  obtain ⟨w, hw_le, hDw, hw_q⟩ := exists_near_full_primorial_D hr₁ hK_log
  have hqw_lt : q w < q (a k) := hSk.2 w (lt_of_le_of_lt hw_le hK_lt) hDw
  have hrad_eq : q (a k) * sopf (a k) = a k :=
    (mul_q_eq_rad_of_D hSk.1).trans (rad_eq_of_D_and_S hSk)
  set Klow := K - K / (8 * r₁)
  have hsopf_bound : sopf (a k) * primorialIdx Klow ≤ primorialIdx (K + 1) * primeSumIdx K := by
    calc sopf (a k) * primorialIdx Klow
        ≤ sopf (a k) * (q w * primeSumIdx K) := Nat.mul_le_mul_left _ hw_q
      _ ≤ sopf (a k) * (q (a k) * primeSumIdx K) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hqw_lt.le)
      _ = (q (a k) * sopf (a k)) * primeSumIdx K := by ring
      _ = a k * primeSumIdx K := by rw [hrad_eq]
      _ ≤ primorialIdx (K + 1) * primeSumIdx K := Nat.mul_le_mul_right _ hK_hi
  have hKpos_om : 0 < K := by
    exact Nat.pos_of_ne_zero fun hk0 => by simp [hk0] at hK_log; omega
  have hK1024_om : 1024 ≤ K :=
    le_trans (by norm_num : 1024 ≤ 2 ^ 10)
      (le_trans (Nat.pow_le_pow_right (by omega) (by omega : 10 ≤ Nat.log 2 K))
        (Nat.pow_log_le_self 2 (by omega)))
  have hsopf_pow : sopf (a k) ≤ K ^ (K / (4 * r₁) + 6) := by
    have hsplit : primorialIdx (K + 1) =
        primorialIdx Klow * ∏ i ∈ Finset.Ico Klow (K + 1), nthPrime i :=
      (Finset.prod_range_mul_prod_Ico nthPrime
        (le_trans (Nat.sub_le _ _) (Nat.le_succ K))).symm
    have htail : ∏ i ∈ Finset.Ico Klow (K + 1), nthPrime i ≤ (K ^ 2) ^ (K / (8 * r₁) + 1) := by
      have hp_K2 : nthPrime (K + 1) ≤ K ^ 2 := by
        have hu := nthPrime_upper (by omega : 1024 ≤ K + 1)
        set L := Nat.log 2 K
        have hL120 : 120 ≤ L := by omega
        have hKL : 2 ^ L ≤ K := Nat.pow_log_le_self 2 (by omega)
        have hl1 : Nat.log 2 (K + 1) ≤ L + 1 := by
          have h1 := Nat.lt_pow_succ_log_self (by omega : 1 < 2) K
          have : K + 1 < 2 ^ (L + 2) := by
            have h2p : 1 < 2 ^ (L + 1) := Nat.one_lt_pow (by omega) (by omega)
            calc K + 1 < 2 ^ (L + 1) + 2 ^ (L + 1) := Nat.add_lt_add h1 h2p
              _ = 2 ^ (L + 2) := by rw [pow_succ]; ring
          have := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr this; omega
        have h48 : 48 * (L + 1) ≤ K := by
          have hrec : ∀ n : ℕ, 64 ≤ n → 48 * (n + 1) ≤ 2 ^ n := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ n hn ih => rw [pow_succ]; omega
          exact le_trans (hrec L (by omega)) hKL
        have h1 : 24 * (K + 1) * Nat.log 2 (K + 1) ≤ 48 * K * (L + 1) := by nlinarith
        nlinarith
      calc ∏ i ∈ Finset.Ico Klow (K + 1), nthPrime i
          ≤ ∏ _i ∈ Finset.Ico Klow (K + 1), K ^ 2 := Finset.prod_le_prod' fun i hi =>
            le_trans (nthPrime_strictMono.monotone (Finset.mem_Ico.mp hi).2.le) hp_K2
        _ = (K ^ 2) ^ (K + 1 - Klow) := by rw [Finset.prod_const, Nat.card_Ico]
        _ ≤ (K ^ 2) ^ (K / (8 * r₁) + 1) := Nat.pow_le_pow_right (by positivity) (by
            have hdv : K / (8 * r₁) ≤ K := Nat.div_le_self K (8 * r₁)
            have hsub : K + 1 - (K - K / (8 * r₁)) = K / (8 * r₁) + 1 := by
              rw [Nat.add_comm K 1, Nat.add_sub_assoc (Nat.sub_le K _),
                Nat.sub_sub_self hdv, Nat.add_comm]
            simpa only [Klow] using le_of_eq hsub)
    have hSK_K3 : primeSumIdx K ≤ K ^ 3 := by
      have hu := primeSumIdx_upper (by omega : 1024 ≤ K)
      set L := Nat.log 2 K
      have hL120 : 120 ≤ L := by omega
      have hKL : 2 ^ L ≤ K := Nat.pow_log_le_self 2 (by omega)
      have h24 : 24 * L ≤ K := by
        have hrec : ∀ n : ℕ, 64 ≤ n → 24 * n ≤ 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ n hn ih => rw [pow_succ]; omega
        exact le_trans (hrec L (by omega)) hKL
      nlinarith
    have hs1 : sopf (a k) ≤ (∏ i ∈ Finset.Ico Klow (K + 1), nthPrime i) * primeSumIdx K := by
      rw [hsplit, mul_assoc] at hsopf_bound
      exact Nat.le_of_mul_le_mul_left (by linarith) (primorialIdx_pos Klow)
    calc sopf (a k) ≤ (K ^ 2) ^ (K / (8 * r₁) + 1) * K ^ 3 :=
          le_trans hs1 (Nat.mul_le_mul htail hSK_K3)
      _ = K ^ (2 * (K / (8 * r₁)) + 5) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ K ^ (K / (4 * r₁) + 6) := Nat.pow_le_pow_right (by omega) (by
          have : 2 * (K / (8 * r₁)) ≤ K / (4 * r₁) := by
            refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
            have := Nat.mul_div_le K (8 * r₁)
            linarith
          omega)
  by_contra hlt_r
  have hcard_le : (a k).primeFactors.card ≤ r₁ := le_trans (by omega) (le_max_left r 1)
  have hak_pow : a k ≤ K ^ (K / 4 + 6 * r₁) := by
    have hs1 : 1 ≤ sopf (a k) := sopf_pos_of_two_le hSk.1.1
    calc a k = ∏ p ∈ (a k).primeFactors, p := (rad_eq_of_D_and_S hSk).symm
      _ ≤ ∏ _p ∈ (a k).primeFactors, sopf (a k) := Finset.prod_le_prod' fun p hp =>
          Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hp
      _ = sopf (a k) ^ (a k).primeFactors.card := Finset.prod_const _
      _ ≤ sopf (a k) ^ r₁ := Nat.pow_le_pow_right hs1 hcard_le
      _ ≤ (K ^ (K / (4 * r₁) + 6)) ^ r₁ := Nat.pow_le_pow_left hsopf_pow r₁
      _ = K ^ ((K / (4 * r₁)) * r₁ + 6 * r₁) := by rw [← pow_mul, add_mul]
      _ ≤ K ^ (K / 4 + 6 * r₁) := Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right
          ((Nat.le_div_iff_mul_le (by omega)).mpr (by
            have := Nat.mul_div_le K (4 * r₁); linarith)) _)
  have hcontra : K ^ (K / 4 + 6 * r₁) < (K / 2) ^ (K / 2) := by
    set L := Nat.log 2 K
    have hL_ge : 4000 * r₁ ≤ L := hK_log
    have hKL : 2 ^ L ≤ K := Nat.pow_log_le_self 2 (by omega)
    have hKlt : K < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) K
    have h2L2 : 2 ^ (L - 2) ≤ K / 2 := by
      have : 4 * 2 ^ (L - 2) = 2 ^ L := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (L - 2) = L by omega]
      omega
    have hrK : 6 * r₁ ≤ K / 16 := by
      have : 96 * r₁ + 96 < 2 ^ L := by
        have hrec : ∀ n : ℕ, 120 ≤ n → n + 96 < 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ n hn ih => rw [pow_succ]; omega
        have := hrec L (by omega); omega
      omega
    calc K ^ (K / 4 + 6 * r₁)
        < (2 ^ (L + 1)) ^ (K / 4 + 6 * r₁) := Nat.pow_lt_pow_left hKlt (by omega)
      _ = 2 ^ ((L + 1) * (K / 4 + 6 * r₁)) := (pow_mul 2 _ _).symm
      _ ≤ 2 ^ ((L - 2) * (K / 2)) := Nat.pow_le_pow_right (by omega) (by
          have h1 : 3 * (K / 4 + 6 * r₁) ≤ 2 * (K / 2) := by omega
          have h2 : 2 * (L + 1) ≤ 3 * (L - 2) := by omega
          have h12 := Nat.mul_le_mul h2 h1
          have : 6 * ((L + 1) * (K / 4 + 6 * r₁)) ≤ 6 * ((L - 2) * (K / 2)) := by
            calc 6 * ((L + 1) * (K / 4 + 6 * r₁)) =
                  (2 * (L + 1)) * (3 * (K / 4 + 6 * r₁)) := by ring
              _ ≤ (3 * (L - 2)) * (2 * (K / 2)) := h12
              _ = 6 * ((L - 2) * (K / 2)) := by ring
          omega)
      _ = (2 ^ (L - 2)) ^ (K / 2) := pow_mul 2 _ _
      _ ≤ (K / 2) ^ (K / 2) := Nat.pow_le_pow_left h2L2 _
  exact absurd (lt_of_le_of_lt (le_trans (primorialIdx_ge_half_pow K) hK_lt.le)
    (lt_of_le_of_lt hak_pow hcontra)) (lt_irrefl _)

/-- Superlinear index growth of every infinite divisibility chain in OEIS A380487. -/
theorem divisibility_chain_superlinear :
    ∃ c : ℝ, 0 < c ∧ ∀ f : ℕ → ℕ, StrictMono f → 1 ≤ f 0 →
      (∀ r : ℕ, a (f r) ∣ a (f (r + 1))) →
      ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
        c * (r : ℝ) * Real.log (r : ℝ) / (Real.log (Real.log (r : ℝ))) ^ 4 ≤ (f r : ℝ) := by
  classical
  obtain ⟨c, hc, K₀, hK₀⟩ := record_count_primorial_lower
  refine ⟨c / 16, by positivity, fun f hf hf0 hdvd => ⟨max K₀ 65536, fun r hr => ?_⟩⟩
  have hrK : K₀ ≤ r + 1 := by have := le_max_left K₀ 65536; omega
  have hrbig : 65536 ≤ r := le_trans (le_max_right K₀ 65536) hr
  have hlow := hK₀ (r + 1) hrK
  have hcard_eq : Nat.card {n : ℕ | 1 ≤ n ∧ n < primorialIdx (r + 1) ∧ S n} =
      ((Finset.Ico 1 (primorialIdx (r + 1))).filter S).card := by
    have hset : {n : ℕ | 1 ≤ n ∧ n < primorialIdx (r + 1) ∧ S n} =
        (((Finset.Ico 1 (primorialIdx (r + 1))).filter S : Finset ℕ) : Set ℕ) := by
      ext n; simp [Finset.mem_Ico, and_assoc]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hcard_eq] at hlow
  have hchain : (((Finset.Ico 1 (primorialIdx (r + 1))).filter S).card : ℝ) ≤ (f r : ℝ) := by
    exact_mod_cast (divisibility_chain_bound infinite_S hf hf0 hdvd r).le
  refine le_trans ?_ (le_trans hlow hchain)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hlogr_ge : (3 : ℝ) ≤ Real.log (r : ℝ) := by
    rw [Real.le_log_iff_exp_le hr_pos]
    have h1 := exp_one_lt_three
    have h0 := Real.exp_pos 1
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hrb : (65536 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrbig
    have h27 : Real.exp 1 ^ 3 < 27 := by nlinarith [sq_nonneg (Real.exp 1)]
    linarith
  have hllr_ge1 : (1 : ℝ) ≤ Real.log (Real.log (r : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_three]
  have hllr_pos : (0 : ℝ) < Real.log (Real.log (r : ℝ)) := by linarith
  have hr1 : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
  have hlog_le : Real.log (r : ℝ) ≤ Real.log ((r + 1 : ℕ) : ℝ) := Real.log_le_log hr_pos hr1
  have hllr1_pos : (0 : ℝ) < Real.log (Real.log ((r + 1 : ℕ) : ℝ)) :=
    lt_of_lt_of_le hllr_pos (Real.log_le_log (by linarith) hlog_le)
  have hllr1_le : Real.log (Real.log ((r + 1 : ℕ) : ℝ)) ≤ 2 * Real.log (Real.log (r : ℝ)) := by
    have hsq : ((r + 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by
      exact_mod_cast (show r + 1 ≤ r ^ 2 by nlinarith)
    have hl2 : Real.log ((r + 1 : ℕ) : ℝ) ≤ 2 * Real.log (r : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hsq
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have hll2 : Real.log (Real.log ((r + 1 : ℕ) : ℝ)) ≤
        Real.log 2 + Real.log (Real.log (r : ℝ)) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) hl2
    linarith
  have hpow4 : Real.log (Real.log ((r + 1 : ℕ) : ℝ)) ^ 4 ≤
      16 * Real.log (Real.log (r : ℝ)) ^ 4 := by
    calc Real.log (Real.log ((r + 1 : ℕ) : ℝ)) ^ 4
        ≤ (2 * Real.log (Real.log (r : ℝ))) ^ 4 := pow_le_pow_left₀ hllr1_pos.le hllr1_le 4
      _ = 16 * Real.log (Real.log (r : ℝ)) ^ 4 := by ring
  rw [div_le_div_iff₀ (pow_pos hllr_pos 4) (pow_pos hllr1_pos 4)]
  have hnum : (r : ℝ) * Real.log (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * Real.log ((r + 1 : ℕ) : ℝ) :=
    mul_le_mul hr1 hlog_le (by linarith) (by positivity)
  calc c / 16 * (r : ℝ) * Real.log (r : ℝ) * Real.log (Real.log ((r + 1 : ℕ) : ℝ)) ^ 4
      ≤ c / 16 * (r : ℝ) * Real.log (r : ℝ) * (16 * Real.log (Real.log (r : ℝ)) ^ 4) :=
        mul_le_mul_of_nonneg_left hpow4 (by positivity)
    _ = c * ((r : ℝ) * Real.log (r : ℝ)) * Real.log (Real.log (r : ℝ)) ^ 4 := by ring
    _ ≤ c * (((r + 1 : ℕ) : ℝ) * Real.log ((r + 1 : ℕ) : ℝ)) *
          Real.log (Real.log (r : ℝ)) ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hc.le) (by positivity)
    _ = c * ((r + 1 : ℕ) : ℝ) * Real.log ((r + 1 : ℕ) : ℝ) *
          Real.log (Real.log (r : ℝ)) ^ 4 := by ring

/-- Along every arithmetic progression of indices `k₀ + r m` (`m ≥ 1`, `k₀ ≥ 1`), consecutive
divisibility `a(k₀ + r m) ∣ a(k₀ + (r + 1) m)` fails infinitely often. -/
theorem infinitely_many_nondiv_along_ap (m k₀ : ℕ) (hm : 0 < m) (hk₀ : 1 ≤ k₀) :
    {r : ℕ | ¬ a (k₀ + r * m) ∣ a (k₀ + (r + 1) * m)}.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
  let f : ℕ → ℕ := fun t => k₀ + (B + 1 + t) * m
  have hf_mono : StrictMono f := fun t₁ t₂ hlt => by
    dsimp only [f]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) hm) k₀
  have hf0 : 1 ≤ f 0 := by dsimp only [f]; omega
  have hf_dvd : ∀ t : ℕ, a (f t) ∣ a (f (t + 1)) := by
    intro t
    by_contra hnd
    have hmem : B + 1 + t ∈ {r : ℕ | ¬ a (k₀ + r * m) ∣ a (k₀ + (r + 1) * m)} := by
      simpa only [Set.mem_ofPred_eq, f, show B + 1 + (t + 1) = B + 1 + t + 1 by omega] using hnd
    have := hB hmem
    omega
  obtain ⟨c, hc, hchain⟩ := divisibility_chain_superlinear
  obtain ⟨r₀, hr₀⟩ := hchain f hf_mono hf0 hf_dvd
  -- For large t, c * t * log t / (log log t)^4 > k₀ + (B + 1 + t) * m
  set Mconst : ℝ := ((k₀ + (B + 1) * m + m : ℕ) : ℝ)
  -- Pick t = 2 ^ (2 ^ u) with large u: log t = 2^u log 2, log log t ≤ u, so log t / (log log t)^4
  -- → ∞.
  have hex_u : ∃ u : ℕ, 16 ≤ u ∧ r₀ ≤ 2 ^ (2 ^ u) ∧
      (Mconst + 1) * ((u : ℝ) ^ 4) < c * (Real.log 2) * ((2 : ℝ) ^ u) := by
    let U₁ : ℕ := max 16 r₀
    have hex_n : ∃ n : ℕ, U₁ ≤ n ∧
        (Mconst + 1) / (c * Real.log 2) < ((2 : ℝ) ^ n) / ((n : ℝ) ^ 4) := by
      set target := max 1 ((Mconst + 1) / (c * Real.log 2))
      obtain ⟨N, hN⟩ := exists_nat_gt target
      let u := max (max U₁ 32) N
      refine ⟨u, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
      have hu32 : 32 ≤ u := le_trans (le_max_right _ _) (le_max_left _ _)
      have hpow_nat : u * u ^ 4 ≤ 2 ^ u := by
        have hrec : ∀ k : ℕ, 32 ≤ k → k ^ 5 ≤ 2 ^ k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            rw [pow_succ]
            have h1 : 32 * k ^ 4 ≤ k ^ 5 := by
              calc 32 * k ^ 4 ≤ k * k ^ 4 := Nat.mul_le_mul_right (k ^ 4) hk
                _ = k ^ 5 := (pow_succ' k 4).symm
            have h2 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
            have h3 : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
            have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by omega) k
            have h5 : 1 ≤ k ^ 4 := Nat.one_le_pow 4 k (by omega)
            have hexp : (k + 1) ^ 5 =
                k ^ 5 + 5 * k ^ 4 + 10 * k ^ 3 + 10 * k ^ 2 + 5 * k + 1 := by ring
            have hst : (k + 1) ^ 5 ≤ k ^ 5 * 2 := by omega
            exact le_trans hst (Nat.mul_le_mul_right 2 ih)
        simpa [pow_succ'] using hrec u hu32
      have hpow_r : (u : ℝ) * (u : ℝ) ^ 4 ≤ (2 : ℝ) ^ u := by exact_mod_cast hpow_nat
      have hu_pos : (0 : ℝ) < (u : ℝ) ^ 4 := by positivity
      have hdiv : (u : ℝ) ≤ (2 : ℝ) ^ u / (u : ℝ) ^ 4 :=
        (le_div_iff₀ hu_pos).mpr hpow_r
      have hNu : (N : ℝ) ≤ (u : ℝ) := by exact_mod_cast (le_max_right (max U₁ 32) N)
      exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN (le_trans hNu hdiv))
    obtain ⟨u, huU, hlt⟩ := hex_n
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hr₀_le : r₀ ≤ 2 ^ (2 ^ u) :=
      le_trans (le_trans (le_max_right _ _) huU)
        (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by omega) Nat.lt_two_pow_self.le))
    refine ⟨u, le_trans (le_max_left _ _) huU, hr₀_le, ?_⟩
    have hc2 : (0 : ℝ) < c * Real.log 2 := mul_pos hc hlog2_pos
    have hu4_pos : (0 : ℝ) < (u : ℝ) ^ 4 := by
      have : 0 < u := lt_of_lt_of_le (by omega : 0 < 16) (le_trans (le_max_left _ _) huU)
      positivity
    rw [div_lt_div_iff₀ hc2 hu4_pos] at hlt
    linarith
  obtain ⟨u, hu16, hr₀_t, hu_ineq⟩ := hex_u
  set t : ℕ := 2 ^ (2 ^ u)
  have hlow := hr₀ t hr₀_t
  have hft_le : (f t : ℝ) ≤ Mconst * (t : ℝ) := by
    have ht1 : 1 ≤ t := Nat.one_le_pow _ _ (by omega)
    have hnat : f t ≤ (k₀ + (B + 1) * m + m) * t := by
      dsimp only [f]
      calc k₀ + (B + 1 + t) * m = (k₀ + (B + 1) * m) * 1 + m * t := by ring
        _ ≤ (k₀ + (B + 1) * m) * t + m * t :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ ht1) _
        _ = (k₀ + (B + 1) * m + m) * t := by ring
    simpa only [Mconst, Nat.cast_mul] using (show (f t : ℝ) ≤
      ((k₀ + (B + 1) * m + m : ℕ) : ℝ) * (t : ℝ) by exact_mod_cast hnat)
  have hlogt : Real.log (t : ℝ) = (2 : ℝ) ^ u * Real.log 2 := by
    have : (t : ℝ) = (2 : ℝ) ^ (2 ^ u) := by exact_mod_cast rfl
    rw [this, Real.log_pow]; push_cast; ring
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 := Real.add_one_le_exp (1 / 2 : ℝ)
    have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hllt_pos : (0 : ℝ) < Real.log (Real.log (t : ℝ)) := by
    refine Real.log_pos ?_
    rw [hlogt]
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      by_contra hgt
      have : (2 : ℝ) ^ 2 < Real.exp (1 / 2 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by omega)
      linarith [exp_one_lt_three]
    have : (4 : ℝ) ≤ (2 : ℝ) ^ u :=
      le_trans (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 2)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    nlinarith
  have hllt_le : Real.log (Real.log (t : ℝ)) ≤ (u : ℝ) := by
    have h1 : Real.log (t : ℝ) ≤ (2 : ℝ) ^ u := by
      rw [hlogt]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ u by positivity]
    calc Real.log (Real.log (t : ℝ))
        ≤ Real.log ((2 : ℝ) ^ u) := Real.log_le_log (by rw [hlogt]; positivity) h1
      _ = (u : ℝ) * Real.log 2 := Real.log_pow 2 u
      _ ≤ (u : ℝ) := by nlinarith [show (0 : ℝ) ≤ (u : ℝ) by positivity]
  have hpow4 : Real.log (Real.log (t : ℝ)) ^ 4 ≤ (u : ℝ) ^ 4 :=
    pow_le_pow_left₀ hllt_pos.le hllt_le 4
  have hgt : Mconst * (t : ℝ) <
      c * (t : ℝ) * Real.log (t : ℝ) / Real.log (Real.log (t : ℝ)) ^ 4 := by
    rw [lt_div_iff₀ (pow_pos hllt_pos 4)]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have h1 : Mconst * Real.log (Real.log (t : ℝ)) ^ 4 ≤ Mconst * (u : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left hpow4 (by positivity)
    have h2 : Mconst * (u : ℝ) ^ 4 < c * Real.log 2 * (2 : ℝ) ^ u := by
      nlinarith [show (0 : ℝ) < (u : ℝ) ^ 4 by positivity]
    have h3 : (Mconst * Real.log (Real.log (t : ℝ)) ^ 4) * (t : ℝ) <
        (c * Real.log 2 * (2 : ℝ) ^ u) * (t : ℝ) :=
      mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 h2) ht_pos
    calc Mconst * (t : ℝ) * Real.log (Real.log (t : ℝ)) ^ 4
        = (Mconst * Real.log (Real.log (t : ℝ)) ^ 4) * (t : ℝ) := by ring
      _ < (c * Real.log 2 * (2 : ℝ) ^ u) * (t : ℝ) := h3
      _ = c * (t : ℝ) * ((2 : ℝ) ^ u * Real.log 2) := by ring
      _ = c * (t : ℝ) * Real.log (t : ℝ) := by rw [hlogt]
  linarith

/-- Refutation of the OEIS A380487 conjecture: there is no positive integer `m` such that
`a(k) ∣ a(k + m)` for all `k ≥ 1`. -/
theorem oeis_a380487 : ¬ ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + m) := by
  rintro ⟨m, hm, hdvd⟩
  obtain ⟨r, hr⟩ := (infinitely_many_nondiv_along_ap m 1 hm le_rfl).nonempty
  apply hr
  have h := hdvd (1 + r * m) (by omega)
  rwa [show 1 + r * m + m = 1 + (r + 1) * m by ring] at h

end OeisA380487

end
