module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Zhou, Onur Günlü, Rafael G. L.
   D'Oliveira, Muriel Médard, Parastoo Sadeghi, Rafael F. Schaefer, "Rainbow Differential
   Privacy", arXiv:2202.03974 (v2), https://arxiv.org/abs/2202.03974. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03974.Defs

/-!
# Rainbow Differential Privacy: Existence and Uniqueness of Optimal Mechanisms

This module formalizes the one-dimensional sequential greedy line construction, boundary distance
and shortest-path characterizations, and Theorem 2 of *Rainbow
Differential Privacy* (`arXiv:2202.03974v2`), showing that for any rainbow graph and prescribed
boundary distributions admitting at least one feasible $\varepsilon$-DP mechanism, there exists a
unique optimal (indeed greatest) boundary homogeneous $\varepsilon$-DP mechanism.

## Main declarations

- `Papers.arxiv_2202_03974.greedyStep`, `Papers.arxiv_2202_03974.lineCoord`,
  `Papers.arxiv_2202_03974.lineMechanism`: sequential greedy construction of optimal
  one-dimensional $\varepsilon$-DP mechanisms along a preference rainbow.
- `Papers.arxiv_2202_03974.boundaryDist`, `Papers.arxiv_2202_03974.HasReachableBoundary`,
  `Papers.arxiv_2202_03974.exists_shortest_walk_to_boundary`,
  `Papers.arxiv_2202_03974.boundaryDist_eq_zero_iff`,
  `Papers.arxiv_2202_03974.boundaryDist_adj_diff_le_one`: graph distance to the constant-rainbow
  region boundary and properties along shortest walks.
- `Papers.arxiv_2202_03974.optimalMechanism`,
  `Papers.arxiv_2202_03974.isGreatestMechanism_lineMechanism`,
  `Papers.arxiv_2202_03974.exists_isGreatestMechanism_of_hasBoundaryDist`,
  `Papers.arxiv_2202_03974.unique_optimal_boundaryHomogeneous`: existence of a greatest mechanism
  and uniqueness of the optimal boundary-homogeneous $\varepsilon$-DP mechanism.

## Source correspondence

From `ISIT2022Paper_v9_forArxivAdapted.tex` (`arXiv:2202.03974v2`):

- Section 3 (`Optimal Rainbow Differential Privacy`):
  - : `exists_isGreatestMechanism_of_hasBoundaryDist`,
    `unique_optimal_boundaryHomogeneous`, `unique_optimal_isBoundaryHomogeneous`.
  - Optimal $(n, c)$-line mechanism: `lineMechanism`, `isGreatestMechanism_lineMechanism`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_03974

open InformationTheory ProbabilityTheory

section GreedyLineConstruction

/-- One-dimensional greedy DP recursion updating probability mass at distance $n$ from the boundary,
given privacy parameter $\varepsilon$, remaining mass profile `rem`, and boundary value `init`. -/
noncomputable def greedyStep (ε : ℝ) (rem : ℕ → ℝ) (init : ℝ) : ℕ → ℝ
  | 0 => init
  | n + 1 => min (Real.exp ε * greedyStep ε rem init n)
      (rem (n + 1) - Real.exp (-ε) * (rem n - greedyStep ε rem init n))

@[simp]
lemma greedyStep_zero (ε : ℝ) (rem : ℕ → ℝ) (init : ℝ) :
    greedyStep ε rem init 0 = init := by rfl

lemma greedyStep_succ (ε : ℝ) (rem : ℕ → ℝ) (init : ℝ) (n : ℕ) :
    greedyStep ε rem init (n + 1) =
      min (Real.exp ε * greedyStep ε rem init n)
        (rem (n + 1) - Real.exp (-ε) * (rem n - greedyStep ε rem init n)) := by rfl

/-- At every step $n$, `greedyStep` never exceeds `rem n`, provided `init ≤ rem 0`. -/
lemma greedyStep_le_rem (ε : ℝ) {rem : ℕ → ℝ} {init : ℝ} (hinit : init ≤ rem 0) (n : ℕ) :
    greedyStep ε rem init n ≤ rem n := by
  induction n with
  | zero => exact hinit
  | succ n ih => exact (min_le_right _ _).trans <|
      sub_le_self _ (mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr ih))

/-- The leftover mass `rem n - greedyStep ε rem init n` is nonnegative whenever `init ≤ rem 0`. -/
lemma rem_sub_greedyStep_nonneg (ε : ℝ) {rem : ℕ → ℝ} {init : ℝ} (hinit : init ≤ rem 0) (n : ℕ) :
    0 ≤ rem n - greedyStep ε rem init n := sub_nonneg.mpr (greedyStep_le_rem ε hinit n)

/-- Every value of `greedyStep` is nonnegative when `0 ≤ init` and
`rem n ≤ Real.exp ε * rem (n + 1)`. -/
lemma greedyStep_nonneg (ε : ℝ) {rem : ℕ → ℝ} {init : ℝ} (hinit : 0 ≤ init)
    (hrem : ∀ n, rem n ≤ Real.exp ε * rem (n + 1)) (n : ℕ) :
    0 ≤ greedyStep ε rem init n := by
  induction n with
  | zero => exact hinit
  | succ n ih =>
    refine le_min (mul_nonneg (Real.exp_nonneg _) ih) ?_
    have hdown : Real.exp (-ε) * rem n ≤ rem (n + 1) := by
      rw [Real.exp_neg]; exact (inv_mul_le_iff₀ (Real.exp_pos ε)).mpr (hrem n)
    linarith [mul_le_mul_of_nonneg_left (sub_le_self (rem n) ih) (Real.exp_nonneg (-ε))]

/-- Forward $\varepsilon$-DP bound for `greedyStep`: step $n+1$ is at most $e^\varepsilon$ times
step $n$. -/
lemma greedyStep_le_exp_mul (ε : ℝ) (rem : ℕ → ℝ) (init : ℝ) (n : ℕ) :
    greedyStep ε rem init (n + 1) ≤ Real.exp ε * greedyStep ε rem init n := min_le_left _ _

/-- Backward $\varepsilon$-DP bound for `greedyStep`: for $\varepsilon \ge 0$, `0 ≤ init`, and
`rem n ≤ Real.exp ε * rem (n + 1)`, step $n$ is at most $e^\varepsilon$ times step $n+1$. -/
lemma le_exp_mul_greedyStep {ε : ℝ} {rem : ℕ → ℝ} {init : ℝ} (hε : 0 ≤ ε) (hinit : 0 ≤ init)
    (hrem : ∀ n, rem n ≤ Real.exp ε * rem (n + 1)) (n : ℕ) :
    greedyStep ε rem init n ≤ Real.exp ε * greedyStep ε rem init (n + 1) := by
  rw [← inv_mul_le_iff₀ (Real.exp_pos ε), ← Real.exp_neg]
  refine le_min (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
    (greedyStep_nonneg ε hinit hrem n)) ?_
  have hdown : Real.exp (-ε) * rem n ≤ rem (n + 1) := by
    rw [Real.exp_neg]; exact (inv_mul_le_iff₀ (Real.exp_pos ε)).mpr (hrem n)
  linarith [mul_sub (Real.exp (-ε)) (rem n) (greedyStep ε rem init n)]

/-- Forward $\varepsilon$-DP bound for the leftover mass `rem n - greedyStep ε rem init n`. -/
lemma rem_sub_greedyStep_le_exp_mul {ε : ℝ} {rem : ℕ → ℝ} {init : ℝ} (hε : 0 ≤ ε)
    (hinit : init ≤ rem 0) (hrem : ∀ n, rem (n + 1) ≤ Real.exp ε * rem n) (n : ℕ) :
    rem (n + 1) - greedyStep ε rem init (n + 1) ≤
      Real.exp ε * (rem n - greedyStep ε rem init n) := by
  let x := greedyStep ε rem init n
  rcases le_total (Real.exp ε * x) (rem (n + 1) - Real.exp (-ε) * (rem n - x)) with h | h
  · rw [greedyStep_succ, min_eq_left h]; linarith [hrem n, mul_sub (Real.exp ε) (rem n) x]
  · rw [greedyStep_succ, min_eq_right h]
    linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith : -ε ≤ ε))
      (rem_sub_greedyStep_nonneg ε hinit n)]

/-- Lower bound on the leftover mass at step $n+1$ in terms of step $n$. -/
lemma rem_sub_greedyStep_ge (ε : ℝ) (rem : ℕ → ℝ) (init : ℝ) (n : ℕ) :
    Real.exp (-ε) * (rem n - greedyStep ε rem init n) ≤
      rem (n + 1) - greedyStep ε rem init (n + 1) := by
  have h : greedyStep ε rem init (n + 1) ≤
      rem (n + 1) - Real.exp (-ε) * (rem n - greedyStep ε rem init n) := min_le_right _ _
  linarith

/-- Backward $\varepsilon$-DP bound on the leftover mass `rem n - greedyStep ε rem init n`. -/
lemma le_exp_mul_rem_sub_greedyStep (ε : ℝ) (rem : ℕ → ℝ) (init : ℝ) (n : ℕ) :
    rem n - greedyStep ε rem init n ≤
      Real.exp ε * (rem (n + 1) - greedyStep ε rem init (n + 1)) := by
  have h := rem_sub_greedyStep_ge ε rem init n; rw [Real.exp_neg] at h
  exact (inv_mul_le_iff₀ (Real.exp_pos ε)).mp h

/-- Any sequence $y$ starting below `init` and satisfying the $\varepsilon$-DP upper bounds on
$[0, k]$ is pointwise bounded above by `greedyStep ε rem init` on $[0, k]$. -/
lemma le_greedyStep_of_dp {ε : ℝ} {rem y : ℕ → ℝ} {init : ℝ} {k : ℕ} (hy0 : y 0 ≤ init)
    (hy_dp : ∀ i < k, y (i + 1) ≤ Real.exp ε * y i)
    (hy_rem : ∀ i < k, rem i - y i ≤ Real.exp ε * (rem (i + 1) - y (i + 1))) :
    ∀ i ≤ k, y i ≤ greedyStep ε rem init i := by
  intro i hi; induction i with
  | zero => exact hy0
  | succ i ih =>
    have ih' := ih (Nat.le_of_lt hi)
    refine le_min ((hy_dp i hi).trans (mul_le_mul_of_nonneg_left ih' (Real.exp_nonneg ε))) ?_
    have hrem_down : Real.exp (-ε) * (rem i - y i) ≤ rem (i + 1) - y (i + 1) := by
      rw [Real.exp_neg]; exact (inv_mul_le_iff₀ (Real.exp_pos ε)).mpr (hy_rem i hi)
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left ih' (rem i)) (Real.exp_nonneg (-ε))]

/-- Backward rigidity: if a DP-feasible sequence $y$ matches `greedyStep ε rem init` at index $k$,
it must match `greedyStep ε rem init` at every preceding index $i \le k$. -/
lemma eq_greedyStep_prefix_of_eq {ε : ℝ} {rem y : ℕ → ℝ} {init : ℝ} {k : ℕ} (hy0 : y 0 ≤ init)
    (hy_dp : ∀ i < k, y (i + 1) ≤ Real.exp ε * y i)
    (hy_rem : ∀ i < k, rem i - y i ≤ Real.exp ε * (rem (i + 1) - y (i + 1)))
    (heq : y k = greedyStep ε rem init k) :
    ∀ i ≤ k, y i = greedyStep ε rem init i := by
  have hle := le_greedyStep_of_dp hy0 hy_dp hy_rem
  have hdown : ∀ d ≤ k, y (k - d) = greedyStep ε rem init (k - d) := fun d hd ↦ by
    induction d with
    | zero => simpa using heq
    | succ d ih =>
      have hik : k - (d + 1) < k := by omega
      have ih' : y (k - (d + 1) + 1) = greedyStep ε rem init (k - (d + 1) + 1) := by
        rw [show k - (d + 1) + 1 = k - d by omega]; exact ih (Nat.le_of_lt hd)
      by_contra hne; have hlt_i := lt_of_le_of_ne (hle _ (Nat.le_of_lt hik)) hne
      have h1 : y (k - (d + 1) + 1) < Real.exp ε * greedyStep ε rem init (k - (d + 1)) :=
        (hy_dp _ hik).trans_lt (mul_lt_mul_of_pos_left hlt_i (Real.exp_pos ε))
      have hrem_down : Real.exp (-ε) * (rem (k - (d + 1)) - y (k - (d + 1))) ≤
          rem (k - (d + 1) + 1) - y (k - (d + 1) + 1) := by
        rw [Real.exp_neg]; exact (inv_mul_le_iff₀ (Real.exp_pos ε)).mpr (hy_rem _ hik)
      have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_left hlt_i (rem (k - (d + 1))))
        (Real.exp_pos (-ε))
      have h2 : y (k - (d + 1) + 1) < rem (k - (d + 1) + 1) -
          Real.exp (-ε) * (rem (k - (d + 1)) - greedyStep ε rem init (k - (d + 1))) := by linarith
      rw [ih', greedyStep_succ] at h1 h2; exact lt_irrefl _ (lt_min h1 h2)
  intro i hi; rw [← Nat.sub_sub_self hi]; exact hdown (k - i) (Nat.sub_le k i)

/-- When `init = rem 0`, `greedyStep` consumes the full remaining mass `rem n` at every step. -/
lemma greedyStep_eq_rem_of_init_eq {ε : ℝ} {rem : ℕ → ℝ}
    (hrem : ∀ n, rem (n + 1) ≤ Real.exp ε * rem n) (n : ℕ) :
    greedyStep ε rem (rem 0) n = rem n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [greedyStep_succ, ih, sub_self, mul_zero, sub_zero, min_eq_right (hrem n)]

/-- Remaining unassigned probability mass before processing preference rank $k$ at step $i$. -/
noncomputable def lineRem {V : Type*} [Fintype V] (c : Rainbow V) (m₀ : V → ℝ) (ε : ℝ) :
    ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 => fun i ↦
      let init := if hk : k < Fintype.card V then m₀ (c ⟨k, hk⟩) else 0
      lineRem c m₀ ε k i - greedyStep ε (lineRem c m₀ ε k) init i

/-- Probability assigned by the greedy line construction to the $k$-th ranked output color of
rainbow `c` at distance $i$ from the boundary. -/
noncomputable def lineCoord {V : Type*} [Fintype V] (c : Rainbow V) (m₀ : V → ℝ) (ε : ℝ)
    (k : ℕ) : ℕ → ℝ :=
  greedyStep ε (lineRem c m₀ ε k) (if hk : k < Fintype.card V then m₀ (c ⟨k, hk⟩) else 0)

/-- Optimal $\varepsilon$-DP mechanism at distance $i$ along a $(n, c)$-line with boundary
distribution $m_0$, defined by sequential greedy maximization along the rainbow ordering $c$. -/
noncomputable def lineMechanism {V : Type*} [Fintype V] (c : Rainbow V) (m₀ : V → ℝ) (ε : ℝ)
    (i : ℕ) (v : V) : ℝ :=
  lineCoord c m₀ ε (c.symm v).1 i

lemma lineCoord_zero {V : Type*} [Fintype V] (c : Rainbow V) (m₀ : V → ℝ) (ε : ℝ)
    {k : ℕ} (hk : k < Fintype.card V) : lineCoord c m₀ ε k 0 = m₀ (c ⟨k, hk⟩) := by
  simp [lineCoord, hk]

@[simp]
lemma lineMechanism_zero {V : Type*} [Fintype V] (c : Rainbow V) (m₀ : V → ℝ) (ε : ℝ) (v : V) :
    lineMechanism c m₀ ε 0 v = m₀ v := by
  simp [lineMechanism, lineCoord_zero c m₀ ε (c.symm v).2]

private lemma sum_range_lineCoord_add_lineRem {V : Type*} [Fintype V] (c : Rainbow V)
    (m₀ : V → ℝ) (ε : ℝ) (k i : ℕ) :
    (∑ j ∈ Finset.range k, lineCoord c m₀ ε j i) + lineRem c m₀ ε k i = 1 := by
  induction k with
  | zero => simp [lineRem]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hrem : lineCoord c m₀ ε k i + lineRem c m₀ ε (k + 1) i = lineRem c m₀ ε k i := by
      simp [lineCoord, lineRem]
    linarith

private lemma sum_fin_lt_eq {N : ℕ} (p : Fin N → ℝ) (q : ℕ → ℝ) {k : ℕ} (hk : k ≤ N)
    (hpq : ∀ j (hj : j < k), p ⟨j, lt_of_lt_of_le hj hk⟩ = q j) :
    (∑ j : Fin N, if j.1 < k then p j else 0) = ∑ j ∈ Finset.range k, q j := by
  let g : ℕ → ℝ := fun j ↦ if hj : j < N then p ⟨j, hj⟩ else 0
  have h1 : (∑ j : Fin N, if j.1 < k then p j else 0) =
      ∑ j : Fin N, if j.1 < k then g j.1 else 0 := Finset.sum_congr rfl fun j _ ↦ by simp [g, j.2]
  rw [h1, Fin.sum_univ_eq_sum_range (fun j ↦ if j < k then g j else 0), ← Finset.sum_filter]
  have hfilt : (Finset.range N).filter (· < k) = Finset.range k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]; exact Finset.sum_congr rfl fun j hj ↦ by
    have hj' := Finset.mem_range.mp hj; simp [g, lt_of_lt_of_le hj' hk, hpq j hj']

private lemma lineRem_zero_eq_sum {V : Type*} [Fintype V] (c : Rainbow V) {m₀ : V → ℝ}
    (hm₀ : IsProbDist m₀) (ε : ℝ) {k : ℕ} (hk : k ≤ Fintype.card V) :
    lineRem c m₀ ε k 0 = ∑ j : Fin (Fintype.card V), if k ≤ j.1 then m₀ (c j) else 0 := by
  have h0 := sum_range_lineCoord_add_lineRem c m₀ ε k 0
  have hlt := sum_fin_lt_eq (fun j ↦ m₀ (c j)) (fun j ↦ lineCoord c m₀ ε j 0) hk
    fun j hj ↦ (lineCoord_zero c m₀ ε (lt_of_lt_of_le hj hk)).symm
  have hsplit : (∑ j : Fin (Fintype.card V), if j.1 < k then m₀ (c j) else 0) +
      (∑ j : Fin (Fintype.card V), if k ≤ j.1 then m₀ (c j) else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hm₀.sum_eq_one, ← Equiv.sum_comp c m₀]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hjk : j.1 < k <;> simp [hjk, show (k ≤ j.1) ↔ ¬ j.1 < k by omega]
  linarith

private lemma lineRem_dp_props {V : Type*} [Fintype V] (c : Rainbow V) {m₀ : V → ℝ}
    (hm₀ : IsProbDist m₀) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ k ≤ Fintype.card V, ∀ i : ℕ, 0 ≤ lineRem c m₀ ε k i ∧
      lineRem c m₀ ε k (i + 1) ≤ Real.exp ε * lineRem c m₀ ε k i ∧
      lineRem c m₀ ε k i ≤ Real.exp ε * lineRem c m₀ ε k (i + 1) := by
  intro k hk; induction k with
  | zero =>
    intro _; have h1 : (1 : ℝ) ≤ Real.exp ε * 1 := by simpa using Real.one_le_exp hε
    exact ⟨zero_le_one, h1, h1⟩
  | succ k ih =>
    have ihk := ih (Nat.le_of_lt hk); have hk' : k < Fintype.card V := hk
    have hinit_le : m₀ (c ⟨k, hk'⟩) ≤ lineRem c m₀ ε k 0 := by
      rw [lineRem_zero_eq_sum c hm₀ ε (Nat.le_of_lt hk')]
      simpa using Finset.single_le_sum
        (f := fun j : Fin (Fintype.card V) ↦ if k ≤ j.1 then m₀ (c j) else 0)
        (fun j _ ↦ by split_ifs; exacts [hm₀.nonneg (c j), le_rfl])
        (Finset.mem_univ (⟨k, hk'⟩ : Fin (Fintype.card V)))
    intro i; have hsucc : lineRem c m₀ ε (k + 1) = fun j ↦
        lineRem c m₀ ε k j - greedyStep ε (lineRem c m₀ ε k) (m₀ (c ⟨k, hk'⟩)) j := by
      ext j; simp [lineRem, hk']
    rw [hsucc]; exact ⟨rem_sub_greedyStep_nonneg ε hinit_le i,
      rem_sub_greedyStep_le_exp_mul hε hinit_le (fun n ↦ (ihk n).2.1) i,
      le_exp_mul_rem_sub_greedyStep ε _ _ i⟩

/-- For any boundary probability distribution `m₀` and $\varepsilon \ge 0$, `lineMechanism c m₀ ε i`
is a probability distribution on $V$ at every distance $i$. -/
theorem isProbDist_lineMechanism {V : Type*} [Fintype V] (c : Rainbow V) {m₀ : V → ℝ}
    (hm₀ : IsProbDist m₀) {ε : ℝ} (hε : 0 ≤ ε) (i : ℕ) :
    IsProbDist (lineMechanism c m₀ ε i) := by
  rw [isProbDist_iff]
  have hcard : 0 < Fintype.card V := @Fintype.card_pos V _ hm₀.nonempty
  refine ⟨fun v ↦ ?_, ?_⟩
  · have hlt := (c.symm v).2
    have hrem := lineRem_dp_props c hm₀ hε (c.symm v).1 (Nat.le_of_lt hlt)
    simpa [lineMechanism, lineCoord, hlt] using
      greedyStep_nonneg ε (hm₀.nonneg v) (fun n ↦ (hrem n).2.2) i
  · have hlast_lt : Fintype.card V - 1 < Fintype.card V := Nat.sub_lt hcard Nat.one_pos
    have hrem_last0 :
        lineRem c m₀ ε (Fintype.card V - 1) 0 = m₀ (c ⟨Fintype.card V - 1, hlast_lt⟩) := by
      rw [lineRem_zero_eq_sum c hm₀ ε (Nat.sub_le _ 1),
        Finset.sum_eq_single (a := ⟨Fintype.card V - 1, hlast_lt⟩)
          (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ by
            have hj2 := j.2; have hne : j.1 ≠ Fintype.card V - 1 := fun e ↦ hj (Fin.ext e); omega)
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    have hlast_eq : lineCoord c m₀ ε (Fintype.card V - 1) i =
        lineRem c m₀ ε (Fintype.card V - 1) i := by
      simp only [lineCoord, hlast_lt, ↓reduceDIte, ← hrem_last0]
      exact greedyStep_eq_rem_of_init_eq
        (fun n ↦ (lineRem_dp_props c hm₀ hε (Fintype.card V - 1) (Nat.sub_le _ 1) n).2.1) i
    have hrem_card : lineRem c m₀ ε (Fintype.card V) i = 0 := by
      rw [← Nat.sub_add_cancel hcard]
      simpa [lineRem, lineCoord, hlast_lt] using sub_eq_zero.mpr hlast_eq.symm
    have hsum1 := sum_range_lineCoord_add_lineRem c m₀ ε (Fintype.card V) i
    rw [hrem_card, add_zero,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ lineCoord c m₀ ε j i)] at hsum1
    have hcomp := Equiv.sum_comp c.symm (fun j : Fin (Fintype.card V) ↦ lineCoord c m₀ ε j.1 i)
    simpa [lineMechanism] using hcomp.trans hsum1

/-- Pure $\varepsilon$-DP property of `lineMechanism`: consecutive indices $i, j$ along the line
satisfy $M_i(v) \le e^\varepsilon M_j(v)$ for every $v \in V$. -/
theorem lineMechanism_dp {V : Type*} [Fintype V] (c : Rainbow V) {m₀ : V → ℝ}
    (hm₀ : IsProbDist m₀) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ i j : ℕ, (i + 1 = j ∨ j + 1 = i) → ∀ v : V,
      lineMechanism c m₀ ε i v ≤ Real.exp ε * lineMechanism c m₀ ε j v := by
  intro i j hij v
  have hlt := (c.symm v).2
  have hrem := lineRem_dp_props c hm₀ hε (c.symm v).1 (Nat.le_of_lt hlt)
  simp only [lineMechanism, lineCoord, hlt, ↓reduceDIte]
  rcases hij with rfl | rfl
  · exact le_exp_mul_greedyStep hε (hm₀.nonneg _) (fun n ↦ (hrem n).2.2) i
  · exact greedyStep_le_exp_mul ε _ _ j

end GreedyLineConstruction

section BoundaryDistance

variable {D V : Type*} [Fintype V]

/-- Graph distance from dataset $d$ to the boundary $\partial C$ of its rainbow region
$C = \{d' \mid f(d') = f(d)\}$ (using `sInf` on $\mathbb{N}$, which equals $0$ if no boundary
vertex is reachable). -/
noncomputable def boundaryDist (G : SimpleGraph D) (f : D → Rainbow V) (d : D) : ℕ :=
  sInf {k : ℕ | ∃ d' ∈ regionBoundary G f (f d), ∃ w : G.Walk d d', w.length = k}

lemma boundaryDist_def (G : SimpleGraph D) (f : D → Rainbow V) (d : D) :
    boundaryDist G f d =
      sInf {k : ℕ | ∃ d' ∈ regionBoundary G f (f d), ∃ w : G.Walk d d', w.length = k} := by rfl

/-- A rainbow graph $(G, f)$ has reachable boundaries if every dataset $d$ can reach some dataset
$d'$ with a different rainbow $f(d') \ne f(d)$. -/
def HasReachableBoundary (G : SimpleGraph D) (f : D → Rainbow V) : Prop :=
  ∀ d : D, ∃ d' : D, G.Reachable d d' ∧ f d' ≠ f d

lemma hasReachableBoundary_def (G : SimpleGraph D) (f : D → Rainbow V) :
    HasReachableBoundary G f = ∀ d : D, ∃ d' : D, G.Reachable d d' ∧ f d' ≠ f d := by rfl

@[simp]
lemma hasReachableBoundary_iff (G : SimpleGraph D) (f : D → Rainbow V) :
    HasReachableBoundary G f ↔ ∀ d : D, ∃ d' : D, G.Reachable d d' ∧ f d' ≠ f d := Iff.rfl

/-- Any connected rainbow graph with at least two distinct rainbows has reachable boundaries. -/
lemma HasReachableBoundary.of_connected {G : SimpleGraph D} {f : D → Rainbow V}
    (hconn : G.Connected) (hne : ∃ d₁ d₂ : D, f d₁ ≠ f d₂) : HasReachableBoundary G f := fun d ↦ by
  obtain ⟨d₁, d₂, h12⟩ := hne
  by_cases h : f d = f d₁
  exacts [⟨d₂, hconn d d₂, h ▸ h12.symm⟩, ⟨d₁, hconn d d₁, Ne.symm h⟩]

/-- A weak graph morphism preserves reachability between vertices. -/
lemma WeakGraphHom.reachable_map {D₁ D₂ : Type*} {G₁ : SimpleGraph D₁} {G₂ : SimpleGraph D₂}
    (g : WeakGraphHom G₁ G₂) {u v : D₁} (h : G₁.Reachable u v) : G₂.Reachable (g u) (g v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons hadj _ ih =>
    rcases g.map_adj_or_eq hadj with h2 | heq
    exacts [h2.reachable.trans ih, heq ▸ ih]

private lemma exists_walk_to_regionBoundary_of_walk {G : SimpleGraph D} {f : D → Rainbow V}
    {d d' : D} (p : G.Walk d d') (hne : f d' ≠ f d) :
    ∃ d₀ ∈ regionBoundary G f (f d), Nonempty (G.Walk d d₀) := by
  induction p with
  | nil => exact False.elim (hne rfl)
  | @cons d u d' hadj _ ih =>
    by_cases hfu : f u = f d
    · obtain ⟨d₀, hd₀, ⟨w⟩⟩ := ih (hfu ▸ hne)
      exact ⟨d₀, hfu ▸ hd₀, ⟨SimpleGraph.Walk.cons hadj w⟩⟩
    · exact ⟨d, (mem_regionBoundary_iff G f (f d) d).mpr ⟨rfl, u, hadj, hfu⟩, ⟨.nil⟩⟩

/-- If dataset $d$ can reach a dataset with a different rainbow, there exists a shortest walk from
$d$ to $\partial C$ of length `boundaryDist G f d` staying entirely inside region $C$ and
decreasing `boundaryDist` by $1$ at every step. -/
theorem exists_shortest_walk_to_boundary {G : SimpleGraph D} {f : D → Rainbow V} {d : D}
    (hreach : ∃ d' : D, G.Reachable d d' ∧ f d' ≠ f d) :
    ∃ d₀ ∈ regionBoundary G f (f d), ∃ w : G.Walk d d₀,
      w.length = boundaryDist G f d ∧
      (∀ j ≤ w.length, f (w.getVert j) = f d) ∧
      (∀ j ≤ w.length, boundaryDist G f (w.getVert j) = w.length - j) := by
  obtain ⟨d', ⟨p⟩, hne⟩ := hreach
  obtain ⟨d₀_init, hd₀_init, ⟨w_init⟩⟩ := exists_walk_to_regionBoundary_of_walk p hne
  obtain ⟨d₀, hd₀, w, hwlen⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ d₀ ∈ regionBoundary G f (f d), ∃ w : G.Walk d d₀, w.length = k})
    ⟨w_init.length, d₀_init, hd₀_init, w_init, rfl⟩
  have hmin : ∀ {d₁ : D}, d₁ ∈ regionBoundary G f (f d) →
      ∀ w₁ : G.Walk d d₁, w.length ≤ w₁.length := fun hd₁ w₁ ↦ hwlen ▸ Nat.sInf_le ⟨_, hd₁, w₁, rfl⟩
  have hwreg : ∀ j ≤ w.length, f (w.getVert j) = f d := by
    by_contra! hbad
    classical
    let j₀ := Nat.find hbad
    have hj₀ : j₀ ≤ w.length ∧ f (w.getVert j₀) ≠ f d := Nat.find_spec hbad
    have hj₀_pos : 0 < j₀ := Nat.pos_of_ne_zero fun h0 ↦
      hj₀.2 (congrArg f (by rw [h0, SimpleGraph.Walk.getVert_zero]))
    have hfi : f (w.getVert (j₀ - 1)) = f d := by
      have hnot := Nat.find_min hbad (Nat.sub_lt hj₀_pos Nat.one_pos)
      push Not at hnot; exact hnot (by omega)
    have hadj_i : G.Adj (w.getVert (j₀ - 1)) (w.getVert j₀) := by
      simpa [Nat.sub_add_cancel hj₀_pos] using w.adj_getVert_succ (i := j₀ - 1) (by omega)
    have htake_le := hmin ((mem_regionBoundary_iff G f (f d) _).mpr
      ⟨hfi, w.getVert j₀, hadj_i, hj₀.2⟩) (w.take (j₀ - 1))
    rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega)] at htake_le; omega
  refine ⟨d₀, hd₀, w, hwlen, hwreg, fun j hj ↦ ?_⟩
  let u := w.getVert j; have hfu : f u = f d := hwreg j hj
  have hupper : boundaryDist G f u ≤ (w.drop j).length := Nat.sInf_le ⟨d₀, hfu ▸ hd₀, w.drop j, rfl⟩
  rw [SimpleGraph.Walk.drop_length] at hupper
  obtain ⟨_, d₁, hadj1, hne1⟩ := (mem_regionBoundary_iff G f (f d) d₀).mp hd₀
  obtain ⟨d₀_u, hd₀_u, ⟨w_u⟩⟩ := exists_walk_to_regionBoundary_of_walk
    ((w.drop j).append (SimpleGraph.Walk.cons hadj1 .nil)) (hfu ▸ hne1)
  obtain ⟨d₀', hd₀', w', hw'len⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ d' ∈ regionBoundary G f (f u), ∃ w' : G.Walk u d', w'.length = k})
    ⟨w_u.length, d₀_u, hd₀_u, w_u, rfl⟩
  have hlower : w.length ≤ j + boundaryDist G f u := by
    have hcat := hmin (hfu ▸ hd₀') ((w.take j).append w')
    rwa [SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
      Nat.min_eq_left hj, hw'len] at hcat
  dsimp only [u] at hupper hlower; omega

/-- Under reachability of another rainbow, `boundaryDist G f d = 0` holds if and only if $d$
belongs to the boundary of its rainbow region. -/
lemma boundaryDist_eq_zero_iff {G : SimpleGraph D} {f : D → Rainbow V} {d : D}
    (hreach : ∃ d' : D, G.Reachable d d' ∧ f d' ≠ f d) :
    boundaryDist G f d = 0 ↔ d ∈ regionBoundary G f (f d) := by
  refine ⟨fun hz ↦ ?_, fun hd ↦ Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨d, hd, .nil, rfl⟩)⟩
  obtain ⟨d₀, hd₀, w, hwlen, _⟩ := exists_shortest_walk_to_boundary hreach
  exact (SimpleGraph.Walk.eq_of_length_eq_zero (hwlen.trans hz)) ▸ hd₀

/-- Along an edge `G.Adj u v` inside the same rainbow region (`f u = f v`), if $u$ can reach
another rainbow then `boundaryDist G f u ≤ boundaryDist G f v + 1`. -/
lemma boundaryDist_le_add_one_of_adj {G : SimpleGraph D} {f : D → Rainbow V} {u v : D}
    (hreach : ∃ d' : D, G.Reachable u d' ∧ f d' ≠ f u) (hadj : G.Adj u v) (hf : f u = f v) :
    boundaryDist G f u ≤ boundaryDist G f v + 1 := by
  have hreach_v : ∃ d' : D, G.Reachable v d' ∧ f d' ≠ f v :=
    let ⟨d', hr, hne⟩ := hreach; ⟨d', hadj.symm.reachable.trans hr, hf ▸ hne⟩
  obtain ⟨d₀, hd₀, w, hwlen, _⟩ := exists_shortest_walk_to_boundary hreach_v
  have hle : boundaryDist G f u ≤ (SimpleGraph.Walk.cons hadj w).length :=
    Nat.sInf_le ⟨d₀, hf ▸ hd₀, SimpleGraph.Walk.cons hadj w, rfl⟩
  simpa [SimpleGraph.Walk.length_cons, hwlen] using hle

/-- Along an edge `G.Adj u v` inside the same rainbow region (`f u = f v`), `boundaryDist` changes
by at most $1$ whenever $u$ can reach another rainbow. -/
lemma boundaryDist_adj_diff_le_one {G : SimpleGraph D} {f : D → Rainbow V} {u v : D}
    (hreach : ∃ d' : D, G.Reachable u d' ∧ f d' ≠ f u) (hadj : G.Adj u v) (hf : f u = f v) :
    boundaryDist G f u ≤ boundaryDist G f v + 1 ∧
      boundaryDist G f v ≤ boundaryDist G f u + 1 :=
  ⟨boundaryDist_le_add_one_of_adj hreach hadj hf, boundaryDist_le_add_one_of_adj
    (let ⟨d', hr, hne⟩ := hreach; ⟨d', hadj.symm.reachable.trans hr, hf ▸ hne⟩)
    hadj.symm hf.symm⟩

end BoundaryDistance

section UniqueOptimalMechanism

variable {D V : Type*} [Fintype V]

/-- Canonical candidate greatest $\varepsilon$-DP mechanism with boundary distributions `m`:
on components where another rainbow is reachable, it evaluates `lineMechanism` at
`boundaryDist G f d`; on constant-rainbow components (where $\partial C = \emptyset$), it places
mass $1$ on the most preferred output color. -/
noncomputable def optimalMechanism (G : SimpleGraph D) (f : D → Rainbow V) (ε : ℝ)
    (m : Rainbow V → V → ℝ) (d : D) : V → ℝ := by
  classical
  exact if ∃ d' : D, G.Reachable d d' ∧ f d' ≠ f d then
    lineMechanism (f d) (m (f d)) ε (boundaryDist G f d)
  else if hV : 0 < Fintype.card V then ({f d ⟨0, hV⟩} : Set V).indicator 1 else fun _ ↦ 0

lemma optimalMechanism_of_reachable {G : SimpleGraph D} {f : D → Rainbow V} (ε : ℝ)
    (m : Rainbow V → V → ℝ) {d : D} (hreach : ∃ d' : D, G.Reachable d d' ∧ f d' ≠ f d) :
    optimalMechanism G f ε m d = lineMechanism (f d) (m (f d)) ε (boundaryDist G f d) := by
  classical
  change (if ∃ d' : D, G.Reachable d d' ∧ f d' ≠ f d then _ else _) = _; simp [hreach]

lemma optimalMechanism_of_not_reachable {G : SimpleGraph D} {f : D → Rainbow V} (ε : ℝ)
    (m : Rainbow V → V → ℝ) {d : D} (hnot : ¬ ∃ d' : D, G.Reachable d d' ∧ f d' ≠ f d)
    (hV : 0 < Fintype.card V) :
    optimalMechanism G f ε m d = ({f d ⟨0, hV⟩} : Set V).indicator 1 := by
  classical
  change (if ∃ d' : D, G.Reachable d d' ∧ f d' ≠ f d then _ else _) = _; simp [hnot, hV]

private lemma isProbDist_indicator_singleton (v₀ : V) :
    IsProbDist (({v₀} : Set V).indicator (1 : V → ℝ)) := by
  classical
  rw [isProbDist_iff]
  exact ⟨fun v ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v, by simp [Set.indicator_apply]⟩

private lemma dominates_lineMechanism_of_chain {G : SimpleGraph D} {f : D → Rainbow V} {ε : ℝ}
    {M' : D → V → ℝ} (hM'k : IsDiscreteMarkovKernel M') (hM'dp : IsPureDP G.Adj M' ε)
    {c : Rainbow V} {m₀ : V → ℝ} {v : ℕ → D} {n : ℕ}
    (h0 : M' (v 0) = m₀) (hreg : ∀ i ≤ n, f (v i) = c)
    (hadj : ∀ i < n, G.Adj (v i) (v (i + 1))) :
    toLex (prefVec f M' (v n)) ≤ toLex (fun k ↦ lineMechanism c m₀ ε n (c k)) := by
  by_contra! hlt
  obtain ⟨k₀, hprefix, hstrict⟩ := hlt
  have hchain : ∀ m : ℕ, m ≤ k₀.1 → ∀ (hmV : m < Fintype.card V),
      (∀ i ≤ n, M' (v i) (c ⟨m, hmV⟩) ≤ lineCoord c m₀ ε m i) ∧
      (m < k₀.1 → ∀ i ≤ n, M' (v i) (c ⟨m, hmV⟩) = lineCoord c m₀ ε m i) := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm_le hmV
      let y : ℕ → ℝ := fun i ↦ M' (v i) (c ⟨m, hmV⟩)
      have hy0 : y 0 ≤ lineCoord c m₀ ε m 0 := by simp [y, h0, lineCoord_zero c m₀ ε hmV]
      have hy_dp : ∀ i < n, y (i + 1) ≤ Real.exp ε * y i := fun i hi ↦
        hM'dp.pointwise (hadj i hi).symm (c ⟨m, hmV⟩)
      have hy_rem : ∀ i < n,
          lineRem c m₀ ε m i - y i ≤ Real.exp ε * (lineRem c m₀ ε m (i + 1) - y (i + 1)) := by
        intro i hi
        have hrem_eq : ∀ s ≤ n, lineRem c m₀ ε m s - y s =
            ∑ j : Fin (Fintype.card V), if m < j.1 then M' (v s) (c j) else 0 := fun s hs ↦ by
          have hsum_all : (∑ j : Fin (Fintype.card V), M' (v s) (c j)) = 1 := by
            rw [Equiv.sum_comp c (M' (v s)), (hM'k (v s)).sum_eq_one]
          have hlt_sum := sum_fin_lt_eq (fun j ↦ M' (v s) (c j))
            (fun r ↦ lineCoord c m₀ ε r s) (Nat.le_of_lt hmV) fun r hr ↦ by
            have hrk := lt_of_lt_of_le hr hm_le
            exact (ih r hr (Nat.le_of_lt hrk) (lt_trans hrk k₀.2)).2 hrk s hs
          have hy_sum : y s = ∑ j : Fin (Fintype.card V),
              if j.1 = m then M' (v s) (c j) else 0 := by
            rw [Finset.sum_eq_single (a := ⟨m, hmV⟩)
              (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj)
              (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [y]
          have hpart : (∑ j : Fin (Fintype.card V), if j.1 < m then M' (v s) (c j) else 0) + y s +
              (∑ j : Fin (Fintype.card V), if m < j.1 then M' (v s) (c j) else 0) =
              ∑ j : Fin (Fintype.card V), M' (v s) (c j) := by
            rw [hy_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rcases lt_trichotomy j.1 m with hj | hj | hj
            · simp [hj, Nat.ne_of_lt hj, Nat.not_lt_of_gt hj]
            · simp [hj]
            · simp [hj, Nat.not_lt_of_gt hj, (Nat.ne_of_lt hj).symm]
          have htot := sum_range_lineCoord_add_lineRem c m₀ ε m s; linarith
        rw [hrem_eq i (Nat.le_of_lt hi), hrem_eq (i + 1) hi, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs; exacts [hM'dp.pointwise (hadj i hi) (c j), by simp]
      refine ⟨by simpa [lineCoord, hmV] using le_greedyStep_of_dp hy0 hy_dp hy_rem,
        fun hmlt i hi ↦ ?_⟩
      have heqn : y n = lineCoord c m₀ ε m n := by
        simpa [y, prefVec_apply, hreg n le_rfl, lineMechanism] using (hprefix ⟨m, hmV⟩ hmlt).symm
      simpa [lineCoord, hmV] using eq_greedyStep_prefix_of_eq hy0 hy_dp hy_rem heqn i hi
  have hle_k0 := (hchain k₀.1 le_rfl k₀.2).1 n le_rfl
  exact absurd hle_k0 (not_le_of_gt (by
    simpa [prefVec_apply, hreg n le_rfl, lineMechanism] using hstrict))

/-- Optimality on the $(n, c)$-line graph `SimpleGraph.pathGraph n` (`NeZero n`): `lineMechanism`
is the greatest (hence unique optimal) $\varepsilon$-DP mechanism satisfying boundary condition
$M(0) = m_0$. -/
theorem isGreatestMechanism_lineMechanism (n : ℕ) [NeZero n] (c : Rainbow V) {ε : ℝ} (hε : 0 ≤ ε)
    {m₀ : V → ℝ} (hm₀ : IsProbDist m₀) :
    IsGreatestMechanism (SimpleGraph.pathGraph n) (linePref n c) ε
      (fun M ↦ HasLineBoundary n M m₀) (fun i ↦ lineMechanism c m₀ ε i.1) := by
  rw [isGreatestMechanism_iff]
  refine ⟨fun i ↦ isProbDist_lineMechanism c hm₀ hε i.1, ?_, ?_, ?_⟩
  · rw [isPureDP_iff_singleton]; intro i j hij v
    rw [SimpleGraph.pathGraph_adj] at hij; exact lineMechanism_dp c hm₀ hε i.1 j.1 hij v
  · rw [hasLineBoundary_iff]; ext v; exact lineMechanism_zero c m₀ ε v
  · intro M' hM'k hM'dp hM'bnd; rw [dominates_iff]; intro i
    have h0 : M' 0 = m₀ := (hasLineBoundary_iff n M' m₀).mp hM'bnd
    let v : ℕ → Fin n := fun j ↦ if hj : j < n then ⟨j, hj⟩ else 0
    have hv0 : v 0 = 0 := by simp [v, Nat.pos_of_ne_zero (NeZero.ne n)]
    have hdom := dominates_lineMechanism_of_chain hM'k hM'dp (c := c) (m₀ := m₀) (v := v)
      (n := i.1) (by rw [hv0, h0]) (fun _ _ ↦ linePref_apply _ _ _) fun j hj ↦ by
        simp [v, lt_trans hj i.2, show j + 1 < n by omega, SimpleGraph.pathGraph_adj]
    have hpref : prefVec (linePref n c) (fun i ↦ lineMechanism c m₀ ε i.1) i =
        fun k ↦ lineMechanism c m₀ ε i.1 (c k) := by ext k; simp [prefVec_apply, linePref_apply]
    rw [hpref]; simpa [v, i.2] using hdom

private lemma dominates_single_top {c : Rainbow V} {p : V → ℝ} (hp : IsProbDist p)
    (hV : 0 < Fintype.card V) :
    toLex (fun k ↦ p (c k)) ≤ toLex (fun k ↦ ({c ⟨0, hV⟩} : Set V).indicator 1 (c k)) := by
  by_contra! hlt; obtain ⟨k₀, hpre, hstrict⟩ := hlt
  have hle1 : p (c ⟨0, hV⟩) ≤ 1 := hp.le_one _
  by_cases hk0 : k₀ = ⟨0, hV⟩
  · subst hk0
    simp only [Pi.toLex_apply, Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply] at hstrict
    linarith
  · have hnz : NeZero (Fintype.card V) := ⟨Nat.ne_of_gt hV⟩
    have hpre0 := hpre ⟨0, hV⟩ (lt_of_le_of_ne (Fin.zero_le k₀) (Ne.symm hk0))
    simp only [Pi.toLex_apply, Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply] at hpre0
    have hpair : p (c ⟨0, hV⟩) + p (c k₀) ≤ 1 := by
      rw [← hp.sum_eq_one, ← Equiv.sum_comp c p]
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({⟨0, hV⟩, k₀} : Finset (Fin (Fintype.card V))))
        fun x _ _ ↦ hp.nonneg (c x)
      rwa [Finset.sum_pair (Ne.symm hk0)] at hsum_le
    have hnot : c k₀ ∉ ({c ⟨0, hV⟩} : Set V) := fun hmem ↦ hk0 (c.injective hmem)
    simp only [Pi.toLex_apply, Set.indicator_of_notMem hnot] at hstrict; linarith

/-- Explicit greatest $\varepsilon$-DP mechanism theorem: when at
least one feasible $\varepsilon$-DP mechanism with boundary distributions `m` exists,
`optimalMechanism G f ε m` is a greatest mechanism in that class. -/
theorem isGreatestMechanism_optimalMechanism (G : SimpleGraph D) (f : D → Rainbow V) {ε : ℝ}
    (hε : 0 ≤ ε) (m : Rainbow V → V → ℝ) (hm : ∀ c, IsProbDist (m c))
    (hfeas : ∃ M₀, IsDiscreteMarkovKernel M₀ ∧ IsPureDP G.Adj M₀ ε ∧ HasBoundaryDist G f M₀ m) :
    IsGreatestMechanism G f ε (fun M ↦ HasBoundaryDist G f M m) (optimalMechanism G f ε m) := by
  have hV : 0 < Fintype.card V := @Fintype.card_pos V _ (hm (Fintype.equivFin V).symm).nonempty
  rw [isGreatestMechanism_iff]
  refine ⟨fun d ↦ ?_, ?_, ?_, ?_⟩
  · by_cases hreach : ∃ d' : D, G.Reachable d d' ∧ f d' ≠ f d
    · rw [optimalMechanism_of_reachable ε m hreach]
      exact isProbDist_lineMechanism (f d) (hm (f d)) hε (boundaryDist G f d)
    · rw [optimalMechanism_of_not_reachable ε m hreach hV]; exact isProbDist_indicator_singleton _
  · rw [isPureDP_iff_singleton]; intro u v hadj w
    by_cases hf : f u = f v
    · by_cases hreach_u : ∃ d' : D, G.Reachable u d' ∧ f d' ≠ f u
      · have hreach_v : ∃ d' : D, G.Reachable v d' ∧ f d' ≠ f v :=
          let ⟨d', hr, hne⟩ := hreach_u; ⟨d', hadj.symm.reachable.trans hr, hf ▸ hne⟩
        rw [optimalMechanism_of_reachable ε m hreach_u,
          optimalMechanism_of_reachable ε m hreach_v, hf]
        obtain ⟨_, _⟩ := boundaryDist_adj_diff_le_one hreach_u hadj hf
        rcases Nat.lt_trichotomy (boundaryDist G f u) (boundaryDist G f v) with _ | heq | _
        · exact lineMechanism_dp (f v) (hm (f v)) hε _ _ (Or.inl (by omega)) w
        · rw [heq]; have hnn :=
            (isProbDist_lineMechanism (f v) (hm (f v)) hε (boundaryDist G f v)).nonneg w
          nlinarith [Real.one_le_exp hε]
        · exact lineMechanism_dp (f v) (hm (f v)) hε _ _ (Or.inr (by omega)) w
      · have hnot_v : ¬ ∃ d' : D, G.Reachable v d' ∧ f d' ≠ f v := fun ⟨d', hr, hne⟩ ↦
          hreach_u ⟨d', hadj.reachable.trans hr, hf.symm ▸ hne⟩
        rw [optimalMechanism_of_not_reachable ε m hreach_u hV,
          optimalMechanism_of_not_reachable ε m hnot_v hV, hf]
        have hnn := (isProbDist_indicator_singleton (f v ⟨0, hV⟩)).nonneg w
        nlinarith [Real.one_le_exp hε]
    · have hu : ∃ d' : D, G.Reachable u d' ∧ f d' ≠ f u := ⟨v, hadj.reachable, Ne.symm hf⟩
      have hv : ∃ d' : D, G.Reachable v d' ∧ f d' ≠ f v := ⟨u, hadj.symm.reachable, hf⟩
      obtain ⟨hu_bnd, hv_bnd⟩ := mem_regionBoundary_of_adj_ne hadj hf
      rw [optimalMechanism_of_reachable ε m hu, optimalMechanism_of_reachable ε m hv,
        (boundaryDist_eq_zero_iff hu).mpr hu_bnd,
        (boundaryDist_eq_zero_iff hv).mpr hv_bnd, lineMechanism_zero, lineMechanism_zero]
      obtain ⟨M₀, _, hM₀dp, hM₀bnd⟩ := hfeas
      rw [hasBoundaryDist_iff] at hM₀bnd
      rw [← hM₀bnd (f u) u hu_bnd, ← hM₀bnd (f v) v hv_bnd]; exact hM₀dp.pointwise hadj w
  · rw [hasBoundaryDist_iff]; intro c d hd
    obtain ⟨hfd, d', hadj, hne⟩ := (mem_regionBoundary_iff G f c d).mp hd
    have hreach : ∃ d' : D, G.Reachable d d' ∧ f d' ≠ f d := ⟨d', hadj.reachable, hfd ▸ hne⟩
    rw [optimalMechanism_of_reachable ε m hreach,
      (boundaryDist_eq_zero_iff hreach).mpr (hfd ▸ hd), hfd]
    ext v; exact lineMechanism_zero c (m c) ε v
  · intro M' hM'k hM'dp hM'bnd; rw [dominates_iff]; intro d
    rw [hasBoundaryDist_iff] at hM'bnd
    by_cases hreach : ∃ d' : D, G.Reachable d d' ∧ f d' ≠ f d
    · obtain ⟨d₀, hd₀, w, hwlen, hwreg, _⟩ := exists_shortest_walk_to_boundary hreach
      let n := w.length; let v : ℕ → D := fun i ↦ w.getVert (n - i)
      have hdom := dominates_lineMechanism_of_chain hM'k hM'dp (c := f d) (m₀ := m (f d))
        (v := v) (n := n) (by simpa [v, n] using hM'bnd (f d) d₀ hd₀)
        (fun i _ ↦ hwreg (n - i) (Nat.sub_le n i)) fun i hi ↦ by
          simpa [show n - (i + 1) + 1 = n - i by omega] using
            (w.adj_getVert_succ (i := n - (i + 1)) (by omega)).symm
      simp only [prefVec_def, optimalMechanism_of_reachable ε m hreach, ← hwlen]
      simpa [v, n, prefVec_def] using hdom
    · simp only [prefVec_def, optimalMechanism_of_not_reachable ε m hreach hV]
      exact dominates_single_top (c := f d) (hM'k d) hV

/-- Theorem 2: when a feasible $\varepsilon$-DP mechanism with
boundary distributions `m` exists, there exists a greatest (and hence optimal) mechanism in the
class of $\varepsilon$-DP mechanisms satisfying `HasBoundaryDist G f · m`. -/
theorem exists_isGreatestMechanism_of_hasBoundaryDist (G : SimpleGraph D) (f : D → Rainbow V)
    {ε : ℝ} (hε : 0 ≤ ε) (m : Rainbow V → V → ℝ) (hm : ∀ c, IsProbDist (m c))
    (hfeas : ∃ M₀, IsDiscreteMarkovKernel M₀ ∧ IsPureDP G.Adj M₀ ε ∧ HasBoundaryDist G f M₀ m) :
    ∃ Mstar : D → V → ℝ, IsGreatestMechanism G f ε (fun M ↦ HasBoundaryDist G f M m) Mstar :=
  ⟨optimalMechanism G f ε m, isGreatestMechanism_optimalMechanism G f hε m hm hfeas⟩

/-- Greatest mechanism in the class of boundary homogeneous $\varepsilon$-DP mechanisms with
prescribed boundary values `m`. -/
theorem exists_isGreatestMechanism_isBoundaryHomogeneous (G : SimpleGraph D) (f : D → Rainbow V)
    {ε : ℝ} (hε : 0 ≤ ε) (m : Rainbow V → V → ℝ) (hm : ∀ c, IsProbDist (m c))
    (hfeas : ∃ M₀, IsDiscreteMarkovKernel M₀ ∧ IsPureDP G.Adj M₀ ε ∧
      IsBoundaryHomogeneous G f M₀ ∧ HasBoundaryDist G f M₀ m) :
    ∃ Mstar : D → V → ℝ, IsGreatestMechanism G f ε
      (fun M ↦ IsBoundaryHomogeneous G f M ∧ HasBoundaryDist G f M m) Mstar := by
  obtain ⟨M₀, hM₀k, hM₀dp, _, hM₀bnd⟩ := hfeas
  have hmax := isGreatestMechanism_optimalMechanism G f hε m hm ⟨M₀, hM₀k, hM₀dp, hM₀bnd⟩
  rw [isGreatestMechanism_iff] at hmax
  refine ⟨optimalMechanism G f ε m, ?_⟩
  rw [isGreatestMechanism_iff]
  exact ⟨hmax.1, hmax.2.1, ⟨hmax.2.2.1.isBoundaryHomogeneous, hmax.2.2.1⟩,
    fun M' hk hdp hS ↦ hmax.2.2.2 M' hk hdp hS.2⟩

private lemma isOptimalMechanism_congr {G : SimpleGraph D} {f : D → Rainbow V} {ε : ℝ}
    {S₁ S₂ : (D → V → ℝ) → Prop} (hiff : ∀ M, S₁ M ↔ S₂ M) {M : D → V → ℝ}
    (hopt : IsOptimalMechanism G f ε S₁ M) : IsOptimalMechanism G f ε S₂ M := by
  rw [isOptimalMechanism_iff] at hopt ⊢
  exact ⟨hopt.1, hopt.2.1, (hiff M).mp hopt.2.2.1,
    fun M' hk hdp hS hdom ↦ hopt.2.2.2 M' hk hdp ((hiff M').mpr hS) hdom⟩

/-- Theorem 2 uniqueness: for any rainbow graph $(G, f)$,
$\varepsilon \ge 0$, and boundary distribution family `m`, at most one mechanism is optimal among
$\varepsilon$-DP mechanisms satisfying `HasBoundaryDist G f · m`. -/
theorem unique_optimal_boundaryHomogeneous (G : SimpleGraph D) (f : D → Rainbow V) {ε : ℝ}
    (hε : 0 ≤ ε) (m : Rainbow V → V → ℝ) {M₁ M₂ : D → V → ℝ}
    (h₁ : IsOptimalMechanism G f ε (fun M ↦ HasBoundaryDist G f M m) M₁)
    (h₂ : IsOptimalMechanism G f ε (fun M ↦ HasBoundaryDist G f M m) M₂) : M₁ = M₂ := by
  classical
  by_cases hD : Nonempty D
  · obtain ⟨d₀⟩ := hD
    have h₁' := (isOptimalMechanism_iff G f ε _ M₁).mp h₁; obtain ⟨v₀⟩ := (h₁'.1 d₀).nonempty
    let m' : Rainbow V → V → ℝ := fun c ↦
      if (regionBoundary G f c).Nonempty then m c else ({v₀} : Set V).indicator 1
    have hm' : ∀ c, IsProbDist (m' c) := fun c ↦ by
      dsimp only [m']; split_ifs with hne
      · obtain ⟨d, hd⟩ := hne
        rw [← (hasBoundaryDist_iff _ _ _ _).mp h₁'.2.2.1 c d hd]; exact h₁'.1 d
      · exact isProbDist_indicator_singleton v₀
    have hiff : ∀ M : D → V → ℝ, HasBoundaryDist G f M m ↔ HasBoundaryDist G f M m' := by
      intro M; simp only [hasBoundaryDist_iff]
      exact forall₂_congr fun c d ↦ forall_congr' fun hd ↦ by
        have hne : (regionBoundary G f c).Nonempty := ⟨d, hd⟩; simp [m', hne]
    have h₁m := isOptimalMechanism_congr hiff h₁; have h₂m := isOptimalMechanism_congr hiff h₂
    have hmax := isGreatestMechanism_optimalMechanism G f hε m' hm'
      ⟨M₁, h₁'.1, h₁'.2.1, (hiff M₁).mp h₁'.2.2.1⟩
    exact (h₁m.eq_of_isGreatestMechanism hmax).trans (h₂m.eq_of_isGreatestMechanism hmax).symm
  · rw [not_nonempty_iff] at hD; ext d; exact False.elim (hD.false d)

/-- Theorem 2 uniqueness stated explicitly with `IsBoundaryHomogeneous`: at most one boundary
homogeneous $\varepsilon$-DP mechanism with prescribed boundary values `m` is optimal. -/
theorem unique_optimal_isBoundaryHomogeneous (G : SimpleGraph D) (f : D → Rainbow V) {ε : ℝ}
    (hε : 0 ≤ ε) (m : Rainbow V → V → ℝ) {M₁ M₂ : D → V → ℝ}
    (h₁ : IsOptimalMechanism G f ε
      (fun M ↦ IsBoundaryHomogeneous G f M ∧ HasBoundaryDist G f M m) M₁)
    (h₂ : IsOptimalMechanism G f ε
      (fun M ↦ IsBoundaryHomogeneous G f M ∧ HasBoundaryDist G f M m) M₂) : M₁ = M₂ :=
  unique_optimal_boundaryHomogeneous G f hε m
    (isOptimalMechanism_congr (fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.isBoundaryHomogeneous, h⟩⟩) h₁)
    (isOptimalMechanism_congr (fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.isBoundaryHomogeneous, h⟩⟩) h₂)

end UniqueOptimalMechanism

end Papers.arxiv_2202_03974
