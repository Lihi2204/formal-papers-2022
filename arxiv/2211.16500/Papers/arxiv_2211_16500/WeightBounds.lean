module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Wu, "A sharp leading order
   asymptotic of the diameter of a long range percolation graph", arXiv:2211.16500,
   https://arxiv.org/abs/2211.16500. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16500.Model
public import Papers.arxiv_2211_16500.Elementary

/-!
# Site Weights and Conditional Boundary-Growth Bounds on $[N]^d$

This module develops the site-weight statistic $\rho(y, S)$, rigorous nearest-neighbor vs.
exponential conditional expectation bounds for $|\partial B_{m+1}(U)|$ given $\mathbf{B}_m(U)$,
sharp logarithmic upper and lower estimates for $\rho(x, V)$ (together with counterexamples to
the unguarded $\log |V|$ upper bound at $|V| = 1$ and the unguarded exponential identity when
nearest neighbors connect with probability $1$), and the iterative conditional growth bounds.

## Main declarations

- `Papers.arxiv_2211_16500.siteWeight`, `Papers.arxiv_2211_16500.sum_siteWeight_comm`:
  site weight $\rho(y, S) = \sum_{x \in S,\, x \neq y} \beta / \|x - y\|_1^d$ and its symmetry.
- `Papers.arxiv_2211_16500.sum_of_prob_counterexample`,
  `Papers.arxiv_2211_16500.sum_one_sub_exp_neg_siteWeight_le_cond_expectation`,
  `Papers.arxiv_2211_16500.cond_expectation_le_nn_add_sum_siteWeight`: sharp lower and upper
  bounds on $\mathbb{E}[|\partial B_{m+1}(U)| \mid \mathbf{B}_m(U) = s]$ accounting for
  probability-$1$ nearest-neighbor edges.
- `Papers.arxiv_2211_16500.weight_estimate_counterexample`,
  `Papers.arxiv_2211_16500.siteWeight_le_mul_log_card_add_one`,
  `Papers.arxiv_2211_16500.siteWeight_le_mul_log_of_two_le`,
  `Papers.arxiv_2211_16500.mul_log_div_card_compl_le_siteWeight`: sharp logarithmic upper and
  lower bounds on `siteWeight β x V` and a counterexample at $|V| = 1$.
- `Papers.arxiv_2211_16500.prob_iterate_upper`, `Papers.arxiv_2211_16500.prob_iterate_mul`,
  `Papers.arxiv_2211_16500.prob_iterate`: iterative conditional expectation growth bounds.

## Source correspondence

- `LRP_arxiv_preprint.tex` (Section ):
  - Site weight definition and :
    `Papers.arxiv_2211_16500.siteWeight`, `Papers.arxiv_2211_16500.sum_siteWeight_comm`,
    `Papers.arxiv_2211_16500.sum_of_prob_counterexample`,
    `Papers.arxiv_2211_16500.sum_one_sub_exp_neg_siteWeight_le_cond_expectation`,
    `Papers.arxiv_2211_16500.cond_expectation_le_nn_add_sum_siteWeight`.
  - : `Papers.arxiv_2211_16500.weight_estimate_counterexample`,
    `Papers.arxiv_2211_16500.siteWeight_le_mul_log_card_add_one`,
    `Papers.arxiv_2211_16500.siteWeight_le_mul_log_of_two_le`,
    `Papers.arxiv_2211_16500.mul_log_div_card_compl_le_siteWeight`.
  - , :
    `Papers.arxiv_2211_16500.prob_iterate_upper`, `Papers.arxiv_2211_16500.prob_iterate_mul`,
    `Papers.arxiv_2211_16500.prob_iterate`.

## Formalization Notes

- On , `Papers.arxiv_2211_16500.sum_of_prob_counterexample` records that
  for $d = 1, N = 2, \beta = 1$ and $U = \{0\}$, nearest-neighbor edges have probability $1$ rather
  than $1 - e^{-\beta}$, so exact equality with
  $\sum_{y \notin B_m} (1 - e^{-\rho(y, \partial B_m)})$ does not hold;
  `sum_one_sub_exp_neg_siteWeight_le_cond_expectation` and
  `cond_expectation_le_nn_add_sum_siteWeight` provide the valid two-sided bounds.
- On , `Papers.arxiv_2211_16500.weight_estimate_counterexample` records
  that $\rho(x, V) \le C \log |V|$ fails at $|V| = 1$ when $x \notin V$ is adjacent to the unique
  site in $V$; `siteWeight_le_mul_log_card_add_one`, `siteWeight_le_mul_log_of_two_le`, and
  `mul_log_div_card_compl_le_siteWeight` give the repaired bounds (with explicit
  $V^c \neq \emptyset$ for the lower bound).
-/

@[expose] public section

namespace Papers.arxiv_2211_16500

open MeasureTheory Filter
open scoped ProbabilityTheory ENNReal

/-! ### Site weight $\rho(y, S)$ and summation symmetry -/

section SiteWeight

/-- Weight $\rho(y, S) = \sum_{x \in S,\, x \neq y} \beta / \|x - y\|_1^d$ of a site
$y \in [N]^d$ relative to a subset $S \subseteq [N]^d$. -/
noncomputable def siteWeight {d N : ℕ} (β : ℝ) (y : BoxVertex d N)
    (S : Finset (BoxVertex d N)) : ℝ :=
  ∑ x ∈ S.filter (· ≠ y), β / (boxL1Dist x y : ℝ) ^ d

/-- Definitional unfolding of `siteWeight`. -/
lemma siteWeight_def {d N : ℕ} (β : ℝ) (y : BoxVertex d N) (S : Finset (BoxVertex d N)) :
    siteWeight β y S = ∑ x ∈ S.filter (· ≠ y), β / (boxL1Dist x y : ℝ) ^ d := rfl

/-- For $\beta \ge 0$, `siteWeight β y S` is nonnegative. -/
lemma siteWeight_nonneg {d N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (y : BoxVertex d N)
    (S : Finset (BoxVertex d N)) :
    0 ≤ siteWeight β y S :=
  Finset.sum_nonneg fun x _ ↦ div_nonneg hβ (pow_nonneg (Nat.cast_nonneg (boxL1Dist x y)) d)

/-- Weight relative to the empty set vanishes. -/
@[simp, grind =]
lemma siteWeight_empty {d N : ℕ} (β : ℝ) (y : BoxVertex d N) :
    siteWeight β y ∅ = 0 := by
  simp [siteWeight_def]

/-- Weight relative to the singleton `{y}` vanishes. -/
@[simp, grind =]
lemma siteWeight_singleton_self {d N : ℕ} (β : ℝ) (y : BoxVertex d N) :
    siteWeight β y {y} = 0 := by
  rw [siteWeight_def, Finset.filter_singleton]
  simp

/-- Weight relative to `{x}` for $x \neq y$ equals $\beta / \|x - y\|_1^d$. -/
@[simp, grind =]
lemma siteWeight_singleton_of_ne {d N : ℕ} (β : ℝ) {x y : BoxVertex d N} (hxy : x ≠ y) :
    siteWeight β y {x} = β / (boxL1Dist x y : ℝ) ^ d := by
  rw [siteWeight_def, Finset.filter_singleton]
  split_ifs
  simp

/-- Monotonicity of `siteWeight β y S` in `S` for $\beta \ge 0$. -/
lemma siteWeight_mono {d N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (y : BoxVertex d N)
    {S T : Finset (BoxVertex d N)} (hST : S ⊆ T) :
    siteWeight β y S ≤ siteWeight β y T := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hST) ?_
  intro x _ _
  exact div_nonneg hβ (pow_nonneg (Nat.cast_nonneg (boxL1Dist x y)) d)

/-- When $y \notin S$, `siteWeight β y S` sums over all $x \in S$ without filtering. -/
lemma siteWeight_eq_sum_of_notMem {d N : ℕ} (β : ℝ) {y : BoxVertex d N}
    {S : Finset (BoxVertex d N)} (hy : y ∉ S) :
    siteWeight β y S = ∑ x ∈ S, β / (boxL1Dist x y : ℝ) ^ d := by
  rw [siteWeight_def, Finset.filter_true_of_mem]
  intro x hx hxy
  exact hy (hxy ▸ hx)

/-- Summation symmetry for `siteWeight`:
$\sum_{y \in T} \rho(y, S) = \sum_{x \in S} \rho(x, T)$. -/
theorem sum_siteWeight_comm {d N : ℕ} (β : ℝ) (S T : Finset (BoxVertex d N)) :
    ∑ y ∈ T, siteWeight β y S = ∑ x ∈ S, siteWeight β x T := by
  simp_rw [siteWeight_def, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    simp [hxy, hyx, boxL1Dist_comm x y]

end SiteWeight

/-! ### Nearest-neighbor vs. exponential bounds on $\mathbb{E}[|\partial B_{m+1}| \mid
\mathbf{B}_m]$ -/

section ConditionalExpectationWeightBounds

/-- Counterexample showing that the unadjusted identity
$\mathbb{E}[|\partial B_1(\{0\})| \mid \mathbf{B}_0] =
\sum_{y \neq 0} (1 - \exp(-\rho(y, \{0\})))$ fails for $d = 1, N = 2, \beta = 1$, because the
nearest-neighbor edge $\{0, 1\}$ has probability $1$ rather than $1 - e^{-1}$. -/
theorem sum_of_prob_counterexample :
    let U : Finset (BoxVertex 1 2) := {0}
    let s : DisjointState 1 2 := ⟨∅, U, Finset.disjoint_empty_left U⟩
    ∫ ω, ((graphBoundary ω 1 U).card : ℝ)
        ∂(lrpMeasure 1 2 1 zero_lt_one)[|{ω | ballProcess ω 0 U = s}] ≠
      ∑ y ∈ (Uᶜ : Finset (BoxVertex 1 2)), (1 - Real.exp (-siteWeight 1 y U)) := by
  intro U s
  have huniv : {ω : LRPConfig 1 2 | ballProcess ω 0 U = s} = Set.univ := by
    ext ω; simp [s]
  have hs : lrpMeasure 1 2 1 zero_lt_one {ω | ballProcess ω 0 U = s} ≠ 0 := by
    rw [huniv, measure_univ]; exact one_ne_zero
  rw [integral_card_graphBoundary_succ_cond_eq_exp zero_lt_one 0 U s hs]
  have hunion : s.explored ∪ s.boundary = U := by simp [s]
  have hbd : s.boundary = U := rfl
  rw [hunion, hbd]
  let v1 : BoxVertex 1 2 := fun _ ↦ 1
  let v2 : BoxVertex 1 2 := fun _ ↦ 2
  have hv12 : v1 ≠ v2 := by
    intro h; have h0 := congr_fun h 0; exact absurd h0 (by decide)
  have hcompl : (Uᶜ : Finset (BoxVertex 1 2)) = {v1, v2} := by
    ext y
    simp only [U, Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · intro hy
      have h0 : y 0 ≠ (0 : Fin 3) := fun h0 ↦ hy (funext fun i ↦ Fin.fin_one_eq_zero i ▸ h0)
      have hy_lt : (y 0 : ℕ) < 3 := (y 0).isLt
      have hy_ne0 : (y 0 : ℕ) ≠ 0 := fun h ↦ h0 (Fin.ext h)
      rcases (by omega : (y 0 : ℕ) = 1 ∨ (y 0 : ℕ) = 2) with h1 | h2
      · left; ext i; rw [Fin.fin_one_eq_zero i]; simpa [v1] using h1
      · right; ext i; rw [Fin.fin_one_eq_zero i]; simpa [v2] using h2
    · rintro (rfl | rfl) h0
      · have := congr_fun h0 0; exact absurd this (by decide)
      · have := congr_fun h0 0; exact absurd this (by decide)
  have hd01 : boxL1Dist (0 : BoxVertex 1 2) v1 = 1 := by
    have : (boxL1Dist (0 : BoxVertex 1 2) v1 : ℤ) = 1 := by
      rw [natCast_boxL1Dist]; simp [v1]
    exact_mod_cast this
  have hd02 : boxL1Dist (0 : BoxVertex 1 2) v2 = 2 := by
    have : (boxL1Dist (0 : BoxVertex 1 2) v2 : ℤ) = 2 := by
      rw [natCast_boxL1Dist]; simp [v2]
    exact_mod_cast this
  have hne01 : (0 : BoxVertex 1 2) ≠ v1 := by
    intro h; have := congr_arg (boxL1Dist (0 : BoxVertex 1 2)) h; simp [hd01] at this
  have hne02 : (0 : BoxVertex 1 2) ≠ v2 := by
    intro h; have := congr_arg (boxL1Dist (0 : BoxVertex 1 2)) h; simp [hd02] at this
  rw [hcompl, Finset.sum_pair hv12, Finset.sum_pair hv12]
  simp only [U, Finset.prod_singleton, siteWeight_singleton_of_ne _ hne01,
    siteWeight_singleton_of_ne _ hne02, hd01, hd02, pow_one, Nat.cast_one, Nat.cast_ofNat,
    div_one, ↓reduceIte, sub_zero, ne_eq, OfNat.ofNat_ne_one]
  intro hEq
  have hexp : Real.exp (-1 : ℝ) = 0 := by linarith
  exact (Real.exp_pos (-1 : ℝ)).ne' hexp

/-- Unconditional lower bound on the conditional expectation of $|\partial B_{m+1}(U)|$ given
$\mathbf{B}_m(U) = s$: every nearest-neighbor edge has closure probability $0 \le e^{-\beta}$, so
$\sum_{y \notin B_m} (1 - e^{-\rho(y, \partial B_m)}) \le
\mathbb{E}[|\partial B_{m+1}(U)| \mid \mathbf{B}_m(U) = s]$. -/
theorem sum_one_sub_exp_neg_siteWeight_le_cond_expectation {d N : ℕ} {β : ℝ} (hβ : 0 < β)
    (m : ℕ) (U : Finset (BoxVertex d N)) (s : DisjointState d N)
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0) :
    ∑ y ∈ (s.explored ∪ s.boundary)ᶜ, (1 - Real.exp (-siteWeight β y s.boundary)) ≤
      ∫ ω, ((graphBoundary ω (m + 1) U).card : ℝ)
        ∂(lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}] := by
  rw [integral_card_graphBoundary_succ_cond_eq_exp hβ m U s hs]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  have hy_not : y ∉ s.boundary := fun hmem ↦ Finset.mem_compl.mp hy (Finset.mem_union_right _ hmem)
  rw [siteWeight_eq_sum_of_notMem β hy_not, neg_eq_neg_one_mul, Finset.mul_sum, Real.exp_sum]
  refine sub_le_sub_left ?_ 1
  refine Finset.prod_le_prod₀ (fun x _ ↦ by split_ifs <;> positivity) fun x _ ↦ ?_
  rw [neg_one_mul, neg_div]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

private lemma card_filter_exists_boxL1Dist_eq_one_le {d N : ℕ} (T S : Finset (BoxVertex d N)) :
    (T.filter fun y ↦ ∃ x ∈ S, boxL1Dist x y = 1).card ≤ 2 * d * S.card := by
  classical
  let A := T.filter fun y ↦ ∃ x ∈ S, boxL1Dist x y = 1
  have hsub : A.image boxToInt ⊆
      S.biUnion fun x ↦ SimpleGraph.intLatticeNeighbors (boxToInt x) := by
    intro z hz
    obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨x, hxS, h1⟩ := (Finset.mem_filter.mp hyA).2
    refine Finset.mem_biUnion.mpr ⟨x, hxS, SimpleGraph.mem_intLatticeNeighbors.mpr ?_⟩
    exact SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mpr h1
  calc
    A.card = (A.image boxToInt).card := (Finset.card_image_of_injective A boxToInt_injective).symm
    _ ≤ (S.biUnion fun x ↦ SimpleGraph.intLatticeNeighbors (boxToInt x)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ x ∈ S, (SimpleGraph.intLatticeNeighbors (boxToInt x)).card := Finset.card_biUnion_le
    _ = ∑ _x ∈ S, 2 * d := by simp
    _ = 2 * d * S.card := by simp [mul_comm]

/-- Unconditional upper bound on the conditional expectation of $|\partial B_{m+1}(U)|$ given
$\mathbf{B}_m(U) = s$, accounting for the at most $2d |\partial B_m|$ nearest-neighbor sites:
$\mathbb{E}[|\partial B_{m+1}(U)| \mid \mathbf{B}_m(U) = s] \le
2d |\partial B_m| + \sum_{y \notin B_m} \rho(y, \partial B_m)$. -/
theorem cond_expectation_le_nn_add_sum_siteWeight {d N : ℕ} {β : ℝ} (hβ : 0 < β)
    (m : ℕ) (U : Finset (BoxVertex d N)) (s : DisjointState d N)
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0) :
    ∫ ω, ((graphBoundary ω (m + 1) U).card : ℝ)
        ∂(lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}] ≤
      (2 * d : ℝ) * s.boundary.card +
        ∑ y ∈ (s.explored ∪ s.boundary)ᶜ, siteWeight β y s.boundary := by
  classical
  rw [integral_card_graphBoundary_succ_cond_eq_exp hβ m U s hs]
  let T : Finset (BoxVertex d N) := (s.explored ∪ s.boundary)ᶜ
  let p : BoxVertex d N → Prop := fun y ↦ ∃ x ∈ s.boundary, boxL1Dist x y = 1
  let f : BoxVertex d N → ℝ := fun y ↦
    1 - ∏ x ∈ s.boundary,
      if boxL1Dist x y = 1 then (0 : ℝ) else Real.exp (-β / (boxL1Dist x y : ℝ) ^ d)
  rw [← Finset.sum_filter_add_sum_filter_not T p f]
  have h1 : ∑ y ∈ T.filter p, f y ≤ (2 * d : ℝ) * s.boundary.card := by
    have hle1 : ∀ y ∈ T.filter p, f y ≤ 1 := fun y _ ↦
      sub_le_self 1 (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    calc
      ∑ y ∈ T.filter p, f y ≤ ∑ _y ∈ T.filter p, (1 : ℝ) := Finset.sum_le_sum hle1
      _ = ((T.filter p).card : ℝ) := by simp
      _ ≤ ((2 * d * s.boundary.card : ℕ) : ℝ) :=
          Nat.cast_le.mpr (card_filter_exists_boxL1Dist_eq_one_le T s.boundary)
      _ = (2 * d : ℝ) * s.boundary.card := by push_cast; ring
  have h2 : ∑ y ∈ T.filter (fun y ↦ ¬p y), f y ≤ ∑ y ∈ T, siteWeight β y s.boundary := by
    calc
      ∑ y ∈ T.filter (fun y ↦ ¬p y), f y
        ≤ ∑ y ∈ T.filter (fun y ↦ ¬p y), siteWeight β y s.boundary := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          obtain ⟨hyT, hnot⟩ := Finset.mem_filter.mp hy
          have hy_not : y ∉ s.boundary := fun hmem ↦
            Finset.mem_compl.mp hyT (Finset.mem_union_right _ hmem)
          have hno1 : ∀ x ∈ s.boundary, boxL1Dist x y ≠ 1 := fun x hx h1 ↦ hnot ⟨x, hx, h1⟩
          have hprod : ∏ x ∈ s.boundary,
              (if boxL1Dist x y = 1 then (0 : ℝ) else Real.exp (-β / (boxL1Dist x y : ℝ) ^ d)) =
              Real.exp (-siteWeight β y s.boundary) := by
            have hprod_eq : ∏ x ∈ s.boundary,
                (if boxL1Dist x y = 1 then (0 : ℝ) else Real.exp (-β / (boxL1Dist x y : ℝ) ^ d)) =
                ∏ x ∈ s.boundary, Real.exp (-β / (boxL1Dist x y : ℝ) ^ d) :=
              Finset.prod_congr rfl fun x hx ↦ by
                split_ifs with h1
                · exact absurd h1 (hno1 x hx)
                · rfl
            rw [hprod_eq, ← Real.exp_sum, siteWeight_eq_sum_of_notMem β hy_not,
              ← Finset.sum_neg_distrib]
            refine congrArg Real.exp (Finset.sum_congr rfl fun x _ ↦ ?_)
            ring
          change f y ≤ siteWeight β y s.boundary
          simp only [f, hprod]
          exact (elementary_exp_bounds (siteWeight_nonneg hβ.le y s.boundary)).2
      _ ≤ ∑ y ∈ T, siteWeight β y s.boundary :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ T)
            (fun y _ _ ↦ siteWeight_nonneg hβ.le y s.boundary)
  exact add_le_add h1 h2

end ConditionalExpectationWeightBounds

/-! ### Site-weight upper and lower logarithmic estimates -/

section WeightEstimates

/-- Counterexample showing that $\rho(x, V) \le C \log |V|$ fails when $|V| = 1$ and the unique
site of $V$ is an $\ell_1$ nearest neighbor of $x \notin V$. -/
theorem weight_estimate_counterexample {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β)
    (C : ℝ) :
    ∃ x : BoxVertex d N, ∃ V : Finset (BoxVertex d N),
      V.Nonempty ∧ Vᶜ.Nonempty ∧ C * Real.log (V.card : ℝ) < siteWeight β x V := by
  let i0 : Fin d := ⟨0, hd⟩
  let x : BoxVertex d N := 0
  let y : BoxVertex d N := fun i ↦ if i = i0 then ⟨1, by omega⟩ else 0
  have hdxy : boxL1Dist x y = 1 := by
    have hcast : (boxL1Dist x y : ℤ) = 1 := by
      rw [natCast_boxL1Dist, Finset.sum_eq_single i0]
      · simp [x, y]
      · intro j _ hj; simp [x, y, hj]
      · intro hi0; exact False.elim (hi0 (Finset.mem_univ i0))
    exact_mod_cast hcast
  have hxy : y ≠ x := by
    intro hEq
    have hdist : boxL1Dist x y = 0 := by rw [hEq, boxL1Dist_self]
    omega
  refine ⟨x, {y}, Finset.singleton_nonempty y, ⟨x, by simp [hxy.symm]⟩, ?_⟩
  rw [siteWeight_singleton_of_ne β hxy, boxL1Dist_comm, hdxy]
  simp [hβ]

private lemma card_intLInfBall_eq (d r : ℕ) (c : Fin d → ℤ) :
    (Combinatorics.Grid.intLInfBall c r).card = (2 * r + 1) ^ d := by
  rw [Combinatorics.Grid.intLInfBall_def, Fintype.card_piFinset]
  have hcard : ∀ i : Fin d, (Finset.Icc (c i - (r : ℤ)) (c i + (r : ℤ))).card = 2 * r + 1 := by
    intro i
    rw [Int.card_Icc]
    omega
  simp [hcard]

private lemma nat_pow_sub_pow_le (a b d : ℕ) (hba : b ≤ a) :
    a ^ d - b ^ d ≤ (a - b) * d * a ^ (d - 1) := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hid : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by
      have hpow1 : b ^ k ≤ a ^ k := Nat.pow_le_pow_left hba k
      have hpow2 : b ^ (k + 1) ≤ a ^ (k + 1) := Nat.pow_le_pow_left hba (k + 1)
      zify [hba, hpow1, hpow2]
      ring
    rw [hid]
    rcases k with _ | k'
    · simp
    · rw [Nat.add_sub_cancel] at ih
      calc
        (a - b) * a ^ (k' + 1) + b * (a ^ (k' + 1) - b ^ (k' + 1))
          ≤ (a - b) * a ^ (k' + 1) + a * ((a - b) * (k' + 1) * a ^ k') := by
              gcongr
        _ = (a - b) * (k' + 1 + 1) * a ^ (k' + 1) := by
              rw [show a ^ (k' + 1) = a * a ^ k' from pow_succ' a k']
              ring

private lemma card_intLInfSphere_le (d : ℕ) {r : ℕ} (hr : 1 ≤ r) (c : Fin d → ℤ) :
    (Combinatorics.Grid.intLInfSphere c r).card ≤ 2 * d * (2 * r + 1) ^ (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Combinatorics.Grid.intLInfSphere_eq_sdiff,
    Finset.card_sdiff_of_subset (Combinatorics.Grid.intLInfBall_mono c (Nat.le_succ k)),
    card_intLInfBall_eq, card_intLInfBall_eq]
  have hle := nat_pow_sub_pow_le (2 * (k + 1) + 1) (2 * k + 1) d (by omega)
  have hdiff : 2 * (k + 1) + 1 - (2 * k + 1) = 2 := by omega
  rw [hdiff] at hle
  exact hle

private lemma card_filter_boxLInfDist_eq_le (d N r : ℕ) (hr : 1 ≤ r) (x : BoxVertex d N) :
    (Finset.univ.filter fun y : BoxVertex d N ↦ boxLInfDist x y = r).card ≤
      2 * d * (2 * r + 1) ^ (d - 1) := by
  let S := Finset.univ.filter fun y : BoxVertex d N ↦ boxLInfDist x y = r
  have hsub : S.image boxToInt ⊆ Combinatorics.Grid.intLInfSphere (boxToInt x) r := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact Combinatorics.Grid.mem_intLInfSphere.mpr (Finset.mem_filter.mp hy).2
  calc
    S.card = (S.image boxToInt).card := (Finset.card_image_of_injective S boxToInt_injective).symm
    _ ≤ (Combinatorics.Grid.intLInfSphere (boxToInt x) r).card := Finset.card_le_card hsub
    _ ≤ 2 * d * (2 * r + 1) ^ (d - 1) := card_intLInfSphere_le d hr (boxToInt x)

/-- Repaired general upper bound on site weight valid for all box sizes $N \in \mathbb{N}$:
$\rho(x, V) \le C \log(|V| + 1)$ for a constant $C = C(\beta, d) > 0$. -/
theorem siteWeight_le_mul_log_card_add_one {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ (N : ℕ) (x : BoxVertex d N) (V : Finset (BoxVertex d N)),
      siteWeight β x V ≤ C * Real.log ((V.card : ℝ) + 1) := by
  let K : ℝ := 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1)
  let C : ℝ := β * (K * (1 / Real.log 2 + 1) + 1 / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_pos : 0 < K := by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun N x V ↦ ?_⟩
  let S : Finset (BoxVertex d N) := V.filter (· ≠ x)
  let m : ℕ := S.card
  change siteWeight β x V ≤ C * Real.log ((V.card : ℝ) + 1)
  rw [siteWeight_def]
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp hm0
    rw [show V.filter (· ≠ x) = S from rfl, hS0, Finset.sum_empty]
    have hlog_nonneg : 0 ≤ Real.log ((V.card : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) V.card])
    exact mul_nonneg hC_pos.le hlog_nonneg
  · have hm_le_V : m ≤ V.card := Finset.card_filter_le V (· ≠ x)
    have hm_ge1 : 1 ≤ m := hm_pos
    let p : BoxVertex d N → Prop := fun y ↦ boxLInfDist x y ≤ m
    let f : BoxVertex d N → ℝ := fun y ↦ β / (boxL1Dist y x : ℝ) ^ d
    change ∑ y ∈ S, f y ≤ C * Real.log ((V.card : ℝ) + 1)
    rw [← Finset.sum_filter_add_sum_filter_not S p f]
    have hfar : ∑ y ∈ S.filter (fun y ↦ ¬p y), f y ≤ β := by
      have hterm : ∀ y ∈ S.filter (fun y ↦ ¬p y), f y ≤ β / ((m : ℝ) + 1) := by
        intro y hy
        have hnot : m < boxLInfDist x y := Nat.lt_of_not_ge (Finset.mem_filter.mp hy).2
        have hm1_le : (m : ℝ) + 1 ≤ (boxL1Dist y x : ℝ) := by
          have : m + 1 ≤ boxL1Dist y x :=
            hnot.trans_le ((boxLInfDist_comm x y).symm ▸ boxLInfDist_le_boxL1Dist y x)
          exact_mod_cast this
        have hpow_ge : (m : ℝ) + 1 ≤ (boxL1Dist y x : ℝ) ^ d := by
          calc
            (m : ℝ) + 1 = ((m : ℝ) + 1) ^ 1 := (pow_one _).symm
            _ ≤ ((m : ℝ) + 1) ^ d := pow_le_pow_right₀ (by linarith) hd
            _ ≤ (boxL1Dist y x : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hm1_le d
        exact div_le_div_of_nonneg_left hβ.le (by positivity) hpow_ge
      calc
        ∑ y ∈ S.filter (fun y ↦ ¬p y), f y
          ≤ ∑ _y ∈ S.filter (fun y ↦ ¬p y), (β / ((m : ℝ) + 1)) := Finset.sum_le_sum hterm
        _ = ((S.filter (fun y ↦ ¬p y)).card : ℝ) * (β / ((m : ℝ) + 1)) := by simp
        _ ≤ (m : ℝ) * (β / ((m : ℝ) + 1)) := by
            gcongr; exact Nat.cast_le.mpr (Finset.card_filter_le S _)
        _ ≤ β := by
            have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            rw [mul_div_assoc', div_le_iff₀ hm1_pos]
            nlinarith [hβ.le]
    have hnear : ∑ y ∈ S.filter p, f y ≤ β * K * (1 + Real.log (m : ℝ)) := by
      have hmaps : ∀ y ∈ S.filter p, boxLInfDist x y ∈ Finset.Icc 1 m := by
        intro y hy
        obtain ⟨hyS, hyp⟩ := Finset.mem_filter.mp hy
        have hy_ne : y ≠ x := (Finset.mem_filter.mp hyS).2
        have hpos : 0 < boxLInfDist x y := boxLInfDist_pos_iff.mpr hy_ne.symm
        exact Finset.mem_Icc.mpr ⟨hpos, hyp⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hshell : ∀ r ∈ Finset.Icc 1 m,
          ∑ y ∈ (S.filter p).filter (fun y ↦ boxLInfDist x y = r), f y ≤
            β * K * ((1 : ℝ) / r) := by
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
        have hterm : ∀ y ∈ (S.filter p).filter (fun y ↦ boxLInfDist x y = r),
            f y ≤ β / (r : ℝ) ^ d := by
          intro y hy
          have hdist : boxLInfDist x y = r := (Finset.mem_filter.mp hy).2
          have hle : (r : ℝ) ^ d ≤ (boxL1Dist y x : ℝ) ^ d := by
            gcongr
            exact_mod_cast hdist ▸ (boxLInfDist_comm x y ▸ boxLInfDist_le_boxL1Dist y x)
          exact div_le_div_of_nonneg_left hβ.le (pow_pos hr_pos d) hle
        have hcard_le : (((S.filter p).filter (fun y ↦ boxLInfDist x y = r)).card : ℝ) ≤
            2 * (d : ℝ) * (2 * (r : ℝ) + 1) ^ (d - 1) := by
          have hsub : (S.filter p).filter (fun y ↦ boxLInfDist x y = r) ⊆
              Finset.univ.filter fun y : BoxVertex d N ↦ boxLInfDist x y = r :=
            fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩
          have hc : ((S.filter p).filter (fun y ↦ boxLInfDist x y = r)).card ≤
              2 * d * (2 * r + 1) ^ (d - 1) :=
            (Finset.card_le_card hsub).trans (card_filter_boxLInfDist_eq_le d N r hr1 x)
          exact_mod_cast hc
        have h3r : (2 * (r : ℝ) + 1) ^ (d - 1) ≤ (3 : ℝ) ^ (d - 1) * (r : ℝ) ^ (d - 1) := by
          rw [← mul_pow]
          gcongr
          linarith [show (1 : ℝ) ≤ r by exact_mod_cast hr1]
        have hpow_div : (r : ℝ) ^ (d - 1) / (r : ℝ) ^ d = (1 : ℝ) / r := by
          have hr_pow : (r : ℝ) * (r : ℝ) ^ (d - 1) = (r : ℝ) ^ d := by
            rw [← pow_succ', Nat.sub_add_cancel hd]
          rw [← hr_pow]
          field_simp [hr_pos.ne']
        calc
          ∑ y ∈ (S.filter p).filter (fun y ↦ boxLInfDist x y = r), f y
            ≤ ∑ _y ∈ (S.filter p).filter (fun y ↦ boxLInfDist x y = r), (β / (r : ℝ) ^ d) :=
                Finset.sum_le_sum hterm
          _ = (((S.filter p).filter (fun y ↦ boxLInfDist x y = r)).card : ℝ) *
                (β / (r : ℝ) ^ d) := by simp
          _ ≤ (2 * (d : ℝ) * ((3 : ℝ) ^ (d - 1) * (r : ℝ) ^ (d - 1))) *
                (β / (r : ℝ) ^ d) := by
                gcongr
                exact hcard_le.trans (by gcongr)
          _ = β * K * ((r : ℝ) ^ (d - 1) / (r : ℝ) ^ d) := by
                simp only [K]; ring
          _ = β * K * ((1 : ℝ) / r) := by rw [hpow_div]
      calc
        ∑ r ∈ Finset.Icc 1 m,
            ∑ y ∈ (S.filter p).filter (fun y ↦ boxLInfDist x y = r), f y
          ≤ ∑ r ∈ Finset.Icc 1 m, β * K * ((1 : ℝ) / r) := Finset.sum_le_sum hshell
        _ = β * K * ∑ r ∈ Finset.Icc 1 m, (1 : ℝ) / r := by rw [Finset.mul_sum]
        _ ≤ β * K * (1 + Real.log (m : ℝ)) := by
            gcongr; exact sum_inv_Icc_le_one_add_log hm_ge1
    have hlogV_ge : Real.log 2 ≤ Real.log ((V.card : ℝ) + 1) := by
      apply Real.log_le_log (by norm_num)
      have : (2 : ℝ) ≤ (V.card : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ V.card + 1)
      exact this
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log ((V.card : ℝ) + 1) := by
      apply Real.log_le_log (Nat.cast_pos.mpr hm_pos)
      exact_mod_cast (by omega : m ≤ V.card + 1)
    have h1_le : 1 ≤ (1 / Real.log 2) * Real.log ((V.card : ℝ) + 1) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2_pos, one_mul]; exact hlogV_ge
    calc
      ∑ y ∈ S.filter p, f y + ∑ y ∈ S.filter (fun y ↦ ¬p y), f y
        ≤ β * K * (1 + Real.log (m : ℝ)) + β := add_le_add hnear hfar
      _ ≤ β * K * ((1 / Real.log 2) * Real.log ((V.card : ℝ) + 1) + Real.log ((V.card : ℝ) + 1)) +
            β * ((1 / Real.log 2) * Real.log ((V.card : ℝ) + 1)) := by
          gcongr
          simpa using mul_le_mul_of_nonneg_left h1_le hβ.le
      _ = C * Real.log ((V.card : ℝ) + 1) := by simp only [C]; ring

/-- Uniform logarithmic upper bound on `siteWeight β x V` for $N \ge 2$:
$\rho(x, V) \le C \log N$ for a constant $C = C(\beta, d) > 0$. -/
theorem siteWeight_le_mul_log_of_two_le {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ N ≥ 2, ∀ (x : BoxVertex d N) (V : Finset (BoxVertex d N)),
      siteWeight β x V ≤ C * Real.log N := by
  obtain ⟨C0, hC0_pos, hbound⟩ := siteWeight_le_mul_log_card_add_one hd hβ
  refine ⟨(2 * (d : ℝ) + 1) * C0, by positivity, fun N hN x V ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hcard : V.card ≤ (N + 1) ^ d := by
    simpa [card_boxVertex] using Finset.card_le_univ V
  have hpow : (N + 1 : ℝ) ^ d + 1 ≤ (N : ℝ) ^ (2 * d + 1) := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN1_le_N2 : (N + 1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have h1 : (N + 1 : ℝ) ^ d ≤ ((N : ℝ) ^ 2) ^ d := pow_le_pow_left₀ (by positivity) hN1_le_N2 d
    have h2 : ((N : ℝ) ^ 2) ^ d = (N : ℝ) ^ (2 * d) := by rw [← pow_mul]
    have h3 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * d) := one_le_pow₀ (by linarith)
    calc
      (N + 1 : ℝ) ^ d + 1 ≤ (N : ℝ) ^ (2 * d) + (N : ℝ) ^ (2 * d) := by linarith
      _ = 2 * (N : ℝ) ^ (2 * d) := by ring
      _ ≤ (N : ℝ) * (N : ℝ) ^ (2 * d) := by gcongr
      _ = (N : ℝ) ^ (2 * d + 1) := by rw [pow_succ']
  have hlog : Real.log ((V.card : ℝ) + 1) ≤ (2 * (d : ℝ) + 1) * Real.log N := by
    calc
      Real.log ((V.card : ℝ) + 1)
        ≤ Real.log ((N : ℝ) ^ (2 * d + 1)) := by
            apply Real.log_le_log (by positivity)
            have hcardR : (V.card : ℝ) + 1 ≤ (N + 1 : ℝ) ^ d + 1 := by
              exact_mod_cast Nat.add_le_add_right hcard 1
            exact hcardR.trans hpow
      _ = ((2 * d + 1 : ℕ) : ℝ) * Real.log N := Real.log_pow (N : ℝ) (2 * d + 1)
      _ = (2 * (d : ℝ) + 1) * Real.log N := by push_cast; ring
  calc
    siteWeight β x V ≤ C0 * Real.log ((V.card : ℝ) + 1) := hbound N x V
    _ ≤ C0 * ((2 * (d : ℝ) + 1) * Real.log N) := mul_le_mul_of_nonneg_left hlog hC0_pos.le
    _ = ((2 * (d : ℝ) + 1) * C0) * Real.log N := by ring

private lemma card_filter_boxLInfDist_le_ge {d N R : ℕ} (hRN : R ≤ N) (x : BoxVertex d N) :
    (R + 1) ^ d ≤ (Finset.univ.filter fun y : BoxVertex d N ↦ boxLInfDist x y ≤ R).card := by
  let g : (Fin d → Fin (R + 1)) → BoxVertex d N := fun k i ↦
    if h : (x i : ℕ) + R ≤ N then ⟨(x i : ℕ) + (k i : ℕ), by have := (k i).isLt; omega⟩
    else ⟨N - R + (k i : ℕ), by have := (k i).isLt; omega⟩
  have hinj : Function.Injective g := by
    intro k₁ k₂ hEq
    ext i
    have hi := congr_fun hEq i
    dsimp [g] at hi
    split_ifs at hi with h
    · have := Fin.mk.inj hi; omega
    · have := Fin.mk.inj hi; omega
  have hsub : Finset.univ.image g ⊆
      Finset.univ.filter fun y : BoxVertex d N ↦ boxLInfDist x y ≤ R := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, boxLInfDist_le_iff.mpr fun i ↦ ?_⟩
    have hval : (g k i : ℕ) =
        if (x i : ℕ) + R ≤ N then (x i : ℕ) + (k i : ℕ) else N - R + (k i : ℕ) := by
      dsimp [g]
      split_ifs <;> rfl
    rw [boxToInt_apply, boxToInt_apply, hval]
    split_ifs with h
    · have hk := (k i).isLt; omega
    · have hk := (k i).isLt; have hx := (x i).isLt; omega
  calc
    (R + 1) ^ d = Fintype.card (Fin d → Fin (R + 1)) := by simp
    _ = (Finset.univ.image g).card := (Finset.card_image_of_injective Finset.univ hinj).symm
    _ ≤ (Finset.univ.filter fun y : BoxVertex d N ↦ boxLInfDist x y ≤ R).card :=
        Finset.card_le_card hsub

private lemma telescoping_inv_pow {d r N : ℕ} (hr : 1 ≤ r) (hRN : r ≤ N) :
    ∑ k ∈ Finset.Icc r (N - 1),
        ((1 : ℝ) / (k : ℝ) ^ d - 1 / ((k + 1 : ℕ) : ℝ) ^ d) =
      1 / (r : ℝ) ^ d - 1 / (N : ℝ) ^ d := by
  induction N, hRN using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
  | succ k hk ih =>
    have hk_ge1 : 1 ≤ k := le_trans hr hk
    have htop : Finset.Icc r (k + 1 - 1) = Finset.Icc r ((k - 1) + 1) := by congr 1; omega
    rw [htop, Finset.sum_Icc_succ_top (by omega : r ≤ (k - 1) + 1)]
    have hcast : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk_ge1
    have hcast1 : ((k - 1 + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast congrArg (· + 1) (Nat.sub_add_cancel hk_ge1)
    rw [hcast, hcast1, ih]
    ring

private lemma inv_pow_sub_inv_succ_pow_ge {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (d : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ d) ≤
      (1 : ℝ) / (k : ℝ) ^ d - 1 / ((k + 1 : ℕ) : ℝ) ^ d := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h0_le : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hbern : 1 + (d : ℝ) * (1 / (k : ℝ)) ≤ (1 + 1 / (k : ℝ)) ^ d :=
    one_add_mul_le_pow (by linarith) d
  have hratio : (1 + 1 / (k : ℝ)) ^ d = ((k + 1 : ℕ) : ℝ) ^ d / (k : ℝ) ^ d := by
    rw [← div_pow]
    congr 1
    push_cast
    field_simp [hk_pos.ne']
  rw [hratio] at hbern
  have hk_pow : (k : ℝ) * (k : ℝ) ^ (d - 1) = (k : ℝ) ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hmul : (k : ℝ) ^ d + (d : ℝ) * (k : ℝ) ^ (d - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ d := by
    have hkd : (k : ℝ) ^ d * (1 / (k : ℝ)) = (k : ℝ) ^ (d - 1) := by
      rw [← hk_pow]
      field_simp [hk_pos.ne']
    have hprod := mul_le_mul_of_nonneg_left hbern (pow_nonneg hk_pos.le d)
    rw [mul_div_cancel₀ _ (pow_ne_zero d hk_pos.ne')] at hprod
    calc
      (k : ℝ) ^ d + (d : ℝ) * (k : ℝ) ^ (d - 1)
        = (k : ℝ) ^ d + (d : ℝ) * ((k : ℝ) ^ d * (1 / (k : ℝ))) := by rw [hkd]
      _ = (k : ℝ) ^ d * (1 + (d : ℝ) * (1 / (k : ℝ))) := by ring
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ d := hprod
  have hden_pos : (0 : ℝ) < (k : ℝ) ^ d * ((k + 1 : ℕ) : ℝ) ^ d := by positivity
  have hdiv := div_le_div_of_nonneg_right (show (d : ℝ) * (k : ℝ) ^ (d - 1) ≤
      ((k + 1 : ℕ) : ℝ) ^ d - (k : ℝ) ^ d by linarith) hden_pos.le
  have hlhs : (d : ℝ) * (k : ℝ) ^ (d - 1) / ((k : ℝ) ^ d * ((k + 1 : ℕ) : ℝ) ^ d) =
      (d : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ d) := by
    rw [← hk_pow]
    field_simp [hk_pos.ne', hk1_pos.ne']
  have hrhs : (((k + 1 : ℕ) : ℝ) ^ d - (k : ℝ) ^ d) / ((k : ℝ) ^ d * ((k + 1 : ℕ) : ℝ) ^ d) =
      (1 : ℝ) / (k : ℝ) ^ d - 1 / ((k + 1 : ℕ) : ℝ) ^ d := by
    field_simp [hk_pos.ne', hk1_pos.ne']
  linarith

/-- Sharp logarithmic lower bound on `siteWeight β x V` for any nonempty proper complement
$V^c \neq \emptyset$:
$c \log(N^d / |V^c|) \le \rho(x, V)$ for a constant $c = c(\beta, d) > 0$. -/
theorem mul_log_div_card_compl_le_siteWeight {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ c > 0, ∀ N ≥ 1, ∀ (x : BoxVertex d N) (V : Finset (BoxVertex d N)),
      Vᶜ.Nonempty →
      c * Real.log ((N : ℝ) ^ d / ((Vᶜ).card : ℝ)) ≤ siteWeight β x V := by
  let T : ℕ := 2 ^ (2 * d + 4)
  let c : ℝ := β / ((T : ℝ) * (d : ℝ) ^ d)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun N hN x V hVc ↦ ?_⟩
  let M : ℕ := (Vᶜ).card
  have hM_pos : 1 ≤ M := Finset.Nonempty.card_pos hVc
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hN) d
  let S : Finset (BoxVertex d N) := V.filter (· ≠ x)
  have hsite_ge_S : (S.card : ℝ) * (β / ((d : ℝ) * N) ^ d) ≤ siteWeight β x V := by
    rw [siteWeight_def]
    have hterm : ∀ y ∈ S, β / ((d : ℝ) * N) ^ d ≤ β / (boxL1Dist y x : ℝ) ^ d := by
      intro y hy
      have hy_ne : y ≠ x := (Finset.mem_filter.mp hy).2
      have hpos : 0 < boxL1Dist y x := boxL1Dist_pos_iff.mpr hy_ne
      have hle : (boxL1Dist y x : ℝ) ^ d ≤ ((d : ℝ) * N) ^ d := by
        gcongr; exact_mod_cast boxL1Dist_le y x
      exact div_le_div_of_nonneg_left hβ.le (pow_pos (Nat.cast_pos.mpr hpos) d) hle
    calc
      (S.card : ℝ) * (β / ((d : ℝ) * N) ^ d) = ∑ _y ∈ S, (β / ((d : ℝ) * N) ^ d) := by simp
      _ ≤ ∑ y ∈ S, β / (boxL1Dist y x : ℝ) ^ d := Finset.sum_le_sum hterm
  rcases le_or_gt (N ^ d) M with hMN | hlt
  · have hratio_le : (N : ℝ) ^ d / (M : ℝ) ≤ 1 :=
      (div_le_one hM_real_pos).mpr (by exact_mod_cast hMN)
    have hlog_nonpos : Real.log ((N : ℝ) ^ d / (M : ℝ)) ≤ 0 :=
      Real.log_nonpos (by positivity) hratio_le
    exact (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hlog_nonpos).trans
      (siteWeight_nonneg hβ.le x V)
  · by_cases hTM : N ^ d ≤ T * M
    · have hS_ge_sub : (N : ℝ) ^ d - (M : ℝ) ≤ S.card := by
        have hV_M : V.card + M = (N + 1) ^ d := by
          simp [M]
        have hV_S : V.card ≤ S.card + 1 := by
          have hsub : V ⊆ insert x S := by
            intro y hy
            by_cases hyx : y = x
            · subst hyx; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy, hyx⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le x S)
        have hN1 : N ^ d + 1 ≤ (N + 1) ^ d := by
          have hlt1 : N ^ d < (N + 1) ^ d := Nat.pow_lt_pow_left (Nat.lt_succ_self N) (by omega)
          omega
        have hnat : N ^ d ≤ S.card + M := by omega
        have : (N : ℝ) ^ d ≤ (S.card : ℝ) + M := by exact_mod_cast hnat
        linarith
      have hlog_le : Real.log ((N : ℝ) ^ d / (M : ℝ)) ≤
          (T : ℝ) * (((N : ℝ) ^ d - (M : ℝ)) / (N : ℝ) ^ d) := by
        have hsub1 := Real.log_le_sub_one_of_pos (div_pos hNd_pos hM_real_pos)
        have hdiff_nonneg : 0 ≤ (N : ℝ) ^ d - (M : ℝ) := by
          have : (M : ℝ) < (N : ℝ) ^ d := by exact_mod_cast hlt
          linarith
        have hTM_real : (N : ℝ) ^ d ≤ (T : ℝ) * (M : ℝ) := by exact_mod_cast hTM
        have hstep : ((N : ℝ) ^ d - (M : ℝ)) / (M : ℝ) ≤
            (T : ℝ) * (((N : ℝ) ^ d - (M : ℝ)) / (N : ℝ) ^ d) := by
          rw [mul_div_assoc', div_le_div_iff₀ hM_real_pos hNd_pos]
          nlinarith
        calc
          Real.log ((N : ℝ) ^ d / (M : ℝ)) ≤ (N : ℝ) ^ d / (M : ℝ) - 1 := hsub1
          _ = ((N : ℝ) ^ d - (M : ℝ)) / (M : ℝ) := by field_simp [hM_real_pos.ne']
          _ ≤ (T : ℝ) * (((N : ℝ) ^ d - (M : ℝ)) / (N : ℝ) ^ d) := hstep
      have hsite_ge : (β / (d : ℝ) ^ d) * (((N : ℝ) ^ d - (M : ℝ)) / (N : ℝ) ^ d) ≤
          siteWeight β x V := by
        calc
          (β / (d : ℝ) ^ d) * (((N : ℝ) ^ d - (M : ℝ)) / (N : ℝ) ^ d)
            = ((N : ℝ) ^ d - (M : ℝ)) * (β / ((d : ℝ) * N) ^ d) := by rw [mul_pow]; ring
          _ ≤ (S.card : ℝ) * (β / ((d : ℝ) * N) ^ d) := by gcongr
          _ ≤ siteWeight β x V := hsite_ge_S
      calc
        c * Real.log ((N : ℝ) ^ d / (M : ℝ))
          ≤ c * ((T : ℝ) * (((N : ℝ) ^ d - (M : ℝ)) / (N : ℝ) ^ d)) :=
              mul_le_mul_of_nonneg_left hlog_le hc_pos.le
        _ = (β / (d : ℝ) ^ d) * (((N : ℝ) ^ d - (M : ℝ)) / (N : ℝ) ^ d) := by
            have hT_ne : (T : ℝ) ≠ 0 := by positivity
            simp only [c]; field_simp [hT_ne]
        _ ≤ siteWeight β x V := hsite_ge
    · have hTM_lt : T * M < N ^ d := Nat.lt_of_not_ge hTM
      have hT_ge : 64 ≤ T := by
        calc
          64 = 2 ^ 6 := by norm_num
          _ ≤ 2 ^ (2 * d + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      have hN2 : 2 ≤ N := by
        by_contra! hN1
        have hN_eq : N = 1 := by omega
        subst hN_eq
        simp only [one_pow] at hTM_lt
        nlinarith
      have h2M1_lt : 2 * (M + 1) < N ^ d := by
        have h64M : 64 * M ≤ T * M := Nat.mul_le_mul_right M hT_ge
        omega
      have hex : ∃ r : ℕ, 2 * (M + 1) ≤ (r + 1) ^ d :=
        ⟨N, le_trans h2M1_lt.le (Nat.pow_le_pow_left (Nat.le_succ N) d)⟩
      classical
      let R : ℕ := Nat.find hex
      have hR_spec : 2 * (M + 1) ≤ (R + 1) ^ d := Nat.find_spec hex
      have hR_pos : 1 ≤ R := by
        by_contra! hR0
        have hR_eq : R = 0 := by omega
        rw [hR_eq, zero_add, one_pow] at hR_spec
        omega
      have hR_min : R ^ d < 2 * (M + 1) := by
        have hltR : R - 1 < R := Nat.sub_lt hR_pos one_pos
        have hnot := Nat.find_min hex hltR
        rw [Nat.sub_add_cancel hR_pos] at hnot
        exact Nat.lt_of_not_ge hnot
      have hRN : R ≤ N := by
        have hlt_pow : R ^ d < N ^ d := hR_min.trans h2M1_lt
        by_contra! hNR
        exact absurd (Nat.pow_le_pow_left hNR.le d) (not_le_of_gt hlt_pow)
      have hR1_pow : (R + 1) ^ d < 2 ^ (d + 2) * M := by
        have hR1_le : R + 1 ≤ 2 * R := by omega
        have h4M : 2 * (M + 1) ≤ 4 * M := by omega
        calc
          (R + 1) ^ d ≤ (2 * R) ^ d := Nat.pow_le_pow_left hR1_le d
          _ = 2 ^ d * R ^ d := mul_pow 2 R d
          _ < 2 ^ d * (2 * (M + 1)) := Nat.mul_lt_mul_of_pos_left hR_min (by positivity)
          _ ≤ 2 ^ d * (4 * M) := Nat.mul_le_mul_left (2 ^ d) h4M
          _ = 2 ^ (d + 2) * M := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← mul_assoc, ← pow_add]
      let g : ℕ → ℝ := fun k ↦ (1 : ℝ) / (k : ℝ) ^ d - 1 / ((k + 1 : ℕ) : ℝ) ^ d
      have hg_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ g k := fun k hk ↦ by
        have := inv_pow_sub_inv_succ_pow_ge hd hk
        exact (by positivity : (0 : ℝ) ≤ (d : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ d)).trans this
      have hsum_step1 : (β / (d : ℝ) ^ d) * ∑ y ∈ S, (1 : ℝ) / (boxLInfDist x y : ℝ) ^ d ≤
          siteWeight β x V := by
        rw [siteWeight_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun y hy ↦ ?_
        have hy_ne : y ≠ x := (Finset.mem_filter.mp hy).2
        have hinf_pos : 0 < boxLInfDist x y := boxLInfDist_pos_iff.mpr hy_ne.symm
        have h1_le : (boxL1Dist y x : ℝ) ^ d ≤ ((d : ℝ) * (boxLInfDist x y : ℝ)) ^ d := by
          gcongr
          exact_mod_cast (boxLInfDist_comm x y ▸ boxL1Dist_le_mul_boxLInfDist y x)
        rw [mul_pow] at h1_le
        calc
          (β / (d : ℝ) ^ d) * ((1 : ℝ) / (boxLInfDist x y : ℝ) ^ d)
            = β / ((d : ℝ) ^ d * (boxLInfDist x y : ℝ) ^ d) := by ring
          _ ≤ β / (boxL1Dist y x : ℝ) ^ d :=
              div_le_div_of_nonneg_left hβ.le
                (pow_pos (Nat.cast_pos.mpr (boxL1Dist_pos_iff.mpr hy_ne)) d) h1_le
      have hsum_step2 : ∑ k ∈ Finset.Icc R (N - 1),
            ((S.filter fun y ↦ boxLInfDist x y ≤ k).card : ℝ) * g k ≤
          ∑ y ∈ S, (1 : ℝ) / (boxLInfDist x y : ℝ) ^ d := by
        have htele : ∑ y ∈ S, ∑ k ∈ Finset.Icc (boxLInfDist x y) (N - 1), g k ≤
            ∑ y ∈ S, (1 : ℝ) / (boxLInfDist x y : ℝ) ^ d := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hy_ne : y ≠ x := (Finset.mem_filter.mp hy).2
          have hr1 : 1 ≤ boxLInfDist x y := boxLInfDist_pos_iff.mpr hy_ne.symm
          rw [telescoping_inv_pow hr1 (boxLInfDist_le x y)]
          exact sub_le_self _ (by positivity)
        have hswap : ∑ y ∈ S, ∑ k ∈ Finset.Icc (boxLInfDist x y) (N - 1), g k =
            ∑ k ∈ Finset.Icc 1 (N - 1),
              ((S.filter fun y ↦ boxLInfDist x y ≤ k).card : ℝ) * g k := by
          have hfilter : ∀ y ∈ S, ∑ k ∈ Finset.Icc (boxLInfDist x y) (N - 1), g k =
              ∑ k ∈ Finset.Icc 1 (N - 1), if boxLInfDist x y ≤ k then g k else 0 := by
            intro y hy
            have hy_ne : y ≠ x := (Finset.mem_filter.mp hy).2
            have hr1 : 1 ≤ boxLInfDist x y := boxLInfDist_pos_iff.mpr hy_ne.symm
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
              fun _ _ ↦ rfl
          rw [Finset.sum_congr rfl hfilter, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hsub : Finset.Icc R (N - 1) ⊆ Finset.Icc 1 (N - 1) :=
          Finset.Icc_subset_Icc hR_pos le_rfl
        have hdrop : ∑ k ∈ Finset.Icc R (N - 1),
              ((S.filter fun y ↦ boxLInfDist x y ≤ k).card : ℝ) * g k ≤
            ∑ k ∈ Finset.Icc 1 (N - 1),
              ((S.filter fun y ↦ boxLInfDist x y ≤ k).card : ℝ) * g k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦
            mul_nonneg (Nat.cast_nonneg _) (hg_nonneg k (Finset.mem_Icc.mp hk).1)
        exact hdrop.trans (hswap ▸ htele)
      have hsum_step3 : ((d : ℝ) / 2) * Real.log ((N + 1 : ℝ) / (R + 1 : ℝ)) ≤
          ∑ k ∈ Finset.Icc R (N - 1),
            ((S.filter fun y ↦ boxLInfDist x y ≤ k).card : ℝ) * g k := by
        have hterm : ∀ k ∈ Finset.Icc R (N - 1),
            ((d : ℝ) / 2) * ((1 : ℝ) / (k + 1 : ℝ)) ≤
              ((S.filter fun y ↦ boxLInfDist x y ≤ k).card : ℝ) * g k := by
          intro k hk
          obtain ⟨hRk, hkN⟩ := Finset.mem_Icc.mp hk
          have hk1 : 1 ≤ k := hR_pos.trans hRk
          have hkN' : k ≤ N := hkN.trans (Nat.sub_le N 1)
          let Bk := Finset.univ.filter fun y : BoxVertex d N ↦ boxLInfDist x y ≤ k
          have hBk_card : (k + 1) ^ d ≤ Bk.card := card_filter_boxLInfDist_le_ge hkN' x
          have hBk_sub : Bk ⊆ insert x (Vᶜ ∪ S.filter fun y ↦ boxLInfDist x y ≤ k) := by
            intro y hy
            by_cases hyx : y = x
            · subst hyx; exact Finset.mem_insert_self _ _
            · by_cases hyV : y ∈ V
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyV, hyx⟩,
                    (Finset.mem_filter.mp hy).2⟩))
              · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                  (Finset.mem_compl.mpr hyV))
          have hnat_bound : Bk.card ≤ 1 + M + (S.filter fun y ↦ boxLInfDist x y ≤ k).card :=
            (Finset.card_le_card hBk_sub).trans
              ((Finset.card_insert_le _ _).trans
                (Nat.add_le_add_right (Nat.add_comm _ _ ▸ Finset.card_union_le _ _) 1 |>.trans
                  (by omega)))
          have hk1_pow : 2 * (M + 1) ≤ (k + 1) ^ d :=
            hR_spec.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hRk 1) d)
          have hSk_ge : ((k + 1 : ℕ) : ℝ) ^ d / 2 ≤
              ((S.filter fun y ↦ boxLInfDist x y ≤ k).card : ℝ) := by
            have h1 : (2 * (M + 1) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hk1_pow
            have h2 : ((k + 1 : ℕ) : ℝ) ^ d ≤ 1 + (M : ℝ) +
                ((S.filter fun y ↦ boxLInfDist x y ≤ k).card : ℝ) := by
              exact_mod_cast hBk_card.trans hnat_bound
            linarith
          have hg_k := inv_pow_sub_inv_succ_pow_ge hd hk1
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          calc
            ((d : ℝ) / 2) * ((1 : ℝ) / (k + 1 : ℝ))
              ≤ ((d : ℝ) / 2) * ((1 : ℝ) / (k : ℝ)) := by
                  gcongr; linarith
            _ = (((k + 1 : ℕ) : ℝ) ^ d / 2) * ((d : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ d)) := by
                  push_cast; field_simp [hk_pos.ne', hk1_pos.ne']
            _ ≤ ((S.filter fun y ↦ boxLInfDist x y ≤ k).card : ℝ) * g k := by
                  exact mul_le_mul hSk_ge hg_k (by positivity) (Nat.cast_nonneg _)
        calc
          ((d : ℝ) / 2) * Real.log ((N + 1 : ℝ) / (R + 1 : ℝ))
            ≤ ((d : ℝ) / 2) * ∑ k ∈ Finset.Icc R (N - 1), (1 : ℝ) / (k + 1) := by
                gcongr; exact log_div_le_sum_inv_succ_Icc hR_pos hRN
          _ = ∑ k ∈ Finset.Icc R (N - 1), ((d : ℝ) / 2) * ((1 : ℝ) / (k + 1 : ℝ)) := by
                rw [Finset.mul_sum]
          _ ≤ ∑ k ∈ Finset.Icc R (N - 1),
                ((S.filter fun y ↦ boxLInfDist x y ≤ k).card : ℝ) * g k :=
                Finset.sum_le_sum hterm
      have hlog_cmp : (1 / (2 * (d : ℝ))) * Real.log ((N : ℝ) ^ d / (M : ℝ)) ≤
          Real.log ((N + 1 : ℝ) / (R + 1 : ℝ)) := by
        have hR1_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
        have hX_gt : ((2 : ℝ) ^ (d + 2)) ^ 2 < (N : ℝ) ^ d / (M : ℝ) := by
          have hT_eq : ((T : ℕ) : ℝ) = ((2 : ℝ) ^ (d + 2)) ^ 2 := by
            simp only [T]; push_cast; rw [← pow_mul]; ring_nf
          rw [← hT_eq, lt_div_iff₀ hM_real_pos]
          exact_mod_cast hTM_lt
        have hlog_sq : Real.log ((2 : ℝ) ^ (d + 2)) ≤
            (1 / 2 : ℝ) * Real.log ((N : ℝ) ^ d / (M : ℝ)) := by
          have hpow2 := Real.log_le_log (by positivity) hX_gt.le
          rw [Real.log_pow] at hpow2
          push_cast at hpow2
          linarith
        have hpow_cmp : (N : ℝ) ^ d / ((2 : ℝ) ^ (d + 2) * (M : ℝ)) ≤
            ((N : ℝ) / ((R : ℝ) + 1)) ^ d := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          have hR1_real : ((R : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ (d + 2) * (M : ℝ) := by
            exact_mod_cast hR1_pow.le
          exact mul_le_mul_of_nonneg_left hR1_real hNd_pos.le
        have hlog_pow : Real.log ((N : ℝ) ^ d / ((2 : ℝ) ^ (d + 2) * (M : ℝ))) ≤
            (d : ℝ) * Real.log ((N + 1 : ℝ) / (R + 1 : ℝ)) := by
          calc
            Real.log ((N : ℝ) ^ d / ((2 : ℝ) ^ (d + 2) * (M : ℝ)))
              ≤ Real.log (((N : ℝ) / ((R : ℝ) + 1)) ^ d) :=
                  Real.log_le_log (by positivity) hpow_cmp
            _ = (d : ℝ) * Real.log ((N : ℝ) / ((R : ℝ) + 1)) := Real.log_pow _ d
            _ ≤ (d : ℝ) * Real.log ((N + 1 : ℝ) / (R + 1 : ℝ)) := by
                  gcongr; linarith
        have hlog_split : Real.log ((N : ℝ) ^ d / ((2 : ℝ) ^ (d + 2) * (M : ℝ))) =
            Real.log ((N : ℝ) ^ d / (M : ℝ)) - Real.log ((2 : ℝ) ^ (d + 2)) := by
          rw [show (N : ℝ) ^ d / ((2 : ℝ) ^ (d + 2) * (M : ℝ)) =
              ((N : ℝ) ^ d / (M : ℝ)) / (2 : ℝ) ^ (d + 2) by ring,
            Real.log_div (div_pos hNd_pos hM_real_pos).ne' (by positivity)]
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        rw [hlog_split] at hlog_pow
        rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
        linarith
      have hlog_pos : 0 ≤ Real.log ((N : ℝ) ^ d / (M : ℝ)) :=
        Real.log_nonneg ((one_le_div hM_real_pos).mpr (by exact_mod_cast hlt.le))
      have hc_le : c ≤ β / (4 * (d : ℝ) ^ d) := by
        have h4T : (4 : ℝ) ≤ T := by
          have : 4 ≤ T := (by norm_num : 4 ≤ 64).trans hT_ge
          exact_mod_cast this
        simp only [c]
        gcongr
      calc
        c * Real.log ((N : ℝ) ^ d / (M : ℝ))
          ≤ (β / (4 * (d : ℝ) ^ d)) * Real.log ((N : ℝ) ^ d / (M : ℝ)) :=
              mul_le_mul_of_nonneg_right hc_le hlog_pos
        _ = (β / (d : ℝ) ^ d) * ((d : ℝ) / 2) *
              ((1 / (2 * (d : ℝ))) * Real.log ((N : ℝ) ^ d / (M : ℝ))) := by
              have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hd_ne]; ring
        _ ≤ (β / (d : ℝ) ^ d) * ((d : ℝ) / 2) * Real.log ((N + 1 : ℝ) / (R + 1 : ℝ)) := by
              gcongr
        _ = (β / (d : ℝ) ^ d) * (((d : ℝ) / 2) * Real.log ((N + 1 : ℝ) / (R + 1 : ℝ))) := by ring
        _ ≤ (β / (d : ℝ) ^ d) * ∑ y ∈ S, (1 : ℝ) / (boxLInfDist x y : ℝ) ^ d := by
              gcongr
              exact hsum_step3.trans hsum_step2
        _ ≤ siteWeight β x V := hsum_step1

end WeightEstimates

/-! ### Iterative conditional boundary-growth bounds -/

section ProbIterate

/-- Uniform upper bound on the conditional expectation of $|\partial B_{m+1}(U)|$ given
$\mathbf{B}_m(U) = s$ for all $N \ge 2$, with $C = C(\beta, d)$ independent of $\alpha$:
$\mathbb{E}[|\partial B_{m+1}(U)| \mid \mathbf{B}_m(U) = s] \le C \log N \cdot |\partial B_m|$. -/
theorem prob_iterate_upper {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∃ N_star : ℕ, 2 ≤ N_star ∧
      ∀ N ≥ N_star, ∀ (m : ℕ) (U : Finset (BoxVertex d N)) (s : DisjointState d N),
        lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0 →
        ∫ ω, ((graphBoundary ω (m + 1) U).card : ℝ)
            ∂(lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}] ≤
          C * Real.log N * s.boundary.card := by
  obtain ⟨C0, hC0_pos, hsite⟩ := siteWeight_le_mul_log_of_two_le hd hβ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := (2 * (d : ℝ)) / Real.log 2 + C0
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, 2, le_rfl, fun N hN m U s hs ↦ ?_⟩
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hnn : (2 * (d : ℝ)) ≤ ((2 * (d : ℝ)) / Real.log 2) * Real.log N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    exact mul_le_mul_of_nonneg_left hlogN_ge (by positivity)
  have hcond := cond_expectation_le_nn_add_sum_siteWeight hβ m U s hs
  have hsum : ∑ y ∈ (s.explored ∪ s.boundary)ᶜ, siteWeight β y s.boundary ≤
      C0 * Real.log N * s.boundary.card := by
    rw [sum_siteWeight_comm]
    calc
      ∑ x ∈ s.boundary, siteWeight β x (s.explored ∪ s.boundary)ᶜ
        ≤ ∑ _x ∈ s.boundary, (C0 * Real.log N) :=
            Finset.sum_le_sum fun x _ ↦ hsite N hN x (s.explored ∪ s.boundary)ᶜ
      _ = C0 * Real.log N * s.boundary.card := by simp [mul_comm]
  calc
    ∫ ω, ((graphBoundary ω (m + 1) U).card : ℝ)
        ∂(lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]
      ≤ (2 * d : ℝ) * s.boundary.card +
          ∑ y ∈ (s.explored ∪ s.boundary)ᶜ, siteWeight β y s.boundary := hcond
    _ ≤ ((2 * (d : ℝ)) / Real.log 2) * Real.log N * s.boundary.card +
          C0 * Real.log N * s.boundary.card := by
          gcongr
    _ = C * Real.log N * s.boundary.card := by simp only [C]; ring

/-- Multiplicative form of the iterative conditional growth bounds: for $d \ge 1$ and $\beta > 0$,
there exist $C = C(\beta, d) > 0$ and $N_* = N_*(\beta, d) \ge 2$ such that for every
$\alpha \in (0, 1)$ there exists $c = c(\beta, d, \alpha) > 0$ satisfying
$c \log N \cdot |\partial B_m| \le \mathbb{E}[|\partial B_{m+1}(U)| \mid \mathbf{B}_m(U) = s]
\le C \log N \cdot |\partial B_m|$ whenever $|B_m| \le N^{\alpha d}$. -/
theorem prob_iterate_mul {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∃ N_star : ℕ, 2 ≤ N_star ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∃ c > 0,
        ∀ N ≥ N_star, ∀ (m : ℕ) (U : Finset (BoxVertex d N)) (s : DisjointState d N),
          lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0 →
          ((s.explored ∪ s.boundary).card : ℝ) ≤ (N : ℝ) ^ (α * (d : ℝ)) →
            c * Real.log N * s.boundary.card ≤
              ∫ ω, ((graphBoundary ω (m + 1) U).card : ℝ)
                ∂(lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}] ∧
            ∫ ω, ((graphBoundary ω (m + 1) U).card : ℝ)
              ∂(lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}] ≤
                C * Real.log N * s.boundary.card := by
  obtain ⟨C_up, hC_up_pos, N_star, hN_star, h_up⟩ := prob_iterate_upper hd hβ
  obtain ⟨C0, hC0_pos, hsite_up⟩ := siteWeight_le_mul_log_of_two_le hd hβ
  obtain ⟨c0, hc0_pos, hsite_lo⟩ := mul_log_div_card_compl_le_siteWeight hd hβ
  refine ⟨C_up, hC_up_pos, N_star, hN_star, fun α hα0 hα1 ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1α_pos : 0 < (1 - α) * (d : ℝ) := mul_pos (sub_pos.mpr hα1) hd_pos
  have hlog_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log2 : ∀ᶠ N : ℕ in atTop, 2 ≤ Real.log (N : ℝ) :=
    hlog_atTop.eventually_ge_atTop 2
  have hev_C0 : ∀ᶠ N : ℕ in atTop, 1 ≤ C0 * (Real.log (N : ℝ)) ^ 2 := by
    have hlim : Tendsto (fun N : ℕ ↦ C0 * (Real.log (N : ℝ)) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop hC0_pos (tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp hlog_atTop)
    exact hlim.eventually_ge_atTop 1
  have hev_const : ∀ᶠ N : ℕ in atTop,
      Real.log (2 * C0) / Real.log (N : ℝ) ≤ (1 - α) * (d : ℝ) / 4 := by
    have hlim : Tendsto (fun N : ℕ ↦ Real.log (2 * C0) / Real.log (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_atTop
    exact hlim.eventually_le_const (by linarith)
  have hev_loglog : ∀ᶠ N : ℕ in atTop,
      Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ≤ (1 - α) * (d : ℝ) / 8 :=
    tendsto_log_log_div_log_zero.eventually_le_const (by linarith)
  have hev_all : ∀ᶠ N : ℕ in atTop,
      max N_star 8 ≤ N ∧ 2 ≤ Real.log (N : ℝ) ∧ 1 ≤ C0 * (Real.log (N : ℝ)) ^ 2 ∧
        Real.log (2 * C0) / Real.log (N : ℝ) ≤ (1 - α) * (d : ℝ) / 4 ∧
        Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ≤ (1 - α) * (d : ℝ) / 8 :=
    (eventually_ge_atTop (max N_star 8)).and
      (hev_log2.and (hev_C0.and (hev_const.and hev_loglog)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_all
  have hN₁_ge_8 : 8 ≤ N₁ := le_trans (le_max_right N_star 8) (hN₁ N₁ le_rfl).1
  have hlogN₁_pos : 0 < Real.log (N₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₁))
  let c_big : ℝ := (1 / 4) * c0 * (1 - α) * (d : ℝ)
  let c_small : ℝ :=
    (1 - Real.exp (-β / ((d : ℝ) * (N₁ : ℝ)) ^ d)) / (((N₁ : ℝ) + 1) ^ d * Real.log (N₁ : ℝ))
  have hc_big_pos : 0 < c_big := by positivity
  have hc_small_pos : 0 < c_small := by
    have harg_neg : -β / ((d : ℝ) * (N₁ : ℝ)) ^ d < 0 := by
      rw [neg_div, neg_lt_zero]
      exact div_pos hβ (pow_pos (mul_pos hd_pos (by exact_mod_cast (by omega : 0 < N₁))) d)
    have hnum_pos : 0 < 1 - Real.exp (-β / ((d : ℝ) * (N₁ : ℝ)) ^ d) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr harg_neg)
    exact div_pos hnum_pos (mul_pos (by positivity) hlogN₁_pos)
  refine ⟨min c_big c_small, lt_min hc_big_pos hc_small_pos, fun N hN m U s hs hB_le ↦ ?_⟩
  refine ⟨?_, h_up N hN m U s hs⟩
  have hN2 : 2 ≤ N := hN_star.trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  by_cases hbd_empty : s.boundary = ∅
  · rw [hbd_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
    exact integral_nonneg fun ω ↦ Nat.cast_nonneg _
  · have hbd_ne : s.boundary.Nonempty := Finset.nonempty_iff_ne_empty.mpr hbd_empty
    by_cases hN_big : N₁ ≤ N
    · obtain ⟨_, hlogN_ge2, hC0_ge1, hconst_le, hloglog_le⟩ := hN₁ N hN_big
      let B : Finset (BoxVertex d N) := s.explored ∪ s.boundary
      let ω_N : ℝ := (Real.log (N : ℝ))⁻¹
      let V_m : Finset (BoxVertex d N) := Bᶜ.filter fun y ↦ siteWeight β y s.boundary < ω_N
      have hω_pos : 0 < ω_N := inv_pos.mpr hlogN_pos
      have h1ω_ge : (1 / 2 : ℝ) ≤ 1 - ω_N := by
        have hinv : ω_N ≤ 1 / 2 := by
          dsimp only [ω_N]
          rw [inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) hlogN_ge2
        linarith
      have hVc_ne : V_mᶜ.Nonempty := by
        obtain ⟨x, hx⟩ := hbd_ne
        refine ⟨x, Finset.mem_compl.mpr fun hxVm ↦ ?_⟩
        exact Finset.mem_compl.mp (Finset.mem_filter.mp hxVm).1 (Finset.mem_union_right _ hx)
      have hcompl_tail :
          ((Bᶜ \ V_m).card : ℝ) ≤ C0 * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (α * (d : ℝ)) := by
        have hsub_eq : Bᶜ \ V_m = Bᶜ.filter fun y ↦ ω_N ≤ siteWeight β y s.boundary := by
          ext y
          simp only [V_m, Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt]
          exact ⟨fun ⟨hyB, himp⟩ ↦ ⟨hyB, himp hyB⟩, fun ⟨hyB, hle⟩ ↦ ⟨hyB, fun _ ↦ hle⟩⟩
        have hmarkov : ((Bᶜ \ V_m).card : ℝ) * ω_N ≤
            ∑ y ∈ Bᶜ, siteWeight β y s.boundary := by
          calc
            ((Bᶜ \ V_m).card : ℝ) * ω_N
              = ∑ _y ∈ Bᶜ \ V_m, ω_N := by simp
            _ ≤ ∑ y ∈ Bᶜ \ V_m, siteWeight β y s.boundary := by
                refine Finset.sum_le_sum fun y hy ↦ ?_
                rw [hsub_eq] at hy
                exact (Finset.mem_filter.mp hy).2
            _ ≤ ∑ y ∈ Bᶜ, siteWeight β y s.boundary :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                  fun y _ _ ↦ siteWeight_nonneg hβ.le y s.boundary
        have hsum_bd : ∑ y ∈ Bᶜ, siteWeight β y s.boundary ≤
            C0 * Real.log (N : ℝ) * (s.boundary.card : ℝ) := by
          rw [sum_siteWeight_comm]
          calc
            ∑ x ∈ s.boundary, siteWeight β x Bᶜ
              ≤ ∑ _x ∈ s.boundary, (C0 * Real.log (N : ℝ)) :=
                  Finset.sum_le_sum fun x _ ↦ hsite_up N hN2 x Bᶜ
            _ = C0 * Real.log (N : ℝ) * (s.boundary.card : ℝ) := by simp [mul_comm]
        have hbd_le_B : (s.boundary.card : ℝ) ≤ (N : ℝ) ^ (α * (d : ℝ)) :=
          (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)).trans hB_le
        calc
          ((Bᶜ \ V_m).card : ℝ)
            = (((Bᶜ \ V_m).card : ℝ) * ω_N) * Real.log (N : ℝ) := by
                simp only [ω_N]; field_simp [hlogN_pos.ne']
          _ ≤ (C0 * Real.log (N : ℝ) * (s.boundary.card : ℝ)) * Real.log (N : ℝ) :=
                mul_le_mul_of_nonneg_right (hmarkov.trans hsum_bd) hlogN_pos.le
          _ = C0 * (Real.log (N : ℝ)) ^ 2 * (s.boundary.card : ℝ) := by ring
          _ ≤ C0 * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (α * (d : ℝ)) := by gcongr
      have hVc_card : ((V_mᶜ).card : ℝ) ≤
          (1 + C0 * (Real.log (N : ℝ)) ^ 2) * (N : ℝ) ^ (α * (d : ℝ)) := by
        have hsub : V_mᶜ ⊆ B ∪ (Bᶜ \ V_m) := by
          intro y hy
          by_cases hyB : y ∈ B
          · exact Finset.mem_union_left _ hyB
          · exact Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hyB, Finset.mem_compl.mp hy⟩)
        have hnat : (V_mᶜ).card ≤ B.card + (Bᶜ \ V_m).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        calc
          ((V_mᶜ).card : ℝ) ≤ (B.card : ℝ) + ((Bᶜ \ V_m).card : ℝ) := by exact_mod_cast hnat
          _ ≤ (N : ℝ) ^ (α * (d : ℝ)) + C0 * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (α * (d : ℝ)) :=
              add_le_add hB_le hcompl_tail
          _ = (1 + C0 * (Real.log (N : ℝ)) ^ 2) * (N : ℝ) ^ (α * (d : ℝ)) := by ring
      have hlog_err : Real.log (1 + C0 * (Real.log (N : ℝ)) ^ 2) ≤
          ((1 - α) * (d : ℝ) / 2) * Real.log (N : ℝ) := by
        have hle_2C0 : 1 + C0 * (Real.log (N : ℝ)) ^ 2 ≤ 2 * C0 * (Real.log (N : ℝ)) ^ 2 := by
          linarith
        have hlog_le : Real.log (1 + C0 * (Real.log (N : ℝ)) ^ 2) ≤
            Real.log (2 * C0) + 2 * Real.log (Real.log (N : ℝ)) := by
          calc
            Real.log (1 + C0 * (Real.log (N : ℝ)) ^ 2)
              ≤ Real.log (2 * C0 * (Real.log (N : ℝ)) ^ 2) :=
                  Real.log_le_log (by positivity) hle_2C0
            _ = Real.log (2 * C0) + Real.log ((Real.log (N : ℝ)) ^ 2) :=
                  Real.log_mul (by positivity) (by positivity)
            _ = Real.log (2 * C0) + 2 * Real.log (Real.log (N : ℝ)) := by
                  rw [Real.log_pow]; norm_num
        have h1 : Real.log (2 * C0) ≤ ((1 - α) * (d : ℝ) / 4) * Real.log (N : ℝ) :=
          (div_le_iff₀ hlogN_pos).mp hconst_le
        have h2 : Real.log (Real.log (N : ℝ)) ≤ ((1 - α) * (d : ℝ) / 8) * Real.log (N : ℝ) :=
          (div_le_iff₀ hlogN_pos).mp hloglog_le
        linarith
      have hlog_ratio : ((1 - α) * (d : ℝ) / 2) * Real.log (N : ℝ) ≤
          Real.log ((N : ℝ) ^ d / ((V_mᶜ).card : ℝ)) := by
        have hVc_pos : (0 : ℝ) < (V_mᶜ).card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hVc_ne)
        have hratio_ge : (N : ℝ) ^ ((1 - α) * (d : ℝ)) / (1 + C0 * (Real.log (N : ℝ)) ^ 2) ≤
            (N : ℝ) ^ d / ((V_mᶜ).card : ℝ) := by
          have hrpow_eq : (N : ℝ) ^ ((1 - α) * (d : ℝ)) =
              (N : ℝ) ^ (d : ℝ) / (N : ℝ) ^ (α * (d : ℝ)) := by
            rw [show (1 - α) * (d : ℝ) = (d : ℝ) - α * (d : ℝ) by ring, Real.rpow_sub hN_pos]
          rw [hrpow_eq, Real.rpow_natCast, div_div, mul_comm ((N : ℝ) ^ (α * (d : ℝ)))]
          exact div_le_div_of_nonneg_left (pow_nonneg hN_pos.le d) hVc_pos hVc_card
        calc
          ((1 - α) * (d : ℝ) / 2) * Real.log (N : ℝ)
            ≤ ((1 - α) * (d : ℝ)) * Real.log (N : ℝ) -
                Real.log (1 + C0 * (Real.log (N : ℝ)) ^ 2) := by linarith
          _ = Real.log ((N : ℝ) ^ ((1 - α) * (d : ℝ))) -
                Real.log (1 + C0 * (Real.log (N : ℝ)) ^ 2) := by
                rw [Real.log_rpow hN_pos]
          _ = Real.log ((N : ℝ) ^ ((1 - α) * (d : ℝ)) / (1 + C0 * (Real.log (N : ℝ)) ^ 2)) := by
                rw [Real.log_div (Real.rpow_pos_of_pos hN_pos _).ne' (by positivity)]
          _ ≤ Real.log ((N : ℝ) ^ d / ((V_mᶜ).card : ℝ)) :=
                Real.log_le_log (by positivity) hratio_ge
      have hsum_Vm :
          c_big * Real.log (N : ℝ) * (s.boundary.card : ℝ) ≤
            ∑ y ∈ V_m, (1 - Real.exp (-siteWeight β y s.boundary)) := by
        have hsite_Vm : ∀ y ∈ V_m,
            siteWeight β y s.boundary * (1 - ω_N) ≤
              1 - Real.exp (-siteWeight β y s.boundary) := fun y hy ↦
          mul_one_sub_le_one_sub_exp_neg (siteWeight_nonneg hβ.le y s.boundary)
            (Finset.mem_filter.mp hy).2.le
        calc
          c_big * Real.log (N : ℝ) * (s.boundary.card : ℝ)
            = (1 / 2 : ℝ) * ((s.boundary.card : ℝ) *
                (c0 * (((1 - α) * (d : ℝ) / 2) * Real.log (N : ℝ)))) := by
                simp only [c_big]; ring
          _ ≤ (1 - ω_N) * ∑ x ∈ s.boundary, siteWeight β x V_m := by
                refine mul_le_mul h1ω_ge ?_ (by positivity) (by linarith)
                rw [← nsmul_eq_mul, ← Finset.sum_const]
                refine Finset.sum_le_sum fun x _ ↦ ?_
                exact (mul_le_mul_of_nonneg_left hlog_ratio hc0_pos.le).trans
                  (hsite_lo N (by omega) x V_m hVc_ne)
          _ = ∑ y ∈ V_m, siteWeight β y s.boundary * (1 - ω_N) := by
                rw [← sum_siteWeight_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
          _ ≤ ∑ y ∈ V_m, (1 - Real.exp (-siteWeight β y s.boundary)) :=
                Finset.sum_le_sum hsite_Vm
      have hsub_Vm : ∑ y ∈ V_m, (1 - Real.exp (-siteWeight β y s.boundary)) ≤
          ∑ y ∈ Bᶜ, (1 - Real.exp (-siteWeight β y s.boundary)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Bᶜ) fun y _ _ ↦
          sub_nonneg.mpr
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (siteWeight_nonneg hβ.le y s.boundary)))
      calc
        min c_big c_small * Real.log (N : ℝ) * (s.boundary.card : ℝ)
          ≤ c_big * Real.log (N : ℝ) * (s.boundary.card : ℝ) := by
              gcongr; exact min_le_left c_big c_small
        _ ≤ ∑ y ∈ V_m, (1 - Real.exp (-siteWeight β y s.boundary)) := hsum_Vm
        _ ≤ ∑ y ∈ Bᶜ, (1 - Real.exp (-siteWeight β y s.boundary)) := hsub_Vm
        _ ≤ ∫ ω, ((graphBoundary ω (m + 1) U).card : ℝ)
              ∂(lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}] :=
            sum_one_sub_exp_neg_siteWeight_le_cond_expectation hβ m U s hs
    · have hN_lt : N < N₁ := Nat.lt_of_not_ge hN_big
      let B : Finset (BoxVertex d N) := s.explored ∪ s.boundary
      have hB_lt_univ : B.card < Fintype.card (BoxVertex d N) := by
        have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
        have hlt_rpow : (N : ℝ) ^ (α * (d : ℝ)) < (N : ℝ) ^ (d : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hN_gt1 (by nlinarith)
        have hlt_pow : (N : ℝ) ^ (d : ℝ) < (N + 1 : ℝ) ^ d := by
          rw [Real.rpow_natCast]
          exact pow_lt_pow_left₀ (by linarith) hN_pos.le (by omega)
        have hcardR : (B.card : ℝ) < ((N + 1) ^ d : ℕ) := by
          push_cast; exact hB_le.trans_lt (hlt_rpow.trans hlt_pow)
        rw [card_boxVertex]
        exact_mod_cast hcardR
      have hBc_ne : (Bᶜ).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hBc0
        have := Finset.card_add_card_compl B
        rw [hBc0, Finset.card_empty, add_zero] at this
        omega
      obtain ⟨y0, hy0⟩ := hBc_ne
      obtain ⟨x0, hx0⟩ := hbd_ne
      have hx0_ne_y0 : x0 ≠ y0 := fun hEq ↦
        Finset.mem_compl.mp hy0 (hEq ▸ Finset.mem_union_right _ hx0)
      have hdist_pos : 0 < boxL1Dist x0 y0 := boxL1Dist_pos_iff.mpr hx0_ne_y0
      have hdist_le : (boxL1Dist x0 y0 : ℝ) ≤ (d : ℝ) * (N₁ : ℝ) := by
        have h1 : boxL1Dist x0 y0 ≤ d * N := boxL1Dist_le x0 y0
        have h2 : d * N ≤ d * N₁ := Nat.mul_le_mul_left d hN_lt.le
        exact_mod_cast h1.trans h2
      have hsite_y0 : β / ((d : ℝ) * (N₁ : ℝ)) ^ d ≤ siteWeight β y0 s.boundary := by
        have hmono := siteWeight_mono hβ.le y0 (Finset.singleton_subset_iff.mpr hx0)
        rw [siteWeight_singleton_of_ne β hx0_ne_y0] at hmono
        have hdiv : β / ((d : ℝ) * (N₁ : ℝ)) ^ d ≤ β / (boxL1Dist x0 y0 : ℝ) ^ d :=
          div_le_div_of_nonneg_left hβ.le (pow_pos (Nat.cast_pos.mpr hdist_pos) d)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hdist_le d)
        exact hdiv.trans hmono
      have hterm_y0 : 1 - Real.exp (-β / ((d : ℝ) * (N₁ : ℝ)) ^ d) ≤
          1 - Real.exp (-siteWeight β y0 s.boundary) := by
        have hexp : Real.exp (-siteWeight β y0 s.boundary) ≤
            Real.exp (-β / ((d : ℝ) * (N₁ : ℝ)) ^ d) := by
          apply Real.exp_le_exp.mpr
          rw [neg_div]
          linarith
        linarith
      have hsingle : 1 - Real.exp (-siteWeight β y0 s.boundary) ≤
          ∑ y ∈ Bᶜ, (1 - Real.exp (-siteWeight β y s.boundary)) :=
        Finset.single_le_sum (fun y _ ↦
          sub_nonneg.mpr
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (siteWeight_nonneg hβ.le y s.boundary))))
          hy0
      have hbd_le_N1 : (s.boundary.card : ℝ) ≤ ((N₁ : ℝ) + 1) ^ d := by
        have h1 : s.boundary.card ≤ (N + 1) ^ d := by
          simpa [card_boxVertex] using Finset.card_le_univ s.boundary
        have h2 : (N + 1) ^ d ≤ (N₁ + 1) ^ d := Nat.pow_le_pow_left (by omega) d
        exact_mod_cast h1.trans h2
      have hlog_le_N1 : Real.log (N : ℝ) ≤ Real.log (N₁ : ℝ) :=
        Real.log_le_log hN_pos (by exact_mod_cast hN_lt.le)
      have hsmall_le : c_small * Real.log (N : ℝ) * (s.boundary.card : ℝ) ≤
          1 - Real.exp (-β / ((d : ℝ) * (N₁ : ℝ)) ^ d) := by
        have hprod_le : Real.log (N : ℝ) * (s.boundary.card : ℝ) ≤
            ((N₁ : ℝ) + 1) ^ d * Real.log (N₁ : ℝ) := by
          calc
            Real.log (N : ℝ) * (s.boundary.card : ℝ)
              ≤ Real.log (N₁ : ℝ) * ((N₁ : ℝ) + 1) ^ d :=
                  mul_le_mul hlog_le_N1 hbd_le_N1 (Nat.cast_nonneg _) hlogN₁_pos.le
            _ = ((N₁ : ℝ) + 1) ^ d * Real.log (N₁ : ℝ) := mul_comm _ _
        calc
          c_small * Real.log (N : ℝ) * (s.boundary.card : ℝ)
            = c_small * (Real.log (N : ℝ) * (s.boundary.card : ℝ)) := mul_assoc _ _ _
          _ ≤ c_small * (((N₁ : ℝ) + 1) ^ d * Real.log (N₁ : ℝ)) :=
              mul_le_mul_of_nonneg_left hprod_le hc_small_pos.le
          _ = 1 - Real.exp (-β / ((d : ℝ) * (N₁ : ℝ)) ^ d) := by
              simp only [c_small]
              exact div_mul_cancel₀ _ (mul_pos (by positivity) hlogN₁_pos).ne'
      calc
        min c_big c_small * Real.log (N : ℝ) * (s.boundary.card : ℝ)
          ≤ c_small * Real.log (N : ℝ) * (s.boundary.card : ℝ) := by
              gcongr; exact min_le_right c_big c_small
        _ ≤ 1 - Real.exp (-β / ((d : ℝ) * (N₁ : ℝ)) ^ d) := hsmall_le
        _ ≤ 1 - Real.exp (-siteWeight β y0 s.boundary) := hterm_y0
        _ ≤ ∑ y ∈ Bᶜ, (1 - Real.exp (-siteWeight β y s.boundary)) := hsingle
        _ ≤ ∫ ω, ((graphBoundary ω (m + 1) U).card : ℝ)
              ∂(lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}] :=
            sum_one_sub_exp_neg_siteWeight_le_cond_expectation hβ m U s hs

/-- Ratio form of the iterative conditional growth bounds: when `U.Nonempty` and
$|B_m| \le N^{\alpha d}$ ($0 < \alpha < 1$, $N \ge N_*$), the frontier $|\partial B_m|$ is
nonempty and
$c \log N \le \mathbb{E}[|\partial B_{m+1}(U)| \mid \mathbf{B}_m(U) = s] / |\partial B_m|
\le C \log N$. -/
theorem prob_iterate {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∃ N_star : ℕ, 2 ≤ N_star ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∃ c > 0,
        ∀ N ≥ N_star, ∀ (m : ℕ) (U : Finset (BoxVertex d N)) (s : DisjointState d N),
          U.Nonempty →
          lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0 →
          ((s.explored ∪ s.boundary).card : ℝ) ≤ (N : ℝ) ^ (α * (d : ℝ)) →
            c * Real.log N ≤
              (∫ ω, ((graphBoundary ω (m + 1) U).card : ℝ)
                ∂(lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]) /
                  (s.boundary.card : ℝ) ∧
            (∫ ω, ((graphBoundary ω (m + 1) U).card : ℝ)
              ∂(lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]) /
                (s.boundary.card : ℝ) ≤ C * Real.log N := by
  obtain ⟨C, hC_pos, N_star, hN_star, hmul⟩ := prob_iterate_mul hd hβ
  refine ⟨C, hC_pos, N_star, hN_star, fun α hα0 hα1 ↦ ?_⟩
  obtain ⟨c, hc_pos, hbound⟩ := hmul α hα0 hα1
  refine ⟨c, hc_pos, fun N hN m U s hU hs hB_le ↦ ?_⟩
  have hN2 : 2 ≤ N := hN_star.trans hN
  have hcard_pos : (0 : ℝ) < (s.boundary.card : ℝ) := by
    have hAE : lrpMeasure d N β hβ {ω | HasAllNearestNeighbors ω} = 1 :=
      lrpMeasure_hasAllNearestNeighbors_eq_one d N β hβ
    have hinter_ne : ({ω : LRPConfig d N | ballProcess ω m U = s} ∩
        {ω : LRPConfig d N | HasAllNearestNeighbors ω}).Nonempty := by
      by_contra hinter_empty
      rw [Set.not_nonempty_iff_eq_empty] at hinter_empty
      have hsub : {ω : LRPConfig d N | ballProcess ω m U = s} ⊆
          {ω : LRPConfig d N | HasAllNearestNeighbors ω}ᶜ := by
        intro ω hω hnn
        have hmem : ω ∈ ({ω : LRPConfig d N | ballProcess ω m U = s} ∩
            {ω : LRPConfig d N | HasAllNearestNeighbors ω}) := ⟨hω, hnn⟩
        rw [hinter_empty] at hmem
        exact hmem
      have hnull : lrpMeasure d N β hβ {ω | HasAllNearestNeighbors ω}ᶜ = 0 :=
        (prob_compl_eq_zero_iff (Set.to_countable _).measurableSet).mpr hAE
      exact hs (measure_mono_null hsub hnull)
    obtain ⟨ω, hωs, hωnn⟩ := hinter_ne
    have hproper : graphExpansion ω m U ≠ Finset.univ := by
      intro huniv
      have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
      have hN_pos : (0 : ℝ) < N := by linarith
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hlt_rpow : (N : ℝ) ^ (α * (d : ℝ)) < (N : ℝ) ^ (d : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hN_gt1 (by nlinarith)
      have hlt_pow : (N : ℝ) ^ (d : ℝ) < (N + 1 : ℝ) ^ d := by
        rw [Real.rpow_natCast]
        exact pow_lt_pow_left₀ (by linarith) hN_pos.le (by omega)
      have hcard_eq : (graphExpansion ω m U).card = (s.explored ∪ s.boundary).card := by
        rw [← hωs, explored_union_boundary_ballProcess]
      have hcard_lt : (graphExpansion ω m U).card < Fintype.card (BoxVertex d N) := by
        rw [card_boxVertex]
        have : ((s.explored ∪ s.boundary).card : ℝ) < ((N + 1) ^ d : ℕ) := by
          push_cast; exact hB_le.trans_lt (hlt_rpow.trans hlt_pow)
        exact_mod_cast (hcard_eq ▸ this)
      rw [huniv, Finset.card_univ] at hcard_lt
      exact lt_irrefl _ hcard_lt
    have hbd_ne := graphBoundary_nonempty_of_hasAllNearestNeighbors hωnn hU hproper
    have hbd_eq : graphBoundary ω m U = s.boundary := by rw [← hωs, ballProcess_boundary]
    exact Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hbd_eq ▸ hbd_ne))
  obtain ⟨hlo, hhi⟩ := hbound N hN m U s hs hB_le
  exact ⟨(le_div_iff₀ hcard_pos).mpr hlo, (div_le_iff₀ hcard_pos).mpr hhi⟩

end ProbIterate

end Papers.arxiv_2211_16500
