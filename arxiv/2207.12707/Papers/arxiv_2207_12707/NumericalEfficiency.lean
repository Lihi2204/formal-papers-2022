module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Sonntag, Sebastian Peitz, "Fast
   Multiobjective Gradient Methods with Nesterov Acceleration via Inertial Gradient-like
   Systems", arXiv:2207.12707, https://arxiv.org/abs/2207.12707. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12707.AcceleratedMethod

/-!
# Subproblem-Free Discretization and Backtracking Line Search

This module formalizes Section 7 of Sonntag and Peitz (2022) on real Hilbert spaces under
standard Lean axioms: the alternative finite-difference discretization of the asymptotically
vanishing damping system without quadratic subproblems (Algorithm 2), its simplex
linear-programming vertex attainment, and backtracking line search for unknown Lipschitz constants
with preserved $\mathcal{O}(k^{-2})$ function-value and merit-function convergence rates.

## Main definitions and results

* `Papers.arxiv_2207_12707.apply_mem_argMinInner_convexHull_range`,
  `isMinOn_unitSimplex_neg_sum_single`, `altFiniteDiffScheme_iff_exists_argMinInner`,
  `mem_argMinInner_gradHull_iff_exists_unitSimplex`,
  `altFiniteDiffScheme_iff_exists_unitSimplex_isMinOn`,
  `IsAccMOGWithoutQPSeq.gradient_mem_argMinInner`, `exists_isAccMOGWithoutQPSeq`: alternative
  finite-difference discretization, simplex linear-programming formulation, vertex attainment, and
  trajectory existence for Algorithm 2.
* `Papers.arxiv_2207_12707.satisfiesBacktrackCond_of_mul_le_one`,
  `satisfiesBacktrackCond_of_le_inv_lipschitz`, `exists_nat_satisfiesBacktrackCond_family`,
  `exists_nat_satisfiesBacktrackCond`, `backtrackExp`, `backtrackExp_eq_zero_of_not_exists`,
  `nextBacktrackStep`, `nextBacktrackStep_spec_of_exists`, `backtrackStepSeq`,
  `eventually_const_backtrackStep`, `backtrackStepSeq_properties`, `accTrialDir`,
  `backtrackQPStep`, `IsBacktrackAccMOGSeq`, `exists_isBacktrackAccMOGSeq`,
  `IsBacktrackAccMOGSeq.stepSize_properties`, `IsBacktrackAccMOGSeq.eventually_eq_constStep`,
  `sigmaSeq_succ_le_of_backtrack`, `sigmaSeq_succ_sub_le_of_backtrack`,
  `exists_bddAbove_backtrackAccMOG`, `exists_sigmaSeq_rate_backtrackAccMOG`,
  `exists_meritU0_rate_backtrackAccMOG`: finite backtracking termination, monotonicity, positive
  lower bound $\min\{s_0, \sigma / L\}$, eventual constancy, uniform objective sublevel
  boundedness, and preserved $\mathcal{O}(k^{-2})$ convergence rates.

## Source correspondence

* Section 7.1 in `paper_arXiv.tex`
  (`arXiv:2207.12707`).
* Section 7.2 (backtracking line search for unknown Lipschitz constants and preserved
  $\mathcal{O}(k^{-2})$ convergence rates) in `paper_arXiv.tex`.
-/

public section

namespace Papers.arxiv_2207_12707

open Filter Set
open scoped Pointwise InnerProductSpace Topology

/-! ### Section 7.1: Subproblem-free discretization and Algorithm 2 -/

section SubproblemFree

private lemma mem_argMinInner_smul_neg_smul_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {s c : ℝ} (hs : 0 < s) (hc : 0 < c) {d p : E} :
    p ∈ argMinInner (s • C) (-(c • d)) ↔ ∃ μ ∈ argMinInner C (-d), p = s • μ := by
  have hsc : 0 < s * c := mul_pos hs hc
  constructor
  · intro hp
    rcases mem_argMinInner_iff.mp hp with ⟨hpC, hpmin⟩
    rcases Set.mem_smul_set.mp hpC with ⟨μ, hμC, rfl⟩
    refine ⟨μ, mem_argMinInner_iff.mpr ⟨hμC, fun x hx ↦ ?_⟩, rfl⟩
    have h1 := hpmin (s • x) (Set.smul_mem_smul_set hx)
    simp only [inner_neg_right, real_inner_smul_left, real_inner_smul_right] at h1 ⊢
    nlinarith
  · rintro ⟨μ, hμ, rfl⟩
    rcases mem_argMinInner_iff.mp hμ with ⟨hμC, hμmin⟩
    refine mem_argMinInner_iff.mpr ⟨Set.smul_mem_smul_set hμC, fun q hq ↦ ?_⟩
    rcases Set.mem_smul_set.mp hq with ⟨x, hxC, rfl⟩
    have h1 := hμmin x hxC
    simp only [inner_neg_right, real_inner_smul_left, real_inner_smul_right] at h1 ⊢
    nlinarith

/-- Any generator `g jStar` maximizing `⟪g i, d⟫_ℝ` attains the minimum of `⟪·, -d⟫_ℝ` over
`convexHull ℝ (Set.range g)`. -/
theorem apply_mem_argMinInner_convexHull_range {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : ι → E} {d : E} {jStar : ι}
    (hmax : ∀ i, ⟪g i, d⟫_ℝ ≤ ⟪g jStar, d⟫_ℝ) :
    g jStar ∈ argMinInner (convexHull ℝ (Set.range g)) (-d) := by
  refine mem_argMinInner_iff.mpr ⟨subset_convexHull ℝ (Set.range g) ⟨jStar, rfl⟩, ?_⟩
  have hconv_half : Convex ℝ {x : E | ⟪g jStar, -d⟫_ℝ ≤ ⟪x, -d⟫_ℝ} := by
    intro x hx y hy a b ha hb hab
    change ⟪g jStar, -d⟫_ℝ ≤ ⟪x, -d⟫_ℝ at hx
    change ⟪g jStar, -d⟫_ℝ ≤ ⟪y, -d⟫_ℝ at hy
    change ⟪g jStar, -d⟫_ℝ ≤ ⟪a • x + b • y, -d⟫_ℝ
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    linarith [show (a + b) * ⟪g jStar, -d⟫_ℝ = ⟪g jStar, -d⟫_ℝ by rw [hab, one_mul]]
  have hsub : Set.range g ⊆ {x : E | ⟪g jStar, -d⟫_ℝ ≤ ⟪x, -d⟫_ℝ} := by
    rintro _ ⟨i, rfl⟩
    change ⟪g jStar, -d⟫_ℝ ≤ ⟪g i, -d⟫_ℝ
    rw [inner_neg_right, inner_neg_right, neg_le_neg_iff]
    exact hmax i
  exact fun x hx ↦ convexHull_min hsub hconv_half hx

/-- Vertex attainment on `unitSimplex ι`: for any index `jStar` maximizing `⟪g i, d⟫_ℝ`, the basis
weight `Pi.single jStar 1` belongs to `unitSimplex ι` and minimizes `-∑ i, θ i * ⟪g i, d⟫_ℝ` over
`θ ∈ unitSimplex ι`. -/
theorem isMinOn_unitSimplex_neg_sum_single {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι] {g : ι → E} {d : E} {jStar : ι}
    (hmax : ∀ i, ⟪g i, d⟫_ℝ ≤ ⟪g jStar, d⟫_ℝ) :
    Pi.single jStar (1 : ℝ) ∈ unitSimplex ι ∧
      IsMinOn (fun θ : ι → ℝ ↦ -∑ i, θ i * ⟪g i, d⟫_ℝ) (unitSimplex ι)
        (Pi.single jStar (1 : ℝ)) := by
  have hmem : Pi.single jStar (1 : ℝ) ∈ unitSimplex ι :=
    mem_unitSimplex_iff.mpr ⟨fun i ↦ by by_cases h : i = jStar <;> simp [h], by simp⟩
  refine ⟨hmem, isMinOn_iff.mpr fun θ hθ ↦ ?_⟩
  rcases mem_unitSimplex_iff.mp hθ with ⟨hθ0, hθ1⟩
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, neg_le_neg_iff]
  calc ∑ i, θ i * ⟪g i, d⟫_ℝ
      ≤ ∑ i, θ i * ⟪g jStar, d⟫_ℝ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hmax i) (hθ0 i)
    _ = ⟪g jStar, d⟫_ℝ := by rw [← Finset.sum_mul, hθ1, one_mul]

section HilbertSubproblemFree

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isCompact_smul_gradHull [Finite ι] (J : H → ι → ℝ) (s : ℝ) (w : H) :
    IsCompact (s • gradHull J w) := by
  have heq : s • gradHull J w = (fun u : H ↦ s • u) '' gradHull J w := by
    ext u; simp [Set.mem_smul_set]
  exact heq ▸ (isCompact_gradHull J w).image (continuous_const.smul continuous_id)

/-- Equivalence between the alternative finite-difference discretization
`(3 / k) • (xk - xPrev) + metricProj (s • gradHull J w + {xNext - 2 • xk + xPrev}) 0 = 0`
and the explicit greedy update along `argMinInner (gradHull J w) (-(xk - xPrev))` for `k ≥ 1`
and `0 < s`, valid for any gradient evaluation point `w : H`. -/
theorem altFiniteDiffScheme_iff_exists_argMinInner [Finite ι] [Nonempty ι] (J : H → ι → ℝ)
    {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) (xk xPrev w xNext : H) :
    (3 / (k : ℝ)) • (xk - xPrev) +
        Optimization.metricProj (s • gradHull J w + {xNext - 2 • xk + xPrev}) 0 = 0 ↔
      ∃ μ ∈ argMinInner (gradHull J w) (-(xk - xPrev)),
        xNext = xk + (((k : ℝ) - 3) / (k : ℝ)) • (xk - xPrev) - s • μ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : (0 : ℝ) < 3 / (k : ℝ) := div_pos (by norm_num) hk_pos
  rw [← neg_eq_iff_add_eq_zero,
    eq_metricProj_add_singleton_zero_iff (nonempty_gradHull J w).smul_set
      (isCompact_smul_gradHull J s w) ((convex_gradHull J w).smul s)
      (-((3 / (k : ℝ)) • (xk - xPrev))) (xNext - 2 • xk + xPrev)]
  have hc_sub : 1 - 3 / (k : ℝ) = ((k : ℝ) - 3) / (k : ℝ) := by field_simp [hk_pos.ne']
  constructor
  · rintro ⟨p, hp, hξ⟩
    rcases (mem_argMinInner_smul_neg_smul_iff hs hc_pos).mp hp with ⟨μ, hμ, rfl⟩
    refine ⟨μ, hμ, ?_⟩
    have h2 : xNext = 2 • xk - xPrev - (3 / (k : ℝ)) • (xk - xPrev) - s • μ := by
      calc xNext = (xNext - 2 • xk + xPrev) + 2 • xk - xPrev := by abel
        _ = -((3 / (k : ℝ)) • (xk - xPrev)) - s • μ + 2 • xk - xPrev := by rw [hξ]
        _ = 2 • xk - xPrev - (3 / (k : ℝ)) • (xk - xPrev) - s • μ := by abel
    rw [h2, two_smul]
    calc xk + xk - xPrev - (3 / (k : ℝ)) • (xk - xPrev) - s • μ
        = xk + (1 - 3 / (k : ℝ)) • (xk - xPrev) - s • μ := by module
      _ = xk + (((k : ℝ) - 3) / (k : ℝ)) • (xk - xPrev) - s • μ := by rw [hc_sub]
  · rintro ⟨μ, hμ, rfl⟩
    refine ⟨s • μ, (mem_argMinInner_smul_neg_smul_iff hs hc_pos).mpr ⟨μ, hμ, rfl⟩, ?_⟩
    rw [← hc_sub, two_smul]; module

/-- Characterization of `argMinInner (gradHull J w) (-d)` via linear minimization over
`unitSimplex ι`. -/
theorem mem_argMinInner_gradHull_iff_exists_unitSimplex [Fintype ι] {J : H → ι → ℝ}
    {w d μ : H} :
    μ ∈ argMinInner (gradHull J w) (-d) ↔
      ∃ θ ∈ unitSimplex ι,
        IsMinOn (fun θ' : ι → ℝ ↦ -∑ i, θ' i * ⟪gradient (fun y ↦ J y i) w, d⟫_ℝ)
          (unitSimplex ι) θ ∧
        μ = ∑ i, θ i • gradient (fun y ↦ J y i) w := by
  have hlin : ∀ θ' : ι → ℝ,
      ⟪∑ i, θ' i • gradient (fun y ↦ J y i) w, -d⟫_ℝ =
        -∑ i, θ' i * ⟪gradient (fun y ↦ J y i) w, d⟫_ℝ := fun θ' ↦ by
    rw [inner_neg_right, sum_inner]; simp only [real_inner_smul_left]
  constructor
  · intro hμ
    rcases mem_argMinInner_iff.mp hμ with ⟨hμC, hμmin⟩
    rcases mem_gradHull_iff_simplex.mp hμC with ⟨θ, hθ, rfl⟩
    refine ⟨θ, hθ, isMinOn_iff.mpr fun θ' hθ' ↦ ?_, rfl⟩
    rw [← hlin θ, ← hlin θ']
    exact hμmin _ (mem_gradHull_iff_simplex.mpr ⟨θ', hθ', rfl⟩)
  · rintro ⟨θ, hθ, hmin, rfl⟩
    refine mem_argMinInner_iff.mpr ⟨mem_gradHull_iff_simplex.mpr ⟨θ, hθ, rfl⟩, fun x hx ↦ ?_⟩
    rcases mem_gradHull_iff_simplex.mp hx with ⟨θ', hθ', rfl⟩
    rw [hlin θ, hlin θ']
    exact isMinOn_iff.mp hmin θ' hθ'

/-- Simplex linear-program equivalence for the alternative finite-difference discretization at any
gradient evaluation point `w : H`. -/
theorem altFiniteDiffScheme_iff_exists_unitSimplex_isMinOn [Fintype ι] [Nonempty ι]
    (J : H → ι → ℝ) {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) (xk xPrev w xNext : H) :
    (3 / (k : ℝ)) • (xk - xPrev) +
        Optimization.metricProj (s • gradHull J w + {xNext - 2 • xk + xPrev}) 0 = 0 ↔
      ∃ θ ∈ unitSimplex ι,
        IsMinOn (fun θ' : ι → ℝ ↦ -∑ i, θ' i * ⟪gradient (fun y ↦ J y i) w, xk - xPrev⟫_ℝ)
          (unitSimplex ι) θ ∧
        xNext = xk + (((k : ℝ) - 3) / (k : ℝ)) • (xk - xPrev) -
          s • ∑ i, θ i • gradient (fun y ↦ J y i) w := by
  rw [altFiniteDiffScheme_iff_exists_argMinInner J hs hk xk xPrev w xNext]
  constructor
  · rintro ⟨μ, hμ, hxNext⟩
    rcases mem_argMinInner_gradHull_iff_exists_unitSimplex.mp hμ with ⟨θ, hθ, hmin, rfl⟩
    exact ⟨θ, hθ, hmin, hxNext⟩
  · rintro ⟨θ, hθ, hmin, hxNext⟩
    exact ⟨∑ i, θ i • gradient (fun y ↦ J y i) w,
      mem_argMinInner_gradHull_iff_exists_unitSimplex.mpr ⟨θ, hθ, hmin, rfl⟩, hxNext⟩

/-- At every step `k ≥ 1` of a subproblem-free accelerated trajectory `IsAccMOGWithoutQPSeq`, the
selected component gradient minimizes `⟪·, -(x k - x (k - 1))⟫_ℝ` over
`gradHull J (accGradAuxY x k)`. -/
theorem IsAccMOGWithoutQPSeq.gradient_mem_argMinInner {J : H → ι → ℝ} {s : ℝ} {x : ℕ → H}
    {j : ℕ → ι} (hx : IsAccMOGWithoutQPSeq J s x j) {k : ℕ} (hk : 1 ≤ k) :
    gradient (fun y ↦ J y (j k)) (accGradAuxY x k) ∈
      argMinInner (gradHull J (accGradAuxY x k)) (-(x k - x (k - 1))) := by
  rw [gradHull_apply]
  exact apply_mem_argMinInner_convexHull_range ((isAccMOGWithoutQPSeq_iff.mp hx).2 k hk).1

private noncomputable def chooseMaxGradIdx [Finite ι] [Nonempty ι] (J : H → ι → ℝ) (y d : H) :
    ι :=
  let _ : Fintype ι := Fintype.ofFinite ι
  Classical.choose (Finset.exists_max_image Finset.univ
    (fun i ↦ ⟪gradient (fun z ↦ J z i) y, d⟫_ℝ) Finset.univ_nonempty)

private lemma chooseMaxGradIdx_spec [Finite ι] [Nonempty ι] (J : H → ι → ℝ) (y d : H) (i : ι) :
    ⟪gradient (fun z ↦ J z i) y, d⟫_ℝ ≤
      ⟪gradient (fun z ↦ J z (chooseMaxGradIdx J y d)) y, d⟫_ℝ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hspec := Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun l ↦ ⟪gradient (fun z ↦ J z l) y, d⟫_ℝ) Finset.univ_nonempty)
  exact hspec.2 i (Finset.mem_univ i)

private noncomputable def accWithoutQPSeqAux [Finite ι] [Nonempty ι] (J : H → ι → ℝ) (s : ℝ)
    (x₀ : H) : ℕ → H
  | 0 => x₀
  | 1 => x₀
  | n + 2 =>
    let k := n + 1
    let xk := accWithoutQPSeqAux J s x₀ k
    let xPrev := accWithoutQPSeqAux J s x₀ n
    let yk := xk + (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (xk - xPrev)
    yk - s • gradient (fun z ↦ J z (chooseMaxGradIdx J yk (xk - xPrev))) yk

/-- Global existence of trajectories `(x, j)` for the subproblem-free accelerated multiobjective
gradient method (`IsAccMOGWithoutQPSeq`) from any initial state `x₀ : H` and step size `s : ℝ`. -/
theorem exists_isAccMOGWithoutQPSeq [Finite ι] [Nonempty ι] (J : H → ι → ℝ) (s : ℝ) (x₀ : H) :
    ∃ (x : ℕ → H) (j : ℕ → ι), x 0 = x₀ ∧ IsAccMOGWithoutQPSeq J s x j := by
  set x : ℕ → H := accWithoutQPSeqAux J s x₀
  set j : ℕ → ι := fun k ↦ chooseMaxGradIdx J (accGradAuxY x k) (x k - x (k - 1))
  refine ⟨x, j, rfl, isAccMOGWithoutQPSeq_iff.mpr ⟨rfl, fun k hk ↦ ?_⟩⟩
  refine ⟨fun i ↦ chooseMaxGradIdx_spec J (accGradAuxY x k) (x k - x (k - 1)) i, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [x, j, accWithoutQPSeqAux, accGradAuxY_apply, Nat.add_sub_cancel]

end HilbertSubproblemFree

end SubproblemFree

/-! ### Section 7.2: Backtracking line search and preserved $\mathcal{O}(k^{-2})$ convergence -/

section Backtracking

private noncomputable def btLyapA (n : ℝ) : ℝ := (n + 2) ^ 2 / 2 - 4 * n / (n + 1)

private noncomputable def btLyapB (n : ℝ) : ℝ :=
  -(n - 1) * (n ^ 3 + 7 * n ^ 2 + 12 * n + 1) / (2 * (n + 2) ^ 2)

private noncomputable def btLyapC (n : ℝ) : ℝ := (n - 1) ^ 2 * (n + 3) ^ 2 / (2 * (n + 2) ^ 2)

private noncomputable def btLyapPhi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℝ) (u v : E) : ℝ :=
  btLyapA n * ‖u‖ ^ 2 + 2 * btLyapB n * ⟪u, v⟫_ℝ + btLyapC n * ‖v‖ ^ 2

private lemma btLyapPhi_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℝ} (hn : 1 ≤ n) (u v : E) : 0 ≤ btLyapPhi n u v := by
  have hn1_pos : 0 < n + 1 := by linarith
  have hn2_pos : 0 < n + 2 := by linarith
  have hA_pos : 0 < btLyapA n := by
    have hA_eq : btLyapA n = (n ^ 3 + 5 * n ^ 2 + 4) / (2 * (n + 1)) := by
      simp only [btLyapA]; field_simp [hn1_pos.ne']; ring
    rw [hA_eq]; positivity
  have hdet_nn : 0 ≤ btLyapA n * btLyapC n - btLyapB n ^ 2 := by
    have hdet_eq : btLyapA n * btLyapC n - btLyapB n ^ 2 =
        (n - 1) ^ 2 * (6 * n ^ 4 + 48 * n ^ 3 + 146 * n ^ 2 + 215 * n + 143) /
          (4 * (n + 1) * (n + 2) ^ 4) := by
      simp only [btLyapA, btLyapB, btLyapC]; field_simp [hn1_pos.ne', hn2_pos.ne']; ring
    rw [hdet_eq]; exact div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (by positivity)
  have hsq_id : btLyapPhi n u v =
      btLyapA n * ‖u + (btLyapB n / btLyapA n) • v‖ ^ 2 +
        ((btLyapA n * btLyapC n - btLyapB n ^ 2) / btLyapA n) * ‖v‖ ^ 2 := by
    simp only [btLyapPhi]
    rw [← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq v,
      ← real_inner_self_eq_norm_sq (u + (btLyapB n / btLyapA n) • v)]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm u v]; field_simp [hA_pos.ne']; ring
  rw [hsq_id]
  exact add_nonneg (mul_nonneg hA_pos.le (sq_nonneg _))
    (mul_nonneg (div_nonneg hdet_nn hA_pos.le) (sq_nonneg _))

private lemma btLyapPhi_step_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℝ} (hn : 1 ≤ n) (uNext uCurr uPrev : E) :
    let yRel : E := uCurr + ((n - 1) / (n + 2)) • (uCurr - uPrev)
    (2 * n + 5) * (-⟪uNext - yRel, yRel⟫_ℝ - (1 / 2 : ℝ) * ‖uNext - yRel‖ ^ 2) +
        (n + 2) ^ 2 * (-⟪uNext - yRel, yRel - uCurr⟫_ℝ - (1 / 2 : ℝ) * ‖uNext - yRel‖ ^ 2) +
        btLyapPhi (n + 1) uNext uCurr - btLyapPhi n uCurr uPrev ≤ 0 := by
  dsimp only
  have hn1_ne : n + 1 ≠ 0 := by linarith
  have hn2_ne : n + 2 ≠ 0 := by linarith
  have hn3_ne : n + 3 ≠ 0 := by linarith
  have hn11_ne : n + 1 + 1 ≠ 0 := by linarith
  have hn12_ne : n + 1 + 2 ≠ 0 := by linarith
  set yRel : E := uCurr + ((n - 1) / (n + 2)) • (uCurr - uPrev)
  set cCoeff : ℝ := (n + 2) * (8 * n ^ 2 + 39 * n + 36) / (8 * (n + 1) * (n + 3) ^ 2)
  set dCoeff : ℝ :=
    3 * (5 * n ^ 5 + 54 * n ^ 4 + 292 * n ^ 3 + 1008 * n ^ 2 + 1944 * n + 1512) /
      (16 * (n + 1) * (n + 2) ^ 2 * (n + 3) ^ 4)
  have hid : (2 * n + 5) * (-⟪uNext - yRel, yRel⟫_ℝ - (1 / 2 : ℝ) * ‖uNext - yRel‖ ^ 2) +
      (n + 2) ^ 2 * (-⟪uNext - yRel, yRel - uCurr⟫_ℝ - (1 / 2 : ℝ) * ‖uNext - yRel‖ ^ 2) +
      btLyapPhi (n + 1) uNext uCurr - btLyapPhi n uCurr uPrev =
      -(4 * (n + 1) / (n + 2)) * ‖uNext - cCoeff • uCurr‖ ^ 2 - dCoeff * ‖uCurr‖ ^ 2 := by
    simp only [btLyapPhi]
    rw [← real_inner_self_eq_norm_sq (uNext - yRel), ← real_inner_self_eq_norm_sq uNext,
      ← real_inner_self_eq_norm_sq uCurr, ← real_inner_self_eq_norm_sq uPrev,
      ← real_inner_self_eq_norm_sq (uNext - cCoeff • uCurr)]
    simp only [yRel, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm uNext uCurr, real_inner_comm uNext uPrev, real_inner_comm uCurr uPrev]
    simp only [btLyapA, btLyapB, btLyapC, cCoeff, dCoeff]
    field_simp [hn1_ne, hn2_ne, hn3_ne, hn11_ne, hn12_ne]
    ring
  rw [hid]
  have h1 : 0 ≤ (4 * (n + 1) / (n + 2)) * ‖uNext - cCoeff • uCurr‖ ^ 2 := by positivity
  have h2 : 0 ≤ dCoeff * ‖uCurr‖ ^ 2 := by simp only [dCoeff]; positivity
  linarith

private lemma norm_sub_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p x₀ z : E) : ‖p - z‖ ^ 2 ≤ 2 * ‖p - x₀‖ ^ 2 + 2 * ‖x₀ - z‖ ^ 2 := by
  have h1 : p - z = (p - x₀) + (x₀ - z) := by abel
  have h2 : 0 ≤ ‖(p - x₀) - (x₀ - z)‖ ^ 2 := sq_nonneg _
  rw [h1, norm_add_sq_real]; rw [norm_sub_sq_real] at h2; linarith

private lemma exists_nat_const_of_monotone_le :
    ∀ (M : ℕ) {S : ℕ → ℕ}, Monotone S → (∀ k, S k ≤ M) → ∃ K : ℕ, ∀ k ≥ K, S k = S K
  | 0, _, _, hle => ⟨0, fun k _ ↦ by have := hle k; have := hle 0; omega⟩
  | M + 1, S, hmono, hle => by
    classical
    exact if h : ∃ K : ℕ, S K = M + 1 then
      let ⟨K, hK⟩ := h
      ⟨K, fun k hk ↦ by have := hle k; have := hmono hk; omega⟩
    else
      exists_nat_const_of_monotone_le M hmono fun k ↦ by
        have hk := hle k; have hne : S k ≠ M + 1 := fun heq ↦ h ⟨k, heq⟩; omega

private lemma eventually_const_of_geom_step {σ s₀ sMin : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hs₀ : 0 < s₀) (hsMin : 0 < sMin) {sSeq : ℕ → ℝ} (h0 : sSeq 0 = s₀)
    (hrec : ∀ k, ∃ l : ℕ, sSeq (k + 1) = σ ^ l * sSeq k) (hlow : ∀ k, sMin ≤ sSeq k) :
    ∃ K : ℕ, ∃ sInf > 0, ∀ k ≥ K, sSeq k = sInf := by
  obtain ⟨lSeq, hlSeq⟩ := Classical.axiomOfChoice hrec
  set S : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range k, lSeq j
  have hS_mono : Monotone S := fun a b hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ Nat.zero_le _
  have hs_eq : ∀ k, sSeq k = σ ^ S k * s₀ := fun k ↦ by
    induction k with
    | zero => simp [S, h0]
    | succ k ih =>
      have hS_succ : S (k + 1) = S k + lSeq k := Finset.sum_range_succ lSeq k
      rw [hlSeq k, ih, hS_succ, pow_add]; ring
  have hlim : Tendsto (fun m : ℕ ↦ σ ^ m * s₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hσ.1.le hσ.2).mul_const s₀
  obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds hsMin)).exists
  have hS_le : ∀ k, S k ≤ M := fun k ↦ by
    by_contra hgt; push Not at hgt
    have hpow : σ ^ S k ≤ σ ^ M := pow_le_pow_of_le_one hσ.1.le hσ.2.le hgt.le
    have hsk : sSeq k ≤ σ ^ M * s₀ := by
      rw [hs_eq k]; exact mul_le_mul_of_nonneg_right hpow hs₀.le
    linarith [hlow k]
  obtain ⟨K, hK⟩ := exists_nat_const_of_monotone_le M hS_mono hS_le
  exact ⟨K, sSeq K, lt_of_lt_of_le hsMin (hlow K), fun k hk ↦ by rw [hs_eq k, hs_eq K, hK k hk]⟩

section HilbertBacktracking

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Whenever `0 ≤ s` and `s * L ≤ 1`, global `L`-Lipschitz gradient regularity guarantees
`SatisfiesBacktrackCond J w d s` for every base point `w : H` and direction `d : H`. -/
theorem satisfiesBacktrackCond_of_mul_le_one {L : ℝ} {J : H → ι → ℝ}
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    {s : ℝ} (hs : 0 ≤ s) (hsL : s * L ≤ 1) (w d : H) :
    SatisfiesBacktrackCond J w d s := by
  refine satisfiesBacktrackCond_iff.mpr fun i ↦ ?_
  have hdesc := (hLip i).apply_le_add_inner_add_div_norm_sq w (w - s • d)
  have hsub : w - s • d - w = -(s • d) := by abel
  simp only [hsub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hs, mul_pow] at hdesc
  have hquad : L / 2 * (s ^ 2 * ‖d‖ ^ 2) ≤ s / 2 * ‖d‖ ^ 2 := by
    have hsl2 : L * s ^ 2 ≤ s := by nlinarith
    nlinarith [sq_nonneg ‖d‖]
  linarith

/-- Sufficient step-size condition `0 ≤ s ≤ 1 / L` (`0 < L`) for `SatisfiesBacktrackCond J w d s`
at all `w d : H`. -/
theorem satisfiesBacktrackCond_of_le_inv_lipschitz {L : ℝ} {J : H → ι → ℝ}
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hL : 0 < L) {s : ℝ} (hs : 0 ≤ s) (hsL : s ≤ 1 / L) (w d : H) :
    SatisfiesBacktrackCond J w d s :=
  satisfiesBacktrackCond_of_mul_le_one hLip hs ((le_div_iff₀ hL).mp hsL) w d

/-- Finite termination of geometric backtracking: for `0 < L`, `σ ∈ Set.Ioo 0 1`, and `0 < sPrev`,
there exists `l : ℕ` such that `SatisfiesBacktrackCond J w (d l) (σ ^ l * sPrev)` holds, even when
the trial direction `d l` depends on `l`. -/
theorem exists_nat_satisfiesBacktrackCond_family {L : ℝ} {J : H → ι → ℝ}
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hL : 0 < L) {σ sPrev : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hsPrev : 0 < sPrev)
    (w : H) (d : ℕ → H) :
    ∃ l : ℕ, SatisfiesBacktrackCond J w (d l) (σ ^ l * sPrev) := by
  have hlim : Tendsto (fun l : ℕ ↦ σ ^ l * sPrev) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hσ.1.le hσ.2).mul_const sPrev
  obtain ⟨l, hl⟩ := (hlim.eventually (gt_mem_nhds (one_div_pos.mpr hL))).exists
  exact ⟨l, satisfiesBacktrackCond_of_le_inv_lipschitz hLip hL
    (mul_nonneg (pow_nonneg hσ.1.le l) hsPrev.le) hl.le w (d l)⟩

/-- Finite termination of geometric backtracking along a fixed search direction `d : H`. -/
theorem exists_nat_satisfiesBacktrackCond {L : ℝ} {J : H → ι → ℝ}
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hL : 0 < L) {σ sPrev : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hsPrev : 0 < sPrev) (w d : H) :
    ∃ l : ℕ, SatisfiesBacktrackCond J w d (σ ^ l * sPrev) :=
  exists_nat_satisfiesBacktrackCond_family hLip hL hσ hsPrev w fun _ ↦ d

/-- Smallest nonnegative integer `l : ℕ` satisfying `SatisfiesBacktrackCond J w d (σ ^ l * sPrev)`
(or `0` if no such integer exists). -/
noncomputable def backtrackExp (J : H → ι → ℝ) (σ sPrev : ℝ) (w d : H) : ℕ := by
  classical
  exact if h : ∃ l : ℕ, SatisfiesBacktrackCond J w d (σ ^ l * sPrev) then Nat.find h else 0

/-- Fallback value `backtrackExp J σ sPrev w d = 0` when no backtracking exponent exists. -/
theorem backtrackExp_eq_zero_of_not_exists {J : H → ι → ℝ} {σ sPrev : ℝ} {w d : H}
    (h : ¬ ∃ l : ℕ, SatisfiesBacktrackCond J w d (σ ^ l * sPrev)) :
    backtrackExp J σ sPrev w d = 0 := by
  classical
  change (if hex : ∃ l : ℕ, SatisfiesBacktrackCond J w d (σ ^ l * sPrev)
    then Nat.find hex else 0) = 0
  exact dite_eq_right_iff.mpr fun hex ↦ (h hex).elim

/-- Canonical backtracking step-size update `σ ^ (backtrackExp J σ sPrev w d) * sPrev`. -/
noncomputable def nextBacktrackStep (J : H → ι → ℝ) (σ sPrev : ℝ) (w d : H) : ℝ :=
  σ ^ backtrackExp J σ sPrev w d * sPrev

/-- Unapplied definitional equality for `nextBacktrackStep`. -/
theorem nextBacktrackStep_def (J : H → ι → ℝ) (σ : ℝ) :
    nextBacktrackStep J σ = fun sPrev w d ↦ σ ^ backtrackExp J σ sPrev w d * sPrev := by rfl

/-- Pointwise evaluation of `nextBacktrackStep`. -/
@[simp, grind =] theorem nextBacktrackStep_apply (J : H → ι → ℝ) (σ sPrev : ℝ) (w d : H) :
    nextBacktrackStep J σ sPrev w d = σ ^ backtrackExp J σ sPrev w d * sPrev := by rfl

/-- When a valid exponent exists, `nextBacktrackStep` satisfies `SatisfiesBacktrackCond` and every
smaller exponent `m < backtrackExp` fails `SatisfiesBacktrackCond`. -/
theorem nextBacktrackStep_spec_of_exists {J : H → ι → ℝ} {σ sPrev : ℝ} {w d : H}
    (hex : ∃ l : ℕ, SatisfiesBacktrackCond J w d (σ ^ l * sPrev)) :
    SatisfiesBacktrackCond J w d (nextBacktrackStep J σ sPrev w d) ∧
      ∀ m < backtrackExp J σ sPrev w d, ¬ SatisfiesBacktrackCond J w d (σ ^ m * sPrev) := by
  classical
  have heq : backtrackExp J σ sPrev w d = Nat.find hex := by
    change (if h : ∃ l : ℕ, SatisfiesBacktrackCond J w d (σ ^ l * sPrev)
      then Nat.find h else 0) = Nat.find hex
    split_ifs; rfl
  rw [nextBacktrackStep_apply, heq]
  exact ⟨Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩

/-- Recursive backtracking step-size sequence along given base points `w` and directions `d`. -/
noncomputable def backtrackStepSeq (J : H → ι → ℝ) (σ s₀ : ℝ) (w d : ℕ → H) : ℕ → ℝ
  | 0 => s₀
  | k + 1 => nextBacktrackStep J σ (backtrackStepSeq J σ s₀ w d k) (w k) (d k)

/-- Initial value `backtrackStepSeq J σ s₀ w d 0 = s₀`. -/
@[simp, grind =] theorem backtrackStepSeq_zero (J : H → ι → ℝ) (σ s₀ : ℝ) (w d : ℕ → H) :
    backtrackStepSeq J σ s₀ w d 0 = s₀ := by rfl

/-- Step recursion for `backtrackStepSeq`. -/
@[simp, grind =] theorem backtrackStepSeq_succ (J : H → ι → ℝ) (σ s₀ : ℝ) (w d : ℕ → H) (k : ℕ) :
    backtrackStepSeq J σ s₀ w d (k + 1) =
      nextBacktrackStep J σ (backtrackStepSeq J σ s₀ w d k) (w k) (d k) := by rfl

private lemma geom_backtrack_seq_bounds {L : ℝ} {J : H → ι → ℝ}
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hL : 0 < L) {σ s₀ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hs₀ : 0 < s₀)
    {w : ℕ → H} {d : ℕ → ℕ → H} {sSeq : ℕ → ℝ} (hs0 : sSeq 0 = s₀)
    (hspec : ∀ k, ∃ l : ℕ, sSeq (k + 1) = σ ^ l * sSeq k ∧
      SatisfiesBacktrackCond J (w k) (d k l) (sSeq (k + 1)) ∧
      ∀ m < l, ¬ SatisfiesBacktrackCond J (w k) (d k m) (σ ^ m * sSeq k)) :
    (∀ k, 0 < sSeq k) ∧ Antitone sSeq ∧ (∀ k, min s₀ (σ / L) ≤ sSeq k) ∧
      ∃ K : ℕ, ∃ sInf > 0, ∀ k ≥ K, sSeq k = sInf := by
  have hpos : ∀ k, 0 < sSeq k := fun k ↦ by
    induction k with
    | zero => exact hs0 ▸ hs₀
    | succ k ih => rcases hspec k with ⟨l, hl, _, _⟩; rw [hl]; exact mul_pos (pow_pos hσ.1 l) ih
  have hanti : Antitone sSeq := antitone_nat_of_succ_le fun k ↦ by
    rcases hspec k with ⟨l, hl, _, _⟩
    rw [hl]; exact mul_le_of_le_one_left (hpos k).le (pow_le_one₀ hσ.1.le hσ.2.le)
  have hmin_le : ∀ k, min s₀ (σ / L) ≤ sSeq k := fun k ↦ by
    induction k with
    | zero => rw [hs0]; exact min_le_left _ _
    | succ k ih =>
      rcases hspec k with ⟨l, hl, _, hmin_exp⟩
      rcases Nat.eq_zero_or_pos l with rfl | hl_pos
      · rw [hl, pow_zero, one_mul]; exact ih
      · have hnot := hmin_exp (l - 1) (by omega)
        have hgt : 1 / L < σ ^ (l - 1) * sSeq k := by
          by_contra hle; push Not at hle
          exact hnot (satisfiesBacktrackCond_of_le_inv_lipschitz hLip hL
            (mul_nonneg (pow_nonneg hσ.1.le _) (hpos k).le) hle _ _)
        have hmul : σ * (1 / L) < σ * (σ ^ (l - 1) * sSeq k) := mul_lt_mul_of_pos_left hgt hσ.1
        have hpow : σ * (σ ^ (l - 1) * sSeq k) = σ ^ l * sSeq k := by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hl_pos]
        rw [hl]; rw [mul_one_div] at hmul
        exact (min_le_right s₀ (σ / L)).trans (hpow ▸ hmul.le)
  exact ⟨hpos, hanti, hmin_le, eventually_const_of_geom_step hσ hs₀
    (lt_min hs₀ (div_pos hσ.1 hL)) hs0 (fun k ↦ ⟨(hspec k).choose, (hspec k).choose_spec.1⟩)
    hmin_le⟩

/-- Complete positivity, monotonicity, acceptance, uniform lower bound `min s₀ (σ / L)`, and
eventual constancy for any backtracking step-size sequence `sSeq 0 = s₀`,
`sSeq (k + 1) = nextBacktrackStep J σ (sSeq k) (w k) (d k)`. -/
theorem eventually_const_backtrackStep {L : ℝ} {J : H → ι → ℝ}
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hL : 0 < L) {σ s₀ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hs₀ : 0 < s₀)
    {w d : ℕ → H} {sSeq : ℕ → ℝ} (hs0 : sSeq 0 = s₀)
    (hsrec : ∀ k, sSeq (k + 1) = nextBacktrackStep J σ (sSeq k) (w k) (d k)) :
    (∀ k, 0 < sSeq k) ∧ Antitone sSeq ∧
      (∀ k, SatisfiesBacktrackCond J (w k) (d k) (sSeq (k + 1))) ∧
      (∀ k, min s₀ (σ / L) ≤ sSeq k) ∧ ∃ K : ℕ, ∃ sInf > 0, ∀ k ≥ K, sSeq k = sInf := by
  have hpos : ∀ k, 0 < sSeq k := fun k ↦ by
    induction k with
    | zero => exact hs0 ▸ hs₀
    | succ k ih => rw [hsrec k, nextBacktrackStep_apply]; exact mul_pos (pow_pos hσ.1 _) ih
  have hspec : ∀ k, ∃ l : ℕ, sSeq (k + 1) = σ ^ l * sSeq k ∧
      SatisfiesBacktrackCond J (w k) (d k) (sSeq (k + 1)) ∧
      ∀ m < l, ¬ SatisfiesBacktrackCond J (w k) (d k) (σ ^ m * sSeq k) := fun k ↦ by
    have hsp := nextBacktrackStep_spec_of_exists
      (exists_nat_satisfiesBacktrackCond hLip hL hσ (hpos k) (w k) (d k))
    exact ⟨backtrackExp J σ (sSeq k) (w k) (d k), by rw [hsrec k, nextBacktrackStep_apply],
      hsrec k ▸ hsp.1, hsp.2⟩
  obtain ⟨_, hanti, hmin_le, hev⟩ :=
    geom_backtrack_seq_bounds (d := fun k _ ↦ d k) hLip hL hσ hs₀ hs0 hspec
  exact ⟨hpos, hanti, fun k ↦ (hspec k).choose_spec.2.1, hmin_le, hev⟩

/-- Specialization of `eventually_const_backtrackStep` to `backtrackStepSeq J σ s₀ w d`. -/
theorem backtrackStepSeq_properties {L : ℝ} {J : H → ι → ℝ}
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hL : 0 < L) {σ s₀ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hs₀ : 0 < s₀) (w d : ℕ → H) :
    (∀ k, 0 < backtrackStepSeq J σ s₀ w d k) ∧
      Antitone (backtrackStepSeq J σ s₀ w d) ∧
      (∀ k, SatisfiesBacktrackCond J (w k) (d k) (backtrackStepSeq J σ s₀ w d (k + 1))) ∧
      (∀ k, min s₀ (σ / L) ≤ backtrackStepSeq J σ s₀ w d k) ∧
      ∃ K : ℕ, ∃ sInf > 0, ∀ k ≥ K, backtrackStepSeq J σ s₀ w d k = sInf :=
  eventually_const_backtrackStep hLip hL hσ hs₀ rfl fun _ ↦ rfl

/-- Canonical composite gradient direction
`s⁻¹ • (metricProj (s • gradHull J yk - {hkMom}) 0 + hkMom)` realized by any minimizer of the
quadratic subproblem at trial step `s > 0`. -/
noncomputable def accTrialDir (J : H → ι → ℝ) (s : ℝ) (yk hkMom : H) : H :=
  s⁻¹ • (Optimization.metricProj (s • gradHull J yk - {hkMom}) 0 + hkMom)

/-- Unapplied definitional equality for `accTrialDir`. -/
theorem accTrialDir_def (J : H → ι → ℝ) :
    accTrialDir J = fun s yk hkMom ↦
      s⁻¹ • (Optimization.metricProj (s • gradHull J yk - {hkMom}) 0 + hkMom) := by rfl

/-- Pointwise evaluation of `accTrialDir`. -/
@[simp, grind =] theorem accTrialDir_apply (J : H → ι → ℝ) (s : ℝ) (yk hkMom : H) :
    accTrialDir J s yk hkMom =
      s⁻¹ • (Optimization.metricProj (s • gradHull J yk - {hkMom}) 0 + hkMom) := by rfl

/-- Canonical backtracking step-size update for the quadratic-subproblem direction of Algorithm 1.
-/
noncomputable def backtrackQPStep (J : H → ι → ℝ) (σ sPrev : ℝ) (yk hkMom : H) : ℝ := by
  classical
  exact if h : ∃ l : ℕ, SatisfiesBacktrackCond J yk
      (accTrialDir J (σ ^ l * sPrev) yk hkMom) (σ ^ l * sPrev)
    then σ ^ Nat.find h * sPrev else sPrev

/-- Evaluation of `backtrackQPStep` when a valid backtracking exponent exists. -/
theorem backtrackQPStep_of_exists {J : H → ι → ℝ} {σ sPrev : ℝ} {yk hkMom : H}
    (hex : ∃ l : ℕ, SatisfiesBacktrackCond J yk
      (accTrialDir J (σ ^ l * sPrev) yk hkMom) (σ ^ l * sPrev)) :
    ∃ l : ℕ, backtrackQPStep J σ sPrev yk hkMom = σ ^ l * sPrev ∧
      SatisfiesBacktrackCond J yk (accTrialDir J (σ ^ l * sPrev) yk hkMom) (σ ^ l * sPrev) ∧
      ∀ m < l, ¬ SatisfiesBacktrackCond J yk
        (accTrialDir J (σ ^ m * sPrev) yk hkMom) (σ ^ m * sPrev) := by
  classical
  have heq : backtrackQPStep J σ sPrev yk hkMom = σ ^ Nat.find hex * sPrev := by
    change (if h : ∃ l : ℕ, SatisfiesBacktrackCond J yk
        (accTrialDir J (σ ^ l * sPrev) yk hkMom) (σ ^ l * sPrev)
      then σ ^ Nat.find h * sPrev else sPrev) = _
    split_ifs; rfl
  exact ⟨Nat.find hex, heq, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩

private lemma backtrackQPStep_pos {J : H → ι → ℝ} {σ sPrev : ℝ} (hσ : 0 < σ) (hs : 0 < sPrev)
    (yk hkMom : H) : 0 < backtrackQPStep J σ sPrev yk hkMom := by
  classical
  change 0 < if h : ∃ l : ℕ, SatisfiesBacktrackCond J yk
      (accTrialDir J (σ ^ l * sPrev) yk hkMom) (σ ^ l * sPrev)
    then σ ^ Nat.find h * sPrev else sPrev
  split_ifs
  · exact mul_pos (pow_pos hσ _) hs
  · exact hs

/-- Coupled iterate, multiplier, and backtracking step-size specification of Algorithm 1 with
backtracking. -/
def IsBacktrackAccMOGSeq [Fintype ι] (J : H → ι → ℝ) (σ s₀ : ℝ) (x : ℕ → H) (θ : ℕ → ι → ℝ)
    (sSeq : ℕ → ℝ) : Prop :=
  x 0 = x 1 ∧ sSeq 0 = s₀ ∧ ∀ k ≥ 1,
    sSeq k = backtrackQPStep J σ (sSeq (k - 1)) (accGradAuxY x k)
      ((((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1))) ∧
    θ k ∈ unitSimplex ι ∧
    IsMinOn (fun w : ι → ℝ ↦
      ‖sSeq k • (∑ i, w i • gradient (fun y ↦ J y i) (accGradAuxY x k)) -
        (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1))‖ ^ 2) (unitSimplex ι) (θ k) ∧
    x (k + 1) =
      accGradAuxY x k - sSeq k • ∑ i, θ k i • gradient (fun y ↦ J y i) (accGradAuxY x k)

/-- Definitional equality for `IsBacktrackAccMOGSeq`. -/
theorem isBacktrackAccMOGSeq_def [Fintype ι] (J : H → ι → ℝ) (σ s₀ : ℝ) (x : ℕ → H)
    (θ : ℕ → ι → ℝ) (sSeq : ℕ → ℝ) :
    IsBacktrackAccMOGSeq J σ s₀ x θ sSeq = (x 0 = x 1 ∧ sSeq 0 = s₀ ∧ ∀ k ≥ 1,
      sSeq k = backtrackQPStep J σ (sSeq (k - 1)) (accGradAuxY x k)
        ((((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1))) ∧
      θ k ∈ unitSimplex ι ∧
      IsMinOn (fun w : ι → ℝ ↦
        ‖sSeq k • (∑ i, w i • gradient (fun y ↦ J y i) (accGradAuxY x k)) -
          (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1))‖ ^ 2) (unitSimplex ι) (θ k) ∧
      x (k + 1) =
        accGradAuxY x k - sSeq k • ∑ i, θ k i • gradient (fun y ↦ J y i) (accGradAuxY x k)) := by
  rfl

/-- Equivalence characterization for `IsBacktrackAccMOGSeq`. -/
@[simp, grind =] theorem isBacktrackAccMOGSeq_iff [Fintype ι] {J : H → ι → ℝ} {σ s₀ : ℝ}
    {x : ℕ → H} {θ : ℕ → ι → ℝ} {sSeq : ℕ → ℝ} :
    IsBacktrackAccMOGSeq J σ s₀ x θ sSeq ↔ x 0 = x 1 ∧ sSeq 0 = s₀ ∧ ∀ k ≥ 1,
      sSeq k = backtrackQPStep J σ (sSeq (k - 1)) (accGradAuxY x k)
        ((((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1))) ∧
      θ k ∈ unitSimplex ι ∧
      IsMinOn (fun w : ι → ℝ ↦
        ‖sSeq k • (∑ i, w i • gradient (fun y ↦ J y i) (accGradAuxY x k)) -
          (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1))‖ ^ 2) (unitSimplex ι) (θ k) ∧
      x (k + 1) =
        accGradAuxY x k - sSeq k • ∑ i, θ k i • gradient (fun y ↦ J y i) (accGradAuxY x k) := by
  rfl

private lemma sum_grad_eq_accTrialDir [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {s' : ℝ}
    (hs' : 0 < s') {yk hkMom : H} {θ' : ι → ℝ} (hθ' : θ' ∈ unitSimplex ι)
    (hmin : IsMinOn (fun w : ι → ℝ ↦
      ‖s' • (∑ i, w i • gradient (fun y ↦ J y i) yk) - hkMom‖ ^ 2) (unitSimplex ι) θ') :
    ∑ i, θ' i • gradient (fun y ↦ J y i) yk = accTrialDir J s' yk hkMom := by
  have hproj := (isMinOn_unitSimplex_norm_sq_iff_eq_metricProj J s' yk hkMom hθ').mp hmin
  have hsum : s' • (∑ i, θ' i • gradient (fun y ↦ J y i) yk) =
      Optimization.metricProj (s' • gradHull J yk - {hkMom}) 0 + hkMom :=
    sub_eq_iff_eq_add.mp hproj
  calc ∑ i, θ' i • gradient (fun y ↦ J y i) yk
      = s'⁻¹ • (s' • ∑ i, θ' i • gradient (fun y ↦ J y i) yk) := by rw [inv_smul_smul₀ hs'.ne']
    _ = accTrialDir J s' yk hkMom := by rw [hsum, accTrialDir_apply]

private noncomputable def backtrackAccState (J : H → ι → ℝ) (σ s₀ : ℝ) (x₀ : H) :
    ℕ → H × H × ℝ
  | 0 => (x₀, x₀, s₀)
  | n + 1 =>
    let st := backtrackAccState J σ s₀ x₀ n
    let hkMom := ((((n + 1 : ℕ) : ℝ) - 1) / (((n + 1 : ℕ) : ℝ) + 2)) • (st.2.1 - st.1)
    let yk := st.2.1 + hkMom
    let sk := backtrackQPStep J σ st.2.2 yk hkMom
    (st.2.1, st.2.1 - Optimization.metricProj (sk • gradHull J yk - {hkMom}) 0, sk)

/-- Global existence of trajectories `(x, θ, sSeq)` of `IsBacktrackAccMOGSeq` for every `x₀ : H`
and parameters `σ s₀ : ℝ`. -/
theorem exists_isBacktrackAccMOGSeq [Fintype ι] [Nonempty ι] (J : H → ι → ℝ) (σ s₀ : ℝ)
    (x₀ : H) :
    ∃ (x : ℕ → H) (θ : ℕ → ι → ℝ) (sSeq : ℕ → ℝ),
      x 0 = x₀ ∧ IsBacktrackAccMOGSeq J σ s₀ x θ sSeq := by
  set st := backtrackAccState J σ s₀ x₀
  set x : ℕ → H := fun k ↦ (st k).1
  set sSeq : ℕ → ℝ := fun k ↦ (st k).2.2
  obtain ⟨θ, hθ⟩ := Classical.axiomOfChoice fun k : ℕ ↦
    exists_unitSimplex_isMinOn_eq_metricProj J (sSeq k) (accGradAuxY x k)
      ((((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1)))
  refine ⟨x, θ, sSeq, rfl, isBacktrackAccMOGSeq_iff.mpr ⟨rfl, rfl, fun k hk ↦ ?_⟩⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases hθ (n + 1) with ⟨hθ_mem, hθ_min, hθ_proj⟩
  set hkMom : H := ((((n + 1 : ℕ) : ℝ) - 1) / (((n + 1 : ℕ) : ℝ) + 2)) • (x (n + 1) - x n)
  have hyk_eq : x (n + 1) + hkMom = accGradAuxY x (n + 1) := by simp [accGradAuxY_apply, hkMom]
  have hs_step : sSeq (n + 1) = backtrackQPStep J σ (sSeq n) (accGradAuxY x (n + 1)) hkMom := by
    change backtrackQPStep J σ (sSeq n) (x (n + 1) + hkMom) hkMom = _; rw [hyk_eq]
  have hx_next : x (n + 2) = accGradAuxY x (n + 1) -
      sSeq (n + 1) • ∑ i, θ (n + 1) i • gradient (fun y ↦ J y i) (accGradAuxY x (n + 1)) := by
    have hst_next : x (n + 2) = x (n + 1) - Optimization.metricProj
        (sSeq (n + 1) • gradHull J (x (n + 1) + hkMom) - {hkMom}) 0 := rfl
    have hproj' : sSeq (n + 1) •
          (∑ i, θ (n + 1) i • gradient (fun y ↦ J y i) (accGradAuxY x (n + 1))) - hkMom =
        Optimization.metricProj (sSeq (n + 1) • gradHull J (accGradAuxY x (n + 1)) - {hkMom}) 0 :=
      by simpa only [Nat.add_sub_cancel] using hθ_proj
    rw [hst_next, hyk_eq, ← hproj', ← hyk_eq]; abel
  refine ⟨?_, hθ_mem, hθ_min, hx_next⟩
  rw [Nat.add_sub_cancel]; exact hs_step

/-- Step-size positivity, monotonicity, backtracking condition satisfaction, uniform lower bound
`min s₀ (σ / L)`, and eventual constancy along any `IsBacktrackAccMOGSeq` trajectory. -/
theorem IsBacktrackAccMOGSeq.stepSize_properties [Fintype ι] [Nonempty ι] {L : ℝ}
    {J : H → ι → ℝ}
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hL : 0 < L) {σ s₀ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hs₀ : 0 < s₀)
    {x : ℕ → H} {θ : ℕ → ι → ℝ} {sSeq : ℕ → ℝ} (hx : IsBacktrackAccMOGSeq J σ s₀ x θ sSeq) :
    (∀ k, 0 < sSeq k) ∧ Antitone sSeq ∧
      (∀ k ≥ 1, SatisfiesBacktrackCond J (accGradAuxY x k)
        (∑ i, θ k i • gradient (fun y ↦ J y i) (accGradAuxY x k)) (sSeq k)) ∧
      (∀ k, min s₀ (σ / L) ≤ sSeq k) ∧
      ∃ K ≥ 1, ∃ sInf > 0, ∀ k ≥ K, sSeq k = sInf := by
  rcases isBacktrackAccMOGSeq_iff.mp hx with ⟨_, hs0, hstep⟩
  have hpos : ∀ k, 0 < sSeq k := fun k ↦ by
    induction k with
    | zero => exact hs0 ▸ hs₀
    | succ k ih =>
      have hsk := (hstep (k + 1) (by omega)).1
      rw [Nat.add_sub_cancel] at hsk; rw [hsk]
      exact backtrackQPStep_pos hσ.1 ih _ _
  let hkMomF : ℕ → H := fun k ↦
    ((((k + 1 : ℕ) : ℝ) - 1) / (((k + 1 : ℕ) : ℝ) + 2)) • (x (k + 1) - x k)
  have hspec : ∀ k, ∃ l : ℕ, sSeq (k + 1) = σ ^ l * sSeq k ∧
      SatisfiesBacktrackCond J (accGradAuxY x (k + 1))
        (accTrialDir J (σ ^ l * sSeq k) (accGradAuxY x (k + 1)) (hkMomF k))
        (sSeq (k + 1)) ∧
      ∀ m < l, ¬ SatisfiesBacktrackCond J (accGradAuxY x (k + 1))
        (accTrialDir J (σ ^ m * sSeq k) (accGradAuxY x (k + 1)) (hkMomF k))
        (σ ^ m * sSeq k) := fun k ↦ by
    have hex := exists_nat_satisfiesBacktrackCond_family hLip hL hσ (hpos k)
      (accGradAuxY x (k + 1)) fun l ↦
        accTrialDir J (σ ^ l * sSeq k) (accGradAuxY x (k + 1)) (hkMomF k)
    rcases backtrackQPStep_of_exists hex with ⟨l, hl, hbt_l, hmin_l⟩
    have hsk := (hstep (k + 1) (by omega)).1
    rw [Nat.add_sub_cancel] at hsk
    have hsk_eq : sSeq (k + 1) = σ ^ l * sSeq k := hsk.trans hl
    exact ⟨l, hsk_eq, hsk_eq.symm ▸ hbt_l, hmin_l⟩
  obtain ⟨_, hanti, hmin_le, K₀, sInf, hsInf, hK₀⟩ := geom_backtrack_seq_bounds
    (w := fun k ↦ accGradAuxY x (k + 1))
    (d := fun k l ↦ accTrialDir J (σ ^ l * sSeq k) (accGradAuxY x (k + 1)) (hkMomF k))
    hLip hL hσ hs₀ hs0 hspec
  have hbt_all : ∀ k ≥ 1, SatisfiesBacktrackCond J (accGradAuxY x k)
      (∑ i, θ k i • gradient (fun y ↦ J y i) (accGradAuxY x k)) (sSeq k) := fun k hk ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rcases hstep (n + 1) (by omega) with ⟨_, hθ_mem, hθ_min, _⟩
    rw [Nat.add_sub_cancel] at hθ_min
    rw [sum_grad_eq_accTrialDir (hpos (n + 1)) hθ_mem hθ_min]
    rcases hspec n with ⟨l, hl, hbt_l, _⟩
    rw [hl] at hbt_l ⊢
    simpa only [Nat.add_sub_cancel, hkMomF] using hbt_l
  exact ⟨hpos, hanti, hbt_all, hmin_le, max K₀ 1, le_max_right _ _, sInf, hsInf,
    fun k hk ↦ hK₀ k ((le_max_left K₀ 1).trans hk)⟩

/-- From an explicit threshold `K ≥ 1` onward, any `IsBacktrackAccMOGSeq` trajectory evolves with a
constant positive step size `sInf > 0` satisfying the exact constant-step update rule of
Algorithm 1. -/
theorem IsBacktrackAccMOGSeq.eventually_eq_constStep [Fintype ι] [Nonempty ι] {L : ℝ}
    {J : H → ι → ℝ}
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hL : 0 < L) {σ s₀ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hs₀ : 0 < s₀)
    {x : ℕ → H} {θ : ℕ → ι → ℝ} {sSeq : ℕ → ℝ} (hx : IsBacktrackAccMOGSeq J σ s₀ x θ sSeq) :
    ∃ K ≥ 1, ∃ sInf > 0, ∀ k ≥ K,
      sSeq k = sInf ∧ θ k ∈ unitSimplex ι ∧
      IsMinOn (fun w : ι → ℝ ↦
        ‖sInf • (∑ i, w i • gradient (fun y ↦ J y i) (accGradAuxY x k)) -
          (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1))‖ ^ 2) (unitSimplex ι) (θ k) ∧
      x (k + 1) =
        accGradAuxY x k - sInf • ∑ i, θ k i • gradient (fun y ↦ J y i) (accGradAuxY x k) := by
  obtain ⟨_, _, _, _, K, hK1, sInf, hsInf, hsK⟩ := hx.stepSize_properties hLip hL hσ hs₀
  refine ⟨K, hK1, sInf, hsInf, fun k hk ↦ ?_⟩
  have hsk := hsK k hk
  rcases (isBacktrackAccMOGSeq_iff.mp hx).2.2 k (hK1.trans hk) with ⟨_, hθ_mem, hθ_min, hx_next⟩
  rw [hsk] at hθ_min hx_next
  exact ⟨hsk, hθ_mem, hθ_min, hx_next⟩

private lemma backtrack_three_point_le {J : H → ι → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hdiff : ∀ i, Differentiable ℝ (fun y ↦ J y i)) {yk d : H} {s : ℝ} (hs : 0 < s)
    (hbt : SatisfiesBacktrackCond J yk d s) (w : H) (i : ι) :
    J (yk - s • d) i - J w i ≤
      ⟪gradient (fun y ↦ J y i) yk, (yk - s • d) - w⟫_ℝ +
        (1 / (2 * s)) * ‖(yk - s • d) - yk‖ ^ 2 := by
  have h1 := satisfiesBacktrackCond_iff.mp hbt i
  have hcv := (hconv i).add_inner_le_of_hasFDerivAt ((hdiff i yk).hasGradientAt.hasFDerivAt) w
  have hsub : (yk - s • d) - yk = -(s • d) := by abel
  have hnorm : (1 / (2 * s)) * ‖(yk - s • d) - yk‖ ^ 2 = (s / 2) * ‖d‖ ^ 2 := by
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]; field_simp [hs.ne']
  have hinner : -s * ⟪gradient (fun y ↦ J y i) yk, d⟫_ℝ -
      ⟪gradient (fun y ↦ J y i) yk, w - yk⟫_ℝ =
      ⟪gradient (fun y ↦ J y i) yk, (yk - s • d) - w⟫_ℝ := by
    have hsplit : (yk - s • d) - w = -(s • d) - (w - yk) := by abel
    conv_rhs => rw [hsplit, inner_sub_right, inner_neg_right, real_inner_smul_right]
    ring
  linarith

/-- One-step upper bound on `sigmaSeq J x (k + 1) z` at step `k ≥ 1` of any `IsBacktrackAccMOGSeq`
trajectory (backtracking counterpart of Lemma 6.3). -/
theorem sigmaSeq_succ_le_of_backtrack [Fintype ι] [Nonempty ι] {L : ℝ} {J : H → ι → ℝ}
    {σ s₀ : ℝ} {x : ℕ → H} {θ : ℕ → ι → ℝ} {sSeq : ℕ → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hL : 0 < L) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hs₀ : 0 < s₀)
    (hx : IsBacktrackAccMOGSeq J σ s₀ x θ sSeq) {k : ℕ} (hk : 1 ≤ k) (z : H) :
    sigmaSeq J x (k + 1) z ≤
      -(1 / sSeq k) * ⟪x (k + 1) - accGradAuxY x k, accGradAuxY x k - z⟫_ℝ -
        (1 / (2 * sSeq k)) * ‖x (k + 1) - accGradAuxY x k‖ ^ 2 := by
  have hdiff : ∀ i, Differentiable ℝ (fun y ↦ J y i) :=
    fun i y ↦ ((hLip i).hasFDerivAt y).differentiableAt
  obtain ⟨hs_pos, _, hbt_all, _, _⟩ := hx.stepSize_properties hLip hL hσ hs₀
  have hsk : 0 < sSeq k := hs_pos k
  rcases (isBacktrackAccMOGSeq_iff.mp hx).2.2 k hk with ⟨_, hθ_mem, _, hx_next⟩
  rcases mem_unitSimplex_iff.mp hθ_mem with ⟨hθ_nn, hθ_sum⟩
  set yk : H := accGradAuxY x k
  set dk : H := ∑ i, θ k i • gradient (fun y ↦ J y i) yk
  have hσ_le : sigmaSeq J x (k + 1) z ≤ ∑ i, θ k i * (J (x (k + 1)) i - J z i) := by
    calc sigmaSeq J x (k + 1) z
        = ∑ i, θ k i * sigmaSeq J x (k + 1) z := by rw [← Finset.sum_mul, hθ_sum, one_mul]
      _ ≤ ∑ i, θ k i * (J (x (k + 1)) i - J z i) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (sigmaSeq_apply J x (k + 1) z ▸ Multiobjective.meritStepGap_le J (x (k + 1)) z i)
            (hθ_nn i)
  have hsum_3pt : ∑ i, θ k i * (J (x (k + 1)) i - J z i) ≤
      ⟪dk, x (k + 1) - z⟫_ℝ + (1 / (2 * sSeq k)) * ‖x (k + 1) - yk‖ ^ 2 := by
    calc ∑ i, θ k i * (J (x (k + 1)) i - J z i)
        ≤ ∑ i, θ k i * (⟪gradient (fun y ↦ J y i) yk, x (k + 1) - z⟫_ℝ +
            (1 / (2 * sSeq k)) * ‖x (k + 1) - yk‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hθ_nn i)
          rw [hx_next]; exact backtrack_three_point_le hconv hdiff hsk (hbt_all k hk) z i
      _ = ⟪dk, x (k + 1) - z⟫_ℝ + (1 / (2 * sSeq k)) * ‖x (k + 1) - yk‖ ^ 2 := by
          simp only [dk, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hθ_sum, one_mul,
            sum_inner, real_inner_smul_left]
  have hdk_eq : dk = -(1 / sSeq k) • (x (k + 1) - yk) := by
    have hsub : sSeq k • dk = -(x (k + 1) - yk) := by rw [hx_next]; abel
    calc dk = (sSeq k)⁻¹ • -(x (k + 1) - yk) := by rw [← hsub, inv_smul_smul₀ hsk.ne']
      _ = -(1 / sSeq k) • (x (k + 1) - yk) := by rw [smul_neg, neg_smul, one_div]
  have hsplit : x (k + 1) - z = (x (k + 1) - yk) + (yk - z) := by abel
  rw [hdk_eq, hsplit, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hsum_3pt
  linarith [show -(1 / sSeq k) * ‖x (k + 1) - yk‖ ^ 2 + -(1 / sSeq k) * ⟪x (k + 1) - yk, yk - z⟫_ℝ +
      (1 / (2 * sSeq k)) * ‖x (k + 1) - yk‖ ^ 2 =
      -(1 / sSeq k) * ⟪x (k + 1) - yk, yk - z⟫_ℝ - (1 / (2 * sSeq k)) * ‖x (k + 1) - yk‖ ^ 2 by
    ring]

private lemma sup_step_sub_mul_le_of_backtrack [Fintype ι] [Nonempty ι] {L : ℝ} {J : H → ι → ℝ}
    {σ s₀ : ℝ} {x : ℕ → H} {θ : ℕ → ι → ℝ} {sSeq : ℕ → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hL : 0 < L) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hs₀ : 0 < s₀)
    (hx : IsBacktrackAccMOGSeq J σ s₀ x θ sSeq) {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ J (x (k + 1)) i - J (x k) i) * sSeq k ≤
      -⟪x (k + 1) - accGradAuxY x k, accGradAuxY x k - x k⟫_ℝ -
        (1 / 2 : ℝ) * ‖x (k + 1) - accGradAuxY x k‖ ^ 2 := by
  have hdiff : ∀ i, Differentiable ℝ (fun y ↦ J y i) :=
    fun i y ↦ ((hLip i).hasFDerivAt y).differentiableAt
  obtain ⟨hs_pos, _, hbt_all, _, _⟩ := hx.stepSize_properties hLip hL hσ hs₀
  have hsk : 0 < sSeq k := hs_pos k
  rcases (isBacktrackAccMOGSeq_iff.mp hx).2.2 k hk with ⟨_, hθ_mem, hθ_min, hx_next⟩
  set yk : H := accGradAuxY x k
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦
    ⟪sSeq k • gradient (fun y ↦ J y i) yk, x (k + 1) - x k⟫_ℝ
  have hs_sup : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ J (x (k + 1)) i - J (x k) i) *
      sSeq k ≤ M + (1 / 2 : ℝ) * ‖x (k + 1) - yk‖ ^ 2 := by
    rw [← le_div_iff₀ hsk]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i hi ↦ (le_div_iff₀ hsk).mpr ?_
    have h3pt : J (x (k + 1)) i - J (x k) i ≤
        ⟪gradient (fun y ↦ J y i) yk, x (k + 1) - x k⟫_ℝ +
          (1 / (2 * sSeq k)) * ‖x (k + 1) - yk‖ ^ 2 := by
      rw [hx_next]; exact backtrack_three_point_le hconv hdiff hsk (hbt_all k hk) (x k) i
    have hMi : ⟪sSeq k • gradient (fun y ↦ J y i) yk, x (k + 1) - x k⟫_ℝ ≤ M :=
      Finset.le_sup' (fun j ↦ ⟪sSeq k • gradient (fun y ↦ J y j) yk, x (k + 1) - x k⟫_ℝ) hi
    rw [real_inner_smul_left] at hMi
    have hm := mul_le_mul_of_nonneg_left h3pt hsk.le
    have hsc : sSeq k * (1 / (2 * sSeq k) * ‖x (k + 1) - yk‖ ^ 2) =
        (1 / 2 : ℝ) * ‖x (k + 1) - yk‖ ^ 2 := by field_simp [hsk.ne']
    linarith
  have hyk_sub : yk - x k = (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1)) := by
    simp only [yk, accGradAuxY_apply]; abel
  have hmin' : IsMinOn (fun w : ι → ℝ ↦
      ‖sSeq k • (∑ i, w i • gradient (fun y ↦ J y i) yk) - (yk - x k)‖ ^ 2)
      (unitSimplex ι) (θ k) := by rwa [hyk_sub]
  have hmax_eq : ⟪sSeq k • ∑ i, θ k i • gradient (fun y ↦ J y i) yk, x (k + 1) - x k⟫_ℝ = M := by
    have heq := inner_sum_grad_eq_sup'_of_isMinOn J (sSeq k) (x k) yk hθ_mem hmin'
    dsimp only at heq; rwa [← hx_next] at heq
  have hs_grad : sSeq k • ∑ i, θ k i • gradient (fun y ↦ J y i) yk = -(x (k + 1) - yk) := by
    rw [hx_next]; abel
  have hsplit : x (k + 1) - x k = (x (k + 1) - yk) + (yk - x k) := by abel
  have hrhs_eq : M + (1 / 2 : ℝ) * ‖x (k + 1) - yk‖ ^ 2 =
      -⟪x (k + 1) - yk, yk - x k⟫_ℝ - (1 / 2 : ℝ) * ‖x (k + 1) - yk‖ ^ 2 := by
    rw [← hmax_eq, hs_grad, hsplit, inner_neg_left, inner_add_right, real_inner_self_eq_norm_sq]
    ring
  linarith

/-- One-step consecutive gap bound on `sigmaSeq J x (k + 1) z - sigmaSeq J x k z` at step `k ≥ 1`
of any `IsBacktrackAccMOGSeq` trajectory (backtracking counterpart of Lemma 6.5). -/
theorem sigmaSeq_succ_sub_le_of_backtrack [Fintype ι] [Nonempty ι] {L : ℝ} {J : H → ι → ℝ}
    {σ s₀ : ℝ} {x : ℕ → H} {θ : ℕ → ι → ℝ} {sSeq : ℕ → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hL : 0 < L) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hs₀ : 0 < s₀)
    (hx : IsBacktrackAccMOGSeq J σ s₀ x θ sSeq) {k : ℕ} (hk : 1 ≤ k) (z : H) :
    sigmaSeq J x (k + 1) z - sigmaSeq J x k z ≤
      -(1 / sSeq k) * ⟪x (k + 1) - accGradAuxY x k, accGradAuxY x k - x k⟫_ℝ -
        (1 / (2 * sSeq k)) * ‖x (k + 1) - accGradAuxY x k‖ ^ 2 := by
  have hsk : 0 < sSeq k := (hx.stepSize_properties hLip hL hσ hs₀).1 k
  have hgap_sup : sigmaSeq J x (k + 1) z - sigmaSeq J x k z ≤
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ J (x (k + 1)) i - J (x k) i := by
    rw [sigmaSeq_apply, sigmaSeq_apply]
    exact Multiobjective.meritStepGap_sub_meritStepGap_le_sup' J (x (k + 1)) (x k) z
  have hsup := sup_step_sub_mul_le_of_backtrack hconv hLip hL hσ hs₀ hx hk
  have hs_diff : (sigmaSeq J x (k + 1) z - sigmaSeq J x k z) * sSeq k ≤
      -⟪x (k + 1) - accGradAuxY x k, accGradAuxY x k - x k⟫_ℝ -
        (1 / 2 : ℝ) * ‖x (k + 1) - accGradAuxY x k‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hgap_sup hsk.le]
  have hdiv := (le_div_iff₀ hsk).mpr hs_diff
  have hdiv_eq : (-⟪x (k + 1) - accGradAuxY x k, accGradAuxY x k - x k⟫_ℝ -
        (1 / 2 : ℝ) * ‖x (k + 1) - accGradAuxY x k‖ ^ 2) / sSeq k =
      -(1 / sSeq k) * ⟪x (k + 1) - accGradAuxY x k, accGradAuxY x k - x k⟫_ℝ -
        (1 / (2 * sSeq k)) * ‖x (k + 1) - accGradAuxY x k‖ ^ 2 := by field_simp [hsk.ne']
  linarith

private lemma backtrack_step_energy_le [Fintype ι] [Nonempty ι] {L : ℝ} {J : H → ι → ℝ}
    {σ s₀ : ℝ} {x : ℕ → H} {θ : ℕ → ι → ℝ} {sSeq : ℕ → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hL : 0 < L) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hs₀ : 0 < s₀)
    (hx : IsBacktrackAccMOGSeq J σ s₀ x θ sSeq) (r : ℕ) (i : ι) :
    sSeq (r + 1) * (J (x (r + 2)) i - J (x (r + 1)) i) +
        (1 / 2 : ℝ) * ‖x (r + 2) - x (r + 1)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖x (r + 1) - x r‖ ^ 2 := by
  have hsn : 0 < sSeq (r + 1) := (hx.stepSize_properties hLip hL hσ hs₀).1 (r + 1)
  have hsup := sup_step_sub_mul_le_of_backtrack hconv hLip hL hσ hs₀ hx (k := r + 1) (by omega)
  have hi_le : J (x (r + 2)) i - J (x (r + 1)) i ≤
      Finset.univ.sup' Finset.univ_nonempty fun l ↦ J (x (r + 2)) l - J (x (r + 1)) l :=
    Finset.le_sup' (fun l ↦ J (x (r + 2)) l - J (x (r + 1)) l) (Finset.mem_univ i)
  have hmul := mul_le_mul_of_nonneg_left hi_le hsn.le
  rw [mul_comm] at hmul
  set dNext : H := x (r + 2) - x (r + 1)
  set w : H := accGradAuxY x (r + 1) - x (r + 1)
  have hsub : x (r + 2) - accGradAuxY x (r + 1) = dNext - w := by simp only [dNext, w]; abel
  have hid : -⟪dNext - w, w⟫_ℝ - (1 / 2 : ℝ) * ‖dNext - w‖ ^ 2 =
      -(1 / 2 : ℝ) * ‖dNext‖ ^ 2 + (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
    rw [inner_sub_left, norm_sub_sq_real, real_inner_self_eq_norm_sq]; ring
  rw [hsub, hid] at hsup
  set nr : ℝ := ((r + 1 : ℕ) : ℝ)
  have hnr1 : 1 ≤ nr := Nat.one_le_cast.mpr (by omega)
  have hnr2 : 0 < nr + 2 := by linarith
  set β : ℝ := (nr - 1) / (nr + 2)
  have hβ_nn : 0 ≤ β := div_nonneg (by linarith) hnr2.le
  have hβ_le1 : β ≤ 1 := by
    have : 1 - β = 3 / (nr + 2) := by simp only [β]; field_simp [hnr2.ne']; ring
    linarith [show 0 < 3 / (nr + 2) by positivity]
  have hw_eq : w = β • (x (r + 1) - x r) := by simp [w, accGradAuxY_apply, β, nr]
  have hw_sq : ‖w‖ ^ 2 ≤ ‖x (r + 1) - x r‖ ^ 2 := by
    rw [hw_eq, norm_smul, Real.norm_of_nonneg hβ_nn, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hβ_nn hβ_le1)
  linarith

/-- Uniform componentwise upper bound on objective values along any `IsBacktrackAccMOGSeq`
trajectory: once the backtracking step size stabilizes, the discrete inertial energy is
nonincreasing, confining all iterates to a single bounded-level sublevel set. -/
theorem exists_bddAbove_backtrackAccMOG [Fintype ι] [Nonempty ι] {L : ℝ} {J : H → ι → ℝ}
    {σ s₀ : ℝ} {x : ℕ → H} {θ : ℕ → ι → ℝ} {sSeq : ℕ → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hL : 0 < L) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hs₀ : 0 < s₀)
    (hx : IsBacktrackAccMOGSeq J σ s₀ x θ sSeq) :
    ∃ U : ι → ℝ, (∀ i, J (x 0) i ≤ U i) ∧ ∀ (k : ℕ) (i : ι), J (x k) i ≤ U i := by
  obtain ⟨_, _, _, _, K, _, sInf, hsInf, hsK⟩ := hx.stepSize_properties hLip hL hσ hs₀
  have htail_en : ∀ (m : ℕ) (i : ι),
      sInf * J (x (K + m + 1)) i + (1 / 2 : ℝ) * ‖x (K + m + 1) - x (K + m)‖ ^ 2 ≤
        sInf * J (x (K + 1)) i + (1 / 2 : ℝ) * ‖x (K + 1) - x K‖ ^ 2 := fun m i ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := backtrack_step_energy_le hconv hLip hL hσ hs₀ hx (K + m) i
      rw [hsK (K + m + 1) (by omega)] at hstep
      have h1 : K + (m + 1) + 1 = K + m + 2 := by omega
      have h2 : K + (m + 1) = K + m + 1 := by omega
      rw [h1, h2]
      have hexp : sInf * (J (x (K + m + 2)) i - J (x (K + m + 1)) i) =
          sInf * J (x (K + m + 2)) i - sInf * J (x (K + m + 1)) i := by ring
      linarith
  set U : ι → ℝ := fun i ↦ max
    ((Finset.range (K + 2)).sup' Finset.nonempty_range_add_one fun j ↦ J (x j) i)
    (J (x (K + 1)) i + (1 / (2 * sInf)) * ‖x (K + 1) - x K‖ ^ 2)
  have hU_all : ∀ (k : ℕ) (i : ι), J (x k) i ≤ U i := fun k i ↦ by
    by_cases hk : k < K + 2
    · exact (Finset.le_sup' (f := fun j ↦ J (x j) i) (Finset.mem_range.mpr hk)).trans
        (le_max_left _ _)
    · push Not at hk
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : K + 1 ≤ k)
      have hk_eq : k = K + m + 1 := by omega
      rw [hk_eq]
      have hten := htail_en m i
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖x (K + m + 1) - x (K + m)‖ ^ 2 := by positivity
      have hmul : sInf * J (x (K + m + 1)) i ≤
          sInf * (J (x (K + 1)) i + (1 / (2 * sInf)) * ‖x (K + 1) - x K‖ ^ 2) := by
        have hrhs : sInf * (J (x (K + 1)) i + (1 / (2 * sInf)) * ‖x (K + 1) - x K‖ ^ 2) =
            sInf * J (x (K + 1)) i + (1 / 2 : ℝ) * ‖x (K + 1) - x K‖ ^ 2 := by
          field_simp [hsInf.ne']
        linarith
      exact (le_of_mul_le_mul_left hmul hsInf).trans (le_max_right _ _)
  exact ⟨U, fun i ↦ hU_all 0 i, hU_all⟩

private lemma bt_lyap_tail_step [Fintype ι] [Nonempty ι] {L : ℝ} {J : H → ι → ℝ} {σ s₀ sInf : ℝ}
    {x : ℕ → H} {θ : ℕ → ι → ℝ} {sSeq : ℕ → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hL : 0 < L) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hs₀ : 0 < s₀) (hsInf : 0 < sInf)
    (hx : IsBacktrackAccMOGSeq J σ s₀ x θ sSeq) {k : ℕ} (hk : 1 ≤ k) (hsk : sSeq k = sInf)
    (z : H) :
    sInf * ((((k + 1 : ℕ) : ℝ) + 2) ^ 2) * sigmaSeq J x (k + 1) z +
        btLyapPhi ((k + 1 : ℕ) : ℝ) (x (k + 1) - z) (x k - z) ≤
      sInf * (((k : ℝ) + 2) ^ 2) * sigmaSeq J x k z +
        btLyapPhi (k : ℝ) (x k - z) (x (k - 1) - z) := by
  set n : ℝ := (k : ℝ)
  have hn_ge1 : 1 ≤ n := Nat.one_le_cast.mpr hk
  have hU1 := mul_le_mul_of_nonneg_left
    (sigmaSeq_succ_le_of_backtrack hconv hLip hL hσ hs₀ hx hk z)
    (show 0 ≤ (2 * n + 5) * sInf by positivity)
  have hU2 := mul_le_mul_of_nonneg_left
    (sigmaSeq_succ_sub_le_of_backtrack hconv hLip hL hσ hs₀ hx hk z)
    (show 0 ≤ (n + 2) ^ 2 * sInf by positivity)
  rw [hsk] at hU1 hU2
  set uNext : H := x (k + 1) - z; set uCurr : H := x k - z; set uPrev : H := x (k - 1) - z
  set yRel : H := uCurr + ((n - 1) / (n + 2)) • (uCurr - uPrev)
  have hy_sub_z : accGradAuxY x k - z = yRel := by
    simp only [accGradAuxY_apply, yRel, uCurr, uPrev, n]
    have hsub : (x k - z) - (x (k - 1) - z) = x k - x (k - 1) := by abel
    rw [hsub]; abel
  have hx_sub_y : x (k + 1) - accGradAuxY x k = uNext - yRel := by
    rw [← hy_sub_z]; simp only [uNext]; abel
  have hy_sub_xk : accGradAuxY x k - x k = yRel - uCurr := by
    rw [← hy_sub_z]; simp only [uCurr]; abel
  have hsU1 : (2 * n + 5) * sInf *
      (-(1 / sInf) * ⟪x (k + 1) - accGradAuxY x k, accGradAuxY x k - z⟫_ℝ -
        (1 / (2 * sInf)) * ‖x (k + 1) - accGradAuxY x k‖ ^ 2) =
      (2 * n + 5) * (-⟪uNext - yRel, yRel⟫_ℝ - (1 / 2 : ℝ) * ‖uNext - yRel‖ ^ 2) := by
    rw [hx_sub_y, hy_sub_z]; field_simp [hsInf.ne']
  have hsU2 : (n + 2) ^ 2 * sInf *
      (-(1 / sInf) * ⟪x (k + 1) - accGradAuxY x k, accGradAuxY x k - x k⟫_ℝ -
        (1 / (2 * sInf)) * ‖x (k + 1) - accGradAuxY x k‖ ^ 2) =
      (n + 2) ^ 2 *
        (-⟪uNext - yRel, yRel - uCurr⟫_ℝ - (1 / 2 : ℝ) * ‖uNext - yRel‖ ^ 2) := by
    rw [hx_sub_y, hy_sub_xk]; field_simp [hsInf.ne']
  rw [hsU1] at hU1; rw [hsU2] at hU2
  have hly := btLyapPhi_step_nonpos hn_ge1 uNext uCurr uPrev
  change (2 * n + 5) * (-⟪uNext - yRel, yRel⟫_ℝ - (1 / 2 : ℝ) * ‖uNext - yRel‖ ^ 2) +
    (n + 2) ^ 2 * (-⟪uNext - yRel, yRel - uCurr⟫_ℝ - (1 / 2 : ℝ) * ‖uNext - yRel‖ ^ 2) +
    btLyapPhi (n + 1) uNext uCurr - btLyapPhi n uCurr uPrev ≤ 0 at hly
  have hcomb : (2 * n + 5) * sInf * sigmaSeq J x (k + 1) z +
      (n + 2) ^ 2 * sInf * (sigmaSeq J x (k + 1) z - sigmaSeq J x k z) =
      sInf * (n + 3) ^ 2 * sigmaSeq J x (k + 1) z -
        sInf * (n + 2) ^ 2 * sigmaSeq J x k z := by ring
  have hcast1 : (((k + 1 : ℕ) : ℝ) + 2) ^ 2 = (n + 3) ^ 2 := by simp only [n]; push_cast; ring
  have hcast2 : ((k + 1 : ℕ) : ℝ) = n + 1 := by simp only [n]; push_cast; rfl
  rw [hcast1, hcast2]; linarith

/-- Preserved global $\mathcal{O}(k^{-2})$ function-value gap rate for Backtracking Algorithm 1
(`IsBacktrackAccMOGSeq`), valid for all `k : ℕ` and all `z : H` (backtracking counterpart of
Theorem 6.6). -/
theorem exists_sigmaSeq_rate_backtrackAccMOG [Fintype ι] [Nonempty ι] {L : ℝ} {J : H → ι → ℝ}
    {σ s₀ : ℝ} {x : ℕ → H} {θ : ℕ → ι → ℝ} {sSeq : ℕ → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hL : 0 < L) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hs₀ : 0 < s₀)
    (hx : IsBacktrackAccMOGSeq J σ s₀ x θ sSeq) :
    ∃ C > 0, ∃ D ≥ 0, ∀ (k : ℕ) (z : H),
      sigmaSeq J x k z ≤ (C * ‖x 0 - z‖ ^ 2 + D) / ((k : ℝ) + 1) ^ 2 := by
  obtain ⟨_, _, _, _, K, _, sInf, hsInf, hsK⟩ := hx.stepSize_properties hLip hL hσ hs₀
  obtain ⟨U, hU0, hU⟩ := exists_bddAbove_backtrackAccMOG hconv hLip hL hσ hs₀ hx
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set g0 : H := gradient (fun y ↦ J y i₀) (x 0)
  set g0Sq : ℝ := ‖g0‖ ^ 2 + 2 * (U i₀ - J (x 0) i₀)
  have hg0Sq_nn : 0 ≤ g0Sq := by
    have hU_diff : 0 ≤ U i₀ - J (x 0) i₀ := sub_nonneg.mpr (hU0 i₀)
    simp only [g0Sq]; positivity
  have hsig_unif : ∀ (k : ℕ) (z : H),
      sigmaSeq J x k z ≤ (1 / 2 : ℝ) * ‖x 0 - z‖ ^ 2 + (1 / 2 : ℝ) * g0Sq := fun k z ↦ by
    have hgap := sigmaSeq_apply J x k z ▸ Multiobjective.meritStepGap_le J (x k) z i₀
    have hsub := hU k i₀
    have hcv := (hconv i₀).add_inner_le_of_hasFDerivAt ((hLip i₀).hasFDerivAt (x 0)) z
    have hneg : z - x 0 = -(x 0 - z) := by abel
    rw [hneg, inner_neg_right] at hcv
    have hcs : ⟪g0, x 0 - z⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x 0 - z‖ ^ 2 + (1 / 2 : ℝ) * ‖g0‖ ^ 2 := by
      have hsq : 0 ≤ ‖g0 - (x 0 - z)‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at hsq; linarith
    simp only [g0Sq]; linarith
  have htail : ∀ (m : ℕ) (z : H),
      sInf * ((((K + m : ℕ) : ℝ) + 2) ^ 2) * sigmaSeq J x (K + m) z +
          btLyapPhi ((K + m : ℕ) : ℝ) (x (K + m) - z) (x (K + m - 1) - z) ≤
        sInf * (((K : ℝ) + 2) ^ 2) * sigmaSeq J x K z +
          btLyapPhi (K : ℝ) (x K - z) (x (K - 1) - z) := fun m z ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := bt_lyap_tail_step hconv hLip hL hσ hs₀ hsInf hx (k := K + m) (by omega)
        (hsK (K + m) (by omega)) z
      have hidx : K + (m + 1) = K + m + 1 := by omega
      rw [hidx, Nat.add_sub_cancel]; exact hstep.trans ih
  set nK : ℝ := (K : ℝ)
  set cPhi : ℝ := |btLyapA nK| + 2 * |btLyapB nK| + |btLyapC nK|
  have hcPhi_nn : 0 ≤ cPhi := by simp only [cPhi]; positivity
  have hphi_K : ∀ z : H, btLyapPhi nK (x K - z) (x (K - 1) - z) ≤
      cPhi * (‖x K - z‖ ^ 2 + ‖x (K - 1) - z‖ ^ 2) := fun z ↦ by
    set u : H := x K - z; set v : H := x (K - 1) - z
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self (btLyapA nK)) (sq_nonneg ‖u‖)
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self (btLyapC nK)) (sq_nonneg ‖v‖)
    have hcs : 2 * btLyapB nK * ⟪u, v⟫_ℝ ≤ |btLyapB nK| * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      have habs : 2 * btLyapB nK * ⟪u, v⟫_ℝ ≤ |btLyapB nK| * (2 * |⟪u, v⟫_ℝ|) := by
        have := le_abs_self (btLyapB nK * ⟪u, v⟫_ℝ); rw [abs_mul] at this; linarith
      have hin : 2 * |⟪u, v⟫_ℝ| ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        have hnr := abs_real_inner_le_norm u v; nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
      exact habs.trans (mul_le_mul_of_nonneg_left hin (abs_nonneg _))
    have hexp : (|btLyapA nK| + 2 * |btLyapB nK| + |btLyapC nK|) * (‖u‖ ^ 2 + ‖v‖ ^ 2) =
        |btLyapA nK| * ‖u‖ ^ 2 + |btLyapA nK| * ‖v‖ ^ 2 +
          2 * |btLyapB nK| * (‖u‖ ^ 2 + ‖v‖ ^ 2) +
          |btLyapC nK| * ‖u‖ ^ 2 + |btLyapC nK| * ‖v‖ ^ 2 := by ring
    simp only [btLyapPhi, cPhi]; rw [hexp]
    linarith [mul_nonneg (abs_nonneg (btLyapA nK)) (sq_nonneg ‖v‖),
      mul_nonneg (abs_nonneg (btLyapC nK)) (sq_nonneg ‖u‖),
      mul_nonneg (abs_nonneg (btLyapB nK)) (add_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖v‖))]
  set C : ℝ := 1 + (nK + 2) ^ 2 + 4 * cPhi / sInf
  set D : ℝ := (nK + 2) ^ 2 * g0Sq +
    2 * cPhi * (‖x K - x 0‖ ^ 2 + ‖x (K - 1) - x 0‖ ^ 2) / sInf
  refine ⟨C, by positivity, D, by positivity, fun k z ↦ ?_⟩
  rw [le_div_iff₀ (by positivity : 0 < ((k : ℝ) + 1) ^ 2)]
  by_cases hsig_nn : 0 ≤ sigmaSeq J x k z
  · by_cases hkK : k ≤ K
    · have hkn : (k : ℝ) ≤ nK := Nat.cast_le.mpr hkK
      have hprod := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) 2 : ((k : ℝ) + 1) ^ 2 ≤ (nK + 2) ^ 2)
        hsig_nn
      have hub := mul_le_mul_of_nonneg_right (hsig_unif k z) (show 0 ≤ (nK + 2) ^ 2 by positivity)
      have hc_extra : 0 ≤ (1 + 4 * cPhi / sInf) * ‖x 0 - z‖ ^ 2 := by positivity
      have hd_extra : 0 ≤ 2 * cPhi * (‖x K - x 0‖ ^ 2 + ‖x (K - 1) - x 0‖ ^ 2) / sInf := by
        positivity
      simp only [C, D]
      linarith [mul_nonneg (show 0 ≤ (nK + 2) ^ 2 by positivity) (sq_nonneg ‖x 0 - z‖),
        mul_nonneg (show 0 ≤ (nK + 2) ^ 2 by positivity) hg0Sq_nn]
    · push Not at hkK
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkK.le
      have ht := htail m z
      have hphi_nn := btLyapPhi_nonneg
        (show (1 : ℝ) ≤ ((K + m : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ K + m))
        (x (K + m) - z) (x (K + m - 1) - z)
      have hsigK := mul_le_mul_of_nonneg_left (hsig_unif K z)
        (show 0 ≤ sInf * (nK + 2) ^ 2 by positivity)
      have hphi_comb : btLyapPhi nK (x K - z) (x (K - 1) - z) ≤
          4 * cPhi * ‖x 0 - z‖ ^ 2 + 2 * cPhi * (‖x K - x 0‖ ^ 2 + ‖x (K - 1) - x 0‖ ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left
          (add_le_add (norm_sub_sq_le_two_mul (x K) (x 0) z)
            (norm_sub_sq_le_two_mul (x (K - 1)) (x 0) z)) hcPhi_nn
        linarith [hphi_K z]
      have hsum_le : sInf * (((((K + m : ℕ) : ℝ) + 2) ^ 2) * sigmaSeq J x (K + m) z) ≤
          sInf * (C * ‖x 0 - z‖ ^ 2 + D) := by
        have hrhs : sInf * (C * ‖x 0 - z‖ ^ 2 + D) =
            sInf * ‖x 0 - z‖ ^ 2 + sInf * (nK + 2) ^ 2 * (‖x 0 - z‖ ^ 2 + g0Sq) +
              4 * cPhi * ‖x 0 - z‖ ^ 2 +
              2 * cPhi * (‖x K - x 0‖ ^ 2 + ‖x (K - 1) - x 0‖ ^ 2) := by
          simp only [C, D]; field_simp [hsInf.ne']; ring
        rw [hrhs]
        change _ ≤ sInf * (nK + 2) ^ 2 * sigmaSeq J x K z + _ at ht
        linarith [mul_nonneg hsInf.le (sq_nonneg ‖x 0 - z‖),
          mul_nonneg (show 0 ≤ sInf * (nK + 2) ^ 2 by positivity) (sq_nonneg ‖x 0 - z‖),
          mul_nonneg (show 0 ≤ sInf * (nK + 2) ^ 2 by positivity) hg0Sq_nn]
      have hdiv : ((((K + m : ℕ) : ℝ) + 2) ^ 2) * sigmaSeq J x (K + m) z ≤ C * ‖x 0 - z‖ ^ 2 + D :=
        le_of_mul_le_mul_left hsum_le hsInf
      have hprod : sigmaSeq J x (K + m) z * (((K + m : ℕ) : ℝ) + 1) ^ 2 ≤
          ((((K + m : ℕ) : ℝ) + 2) ^ 2) * sigmaSeq J x (K + m) z := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith) 2) hsig_nn
      linarith
  · push Not at hsig_nn
    have hneg : sigmaSeq J x k z * ((k : ℝ) + 1) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hsig_nn.le (by positivity)
    have hrhs_nn : 0 ≤ C * ‖x 0 - z‖ ^ 2 + D := by simp only [C, D]; positivity
    linarith

/-- Preserved $\mathcal{O}(k^{-2})$ merit-function convergence rate for Backtracking Algorithm 1
(`IsBacktrackAccMOGSeq`) under weak-Pareto domination and sublevel-restricted fiber boundedness
(backtracking counterpart of Theorem 6.7). -/
theorem exists_meritU0_rate_backtrackAccMOG [Fintype ι] [Nonempty ι] {L : ℝ} {J : H → ι → ℝ}
    {σ s₀ : ℝ} {x : ℕ → H} {θ : ℕ → ι → ℝ} {sSeq : ℕ → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (hL : 0 < L) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hs₀ : 0 < s₀)
    (hx : IsBacktrackAccMOGSeq J σ s₀ x θ sSeq)
    (hdom : ∀ y : H, ∃ xStar ∈ Multiobjective.weakParetoSet Set.univ J, ∀ i, J xStar i ≤ J y i)
    (hbdd : ∀ U : ι → ℝ, ∃ B ≥ 0, ∀ xStar ∈ Multiobjective.weakParetoSet Set.univ J,
      (∀ i, J xStar i ≤ U i) → Metric.infDist (x 0) (J ⁻¹' {J xStar}) ≤ B) :
    ∃ R ≥ 0, ∀ k : ℕ,
      mopMerit J (x k) ≤ ((R / ((k : ℝ) + 1) ^ 2 : ℝ) : EReal) ∧
      Multiobjective.meritU0 Set.univ J (x k) ≤ ((R / ((k : ℝ) + 1) ^ 2 : ℝ) : EReal) ∧
      BddAbove (Set.range (sigmaSeq J x k)) ∧
      (⨆ z : H, sigmaSeq J x k z) ≤ R / ((k : ℝ) + 1) ^ 2 := by
  obtain ⟨C, hC_pos, D, hD_nn, hrate⟩ :=
    exists_sigmaSeq_rate_backtrackAccMOG hconv hLip hL hσ hs₀ hx
  obtain ⟨U, _, hU⟩ := exists_bddAbove_backtrackAccMOG hconv hLip hL hσ hs₀ hx
  obtain ⟨B, hB0, hB⟩ := hbdd U
  set R : ℝ := C * (B + 1) ^ 2 + D
  refine ⟨R, by positivity, fun k ↦ ?_⟩
  have hpt : ∀ z : H, sigmaSeq J x k z ≤ R / ((k : ℝ) + 1) ^ 2 := fun z ↦ by
    by_cases hz : ∀ i, J z i ≤ U i
    · obtain ⟨xStar, hxStar, hle⟩ := hdom z
      have hxStarU : ∀ i, J xStar i ≤ U i := fun i ↦ (hle i).trans (hz i)
      have hσ_z : sigmaSeq J x k z ≤ sigmaSeq J x k xStar := by
        rw [sigmaSeq_apply, sigmaSeq_apply, Multiobjective.le_meritStepGap_iff]
        intro i; linarith [Multiobjective.meritStepGap_le J (x k) z i, hle i]
      obtain ⟨w, hw_mem, hw_dist⟩ := (Metric.infDist_lt_iff ⟨xStar, rfl⟩).mp
        (lt_of_le_of_lt (hB xStar hxStar hxStarU) (lt_add_one B))
      have hJw : J w = J xStar := hw_mem
      have hσ_eq : sigmaSeq J x k xStar = sigmaSeq J x k w := by
        simp only [sigmaSeq_apply, Multiobjective.meritStepGap_apply, hJw]
      have hw0 : ‖x 0 - w‖ ≤ B + 1 := by rw [← dist_eq_norm]; exact hw_dist.le
      have hw0_sq : ‖x 0 - w‖ ^ 2 ≤ (B + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw0 2
      have hnum : C * ‖x 0 - w‖ ^ 2 + D ≤ R := by
        simp only [R]; linarith [mul_le_mul_of_nonneg_left hw0_sq hC_pos.le]
      exact (hσ_eq ▸ hσ_z).trans ((hrate k w).trans
        (div_le_div_of_nonneg_right hnum (by positivity)))
    · push Not at hz; obtain ⟨i₀, hi₀⟩ := hz
      have hxk_le : J (x k) i₀ ≤ U i₀ := hU k i₀
      have hσ_neg : sigmaSeq J x k z ≤ 0 := by
        rw [sigmaSeq_apply]; linarith [Multiobjective.meritStepGap_le J (x k) z i₀]
      exact hσ_neg.trans (by positivity)
  have hu0 : Multiobjective.meritU0 Set.univ J (x k) ≤ ((R / ((k : ℝ) + 1) ^ 2 : ℝ) : EReal) :=
    Multiobjective.meritU0_univ_le_coe_of_forall_le fun z ↦ sigmaSeq_apply J x k z ▸ hpt z
  have hsup := Multiobjective.bddAbove_and_iSup_le_of_meritU0_univ_le_coe hu0
  rw [show Multiobjective.meritStepGap J (x k) = sigmaSeq J x k by ext z; rw [sigmaSeq_apply]]
    at hsup
  exact ⟨(mopMerit_apply J (x k)).symm ▸ hu0, hu0, hsup.1, hsup.2⟩

end HilbertBacktracking

end Backtracking

end Papers.arxiv_2207_12707
