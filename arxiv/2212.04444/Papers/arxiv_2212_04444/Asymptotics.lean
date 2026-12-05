module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radel Ben Av, Xuemei Chen, Assaf
   Goldberger, Shujie Kang, Kasso A. Okoudjou, "Phase transitions for the minimizers of the
   $p^{th}$ frame potentials in $\mathbb{R}^2$", arXiv:2212.04444v1,
   https://arxiv.org/abs/2212.04444. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04444.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.FinCases

/-!
# Asymptotic Behavior, Even-$N$ Classification, Exact Regimes, and Conjectures

Formalizes the asymptotic tightness results, even-$N$ optimality and uniqueness, exact harmonic
frame optimality at $p = 2$ (for $N \ge 3$) and $p = 4$ (for $N = 5$), the strict upper bound
$p(N) < 2$ for odd $N \ge 3$, the counterexamples to literal weak* uniqueness in the proof of
asymptotic tightness, and the two open phase-transition conjectures from Section 3 of
`arXiv:2212.04444v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04444.prop_asymp`: weak* cluster points of empirical measures of optimal
  discrete configurations minimize `pfp p`.
* `Papers.arxiv_2212_04444.thm_tight_tendsto`,
  `Papers.arxiv_2212_04444.thm_tight_isLittleO`: asymptotic tightness
  $(1 / N) X_N X_N^T \to (1 / 2) I_2$ and $\|X_N X_N^T - (N / 2) I_2\| = o(N)$ for $0 < p < 2$.
* `Papers.arxiv_2212_04444.errata_prob_minimizer_nonunique`,
  `Papers.arxiv_2212_04444.errata_eq_ws_rotated_minimizers`: counterexamples to literal weak*
  uniqueness of $\sigma_e$ and literal convergence of $\nu_{X_N}$ to $\sigma_e$.
* `Papers.arxiv_2212_04444.even_minFp`,
  `Papers.arxiv_2212_04444.even_unique_optimal`: even-$N$ minimal potential and uniqueness of
  $X_N^\perp$ for $0 < p < 2$.
* `Papers.arxiv_2212_04444.isTight_configHarmonic`,
  `Papers.arxiv_2212_04444.isOptimalConfig_two_configHarmonic`,
  `Papers.arxiv_2212_04444.pThreshold_lt_two_of_odd`,
  `Papers.arxiv_2212_04444.isOptimalConfig_four_configHarmonic_five`: harmonic frame optimality
  at $p = 2$ and $p = 4$, and the strict threshold bound $p(N) < 2$ for odd $N \ge 3$.
* `Papers.arxiv_2212_04444.Conjecture3_3`, `Papers.arxiv_2212_04444.Conjecture3_4`: open
  phase-transition conjectures for odd $N$ and for $N = 5$.

## Source correspondence

* Proposition 3.1: `prop_asymp`.
* Theorem 3.2: `thm_tight_tendsto`, `thm_tight_isLittleO`.
* Table 1 and Section 3.1 (even $N$, $p = 2$, $p = 4$): `even_minFp`,
  `even_unique_optimal`, `isTight_configHarmonic`, `isOptimalConfig_two_configHarmonic`,
  `pThreshold_lt_two_of_odd`, `isOptimalConfig_four_configHarmonic_five`.
* Conjectures 3.3 and 3.4: `Conjecture3_3`, `Conjecture3_4`.

## Formalization notes

* In the proof of Theorem 3.2, the preprint asserts literal weak* uniqueness of $\sigma_e$ and
  literal weak* convergence $\nu_{X_N} \to \sigma_e$; because $\mathrm{PFP}_{p, 2}$ is
  $O(2)$-invariant, minimizers are unique only up to orthogonal rotation and antipodal reflection
  (`errata_prob_minimizer_nonunique`, `errata_eq_ws_rotated_minimizers`). Theorem 3.2 itself
  (`thm_tight_tendsto`, `thm_tight_isLittleO`) holds unconditionally because every minimizing
  measure has second-moment matrix $(1 / 2) I_2$.
-/

public section

namespace Papers.arxiv_2212_04444

open MeasureTheory
open scoped InnerProductSpace Topology

/-! ### Weak* cluster points and asymptotic tightness -/

/-- Every weak* cluster point of the normalized empirical measures of optimal $N$-point
configurations in $S^{d - 1}$ ($d \ge 2$, $p > 0$) minimizes the probabilistic $p$-frame
potential $\mathrm{PFP}_{p, d}$. -/
theorem prop_asymp {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p)
    (X : (N : ℕ) → SphereConfig (N + 2) d)
    (hopt : ∀ N, IsOptimalConfig p (X N))
    {ν : ProbabilityMeasure (UnitSphereVec d)}
    (hν : ClusterPt ν (Filter.map
      (fun N : ℕ ↦ FiniteFrame.empiricalSphereMeasure (Nat.le_add_left 1 (N + 1)) (X N))
      Filter.atTop)) :
    pfp p ν = minPfp p d :=
  FiniteFrame.probFramePotential_eq_min_of_clusterPt hp (by omega) X
    (fun N ↦ isOptimalConfig_iff.mp (hopt N)) hν

/-- If $0 < p < 2$ and $X_N \in S(N, 2)$ is an optimal configuration for each $N \ge 2$, then
$(1 / N) X_N X_N^T \to (1 / 2) I_2$ as $N \to \infty$. -/
theorem thm_tight_tendsto {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2)
    (X : (N : ℕ) → SphereConfig (N + 2) 2)
    (hopt : ∀ N, IsOptimalConfig p (X N)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (1 / ((N + 2 : ℕ) : ℝ)) • configMatrix (X N))
      Filter.atTop
      (𝓝 ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have : CompactSpace (UnitSphereVec 2) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
  let μ : ℕ → ProbabilityMeasure (UnitSphereVec 2) :=
    fun N ↦ FiniteFrame.empiricalSphereMeasure (Nat.le_add_left 1 (N + 1)) (X N)
  have hfun : (fun N : ℕ ↦ (1 / ((N + 2 : ℕ) : ℝ)) • configMatrix (X N)) =
      fun N : ℕ ↦ FiniteFrame.secondMomentMatrix (μ N) := by
    funext N
    exact one_div_mul_configMatrix_eq_secondMomentMatrix (Nat.le_add_left 1 (N + 1)) (X N)
  rw [hfun]
  set M₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  by_contra hnot
  rw [tendsto_nhds] at hnot
  push Not at hnot
  rcases hnot with ⟨U, hU_open, hM₀U, hnot_ev⟩
  set F : Filter ℕ :=
    Filter.atTop ⊓ Filter.principal {N : ℕ | FiniteFrame.secondMomentMatrix (μ N) ∉ U}
  have hF_neBot : F.NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro s hs
    by_contra hnone
    push Not at hnone
    have hsub : s ⊆ (fun N ↦ FiniteFrame.secondMomentMatrix (μ N)) ⁻¹' U := fun N hNs ↦ by
      by_contra hNU
      exact Set.eq_empty_iff_forall_notMem.mp hnone N ⟨hNs, hNU⟩
    exact hnot_ev (Filter.mem_of_superset hs hsub)
  have hmap_neBot : (Filter.map μ F).NeBot := hF_neBot.map μ
  obtain ⟨ν, -, hνF⟩ := isCompact_univ.exists_clusterPt (f := Filter.map μ F)
    (Filter.le_principal_iff.mpr Filter.univ_mem)
  have hν_atTop : ClusterPt ν (Filter.map μ Filter.atTop) :=
    hνF.mono (Filter.map_mono inf_le_left)
  have hmin : pfp p ν = minPfp p 2 := prop_asymp (by omega) hp₀ X hopt hν_atTop
  have hMν : FiniteFrame.secondMomentMatrix ν = M₀ := by
    simpa [M₀] using FiniteFrame.secondMomentMatrix_eq_of_probFramePotential_eq_min
      (by omega : 1 ≤ 2) hp₀ hp₂.le hmin
  have hnhds : FiniteFrame.secondMomentMatrix ⁻¹' U ∈ 𝓝 ν :=
    (FiniteFrame.continuous_secondMomentMatrix 2).continuousAt.preimage_mem_nhds
      (hU_open.mem_nhds (hMν.symm ▸ hM₀U))
  have hcompl : (FiniteFrame.secondMomentMatrix ⁻¹' U)ᶜ ∈ Filter.map μ F := by
    rw [Filter.mem_map]
    exact Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hempty : (∅ : Set (ProbabilityMeasure (UnitSphereVec 2))) ∈ 𝓝 ν ⊓ Filter.map μ F := by
    rw [← Set.inter_compl_self (FiniteFrame.secondMomentMatrix ⁻¹' U)]
    exact Filter.inter_mem_inf hnhds hcompl
  exact hνF.ne (Filter.empty_mem_iff_bot.mp hempty)

section
open scoped Matrix.Norms.Elementwise

/-- Asymptotic tightness in little-o form: $\|X_N X_N^T - (N / 2) I_2\| = o(N)$ for optimal
planar configurations when $0 < p < 2$. -/
theorem thm_tight_isLittleO {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2)
    (X : (N : ℕ) → SphereConfig (N + 2) 2)
    (hopt : ∀ N, IsOptimalConfig p (X N)) :
    (fun N : ℕ ↦ configMatrix (X N) -
        (((N + 2 : ℕ) : ℝ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      =o[Filter.atTop] (fun N : ℕ ↦ ((N + 2 : ℕ) : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have htend := thm_tight_tendsto hp₀ hp₂ X hopt
  have hnorm : ∀ᶠ N : ℕ in Filter.atTop,
      ‖(1 / ((N + 2 : ℕ) : ℝ)) • configMatrix (X N) -
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ < c := by
    have hdist := (Metric.tendsto_nhds.mp htend) c hc
    filter_upwards [hdist] with N hN
    simpa [dist_eq_norm] using hN
  filter_upwards [hnorm] with N hN
  have hpos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
  have hfact : configMatrix (X N) -
      (((N + 2 : ℕ) : ℝ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      ((N + 2 : ℕ) : ℝ) • ((1 / ((N + 2 : ℕ) : ℝ)) • configMatrix (X N) -
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [smul_sub, smul_smul, smul_smul, mul_one_div_cancel hpos.ne', one_smul, mul_one_div]
  rw [hfact, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right hN.le (norm_nonneg _)

end

/-! ### Non-uniqueness of weak* minimizers under orthogonal rotations -/

private def quadTestFn : C(UnitSphereVec 2, ℝ) :=
  ⟨fun x ↦ ((x : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 * ((x : EuclideanSpace ℝ (Fin 2)) 1) ^ 2,
    (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).pow 2).mul
      (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).pow 2)⟩

private lemma quadTestFn_apply (x : UnitSphereVec 2) :
    quadTestFn x = ((x : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 *
      ((x : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 := rfl

private lemma quadTestFn_circleVec_zero : quadTestFn (circleVec 0) = 0 := by
  simp [quadTestFn_apply]

private lemma quadTestFn_circleVec_pi_div_two : quadTestFn (circleVec (Real.pi / 2)) = 0 := by
  simp [quadTestFn_apply, Real.cos_pi_div_two]

private lemma quadTestFn_circleVec_pi_div_four :
    quadTestFn (circleVec (Real.pi / 4)) = 1 / 4 := by
  rw [quadTestFn_apply, circleVec_apply_zero, circleVec_apply_one, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, h2]
  norm_num

private lemma quadTestFn_circleVec_three_pi_div_four :
    quadTestFn (circleVec (3 * Real.pi / 4)) = 1 / 4 := by
  rw [quadTestFn_apply, circleVec_apply_zero, circleVec_apply_one,
    show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, h2]
  norm_num

private lemma quadTestFn_rot2D_pi_div_four (x : UnitSphereVec 2) :
    quadTestFn ⟨rot2D (Real.pi / 4) (x : EuclideanSpace ℝ (Fin 2)), by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩ =
      1 / 4 - quadTestFn x := by
  obtain ⟨θ, -, rfl⟩ := exists_angle_circleVec x
  have hrot : (⟨rot2D (Real.pi / 4) (circleVec θ : EuclideanSpace ℝ (Fin 2)), by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩ :
      UnitSphereVec 2) = circleVec (θ + Real.pi / 4) := by
    exact Subtype.ext (rot2D_circleVec (Real.pi / 4) θ)
  rw [hrot, quadTestFn_apply, quadTestFn_apply, circleVec_apply_zero, circleVec_apply_one,
    circleVec_apply_zero, circleVec_apply_one, Real.cos_add, Real.sin_add,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hmul : (Real.cos θ * (Real.sqrt 2 / 2) - Real.sin θ * (Real.sqrt 2 / 2)) *
      (Real.sin θ * (Real.sqrt 2 / 2) + Real.cos θ * (Real.sqrt 2 / 2)) =
      (Real.cos θ ^ 2 - Real.sin θ ^ 2) / 2 := by
    linear_combination (Real.cos θ ^ 2 - Real.sin θ ^ 2) / 4 * h2
  have hsq : (Real.cos θ * (Real.sqrt 2 / 2) - Real.sin θ * (Real.sqrt 2 / 2)) ^ 2 *
      (Real.sin θ * (Real.sqrt 2 / 2) + Real.cos θ * (Real.sqrt 2 / 2)) ^ 2 =
      ((Real.cos θ ^ 2 - Real.sin θ ^ 2) / 2) ^ 2 := by
    rw [← mul_pow, hmul]
  rw [hsq]
  linear_combination (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1) / 4 * hsc

private lemma pfp_empirical_orth_pair {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) (α : ℝ) :
    pfp p (FiniteFrame.empiricalSphereMeasure (by omega : 1 ≤ 2)
      (angleConfig ![α, α + Real.pi / 2])) = minPfp p 2 := by
  rw [pfp_def, minPfp_def,
    FiniteFrame.probFramePotential_empiricalSphereMeasure (by omega : 1 ≤ 2),
    FiniteFrame.minProbFramePotential_eq_inv (by omega : 1 ≤ 2) hp₀ hp₂.le]
  have hfp : FiniteFrame.sphereOffDiagPotential p (angleConfig ![α, α + Real.pi / 2]) = 0 := by
    change fp p (angleConfig ![α, α + Real.pi / 2]) = 0
    rw [fp_angleConfig, Fin.sum_univ_two]
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show α - (α + Real.pi / 2) = -(Real.pi / 2) by ring,
      show α + Real.pi / 2 - α = Real.pi / 2 by ring,
      Real.cos_neg, Real.cos_pi_div_two, abs_zero, Real.zero_rpow hp₀.ne', add_zero]
  rw [hfp]
  norm_num

/-- For $0 < p < 2$, the minimizer of $\mathrm{PFP}_{p, 2}$ on $S^1$ is not literally unique:
there exists a minimizing probability measure distinct from the standard basis measure. -/
theorem errata_prob_minimizer_nonunique {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) :
    ∃ μ : ProbabilityMeasure (UnitSphereVec 2),
      pfp p μ = minPfp p 2 ∧ μ ≠ FiniteFrame.stdBasisProbMeasure (by omega) := by
  let μ₁ := FiniteFrame.empiricalSphereMeasure (by omega : 1 ≤ 2)
    (angleConfig ![0, 0 + Real.pi / 2])
  let μ₂ := FiniteFrame.empiricalSphereMeasure (by omega : 1 ≤ 2)
    (angleConfig ![Real.pi / 4, Real.pi / 4 + Real.pi / 2])
  have h₁ : pfp p μ₁ = minPfp p 2 := pfp_empirical_orth_pair hp₀ hp₂ 0
  have h₂ : pfp p μ₂ = minPfp p 2 := pfp_empirical_orth_pair hp₀ hp₂ (Real.pi / 4)
  have hne : μ₁ ≠ μ₂ := by
    intro heq
    have hint : ∫ x, quadTestFn x ∂(μ₁ : Measure (UnitSphereVec 2)) =
        ∫ x, quadTestFn x ∂(μ₂ : Measure (UnitSphereVec 2)) := by
      rw [heq]
    simp only [μ₁, μ₂, FiniteFrame.integral_empiricalSphereMeasure, Fin.sum_univ_two,
      angleConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_add, show Real.pi / 4 + Real.pi / 2 = 3 * Real.pi / 4 by ring,
      quadTestFn_circleVec_zero, quadTestFn_circleVec_pi_div_two,
      quadTestFn_circleVec_pi_div_four, quadTestFn_circleVec_three_pi_div_four] at hint
    norm_num at hint
  by_cases hstd : μ₁ = FiniteFrame.stdBasisProbMeasure (by omega)
  · exact ⟨μ₂, h₂, fun h ↦ hne (hstd.trans h.symm)⟩
  · exact ⟨μ₁, h₁, hstd⟩

/-- For every $p > 0$ (in particular $0 < p < 2$), there exist optimal planar configurations
$X_N \in S(N, 2)$ and a continuous test function $f \in C(S^1, \mathbb{R})$ (namely
$f(x, y) = x^2 y^2$) for which the empirical integrals $\int_{S^1} f\,d\nu_{X_N}$ fail to
converge to $(f(1, 0) + f(0, 1)) / 2$. -/
theorem errata_eq_ws_rotated_minimizers {p : ℝ} (hp₀ : 0 < p) :
    ∃ (X : (N : ℕ) → SphereConfig (N + 2) 2) (f : C(UnitSphereVec 2, ℝ)),
      (∀ N, IsOptimalConfig p (X N)) ∧
      ¬ Filter.Tendsto
        (fun N : ℕ ↦ ∫ x, f x ∂(FiniteFrame.empiricalSphereMeasure
          (Nat.le_add_left 1 (N + 1)) (X N) : Measure (UnitSphereVec 2)))
        Filter.atTop
        (𝓝 ((f (circleVec 0) + f (circleVec (Real.pi / 2))) / 2)) := by
  choose Y hY using fun N : ℕ ↦ exists_isOptimalConfig (p := p) (by omega : 1 ≤ 2) hp₀ (N + 2)
  have htarget : (quadTestFn (circleVec 0) + quadTestFn (circleVec (Real.pi / 2))) / 2 = 0 := by
    rw [quadTestFn_circleVec_zero, quadTestFn_circleVec_pi_div_two]; norm_num
  by_cases htY : Filter.Tendsto
      (fun N : ℕ ↦ ∫ x, quadTestFn x ∂(FiniteFrame.empiricalSphereMeasure
        (Nat.le_add_left 1 (N + 1)) (Y N) : Measure (UnitSphereVec 2)))
      Filter.atTop (𝓝 0)
  · let X : (N : ℕ) → SphereConfig (N + 2) 2 := fun N i ↦
      ⟨rot2D (Real.pi / 4) (Y N i : EuclideanSpace ℝ (Fin 2)), by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩
    have hXopt : ∀ N, IsOptimalConfig p (X N) := fun N ↦
      isOptimalConfig_of_configEquiv (hY N) (by
        rw [configEquiv_def]
        exact ⟨rot2D (Real.pi / 4), 1, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ ↦ by simp [X]⟩)
    refine ⟨X, quadTestFn, hXopt, ?_⟩
    rw [htarget]
    have hXint : ∀ N : ℕ,
        ∫ x, quadTestFn x ∂(FiniteFrame.empiricalSphereMeasure
          (Nat.le_add_left 1 (N + 1)) (X N) : Measure (UnitSphereVec 2)) =
        1 / 4 - ∫ x, quadTestFn x ∂(FiniteFrame.empiricalSphereMeasure
          (Nat.le_add_left 1 (N + 1)) (Y N) : Measure (UnitSphereVec 2)) := by
      intro N
      rw [FiniteFrame.integral_empiricalSphereMeasure, FiniteFrame.integral_empiricalSphereMeasure]
      have hsum : ∑ i : Fin (N + 2), quadTestFn (X N i) =
          ((N + 2 : ℕ) : ℝ) * (1 / 4) - ∑ i : Fin (N + 2), quadTestFn (Y N i) := by
        simp_rw [X, quadTestFn_rot2D_pi_div_four, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum, mul_sub]
      have hpos : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have htX : Filter.Tendsto
        (fun N : ℕ ↦ ∫ x, quadTestFn x ∂(FiniteFrame.empiricalSphereMeasure
          (Nat.le_add_left 1 (N + 1)) (X N) : Measure (UnitSphereVec 2)))
        Filter.atTop (𝓝 (1 / 4 : ℝ)) := by
      simp_rw [hXint]
      simpa using tendsto_const_nhds.sub htY
    intro ht0
    have hcontra : (1 / 4 : ℝ) = 0 := tendsto_nhds_unique htX ht0
    norm_num at hcontra
  · refine ⟨Y, quadTestFn, hY, ?_⟩
    rwa [htarget]

/-! ### Even-$N$ planar optimality and uniqueness -/

/-- For even $N$ and $0 < p \le 2$, the minimal planar $p$-frame potential equals
$(N^2 - 2N) / 2$ and is attained by $X_N^\perp$. -/
theorem even_minFp {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) {N : ℕ} (hN : Even N) :
    minFp p N 2 = ((N : ℝ) ^ 2 - 2 * (N : ℝ)) / 2 ∧ IsOptimalConfig p (configPerp N) := by
  have hfp : fp p (configPerp N) = ((N : ℝ) ^ 2 - 2 * (N : ℝ)) / 2 :=
    fp_configPerp_even hp₀ hN
  have hle : minFp p N 2 ≤ ((N : ℝ) ^ 2 - 2 * (N : ℝ)) / 2 :=
    hfp ▸ minFp_le (configPerp N)
  have hge : ((N : ℝ) ^ 2 - 2 * (N : ℝ)) / 2 ≤ minFp p N 2 := by
    obtain ⟨X, hX⟩ := exists_fp_eq_min (p := p) (by omega : 1 ≤ 2) hp₀ N
    have hw := FiniteFrame.welch_offDiag_lower_bound (by omega : 1 ≤ 2) hp₀ hp₂ X
    rw [fp_def] at hX
    rw [hX] at hw
    linarith
  have hmin : minFp p N 2 = ((N : ℝ) ^ 2 - 2 * (N : ℝ)) / 2 := le_antisymm hle hge
  exact ⟨hmin, isOptimalConfig_iff.mpr (hfp.trans hmin.symm)⟩

/-- For even $N$ and $0 < p < 2$, $X_N^\perp$ is the unique optimal planar configuration up to
orthogonal transformations, permutations, and sign flips. -/
theorem even_unique_optimal {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) {N : ℕ} (hN : Even N) :
    IsUniqueOptimalConfig p (configPerp N) := by
  obtain ⟨hmin, hopt_perp⟩ := even_minFp hp₀ hp₂.le hN
  refine isUniqueOptimalConfig_iff.mpr ⟨hopt_perp, fun Y hY ↦ ?_⟩
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [configEquiv_def]
    exact ⟨LinearIsometryEquiv.refl ℝ _, 1, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun i ↦ Fin.elim0 i⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  have hY_welch : FiniteFrame.sphereOffDiagPotential p Y = (N : ℝ) ^ 2 / (2 : ℕ) - (N : ℝ) := by
    have h1 := isOptimalConfig_iff.mp hY
    rw [hmin] at h1
    push_cast
    linarith
  obtain ⟨horth, hmom⟩ := (FiniteFrame.sphereOffDiagPotential_eq_welch_iff
    (by omega : 1 ≤ 2) hp₀ hp₂ Y).mp hY_welch
  let i₀ : Fin N := ⟨0, hNpos⟩
  obtain ⟨θ₀, -, hθ₀⟩ := exists_angle_circleVec (Y i₀)
  let U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := rot2D (-θ₀)
  have hUi₀ : U (Y i₀ : EuclideanSpace ℝ (Fin 2)) =
      (circleVec 0 : EuclideanSpace ℝ (Fin 2)) := by
    dsimp only [U]
    rw [← hθ₀, rot2D_circleVec, add_neg_cancel]
  have hinner0 : ∀ i : Fin N,
      (U (Y i : EuclideanSpace ℝ (Fin 2))) 0 =
        ⟪(Y i : EuclideanSpace ℝ (Fin 2)), (Y i₀ : EuclideanSpace ℝ (Fin 2))⟫_ℝ := by
    intro i
    have h := U.inner_map_map (Y i : EuclideanSpace ℝ (Fin 2)) (Y i₀ : EuclideanSpace ℝ (Fin 2))
    rw [hUi₀, PiLp.inner_apply, Fin.sum_univ_two] at h
    simp only [RCLike.inner_apply, conj_trivial, circleVec_apply_zero, circleVec_apply_one,
      Real.cos_zero, Real.sin_zero, zero_mul, add_zero, one_mul] at h
    exact h
  have hunitU : ∀ i : Fin N,
      (U (Y i : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
        (U (Y i : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 := by
    intro i
    have hn : ‖U (Y i : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere, one_pow]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two] at hn
    simpa [RCLike.inner_apply, conj_trivial, sq] using hn
  have hval0 : ∀ i : Fin N,
      U (Y i : EuclideanSpace ℝ (Fin 2)) 0 = 0 ∨
        |U (Y i : EuclideanSpace ℝ (Fin 2)) 0| = 1 := by
    intro i
    rw [hinner0 i]
    rcases eq_or_ne i i₀ with rfl | hne
    · right
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      norm_num
    · exact horth i i₀ hne
  let A : Finset (Fin N) := Finset.univ.filter fun i ↦ U (Y i : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0
  have hsq_sum : ∑ i : Fin N, (U (Y i : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 = (N : ℝ) / 2 := by
    have hterm : ∀ i : Fin N, (U (Y i : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 =
        ((Y i₀ : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 *
          ((Y i : EuclideanSpace ℝ (Fin 2)) 0 * (Y i : EuclideanSpace ℝ (Fin 2)) 0) +
        2 * ((Y i₀ : EuclideanSpace ℝ (Fin 2)) 0 * (Y i₀ : EuclideanSpace ℝ (Fin 2)) 1) *
          ((Y i : EuclideanSpace ℝ (Fin 2)) 0 * (Y i : EuclideanSpace ℝ (Fin 2)) 1) +
        ((Y i₀ : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 *
          ((Y i : EuclideanSpace ℝ (Fin 2)) 1 * (Y i : EuclideanSpace ℝ (Fin 2)) 1) := by
      intro i
      rw [hinner0 i, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h00 := hmom 0 0
    have h01 := hmom 0 1
    have h11 := hmom 1 1
    simp only [↓reduceIte, Fin.reduceEq] at h00 h01 h11
    rw [h00, h01, h11]
    have hy0 : ((Y i₀ : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
        ((Y i₀ : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 := by
      have hn : ‖(Y i₀ : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [norm_eq_of_mem_sphere, one_pow]
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two] at hn
      simpa [RCLike.inner_apply, conj_trivial, sq] using hn
    push_cast
    linear_combination ((N : ℝ) / 2) * hy0
  have hsq_card : ∑ i : Fin N, (U (Y i : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 = (A.card : ℝ) := by
    have hterm : ∀ i : Fin N,
        (U (Y i : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 = if i ∈ A then (1 : ℝ) else 0 := by
      intro i
      rcases hval0 i with h0 | h1
      · have hnot : i ∉ A := by simp [A, h0]
        simp [h0, hnot]
      · have hne : U (Y i : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0 := by
          intro hz; rw [hz, abs_zero] at h1; norm_num at h1
        have hmem : i ∈ A := by simp [A, hne]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), ← sq_abs, h1, one_pow]
    simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hA_card : A.card = (N + 1) / 2 := by
    obtain ⟨k, rfl⟩ := hN
    have hreal : (A.card : ℝ) = ((k + k : ℕ) : ℝ) / 2 := hsq_card.symm.trans hsq_sum
    have h2 : (2 * A.card : ℕ) = k + k := by
      have : ((2 * A.card : ℕ) : ℝ) = ((k + k : ℕ) : ℝ) := by
        push_cast at hreal ⊢
        linarith
      exact Nat.cast_injective this
    omega
  let B : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < (N + 1) / 2
  have hB_card : B.card = (N + 1) / 2 := by
    have hBm : B = Finset.map (Fin.castLEEmb (by omega : (N + 1) / 2 ≤ N)) Finset.univ := by
      ext i
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    rw [hBm, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard1 : Fintype.card {x : Fin N // x ∈ B} = Fintype.card {x : Fin N // x ∈ A} := by
    simp [Fintype.card_coe, hA_card, hB_card]
  have hcard2 : Fintype.card {x : Fin N // x ∉ B} = Fintype.card {x : Fin N // x ∉ A} := by
    have h1 : Fintype.card {x : Fin N // x ∉ B} = N - B.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have h2 : Fintype.card {x : Fin N // x ∉ A} = N - A.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    omega
  let e₁ : {x : Fin N // x ∈ B} ≃ {x : Fin N // x ∈ A} := Fintype.equivOfCardEq hcard1
  let e₂ : {x : Fin N // x ∉ B} ≃ {x : Fin N // x ∉ A} := Fintype.equivOfCardEq hcard2
  let π : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (· ∈ B)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ A)))
  have hπ_mem : ∀ i : Fin N, π i ∈ A ↔ (i : ℕ) < (N + 1) / 2 := by
    intro i
    by_cases hi : i ∈ B
    · have hπi : π i = (e₁ ⟨i, hi⟩).1 := by
        simp [π, Equiv.sumCompl_symm_apply_of_pos hi]
      rw [hπi]
      exact ⟨fun _ ↦ (Finset.mem_filter.mp hi).2, fun _ ↦ (e₁ ⟨i, hi⟩).2⟩
    · have hπi : π i = (e₂ ⟨i, hi⟩).1 := by
        simp [π, Equiv.sumCompl_symm_apply_of_neg hi]
      rw [hπi]
      have hnotA : (e₂ ⟨i, hi⟩).1 ∉ A := (e₂ ⟨i, hi⟩).2
      have hnotlt : ¬ (i : ℕ) < (N + 1) / 2 := fun hlt ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact ⟨fun h ↦ absurd h hnotA, fun h ↦ absurd h hnotlt⟩
  let s : Fin N → ℝ := fun i ↦
    if (i : ℕ) < (N + 1) / 2 then U (Y (π i) : EuclideanSpace ℝ (Fin 2)) 0
    else U (Y (π i) : EuclideanSpace ℝ (Fin 2)) 1
  rw [configEquiv_def]
  refine ⟨U, π, s, fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [s]
    split_ifs with hi
    · have hmem : π i ∈ A := (hπ_mem i).mpr hi
      have hne : U (Y (π i) : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0 := (Finset.mem_filter.mp hmem).2
      have habs : |U (Y (π i) : EuclideanSpace ℝ (Fin 2)) 0| = 1 :=
        (hval0 (π i)).resolve_left hne
      exact eq_or_eq_neg_of_abs_eq habs
    · have hnotA : π i ∉ A := fun h ↦ hi ((hπ_mem i).mp h)
      have hz0 : U (Y (π i) : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by
        by_contra hne
        exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have hsq1 : (U (Y (π i) : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 := by
        have hu := hunitU (π i)
        rw [hz0, zero_pow two_ne_zero, zero_add] at hu
        exact hu
      exact sq_eq_one_iff.mp hsq1
  · ext j
    change (FiniteFrame.planarPerpConfig N i : EuclideanSpace ℝ (Fin 2)) j = _
    rw [FiniteFrame.planarPerpConfig_def]
    dsimp only [s]
    split_ifs with hi
    · have hmem : π i ∈ A := (hπ_mem i).mpr hi
      have hne : U (Y (π i) : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0 := (Finset.mem_filter.mp hmem).2
      have habs : |U (Y (π i) : EuclideanSpace ℝ (Fin 2)) 0| = 1 :=
        (hval0 (π i)).resolve_left hne
      have hsq0 : (U (Y (π i) : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 = 1 := by
        rw [← sq_abs, habs, one_pow]
      have hz1 : U (Y (π i) : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
        have hu := hunitU (π i)
        have : (U (Y (π i) : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp this
      fin_cases j
      · simp [PiLp.smul_apply, smul_eq_mul, ← sq, hsq0]
      · simp [PiLp.smul_apply, smul_eq_mul, hz1]
    · have hnotA : π i ∉ A := fun h ↦ hi ((hπ_mem i).mp h)
      have hz0 : U (Y (π i) : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by
        by_contra hne
        exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have hsq1 : (U (Y (π i) : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 := by
        have hu := hunitU (π i)
        rw [hz0, zero_pow two_ne_zero, zero_add] at hu
        exact hu
      fin_cases j
      · simp [PiLp.smul_apply, smul_eq_mul, hz0]
      · simp [PiLp.smul_apply, smul_eq_mul, ← sq, hsq1]

/-! ### Harmonic frames at $p = 2$ and $p = 4$, and threshold bound $p(N) < 2$ -/

private lemma sum_cos_sin_two_mul_pi_div {N k : ℕ} (hN : 0 < N) (hk : ¬ N ∣ k) :
    (∑ j : Fin N, Real.cos (2 * (k : ℝ) * (j : ℝ) * Real.pi / (N : ℝ))) = 0 ∧
    (∑ j : Fin N, Real.sin (2 * (k : ℝ) * (j : ℝ) * Real.pi / (N : ℝ))) = 0 := by
  let ζ : ℂ := Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I / (N : ℂ))
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpow : ∀ j : ℕ, ζ ^ j =
      Complex.exp (((2 * (k : ℝ) * (j : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro j
    rw [show ζ ^ j = Complex.exp ((j : ℂ) * (2 * (k : ℂ) * Real.pi * Complex.I / (N : ℂ))) from
      (Complex.exp_nat_mul _ j).symm]
    congr 1
    push_cast
    ring
  have hζN : ζ ^ N = 1 := by
    rw [show ζ ^ N = Complex.exp ((N : ℂ) * (2 * (k : ℂ) * Real.pi * Complex.I / (N : ℂ))) from
      (Complex.exp_nat_mul _ N).symm]
    rw [show (N : ℂ) * (2 * (k : ℂ) * Real.pi * Complex.I / (N : ℂ)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp]
    rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : ((k : ℂ) / (N : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have : 2 * (k : ℂ) * Real.pi * Complex.I / (N : ℂ) =
          ((k : ℂ) / (N : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [← this, hn]
    have hdiv : (k : ℂ) / (N : ℂ) = (n : ℂ) := mul_right_cancel₀ h2piI hmul
    have hknC : (k : ℂ) = (n : ℂ) * (N : ℂ) := (div_eq_iff hN_ne).mp hdiv
    have hknR : (k : ℝ) = (n : ℝ) * (N : ℝ) := by
      have := congrArg Complex.re hknC
      simpa using this
    have hknZ : (k : ℤ) = n * (N : ℤ) := by
      have : ((k : ℤ) : ℝ) = ((n * (N : ℤ) : ℤ) : ℝ) := by push_cast; exact hknR
      exact Int.cast_injective this
    have hn_nonneg : 0 ≤ n := by
      by_contra hneg
      have h1 : n * (N : ℤ) < 0 := mul_neg_of_neg_of_pos (by omega) (by omega)
      omega
    have hknN : k = N * n.toNat := by
      zify
      rw [Int.toNat_of_nonneg hn_nonneg, mul_comm]
      exact hknZ
    exact hk ⟨n.toNat, hknN⟩
  have hsumC : ∑ j : Fin N, ζ ^ (j : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ζ ^ j), geom_sum_eq hζ_ne, hζN, sub_self, zero_div]
  have hre : (∑ j : Fin N, ζ ^ (j : ℕ)).re = 0 := by rw [hsumC]; rfl
  have him : (∑ j : Fin N, ζ ^ (j : ℕ)).im = 0 := by rw [hsumC]; rfl
  rw [Complex.re_sum] at hre
  rw [Complex.im_sum] at him
  simp_rw [hpow, Complex.exp_ofReal_mul_I_re] at hre
  simp_rw [hpow, Complex.exp_ofReal_mul_I_im] at him
  exact ⟨hre, him⟩

/-- Configuration matrix identity $X_N^{(h)} (X_N^{(h)})^T = (N / 2) I_2$ for $N \ge 2$. -/
theorem configMatrix_configHarmonic {N : ℕ} (hN : 2 ≤ N) :
    configMatrix (configHarmonic N) = ((N : ℝ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hndiv : ¬ N ∣ 1 := by
    intro ⟨m, hm⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · omega
    · have : 2 * 1 ≤ N * m := Nat.mul_le_mul hN (Nat.one_le_iff_ne_zero.mpr hm0)
      omega
  obtain ⟨hcos, hsin⟩ := sum_cos_sin_two_mul_pi_div (by omega : 0 < N) hndiv
  ext a b
  rw [configMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, mul_one, configHarmonic_apply,
      circleVec_apply_zero]
    have hsq : ∀ j : Fin N,
        Real.cos ((j : ℝ) * Real.pi / (N : ℝ)) * Real.cos ((j : ℝ) * Real.pi / (N : ℝ)) =
          1 / 2 + (1 / 2) * Real.cos (2 * (1 : ℕ) * (j : ℝ) * Real.pi / (N : ℝ)) := by
      intro j
      have h2 := Real.cos_two_mul ((j : ℝ) * Real.pi / (N : ℝ))
      rw [show 2 * ((j : ℝ) * Real.pi / (N : ℝ)) =
          2 * ((1 : ℕ) : ℝ) * (j : ℝ) * Real.pi / (N : ℝ) by push_cast; ring] at h2
      linarith [sq (Real.cos ((j : ℝ) * Real.pi / (N : ℝ)))]
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_one]
    rw [show ∑ j : Fin N, Real.cos (2 * (1 : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) = 0 from by
      simpa using hcos]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero,
      configHarmonic_apply, circleVec_apply_zero, circleVec_apply_one]
    have hprod : ∀ j : Fin N,
        Real.cos ((j : ℝ) * Real.pi / (N : ℝ)) * Real.sin ((j : ℝ) * Real.pi / (N : ℝ)) =
          (1 / 2) * Real.sin (2 * ((1 : ℕ) : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) := by
      intro j
      have h2 := Real.sin_two_mul ((j : ℝ) * Real.pi / (N : ℝ))
      rw [show 2 * ((j : ℝ) * Real.pi / (N : ℝ)) =
          2 * ((1 : ℕ) : ℝ) * (j : ℝ) * Real.pi / (N : ℝ) by push_cast; ring] at h2
      linarith
    simp_rw [hprod, ← Finset.mul_sum, Nat.cast_one]
    rw [show ∑ j : Fin N, Real.sin (2 * (1 : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) = 0 from by
      simpa using hsin, mul_zero]
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero,
      configHarmonic_apply, circleVec_apply_zero, circleVec_apply_one]
    have hprod : ∀ j : Fin N,
        Real.sin ((j : ℝ) * Real.pi / (N : ℝ)) * Real.cos ((j : ℝ) * Real.pi / (N : ℝ)) =
          (1 / 2) * Real.sin (2 * ((1 : ℕ) : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) := by
      intro j
      have h2 := Real.sin_two_mul ((j : ℝ) * Real.pi / (N : ℝ))
      rw [show 2 * ((j : ℝ) * Real.pi / (N : ℝ)) =
          2 * ((1 : ℕ) : ℝ) * (j : ℝ) * Real.pi / (N : ℝ) by push_cast; ring] at h2
      linarith
    simp_rw [hprod, ← Finset.mul_sum, Nat.cast_one]
    rw [show ∑ j : Fin N, Real.sin (2 * (1 : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) = 0 from by
      simpa using hsin, mul_zero]
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, mul_one, configHarmonic_apply,
      circleVec_apply_one]
    have hsq : ∀ j : Fin N,
        Real.sin ((j : ℝ) * Real.pi / (N : ℝ)) * Real.sin ((j : ℝ) * Real.pi / (N : ℝ)) =
          1 / 2 - (1 / 2) * Real.cos (2 * ((1 : ℕ) : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) := by
      intro j
      have h2 := Real.cos_two_mul ((j : ℝ) * Real.pi / (N : ℝ))
      have hsc := Real.sin_sq_add_cos_sq ((j : ℝ) * Real.pi / (N : ℝ))
      rw [show 2 * ((j : ℝ) * Real.pi / (N : ℝ)) =
          2 * ((1 : ℕ) : ℝ) * (j : ℝ) * Real.pi / (N : ℝ) by push_cast; ring] at h2
      linarith [sq (Real.sin ((j : ℝ) * Real.pi / (N : ℝ))),
        sq (Real.cos ((j : ℝ) * Real.pi / (N : ℝ)))]
    simp_rw [hsq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_one]
    rw [show ∑ j : Fin N, Real.cos (2 * (1 : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) = 0 from by
      simpa using hcos]
    ring

/-- The harmonic frame $X_N^{(h)}$ is an $(N / 2)$-tight frame in $\mathbb{R}^2$ for $N \ge 3$. -/
theorem isTight_configHarmonic {N : ℕ} (hN : 3 ≤ N) :
    FiniteFrame.IsTight ℝ ((N : ℝ) / 2)
      (fun i : Fin N ↦ (configHarmonic N i : EuclideanSpace ℝ (Fin 2))) := by
  have hiff := FiniteFrame.isTight_iff_sphereOffDiagPotential_two_eq_welch
    (by omega : 1 ≤ N) (by omega : 1 ≤ 2) (configHarmonic N)
  have hwelch : FiniteFrame.sphereOffDiagPotential 2 (configHarmonic N) =
      (N : ℝ) ^ 2 / (2 : ℕ) - (N : ℝ) := by
    rw [FiniteFrame.sphereOffDiagPotential_two_eq_welch_iff (by omega : 1 ≤ 2)]
    intro a b
    have hcm := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M a b)
      (configMatrix_configHarmonic (by omega : 2 ≤ N))
    simp only [configMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Nat.cast_ofNat] at hcm ⊢
    split_ifs at hcm ⊢ <;> linarith
  simpa only [Nat.cast_ofNat] using hiff.mpr hwelch

/-- At $p = 2$, for every $N \ge 3$, the harmonic frame $X_N^{(h)}$ attains the minimal
off-diagonal frame potential $N^2 / 2 - N$. -/
theorem isOptimalConfig_two_configHarmonic {N : ℕ} (hN : 3 ≤ N) :
    fp 2 (configHarmonic N) = (N : ℝ) ^ 2 / 2 - (N : ℝ) ∧
      minFp 2 N 2 = (N : ℝ) ^ 2 / 2 - (N : ℝ) ∧
      IsOptimalConfig 2 (configHarmonic N) := by
  have hfp : fp 2 (configHarmonic N) = (N : ℝ) ^ 2 / 2 - (N : ℝ) := by
    have ht := isTight_configHarmonic hN
    have hiff := FiniteFrame.isTight_iff_sphereOffDiagPotential_two_eq_welch
      (by omega : 1 ≤ N) (by omega : 1 ≤ 2) (configHarmonic N)
    simpa only [Nat.cast_ofNat] using hiff.mp (by simpa only [Nat.cast_ofNat] using ht)
  have hle : minFp 2 N 2 ≤ (N : ℝ) ^ 2 / 2 - (N : ℝ) :=
    hfp ▸ minFp_le (configHarmonic N)
  have hge : (N : ℝ) ^ 2 / 2 - (N : ℝ) ≤ minFp 2 N 2 := by
    obtain ⟨X, hX⟩ := exists_fp_eq_min (p := 2) (by omega : 1 ≤ 2) (by norm_num) N
    have hw := FiniteFrame.welch_offDiag_lower_bound (by omega : 1 ≤ 2)
      (by norm_num : (0 : ℝ) < 2) le_rfl X
    rw [fp_def] at hX
    rw [hX] at hw
    simpa only [Nat.cast_ofNat] using hw
  have hmin : minFp 2 N 2 = (N : ℝ) ^ 2 / 2 - (N : ℝ) := le_antisymm hle hge
  exact ⟨hfp, hmin, isOptimalConfig_iff.mpr (hfp.trans hmin.symm)⟩

private lemma continuousAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun p ↦ ∑ i ∈ s, f i p) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For every odd $N \ge 3$, the threshold exponent $p(N)$ satisfies $p(N) < 2$. -/
theorem pThreshold_lt_two_of_odd {N : ℕ} (hodd : Odd N) (hN : 3 ≤ N) :
    pThreshold N < 2 := by
  have hcont : ContinuousAt (fun p : ℝ ↦ fp p (configHarmonic N)) 2 := by
    have hfun : (fun p : ℝ ↦ fp p (configHarmonic N)) =
        fun p : ℝ ↦ ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k,
          |⟪(configHarmonic N k : EuclideanSpace ℝ (Fin 2)),
            (configHarmonic N l : EuclideanSpace ℝ (Fin 2))⟫_ℝ| ^ p := by
      funext p; exact fp_eq_sum_erase p (configHarmonic N)
    rw [hfun]
    refine continuousAt_finset_sum _ _ _ fun k _ ↦ continuousAt_finset_sum _ _ _ fun l _ ↦ ?_
    set c : ℝ := |⟪(configHarmonic N k : EuclideanSpace ℝ (Fin 2)),
      (configHarmonic N l : EuclideanSpace ℝ (Fin 2))⟫_ℝ|
    by_cases hc : c = 0
    · have hev : (fun p : ℝ ↦ c ^ p) =ᶠ[𝓝 (2 : ℝ)] (fun _ : ℝ ↦ (0 : ℝ)) := by
        filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 2)] with p hp
        rw [hc, Real.zero_rpow hp.ne']
      exact continuousAt_const.congr hev.symm
    · exact continuousAt_const.rpow continuousAt_id (Or.inl hc)
  have hfp2 : fp 2 (configHarmonic N) < ((N : ℝ) - 1) ^ 2 / 2 := by
    rw [(isOptimalConfig_two_configHarmonic hN).1]
    linarith
  have hev : ∀ᶠ p : ℝ in 𝓝 (2 : ℝ), fp p (configHarmonic N) < ((N : ℝ) - 1) ^ 2 / 2 :=
    hcont.eventually (gt_mem_nhds hfp2)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set q : ℝ := 2 - min (ε / 2) 1
  have hq0 : 0 < q := by
    have : min (ε / 2) 1 ≤ 1 := min_le_right _ _
    linarith
  have hq2 : q < 2 := by
    have : 0 < min (ε / 2) 1 := lt_min (by linarith) zero_lt_one
    linarith
  have hq_dist : dist q 2 < ε := by
    rw [Real.dist_eq, show q - 2 = -min (ε / 2) 1 by ring, abs_neg,
      abs_of_pos (lt_min (by linarith) zero_lt_one)]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hfpq : fp q (configHarmonic N) < ((N : ℝ) - 1) ^ 2 / 2 := hball hq_dist
  rw [pThreshold_def, FiniteFrame.planarThresholdExponent_def]
  have hnonempty : {p₀ : ℝ | 0 ≤ p₀ ∧ ∀ p ∈ Set.Ioo 0 p₀,
      FiniteFrame.sphereOffDiagPotential p (FiniteFrame.planarPerpConfig N) =
        FiniteFrame.minSphereOffDiagPotential p N 2}.Nonempty :=
    ⟨0, le_rfl, fun _ hp ↦ absurd (hp.1.trans hp.2) (lt_irrefl _)⟩
  have hle_q : sSup {p₀ : ℝ | 0 ≤ p₀ ∧ ∀ p ∈ Set.Ioo 0 p₀,
      FiniteFrame.sphereOffDiagPotential p (FiniteFrame.planarPerpConfig N) =
        FiniteFrame.minSphereOffDiagPotential p N 2} ≤ q := by
    refine csSup_le hnonempty fun p₀ hp₀ ↦ ?_
    by_contra hgt
    push Not at hgt
    have heq := hp₀.2 q ⟨hq0, hgt⟩
    have hperp : fp q (configPerp N) = ((N : ℝ) - 1) ^ 2 / 2 := fp_configPerp_odd hq0 hodd
    have hmin_le : minFp q N 2 ≤ fp q (configHarmonic N) := minFp_le (configHarmonic N)
    change fp q (configPerp N) = minFp q N 2 at heq
    linarith
  exact hle_q.trans_lt hq2

private lemma sum_cos_sub_eq_sq_add_sq {N : ℕ} (φ : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, Real.cos (φ i - φ j) =
      (∑ i : Fin N, Real.cos (φ i)) ^ 2 + (∑ i : Fin N, Real.sin (φ i)) ^ 2 := by
  have hexp : ∀ i j : Fin N,
      Real.cos (φ i - φ j) =
        Real.cos (φ i) * Real.cos (φ j) + Real.sin (φ i) * Real.sin (φ j) :=
    fun i j ↦ Real.cos_sub (φ i) (φ j)
  simp_rw [hexp, Finset.sum_add_distrib]
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum]

private lemma fp_four_angleConfig_five (θ : Fin 5 → ℝ) :
    fp 4 (angleConfig θ) =
      35 / 8 +
        (1 / 2) * ((∑ i : Fin 5, Real.cos (2 * θ i)) ^ 2 +
          (∑ i : Fin 5, Real.sin (2 * θ i)) ^ 2) +
        (1 / 8) * ((∑ i : Fin 5, Real.cos (4 * θ i)) ^ 2 +
          (∑ i : Fin 5, Real.sin (4 * θ i)) ^ 2) := by
  rw [fp_angleConfig]
  have hcos4 : ∀ t : ℝ, |Real.cos t| ^ (4 : ℝ) =
      3 / 8 + (1 / 2) * Real.cos (2 * t) + (1 / 8) * Real.cos (4 * t) := by
    intro t
    have hpow : |Real.cos t| ^ (4 : ℝ) = Real.cos t ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |Real.cos t| ^ 4 = (|Real.cos t| ^ 2) ^ 2 by ring, sq_abs]
      ring
    rw [hpow]
    have h2 := Real.cos_two_mul t
    have h4 := Real.cos_two_mul (2 * t)
    rw [show 2 * (2 * t) = 4 * t by ring] at h4
    nlinarith [sq (Real.cos t), sq (Real.cos (2 * t))]
  have hfull : ∑ i : Fin 5, ∑ j : Fin 5, |Real.cos (θ i - θ j)| ^ (4 : ℝ) =
      5 + ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, |Real.cos (θ i - θ j)| ^ (4 : ℝ) := by
    have hdiag : ∀ i : Fin 5,
        ∑ j : Fin 5, |Real.cos (θ i - θ j)| ^ (4 : ℝ) =
          1 + ∑ j ∈ Finset.univ.erase i, |Real.cos (θ i - θ j)| ^ (4 : ℝ) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, Real.cos_zero, abs_one,
        Real.one_rpow]
    simp_rw [hdiag, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hfull_eval : ∑ i : Fin 5, ∑ j : Fin 5, |Real.cos (θ i - θ j)| ^ (4 : ℝ) =
      75 / 8 +
        (1 / 2) * ((∑ i : Fin 5, Real.cos (2 * θ i)) ^ 2 +
          (∑ i : Fin 5, Real.sin (2 * θ i)) ^ 2) +
        (1 / 8) * ((∑ i : Fin 5, Real.cos (4 * θ i)) ^ 2 +
          (∑ i : Fin 5, Real.sin (4 * θ i)) ^ 2) := by
    simp_rw [hcos4, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h2eq : ∑ i : Fin 5, ∑ j : Fin 5, Real.cos (2 * (θ i - θ j)) =
        (∑ i : Fin 5, Real.cos (2 * θ i)) ^ 2 + (∑ i : Fin 5, Real.sin (2 * θ i)) ^ 2 := by
      simpa [mul_sub] using sum_cos_sub_eq_sq_add_sq (fun i : Fin 5 ↦ 2 * θ i)
    have h4eq : ∑ i : Fin 5, ∑ j : Fin 5, Real.cos (4 * (θ i - θ j)) =
        (∑ i : Fin 5, Real.cos (4 * θ i)) ^ 2 + (∑ i : Fin 5, Real.sin (4 * θ i)) ^ 2 := by
      simpa [mul_sub] using sum_cos_sub_eq_sq_add_sq (fun i : Fin 5 ↦ 4 * θ i)
    rw [h2eq, h4eq]
    norm_num
  linarith

/-- At $p = 4$ and $N = 5$, the harmonic frame $X_5^{(h)}$ attains the minimal off-diagonal
$4$-frame potential $35 / 8$. -/
theorem isOptimalConfig_four_configHarmonic_five :
    fp 4 (configHarmonic 5) = 35 / 8 ∧
      minFp 4 5 2 = 35 / 8 ∧
      IsOptimalConfig 4 (configHarmonic 5) := by
  have hfp : fp 4 (configHarmonic 5) = 35 / 8 := by
    rw [configHarmonic_def, fp_four_angleConfig_five]
    obtain ⟨hc1, hs1⟩ := sum_cos_sin_two_mul_pi_div (N := 5) (k := 1) (by omega) (by decide)
    obtain ⟨hc2, hs2⟩ := sum_cos_sin_two_mul_pi_div (N := 5) (k := 2) (by omega) (by decide)
    have hc1' : ∑ i : Fin 5, Real.cos (2 * ((i : ℝ) * Real.pi / ((5 : ℕ) : ℝ))) = 0 := by
      have harg : ∀ i : Fin 5,
          2 * ((i : ℝ) * Real.pi / ((5 : ℕ) : ℝ)) =
            2 * ((1 : ℕ) : ℝ) * (i : ℝ) * Real.pi / ((5 : ℕ) : ℝ) := by
        intro i; push_cast; ring
      simpa only [harg] using hc1
    have hs1' : ∑ i : Fin 5, Real.sin (2 * ((i : ℝ) * Real.pi / ((5 : ℕ) : ℝ))) = 0 := by
      have harg : ∀ i : Fin 5,
          2 * ((i : ℝ) * Real.pi / ((5 : ℕ) : ℝ)) =
            2 * ((1 : ℕ) : ℝ) * (i : ℝ) * Real.pi / ((5 : ℕ) : ℝ) := by
        intro i; push_cast; ring
      simpa only [harg] using hs1
    have hc2' : ∑ i : Fin 5, Real.cos (4 * ((i : ℝ) * Real.pi / ((5 : ℕ) : ℝ))) = 0 := by
      have harg : ∀ i : Fin 5,
          4 * ((i : ℝ) * Real.pi / ((5 : ℕ) : ℝ)) =
            2 * ((2 : ℕ) : ℝ) * (i : ℝ) * Real.pi / ((5 : ℕ) : ℝ) := by
        intro i; push_cast; ring
      simpa only [harg] using hc2
    have hs2' : ∑ i : Fin 5, Real.sin (4 * ((i : ℝ) * Real.pi / ((5 : ℕ) : ℝ))) = 0 := by
      have harg : ∀ i : Fin 5,
          4 * ((i : ℝ) * Real.pi / ((5 : ℕ) : ℝ)) =
            2 * ((2 : ℕ) : ℝ) * (i : ℝ) * Real.pi / ((5 : ℕ) : ℝ) := by
        intro i; push_cast; ring
      simpa only [harg] using hs2
    rw [hc1', hs1', hc2', hs2']
    norm_num
  have hle : minFp 4 5 2 ≤ 35 / 8 := hfp ▸ minFp_le (configHarmonic 5)
  have hge : 35 / 8 ≤ minFp 4 5 2 := by
    obtain ⟨X, hX⟩ := exists_fp_eq_min (p := 4) (by omega : 1 ≤ 2) (by norm_num) 5
    obtain ⟨θ, -, heq⟩ := exists_angleConfig_configEquiv X
    rw [← hX, fp_eq_of_configEquiv 4 heq, fp_four_angleConfig_five]
    have h1 : 0 ≤ (∑ i : Fin 5, Real.cos (2 * θ i)) ^ 2 +
        (∑ i : Fin 5, Real.sin (2 * θ i)) ^ 2 := by positivity
    have h2 : 0 ≤ (∑ i : Fin 5, Real.cos (4 * θ i)) ^ 2 +
        (∑ i : Fin 5, Real.sin (4 * θ i)) ^ 2 := by positivity
    linarith
  have hmin : minFp 4 5 2 = 35 / 8 := le_antisymm hle hge
  exact ⟨hfp, hmin, isOptimalConfig_iff.mpr (hfp.trans hmin.symm)⟩

/-! ### Open phase-transition conjectures -/

/-- Open conjecture on the odd-point planar threshold exponent $p(2k + 3)$: monotonicity in $k$
and convergence to $2$ as $k \to \infty$. -/
abbrev Conjecture3_3 : Prop := FiniteFrame.PlanarOddThresholdConjecture

/-- Definitional expansion of `Conjecture3_3`. -/
theorem conjecture3_3_def :
    Conjecture3_3 =
      (Monotone (fun k : ℕ ↦ pThreshold (2 * k + 3)) ∧
        Filter.Tendsto (fun k : ℕ ↦ pThreshold (2 * k + 3)) Filter.atTop (𝓝 2)) :=
  FiniteFrame.planarOddThresholdConjecture_def

/-- Open four-phase transition conjecture for $N = 5$ planar unit vectors: optimality of
$X_5^\perp$ on $(0, p_1]$, $Y(\alpha_Y(p))$ on $[p_1, p_2]$, $Z(\alpha_Z(p))$ on $[p_2, 2]$, and
$X_5^{(h)}$ on $[2, \infty)$, with transition thresholds $p_1, p_2$ within $10^{-14}$ of
$1.77766251887019$ and $1.78329970946521$, and uniqueness up to `ConfigEquiv` on each open
subinterval. -/
def Conjecture3_4 : Prop :=
  ∃ (p₁ p₂ : ℝ) (αY αZ : ℝ → ℝ),
    |p₁ - 1.77766251887019| ≤ (10 : ℝ) ^ (-14 : ℤ) ∧
    |p₂ - 1.78329970946521| ≤ (10 : ℝ) ^ (-14 : ℤ) ∧
    (∀ p, 0 < p → p ≤ p₁ → IsOptimalConfig p (configPerp 5)) ∧
    (∀ p, 0 < p → p < p₁ → IsUniqueOptimalConfig p (configPerp 5)) ∧
    (∀ p, p₁ ≤ p → p ≤ p₂ → IsOptimalConfig p (configY (αY p))) ∧
    (∀ p, p₁ < p → p < p₂ → IsUniqueOptimalConfig p (configY (αY p))) ∧
    (∀ p, p₂ ≤ p → p ≤ 2 → IsOptimalConfig p (configZ (αZ p))) ∧
    (∀ p, p₂ < p → p < 2 → IsUniqueOptimalConfig p (configZ (αZ p))) ∧
    (∀ p, 2 ≤ p → IsOptimalConfig p (configHarmonic 5)) ∧
    (∀ p, 2 < p → IsUniqueOptimalConfig p (configHarmonic 5))

/-- Definitional expansion of `Conjecture3_4`. -/
theorem conjecture3_4_def :
    Conjecture3_4 =
      (∃ (p₁ p₂ : ℝ) (αY αZ : ℝ → ℝ),
        |p₁ - 1.77766251887019| ≤ (10 : ℝ) ^ (-14 : ℤ) ∧
        |p₂ - 1.78329970946521| ≤ (10 : ℝ) ^ (-14 : ℤ) ∧
        (∀ p, 0 < p → p ≤ p₁ → IsOptimalConfig p (configPerp 5)) ∧
        (∀ p, 0 < p → p < p₁ → IsUniqueOptimalConfig p (configPerp 5)) ∧
        (∀ p, p₁ ≤ p → p ≤ p₂ → IsOptimalConfig p (configY (αY p))) ∧
        (∀ p, p₁ < p → p < p₂ → IsUniqueOptimalConfig p (configY (αY p))) ∧
        (∀ p, p₂ ≤ p → p ≤ 2 → IsOptimalConfig p (configZ (αZ p))) ∧
        (∀ p, p₂ < p → p < 2 → IsUniqueOptimalConfig p (configZ (αZ p))) ∧
        (∀ p, 2 ≤ p → IsOptimalConfig p (configHarmonic 5)) ∧
        (∀ p, 2 < p → IsUniqueOptimalConfig p (configHarmonic 5))) := by
  rfl

end Papers.arxiv_2212_04444

end
