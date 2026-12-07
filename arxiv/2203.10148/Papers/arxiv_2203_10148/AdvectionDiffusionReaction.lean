module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Kamel Riahi, "PiTSBiCG: Parallel in
   Time Stable Bi-Conjugate Gradient Algorithm", arXiv:2203.10148,
   https://arxiv.org/abs/2203.10148. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10148.ParallelSettings
public import Papers.arxiv_2203_10148.PreconditionedSystem
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Parabolic.DirichletProblem
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Advection-Diffusion-Reaction Benchmarks and End-to-End PiTSBiCG Witness

Formalization of Section 4 (`Numerical evidences`) of Mohamed Kamel Riahi, *PiTSBiCG: Parallel in
Time Stable Bi-Conjugate Gradient Algorithm* (`arXiv:2203.10148v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_10148.unitSquareSet`, `Papers.arxiv_2203_10148.unitSquareDomain`,
  `Papers.arxiv_2203_10148.unitSquareDomain_subset_slab`,
  `Papers.arxiv_2203_10148.unitSquareDomain_subset_ball`,
  `Papers.arxiv_2203_10148.volume_unitSquareDomain_ne_zero`,
  `Papers.arxiv_2203_10148.volume_unitSquareDomain_lt_top`: computational domain
  $\Omega = (-1/2, 1/2)^2 \subset \mathbb{R}^2$ with slab, ball, and finite positive measure.
- `Papers.arxiv_2203_10148.StateSpaceL2`,
  `Papers.arxiv_2203_10148.not_finiteDimensional_stateSpaceL2`,
  `Papers.arxiv_2203_10148.gaussianInitial`, `Papers.arxiv_2203_10148.gaussianInitial_ne_zero`:
  infinite-dimensional state space $L^2(\Omega)$ and Gaussian initial condition
  $y_0(x) = \exp(-c\|x\|^2)$.
- `Papers.arxiv_2203_10148.diffusivityMatrix`, `Papers.arxiv_2203_10148.rotationalAdvection`,
  `Papers.arxiv_2203_10148.constReaction`,
  `Papers.arxiv_2203_10148.uniformlyEllipticOn_diffusivityMatrix`,
  `Papers.arxiv_2203_10148.norm_rotationalAdvection_le_one`,
  `Papers.arxiv_2203_10148.IsParabolicWeakSolution`, and the parabolic weak-solution
  existence/uniqueness theorems (`exists_parabolicWeakSolution_*`,
  `unique_parabolicWeakSolution_*`) on $[0, T]$ ($T = 6.4$) across all three benchmark regimes.
- `Papers.arxiv_2203_10148.femMeshSize`, `Papers.arxiv_2203_10148.backwardEulerStep`,
  `Papers.arxiv_2203_10148.benchmarkHorizon`, `Papers.arxiv_2203_10148.benchmarkHorizonNNReal`,
  `Papers.arxiv_2203_10148.subdomainCount`, `Papers.arxiv_2203_10148.subdomainTimeStep`,
  strict coercivity and unique solvability of Backward Euler steps (`isCoercive_backwardEuler_*`,
  `existsUnique_backwardEuler_*`), and sign analysis of Eq. (9)
  (`energyFormH1_negDiffusivity_neg`, `not_uniformlyEllipticOn_negDiffusivity`,
  `not_isCoercive_negDiffusivity`, `isCoercive_posDiffusivity`).
- `Papers.arxiv_2203_10148.exists_adr_pitsbicg_joint_witness`,
  `Papers.arxiv_2203_10148.adr_pitsbicg_finite_termination`,
  `Papers.arxiv_2203_10148.exists_adr_pitsbicg_finite_termination_witness`: end-to-end joint
  non-vacuity, contraction, and finite-termination witnesses on
  `BlockHilbert StateSpaceL2 (2 ^ n)`.

## Source correspondence

- `pitsbicg-riahi2021.tex`, Section 4 (`Numerical evidences`):
  - Model PDE Eq. (9) and three benchmark coefficient regimes (Diffusion,
    Diffusion-Reaction, Advection-Diffusion-Reaction): `diffusivityMatrix`,
    `rotationalAdvection`, `constReaction`, `IsParabolicWeakSolution`, and the parabolic and
    Backward Euler well-posedness theorems.
  - Computational domain $\Omega = (-1/2, 1/2)^2$, Gaussian initial condition $y_0$, FEM step
    $h = 2 \cdot 10^{-2}$, Backward Euler step $dt = 10^{-3}$, physical horizon $T = 6.4$, and
    $2^n$ time subdomains ($n \in \{2, \dots, 6\}$): `unitSquareDomain`, `StateSpaceL2`,
    `gaussianInitial`, `femMeshSize`, `backwardEulerStep`, `benchmarkHorizon`, `subdomainCount`,
    `subdomainTimeStep`.
  - Preconditioned block-operator convergence and non-breakdown:
    `exists_adr_pitsbicg_joint_witness`, `adr_pitsbicg_finite_termination`,
    `exists_adr_pitsbicg_finite_termination_witness`.

## Formalization Notes

- In Eq. (9) (`pitsbicg-riahi2021.tex`, Section 4), the diffusion term in the parabolic
  PDE is printed with a plus sign $+\nabla\cdot(\mu(t,x)\nabla y)$ instead of
  $-\nabla\cdot(\mu(t,x)\nabla y)$. In divergence form $-\partial_i(a^{ij}\partial_j y)$, the
  printed sign corresponds to $a = -\mu I$, whose quadratic form is strictly negative on every
  $w \in H^1_0(\Omega)$ with $\nabla w \neq 0$ (`energyFormH1_negDiffusivity_neg`), violating
  both uniform ellipticity (`not_uniformlyEllipticOn_negDiffusivity`) and coercivity on
  $H^1_0(\Omega)$ (`not_isCoercive_negDiffusivity`), whereas $a = \mu I$ is uniformly elliptic and
  coercive (`isCoercive_posDiffusivity`).
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2203_10148

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
  TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-! ### 1. Computational Domain $\Omega = (-1/2, 1/2)^2$ and Infinite-Dimensional $L^2(\Omega)$ -/

section DomainAndStateSpace

private lemma euclideanSpace_fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 2 ↦ ℝ) x, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Open unit square `(-1 / 2, 1 / 2)^2` centered at the origin in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def unitSquareSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)}
/-- Definitional expansion of `unitSquareSet`. -/
theorem unitSquareSet_def : unitSquareSet = {x : EuclideanSpace ℝ (Fin 2) |
    x 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)} := rfl
/-- Membership characterization for `unitSquareSet`. -/
@[simp, grind =] theorem mem_unitSquareSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquareSet ↔
      x 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := Iff.rfl

/-- Openness of `unitSquareSet` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_unitSquareSet : IsOpen unitSquareSet :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).isOpen_preimage _ isOpen_Ioo).inter
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).isOpen_preimage _ isOpen_Ioo)

/-- Computational domain `Ω = (-1 / 2, 1 / 2)^2` as an open subset of
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def unitSquareDomain : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨unitSquareSet, isOpen_unitSquareSet⟩
/-- Definitional expansion of `unitSquareDomain`. -/
theorem unitSquareDomain_def : unitSquareDomain = ⟨unitSquareSet, isOpen_unitSquareSet⟩ := rfl
/-- Membership characterization for `unitSquareDomain`. -/
@[simp, grind =] theorem mem_unitSquareDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquareDomain ↔
      x 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := Iff.rfl

/-- The origin belongs to `unitSquareDomain`. -/
theorem zero_mem_unitSquareDomain :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [SetLike.mem_coe, mem_unitSquareDomain_iff]; simp only [PiLp.zero_apply, Set.mem_Ioo]
  constructor <;> norm_num

/-- Nonemptiness of `unitSquareDomain`. -/
theorem nonempty_unitSquareDomain :
    (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨0, zero_mem_unitSquareDomain⟩

/-- Slab containment: every point of `unitSquareDomain` satisfies
`x 0 ∈ Set.Icc (-1 / 2) (1 / 2)`. -/
theorem unitSquareDomain_subset_slab :
    ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      x 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun _ hx ↦ Set.Ioo_subset_Icc_self hx.1

/-- Ball containment: `unitSquareDomain` is contained in `Metric.ball 0 1` since
`‖x‖^2 = (x 0)^2 + (x 1)^2 < 1 / 4 + 1 / 4 < 1`. -/
theorem unitSquareDomain_subset_ball :
    (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 1 := fun x hx ↦ by
  rw [SetLike.mem_coe, mem_unitSquareDomain_iff, Set.mem_Ioo, Set.mem_Ioo] at hx
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 < 1 := by
    rw [euclideanSpace_fin2_norm_sq]; nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  nlinarith [norm_nonneg x]

private lemma norm_lt_one_of_mem_unitSquareDomain {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) : ‖x‖ < 1 := by
  simpa [Metric.mem_ball, dist_zero_right] using unitSquareDomain_subset_ball hx

/-- Positivity of Lebesgue measure on `unitSquareDomain`. -/
theorem volume_unitSquareDomain_ne_zero :
    MeasureTheory.volume (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ≠ 0 :=
  unitSquareDomain.isOpen.measure_ne_zero MeasureTheory.volume nonempty_unitSquareDomain

/-- Finiteness of Lebesgue measure on `unitSquareDomain`. -/
theorem volume_unitSquareDomain_lt_top :
    MeasureTheory.volume (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
  (MeasureTheory.measure_mono unitSquareDomain_subset_ball).trans_lt
    MeasureTheory.measure_ball_lt_top

/-- Finite-measure instance for Lebesgue measure restricted to `unitSquareDomain`. -/
instance isFiniteMeasure_unitSquareDomain :
    MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  MeasureTheory.isFiniteMeasure_restrict.2 volume_unitSquareDomain_lt_top.ne

/-- State space $L^2(\Omega)$ of real-valued square-integrable functions on `unitSquareDomain`. -/
abbrev StateSpaceL2 := MeasureTheory.Lp ℝ 2
  (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))

/-- Open sub-strip `(-1 / 2 + k / N, -1 / 2 + (k + 1) / N) × (-1 / 2, 1 / 2)` inside
`unitSquareDomain`. -/
@[expose] def subStripSet (N k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo (-1 / 2 + (k : ℝ) / N) (-1 / 2 + ((k + 1 : ℕ) : ℝ) / N) ∧
    x 1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)}

private lemma isOpen_subStripSet (N k : ℕ) : IsOpen (subStripSet N k) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).isOpen_preimage _ isOpen_Ioo).inter
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).isOpen_preimage _ isOpen_Ioo)

private lemma subStripSet_subset {N k : ℕ} (hk : k < N) :
    subStripSet N k ⊆ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x ⟨⟨hx0_lo, hx0_hi⟩, hx1⟩
  rw [SetLike.mem_coe, mem_unitSquareDomain_iff, Set.mem_Ioo]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) hN_pos.le
  have hk_le : ((k + 1 : ℕ) : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
  exact ⟨⟨by linarith, by linarith⟩, hx1⟩

private lemma nonempty_subStripSet {N k : ℕ} (hk : k < N) : (subStripSet N k).Nonempty := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  refine ⟨WithLp.toLp 2 ![-1 / 2 + ((k : ℝ) + 1 / 2) / N, 0], ⟨⟨?_, ?_⟩, ?_⟩⟩
  · change -1 / 2 + (k : ℝ) / N < -1 / 2 + ((k : ℝ) + 1 / 2) / N
    linarith [div_lt_div_of_pos_right (by linarith : (k : ℝ) < (k : ℝ) + 1 / 2) hN_pos]
  · have hdiv : ((k : ℝ) + 1 / 2) / N < ((k + 1 : ℕ) : ℝ) / N := by
      push_cast; exact div_lt_div_of_pos_right (by linarith) hN_pos
    change -1 / 2 + ((k : ℝ) + 1 / 2) / N < -1 / 2 + ((k + 1 : ℕ) : ℝ) / N; linarith
  · change (0 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2); rw [Set.mem_Ioo]; constructor <;> norm_num

private lemma disjoint_subStripSet (N : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (subStripSet N j) (subStripSet N k) := by
  rw [Set.disjoint_left]; intro x hxj hxk
  rcases lt_or_gt_of_ne hjk with hlt | hlt
  · have hle : ((j + 1 : ℕ) : ℝ) / N ≤ (k : ℝ) / N :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt) (Nat.cast_nonneg N)
    linarith [hxj.1.2, hxk.1.1]
  · have hle : ((k + 1 : ℕ) : ℝ) / N ≤ (j : ℝ) / N :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt) (Nat.cast_nonneg N)
    linarith [hxk.1.2, hxj.1.1]

/-- Square-integrability of the indicator of `subStripSet N k` on `unitSquareDomain`. -/
theorem memLp_indicator_subStripSet (N k : ℕ) :
    MeasureTheory.MemLp (Set.indicator (subStripSet N k) (fun _ ↦ (1 : ℝ))) 2
      (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
  refine MeasureTheory.MemLp.of_bound
    ((measurable_const.indicator (isOpen_subStripSet N k).measurableSet).aestronglyMeasurable)
    1 (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ subStripSet N k <;> simp [hx]

/-- Indicator element in `StateSpaceL2` of the `k`-th open strip `subStripSet N k`. -/
@[expose] def stripMode (N k : ℕ) : StateSpaceL2 :=
  (memLp_indicator_subStripSet N k).toLp (Set.indicator (subStripSet N k) (fun _ ↦ (1 : ℝ)))

private lemma stripMode_ae_eq (N k : ℕ) :
    stripMode N k =ᵐ[MeasureTheory.volume.restrict
        (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))]
      Set.indicator (subStripSet N k) (fun _ ↦ (1 : ℝ)) :=
  (memLp_indicator_subStripSet N k).coeFn_toLp

private lemma stripMode_ne_zero {N k : ℕ} (hk : k < N) : stripMode N k ≠ 0 := by
  have hinner :
      ⟪stripMode N k, stripMode N k⟫_ℝ = (MeasureTheory.volume (subStripSet N k)).toReal := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x ↦ ⟪stripMode N k x, stripMode N k x⟫_ℝ) =ᵐ[MeasureTheory.volume.restrict
          (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))]
        Set.indicator (subStripSet N k) (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [stripMode_ae_eq N k] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]; by_cases hmem : x ∈ subStripSet N k <;> simp [hmem]
    rw [MeasureTheory.integral_congr_ae hae,
      MeasureTheory.setIntegral_indicator (isOpen_subStripSet N k).measurableSet,
      Set.inter_eq_self_of_subset_right (subStripSet_subset hk),
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def]
  have hvol_pos : 0 < (MeasureTheory.volume (subStripSet N k)).toReal :=
    ENNReal.toReal_pos
      ((isOpen_subStripSet N k).measure_ne_zero MeasureTheory.volume (nonempty_subStripSet hk))
      (lt_of_le_of_lt (MeasureTheory.measure_mono (subStripSet_subset hk))
        volume_unitSquareDomain_lt_top).ne
  intro h0; rw [h0, inner_zero_left] at hinner; linarith

private lemma inner_stripMode_eq_zero (N : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    ⟪stripMode N j, stripMode N k⟫_ℝ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hzero : (fun x ↦ ⟪stripMode N j x, stripMode N k x⟫_ℝ) =ᵐ[MeasureTheory.volume.restrict
        (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ (0 : ℝ) := by
    filter_upwards [stripMode_ae_eq N j, stripMode_ae_eq N k] with x hxj hxk
    rw [hxj, hxk, RCLike.inner_apply, conj_trivial]
    by_cases hj : x ∈ subStripSet N j
    · simp [hj, Set.disjoint_left.mp (disjoint_subStripSet N hjk) hj]
    · simp [hj]
  rw [MeasureTheory.integral_congr_ae hzero, MeasureTheory.integral_zero]

/-- Normalized strip mode `(‖stripMode N k‖)⁻¹ • stripMode N k` in `StateSpaceL2`. -/
@[expose] def unitStripMode (N k : ℕ) : StateSpaceL2 := (‖stripMode N k‖)⁻¹ • stripMode N k

/-- Definitional expansion of `unitStripMode`. -/
theorem unitStripMode_def (N k : ℕ) :
    unitStripMode N k = (‖stripMode N k‖)⁻¹ • stripMode N k := rfl

private lemma orthonormal_unitStripMode (N : ℕ) :
    Orthonormal ℝ (fun k : Fin N ↦ unitStripMode N k.1) := by
  rw [orthonormal_iff_ite]; intro j k; dsimp only [unitStripMode]
  rw [real_inner_smul_left, real_inner_smul_right]
  split_ifs with hjk
  · subst hjk; have hne : ‖stripMode N j.1‖ ≠ 0 := norm_ne_zero_iff.mpr (stripMode_ne_zero j.isLt)
    rw [real_inner_self_eq_norm_sq]; field_simp [hne]
  · rw [inner_stripMode_eq_zero N (fun h ↦ hjk (Fin.ext h)), mul_zero, mul_zero]

/-- The real Hilbert space `StateSpaceL2` ($L^2(\Omega)$) is infinite-dimensional. -/
theorem not_finiteDimensional_stateSpaceL2 : ¬ FiniteDimensional ℝ StateSpaceL2 := by
  intro hfin; set d : ℕ := Module.finrank ℝ StateSpaceL2
  have hcard := (orthonormal_unitStripMode (d + 1)).linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard; omega

/-- Pointwise Gaussian density `x ↦ Real.exp (-c * ‖x‖ ^ 2)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def gaussianFun (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.exp (-c * ‖x‖ ^ 2)

/-- Definitional expansion of `gaussianFun`. -/
theorem gaussianFun_def (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianFun c x = Real.exp (-c * ‖x‖ ^ 2) := rfl

/-- Evaluation lemma for `gaussianFun`. -/
@[simp, grind =]
theorem gaussianFun_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianFun c x = Real.exp (-c * ‖x‖ ^ 2) := rfl

private lemma exp_neg_abs_le_gaussianFun (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    Real.exp (-|c|) ≤ gaussianFun c x := by
  have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_lt_one_of_mem_unitSquareDomain hx, norm_nonneg x]
  have hneg_le : c * ‖x‖ ^ 2 ≤ |c| := by
    calc c * ‖x‖ ^ 2 ≤ |c * ‖x‖ ^ 2| := le_abs_self _
      _ = |c| * ‖x‖ ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
      _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left hx_sq (abs_nonneg c)
      _ = |c| := mul_one |c|
  exact Real.exp_le_exp.mpr (by linarith)

/-- Square-integrability of `gaussianFun c` on `unitSquareDomain` for every `c : ℝ`. -/
theorem memLp_gaussianFun (c : ℝ) :
    MeasureTheory.MemLp (gaussianFun c) 2
      (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hcont : Continuous (gaussianFun c) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  refine MeasureTheory.MemLp.of_bound hcont.aestronglyMeasurable (Real.exp |c|) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem unitSquareDomain.isOpen.measurableSet] with x hx
  have hexp := Real.exp_le_exp.mp (exp_neg_abs_le_gaussianFun (-c) hx)
  rw [abs_neg] at hexp; rw [gaussianFun_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Gaussian initial condition `y₀(x) = Real.exp (-c * ‖x‖ ^ 2)` in `StateSpaceL2`. -/
@[expose] def gaussianInitial (c : ℝ) : StateSpaceL2 := (memLp_gaussianFun c).toLp (gaussianFun c)

/-- Definitional expansion of `gaussianInitial`. -/
theorem gaussianInitial_def (c : ℝ) :
    gaussianInitial c = (memLp_gaussianFun c).toLp (gaussianFun c) := rfl

/-- Almost-everywhere pointwise identification of `gaussianInitial c` with `gaussianFun c`. -/
theorem gaussianInitial_ae_eq (c : ℝ) :
    gaussianInitial c =ᵐ[MeasureTheory.volume.restrict
        (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))]
      gaussianFun c :=
  (memLp_gaussianFun c).coeFn_toLp

/-- For every decay parameter `c : ℝ`, the Gaussian initial condition `gaussianInitial c` is
nonzero in `StateSpaceL2`. -/
theorem gaussianInitial_ne_zero (c : ℝ) : gaussianInitial c ≠ 0 := by
  have hinner_eq : ⟪gaussianInitial c, gaussianInitial c⟫_ℝ =
      ∫ x in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        gaussianFun c x * gaussianFun c x ∂MeasureTheory.volume := by
    rw [MeasureTheory.L2.inner_def]; refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [gaussianInitial_ae_eq c] with x hx; rw [hx, RCLike.inner_apply, conj_trivial]
  have hlower_int : (MeasureTheory.volume
        (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))).toReal *
        (Real.exp (-|c|) * Real.exp (-|c|)) ≤
      ∫ x in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        gaussianFun c x * gaussianFun c x ∂MeasureTheory.volume := by
    rw [← show ∫ _ in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
          Real.exp (-|c|) * Real.exp (-|c|) ∂MeasureTheory.volume =
        (MeasureTheory.volume (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))).toReal *
          (Real.exp (-|c|) * Real.exp (-|c|)) by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def]]
    refine MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrable_const (Real.exp (-|c|) * Real.exp (-|c|)))
      ((memLp_gaussianFun c).integrable_mul (memLp_gaussianFun c))
      unitSquareDomain.isOpen.measurableSet fun x hx ↦ ?_
    have hle := exp_neg_abs_le_gaussianFun c hx
    have hpos : 0 ≤ Real.exp (-|c|) := (Real.exp_pos _).le
    exact mul_le_mul hle hle hpos (hpos.trans hle)
  have hpos_lhs : 0 < (MeasureTheory.volume
      (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))).toReal *
      (Real.exp (-|c|) * Real.exp (-|c|)) :=
    mul_pos (ENNReal.toReal_pos volume_unitSquareDomain_ne_zero volume_unitSquareDomain_lt_top.ne)
      (mul_pos (Real.exp_pos (-|c|)) (Real.exp_pos (-|c|)))
  intro h0; rw [h0, inner_zero_left] at hinner_eq; linarith

private lemma inner_stripMode_gaussianInitial_pos {N k : ℕ} (hk : k < N) (c : ℝ) :
    0 < ⟪stripMode N k, gaussianInitial c⟫_ℝ := by
  have hinner_eq : ⟪stripMode N k, gaussianInitial c⟫_ℝ =
      ∫ x in subStripSet N k, gaussianFun c x ∂MeasureTheory.volume := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x ↦ ⟪stripMode N k x, gaussianInitial c x⟫_ℝ) =ᵐ[MeasureTheory.volume.restrict
          (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))]
        Set.indicator (subStripSet N k) (gaussianFun c) := by
      filter_upwards [stripMode_ae_eq N k, gaussianInitial_ae_eq c] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial]
      by_cases hmem : x ∈ subStripSet N k <;> simp [hmem]
    rw [MeasureTheory.integral_congr_ae hae,
      MeasureTheory.setIntegral_indicator (isOpen_subStripSet N k).measurableSet,
      Set.inter_eq_self_of_subset_right (subStripSet_subset hk)]
  have hsub_lt : MeasureTheory.volume (subStripSet N k) < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono (subStripSet_subset hk))
      volume_unitSquareDomain_lt_top
  have hfin_sub : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (subStripSet N k)) :=
    MeasureTheory.isFiniteMeasure_restrict.2 hsub_lt.ne
  have hlower_int : (MeasureTheory.volume (subStripSet N k)).toReal * Real.exp (-|c|) ≤
      ∫ x in subStripSet N k, gaussianFun c x ∂MeasureTheory.volume := by
    rw [← show ∫ _ in subStripSet N k, Real.exp (-|c|) ∂MeasureTheory.volume =
        (MeasureTheory.volume (subStripSet N k)).toReal * Real.exp (-|c|) by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def]]
    refine MeasureTheory.setIntegral_mono_on (MeasureTheory.integrable_const (Real.exp (-|c|)))
      (MeasureTheory.IntegrableOn.mono_set ((memLp_gaussianFun c).integrable one_le_two)
        (subStripSet_subset hk))
      (isOpen_subStripSet N k).measurableSet
      fun x hx ↦ exp_neg_abs_le_gaussianFun c (subStripSet_subset hk hx)
  have hpos_lhs : 0 < (MeasureTheory.volume (subStripSet N k)).toReal * Real.exp (-|c|) :=
    mul_pos (ENNReal.toReal_pos
        ((isOpen_subStripSet N k).measure_ne_zero MeasureTheory.volume (nonempty_subStripSet hk))
        hsub_lt.ne) (Real.exp_pos (-|c|))
  linarith

/-- Initial block coordinate of `systemRHS (2 ^ n) (gaussianInitial c)`. -/
theorem systemRHS_gaussianInitial_zero (n : ℕ) (c : ℝ) :
    systemRHS (2 ^ n) (gaussianInitial c) ⟨0, Nat.two_pow_pos n⟩ = gaussianInitial c := by
  simp

/-- Nonvanishing of `systemRHS (2 ^ n) (gaussianInitial c)` in
`BlockHilbert StateSpaceL2 (2 ^ n)`. -/
theorem systemRHS_gaussianInitial_ne_zero (n : ℕ) (c : ℝ) :
    systemRHS (2 ^ n) (gaussianInitial c) ≠ 0 := by
  intro h0
  have hcoord := congr_arg
    (fun z : BlockHilbert StateSpaceL2 (2 ^ n) ↦ z ⟨0, Nat.two_pow_pos n⟩) h0
  rw [systemRHS_gaussianInitial_zero, PiLp.zero_apply] at hcoord
  exact gaussianInitial_ne_zero c hcoord

/-- Exact discrete-orbit characterization of the multiple-shooting system
`fineSystemOp (2 ^ n) F x = systemRHS (2 ^ n) (gaussianInitial c)`. -/
theorem fineSystemOp_gaussianInitial_iff (n : ℕ) (F : StateSpaceL2 →L[ℝ] StateSpaceL2) (c : ℝ)
    (x : BlockHilbert StateSpaceL2 (2 ^ n)) :
    fineSystemOp (2 ^ n) F x = systemRHS (2 ^ n) (gaussianInitial c) ↔
      ∀ k : Fin (2 ^ n), x k = (F ^ k.1) (gaussianInitial c) :=
  (isContinuityCondition_iff_fineSystemOp (2 ^ n) F (gaussianInitial c) x).symm.trans
    (isContinuityCondition_iff_pow (2 ^ n) F (gaussianInitial c) x)

end DomainAndStateSpace

/-! ### 2. Spatial Operators, Discretization Parameters, and Parabolic Well-Posedness -/

section SpatialOperatorsAndParabolic

/-- Constant isotropic diffusivity matrix field `x ↦ mu • 1` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def diffusivityMatrix (mu : ℝ) : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ mu • (1 : Matrix (Fin 2) (Fin 2) ℝ)
/-- Definitional expansion of `diffusivityMatrix`. -/
theorem diffusivityMatrix_def (mu : ℝ) :
    diffusivityMatrix mu = fun _ ↦ mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
/-- Pointwise evaluation of `diffusivityMatrix`. -/
@[simp, grind =] theorem diffusivityMatrix_apply (mu : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diffusivityMatrix mu x = mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Divergence-free rotational advection field `x ↦ (-x 1, x 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def rotationalAdvection (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 1, x 0]
/-- Definitional expansion of `rotationalAdvection`. -/
theorem rotationalAdvection_def (x : EuclideanSpace ℝ (Fin 2)) :
    rotationalAdvection x = WithLp.toLp 2 ![-x 1, x 0] := rfl
/-- First coordinate evaluation of `rotationalAdvection`. -/
@[simp, grind =] theorem rotationalAdvection_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    rotationalAdvection x 0 = -x 1 := rfl
/-- Second coordinate evaluation of `rotationalAdvection`. -/
@[simp, grind =] theorem rotationalAdvection_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    rotationalAdvection x 1 = x 0 := rfl

/-- Continuity of `rotationalAdvection` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_rotationalAdvection : Continuous rotationalAdvection := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).neg
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0

/-- Euclidean norm preservation `‖rotationalAdvection x‖ = ‖x‖` on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =] theorem norm_rotationalAdvection_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖rotationalAdvection x‖ = ‖x‖ := by
  have hsq : ‖rotationalAdvection x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [euclideanSpace_fin2_norm_sq, euclideanSpace_fin2_norm_sq,
      rotationalAdvection_apply_zero, rotationalAdvection_apply_one]; ring
  nlinarith [norm_nonneg (rotationalAdvection x), norm_nonneg x]

/-- Pointwise bound `‖rotationalAdvection x‖ ≤ 1` for all `x ∈ unitSquareDomain`. -/
theorem norm_rotationalAdvection_le_one :
    ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖rotationalAdvection x‖ ≤ 1 := by
  intro x hx; rw [norm_rotationalAdvection_eq]; exact (norm_lt_one_of_mem_unitSquareDomain hx).le

/-- Constant reaction coefficient field `x ↦ r` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def constReaction (r : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ r
/-- Definitional expansion of `constReaction`. -/
theorem constReaction_def (r : ℝ) : constReaction r = fun _ ↦ r := rfl
/-- Pointwise evaluation of `constReaction`. -/
@[simp, grind =] theorem constReaction_apply (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    constReaction r x = r := rfl

/-- Uniform ellipticity of `diffusivityMatrix mu` on `unitSquareDomain` with constants `(mu, mu)`
whenever `0 < mu`. -/
theorem uniformlyEllipticOn_diffusivityMatrix {mu : ℝ} (hmu : 0 < mu) :
    TauCeti.PDE.UniformlyEllipticOn (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))
      (diffusivityMatrix mu) mu mu :=
  TauCeti.PDE.uniformlyEllipticOn_const_smul_one_self
    (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) hmu

/-- Essential boundedness of the pointwise energy integrand on `unitSquareDomain` for any positive
constant diffusivity `mu > 0`, bounded measurable advection field `u`, and constant reaction
`r : ℝ`. -/
theorem memLp_energyIntegrand_adr {mu : ℝ} (hmu : 0 < mu)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_meas : MeasureTheory.AEStronglyMeasurable u
      (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))))
    {beta : ℝ}
    (hu_bound : ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖u x‖ ≤ beta)
    (r : ℝ) :
    MeasureTheory.MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (diffusivityMatrix mu x) (u x) (constReaction r x))
      ⊤ (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  TauCeti.PDE.memLp_energyIntegrand_of_bounds (gamma := |r|) hmu.le
    MeasureTheory.aestronglyMeasurable_const hu_meas MeasureTheory.aestronglyMeasurable_const
    (fun _ hx eta xi ↦ (uniformlyEllipticOn_diffusivityMatrix hmu).upper_bound hx eta xi)
    hu_bound (fun _ _ ↦ by rw [constReaction_apply, Real.norm_eq_abs])

/-- Essential boundedness of the energy integrand for Diffusion (`mu = 1, u = 0, r = 0`). -/
theorem memLp_energyIntegrand_diffusion :
    MeasureTheory.MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (diffusivityMatrix 1 x)
        ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x) (constReaction 0 x))
      ⊤ (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  memLp_energyIntegrand_adr zero_lt_one MeasureTheory.aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) 0

/-- Essential boundedness of the energy integrand for Diffusion-Reaction
(`mu = 1, u = 0, r = 3 / 2`). -/
theorem memLp_energyIntegrand_diffusionReaction :
    MeasureTheory.MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (diffusivityMatrix 1 x)
        ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x) (constReaction (3 / 2) x))
      ⊤ (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  memLp_energyIntegrand_adr zero_lt_one MeasureTheory.aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (3 / 2)

/-- Essential boundedness of the energy integrand for Advection-Diffusion-Reaction
(`mu = 1 / 10, u = rotationalAdvection, r = 1 / 2`). -/
theorem memLp_energyIntegrand_advectionDiffusionReaction :
    MeasureTheory.MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (diffusivityMatrix (1 / 10) x)
        (rotationalAdvection x) (constReaction (1 / 2) x))
      ⊤ (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  memLp_energyIntegrand_adr (by norm_num) continuous_rotationalAdvection.aestronglyMeasurable
    norm_rotationalAdvection_le_one (1 / 2)

/-- Finite element spatial mesh size `h = 2 · 10⁻²` from Section 4 of `arXiv:2203.10148`. -/
@[expose] def femMeshSize : ℝ := 2 / 100
/-- Definitional expansion of `femMeshSize`. -/
theorem femMeshSize_def : femMeshSize = 2 / 100 := rfl
/-- Positivity of `femMeshSize`. -/
theorem femMeshSize_pos : 0 < femMeshSize := by rw [femMeshSize_def]; norm_num

/-- Backward Euler time-marching step size `dt = 10⁻³` from Section 4 of `arXiv:2203.10148`. -/
@[expose] def backwardEulerStep : ℝ := 1 / 1000
/-- Definitional expansion of `backwardEulerStep`. -/
theorem backwardEulerStep_def : backwardEulerStep = 1 / 1000 := rfl
/-- Positivity of `backwardEulerStep`. -/
theorem backwardEulerStep_pos : 0 < backwardEulerStep := by rw [backwardEulerStep_def]; norm_num

/-- Physical simulation time horizon `T = 6.4 = 32 / 5` from Section 4 of `arXiv:2203.10148`. -/
@[expose] def benchmarkHorizon : ℝ := 32 / 5
/-- Definitional expansion of `benchmarkHorizon`. -/
theorem benchmarkHorizon_def : benchmarkHorizon = 32 / 5 := rfl
/-- Positivity of `benchmarkHorizon`. -/
theorem benchmarkHorizon_pos : 0 < benchmarkHorizon := by rw [benchmarkHorizon_def]; norm_num

/-- Nonnegative real physical time horizon `T = 32 / 5`. -/
@[expose] def benchmarkHorizonNNReal : ℝ≥0 := ⟨32 / 5, by norm_num⟩
/-- Real coercion of `benchmarkHorizonNNReal` equals `benchmarkHorizon`. -/
@[simp, grind =] theorem coe_benchmarkHorizonNNReal :
    (benchmarkHorizonNNReal : ℝ) = benchmarkHorizon := rfl

/-- Parallel-in-time subdomain count `N = 2 ^ n` (tested for `n ∈ {2, 3, 4, 5, 6}`). -/
@[expose] def subdomainCount (n : ℕ) : ℕ := 2 ^ n
/-- Definitional expansion of `subdomainCount`. -/
theorem subdomainCount_def (n : ℕ) : subdomainCount n = 2 ^ n := rfl
/-- Positivity of `subdomainCount n`. -/
theorem subdomainCount_pos (n : ℕ) : 0 < subdomainCount n := Nat.two_pow_pos n
/-- Nonvanishing of `subdomainCount n`. -/
theorem subdomainCount_ne_zero (n : ℕ) : subdomainCount n ≠ 0 := (subdomainCount_pos n).ne'

/-- Subdomain time step `Δt_n = benchmarkHorizon / 2 ^ n` on `[0, benchmarkHorizon]`. -/
@[expose] def subdomainTimeStep (n : ℕ) : ℝ := subintervalStep benchmarkHorizon (subdomainCount n)
/-- Definitional expansion of `subdomainTimeStep`. -/
theorem subdomainTimeStep_def (n : ℕ) :
    subdomainTimeStep n = subintervalStep benchmarkHorizon (subdomainCount n) := rfl
/-- Closed-form expression `subdomainTimeStep n = (32 / 5) / 2 ^ n`. -/
theorem subdomainTimeStep_eq (n : ℕ) :
    subdomainTimeStep n = (32 / 5 : ℝ) / (2 ^ n : ℝ) := by
  rw [subdomainTimeStep_def, subintervalStep_def, benchmarkHorizon_def, subdomainCount_def]
  push_cast; rfl
/-- Subdomain time step at `n = 2` (`4` subdomains): `Δt_2 = 8 / 5 = 1.6`. -/
theorem subdomainTimeStep_two : subdomainTimeStep 2 = 8 / 5 := by
  rw [subdomainTimeStep_eq]; norm_num
/-- Subdomain time step at `n = 6` (`64` subdomains): `Δt_6 = 1 / 10 = 0.1`. -/
theorem subdomainTimeStep_six : subdomainTimeStep 6 = 1 / 10 := by
  rw [subdomainTimeStep_eq]; norm_num
/-- Terminal time breakpoint `T_{2^n} = benchmarkHorizon` on `[0, benchmarkHorizon]`. -/
theorem timeBreakpoint_benchmarkHorizon_self (n : ℕ) :
    timeBreakpoint benchmarkHorizon (subdomainCount n) (subdomainCount n) = benchmarkHorizon :=
  timeBreakpoint_self benchmarkHorizon (subdomainCount_ne_zero n)

/-- Variational weak-solution predicate on `[0, benchmarkHorizon] × unitSquareDomain` for the
autonomous parabolic Dirichlet problem `∂ₜu - ∇·(mu ∇u) + uField·∇u + r u = f` with `u(0) = u₀`. -/
@[expose] def IsParabolicWeakSolution (mu : ℝ)
    (uField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2))
    (u₀ : StateSpaceL2) (u : ℝ → TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)
    (u' : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2))
    (w : ℝ → StateSpaceL2) : Prop :=
  MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) ∧
  MeasureTheory.MemLp u' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) ∧
  TauCeti.HasWeakLineDerivOn MeasureTheory.volume ⟨Set.Ioo 0 benchmarkHorizon, isOpen_Ioo⟩
    (fun t ↦ (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
      (Omega := unitSquareDomain) (p := 2)).gelfandDual (TauCeti.W1p0.valueL (u t))) u' 1 ∧
  (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
    ∀ v : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
      u' t v + TauCeti.PDE.energyFormH1 (diffusivityMatrix mu) uField (constReaction r)
        (u t : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
        (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) = f t v) ∧
  ContinuousOn w (Set.Icc 0 benchmarkHorizon) ∧
  (fun t ↦ TauCeti.W1p0.valueL (u t)) =ᵐ[MeasureTheory.volume.restrict
    (Set.Ioo 0 benchmarkHorizon)] w ∧
  w 0 = u₀

/-- Definitional characterization of `IsParabolicWeakSolution`. -/
theorem isParabolicWeakSolution_def (mu : ℝ)
    (uField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2))
    (u₀ : StateSpaceL2) (u : ℝ → TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)
    (u' : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2))
    (w : ℝ → StateSpaceL2) :
    IsParabolicWeakSolution mu uField r f u₀ u u' w ↔
      MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) ∧
      MeasureTheory.MemLp u' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) ∧
      TauCeti.HasWeakLineDerivOn MeasureTheory.volume ⟨Set.Ioo 0 benchmarkHorizon, isOpen_Ioo⟩
        (fun t ↦ (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
          (Omega := unitSquareDomain) (p := 2)).gelfandDual (TauCeti.W1p0.valueL (u t))) u' 1 ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
        ∀ v : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
          u' t v + TauCeti.PDE.energyFormH1 (diffusivityMatrix mu) uField (constReaction r)
            (u t : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
            (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) = f t v) ∧
      ContinuousOn w (Set.Icc 0 benchmarkHorizon) ∧
      (fun t ↦ TauCeti.W1p0.valueL (u t)) =ᵐ[MeasureTheory.volume.restrict
        (Set.Ioo 0 benchmarkHorizon)] w ∧ w 0 = u₀ := Iff.rfl

/-- Existence of a weak solution to the autonomous parabolic Dirichlet problem on
`[0, benchmarkHorizon] × unitSquareDomain`. -/
theorem exists_parabolicWeakSolution_adr {mu : ℝ} (hmu : 0 < mu)
    {uField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_cont : Continuous uField) {beta : ℝ}
    (hu_bound : ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖uField x‖ ≤ beta)
    (r : ℝ) {f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)))
    (u₀ : StateSpaceL2) :
    ∃ u u' w, IsParabolicWeakSolution mu uField r f u₀ u u' w :=
  TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1
    (a := fun _ ↦ diffusivityMatrix mu) (b := fun _ ↦ uField) (c := fun _ ↦ constReaction r)
    benchmarkHorizon_pos MeasureTheory.aestronglyMeasurable_const
    (hu_cont.comp continuous_snd).aestronglyMeasurable MeasureTheory.aestronglyMeasurable_const
    (Filter.Eventually.of_forall fun _ ↦ uniformlyEllipticOn_diffusivityMatrix hmu)
    (Filter.Eventually.of_forall fun _ ↦ hu_bound)
    (Filter.Eventually.of_forall fun _ _ _ ↦ by rw [constReaction_apply, Real.norm_eq_abs])
    hf u₀

/-- Uniqueness of weak solutions (both on `[0, benchmarkHorizon]` for the continuous `StateSpaceL2`
representative and a.e. in `H¹₀(Ω)`) on `[0, benchmarkHorizon] × unitSquareDomain`. -/
theorem unique_parabolicWeakSolution_adr {mu : ℝ} (hmu : 0 < mu)
    {uField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_cont : Continuous uField) {beta : ℝ}
    (hu_bound : ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖uField x‖ ≤ beta)
    (r : ℝ) {f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    {u₀ : StateSpaceL2} {u₁ u₂ : ℝ → TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2}
    {u₁' u₂' : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    {w₁ w₂ : ℝ → StateSpaceL2}
    (hsol₁ : IsParabolicWeakSolution mu uField r f u₀ u₁ u₁' w₁)
    (hsol₂ : IsParabolicWeakSolution mu uField r f u₀ u₂ u₂' w₂) :
    Set.EqOn w₁ w₂ (Set.Icc 0 benchmarkHorizon) ∧
      u₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)] u₂ := by
  rcases hsol₁ with ⟨hu₁, hu₁', h₁, heq₁, hw₁, hae₁, h0₁⟩
  rcases hsol₂ with ⟨hu₂, hu₂', h₂, heq₂, hw₂, hae₂, h0₂⟩
  have hb_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry (fun _ : ℝ ↦ uField))
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) :=
    (hu_cont.comp continuous_snd).aestronglyMeasurable
  exact ⟨TauCeti.PDE.eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
      (a := fun _ ↦ diffusivityMatrix mu) (b := fun _ ↦ uField) (c := fun _ ↦ constReaction r)
      MeasureTheory.aestronglyMeasurable_const hb_meas MeasureTheory.aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ uniformlyEllipticOn_diffusivityMatrix hmu)
      (Filter.Eventually.of_forall fun _ ↦ hu_bound)
      (Filter.Eventually.of_forall fun _ _ _ ↦ by rw [constReaction_apply, Real.norm_eq_abs])
      h₁ h₂ hu₁ hu₁' hu₂ hu₂' heq₁ heq₂ hw₁ hae₁ hw₂ hae₂ (h0₁.trans h0₂.symm),
    TauCeti.PDE.ae_eq_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
      (a := fun _ ↦ diffusivityMatrix mu) (b := fun _ ↦ uField) (c := fun _ ↦ constReaction r)
      MeasureTheory.aestronglyMeasurable_const hb_meas MeasureTheory.aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ uniformlyEllipticOn_diffusivityMatrix hmu)
      (Filter.Eventually.of_forall fun _ ↦ hu_bound)
      (Filter.Eventually.of_forall fun _ _ _ ↦ by rw [constReaction_apply, Real.norm_eq_abs])
      h₁ h₂ hu₁ hu₁' hu₂ hu₂' heq₁ heq₂ hw₁ hae₁ hw₂ hae₂ (h0₁.trans h0₂.symm)⟩

/-- Parabolic weak-solution existence on `[0, benchmarkHorizon]` for Diffusion
(`mu = 1, u = 0, r = 0`). -/
theorem exists_parabolicWeakSolution_diffusion
    {f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)))
    (u₀ : StateSpaceL2) : ∃ u u' w, IsParabolicWeakSolution 1 0 0 f u₀ u u' w :=
  exists_parabolicWeakSolution_adr zero_lt_one continuous_zero (beta := 0) (fun _ _ ↦ by simp)
    0 hf u₀

/-- Parabolic weak-solution uniqueness on `[0, benchmarkHorizon]` for Diffusion
(`mu = 1, u = 0, r = 0`). -/
theorem unique_parabolicWeakSolution_diffusion
    {f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    {u₀ : StateSpaceL2} {u₁ u₂ : ℝ → TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2}
    {u₁' u₂' : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    {w₁ w₂ : ℝ → StateSpaceL2}
    (hsol₁ : IsParabolicWeakSolution 1 0 0 f u₀ u₁ u₁' w₁)
    (hsol₂ : IsParabolicWeakSolution 1 0 0 f u₀ u₂ u₂' w₂) :
    Set.EqOn w₁ w₂ (Set.Icc 0 benchmarkHorizon) ∧
      u₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)] u₂ :=
  unique_parabolicWeakSolution_adr zero_lt_one continuous_zero (beta := 0) (fun _ _ ↦ by simp)
    0 hsol₁ hsol₂

/-- Parabolic weak-solution existence on `[0, benchmarkHorizon]` for Diffusion-Reaction
(`mu = 1, u = 0, r = 3 / 2`). -/
theorem exists_parabolicWeakSolution_diffusionReaction
    {f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)))
    (u₀ : StateSpaceL2) : ∃ u u' w, IsParabolicWeakSolution 1 0 (3 / 2) f u₀ u u' w :=
  exists_parabolicWeakSolution_adr zero_lt_one continuous_zero (beta := 0) (fun _ _ ↦ by simp)
    (3 / 2) hf u₀

/-- Parabolic weak-solution uniqueness on `[0, benchmarkHorizon]` for Diffusion-Reaction
(`mu = 1, u = 0, r = 3 / 2`). -/
theorem unique_parabolicWeakSolution_diffusionReaction
    {f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    {u₀ : StateSpaceL2} {u₁ u₂ : ℝ → TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2}
    {u₁' u₂' : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    {w₁ w₂ : ℝ → StateSpaceL2}
    (hsol₁ : IsParabolicWeakSolution 1 0 (3 / 2) f u₀ u₁ u₁' w₁)
    (hsol₂ : IsParabolicWeakSolution 1 0 (3 / 2) f u₀ u₂ u₂' w₂) :
    Set.EqOn w₁ w₂ (Set.Icc 0 benchmarkHorizon) ∧
      u₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)] u₂ :=
  unique_parabolicWeakSolution_adr zero_lt_one continuous_zero (beta := 0) (fun _ _ ↦ by simp)
    (3 / 2) hsol₁ hsol₂

/-- Parabolic weak-solution existence on `[0, benchmarkHorizon]` for Advection-Diffusion-Reaction
(`mu = 1 / 10, u = rotationalAdvection, r = 1 / 2`). -/
theorem exists_parabolicWeakSolution_advectionDiffusionReaction
    {f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)))
    (u₀ : StateSpaceL2) :
    ∃ u u' w, IsParabolicWeakSolution (1 / 10) rotationalAdvection (1 / 2) f u₀ u u' w :=
  exists_parabolicWeakSolution_adr (by norm_num) continuous_rotationalAdvection
    norm_rotationalAdvection_le_one (1 / 2) hf u₀

/-- Parabolic weak-solution uniqueness on `[0, benchmarkHorizon]` for Advection-Diffusion-Reaction
(`mu = 1 / 10, u = rotationalAdvection, r = 1 / 2`). -/
theorem unique_parabolicWeakSolution_advectionDiffusionReaction
    {f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    {u₀ : StateSpaceL2} {u₁ u₂ : ℝ → TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2}
    {u₁' u₂' : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    {w₁ w₂ : ℝ → StateSpaceL2}
    (hsol₁ : IsParabolicWeakSolution (1 / 10) rotationalAdvection (1 / 2) f u₀ u₁ u₁' w₁)
    (hsol₂ : IsParabolicWeakSolution (1 / 10) rotationalAdvection (1 / 2) f u₀ u₂ u₂' w₂) :
    Set.EqOn w₁ w₂ (Set.Icc 0 benchmarkHorizon) ∧
      u₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)] u₂ :=
  unique_parabolicWeakSolution_adr (by norm_num) continuous_rotationalAdvection
    norm_rotationalAdvection_le_one (1 / 2) hsol₁ hsol₂

end SpatialOperatorsAndParabolic

/-! ### 3. Backward Euler Coercivity and Diffusion Sign Discrepancy in Eq. (9) -/

section BackwardEulerAndSignErratum

/-- Backward Euler spatial diffusivity coefficient `(dt * mu) • 1`. -/
@[expose]
def backwardEulerDiffusivity (dt mu : ℝ) : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  diffusivityMatrix (dt * mu)
/-- Definitional expansion of `backwardEulerDiffusivity`. -/
theorem backwardEulerDiffusivity_def (dt mu : ℝ) :
    backwardEulerDiffusivity dt mu = diffusivityMatrix (dt * mu) := rfl

/-- Backward Euler spatial advection coefficient `x ↦ dt • u x`. -/
@[expose] def backwardEulerAdvection (dt : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ dt • u x
/-- Definitional expansion of `backwardEulerAdvection`. -/
theorem backwardEulerAdvection_def (dt : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    backwardEulerAdvection dt u x = dt • u x := rfl

/-- Backward Euler spatial reaction coefficient `x ↦ 1 + dt * r`. -/
@[expose] def backwardEulerReaction (dt r : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  constReaction (1 + dt * r)
/-- Definitional expansion of `backwardEulerReaction`. -/
theorem backwardEulerReaction_def (dt r : ℝ) :
    backwardEulerReaction dt r = constReaction (1 + dt * r) := rfl

private lemma backwardEulerAdvection_bound {dt beta : ℝ} (hdt : 0 < dt)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_bound : ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖u x‖ ≤ beta) :
    ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      ‖backwardEulerAdvection dt u x‖ ≤ dt * beta := fun x hx ↦ by
  rw [backwardEulerAdvection_def, norm_smul, Real.norm_of_nonneg hdt.le]
  exact mul_le_mul_of_nonneg_left (hu_bound x hx) hdt.le

/-- Essential boundedness of the Backward Euler energy integrand for `(I + dt · L)` on
`unitSquareDomain`. -/
theorem memLp_energyIntegrand_backwardEuler {dt mu : ℝ} (hdt : 0 < dt) (hmu : 0 < mu)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_meas : MeasureTheory.AEStronglyMeasurable u
      (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))))
    {beta : ℝ}
    (hu_bound : ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖u x‖ ≤ beta)
    (r : ℝ) :
    MeasureTheory.MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (backwardEulerDiffusivity dt mu x)
        (backwardEulerAdvection dt u x) (backwardEulerReaction dt r x))
      ⊤ (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  memLp_energyIntegrand_adr (mul_pos hdt hmu) (hu_meas.const_smul dt)
    (backwardEulerAdvection_bound hdt hu_bound) (1 + dt * r)

/-- Strict coercivity of the Backward Euler spatial form `energyFormH1L0` on
`W1p0 volume unitSquareDomain 2`. -/
theorem isCoercive_backwardEuler {dt mu beta r : ℝ} (hdt : 0 < dt) (hmu : 0 < mu) (hr : 0 ≤ r)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_meas : MeasureTheory.AEStronglyMeasurable u
      (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))))
    (hu_bound : ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖u x‖ ≤ beta)
    (hmass : dt * beta ^ 2 < 2 * mu * (1 + dt * r))
    (hcoeff : MeasureTheory.MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (backwardEulerDiffusivity dt mu x)
        (backwardEulerAdvection dt u x) (backwardEulerReaction dt r x))
      ⊤ (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) :
    IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff) := by
  have hlam_BE : 0 < dt * mu := mul_pos hdt hmu
  have hdelta_BE : 0 < 1 + dt * r := by positivity
  have hc_bound : ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      ‖backwardEulerReaction dt r x‖ ≤ 1 + dt * r := fun _ _ ↦ by
    rw [backwardEulerReaction_def, constReaction_apply, Real.norm_of_nonneg hdelta_BE.le]
  have hmass_BE : (dt * beta) ^ 2 / (2 * (dt * mu)) < 1 + dt * r := by
    rw [div_lt_iff₀ (mul_pos two_pos hlam_BE), show (dt * beta) ^ 2 = dt * (dt * beta ^ 2) by ring,
      show (1 + dt * r) * (2 * (dt * mu)) = dt * (2 * mu * (1 + dt * r)) by ring]
    exact mul_lt_mul_of_pos_left hmass hdt
  refine TauCeti.PDE.isCoercive_energyFormH1L0 hcoeff
    (lt_min (half_pos hlam_BE) (sub_pos.mpr hmass_BE)) fun w ↦
    TauCeti.PDE.UniformlyEllipticOn.min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound
      (uniformlyEllipticOn_diffusivityMatrix hlam_BE) MeasureTheory.aestronglyMeasurable_const
      (hu_meas.const_smul dt) MeasureTheory.aestronglyMeasurable_const
      (backwardEulerAdvection_bound hdt hu_bound) hc_bound (fun _ _ ↦ le_rfl)
      (w : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)

/-- Strict coercivity of the Backward Euler step operator for Diffusion (`mu = 1, u = 0, r = 0`). -/
theorem isCoercive_backwardEuler_diffusion :
    IsCoercive (TauCeti.PDE.energyFormH1L0
      (memLp_energyIntegrand_backwardEuler backwardEulerStep_pos zero_lt_one
        (u := (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
        MeasureTheory.aestronglyMeasurable_const (beta := 0) (fun _ _ ↦ by simp) 0)) :=
  isCoercive_backwardEuler (beta := 0) backwardEulerStep_pos zero_lt_one le_rfl
    (u := (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    MeasureTheory.aestronglyMeasurable_const (fun _ _ ↦ by simp)
    (by rw [backwardEulerStep_def]; norm_num) _

/-- Unique weak solvability in `H¹₀(Ω)` of each Backward Euler step for Diffusion. -/
theorem existsUnique_backwardEuler_diffusion (f : StateSpaceL2) :
    ∃! y : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
      TauCeti.PDE.IsWeakSolutionDirichlet (backwardEulerDiffusivity backwardEulerStep 1)
        (backwardEulerAdvection backwardEulerStep 0)
        (backwardEulerReaction backwardEulerStep 0) f y :=
  TauCeti.PDE.existsUnique_isWeakSolutionDirichlet _ isCoercive_backwardEuler_diffusion f

/-- Strict coercivity of the Backward Euler step operator for Diffusion-Reaction
(`mu = 1, u = 0, r = 3 / 2`). -/
theorem isCoercive_backwardEuler_diffusionReaction :
    IsCoercive (TauCeti.PDE.energyFormH1L0
      (memLp_energyIntegrand_backwardEuler backwardEulerStep_pos zero_lt_one
        (u := (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
        MeasureTheory.aestronglyMeasurable_const (beta := 0) (fun _ _ ↦ by simp) (3 / 2))) :=
  isCoercive_backwardEuler (beta := 0) backwardEulerStep_pos zero_lt_one (by norm_num)
    (u := (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    MeasureTheory.aestronglyMeasurable_const (fun _ _ ↦ by simp)
    (by rw [backwardEulerStep_def]; norm_num) _

/-- Unique weak solvability in `H¹₀(Ω)` of each Backward Euler step for Diffusion-Reaction. -/
theorem existsUnique_backwardEuler_diffusionReaction (f : StateSpaceL2) :
    ∃! y : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
      TauCeti.PDE.IsWeakSolutionDirichlet (backwardEulerDiffusivity backwardEulerStep 1)
        (backwardEulerAdvection backwardEulerStep 0)
        (backwardEulerReaction backwardEulerStep (3 / 2)) f y :=
  TauCeti.PDE.existsUnique_isWeakSolutionDirichlet _ isCoercive_backwardEuler_diffusionReaction f

/-- Strict coercivity of the Backward Euler step operator for Advection-Diffusion-Reaction
(`mu = 1 / 10, u = rotationalAdvection, r = 1 / 2`). -/
theorem isCoercive_backwardEuler_advectionDiffusionReaction :
    IsCoercive (TauCeti.PDE.energyFormH1L0
      (memLp_energyIntegrand_backwardEuler (mu := (1 / 10 : ℝ)) backwardEulerStep_pos
        (by norm_num) continuous_rotationalAdvection.aestronglyMeasurable
        norm_rotationalAdvection_le_one (1 / 2))) :=
  isCoercive_backwardEuler (beta := 1) backwardEulerStep_pos (by norm_num) (by norm_num)
    continuous_rotationalAdvection.aestronglyMeasurable norm_rotationalAdvection_le_one
    (by rw [backwardEulerStep_def]; norm_num) _

/-- Unique weak solvability in `H¹₀(Ω)` of each Backward Euler step for
Advection-Diffusion-Reaction. -/
theorem existsUnique_backwardEuler_advectionDiffusionReaction (f : StateSpaceL2) :
    ∃! y : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
      TauCeti.PDE.IsWeakSolutionDirichlet (backwardEulerDiffusivity backwardEulerStep (1 / 10))
        (backwardEulerAdvection backwardEulerStep rotationalAdvection)
        (backwardEulerReaction backwardEulerStep (1 / 2)) f y :=
  TauCeti.PDE.existsUnique_isWeakSolutionDirichlet _
    isCoercive_backwardEuler_advectionDiffusionReaction f

/-- Exact formula `energyFormH1 (diffusivityMatrix mu) 0 0 w w = mu * ‖∇w‖²` on `H¹(Ω)`. -/
theorem energyFormH1_diffusivityMatrix_zero_zero_self (mu : ℝ)
    (w : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) :
    TauCeti.PDE.energyFormH1 (diffusivityMatrix mu) 0 0 w w =
      mu * ‖TauCeti.W1p.gradient w‖ ^ 2 := by
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral,
    show (fun x ↦ TauCeti.PDE.matrixBilinearForm (diffusivityMatrix mu x)
      (TauCeti.W1p.gradient w x) (TauCeti.W1p.gradient w x)) =
      fun x ↦ mu * (TauCeti.W1p.gradient w x ⬝ᵥ TauCeti.W1p.gradient w x) from
      funext fun x ↦ by rw [diffusivityMatrix_apply, TauCeti.PDE.matrixBilinearForm_smul_one_apply],
    MeasureTheory.integral_const_mul, ← TauCeti.PDE.energyFormH1_one_zero_zero_apply,
    TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq]

/-- Existence of a zero-boundary Sobolev function `w ∈ H¹₀(Ω)` with `TauCeti.W1p.gradient w ≠ 0`. -/
theorem exists_w1p0_gradient_ne_zero :
    ∃ w : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
      TauCeti.W1p.gradient (w : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) ≠ 0 := by
  obtain ⟨w, hw⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := MeasureTheory.volume)
    (Omega := unitSquareDomain) (p := 2) nonempty_unitSquareDomain
  refine ⟨w, fun hgrad ↦ ?_⟩
  have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
    unitSquareDomain_subset_ball w.2
  rw [hgrad, norm_zero, mul_zero] at hpoinc; linarith [norm_pos_iff.mpr hw]

/-- Sign discrepancy in Eq. (9): for `mu > 0` and `TauCeti.W1p.gradient w ≠ 0`,
`diffusivityMatrix (-mu)` gives a strictly negative quadratic form while `diffusivityMatrix mu`
gives a strictly positive quadratic form. -/
theorem energyFormH1_negDiffusivity_neg {mu : ℝ} (hmu : 0 < mu)
    {w : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2}
    (hw : TauCeti.W1p.gradient (w : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) ≠ 0) :
    TauCeti.PDE.energyFormH1 (diffusivityMatrix (-mu)) 0 0
        (w : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
        (w : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) < 0 ∧
      0 < TauCeti.PDE.energyFormH1 (diffusivityMatrix mu) 0 0
        (w : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
        (w : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) := by
  have hgrad_sq :
      0 < ‖TauCeti.W1p.gradient (w : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hw) 2
  rw [energyFormH1_diffusivityMatrix_zero_zero_self (-mu),
    energyFormH1_diffusivityMatrix_zero_zero_self mu]
  exact ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hmu) hgrad_sq, mul_pos hmu hgrad_sq⟩

/-- Failure of uniform ellipticity on `unitSquareDomain` for `diffusivityMatrix (-mu)`
(`0 < mu`). -/
theorem not_uniformlyEllipticOn_negDiffusivity {mu : ℝ} (hmu : 0 < mu) :
    ¬ ∃ lam Lam, TauCeti.PDE.UniformlyEllipticOn
      (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) (diffusivityMatrix (-mu)) lam Lam := by
  rintro ⟨lam, Lam, h⟩; set ξ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hlower := h.lower_bound zero_mem_unitSquareDomain ξ
  rw [diffusivityMatrix_apply, TauCeti.PDE.toQuadraticForm'_smul_one,
    show ‖ξ‖ = 1 by simp [ξ], one_pow, mul_one, mul_one] at hlower
  linarith [h.pos]

/-- Failure of coercivity on `H¹₀(Ω)` for `diffusivityMatrix (-mu)` (`0 < mu`). -/
theorem not_isCoercive_negDiffusivity {mu : ℝ} (hmu : 0 < mu)
    (hcoeff : MeasureTheory.MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (diffusivityMatrix (-mu) x)
        ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
        ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x))
      ⊤ (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) :
    ¬ IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff) := by
  intro hcoerc; obtain ⟨w, hw⟩ := exists_w1p0_gradient_ne_zero
  have hnonneg := hcoerc.apply_self_nonneg w; rw [TauCeti.PDE.energyFormH1L0_apply] at hnonneg
  linarith [(energyFormH1_negDiffusivity_neg hmu hw).1]

/-- Coercivity on `H¹₀(Ω)` for `diffusivityMatrix mu` (`0 < mu`). -/
theorem isCoercive_posDiffusivity {mu : ℝ} (hmu : 0 < mu) :
    ∃ hcoeff : MeasureTheory.MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (diffusivityMatrix mu x)
        ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
        ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x))
      ⊤ (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))),
      IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff) :=
  ⟨memLp_energyIntegrand_adr hmu MeasureTheory.aestronglyMeasurable_const
      (beta := 0) (fun _ _ ↦ by simp) 0,
    TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_subset_ball
      (uniformlyEllipticOn_diffusivityMatrix hmu) MeasureTheory.aestronglyMeasurable_const
      MeasureTheory.aestronglyMeasurable_const MeasureTheory.aestronglyMeasurable_const
      (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp)
      (fun _ _ ↦ le_rfl) unitSquareDomain_subset_ball (by simpa using hmu) _⟩

end BackwardEulerAndSignErratum

/-! ### 4. End-to-End Joint Non-Vacuity Witness on `BlockHilbert StateSpaceL2 (2 ^ n)` -/

section EndToEndWitness

/-- First normalized Haar-strip mode in `StateSpaceL2`, supported on `(-1/2, 0) × (-1/2, 1/2)`. -/
@[expose] def adrModeZero : StateSpaceL2 := unitStripMode 2 0

/-- Second normalized Haar-strip mode in `StateSpaceL2`, supported on `(0, 1/2) × (-1/2, 1/2)`. -/
@[expose] def adrModeOne : StateSpaceL2 := unitStripMode 2 1

/-- Unit norm of `adrModeZero` in `StateSpaceL2`. -/
@[simp, grind =]
theorem norm_adrModeZero : ‖adrModeZero‖ = 1 := by
  change ‖unitStripMode 2 (0 : Fin 2).1‖ = 1; exact (orthonormal_unitStripMode 2).1 0

/-- Unit norm of `adrModeOne` in `StateSpaceL2`. -/
@[simp, grind =]
theorem norm_adrModeOne : ‖adrModeOne‖ = 1 := by
  change ‖unitStripMode 2 (1 : Fin 2).1‖ = 1; exact (orthonormal_unitStripMode 2).1 1

/-- Unit self-inner product of `adrModeZero`. -/
theorem inner_adrModeZero_self : ⟪adrModeZero, adrModeZero⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_adrModeZero, one_pow]

/-- Unit self-inner product of `adrModeOne`. -/
theorem inner_adrModeOne_self : ⟪adrModeOne, adrModeOne⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_adrModeOne, one_pow]

/-- Orthogonality of `adrModeZero` and `adrModeOne` in `StateSpaceL2`. -/
@[simp, grind =]
theorem inner_adrModeZero_adrModeOne : ⟪adrModeZero, adrModeOne⟫_ℝ = 0 := by
  change ⟪unitStripMode 2 (0 : Fin 2).1, unitStripMode 2 (1 : Fin 2).1⟫_ℝ = 0
  exact (orthonormal_unitStripMode 2).2 (by decide : (0 : Fin 2) ≠ 1)

/-- Strict positivity of `⟪adrModeZero, gaussianInitial c⟫_ℝ` for any Gaussian parameter `c : ℝ`. -/
theorem inner_adrModeZero_gaussianInitial_pos (c : ℝ) : 0 < ⟪adrModeZero, gaussianInitial c⟫_ℝ := by
  change 0 < ⟪(‖stripMode 2 0‖)⁻¹ • stripMode 2 0, gaussianInitial c⟫_ℝ
  rw [real_inner_smul_left]
  have hnorm_pos : 0 < (‖stripMode 2 0‖)⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (stripMode_ne_zero (by decide : 0 < 2)))
  exact mul_pos hnorm_pos (inner_stripMode_gaussianInitial_pos (by decide : 0 < 2) c)

/-- Non-expansive coarse propagator `G_coarse = (1 / 2) • id` on `StateSpaceL2`. -/
@[expose] def adrWitnessCoarseOp : StateSpaceL2 →L[ℝ] StateSpaceL2 :=
  (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ StateSpaceL2
/-- Definitional expansion of `adrWitnessCoarseOp`. -/
theorem adrWitnessCoarseOp_def :
    adrWitnessCoarseOp = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ StateSpaceL2 := rfl
/-- Application lemma for `adrWitnessCoarseOp`. -/
@[simp, grind =]
theorem adrWitnessCoarseOp_apply (v : StateSpaceL2) : adrWitnessCoarseOp v = (1 / 2 : ℝ) • v := rfl

/-- Non-expansiveness `‖adrWitnessCoarseOp‖ ≤ 1` on `StateSpaceL2`. -/
theorem norm_adrWitnessCoarseOp_le : ‖adrWitnessCoarseOp‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [adrWitnessCoarseOp_apply, norm_smul, Real.norm_of_nonneg (by norm_num), one_mul]
  exact mul_le_of_le_one_left (norm_nonneg v) (by norm_num)

/-- Non-symmetric fine propagator `F_fine = G_coarse + (1 / 20) • |adrModeOne⟩⟨adrModeZero|`
on `StateSpaceL2`. -/
@[expose] def adrWitnessFineOp : StateSpaceL2 →L[ℝ] StateSpaceL2 :=
  adrWitnessCoarseOp +
    (1 / 20 : ℝ) • ((InnerProductSpace.toDual ℝ StateSpaceL2 adrModeZero).smulRight adrModeOne)
/-- Definitional expansion of `adrWitnessFineOp`. -/
theorem adrWitnessFineOp_def :
    adrWitnessFineOp =
      adrWitnessCoarseOp +
        (1 / 20 : ℝ) •
          ((InnerProductSpace.toDual ℝ StateSpaceL2 adrModeZero).smulRight adrModeOne) := rfl
/-- Application lemma for `adrWitnessFineOp`. -/
@[simp, grind =]
theorem adrWitnessFineOp_apply (v : StateSpaceL2) :
    adrWitnessFineOp v =
      (1 / 2 : ℝ) • v + ((1 / 20 : ℝ) * ⟪adrModeZero, v⟫_ℝ) • adrModeOne := by
  rw [adrWitnessFineOp_def, add_apply, adrWitnessCoarseOp_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply, smul_smul]

/-- Defect operator norm bound `‖adrWitnessCoarseOp - adrWitnessFineOp‖ ≤ 1 / 20`. -/
theorem norm_adrWitnessCoarseOp_sub_fineOp_le :
    ‖adrWitnessCoarseOp - adrWitnessFineOp‖ ≤ 1 / 20 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hsub : (adrWitnessCoarseOp - adrWitnessFineOp) v =
      ((-1 / 20 : ℝ) * ⟪adrModeZero, v⟫_ℝ) • adrModeOne := by
    rw [sub_apply, adrWitnessCoarseOp_apply, adrWitnessFineOp_apply]; module
  rw [hsub, norm_smul, norm_adrModeOne, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_neg (by norm_num : (-1 / 20 : ℝ) < 0), neg_div, neg_neg]
  calc (1 / 20 : ℝ) * |⟪adrModeZero, v⟫_ℝ|
      ≤ (1 / 20 : ℝ) * (‖adrModeZero‖ * ‖v‖) := by
        gcongr; exact abs_real_inner_le_norm adrModeZero v
    _ = (1 / 20 : ℝ) * ‖v‖ := by rw [norm_adrModeZero, one_mul]

/-- Genuine non-symmetry of `adrWitnessFineOp` on `StateSpaceL2`. -/
theorem inner_adrWitnessFineOp_ne :
    ⟪adrWitnessFineOp adrModeZero, adrModeOne⟫_ℝ ≠
      ⟪adrModeZero, adrWitnessFineOp adrModeOne⟫_ℝ := by
  have hlhs : ⟪adrWitnessFineOp adrModeZero, adrModeOne⟫_ℝ = 1 / 20 := by
    rw [adrWitnessFineOp_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_adrModeZero_adrModeOne, inner_adrModeZero_self, inner_adrModeOne_self]; ring
  have hrhs : ⟪adrModeZero, adrWitnessFineOp adrModeOne⟫_ℝ = 0 := by
    rw [adrWitnessFineOp_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_adrModeZero_adrModeOne]; ring
  rw [hlhs, hrhs]; norm_num

private lemma finset_filter_le_zero (N : ℕ) [NeZero N] :
    Finset.univ.filter (· ≤ (0 : Fin N)) = {0} := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Fin.ext_iff, Fin.le_def, Fin.val_zero]; omega

private lemma blockHilbert_single_nonsym {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (F G : H →L[ℝ] H) (u v : H) (h : ⟪(G - F) u, v⟫_ℝ ≠ 0) :
    let U : BlockHilbert H 4 := WithLp.toLp 2 ![u, 0, 0, 0]
    let V : BlockHilbert H 4 := WithLp.toLp 2 ![0, v, 0, 0]
    ⟪precondOp 4 F G U, V⟫_ℝ ≠ ⟪U, precondOp 4 F G V⟫_ℝ := by
  intro U V; set A := precondOp 4 F G
  have hAU1 : A U 1 = (G - F) u := by
    have hsub := precondOp_sub_id_apply 4 F G U 1
    rw [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
      show Finset.univ.filter (· < (1 : Fin 4)) = {0} by decide, Finset.sum_singleton] at hsub
    change (A U).ofLp 1 - 0 = (G ^ (1 - 1)) ((G - F) u) at hsub
    simpa only [Nat.sub_self, pow_zero, one_apply_eq_self, sub_zero] using hsub
  have hAV0 : A V 0 = 0 := by
    have hsub := precondOp_sub_id_apply 4 F G V 0
    rw [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
      show Finset.univ.filter (· < (0 : Fin 4)) = ∅ by decide, Finset.sum_empty] at hsub
    change (A V).ofLp 0 - 0 = 0 at hsub; exact sub_zero ((A V).ofLp 0) ▸ hsub
  have hlhs : ⟪A U, V⟫_ℝ = ⟪(G - F) u, v⟫_ℝ := by
    rw [blockHilbert_inner_eq, Fin.sum_univ_four]
    change ⟪(A U).ofLp 0, 0⟫_ℝ + ⟪(A U).ofLp 1, v⟫_ℝ + ⟪(A U).ofLp 2, 0⟫_ℝ + ⟪(A U).ofLp 3, 0⟫_ℝ =
      ⟪(G - F) u, v⟫_ℝ; rw [hAU1]; simp
  have hrhs : ⟪U, A V⟫_ℝ = 0 := by
    rw [blockHilbert_inner_eq, Fin.sum_univ_four]
    change ⟪u, (A V).ofLp 0⟫_ℝ + ⟪0, (A V).ofLp 1⟫_ℝ + ⟪0, (A V).ofLp 2⟫_ℝ + ⟪0, (A V).ofLp 3⟫_ℝ = 0
    rw [hAV0]; simp
  rw [hlhs, hrhs]; exact h

private lemma precond_halfVec_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (F G : H →L[ℝ] H) (y0 : H) (hy0 : y0 ≠ 0) (hGF : (G - F) y0 ≠ 0) :
    let A := precondOp 4 F G; let b := precondRHS 4 G (systemRHS 4 y0)
    NumericalAnalysis.bicgstabHalfVec A (NumericalAnalysis.bicgstabInit A b 0) ≠ 0 := by
  intro A b hs0
  have hb0 : b 0 = y0 := by
    dsimp only [b]
    rw [precondRHS_apply, show Finset.univ.filter (· ≤ (0 : Fin 4)) = {0} by decide,
      Finset.sum_singleton]; simp
  set α : ℝ := NumericalAnalysis.bicgstabAlpha A (NumericalAnalysis.bicgstabInit A b 0)
  have hα_eq : b = α • A b := by
    rw [NumericalAnalysis.bicgstabHalfVec_def, NumericalAnalysis.bicgstabInit_r,
      NumericalAnalysis.bicgstabInit_p, map_zero, sub_zero] at hs0; exact sub_eq_zero.mp hs0
  have hA0 : A b 0 = y0 := by
    have hsub := precondOp_sub_id_apply 4 F G b 0
    rw [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply, hb0,
      show Finset.univ.filter (· < (0 : Fin 4)) = ∅ by decide, Finset.sum_empty] at hsub
    exact sub_eq_zero.mp hsub
  have hcoord0 := congr_arg (fun z : BlockHilbert H 4 ↦ z 0) hα_eq
  rw [PiLp.smul_apply, hb0, hA0] at hcoord0
  have hα1 : α = 1 := by
    have hsmul : (1 - α) • y0 = 0 := by rw [sub_smul, one_smul]; exact sub_eq_zero.mpr hcoord0
    rcases smul_eq_zero.mp hsmul with h1α | hy <;> [linarith; exact absurd hy hy0]
  have hcoord1 := congr_arg (fun z : BlockHilbert H 4 ↦ z 1) hα_eq
  rw [PiLp.smul_apply, hα1, one_smul] at hcoord1
  have hsub1 := precondOp_sub_id_apply 4 F G b 1
  rw [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply, ← hcoord1, sub_self,
    show Finset.univ.filter (· < (1 : Fin 4)) = {0} by decide, Finset.sum_singleton, hb0] at hsub1
  simp only [Fin.val_one, Nat.sub_self, Fin.val_zero, pow_zero, one_apply_eq_self] at hsub1
  exact hGF hsub1.symm

private lemma precond_contraction_of_sub_id_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) [NeZero N] (F G : H →L[ℝ] H) (y0 : H) (hy0 : y0 ≠ 0)
    (eps0 : ℝ) (hG : ‖G‖ ≤ 1)
    (hδ_le : Real.sqrt ((N * (N - 1) : ℕ) / 2) * ‖G - F‖ ≤ 1 / 5) :
    let A := precondOp N F G; let b := precondRHS N G (systemRHS N y0)
    let st0 := NumericalAnalysis.bicgstabInit A b 0
    let st1 := NumericalAnalysis.bicgstabRestartedStep A eps0 st0
    let δ : ℝ := Real.sqrt ((N * (N - 1) : ℕ) / 2) * ‖G - F‖
    δ < 1 ∧ (0 < (1 - δ) * ‖st0.r‖ ^ 2 ∧ (1 - δ) * ‖st0.r‖ ^ 2 ≤ ⟪A st0.r, st0.r⟫_ℝ) ∧
      (NumericalAnalysis.bicgstabHalfVec A st0 ≠ 0 →
        0 < ⟪A (NumericalAnalysis.bicgstabHalfVec A st0),
          NumericalAnalysis.bicgstabHalfVec A st0⟫_ℝ) ∧
      ‖st1.r‖ ≤ (4 * δ / (1 - δ ^ 2)) * ‖st0.r‖ ∧ ‖st1.r‖ < ‖st0.r‖ := by
  intro A b st0 st1 δ
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have hA_norm_sub : ‖A - ContinuousLinearMap.id ℝ (BlockHilbert H N)‖ ≤ δ :=
    norm_precondOp_sub_id_le N F G hG le_rfl (norm_nonneg _)
  have hb0 : b 0 = y0 := by
    dsimp only [b]; rw [precondRHS_apply, finset_filter_le_zero N, Finset.sum_singleton]; simp
  have hst0_r_ne : st0.r ≠ 0 := fun h0 ↦ by
    have hcoord := congr_arg (fun z : BlockHilbert H N ↦ z 0) h0
    rw [show st0.r = b by simp [st0], hb0, PiLp.zero_apply] at hcoord; exact hy0 hcoord
  obtain ⟨hnb1, hcontr⟩ := NumericalAnalysis.bicgstabRestartedStep_norm_le_of_norm_sub_id_le
    A eps0 hA_norm_sub hδ_lt (by simp [st0]) (by simp [st0]) hst0_r_ne
  have hnb2 : NumericalAnalysis.bicgstabHalfVec A st0 ≠ 0 →
      0 < ⟪A (NumericalAnalysis.bicgstabHalfVec A st0),
        NumericalAnalysis.bicgstabHalfVec A st0⟫_ℝ := fun hs0_ne ↦ by
    set s0 := NumericalAnalysis.bicgstabHalfVec A st0
    have hEs : |⟪(A - ContinuousLinearMap.id ℝ (BlockHilbert H N)) s0, s0⟫_ℝ| ≤ δ * ‖s0‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
        ((A - ContinuousLinearMap.id ℝ _).le_opNorm s0) (norm_nonneg s0)).trans_eq (by ring)
        |>.trans (mul_le_mul_of_nonneg_right hA_norm_sub (sq_nonneg ‖s0‖)))
    have hinner_eq : ⟪A s0, s0⟫_ℝ =
        ‖s0‖ ^ 2 + ⟪(A - ContinuousLinearMap.id ℝ (BlockHilbert H N)) s0, s0⟫_ℝ := by
      have hsplit : A s0 = s0 + (A - ContinuousLinearMap.id ℝ (BlockHilbert H N)) s0 := by
        rw [sub_apply, ContinuousLinearMap.id_apply]; abel
      rw [hsplit, inner_add_left, real_inner_self_eq_norm_sq]
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hδ_lt) (pow_pos (norm_pos_iff.mpr hs0_ne) 2))
      (by linarith [(abs_le.mp hEs).1])
  have h4δ_lt : 4 * δ / (1 - δ ^ 2) < 1 := by
    have hδ0 : 0 ≤ δ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    rw [div_lt_one (by nlinarith)]; nlinarith
  exact ⟨hδ_lt, hnb1, hnb2, hcontr, hcontr.trans_lt
    ((mul_lt_mul_of_pos_right h4δ_lt (norm_pos_iff.mpr hst0_r_ne)).trans_eq (one_mul _))⟩

/-- End-to-end joint non-vacuity and PiTSBiCG convergence witness on
`BlockHilbert StateSpaceL2 4` (`4 = 2 ^ 2` subdomains) with Gaussian initial state
`y₀ = gaussianInitial 1`. -/
theorem exists_adr_pitsbicg_joint_witness (eps0 : ℝ) :
    ∃ (F_fine G_coarse : StateSpaceL2 →L[ℝ] StateSpaceL2) (u v : StateSpaceL2)
      (U V : BlockHilbert StateSpaceL2 4),
      let y0 := gaussianInitial 1
      let A := precondOp 4 F_fine G_coarse
      let b := precondRHS 4 G_coarse (systemRHS 4 y0)
      let st0 := NumericalAnalysis.bicgstabInit A b 0
      let st1 := NumericalAnalysis.bicgstabRestartedStep A eps0 st0
      let δ := Real.sqrt ((4 * (4 - 1) : ℕ) / 2) * ‖G_coarse - F_fine‖
      ¬ FiniteDimensional ℝ StateSpaceL2 ∧ y0 ≠ 0 ∧ ⟪F_fine u, v⟫_ℝ ≠ ⟪u, F_fine v⟫_ℝ ∧
        ‖G_coarse‖ ≤ 1 ∧ δ < 1 ∧ ⟪A U, V⟫_ℝ ≠ ⟪U, A V⟫_ℝ ∧
        (A - ContinuousLinearMap.id ℝ (BlockHilbert StateSpaceL2 4)) ^ 4 = 0 ∧
        (∀ (w : BlockHilbert StateSpaceL2 4) (m : ℕ), 4 ≤ m →
          primalKrylov A w m = primalKrylov A w 4 ∧ dualKrylov A w m = dualKrylov A w 4) ∧
        (0 < (1 - δ) * ‖st0.r‖ ^ 2 ∧ (1 - δ) * ‖st0.r‖ ^ 2 ≤ ⟪A st0.r, st0.r⟫_ℝ) ∧
        0 < ⟪A (NumericalAnalysis.bicgstabHalfVec A st0),
          NumericalAnalysis.bicgstabHalfVec A st0⟫_ℝ ∧
        ‖st1.r‖ ≤ (4 * δ / (1 - δ ^ 2)) * ‖st0.r‖ ∧ ‖st1.r‖ < ‖st0.r‖ := by
  refine ⟨adrWitnessFineOp, adrWitnessCoarseOp, adrModeZero, adrModeOne,
    WithLp.toLp 2 ![adrModeZero, 0, 0, 0], WithLp.toLp 2 ![0, adrModeOne, 0, 0], ?_⟩
  have hy0_ne : gaussianInitial 1 ≠ 0 := gaussianInitial_ne_zero 1
  have hGF_inner : ⟪(adrWitnessCoarseOp - adrWitnessFineOp) adrModeZero, adrModeOne⟫_ℝ ≠ 0 := by
    rw [sub_apply, inner_sub_left, adrWitnessCoarseOp_apply, real_inner_smul_left,
      inner_adrModeZero_adrModeOne, mul_zero, zero_sub, adrWitnessFineOp_apply, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, inner_adrModeZero_adrModeOne,
      inner_adrModeZero_self, inner_adrModeOne_self]; norm_num
  have hGF_y0 : (adrWitnessCoarseOp - adrWitnessFineOp) (gaussianInitial 1) ≠ 0 := by
    rw [sub_apply, adrWitnessCoarseOp_apply, adrWitnessFineOp_apply]; intro h0
    have hinner := congr_arg (fun z : StateSpaceL2 ↦ ⟪adrModeOne, z⟫_ℝ) h0
    simp only [inner_zero_right, inner_sub_right, inner_add_right, real_inner_smul_right,
      inner_adrModeOne_self, mul_one] at hinner; linarith [inner_adrModeZero_gaussianInitial_pos 1]
  have hδ_le :
      Real.sqrt ((4 * (4 - 1) : ℕ) / 2) * ‖adrWitnessCoarseOp - adrWitnessFineOp‖ ≤ 1 / 5 := by
    rw [show Real.sqrt ((4 * (4 - 1) : ℕ) / 2) = Real.sqrt 6 by norm_num]
    have hsqrt6 : Real.sqrt 6 ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
    exact (mul_le_mul_of_nonneg_left norm_adrWitnessCoarseOp_sub_fineOp_le
      (Real.sqrt_nonneg 6)).trans (by linarith)
  obtain ⟨hδ_lt, hnb1, hnb2, hcontr, hstrict⟩ :=
    precond_contraction_of_sub_id_le 4 adrWitnessFineOp adrWitnessCoarseOp
      (gaussianInitial 1) hy0_ne eps0 norm_adrWitnessCoarseOp_le hδ_le
  have hs0_ne := precond_halfVec_ne_zero adrWitnessFineOp adrWitnessCoarseOp
    (gaussianInitial 1) hy0_ne hGF_y0
  refine ⟨not_finiteDimensional_stateSpaceL2, hy0_ne, inner_adrWitnessFineOp_ne,
    norm_adrWitnessCoarseOp_le, hδ_lt,
    blockHilbert_single_nonsym adrWitnessFineOp adrWitnessCoarseOp adrModeZero adrModeOne hGF_inner,
    precondOp_sub_id_pow_eq_zero 4 adrWitnessFineOp adrWitnessCoarseOp,
    fun w m hm ↦ ⟨primalKrylov_stabilizes 4 adrWitnessFineOp adrWitnessCoarseOp w hm,
      dualKrylov_stabilizes 4 adrWitnessFineOp adrWitnessCoarseOp w hm⟩,
    hnb1, hnb2 hs0_ne, hcontr, hstrict⟩

/-- Finite-step Krylov stabilization and exact termination of unrestarted PiTSBiCG on
`BlockHilbert StateSpaceL2 (2 ^ n)` for any subdomain count `N = 2 ^ n` (covering
`n ∈ {2, 3, 4, 5, 6}`) and Gaussian initial state `gaussianInitial c`. -/
theorem adr_pitsbicg_finite_termination (n : ℕ) (F G : StateSpaceL2 →L[ℝ] StateSpaceL2) (c : ℝ)
    (x0 : BlockHilbert StateSpaceL2 (2 ^ n))
    (hnb : ∀ j < 2 ^ n,
      ((NumericalAnalysis.bicgstabIterate (precondOp (2 ^ n) F G)
          (precondRHS (2 ^ n) G (systemRHS (2 ^ n) (gaussianInitial c))) x0 j).r ≠ 0 →
        ⟪(NumericalAnalysis.bicgstabIterate (precondOp (2 ^ n) F G)
            (precondRHS (2 ^ n) G (systemRHS (2 ^ n) (gaussianInitial c))) x0 j).r,
          precondRHS (2 ^ n) G (systemRHS (2 ^ n) (gaussianInitial c)) -
            precondOp (2 ^ n) F G x0⟫_ℝ ≠ 0 ∧
        ⟪precondOp (2 ^ n) F G (NumericalAnalysis.bicgstabIterate (precondOp (2 ^ n) F G)
            (precondRHS (2 ^ n) G (systemRHS (2 ^ n) (gaussianInitial c))) x0 j).p,
          precondRHS (2 ^ n) G (systemRHS (2 ^ n) (gaussianInitial c)) -
            precondOp (2 ^ n) F G x0⟫_ℝ ≠ 0) ∧
      (NumericalAnalysis.bicgstabHalfVec (precondOp (2 ^ n) F G)
          (NumericalAnalysis.bicgstabIterate (precondOp (2 ^ n) F G)
            (precondRHS (2 ^ n) G (systemRHS (2 ^ n) (gaussianInitial c))) x0 j) ≠ 0 →
        ⟪precondOp (2 ^ n) F G (NumericalAnalysis.bicgstabHalfVec (precondOp (2 ^ n) F G)
            (NumericalAnalysis.bicgstabIterate (precondOp (2 ^ n) F G)
              (precondRHS (2 ^ n) G (systemRHS (2 ^ n) (gaussianInitial c))) x0 j)),
          NumericalAnalysis.bicgstabHalfVec (precondOp (2 ^ n) F G)
            (NumericalAnalysis.bicgstabIterate (precondOp (2 ^ n) F G)
              (precondRHS (2 ^ n) G (systemRHS (2 ^ n) (gaussianInitial c))) x0 j)⟫_ℝ ≠ 0)) :
    (precondOp (2 ^ n) F G - ContinuousLinearMap.id ℝ (BlockHilbert StateSpaceL2 (2 ^ n))) ^
        (2 ^ n) = 0 ∧
      (∀ (w : BlockHilbert StateSpaceL2 (2 ^ n)) (m : ℕ), 2 ^ n ≤ m →
        primalKrylov (precondOp (2 ^ n) F G) w m = primalKrylov (precondOp (2 ^ n) F G) w (2 ^ n) ∧
        dualKrylov (precondOp (2 ^ n) F G) w m = dualKrylov (precondOp (2 ^ n) F G) w (2 ^ n)) ∧
      (NumericalAnalysis.bicgstabIterate (precondOp (2 ^ n) F G)
        (precondRHS (2 ^ n) G (systemRHS (2 ^ n) (gaussianInitial c))) x0 (2 ^ n)).r = 0 ∧
      fineSystemOp (2 ^ n) F (NumericalAnalysis.bicgstabIterate (precondOp (2 ^ n) F G)
        (precondRHS (2 ^ n) G (systemRHS (2 ^ n) (gaussianInitial c))) x0 (2 ^ n)).x =
        systemRHS (2 ^ n) (gaussianInitial c) := by
  obtain ⟨hres, hsol⟩ := precond_bicgstabIterate_exact (2 ^ n) F G
    (systemRHS (2 ^ n) (gaussianInitial c)) x0 hnb
  refine ⟨precondOp_sub_id_pow_eq_zero (2 ^ n) F G,
    fun w m hm ↦ ⟨primalKrylov_stabilizes (2 ^ n) F G w hm,
      dualKrylov_stabilizes (2 ^ n) F G w hm⟩, hres, ?_⟩
  rw [fineSystemOp_def, systemRHS_def]; exact hsol

private lemma sum_fin_two_pow_one {M : Type*} [AddCommMonoid M] (f : Fin (2 ^ 1) → M) :
    (∑ i : Fin (2 ^ 1), f i) = f 0 + f 1 := Fin.sum_univ_two (fun i : Fin 2 ↦ f ⟨i.1, i.2⟩)

private lemma precond_two_zero_nonbreakdown {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (F : H →L[ℝ] H) (y0 : H) (hy0 : y0 ≠ 0) (hFy0 : F y0 ≠ 0) :
    let G0 : H →L[ℝ] H := 0
    let A2 := precondOp (2 ^ 1) F G0
    let b2 := precondRHS (2 ^ 1) G0 (systemRHS (2 ^ 1) y0)
    let st2 := NumericalAnalysis.bicgstabIterate A2 b2 0
    A2 ≠ ContinuousLinearMap.id ℝ (BlockHilbert H (2 ^ 1)) ∧
      (st2 0).r ≠ 0 ∧ NumericalAnalysis.bicgstabHalfVec A2 (st2 0) ≠ 0 ∧
      ∀ j < 2 ^ 1,
        ((st2 j).r ≠ 0 → ⟪(st2 j).r, b2 - A2 0⟫_ℝ ≠ 0 ∧ ⟪A2 (st2 j).p, b2 - A2 0⟫_ℝ ≠ 0) ∧
        (NumericalAnalysis.bicgstabHalfVec A2 (st2 j) ≠ 0 →
          ⟪A2 (NumericalAnalysis.bicgstabHalfVec A2 (st2 j)),
            NumericalAnalysis.bicgstabHalfVec A2 (st2 j)⟫_ℝ ≠ 0) := by
  intro G0 A2 b2 st2
  have hle1 : Finset.univ.filter (· ≤ (1 : Fin (2 ^ 1))) = Finset.univ := by decide
  have hA2_apply : ∀ u : BlockHilbert H (2 ^ 1),
      A2 u 0 = u 0 ∧ A2 u 1 = u 1 - F (u 0) := fun u ↦ by
    have h0 := precondOp_sub_id_apply (2 ^ 1) F G0 u 0
    have h1 := precondOp_sub_id_apply (2 ^ 1) F G0 u 1
    rw [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
      show Finset.univ.filter (· < (0 : Fin (2 ^ 1))) = ∅ by decide,
      Finset.sum_empty, sub_eq_zero] at h0
    rw [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
      show Finset.univ.filter (· < (1 : Fin (2 ^ 1))) = {0} by decide,
      Finset.sum_singleton] at h1
    change A2 u 1 - u 1 = (G0 ^ (1 - 1 - 0)) ((G0 - F) (u 0)) at h1
    simp only [G0, Nat.sub_self, pow_zero, one_apply_eq_self, zero_sub, neg_apply] at h1
    exact ⟨h0, by rw [sub_eq_add_neg, ← h1]; abel⟩
  have hb2_0 : b2 0 = y0 := by
    dsimp only [b2]
    rw [precondRHS_apply, show Finset.univ.filter (· ≤ (0 : Fin (2 ^ 1))) = {0} by decide,
      Finset.sum_singleton]; simp
  have hb2_1 : b2 1 = 0 := by
    dsimp only [b2]; rw [precondRHS_apply, hle1, sum_fin_two_pow_one]
    change (G0 ^ (1 - 0)) (systemRHS 2 y0 0) + (G0 ^ (1 - 1)) (systemRHS 2 y0 1) = 0; simp [G0]
  have hA2_ne_id : A2 ≠ ContinuousLinearMap.id ℝ (BlockHilbert H (2 ^ 1)) := fun hid ↦ by
    have hc := congr_arg (fun T : BlockHilbert H (2 ^ 1) →L[ℝ] BlockHilbert H (2 ^ 1) ↦ T b2 1) hid
    rw [(hA2_apply b2).2, hb2_0, hb2_1, zero_sub, ContinuousLinearMap.id_apply, hb2_1] at hc
    exact hFy0 (neg_eq_zero.mp hc)
  have hst2_0_r_ne : (st2 0).r ≠ 0 := fun h0 ↦
    hy0 (by simpa [st2, hb2_0] using congr_arg (fun z : BlockHilbert H (2 ^ 1) ↦ z 0) h0)
  have hbb : ⟪b2, b2⟫_ℝ = ⟪y0, y0⟫_ℝ := by
    rw [blockHilbert_inner_eq, sum_fin_two_pow_one, hb2_0, hb2_1, inner_zero_left, add_zero]
  have hAbb : ⟪A2 b2, b2⟫_ℝ = ⟪y0, y0⟫_ℝ := by
    rw [blockHilbert_inner_eq, sum_fin_two_pow_one, (hA2_apply b2).1, hb2_0, hb2_1,
      inner_zero_right, add_zero]
  have hyy_ne : ⟪y0, y0⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hy0
  have hr0 : (st2 0).r = b2 := by simp [st2]
  have hp0 : (st2 0).p = b2 := by simp [st2]
  have hrt0 : (st2 0).rTilde = b2 := by simp [st2]
  have hα2 : NumericalAnalysis.bicgstabAlpha A2 (st2 0) = 1 := by
    rw [NumericalAnalysis.bicgstabAlpha_def, hr0, hp0, hrt0, hbb, hAbb, div_self hyy_ne]
  set s20 := NumericalAnalysis.bicgstabHalfVec A2 (st2 0)
  have hs20_eq : s20 = b2 - A2 b2 := by
    dsimp only [s20]; rw [NumericalAnalysis.bicgstabHalfVec_def, hr0, hp0, hα2, one_smul]
  have hs20_0 : s20 0 = 0 := by rw [hs20_eq, PiLp.sub_apply, (hA2_apply b2).1, sub_self]
  have hs20_ne : s20 ≠ 0 := fun h0 ↦ hFy0 (by
    have hs1 : s20 1 = F y0 := by rw [hs20_eq, PiLp.sub_apply, (hA2_apply b2).2, hb2_0, hb2_1]; abel
    simpa [hs1] using congr_arg (fun z : BlockHilbert H (2 ^ 1) ↦ z 1) h0)
  have hAs20 : A2 s20 = s20 := by
    ext i; fin_cases i <;> [exact (hA2_apply s20).1;
      (change A2 s20 1 = s20 1; rw [(hA2_apply s20).2, hs20_0, map_zero, sub_zero])]
  have hst2_1_r : (st2 1).r = 0 := by
    have hstep : st2 1 = NumericalAnalysis.bicgstabStep A2 (st2 0) :=
      NumericalAnalysis.bicgstabIterate_succ A2 b2 0 0
    rw [hstep, NumericalAnalysis.bicgstabStep_r, NumericalAnalysis.bicgstabNextResidual_def]
    change s20 - NumericalAnalysis.bicgstabOmega A2 s20 • A2 s20 = 0
    rw [NumericalAnalysis.bicgstabOmega_def, hAs20, div_self (inner_self_ne_zero.mpr hs20_ne),
      one_smul, sub_self]
  refine ⟨hA2_ne_id, hst2_0_r_ne, hs20_ne, fun j hj ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj0 | rfl
  · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj0
    refine ⟨fun _ ↦ ?_, fun _ ↦ by rw [hAs20]; exact inner_self_ne_zero.mpr hs20_ne⟩
    rw [map_zero, sub_zero, hr0, hp0, hbb, hAbb]; exact ⟨hyy_ne, hyy_ne⟩
  · exact ⟨fun h ↦ absurd hst2_1_r h, fun h ↦ absurd (by
      simp [NumericalAnalysis.bicgstabHalfVec_def, NumericalAnalysis.bicgstabAlpha_def,
        hst2_1_r]) h⟩

private lemma precond_self_nonbreakdown {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (n : ℕ) (F : H →L[ℝ] H) (y0 : H) (hy0 : y0 ≠ 0) :
    let An := precondOp (2 ^ n) F F
    let bn := precondRHS (2 ^ n) F (systemRHS (2 ^ n) y0)
    let stn := NumericalAnalysis.bicgstabIterate An bn 0
    (stn 0).r ≠ 0 ∧ ∀ j < 2 ^ n,
      ((stn j).r ≠ 0 → ⟪(stn j).r, bn - An 0⟫_ℝ ≠ 0 ∧ ⟪An (stn j).p, bn - An 0⟫_ℝ ≠ 0) ∧
      (NumericalAnalysis.bicgstabHalfVec An (stn j) ≠ 0 →
        ⟪An (NumericalAnalysis.bicgstabHalfVec An (stn j)),
          NumericalAnalysis.bicgstabHalfVec An (stn j)⟫_ℝ ≠ 0) := by
  intro An bn stn; have : NeZero (2 ^ n) := ⟨(Nat.two_pow_pos n).ne'⟩
  have hAn : An = ContinuousLinearMap.id ℝ (BlockHilbert H (2 ^ n)) := precondOp_self (2 ^ n) F
  have hbn0 : bn 0 = y0 := by
    dsimp only [bn]
    rw [precondRHS_apply, finset_filter_le_zero (2 ^ n), Finset.sum_singleton]; simp
  have hbn_ne : bn ≠ 0 := fun h0 ↦
    hy0 (by simpa [hbn0] using congr_arg (fun z : BlockHilbert H (2 ^ n) ↦ z 0) h0)
  have hbn_norm : ‖bn‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hbn_ne)
  have hs0_eq : NumericalAnalysis.bicgstabHalfVec An (stn 0) = 0 := by
    have hr0 : (stn 0).r = bn := by simp [stn]
    have hp0 : (stn 0).p = bn := by simp [stn]
    have hα : NumericalAnalysis.bicgstabAlpha An (stn 0) = 1 := by
      simp [NumericalAnalysis.bicgstabAlpha_def, stn, hAn, hbn_norm]
    rw [NumericalAnalysis.bicgstabHalfVec_def, hr0, hp0, hα, one_smul, hAn,
      ContinuousLinearMap.id_apply, sub_self]
  have hhalf_zero : ∀ st : NumericalAnalysis.BiCGSTABState (BlockHilbert H (2 ^ n)), st.r = 0 →
      NumericalAnalysis.bicgstabHalfVec An st = 0 := fun st hr ↦ by
    simp [NumericalAnalysis.bicgstabHalfVec_def, NumericalAnalysis.bicgstabAlpha_def, hr]
  have hstep_r : ∀ st : NumericalAnalysis.BiCGSTABState (BlockHilbert H (2 ^ n)), st.r = 0 →
      (NumericalAnalysis.bicgstabStep An st).r = 0 := fun st hr ↦ by
    rw [NumericalAnalysis.bicgstabStep_r, NumericalAnalysis.bicgstabNextResidual_def,
      hhalf_zero st hr, map_zero, smul_zero, sub_zero]
  have hstn_succ : ∀ m : ℕ, stn (m + 1) = NumericalAnalysis.bicgstabStep An (stn m) :=
    fun m ↦ NumericalAnalysis.bicgstabIterate_succ An bn 0 m
  have hstn_succ_r : ∀ m : ℕ, (stn (m + 1)).r = 0 := fun m ↦
    Nat.rec (motive := fun m ↦ (stn (m + 1)).r = 0)
      (by rw [hstn_succ 0, NumericalAnalysis.bicgstabStep_r,
        NumericalAnalysis.bicgstabNextResidual_def, hs0_eq, map_zero, smul_zero, sub_zero])
      (fun m ih ↦ by rw [hstn_succ (m + 1)]; exact hstep_r _ ih) m
  refine ⟨by simpa [stn] using hbn_ne, fun j _ ↦ ?_⟩
  cases j with
  | zero => refine ⟨fun _ ↦ by simp [stn, hAn, hbn_norm], fun h ↦ absurd hs0_eq h⟩
  | succ m =>
    exact ⟨fun h ↦ absurd (hstn_succ_r m) h,
      fun h ↦ absurd (hhalf_zero (stn (m + 1)) (hstn_succ_r m)) h⟩

/-- Joint non-vacuity witness for `adr_pitsbicg_finite_termination` on infinite-dimensional
`StateSpaceL2` with Gaussian initial condition `y₀ = gaussianInitial 1`:
1. On `BlockHilbert StateSpaceL2 2` (`n = 1`) with non-symmetric `F = adrWitnessFineOp` and
   `G = 0` (`F ≠ G` and `precondOp 2 F G ≠ id`), step `j = 0` non-vacuously satisfies both
   `r₀ ≠ 0` and `s₀ ≠ 0` and `adr_pitsbicg_finite_termination` yields `r₂ = 0` and
   `fineSystemOp 2 F x₂ = systemRHS 2 y₀`.
2. On `BlockHilbert StateSpaceL2 (2 ^ n)` for every `n : ℕ` (covering `n ∈ {2, 3, 4, 5, 6}`)
   with `F = G = adrWitnessFineOp`, `r₀ ≠ 0` holds and `adr_pitsbicg_finite_termination` yields
   `r_{2^n} = 0` and `fineSystemOp (2 ^ n) F x_{2^n} = systemRHS (2 ^ n) y₀`. -/
theorem exists_adr_pitsbicg_finite_termination_witness :
    let y0 : StateSpaceL2 := gaussianInitial 1
    let F : StateSpaceL2 →L[ℝ] StateSpaceL2 := adrWitnessFineOp
    let G0 : StateSpaceL2 →L[ℝ] StateSpaceL2 := 0
    let A2 := precondOp (2 ^ 1) F G0
    let b2 := precondRHS (2 ^ 1) G0 (systemRHS (2 ^ 1) y0)
    let st2 := NumericalAnalysis.bicgstabIterate A2 b2 0
    ¬ FiniteDimensional ℝ StateSpaceL2 ∧ y0 ≠ 0 ∧ F ≠ G0 ∧
      A2 ≠ ContinuousLinearMap.id ℝ (BlockHilbert StateSpaceL2 (2 ^ 1)) ∧
      (st2 0).r ≠ 0 ∧ NumericalAnalysis.bicgstabHalfVec A2 (st2 0) ≠ 0 ∧
      (st2 (2 ^ 1)).r = 0 ∧ fineSystemOp (2 ^ 1) F (st2 (2 ^ 1)).x = systemRHS (2 ^ 1) y0 ∧
      ∀ n : ℕ,
        let An := precondOp (2 ^ n) F F
        let bn := precondRHS (2 ^ n) F (systemRHS (2 ^ n) y0)
        let stn := NumericalAnalysis.bicgstabIterate An bn 0
        (stn 0).r ≠ 0 ∧ (stn (2 ^ n)).r = 0 ∧
          fineSystemOp (2 ^ n) F (stn (2 ^ n)).x = systemRHS (2 ^ n) y0 := by
  intro y0 F G0 A2 b2 st2
  have hy0 : y0 ≠ 0 := gaussianInitial_ne_zero 1
  have hFy0 : F y0 ≠ 0 := fun h0 ↦ by
    have hin := congr_arg (fun z : StateSpaceL2 ↦ ⟪adrModeZero, z⟫_ℝ) h0
    rw [inner_zero_right, adrWitnessFineOp_apply, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_adrModeZero_adrModeOne, mul_zero, add_zero] at hin
    linarith [inner_adrModeZero_gaussianInitial_pos 1]
  have hFG0 : F ≠ G0 := fun h ↦ hFy0 (by simp [G0, h])
  obtain ⟨hA2_ne_id, hst2_0_r_ne, hs20_ne, hnb2⟩ := precond_two_zero_nonbreakdown F y0 hy0 hFy0
  obtain ⟨-, -, hr2, hx2⟩ := adr_pitsbicg_finite_termination 1 F G0 1 0 hnb2
  refine ⟨not_finiteDimensional_stateSpaceL2, hy0, hFG0, hA2_ne_id,
    hst2_0_r_ne, hs20_ne, hr2, hx2, fun n ↦ ?_⟩
  obtain ⟨hbn_ne, hnbn⟩ := precond_self_nonbreakdown n F y0 hy0
  obtain ⟨-, -, hrn, hxn⟩ := adr_pitsbicg_finite_termination n F F 1 0 hnbn
  exact ⟨hbn_ne, hrn, hxn⟩

end EndToEndWitness

end Papers.arxiv_2203_10148
