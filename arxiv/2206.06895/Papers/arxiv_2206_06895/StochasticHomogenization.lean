module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Sarti, Mattia Galeotti, and
   Giovanna Citti, "The cortical V1 transform as a heterogeneous Poisson problem",
   arXiv:2206.06895 (v2), https://arxiv.org/abs/2206.06895. Original paper copyright (c) 2022-2023
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Homogenization.StochasticDifference
public import Papers.arxiv_2206_06895.DiscreteDirichlet

import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FinCases

/-!
# Discrete $H$-Convergence and Stochastic Homogenization of Cortical Random Walks

Discrete-to-continuum $H$-convergence, ergodic stationary difference operators, the stochastic
homogenization theorem of Piatnitski and Remy (`EllipticHomogenization`), two-dimensional isotropy
under ninety-degree rotational equivariance, and the Bernoulli-$\{\delta, 1\}$ harmonic-mean random
walk model from Sections 5.2 (Definitions 5.7--5.8) and 5.3 of Sarti, Galeotti, and Citti, *The
cortical V1 transform as a heterogeneous Poisson problem* (`arXiv:2206.06895v2`).

## Main declarations & source correspondence (`M155595.tex`, lines 845--1038)
* Discrete $H$-convergence and uniqueness (Definitions 5.7--5.8, lines 860--883):
  `hConverges_weaklyConvergesMeshL2`, `tendsto_integral_meshExtend_mul_of_tendsto_eLpNorm`,
  `homogenizedMatrix_unique`.
* Ergodic actions, Definition 5.9, Remark 5.10, and Theorem 5.11 (lines 891--958):
  `isErgodicZdAction_paper_def_iff`, `stationaryOperator`,
  `isUniformlyEllipticDiscrete_stationary_of_nearestNeighbor`,
  `ae_isUniformlyEllipticDiscrete_stationary_of_nearestNeighbor`, `not_coercive_linear_norm_rmkA`,
  `stochastic_poisson_homogenization`.
* Bernoulli-$\{\delta, 1\}$ environment, Proposition 5.12 (`\cite[\S2]{koz87}`), and harmonic-mean
  weights (Section 5.3, lines 970--1012):
  `EnvConfig2D`, `bernoulliEnvLaw`, `bernoulliFieldMeasure`, `kappaRandomVar`,
  `isErgodicZdAction_bernoulliField`, `ae_const_of_latticeShift_invariant_bernoulli`,
  `isotropic_walk_homogenization_of_rot90_equivariant`, `nnZeroStencil2D`, `prBondWeight`,
  `piatnitskiRemyWeights`, `isReversibleEllipticWalk_piatnitskiRemyWeights`, `rot90Env`,
  `piatnitskiRemy_isotropic_homogenization`, `not_nonneg_piatnitskiRemyWeights_of_gt_one`,
  `not_nonneg_piatnitskiRemyWeights_moore6`.

## Formalization Notes
* **Unsquared Euclidean norm in Remark 5.10 (`arXiv:2206.06895v2`, line 922)**:
  The literal inequality $c_2 \|\eta\|_E \le \sum a_{ij}\eta_i\eta_j$ fails homogeneity for every
  matrix (`not_coercive_linear_norm_rmkA`); nearest-neighbor quadratic coercivity yields uniform
  ellipticity (`isUniformlyEllipticDiscrete_stationary_of_nearestNeighbor`).
* **Omitted rotational isotropy in Proposition 5.12 (`arXiv:2206.06895v2`, lines 994--1002)**:
  Adding $90^\circ$ rotational equivariance yields
  `isotropic_walk_homogenization_of_rot90_equivariant`; without it, `anisoWalkWeights2D` (in
  `AnisotropicWalks.lean`) refutes isotropy.
* **Omitted parameter and stencil bounds for harmonic-mean weights (`arXiv:2206.06895v2`, Section
  5.3, lines 974, 1004--1012)**: The harmonic-mean transition formula gives $p_0 < 0$ when
  $\delta > 1$ or when $\Lambda$ has $> 4$ nonzero steps
  (`not_nonneg_piatnitskiRemyWeights_of_gt_one`, `not_nonneg_piatnitskiRemyWeights_moore6`); on
  `nnZeroStencil2D` with $0 < \delta \le 1$, it yields isotropic homogenization
  (`piatnitskiRemy_isotropic_homogenization`).
-/

public section
noncomputable section
namespace Papers.arxiv_2206_06895

open EllipticHomogenization Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti
  TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology

/-! ### 1. Discrete H-Convergence and Homogenized Matrix Uniqueness -/
section DiscreteHConvergenceBridge

variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℤᵈ" => Fin d → ℤ

/-- Bridging `EllipticHomogenization.DiscreteHConvergesOn` to the piecewise-constant weak
$L^2(Q)$ convergence predicate `WeaklyConvergesMeshL2`. -/
theorem hConverges_weaklyConvergesMeshL2 {Q : Set ℝᵈ} {hQ : IsOpen Q} {Λ : Finset ℤᵈ}
    {A_fam : ℝ → ℤᵈ → Matrix Λ Λ ℝ} {A₀ : ℝᵈ → Matrix (Fin d) (Fin d) ℝ}
    (hH : DiscreteHConvergesOn Q hQ Λ A_fam A₀)
    {f : Lp ℝ 2 (volume.restrict Q)} {f_fam : ℝ → ℤᵈ → ℝ}
    (hf_conv : Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (f_fam ε) x - f x) 2
      (volume.restrict Q)) (𝓝[>] 0) (𝓝 0))
    {u_fam : ℝ → ℤᵈ → ℝ}
    (hu_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSupportedOnGrid Q ε (u_fam ε) ∧
      ∀ k ∈ discreteGrid Q ε, discreteDivOp ε Λ (A_fam ε) (u_fam ε) k = f_fam ε k)
    {u₀ : W1p0 volume ⟨Q, hQ⟩ 2}
    (hu₀ : TauCeti.PDE.IsWeakSolutionDirichlet A₀ 0 0 f u₀) :
    WeaklyConvergesMeshL2 Q u_fam (W1p.value (u₀ : W1p volume ⟨Q, hQ⟩ 2)) ∧
      (∀ r : Fin d, WeaklyConvergesMeshL2 Q (fun ε ↦ latticeDiffOp ε (Pi.single r 1) (u_fam ε))
        (fun x ↦ W1p.gradient (u₀ : W1p volume ⟨Q, hQ⟩ 2) x r)) ∧
      (∀ r : Fin d, WeaklyConvergesMeshL2 Q
        (fun ε k ↦ discreteFluxVec ε Λ (A_fam ε) (u_fam ε) k r)
        (fun x ↦ (A₀ x *ᵥ W1p.gradient (u₀ : W1p volume ⟨Q, hQ⟩ 2) x) r)) :=
  (discreteHConvergesOn_iff.mp hH) f f_fam hf_conv u_fam hu_ev u₀ hu₀

/-- Strong $L^2(Q)$ convergence `meshExtend ε (f_fam ε) → f` implies weak $L^2(Q)$ (and hence
distributional $W^{-1,2}(Q)$) convergence of forcing pairings against every $g \in L^2(Q)$. -/
theorem tendsto_integral_meshExtend_mul_of_tendsto_eLpNorm {Q : Set ℝᵈ}
    {f : Lp ℝ 2 (volume.restrict Q)} {f_fam : ℝ → ℤᵈ → ℝ}
    (hf_conv : Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (f_fam ε) x - f x) 2
      (volume.restrict Q)) (𝓝[>] 0) (𝓝 0))
    {g : ℝᵈ → ℝ} (hg : MemLp g 2 (volume.restrict Q)) :
    Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (f_fam ε) x * g x) (𝓝[>] 0)
      (𝓝 (∫ x in Q, f x * g x)) := by
  let G : Lp ℝ 2 (volume.restrict Q) := hg.toLp g
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm0 : Tendsto (fun ε ↦ (eLpNorm (fun x ↦ meshExtend ε (f_fam ε) x - f x) 2
      (volume.restrict Q)).toReal * ‖G‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      hf_conv).mul_const ‖G‖
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm0
  filter_upwards [self_mem_nhdsWithin, ENNReal.tendsto_nhds_zero.mp hf_conv 1 one_pos]
    with ε _ hε1
  have hdiff_mem : MemLp (fun x ↦ meshExtend ε (f_fam ε) x - f x) 2 (volume.restrict Q) :=
    hε1.trans_lt ENNReal.one_lt_top
  have hfm : MemLp (meshExtend ε (f_fam ε)) 2 (volume.restrict Q) := by
    have heq : meshExtend ε (f_fam ε) = (fun x ↦ meshExtend ε (f_fam ε) x - f x) + f := by
      ext x; simp
    rw [heq]; exact hdiff_mem.add (Lp.memLp f)
  let Fε : Lp ℝ 2 (volume.restrict Q) := hfm.toLp (meshExtend ε (f_fam ε))
  have h1 : ∫ x in Q, meshExtend ε (f_fam ε) x * g x = ⟪Fε, G⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((hfm.coeFn_toLp.and hg.coeFn_toLp).mono fun x ⟨hx1, hx2⟩ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hx1, hx2, mul_comm])
  have h2 : ∫ x in Q, f x * g x = ⟪f, G⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, mul_comm])
  rw [h1, h2, ← inner_sub_left, Real.norm_eq_abs]
  refine (abs_real_inner_le_norm (Fε - f) G).trans ?_
  refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg G)
  rw [Lp.norm_def]
  exact congrArg ENNReal.toReal
    (eLpNorm_congr_ae ((Lp.coeFn_sub Fε f).trans (hfm.coeFn_toLp.sub EventuallyEq.rfl)))

/-- Uniqueness of constant uniformly elliptic homogenized matrices on any nonempty bounded open
domain `Q ⊆ B(0, R)` for uniformly coercive lattice operators. -/
theorem homogenizedMatrix_unique [NeZero d] {Q : Set ℝᵈ} {hQ : IsOpen Q} {Λ : Finset ℤᵈ}
    {A₁ : ℤᵈ → Matrix Λ Λ ℝ} {A₀ A₀' : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : IsHomogenizedMatrix Q hQ Λ A₁ A₀) (h₂ : IsHomogenizedMatrix Q hQ Λ A₁ A₀')
    {R : ℝ} (hR : 0 < R) (hQ_ball : Q ⊆ Metric.ball 0 R) (hne : Q.Nonempty)
    (hΛ_symm : IsSymmetricStencil Λ) (hΛ_basis : ContainsCoordBasis Λ)
    {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hcoerc : ∀ ⦃ε : ℝ⦄ (hε : 0 < ε), ε ≤ 1 → ∀ v : ℤᵈ → ℝ, IsSupportedOnGrid Q ε v →
      c₂ * discreteH10NormSq Q Λ (Metric.isBounded_ball.subset hQ_ball) ε hε v ≤
        ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ (Metric.isBounded_ball.subset hQ_ball) hε,
          ∑ i : Λ, ∑ j : Λ, A₁ k i j * latticeDiffOp ε j.1 v k * latticeDiffOp ε i.1 v k)
    {lam₁ Lam₁ lam₂ Lam₂ : ℝ}
    (hell₁ : TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A₀) lam₁ Lam₁)
    (hell₂ : TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A₀') lam₂ Lam₂) :
    A₀ = A₀' :=
  DiscreteHConvergesOn.eq_of_const (isHomogenizedMatrix_iff.mp h₁)
    (isHomogenizedMatrix_iff.mp h₂) hR hQ_ball hne hΛ_symm hΛ_basis hc₂ hcoerc hell₁ hell₂

end DiscreteHConvergenceBridge

/-! ### 2. Ergodic Actions, Remark 5.10, and Theorem 5.11 -/
section ErgodicStationaryOperators

variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℤᵈ" => Fin d → ℤ

/-- Equivalence between `EllipticHomogenization.IsErgodicZdAction` and the $L^1$-invariance
characterization of ergodic $\mathbb{Z}^d$-actions. -/
theorem isErgodicZdAction_paper_def_iff {Ω : Type*} [MeasurableSpace Ω]
    {T : ℤᵈ → Ω → Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hact : IsZdAction T) (hmp : ∀ k, MeasurePreserving (T k) μ μ) :
    IsErgodicZdAction T μ ↔
      ∀ f : Ω → ℝ, Integrable f μ → (∀ k, (fun ω ↦ f (T k ω)) =ᵐ[μ] f) →
        ∃ K : ℝ, f =ᵐ[μ] fun _ ↦ K :=
  isErgodicZdAction_iff_ae_const_L1 hact hmp

/-- Stationary lattice operator `A^ε(ε k)(ω) := A_st (T k ω)` at scaled grid points `x = ε k`. -/
def stationaryOperator {Λ : Finset ℤᵈ} {Ω : Type*} (A_st : Ω → Matrix Λ Λ ℝ)
    (T : ℤᵈ → Ω → Ω) (ω : Ω) (k : ℤᵈ) : Matrix Λ Λ ℝ :=
  A_st (T k ω)

theorem stationaryOperator_def {Λ : Finset ℤᵈ} {Ω : Type*} (A_st : Ω → Matrix Λ Λ ℝ)
    (T : ℤᵈ → Ω → Ω) (ω : Ω) (k : ℤᵈ) :
    stationaryOperator A_st T ω k = A_st (T k ω) := by rfl

@[simp, grind =] theorem stationaryOperator_apply {Λ : Finset ℤᵈ} {Ω : Type*}
    (A_st : Ω → Matrix Λ Λ ℝ) (T : ℤᵈ → Ω → Ω) (ω : Ω) (k : ℤᵈ) (i j : Λ) :
    stationaryOperator A_st T ω k i j = A_st (T k ω) i j := by rfl

/-- Pointwise entry bounds and nearest-neighbor quadratic coercivity of `A_st` imply
`IsUniformlyEllipticDiscrete` for the stationary family at every realization. -/
theorem isUniformlyEllipticDiscrete_stationary_of_nearestNeighbor {Q : Set ℝᵈ}
    (hQ : Bornology.IsBounded Q) {Λ : Finset ℤᵈ} (hΛ_symm : IsSymmetricStencil Λ)
    (hΛ_basis : ContainsCoordBasis Λ) {Ω : Type*} (T : ℤᵈ → Ω → Ω)
    {A_st : Ω → Matrix Λ Λ ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA_bound : ∀ y (i j : Λ), |A_st y i j| ≤ c₁)
    (hA_coerc : ∀ y (η : Λ → ℝ),
      c₂ * ∑ r : Fin d,
        (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 + η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, A_st y i j * η j * η i) (ω : Ω) :
    IsUniformlyEllipticDiscrete Q hQ Λ (fun _ ↦ stationaryOperator A_st T ω) := by
  let M : ℝ := 1 + ∑ i : Λ, ((∑ r : Fin d, (i.1 r).natAbs : ℕ) : ℝ) ^ 2
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨c₁, hc₁, c₂ / M, div_pos hc₂ hM_pos, 1, one_pos, fun ε hε _ _ ↦ ⟨?_, ?_⟩⟩
  · exact fun k _ i j ↦ hA_bound (T k ω) i j
  · exact (discreteEnergy_coercive_of_nearestNeighbor hQ hΛ_symm hΛ_basis hε hc₂
      fun k η ↦ hA_coerc (T k ω) η).2

/-- Almost-sure entry bounds and nearest-neighbor quadratic coercivity under a measure-preserving
$\mathbb{Z}^d$-action imply `IsUniformlyEllipticDiscrete` for $\mu$-almost every realization
$\omega$. -/
theorem ae_isUniformlyEllipticDiscrete_stationary_of_nearestNeighbor {Q : Set ℝᵈ}
    (hQ : Bornology.IsBounded Q) {Λ : Finset ℤᵈ} (hΛ_symm : IsSymmetricStencil Λ)
    (hΛ_basis : ContainsCoordBasis Λ) {Ω : Type*} [MeasurableSpace Ω]
    {T : ℤᵈ → Ω → Ω} {μ : Measure Ω} (hmp : ∀ k, MeasurePreserving (T k) μ μ)
    {A_st : Ω → Matrix Λ Λ ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA_bound : ∀ᵐ y ∂μ, ∀ i j : Λ, |A_st y i j| ≤ c₁)
    (hA_coerc : ∀ᵐ y ∂μ, ∀ η : Λ → ℝ,
      c₂ * ∑ r : Fin d,
        (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 + η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, A_st y i j * η j * η i) :
    ∀ᵐ ω ∂μ, IsUniformlyEllipticDiscrete Q hQ Λ (fun _ ↦ stationaryOperator A_st T ω) := by
  have hbd_all : ∀ᵐ ω ∂μ, ∀ k i j, |A_st (T k ω) i j| ≤ c₁ :=
    ae_all_iff.mpr fun k ↦ (hmp k).quasiMeasurePreserving.ae hA_bound
  have hco_all : ∀ᵐ ω ∂μ, ∀ k (η : Λ → ℝ), c₂ * ∑ r : Fin d,
      (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 + η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, A_st (T k ω) i j * η j * η i :=
    ae_all_iff.mpr fun k ↦ (hmp k).quasiMeasurePreserving.ae hA_coerc
  filter_upwards [hbd_all, hco_all] with ω hbd hco
  let M : ℝ := 1 + ∑ i : Λ, ((∑ r : Fin d, (i.1 r).natAbs : ℕ) : ℝ) ^ 2
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨c₁, hc₁, c₂ / M, div_pos hc₂ hM_pos, 1, one_pos, fun ε hε _ _ ↦ ⟨?_, ?_⟩⟩
  · exact fun k _ i j ↦ hbd k i j
  · exact (discreteEnergy_coercive_of_nearestNeighbor hQ hΛ_symm hΛ_basis hε hc₂ hco).2

/-- **Erratum counterexample for unsquared norm coercivity**: for every
$d \ge 1$, every stencil containing a signed coordinate basis, every $c_2 > 0$, and *every* matrix
$A \in \mathbb{R}^{\Lambda \times \Lambda}$, the unsquared linear norm lower bound
$c_2 \|\sum \eta_i z_i\|_E \le \sum A_{ij}\eta_i\eta_j$ fails at small vectors
$\eta = t \delta_{e_0}$. -/
theorem not_coercive_linear_norm_rmkA [NeZero d] {Λ : Finset ℤᵈ}
    (hΛ_basis : ContainsCoordBasis Λ) (A : Matrix Λ Λ ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    ¬ ∀ η : Λ → ℝ,
      c₂ * ‖WithLp.toLp 2 fun r : Fin d ↦ ∑ i : Λ, η i * (i.1 r : ℝ)‖ ≤
        ∑ i : Λ, ∑ j : Λ, A i j * η i * η j := by
  intro h
  let idx0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let e0 : Λ := ⟨Pi.single idx0 1, (hΛ_basis idx0).1⟩
  let t : ℝ := c₂ / (|A e0 e0| + 1) / 2
  have ht_pos : 0 < t := by positivity
  let η : Λ → ℝ := fun i ↦ if i = e0 then t else 0
  have hineq := h η
  have hv : (WithLp.toLp 2 fun r : Fin d ↦ ∑ i : Λ, η i * (i.1 r : ℝ)) =
      EuclideanSpace.single idx0 t := by
    ext r; simp only [EuclideanSpace.single, PiLp.single_apply, η]
    rw [Finset.sum_eq_single e0]
    · by_cases hr : r = idx0
      · subst hr; simp [e0]
      · simp [e0, hr]
    · exact fun j _ hj ↦ by simp [hj]
    · exact fun he ↦ absurd (Finset.mem_univ e0) he
  have hnorm : ‖WithLp.toLp 2 fun r : Fin d ↦ ∑ i : Λ, η i * (i.1 r : ℝ)‖ = t := by
    rw [hv, EuclideanSpace.single, PiLp.norm_single, Real.norm_of_nonneg ht_pos.le]
  have hquad : ∑ i : Λ, ∑ j : Λ, A i j * η i * η j = A e0 e0 * t ^ 2 := by
    rw [Finset.sum_eq_single e0, Finset.sum_eq_single e0]
    · simp [η]; ring
    · exact fun j _ hj ↦ by simp [η, hj]
    · exact fun he ↦ absurd (Finset.mem_univ e0) he
    · exact fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [η, hi]
    · exact fun he ↦ absurd (Finset.mem_univ e0) he
  rw [hnorm, hquad] at hineq
  have hupper : A e0 e0 * t ^ 2 ≤ (|A e0 e0| + 1) * t ^ 2 :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) (sq_nonneg t)
  have hlt : (|A e0 e0| + 1) * t ^ 2 < c₂ * t := by
    rw [sq, ← mul_assoc, mul_lt_mul_iff_left₀ ht_pos]
    dsimp only [t]
    have hp : (0 : ℝ) < |A e0 e0| + 1 := by positivity
    calc (|A e0 e0| + 1) * (c₂ / (|A e0 e0| + 1) / 2) = c₂ / 2 := by field_simp [hp.ne']
      _ < c₂ := half_lt_self hc₂
  linarith

/-- **Stochastic difference homogenization (`\cite[Theorem 2.17]{piatremy01}`)**: under an ergodic
$\mathbb{Z}^d$-action $T$ and a measurable symmetric random conductivity $\mathcal{A}$ satisfying
a.s. entry bounds and nearest-neighbor quadratic coercivity, the stationary family $A^\varepsilon(x)
(\omega) = \mathcal{A}(T_{x/\varepsilon}\omega)$ discretely $H$-converges a.s. on any nonempty
bounded Lipschitz domain $Q \subseteq \mathbb{R}^d$ to a deterministic uniformly elliptic matrix
$A^0$. -/
theorem stochastic_poisson_homogenization [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {T : ℤᵈ → Ω → Ω} {μ : Measure Ω} (hErg : IsErgodicZdAction T μ)
    {Q : Set ℝᵈ} (hQ_ne : Q.Nonempty) (hQ_lip : IsBoundedLipschitzDomain Q)
    {Λ : Finset ℤᵈ} (hΛ_symm : IsSymmetricStencil Λ) (hΛ_basis : ContainsCoordBasis Λ)
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    (hA_symm : ∀ ω, (A_st ω).IsSymm) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (hA_coerc : ∀ᵐ ω ∂μ, ∀ η : Λ → ℝ,
      c₂ * ∑ r : Fin d,
        (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 + η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, A_st ω i j * η j * η i) :
    ∃ (A₀ : Matrix (Fin d) (Fin d) ℝ) (lam Lam : ℝ),
      A₀.IsSymm ∧ 0 < lam ∧ lam ≤ Lam ∧
        TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A₀) lam Lam ∧
        ∀ᵐ ω ∂μ, IsHomogenizedMatrix Q hQ_lip.isOpen Λ (stationaryOperator A_st T ω) A₀ :=
  piatnitski_remy_stochastic_difference_homogenization hErg hQ_ne hQ_lip hΛ_symm hΛ_basis hA_meas
    hA_symm hc₁ hc₂ hA_bound (hA_coerc.mono fun _ h ↦ isNearestNeighborCoercive_iff.mpr h)

end ErgodicStationaryOperators

/-! ### 3. Bernoulli-{\delta, 1} Field, Proposition 5.12, and Harmonic-Mean Weights -/
section BernoulliAndHarmonicMean

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Z2" => Fin 2 → ℤ
local notation "Λ₂" => nearestNeighborStencil 2

/-- Configuration space `ℤ² → Bool` encoding the Bernoulli-$\{\delta, 1\}$ cell states. -/
abbrev EnvConfig2D : Type := Z2 → Bool

/-- Single-site Bernoulli law giving `true` weight `r` and `false` weight `1 - r`. -/
def bernoulliEnvLaw (r : ℝ) : Measure Bool :=
  ENNReal.ofReal r • Measure.dirac true + ENNReal.ofReal (1 - r) • Measure.dirac false

theorem bernoulliEnvLaw_def (r : ℝ) :
    bernoulliEnvLaw r =
      ENNReal.ofReal r • Measure.dirac true + ENNReal.ofReal (1 - r) • Measure.dirac false := by
  rfl

/-- `bernoulliEnvLaw r` is a probability measure whenever `0 ≤ r ≤ 1`. -/
lemma isProbabilityMeasure_bernoulliEnvLaw {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsProbabilityMeasure (bernoulliEnvLaw r) := by
  refine ⟨?_⟩
  simp only [bernoulliEnvLaw_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one, ← ENNReal.ofReal_add hr0 (sub_nonneg.mpr hr1),
    add_sub_cancel, ENNReal.ofReal_one]

/-- Product probability measure on `EnvConfig2D` with independent `bernoulliEnvLaw r` sites. -/
def bernoulliFieldMeasure (r : ℝ) : Measure EnvConfig2D :=
  Measure.infinitePi fun _ ↦ bernoulliEnvLaw r

theorem bernoulliFieldMeasure_def (r : ℝ) :
    bernoulliFieldMeasure r = Measure.infinitePi fun _ ↦ bernoulliEnvLaw r := by rfl

lemma isProbabilityMeasure_bernoulliFieldMeasure {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsProbabilityMeasure (bernoulliFieldMeasure r) := by
  have : IsProbabilityMeasure (bernoulliEnvLaw r) := isProbabilityMeasure_bernoulliEnvLaw hr0 hr1
  rw [bernoulliFieldMeasure_def]
  infer_instance

/-- Spatial Bernoulli random field $\kappa_r(x)$ constant on each unit cell `gridCell 1 j`. -/
def kappaRandomVar (δ : ℝ) (ω : EnvConfig2D) (x : E2) : ℝ :=
  if ω (meshIndex 1 x) then δ else 1

theorem kappaRandomVar_def (δ : ℝ) (ω : EnvConfig2D) (x : E2) :
    kappaRandomVar δ ω x = if ω (meshIndex 1 x) then δ else 1 := by rfl

theorem kappaRandomVar_eq_on_gridCell (δ : ℝ) (ω : EnvConfig2D) {j : Z2} {x : E2}
    (hx : x ∈ gridCell 1 j) : kappaRandomVar δ ω x = if ω j then δ else 1 := by
  rw [kappaRandomVar_def, (mem_gridCell_iff_meshIndex_eq one_pos x j).mp hx]

@[simp] theorem bernoulliFieldMeasure_eval_true {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (j : Z2) :
    bernoulliFieldMeasure r {ω : EnvConfig2D | ω j = true} = ENNReal.ofReal r := by
  have : IsProbabilityMeasure (bernoulliEnvLaw r) := isProbabilityMeasure_bernoulliEnvLaw hr0 hr1
  have hmap := Measure.infinitePi_map_eval (μ := fun _ : Z2 ↦ bernoulliEnvLaw r) j
  have hm : bernoulliFieldMeasure r {ω : EnvConfig2D | ω j = true} =
      ((bernoulliFieldMeasure r).map (fun ω : EnvConfig2D ↦ ω j)) {true} := by
    rw [Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton true)]
    rfl
  rw [hm, bernoulliFieldMeasure_def, hmap, bernoulliEnvLaw_def]
  simp [Measure.dirac_apply' _ (measurableSet_singleton true)]

@[simp] theorem bernoulliFieldMeasure_eval_false {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (j : Z2) :
    bernoulliFieldMeasure r {ω : EnvConfig2D | ω j = false} = ENNReal.ofReal (1 - r) := by
  have : IsProbabilityMeasure (bernoulliEnvLaw r) := isProbabilityMeasure_bernoulliEnvLaw hr0 hr1
  have hmap := Measure.infinitePi_map_eval (μ := fun _ : Z2 ↦ bernoulliEnvLaw r) j
  have hm : bernoulliFieldMeasure r {ω : EnvConfig2D | ω j = false} =
      ((bernoulliFieldMeasure r).map (fun ω : EnvConfig2D ↦ ω j)) {false} := by
    rw [Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton false)]
    rfl
  rw [hm, bernoulliFieldMeasure_def, hmap, bernoulliEnvLaw_def]
  simp [Measure.dirac_apply' _ (measurableSet_singleton false)]

/-- The spatial lattice shift on `EnvConfig2D` is an ergodic $\mathbb{Z}^2$-action under
`bernoulliFieldMeasure r`. -/
theorem isErgodicZdAction_bernoulliField {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsErgodicZdAction (fun k (ω : EnvConfig2D) ↦ latticeShift k ω) (bernoulliFieldMeasure r) := by
  have : IsProbabilityMeasure (bernoulliEnvLaw r) := isProbabilityMeasure_bernoulliEnvLaw hr0 hr1
  exact isErgodicZdAction_infinitePi (d := 2) (bernoulliEnvLaw r)

/-- Every a.e. `latticeShift`-invariant $L^1$ observable on `bernoulliFieldMeasure r` is a.s.
constant. -/
theorem ae_const_of_latticeShift_invariant_bernoulli {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {f : EnvConfig2D → ℝ} (hf : Integrable f (bernoulliFieldMeasure r))
    (hinv : ∀ k : Z2, (fun ω ↦ f (latticeShift k ω)) =ᵐ[bernoulliFieldMeasure r] f) :
    ∃ K : ℝ, f =ᵐ[bernoulliFieldMeasure r] fun _ ↦ K := by
  have : IsProbabilityMeasure (bernoulliFieldMeasure r) :=
    isProbabilityMeasure_bernoulliFieldMeasure hr0 hr1
  obtain ⟨_, hact, hmp, _⟩ := isErgodicZdAction_iff.mp (isErgodicZdAction_bernoulliField hr0 hr1)
  exact (isErgodicZdAction_iff_ae_const_L1 hact hmp).mp
    (isErgodicZdAction_bernoulliField hr0 hr1) f hf hinv

/-- **Repaired isotropic homogenization (`\cite[\S2]{koz87}`)**: stationary reversible elliptic
random walks on a `rot90Z`-invariant stencil with a measure-preserving $90^\circ$-rotational
symmetry on `(Ω, T, μ)` discretely $H$-converge a.s. on `Metric.ball 0 R` to a positive isotropic
matrix `a₀ • 1`. -/
theorem isotropic_walk_homogenization_of_rot90_equivariant {Ω : Type*} [MeasurableSpace Ω]
    {T : Z2 → Ω → Ω} {μ : Measure Ω} (hErg : IsErgodicZdAction T μ) {R : ℝ} (hR : 0 < R)
    {Λ : Finset Z2} (hΛ_symm : IsSymmetricStencil Λ) (hΛ_basis : ContainsCoordBasis Λ)
    (hΛ_rot : ∀ z ∈ Λ, rot90Z z ∈ Λ) {p : Ω → Λ → ℝ}
    (hp_meas : ∀ i : Λ, Measurable fun ω ↦ p ω i) {δ : ℝ}
    (hp_walk : ∀ᵐ ω ∂μ, IsReversibleEllipticWalk Λ hΛ_basis δ (fun k ↦ p (T k ω)))
    {τ : Ω → Ω} (hτ_mp : MeasurePreserving τ μ μ) (hτ_act : ∀ k ω, τ (T k ω) = T (rot90Z k) (τ ω))
    (hτ_p : ∀ ω (i : Λ), p (τ ω) ⟨rot90Z i.1, hΛ_rot i.1 i.2⟩ = p ω i) :
    ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ᵐ ω ∂μ, IsHomogenizedMatrix (Metric.ball (0 : E2) R) Metric.isOpen_ball Λ
        (fun k ↦ randomWalkMatrix Λ (fun m ↦ p (T m ω)) k)
        (a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  classical
  obtain ⟨hμ_prob, hact, _, _⟩ := isErgodicZdAction_iff.mp hErg
  obtain ⟨hT_meas, hT_zero, _⟩ := isZdAction_iff.mp hact
  obtain ⟨ω₀, hω₀⟩ := hp_walk.exists
  have hδ : 0 < δ := (isReversibleEllipticWalk_iff.mp hω₀).2.1.1
  let A_st : Ω → Matrix Λ Λ ℝ := fun ω ↦ randomWalkMatrix Λ (fun m ↦ p (T m ω)) 0
  have hA_eq : ∀ ω k, randomWalkMatrix Λ (fun m ↦ p (T m ω)) k = A_st (T k ω) := by
    intro ω k; ext i j
    simp only [A_st, randomWalkMatrix_apply, hT_zero]
  have hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j := fun i j ↦ by
    by_cases h : i = j ∧ i.1 ≠ 0
    · obtain ⟨hij, hi0⟩ := h
      subst hij
      have heq : (fun ω ↦ A_st ω i i) = fun ω ↦ (1 / 2 : ℝ) * p ω i := by
        ext ω; simp [A_st, randomWalkMatrix_apply, hi0, hT_zero]
      rw [heq]; exact measurable_const.mul (hp_meas i)
    · have h0 : (fun ω ↦ A_st ω i j) = fun _ ↦ 0 := by
        ext ω; simp [A_st, randomWalkMatrix_apply, h]
      rw [h0]; exact measurable_const
  have hA_symm : ∀ ω, (A_st ω).IsSymm := fun ω ↦ by
    ext i j; simp only [A_st, Matrix.transpose_apply, randomWalkMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ 1 / 2 := by
    filter_upwards [hp_walk] with ω hω i j
    have hw := isReversibleEllipticWalk_iff.mp hω
    simp only [A_st, randomWalkMatrix_apply, hT_zero]
    split_ifs
    · have h0 : 0 ≤ p ω i := by simpa [hT_zero] using hw.1.1 0 i
      have h1 : p ω i ≤ 1 := by
        simpa [hT_zero] using
          (Finset.single_le_sum (fun l _ ↦ hw.1.1 0 l) (Finset.mem_univ i)).trans_eq (hw.1.2 0)
      rw [abs_of_nonneg (mul_nonneg (by norm_num) h0)]; linarith
    · norm_num
  have hA_coerc : ∀ᵐ ω ∂μ, ∀ η : Λ → ℝ, (δ / 2) * ∑ r : Fin 2,
      (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 + η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, A_st ω i j * η j * η i := by
    filter_upwards [hp_walk] with ω hω η
    have hw := isReversibleEllipticWalk_iff.mp hω
    have hdiag (i : Λ) : (∑ j : Λ, A_st ω i j * η j * η i) =
        (if i.1 ≠ 0 then (1 / 2 : ℝ) * p (T 0 ω) i else 0) * (η i) ^ 2 := by
      rw [Finset.sum_eq_single i]
      · by_cases hi0 : i.1 = 0 <;> simp [A_st, randomWalkMatrix_apply, hi0, sq]; ring
      · exact fun _ _ hji ↦ by simp [A_st, randomWalkMatrix_apply, hji.symm]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    simp_rw [hdiag]
    let emb : (Fin 2 ⊕ Fin 2) ↪ Λ :=
      ⟨Sum.elim (fun r ↦ ⟨Pi.single r 1, (hΛ_basis r).1⟩)
        (fun r ↦ ⟨Pi.single r (-1), (hΛ_basis r).2⟩), by
        rintro (r | r) (s | s) h <;> dsimp only [Sum.elim_inl, Sum.elim_inr] at h
        · congr; by_contra hrs
          simpa [Pi.single_eq_of_ne hrs] using congr_fun (congr_arg Subtype.val h) r
        · exfalso; have hc := congr_fun (congr_arg Subtype.val h) r
          by_cases hrs : r = s <;> [subst hrs; skip] <;> simp_all
        · exfalso; have hc := congr_fun (congr_arg Subtype.val h) r
          by_cases hrs : r = s <;> [subst hrs; skip] <;> simp_all
        · congr; by_contra hrs
          simpa [Pi.single_eq_of_ne hrs] using congr_fun (congr_arg Subtype.val h) r⟩
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i : Λ ↦ (if i.1 ≠ 0 then (1 / 2 : ℝ) * p (T 0 ω) i else 0) * (η i) ^ 2)
      (Finset.subset_univ (Finset.univ.map emb)) fun i _ _ ↦ mul_nonneg
        (by split_ifs <;> [exact mul_nonneg (by norm_num) (hw.1.1 0 i); norm_num]) (sq_nonneg _)
    rw [Finset.sum_map, Fintype.sum_sum_type] at hsub
    refine le_trans ?_ hsub
    rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hemb_inl (r : Fin 2) : emb (Sum.inl r) = ⟨Pi.single r 1, (hΛ_basis r).1⟩ := rfl
    have hemb_inr (r : Fin 2) : emb (Sum.inr r) = ⟨Pi.single r (-1), (hΛ_basis r).2⟩ := rfl
    refine add_le_add (Finset.sum_le_sum fun r _ ↦ ?_) (Finset.sum_le_sum fun r _ ↦ ?_)
    · have hne : (Pi.single r (1 : ℤ) : Z2) ≠ 0 := fun h ↦ by simpa using congr_fun h r
      rw [hemb_inl r]; dsimp only; split_ifs
      exact mul_le_mul_of_nonneg_right (by linarith [(hw.2.1.2 0 r).1]) (sq_nonneg _)
    · have hne : (Pi.single r (-1 : ℤ) : Z2) ≠ 0 := fun h ↦ by simpa using congr_fun h r
      rw [hemb_inr r]; dsimp only; split_ifs
      exact mul_le_mul_of_nonneg_right (by linarith [(hw.2.1.2 0 r).2]) (sq_nonneg _)
  have hτ_A : ∀ ω (i j : Λ),
      A_st (τ ω) ⟨rot90Z i.1, hΛ_rot i.1 i.2⟩ ⟨rot90Z j.1, hΛ_rot j.1 j.2⟩ = A_st ω i j := by
    intro ω i j
    have heq_sub : (⟨rot90Z i.1, hΛ_rot i.1 i.2⟩ : Λ) = ⟨rot90Z j.1, hΛ_rot j.1 j.2⟩ ↔ i = j :=
      ⟨fun h ↦ Subtype.ext (rot90Z.injective (congr_arg Subtype.val h)),
       fun h ↦ Subtype.ext (congr_arg (fun x : Λ ↦ rot90Z x.1) h)⟩
    have hne0 : rot90Z i.1 ≠ 0 ↔ i.1 ≠ 0 :=
      ⟨fun h h0 ↦ h (by rw [h0, map_zero]), fun h h0 ↦ h (rot90Z.injective (by simpa using h0))⟩
    dsimp only [A_st]
    rw [randomWalkMatrix_apply, randomWalkMatrix_apply]
    simp only [hT_zero, heq_sub, hne0]
    split_ifs with h1
    · rcases h1 with ⟨hij, -⟩; subst hij; rw [hτ_p ω i]
    · rfl
  obtain ⟨a₀, ha₀, hae⟩ := isotropic_homogenization_of_rot90_equivariant hErg hR hΛ_symm hΛ_basis
    hΛ_rot hA_meas hA_symm (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ) hA_bound hA_coerc hτ_mp
    hτ_act hτ_A
  refine ⟨a₀, ha₀, hae.mono fun ω hω ↦ ?_⟩
  simpa [hA_eq ω] using hω

/-- Five-point planar stencil `Λ₂ ∪ {0}` for the Piatnitski--Remy harmonic-mean model. -/
def nnZeroStencil2D : Finset Z2 := Λ₂ ∪ {0}

theorem nnZeroStencil2D_def : nnZeroStencil2D = Λ₂ ∪ {0} := by rfl

theorem isSymmetricStencil_nnZeroStencil2D : IsSymmetricStencil nnZeroStencil2D := fun z hz ↦
  (Finset.mem_union.mp hz).elim
    (fun h ↦ Finset.mem_union_left _ (isSymmetricStencil_nearestNeighborStencil 2 z h))
    (fun h ↦ Finset.mem_union_right _ (by simp only [Finset.mem_singleton] at h ⊢; simp [h]))

theorem containsCoordBasis_nnZeroStencil2D : ContainsCoordBasis nnZeroStencil2D := fun r ↦
  ⟨Finset.mem_union_left _ (containsCoordBasis_nearestNeighborStencil 2 r).1,
   Finset.mem_union_left _ (containsCoordBasis_nearestNeighborStencil 2 r).2⟩

theorem rot90Z_mem_nnZeroStencil2D {z : Z2} (hz : z ∈ nnZeroStencil2D) :
    rot90Z z ∈ nnZeroStencil2D := by
  rcases Finset.mem_union.mp hz with h | h
  · refine Finset.mem_union_left _ (mem_nearestNeighborStencil.mpr ?_)
    rcases mem_nearestNeighborStencil.mp h with ⟨r, hr | hr⟩ <;> fin_cases r
    · exact ⟨1, Or.inl (by ext s; fin_cases s <;> simp [rot90Z_apply, hr])⟩
    · exact ⟨0, Or.inr (by ext s; fin_cases s <;> simp [rot90Z_apply, hr])⟩
    · exact ⟨1, Or.inr (by ext s; fin_cases s <;> simp [rot90Z_apply, hr])⟩
    · exact ⟨0, Or.inl (by ext s; fin_cases s <;> simp [rot90Z_apply, hr])⟩
  · simp only [Finset.mem_singleton] at h
    exact Finset.mem_union_right _ (by simp [h])

/-- Harmonic-mean bond transition weight `2 κ(k) κ(k + z) / (4 (κ(k) + κ(k + z)))`. -/
def prBondWeight (δ : ℝ) (ω : EnvConfig2D) (k z : Z2) : ℝ :=
  2 * (if ω k then δ else 1) * (if ω (k + z) then δ else 1) /
    (4 * ((if ω k then δ else 1) + (if ω (k + z) then δ else 1)))

theorem prBondWeight_def (δ : ℝ) (ω : EnvConfig2D) (k z : Z2) :
    prBondWeight δ ω k z = 2 * (if ω k then δ else 1) * (if ω (k + z) then δ else 1) /
      (4 * ((if ω k then δ else 1) + (if ω (k + z) then δ else 1))) := by rfl

/-- Piatnitski--Remy harmonic-mean random walk weights (`prBondWeight` for nonzero steps, residual
weight `1 - ∑_{j ≠ 0} p_j` at the origin). -/
def piatnitskiRemyWeights (δ : ℝ) (Λ : Finset Z2) (ω : EnvConfig2D) (k : Z2) (i : Λ) : ℝ :=
  if i.1 ≠ 0 then prBondWeight δ ω k i.1
  else 1 - ∑ j : Λ, if j.1 ≠ 0 then prBondWeight δ ω k j.1 else 0

theorem piatnitskiRemyWeights_def (δ : ℝ) (Λ : Finset Z2) (ω : EnvConfig2D) (k : Z2) (i : Λ) :
    piatnitskiRemyWeights δ Λ ω k i =
      if i.1 ≠ 0 then prBondWeight δ ω k i.1
      else 1 - ∑ j : Λ, if j.1 ≠ 0 then prBondWeight δ ω k j.1 else 0 := by rfl

private lemma prBondWeight_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ω : EnvConfig2D)
    (k z : Z2) : δ / 4 ≤ prBondWeight δ ω k z ∧ prBondWeight δ ω k z ≤ 1 / 4 := by
  rw [prBondWeight_def]
  have hbd (a b : ℝ) (ha0 : δ ≤ a) (ha1 : a ≤ 1) (hb0 : δ ≤ b) (hb1 : b ≤ 1) :
      δ / 4 ≤ 2 * a * b / (4 * (a + b)) ∧ 2 * a * b / (4 * (a + b)) ≤ 1 / 4 := by
    have ha_pos : 0 < a := hδ0.trans_le ha0
    have hb_pos : 0 < b := hδ0.trans_le hb0
    have hd_pos : 0 < 4 * (a + b) := by positivity
    constructor
    · rw [div_le_div_iff₀ (by norm_num) hd_pos]; nlinarith
    · rw [div_le_div_iff₀ hd_pos (by norm_num)]; nlinarith
  cases ω k <;> cases ω (k + z)
  · exact hbd 1 1 hδ1 le_rfl hδ1 le_rfl
  · exact hbd 1 δ hδ1 le_rfl le_rfl hδ1
  · exact hbd δ 1 le_rfl hδ1 hδ1 le_rfl
  · exact hbd δ δ le_rfl hδ1 le_rfl hδ1

private lemma prBondWeight_reversible (δ : ℝ) (ω : EnvConfig2D) (k z : Z2) :
    prBondWeight δ ω k z = prBondWeight δ ω (k + z) (-z) := by
  simp only [prBondWeight_def, add_neg_cancel_right]
  ring

private lemma nnZeroStencil2D_filter_ne_zero :
    (Finset.univ.filter fun i : nnZeroStencil2D ↦ i.1 ≠ 0).card = 4 := by
  have heq : Λ₂ = {Pi.single 0 1, Pi.single 0 (-1), Pi.single 1 1, Pi.single 1 (-1)} := by
    ext z; simp only [mem_nearestNeighborStencil, Fin.exists_fin_two, Finset.mem_insert,
      Finset.mem_singleton]; tauto
  have hΛ_card : (Λ₂).card = 4 := by
    rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · intro h; rw [Finset.mem_singleton] at h; simpa using congr_fun h 1
    · intro h; rcases Finset.mem_insert.mp h with h | h <;>
        [skip; rw [Finset.mem_singleton] at h] <;> simpa using congr_fun h 0
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h <;> simpa using congr_fun h 0
  have h0_not : (0 : Z2) ∉ Λ₂ := fun h ↦ by
    rcases mem_nearestNeighborStencil.mp h with ⟨r, hr | hr⟩ <;> simpa using congr_fun hr r
  let emb : Λ₂ ↪ {i : nnZeroStencil2D // i.1 ≠ 0} :=
    ⟨fun i ↦ ⟨⟨i.1, Finset.mem_union_left _ i.2⟩, fun h0 ↦ h0_not (h0 ▸ i.2)⟩,
      fun a b h ↦ Subtype.ext (congr_arg (fun x ↦ x.1.1) h)⟩
  have hbij : Finset.univ.map emb = Finset.univ := by
    ext ⟨⟨z, hz⟩, hz0⟩; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    have hzΛ : z ∈ Λ₂ := (Finset.mem_union.mp hz).resolve_right (by simpa using hz0)
    exact ⟨⟨z, hzΛ⟩, rfl⟩
  have hcard_eq : (Finset.univ.filter fun i : nnZeroStencil2D ↦ i.1 ≠ 0).card =
      (Finset.univ : Finset {i : nnZeroStencil2D // i.1 ≠ 0}).card := by
    rw [Finset.card_univ, Fintype.card_subtype]
  rw [hcard_eq, ← hbij, Finset.card_map, Finset.card_univ, Fintype.card_coe, hΛ_card]

/-- On `nnZeroStencil2D` with `0 < δ ≤ 1`, `piatnitskiRemyWeights` satisfies all three
reversible elliptic walk hypotheses (`IsReversibleEllipticWalk` with coercivity `δ / 4`). -/
theorem isReversibleEllipticWalk_piatnitskiRemyWeights {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ω : EnvConfig2D) :
    IsReversibleEllipticWalk nnZeroStencil2D containsCoordBasis_nnZeroStencil2D (δ / 4)
      (piatnitskiRemyWeights δ nnZeroStencil2D ω) := by
  have h0_mem : (0 : Z2) ∈ nnZeroStencil2D := Finset.mem_union_right _ (Finset.mem_singleton_self 0)
  let z0 : nnZeroStencil2D := ⟨0, h0_mem⟩
  refine isReversibleEllipticWalk_iff.mpr ⟨⟨fun k i ↦ ?_, fun k ↦ ?_⟩,
    ⟨div_pos hδ0 (by norm_num), fun k r ↦ ?_⟩, fun k i hi ↦ ?_⟩
  · rw [piatnitskiRemyWeights_def]; split_ifs with hi0
    · exact (div_pos hδ0 (by norm_num)).le.trans (prBondWeight_bounds hδ0 hδ1 ω k i.1).1
    · have hsum_le : (∑ j : nnZeroStencil2D, if j.1 ≠ 0 then prBondWeight δ ω k j.1 else 0) ≤
          4 * (1 / 4 : ℝ) := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_le_sum fun j _ ↦ (prBondWeight_bounds hδ0 hδ1 ω k j.1).2).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul, nnZeroStencil2D_filter_ne_zero]; push_cast; rfl
      linarith
  · have hsplit := Finset.add_sum_erase Finset.univ
      (fun i : nnZeroStencil2D ↦ piatnitskiRemyWeights δ nnZeroStencil2D ω k i) (Finset.mem_univ z0)
    have hz0_eq : piatnitskiRemyWeights δ nnZeroStencil2D ω k z0 =
        1 - ∑ j : nnZeroStencil2D, if j.1 ≠ 0 then prBondWeight δ ω k j.1 else 0 := by
      simp [piatnitskiRemyWeights_def, z0]
    have herase_eq : (∑ j ∈ Finset.univ.erase z0,
        piatnitskiRemyWeights δ nnZeroStencil2D ω k j) =
        ∑ j : nnZeroStencil2D, if j.1 ≠ 0 then prBondWeight δ ω k j.1 else 0 := by
      have h0_val : (if z0.1 ≠ 0 then prBondWeight δ ω k z0.1 else 0) = 0 := by simp [z0]
      rw [← Finset.add_sum_erase Finset.univ
        (fun j : nnZeroStencil2D ↦ if j.1 ≠ 0 then prBondWeight δ ω k j.1 else 0)
        (Finset.mem_univ z0), h0_val, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
      simp [piatnitskiRemyWeights_def, hj0]
    linarith [hsplit, hz0_eq, herase_eq]
  · constructor
    · have hne : (Pi.single r (1 : ℤ) : Z2) ≠ 0 := fun h ↦ by simpa using congr_fun h r
      rw [piatnitskiRemyWeights_def]; split_ifs with h0
      · exact (prBondWeight_bounds hδ0 hδ1 ω k _).1
      · exact absurd hne h0
    · have hne : (Pi.single r (-1 : ℤ) : Z2) ≠ 0 := fun h ↦ by simpa using congr_fun h r
      rw [piatnitskiRemyWeights_def]; split_ifs with h0
      · exact (prBondWeight_bounds hδ0 hδ1 ω k _).1
      · exact absurd hne h0
  · by_cases hi0 : i.1 = 0
    · have hk0 : k + i.1 = k := by simp [hi0]
      have hsub : (⟨-i.1, hi⟩ : nnZeroStencil2D) = i := Subtype.ext (by simp [hi0])
      rw [hk0, hsub]
    · have hni0 : (-i.1 : Z2) ≠ 0 := neg_ne_zero.mpr hi0
      have h1 : piatnitskiRemyWeights δ nnZeroStencil2D ω k i = prBondWeight δ ω k i.1 := by
        rw [piatnitskiRemyWeights_def]; split_ifs with h
        · rfl
        · exact absurd hi0 h
      have h2 : piatnitskiRemyWeights δ nnZeroStencil2D ω (k + i.1) ⟨-i.1, hi⟩ =
          prBondWeight δ ω (k + i.1) (-i.1) := by
        rw [piatnitskiRemyWeights_def]; split_ifs with h
        · rfl
        · exact absurd hni0 h
      rw [h1, h2]
      exact prBondWeight_reversible δ ω k i.1

/-- Ninety-degree environment rotation on `EnvConfig2D`: `(rot90Env ω)(m) = ω(rot90Z⁻¹ m)`. -/
def rot90Env (ω : EnvConfig2D) : EnvConfig2D :=
  fun m ↦ ω (rot90Z.symm m)

theorem rot90Env_def (ω : EnvConfig2D) : rot90Env ω = fun m ↦ ω (rot90Z.symm m) := by rfl

@[simp] theorem rot90Env_apply (ω : EnvConfig2D) (m : Z2) :
    rot90Env ω m = ω (rot90Z.symm m) := by rfl

/-- `rot90Env` preserves `bernoulliFieldMeasure r` via `Measure.infinitePi_map_piCongrLeft`. -/
lemma measurePreserving_rot90Env {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    MeasurePreserving rot90Env (bernoulliFieldMeasure r) (bernoulliFieldMeasure r) := by
  have : IsProbabilityMeasure (bernoulliEnvLaw r) := isProbabilityMeasure_bernoulliEnvLaw hr0 hr1
  let e := MeasurableEquiv.piCongrLeft (fun _ : Z2 ↦ Bool) rot90Z.toEquiv
  have he_eq : (e : EnvConfig2D → EnvConfig2D) = rot90Env := by
    ext ω m
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, rot90Env_apply,
      eq_rec_constant]
    rfl
  rw [← he_eq, bernoulliFieldMeasure_def]
  exact ⟨e.measurable,
    Measure.infinitePi_map_piCongrLeft (fun _ : Z2 ↦ bernoulliEnvLaw r) rot90Z.toEquiv⟩

/-- **Isotropic stochastic homogenization of the Piatnitski--Remy harmonic-mean walk**: for
`0 < δ ≤ 1`, `0 < r < 1`, and any radius `R > 0`, the stationary reversible harmonic-mean random
walk on `nnZeroStencil2D` discretely $H$-converges almost surely under `bernoulliFieldMeasure r` on
`Metric.ball 0 R` to a positive isotropic matrix `a₀ • 1`. -/
theorem piatnitskiRemy_isotropic_homogenization {δ r R : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hR : 0 < R) :
    ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ᵐ ω ∂(bernoulliFieldMeasure r),
        IsHomogenizedMatrix (Metric.ball (0 : E2) R) Metric.isOpen_ball nnZeroStencil2D
          (fun k ↦ randomWalkMatrix nnZeroStencil2D (piatnitskiRemyWeights δ nnZeroStencil2D ω) k)
          (a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let μ := bernoulliFieldMeasure r
  let T : Z2 → EnvConfig2D → EnvConfig2D := fun k ω ↦ latticeShift k ω
  let p : EnvConfig2D → nnZeroStencil2D → ℝ :=
    fun ω i ↦ piatnitskiRemyWeights δ nnZeroStencil2D ω 0 i
  have hErg : IsErgodicZdAction T μ := isErgodicZdAction_bernoulliField hr0.le hr1.le
  have hp_meas : ∀ i : nnZeroStencil2D, Measurable fun ω ↦ p ω i := by
    have hbond (z : Z2) : Measurable fun ω : EnvConfig2D ↦ prBondWeight δ ω 0 z := by
      have hk0 : Measurable fun ω : EnvConfig2D ↦ if ω 0 then δ else 1 :=
        Measurable.ite (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
          measurable_const measurable_const
      have hkz : Measurable fun ω : EnvConfig2D ↦ if ω z then δ else 1 :=
        Measurable.ite (measurableSet_eq_fun (measurable_pi_apply z) measurable_const)
          measurable_const measurable_const
      simp_rw [prBondWeight_def, zero_add]
      exact ((measurable_const.mul hk0).mul hkz).div (measurable_const.mul (hk0.add hkz))
    intro i; dsimp only [p]; rw [funext fun ω ↦ piatnitskiRemyWeights_def δ nnZeroStencil2D ω 0 i]
    by_cases hi0 : i.1 ≠ 0
    · simpa [hi0] using hbond i.1
    · simp only [hi0, ↓reduceIte]
      refine measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
      by_cases hj0 : j.1 ≠ 0
      · simpa [hj0] using hbond j.1
      · simp [hj0]
  have hp_shift : ∀ (ω : EnvConfig2D) (k : Z2) (i : nnZeroStencil2D),
      p (T k ω) i = piatnitskiRemyWeights δ nnZeroStencil2D ω k i := fun ω k i ↦ by
    dsimp only [p, T]
    simp only [piatnitskiRemyWeights_def, prBondWeight_def, latticeShift_apply, zero_add,
      add_comm k]
  have hp_walk : ∀ᵐ ω ∂μ, IsReversibleEllipticWalk nnZeroStencil2D
      containsCoordBasis_nnZeroStencil2D (δ / 4) (fun k ↦ p (T k ω)) :=
    ae_of_all μ fun ω ↦ by
      simpa only [funext fun k ↦ funext fun i ↦ hp_shift ω k i] using
        isReversibleEllipticWalk_piatnitskiRemyWeights hδ0 hδ1 ω
  have hτ_mp : MeasurePreserving rot90Env μ μ := measurePreserving_rot90Env hr0.le hr1.le
  have hτ_act : ∀ k ω, rot90Env (T k ω) = T (rot90Z k) (rot90Env ω) := fun k ω ↦ by
    ext m; dsimp only [T]
    rw [rot90Env_apply, latticeShift_apply, latticeShift_apply, rot90Env_apply]
    congr 1; ext s; fin_cases s
    · change rot90Z.symm m 0 + k 0 = rot90Z.symm (m + rot90Z k) 0
      rw [rot90Z_symm_apply, rot90Z_symm_apply, rot90Z_apply]
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · change rot90Z.symm m 1 + k 1 = rot90Z.symm (m + rot90Z k) 1
      rw [rot90Z_symm_apply, rot90Z_symm_apply, rot90Z_apply]
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  have hτ_p : ∀ ω (i : nnZeroStencil2D),
      p (rot90Env ω) ⟨rot90Z i.1, rot90Z_mem_nnZeroStencil2D i.2⟩ = p ω i := by
    intro ω i
    have hne0 : ∀ z : Z2, rot90Z z ≠ 0 ↔ z ≠ 0 := fun z ↦
      ⟨fun h h0 ↦ h (by rw [h0, map_zero]), fun h h0 ↦ h (rot90Z.injective (by simpa using h0))⟩
    have hbond_rot (z : Z2) : prBondWeight δ (rot90Env ω) 0 (rot90Z z) = prBondWeight δ ω 0 z := by
      simp only [prBondWeight_def, zero_add, rot90Env_apply, map_zero, rot90Z.symm_apply_apply]
    dsimp only [p]; rw [piatnitskiRemyWeights_def, piatnitskiRemyWeights_def]; dsimp only
    by_cases hi0 : i.1 ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hne0 i.1).mpr hi0)),
        ite_eq_left_of_eq_true _ _ (eq_true hi0), hbond_rot]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt (hne0 i.1).mp hi0)),
        ite_eq_right_of_eq_false _ _ (eq_false hi0)]
      congr 1
      let σ : nnZeroStencil2D ≃ nnZeroStencil2D :=
        ⟨fun j ↦ ⟨rot90Z j.1, rot90Z_mem_nnZeroStencil2D j.2⟩,
         fun j ↦ ⟨rot90Z.symm j.1, by
           have h4 : rot90Z (rot90Z (rot90Z (rot90Z j.1))) = j.1 := by
             ext s; match s with
             | 0 => simp [rot90Z_apply]
             | 1 => simp [rot90Z_apply]
           have hm3 := rot90Z_mem_nnZeroStencil2D (rot90Z_mem_nnZeroStencil2D
             (rot90Z_mem_nnZeroStencil2D j.2))
           have hinv : rot90Z.symm j.1 = rot90Z (rot90Z (rot90Z j.1)) :=
             rot90Z.injective (by rw [rot90Z.apply_symm_apply, h4])
           rwa [hinv]⟩,
         fun j ↦ Subtype.ext (rot90Z.symm_apply_apply j.1),
         fun j ↦ Subtype.ext (rot90Z.apply_symm_apply j.1)⟩
      refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      by_cases hj0 : j.1 ≠ 0
      · have hσ : (σ j).1 ≠ 0 := (hne0 j.1).mpr hj0
        rw [ite_eq_left_of_eq_true _ _ (eq_true hσ), ite_eq_left_of_eq_true _ _ (eq_true hj0)]
        exact hbond_rot j.1
      · have hσ : ¬ (σ j).1 ≠ 0 := mt (hne0 j.1).mp hj0
        rw [ite_eq_right_of_eq_false _ _ (eq_false hσ),
          ite_eq_right_of_eq_false _ _ (eq_false hj0)]
  obtain ⟨a₀, ha₀, hae⟩ := isotropic_walk_homogenization_of_rot90_equivariant hErg hR
    isSymmetricStencil_nnZeroStencil2D containsCoordBasis_nnZeroStencil2D
    (fun z hz ↦ rot90Z_mem_nnZeroStencil2D hz) hp_meas hp_walk hτ_mp hτ_act hτ_p
  refine ⟨a₀, ha₀, hae.mono fun ω hω ↦ ?_⟩
  simpa only [funext fun k ↦ funext fun i ↦ hp_shift ω k i] using hω

/-- **Erratum sharpness for harmonic-mean weights ($\delta > 1$)**: when $\delta > 1$, the
constant realization $\omega \equiv \mathrm{true}$ yields $p_0(0) = 1 - \delta < 0$, violating
nonnegativity of random-walk transition probabilities. -/
theorem not_nonneg_piatnitskiRemyWeights_of_gt_one {δ : ℝ} (hδ : 1 < δ) :
    piatnitskiRemyWeights δ nnZeroStencil2D (fun _ ↦ true) 0
      ⟨0, by
        rw [nnZeroStencil2D_def]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self 0)⟩ < 0 := by
  simp only [piatnitskiRemyWeights_def, ne_eq, not_true_eq_false, ↓reduceIte]
  have hterm : ∀ j : nnZeroStencil2D,
      (if j.1 ≠ 0 then prBondWeight δ (fun _ ↦ true) 0 j.1 else 0) =
      if j.1 ≠ 0 then δ / 4 else 0 := fun j ↦ by
    split_ifs with hj
    · simp only [prBondWeight_def, ↓reduceIte]
      have hδ0 : 0 < δ := zero_lt_one.trans hδ
      field_simp [hδ0.ne']; ring
    · rfl
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nnZeroStencil2D_filter_ne_zero]
  norm_num; linarith

/-- **Erratum sharpness for harmonic-mean weights (six-point stencil)**: even at $\delta = 1$,
enlarging $\Lambda$ to the six-point stencil `mooreDiagStencil2D ∪ {0}` yields
$p_0(0) = -1/2 < 0$. -/
theorem not_nonneg_piatnitskiRemyWeights_moore6 :
    let Λ₆ := mooreDiagStencil2D ∪ {0}
    piatnitskiRemyWeights 1 Λ₆ (fun _ ↦ true) 0
      ⟨0, Finset.mem_union_right _ (Finset.mem_singleton_self 0)⟩ = -(1 / 2 : ℝ) := by
  intro Λ₆
  simp only [piatnitskiRemyWeights_def, ne_eq, not_true_eq_false, ↓reduceIte]
  have hterm : ∀ j : Λ₆,
      (if j.1 ≠ 0 then prBondWeight 1 (fun _ ↦ true) 0 j.1 else 0) =
      if j.1 ≠ 0 then (1 / 4 : ℝ) else 0 := fun j ↦ by
    split_ifs with hj
    · simp [prBondWeight_def]; norm_num
    · rfl
  have hcard6 : (Finset.univ.filter fun j : Λ₆ ↦ j.1 ≠ 0).card = 6 := by
    let p0 : Z2 := Pi.single 0 1
    let p1 : Z2 := Pi.single 0 (-1)
    let p2 : Z2 := Pi.single 1 1
    let p3 : Z2 := Pi.single 1 (-1)
    let p4 : Z2 := ![(1 : ℤ), 1]
    let p5 : Z2 := ![(-1 : ℤ), -1]
    let s : Finset Z2 := {p0, p1, p2, p3, p4, p5}
    have hs_eq : (Λ₆.erase 0) = s := by
      ext z; simp only [Λ₆, mooreDiagStencil2D_def, Finset.mem_erase, Finset.mem_union,
        Finset.mem_singleton, mem_nearestNeighborStencil, Fin.exists_fin_two, Finset.mem_insert,
        s, p0, p1, p2, p3, p4, p5]
      constructor
      · rintro ⟨hz0, ((⟨h | h⟩ | ⟨h | h⟩) | h | h) | rfl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact absurd rfl hz0
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨fun h ↦ by simpa [p0] using congr_fun h 0, Or.inl (Or.inl (Or.inl (Or.inl rfl)))⟩
        · exact ⟨fun h ↦ by simpa [p1] using congr_fun h 0, Or.inl (Or.inl (Or.inl (Or.inr rfl)))⟩
        · exact ⟨fun h ↦ by simpa [p2] using congr_fun h 1, Or.inl (Or.inl (Or.inr (Or.inl rfl)))⟩
        · exact ⟨fun h ↦ by simpa [p3] using congr_fun h 1, Or.inl (Or.inl (Or.inr (Or.inr rfl)))⟩
        · exact ⟨fun h ↦ by simpa [p4] using congr_fun h 0, Or.inl (Or.inr (Or.inl rfl))⟩
        · exact ⟨fun h ↦ by simpa [p5] using congr_fun h 0, Or.inl (Or.inr (Or.inr rfl))⟩
    have hs_card : s.card = 6 := by
      dsimp only [s]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · intro h; simp only [Finset.mem_singleton, p4, p5] at h; simpa using congr_fun h 0
      · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, p3, p4, p5] at h
        rcases h with h | h <;> simpa using congr_fun h 0
      · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, p2, p3, p4, p5] at h
        rcases h with h | h | h
        · simpa using congr_fun h 1
        · simpa using congr_fun h 0
        · simpa using congr_fun h 0
      · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, p1, p2, p3, p4, p5] at h
        rcases h with h | h | h | h
        · simpa using congr_fun h 0
        · simpa using congr_fun h 0
        · simpa using congr_fun h 0
        · simpa using congr_fun h 1
      · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, p0, p1, p2, p3, p4, p5] at h
        rcases h with h | h | h | h | h
        · simpa using congr_fun h 0
        · simpa using congr_fun h 0
        · simpa using congr_fun h 0
        · simpa using congr_fun h 1
        · simpa using congr_fun h 0
    have hbij : (Finset.univ.filter fun j : Λ₆ ↦ j.1 ≠ 0).card = (Λ₆.erase 0).card := by
      have hj6 : ∀ j : Λ₆, j.1 ∈ Λ₆ := fun j ↦ j.2
      refine Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp hj).2, hj6 j⟩) (fun a b _ _ h ↦ Subtype.ext h) fun z hz ↦ ?_
      rcases Finset.mem_erase.mp hz with ⟨hz0, hz6⟩
      exact ⟨⟨z, hz6⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0⟩, rfl⟩
    rw [hbij, hs_eq, hs_card]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, hcard6]
  norm_num

end BernoulliAndHarmonicMean

end Papers.arxiv_2206_06895
end
