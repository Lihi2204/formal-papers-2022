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
public import Papers.arxiv_2206_06895.WeakSolutions

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.FinCases
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Anisotropic Two-Dimensional Reversible Random Walk Counterexample

Explicit constant anisotropic nearest-neighbor random walk on $\mathbb{Z}^2$ (`anisoWalkWeights2D`
with horizontal jump weights $3/8$ and vertical jump weights $1/8$) demonstrating under standard
Lean axioms that Proposition 5.12 (`\cite[\S2]{koz87}`) of Sarti, Galeotti, and Citti
(`arXiv:2206.06895v2`, lines 994--1002) fails without ninety-degree rotational symmetry.

## Main declarations & source correspondence (`M155595.tex`, lines 994--1002)
* `anisoWalkWeights2D`, `isReversibleEllipticWalk_anisoWalkWeights2D`: constant anisotropic random
  walk satisfying all three conditions of Proposition 5.3 and measurable trivial
  dependence on $\kappa_r$.
* `effectiveContinuumMatrix_anisoWalkWeights2D`: continuum effective matrix equals
  $\mathrm{diag}(3/8, 1/8)$.
* `not_isHomogenizedMatrix_isotropic_anisotropicWalk`: refutation proving that no scalar multiple
  $a_0 I_2$ can be the discrete $H$-limit of `randomWalkMatrix Λ₂ anisoWalkWeights2D` on
  $B(0, 1) \subseteq \mathbb{R}^2$.
-/

public section
noncomputable section
namespace Papers.arxiv_2206_06895

open EllipticHomogenization Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Z2" => Fin 2 → ℤ
local notation "Λ₂" => nearestNeighborStencil 2

/-- Constant anisotropic nearest-neighbor random walk on $\mathbb{Z}^2$ with horizontal jump
probabilities $p(\pm e_0) = 3/8$ and vertical jump probabilities $p(\pm e_1) = 1/8$. -/
def anisoWalkWeights2D (_k : Z2) (i : Λ₂) : ℝ :=
  if i.1 0 ≠ 0 then 3 / 8 else 1 / 8

theorem anisoWalkWeights2D_def (k : Z2) (i : Λ₂) :
    anisoWalkWeights2D k i = if i.1 0 ≠ 0 then 3 / 8 else 1 / 8 := by rfl

@[simp] theorem anisoWalkWeights2D_apply (k : Z2) (i : Λ₂) :
    anisoWalkWeights2D k i = if i.1 0 ≠ 0 then 3 / 8 else 1 / 8 := by rfl

private lemma mem_Λ₂_cases (i : Λ₂) :
    i.1 = Pi.single 0 1 ∨ i.1 = Pi.single 0 (-1) ∨
      i.1 = Pi.single 1 1 ∨ i.1 = Pi.single 1 (-1) := by
  rcases mem_nearestNeighborStencil.mp i.2 with ⟨r, hr | hr⟩ <;> fin_cases r
  · exact Or.inl hr
  · exact Or.inr (Or.inr (Or.inl hr))
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr (Or.inr hr))

private lemma Λ₂_univ_eq :
    (Finset.univ : Finset Λ₂) =
      {⟨Pi.single 0 1, (containsCoordBasis_nearestNeighborStencil 2 0).1⟩,
       ⟨Pi.single 0 (-1), (containsCoordBasis_nearestNeighborStencil 2 0).2⟩,
       ⟨Pi.single 1 1, (containsCoordBasis_nearestNeighborStencil 2 1).1⟩,
       ⟨Pi.single 1 (-1), (containsCoordBasis_nearestNeighborStencil 2 1).2⟩} := by
  ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
    Subtype.ext_iff]
  exact mem_Λ₂_cases i

/-- `anisoWalkWeights2D` satisfies all three reversible elliptic walk conditions.
-/
theorem isReversibleEllipticWalk_anisoWalkWeights2D :
    IsReversibleEllipticWalk Λ₂ (containsCoordBasis_nearestNeighborStencil 2) (1 / 8)
      anisoWalkWeights2D := by
  refine ⟨⟨fun _ _ ↦ by rw [anisoWalkWeights2D_apply]; split_ifs <;> norm_num, fun k ↦ ?_⟩,
    ⟨by norm_num, fun _ r ↦ ?_⟩, fun _ i _ ↦ ?_⟩
  · have hsum : (∑ i : Λ₂, anisoWalkWeights2D k i) =
        ∑ i ∈ ({⟨Pi.single 0 1, (containsCoordBasis_nearestNeighborStencil 2 0).1⟩,
          ⟨Pi.single 0 (-1), (containsCoordBasis_nearestNeighborStencil 2 0).2⟩,
          ⟨Pi.single 1 1, (containsCoordBasis_nearestNeighborStencil 2 1).1⟩,
          ⟨Pi.single 1 (-1), (containsCoordBasis_nearestNeighborStencil 2 1).2⟩} : Finset Λ₂),
          anisoWalkWeights2D k i := by rw [← Λ₂_univ_eq]
    rw [hsum]
    have d01 : (⟨Pi.single 0 1, (containsCoordBasis_nearestNeighborStencil 2 0).1⟩ : Λ₂) ∉
        ({⟨Pi.single 0 (-1), (containsCoordBasis_nearestNeighborStencil 2 0).2⟩,
          ⟨Pi.single 1 1, (containsCoordBasis_nearestNeighborStencil 2 1).1⟩,
          ⟨Pi.single 1 (-1), (containsCoordBasis_nearestNeighborStencil 2 1).2⟩} : Finset Λ₂) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at h
      rcases h with h | h | h <;> simpa using congr_fun h 0
    have d02 : (⟨Pi.single 0 (-1), (containsCoordBasis_nearestNeighborStencil 2 0).2⟩ : Λ₂) ∉
        ({⟨Pi.single 1 1, (containsCoordBasis_nearestNeighborStencil 2 1).1⟩,
          ⟨Pi.single 1 (-1), (containsCoordBasis_nearestNeighborStencil 2 1).2⟩} : Finset Λ₂) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at h
      rcases h with h | h <;> simpa using congr_fun h 0
    have d03 : (⟨Pi.single 1 1, (containsCoordBasis_nearestNeighborStencil 2 1).1⟩ : Λ₂) ∉
        ({⟨Pi.single 1 (-1), (containsCoordBasis_nearestNeighborStencil 2 1).2⟩} : Finset Λ₂) := by
      intro h; simp only [Finset.mem_singleton, Subtype.ext_iff] at h
      simpa using congr_fun h 1
    rw [Finset.sum_insert d01, Finset.sum_insert d02, Finset.sum_insert d03, Finset.sum_singleton]
    simp only [anisoWalkWeights2D_apply]
    norm_num
  · fin_cases r <;> simp; norm_num
  · simp

/-- Continuum effective matrix of `randomWalkMatrix Λ₂ anisoWalkWeights2D` is `diag(3/8, 1/8)`. -/
theorem effectiveContinuumMatrix_anisoWalkWeights2D (x : E2) :
    effectiveContinuumMatrix Λ₂ (fun _ ↦ randomWalkMatrix Λ₂ anisoWalkWeights2D 0) x =
      Matrix.diagonal ![3 / 8, 1 / 8] := by
  ext r s
  rw [effectiveContinuumMatrix_apply]
  have hdiag (i : Λ₂) :
      (∑ j : Λ₂, (i.1 r : ℝ) * randomWalkMatrix Λ₂ anisoWalkWeights2D 0 i j * (j.1 s : ℝ)) =
      (i.1 r : ℝ) * ((1 / 2 : ℝ) * anisoWalkWeights2D 0 i) * (i.1 s : ℝ) := by
    rw [Finset.sum_eq_single i]
    · have hi0 : i.1 ≠ 0 := by
        rcases mem_Λ₂_cases i with h | h | h | h <;> intro h0 <;> rw [h0] at h <;>
          [have := congr_fun h 0; have := congr_fun h 0; have := congr_fun h 1;
            have := congr_fun h 1] <;> norm_num at this
      simp [randomWalkMatrix_apply, hi0]
    · exact fun j _ hji ↦ by simp [randomWalkMatrix_apply, hji.symm]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  simp_rw [hdiag, Λ₂_univ_eq]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · fin_cases r <;> fin_cases s <;> simp <;> norm_num
  · intro h; simp only [Finset.mem_singleton, Subtype.ext_iff] at h
    simpa using congr_fun h 1
  · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at h
    rcases h with h | h <;> simpa using congr_fun h 0
  · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at h
    rcases h with h | h | h <;> simpa using congr_fun h 0

private lemma tendsto_meshExtend_gridPoint_ball1 {ψ : E2 → ℝ} (hψ_cont : Continuous ψ)
    (hψ_cs : HasCompactSupport ψ) :
    Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (fun k ↦ ψ (gridPoint ε k)) x - ψ x) 2
      (volume.restrict (Metric.ball (0 : E2) 1))) (𝓝[>] 0) (𝓝 0) := by
  let Q : Set E2 := Metric.ball 0 1
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have huc : UniformContinuous ψ := hψ_cs.uniformContinuous_of_continuous hψ_cont
  rw [ENNReal.tendsto_nhds_zero]; intro η hη
  let V : ℝ≥0∞ := volume.restrict Q Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹
  have hV_fin : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  let η₁ : ℝ := (min (η / 2) 1).toReal / (V.toReal + 1)
  have hη₁_pos : 0 < η₁ := div_pos (ENNReal.toReal_pos
    (lt_min (ENNReal.half_pos hη.ne') zero_lt_one).ne'
    ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne) (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc η₁ hη₁_pos
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ_pos (by positivity : (0 : ℝ) < Real.sqrt 2 + 1))]
    with ε ⟨hε_pos, hε_lt⟩
  have hdist : ∀ x : E2, dist (gridPoint ε (meshIndex ε x)) x ≤ Real.sqrt 2 * ε := fun x ↦ by
    have hcell := (mem_gridCell_iff_meshIndex_eq hε_pos x _).mpr rfl
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
      mul_pow, Real.sq_sqrt (by norm_num)]
    refine (Finset.sum_le_sum (g := fun _ ↦ ε ^ 2) fun r _ ↦ ?_).trans_eq (by
      simp [Finset.sum_const, nsmul_eq_mul])
    rcases (mem_gridCell.mp hcell) r with ⟨h1, h2⟩
    simp only [PiLp.sub_apply, gridPoint_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [h1, h2]
  have hpt : ∀ x, ‖meshExtend ε (fun k ↦ ψ (gridPoint ε k)) x - ψ x‖ ≤ η₁ := fun x ↦ by
    rw [meshExtend_def, Real.norm_eq_abs, ← Real.dist_eq]
    refine (hδ ((hdist x).trans_lt ?_)).le
    calc Real.sqrt 2 * ε < (Real.sqrt 2 + 1) * (δ / (Real.sqrt 2 + 1)) := by
          nlinarith [Real.sqrt_nonneg 2]
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hle := eLpNorm_le_of_ae_bound (p := 2)
    ((measurable_meshExtend ε _).aestronglyMeasurable.sub hψ_cont.aestronglyMeasurable)
    (Eventually.of_forall hpt) (μ := volume.restrict Q)
  have hprod : V * ENNReal.ofReal η₁ ≤ min (η / 2) 1 := by
    rw [mul_comm, ← ENNReal.ofReal_toReal hV_fin, ← ENNReal.ofReal_mul hη₁_pos.le]
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq
      (ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne)
    dsimp only [η₁]; rw [div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by positivity) ENNReal.toReal_nonneg
      (by nlinarith [ENNReal.toReal_nonneg (a := min (η / 2) 1), ENNReal.toReal_nonneg (a := V)])
  exact hle.trans (hprod.trans ((min_le_left _ _).trans ENNReal.half_le_self))

private lemma contDiff_top_planarLaplacian {u : E2 → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (planarLaplacian u) := by
  rw [show planarLaplacian u =
      fun x ↦ partialX1 (partialX1 u) x + partialX2 (partialX2 u) x by rfl]
  exact (contDiff_top_dirDeriv (horizVec1 0) (contDiff_top_dirDeriv (horizVec1 0) hu)).add
    (contDiff_top_dirDeriv (horizVec2 0) (contDiff_top_dirDeriv (horizVec2 0) hu))

private lemma isWeakSolutionDirichlet_scalar_ofTestFunction (a₀ : ℝ)
    (φ : 𝓓((⟨Metric.ball (0 : E2) 1, Metric.isOpen_ball⟩ : Opens E2), ℝ)) :
    let Q : Set E2 := Metric.ball 0 1
    let ΩQ : Opens E2 := ⟨Q, Metric.isOpen_ball⟩
    let ψ_fun : E2 → ℝ := fun x ↦ -a₀ * planarLaplacian φ x
    ∃ hψ_lp : MemLp ψ_fun 2 (volume.restrict Q),
      Continuous ψ_fun ∧ HasCompactSupport ψ_fun ∧
      TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        (hψ_lp.toLp ψ_fun)
        ⟨W1p.ofTestFunctionₗ volume ΩQ 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ := by
  intro Q ΩQ ψ_fun
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) (φ : E2 → ℝ) := φ.contDiff
  let dφ : Fin 2 → E2 → ℝ := fun s x ↦ fderiv ℝ (φ : E2 → ℝ) x (EuclideanSpace.single s 1)
  have hdφ_smooth : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (dφ s) := fun s ↦
    (hφ_smooth.fderiv_right (by simp)).clm_apply contDiff_const
  have hdφ_cs : ∀ s, HasCompactSupport (dφ s) := fun s ↦
    HasCompactSupport.intro φ.hasCompactSupport.isCompact fun x hx ↦ by
      simp [dφ, (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq]
  have hψ_cont : Continuous ψ_fun :=
    continuous_const.mul (contDiff_top_planarLaplacian hφ_smooth).continuous
  have hψ_cs : HasCompactSupport ψ_fun := by
    have hlap_cs : HasCompactSupport (planarLaplacian (φ : E2 → ℝ)) :=
      HasCompactSupport.intro φ.hasCompactSupport.isCompact fun x hx ↦ by
        have hd0 : ∀ w : E2, dirDeriv w (φ : E2 → ℝ) =ᶠ[𝓝 x] 0 := fun w ↦
          Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hx) fun y hy ↦ by
            have hy0 : (φ : E2 → ℝ) =ᶠ[𝓝 y] 0 :=
              Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hy) fun z hz ↦
                image_eq_zero_of_notMem_tsupport hz
            simp [dirDeriv_def, hy0.fderiv_eq]
        rw [planarLaplacian_def, partialX1_def, partialX2_def, dirDeriv1_def, dirDeriv2_def]
        simp [dirDeriv_def, (hd0 _).fderiv_eq]
    exact hlap_cs.mul_left
  have hψ_lp : MemLp ψ_fun 2 (volume.restrict Q) :=
    (hψ_cont.memLp_of_hasCompactSupport hψ_cs).restrict Q
  have hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
      (a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ((0 : E2 → E2) x) ((0 : E2 → ℝ) x)) ⊤
      (volume.restrict ΩQ) := by
    refine TauCeti.PDE.memLp_energyIntegrand_of_bounds (Lam := 2 * |a₀|) (beta := 0) (gamma := 0)
      (by positivity) aestronglyMeasurable_const aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ _ η ξ ↦ ?_) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hcs := abs_real_inner_le_norm η ξ
    have hinn : ⟪η, ξ⟫_ℝ = η.ofLp ⬝ᵥ ξ.ofLp := by
      rw [PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
    rw [hinn] at hcs
    calc |a₀ * (η.ofLp ⬝ᵥ ξ.ofLp)| = |a₀| * |η.ofLp ⬝ᵥ ξ.ofLp| := abs_mul a₀ _
      _ ≤ |a₀| * (‖η‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg a₀)
      _ ≤ 2 * |a₀| * ‖η‖ * ‖ξ‖ := by
        nlinarith [mul_nonneg (norm_nonneg η) (norm_nonneg ξ), abs_nonneg a₀]
  refine ⟨hψ_lp, hψ_cont, hψ_cs, ?_⟩
  let u₁ : W1p0 volume ΩQ 2 :=
    ⟨W1p.ofTestFunctionₗ volume ΩQ 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  rw [TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction hcoeff]
  intro θ
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  let dθ : Fin 2 → E2 → ℝ := fun r x ↦ fderiv ℝ (θ : E2 → ℝ) x (EuclideanSpace.single r 1)
  have hdθ_cont : ∀ r, Continuous (dθ r) := fun r ↦
    (θ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hae : ∀ᵐ x ∂volume.restrict Q, TauCeti.PDE.matrixBilinearForm
      (a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (W1p.gradient (W1p.ofTestFunctionₗ volume ΩQ 2 θ) x)
      (W1p.gradient (u₁ : W1p volume ΩQ 2) x) =
      ∑ r : Fin 2, a₀ * (dφ r x * dθ r x) := by
    filter_upwards [(gradientTestFunctionLp_apply_ae (mu := volume) (Omega := ΩQ) 2 φ),
      (gradientTestFunctionLp_apply_ae (mu := volume) (Omega := ΩQ) 2 θ)] with x hxφ hxθ
    rw [show W1p.gradient (u₁ : W1p volume ΩQ 2) = gradientTestFunctionLp 2 φ from
      W1p.gradient_ofTestFunctionₗ φ, W1p.gradient_ofTestFunctionₗ θ, hxφ, hxθ]
    simp only [TauCeti.PDE.matrixBilinearForm_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hg1 : (gradient (φ : E2 → ℝ) x).ofLp r = dφ r x := by
      have h := EuclideanSpace.inner_single_right (𝕜 := ℝ) r 1 (gradient (φ : E2 → ℝ) x)
      rw [conj_trivial, one_mul, inner_gradient_left] at h; exact h.symm
    have hg2 : (gradient (θ : E2 → ℝ) x).ofLp r = dθ r x := by
      have h := EuclideanSpace.inner_single_right (𝕜 := ℝ) r 1 (gradient (θ : E2 → ℝ) x)
      rw [conj_trivial, one_mul, inner_gradient_left] at h; exact h.symm
    change (gradient (θ : E2 → ℝ) x).ofLp r * ((a₀ • (gradient (φ : E2 → ℝ) x).ofLp) r) = _
    rw [Pi.smul_apply, smul_eq_mul, hg1, hg2]; ring
  have hint_pair : ∀ r, Integrable (fun x ↦ dφ r x * dθ r x) volume := fun r ↦
    ((hdφ_smooth r).continuous.mul (hdθ_cont r)).integrable_of_hasCompactSupport
      (hdφ_cs r).mul_right
  have hint_dd : ∀ r, Integrable (fun x ↦ fderiv ℝ (dφ r) x (EuclideanSpace.single r 1) * θ x)
      volume := fun r ↦
    ((((hdφ_smooth r).continuous_fderiv (by simp)).clm_apply
      continuous_const).mul θ.continuous).integrable_of_hasCompactSupport
      θ.hasCompactSupport.mul_left
  have hibp : ∀ r, ∫ x, dφ r x * dθ r x =
      -∫ x, fderiv ℝ (dφ r) x (EuclideanSpace.single r 1) * θ x := fun r ↦
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hint_dd r) (hint_pair r)
      (((hdφ_smooth r).continuous.mul θ.continuous).integrable_of_hasCompactSupport
        (hdφ_cs r).mul_right)
      (fun x _ ↦ ((hdφ_smooth r).differentiable (by simp)).differentiableAt)
      (fun x _ ↦ (θ.contDiff.differentiable (by simp)).differentiableAt)
  have hlap_eq : ∀ x, planarLaplacian (φ : E2 → ℝ) x =
      ∑ r : Fin 2, fderiv ℝ (dφ r) x (EuclideanSpace.single r 1) := fun x ↦ by
    have h_dd (w : E2) : dirDeriv w (φ : E2 → ℝ) = fun y ↦ fderiv ℝ (φ : E2 → ℝ) y w :=
      funext fun _ ↦ dirDeriv_def _ _ _
    rw [planarLaplacian_def, partialX1_def, partialX2_def, dirDeriv1_def, dirDeriv2_def,
      Fin.sum_univ_two, dirDeriv_def, dirDeriv_def, h_dd, h_dd,
      horizVec1_zero_eq_single, horizVec2_zero_eq_single]
  change ∫ x in Q, _ = ∫ x in Q, hψ_lp.toLp ψ_fun x * θ x
  rw [integral_congr_ae hae,
    integral_finsetSum Finset.univ fun r _ ↦ (hint_pair r).integrableOn.const_mul a₀]
  calc ∑ r : Fin 2, ∫ x in Q, a₀ * (dφ r x * dθ r x)
      = ∑ r : Fin 2, a₀ * ∫ x, dφ r x * dθ r x := Finset.sum_congr rfl fun r _ ↦ by
        rw [integral_const_mul, ← integral_indicator Metric.isOpen_ball.measurableSet]
        congr 2; ext x; by_cases hx : x ∈ Q
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          simp [dθ, (notMem_tsupport_iff_eventuallyEq.mp
            fun hc ↦ hx (θ.tsupport_subset hc)).fderiv_eq]
    _ = ∫ x, ψ_fun x * θ x := by
        simp_rw [hibp, mul_neg, Finset.sum_neg_distrib]
        have hsum : ∫ x, ψ_fun x * θ x =
            -∑ r : Fin 2, a₀ * ∫ x, fderiv ℝ (dφ r) x (EuclideanSpace.single r 1) * θ x := by
          have hfn : (fun x ↦ ψ_fun x * θ x) =
              fun x ↦ -(∑ r : Fin 2,
                a₀ * (fderiv ℝ (dφ r) x (EuclideanSpace.single r 1) * θ x)) := by
            ext x
            simp only [ψ_fun, hlap_eq, neg_mul, Finset.sum_mul, Finset.mul_sum,
              Finset.sum_neg_distrib]
            congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
          rw [hfn, integral_neg,
            integral_finsetSum Finset.univ fun r _ ↦ (hint_dd r).const_mul a₀]
          exact congrArg Neg.neg (Finset.sum_congr rfl fun r _ ↦ integral_const_mul a₀ _)
        exact hsum.symm
    _ = ∫ x in Q, ψ_fun x * θ x := by
        rw [← integral_indicator Metric.isOpen_ball.measurableSet]
        congr 1; ext x; by_cases hx : x ∈ Q
        · rw [Set.indicator_of_mem hx]
        · have h0 : (θ : E2 → ℝ) x = 0 := θ.zero_on_compl hx
          rw [h0, mul_zero, Set.indicator_of_notMem hx]
    _ = ∫ x in Q, hψ_lp.toLp ψ_fun x * θ x :=
        integral_congr_ae (hψ_lp.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma tendsto_meshExtend_shift_neg_single {M : ℝ} (hM : 0 ≤ M) (r : Fin 2)
    {w_fam : ℝ → Z2 → ℝ}
    (hw_bd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      eLpNorm (meshExtend ε (w_fam ε)) 2 volume ≤ ENNReal.ofReal M)
    {g : E2 → ℝ} (hg : MemLp g 2 (volume.restrict (Metric.ball (0 : E2) 1))) :
    Tendsto (fun ε ↦
      (∫ x in Metric.ball (0 : E2) 1,
        meshExtend ε (fun k ↦ w_fam ε (k - Pi.single r 1)) x * g x) -
      (∫ x in Metric.ball (0 : E2) 1, meshExtend ε (w_fam ε) x * g x)) (𝓝[>] 0) (𝓝 0) := by
  let Q : Set E2 := Metric.ball 0 1
  let b : E2 := EuclideanSpace.single r 1
  let g_ext : E2 → ℝ := Q.indicator g
  have hg_ext : MemLp g_ext 2 volume :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet).mpr hg
  have htrans_norm : Tendsto (fun ε : ℝ ↦ (eLpNorm
      (fun y ↦ g_ext (y + ε • b) - g_ext y) 2 volume).toReal * M) (𝓝[>] 0) (𝓝 0) := by
    have he : Tendsto (fun ε : ℝ ↦ ε • b) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ ε • b) := continuous_id.smul continuous_const
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have htr := (hg_ext.tendsto_eLpNorm_comp_add_sub one_le_two ENNReal.ofNat_ne_top).comp he
    simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htr).mul_const M
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htrans_norm
  filter_upwards [self_mem_nhdsWithin, hw_bd] with ε (hε : 0 < ε) hw_le
  have hm : ∀ x : E2, meshIndex ε (x - ε • b) = meshIndex ε x - Pi.single r 1 := fun x ↦ by
    ext s; simp only [meshIndex_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b,
      Pi.sub_apply]
    by_cases hs : s = r
    · subst hs
      have h1 : (EuclideanSpace.single s (1 : ℝ) : E2) s = 1 := by simp [EuclideanSpace.single]
      rw [h1, mul_one, Pi.single_eq_same, show (x s - ε) / ε + 1 / 2 =
        (x s / ε + 1 / 2) + ((-1 : ℤ) : ℝ) by field_simp [hε.ne']; ring, Int.floor_add_intCast]
      ring
    · have h0 : (EuclideanSpace.single r (1 : ℝ) : E2) s = 0 := by
        simp [EuclideanSpace.single, hs]
      rw [h0, mul_zero, sub_zero, Pi.single_eq_of_ne hs, sub_zero]
  have hsh : ∀ x : E2, meshExtend ε (fun k ↦ w_fam ε (k - Pi.single r 1)) x =
      meshExtend ε (w_fam ε) (x - ε • b) := fun x ↦ by simp [meshExtend_def, hm x]
  have hmem_w : MemLp (meshExtend ε (w_fam ε)) 2 volume :=
    hw_le.trans_lt ENNReal.ofReal_lt_top
  have hg_shift : MemLp (fun y ↦ g_ext (y + ε • b)) 2 volume :=
    hg_ext.comp_measurePreserving (measurePreserving_add_right volume (ε • b))
  have hg_diff : MemLp (fun y ↦ g_ext (y + ε • b) - g_ext y) 2 volume := hg_shift.sub hg_ext
  have hi1 : ∫ x in Q, meshExtend ε (w_fam ε) (x - ε • b) * g x =
      ∫ y, meshExtend ε (w_fam ε) y * g_ext (y + ε • b) := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_sub_right_eq_self (fun y ↦ meshExtend ε (w_fam ε) y * g_ext (y + ε • b)) (ε • b)]
    congr 1; ext x; rw [sub_add_cancel]
    by_cases hx : x ∈ Q
    · simp only [g_ext]; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · simp only [g_ext]; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have hi2 : ∫ x in Q, meshExtend ε (w_fam ε) x * g x =
      ∫ y, meshExtend ε (w_fam ε) y * g_ext y := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    congr 1; ext x; by_cases hx : x ∈ Q
    · simp only [g_ext]; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · simp only [g_ext]; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have hw_norm : ‖hmem_w.toLp (meshExtend ε (w_fam ε))‖ ≤ M := by
    rw [Lp.norm_toLp _ hmem_w]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw_le).trans_eq (ENNReal.toReal_ofReal hM)
  simp_rw [hsh]
  rw [sub_zero, Real.norm_eq_abs]
  dsimp only [Q] at hi1 hi2
  have h_int1 : Integrable (fun y ↦ meshExtend ε (w_fam ε) y * g_ext (y + ε • b)) volume :=
    hmem_w.integrable_mul hg_shift
  have h_int2 : Integrable (fun y ↦ meshExtend ε (w_fam ε) y * g_ext y) volume :=
    hmem_w.integrable_mul hg_ext
  rw [hi1, hi2, ← integral_sub h_int1 h_int2]
  have hsub_eq : ∫ y, meshExtend ε (w_fam ε) y * g_ext (y + ε • b) -
      meshExtend ε (w_fam ε) y * g_ext y =
      ⟪hmem_w.toLp (meshExtend ε (w_fam ε)), hg_diff.toLp _⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((hmem_w.coeFn_toLp.and hg_diff.coeFn_toLp).mono fun y ⟨hy1, hy2⟩ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hy1, hy2]; ring)
  rw [hsub_eq]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [Lp.norm_toLp _ hg_diff]
  exact (mul_le_mul_of_nonneg_right hw_norm ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)

private lemma discreteGridFinset_ball1_volume_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ε ^ 2 * (discreteGridFinset (Metric.ball (0 : E2) 1) Metric.isBounded_ball hε).card ≤ 25 := by
  let N : ℤ := ⌊1 / ε⌋ + 1
  have hN_nn : 0 ≤ N := add_nonneg (Int.floor_nonneg.mpr (by positivity)) zero_le_one
  let emb : Z2 ↪ ℤ × ℤ := ⟨fun k ↦ (k 0, k 1), fun a b h ↦ by
    ext r; fin_cases r; · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h⟩
  have hsub : (discreteGridFinset (Metric.ball (0 : E2) 1) Metric.isBounded_ball hε).map emb ⊆
      Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N := by
    intro p hp; rcases Finset.mem_map.mp hp with ⟨k, hk, rfl⟩
    have hball := (mem_discreteGrid.mp (mem_discreteGridFinset.mp hk))
    rw [Metric.mem_ball, dist_zero_right] at hball
    have hcoord (r : Fin 2) : k r ∈ Finset.Icc (-N) N := by
      have hkr : ε * |(k r : ℝ)| < 1 := by
        have hk_le := PiLp.norm_apply_le (gridPoint ε k) r
        rw [gridPoint_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hε] at hk_le
        exact hk_le.trans_lt hball
      have hdiv : |(k r : ℝ)| < (N : ℝ) := by
        have hl := (lt_div_iff₀' hε).mpr hkr
        refine hl.trans_le ((Int.lt_floor_add_one (1 / ε)).le.trans_eq ?_)
        dsimp only [N]; push_cast; rfl
      have hdivZ : |k r| < N := by
        rw [← Int.cast_abs] at hdiv
        exact_mod_cast hdiv
      rw [abs_lt] at hdivZ
      exact Finset.mem_Icc.mpr ⟨hdivZ.1.le, hdivZ.2.le⟩
    exact Finset.mem_product.mpr ⟨hcoord 0, hcoord 1⟩
  have hcard : ((discreteGridFinset (Metric.ball (0 : E2) 1) Metric.isBounded_ball hε).card : ℝ) ≤
      (2 * (N : ℝ) + 1) ^ 2 := by
    have hc := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_product, Int.card_Icc, sub_neg_eq_add] at hc
    rw [show N + 1 + N = 2 * N + 1 by ring] at hc
    have hp : 0 ≤ 2 * N + 1 := by omega
    have hc_r : ((discreteGridFinset (Metric.ball (0 : E2) 1) Metric.isBounded_ball hε).card : ℝ) ≤
        ((Int.toNat (2 * N + 1) : ℕ) : ℝ) * ((Int.toNat (2 * N + 1) : ℕ) : ℝ) := by
      exact_mod_cast hc
    have hto : ((Int.toNat (2 * N + 1) : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hp]; push_cast; ring
    nlinarith [hc_r, hto]
  have hmul : ε * (2 * (N : ℝ) + 1) ≤ 5 := by
    have hfl : (⌊1 / ε⌋ : ℝ) ≤ 1 / ε := Int.floor_le _
    calc ε * (2 * (N : ℝ) + 1) = 2 * (ε * (⌊1 / ε⌋ : ℝ)) + 3 * ε := by
          dsimp only [N]; push_cast; ring
      _ ≤ 2 * (ε * (1 / ε)) + 3 * 1 := by
          exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfl hε.le)
            (by norm_num)) (by nlinarith)
      _ = 5 := by field_simp [hε.ne']; norm_num
  calc ε ^ 2 * (discreteGridFinset (Metric.ball (0 : E2) 1) Metric.isBounded_ball hε).card
      ≤ ε ^ 2 * (2 * (N : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hcard (sq_nonneg ε)
    _ = (ε * (2 * (N : ℝ) + 1)) ^ 2 := by ring
    _ ≤ 5 ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
    _ = 25 := by norm_num

private lemma aniso_flux_eq_diff (ε : ℝ) (u : Z2 → ℝ) (k : Z2) :
    discreteFluxVec ε Λ₂ (fun m ↦ randomWalkMatrix Λ₂ anisoWalkWeights2D m) u k 0 =
      (3 / 16 : ℝ) * latticeDiffOp ε (Pi.single 0 1) u k -
      (3 / 16 : ℝ) * latticeDiffOp ε (Pi.single 0 (-1)) u k ∧
    discreteFluxVec ε Λ₂ (fun m ↦ randomWalkMatrix Λ₂ anisoWalkWeights2D m) u k 1 =
      (1 / 16 : ℝ) * latticeDiffOp ε (Pi.single 1 1) u k -
      (1 / 16 : ℝ) * latticeDiffOp ε (Pi.single 1 (-1)) u k := by
  have hrow (r : Fin 2) :
      discreteFluxVec ε Λ₂ (fun m ↦ randomWalkMatrix Λ₂ anisoWalkWeights2D m) u k r =
      ∑ i : Λ₂, (i.1 r : ℝ) * ((1 / 2 : ℝ) * anisoWalkWeights2D k i) *
        latticeDiffOp ε i.1 u k := by
    rw [discreteFluxVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · have hi0 : i.1 ≠ 0 := by
        rcases mem_Λ₂_cases i with h | h | h | h <;> intro h0 <;> rw [h0] at h <;>
          [have := congr_fun h 0; have := congr_fun h 0; have := congr_fun h 1;
            have := congr_fun h 1] <;> norm_num at this
      simp [randomWalkMatrix_apply, hi0]
    · exact fun j _ hji ↦ by simp [randomWalkMatrix_apply, hji.symm]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  constructor <;> [rw [hrow 0]; rw [hrow 1]] <;>
  · rw [Λ₂_univ_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [anisoWalkWeights2D_apply]
      norm_num; ring
    · intro h; simp only [Finset.mem_singleton, Subtype.ext_iff] at h
      simpa using congr_fun h 1
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at h
      rcases h with h | h <;> simpa using congr_fun h 0
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at h
      rcases h with h | h | h <;> simpa using congr_fun h 0

private lemma eLpNorm_meshExtend_latticeDiffOp_volume_le {Q : Set E2}
    (hQ : Bornology.IsBounded Q) {Λ : Finset Z2} (hΛ_symm : IsSymmetricStencil Λ) {ε : ℝ}
    (hε : 0 < ε) {u : Z2 → ℝ} (hu : IsSupportedOnGrid Q ε u) {z : Z2} (hz : z ∈ Λ) :
    eLpNorm (meshExtend ε (latticeDiffOp ε z u)) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (discreteH10NormSq Q Λ hQ ε hε u)) := by
  let T := discreteClosureFinset Q Λ hQ hε
  let w := latticeDiffOp ε z u
  have hwT : ∀ k ∉ T, w k = 0 := fun k hk ↦ by
    have hk_cl : k ∉ discreteClosure Q Λ ε := fun hc ↦ hk (mem_discreteClosureFinset.mpr hc)
    have hk_g : k ∉ discreteGrid Q ε := fun h ↦ hk_cl (Or.inl h)
    have hkz_g : k + z ∉ discreteGrid Q ε := fun h ↦
      hk_cl (Or.inr ⟨⟨k + z, h, -z, hΛ_symm z hz, by simp⟩, hk_g⟩)
    simp [w, latticeDiffOp_def, hu k hk_g, hu (k + z) hkz_g]
  have hcell_meas (k : Z2) : MeasurableSet (gridCell ε k) := by
    rw [show gridCell ε k = ⋂ r : Fin 2,
        (fun x : E2 ↦ x r) ⁻¹' Set.Ico (ε * k r - ε / 2) (ε * k r + ε / 2) by
      ext x; simp [mem_gridCell]]
    exact MeasurableSet.iInter fun r ↦
      measurableSet_Ico.preimage (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable
  have hmem_w : MemLp (meshExtend ε w) 2 volume := by
    refine (memLp_two_iff_integrable_sq (measurable_meshExtend ε w).aestronglyMeasurable).mpr ?_
    have hind : (fun x ↦ (meshExtend ε w x) ^ 2) =
        fun x ↦ ∑ k ∈ T, (gridCell ε k).indicator (fun _ ↦ (w k) ^ 2) x := by
      ext x; by_cases hm : meshIndex ε x ∈ T
      · rw [Finset.sum_eq_single (meshIndex ε x),
          Set.indicator_of_mem ((mem_gridCell_iff_meshIndex_eq hε x _).mpr rfl), meshExtend_def]
        · exact fun k _ hkm ↦ Set.indicator_of_notMem (f := fun _ ↦ (w k) ^ 2) fun hxk ↦
            hkm ((mem_gridCell_iff_meshIndex_eq hε x k).mp hxk).symm
        · exact fun hnot ↦ absurd hm hnot
      · rw [meshExtend_def, hwT _ hm, zero_pow two_ne_zero, Finset.sum_eq_zero]
        exact fun k hk ↦ Set.indicator_of_notMem (f := fun _ ↦ (w k) ^ 2) fun hxk ↦
          hm (((mem_gridCell_iff_meshIndex_eq hε x k).mp hxk) ▸ hk)
    rw [hind]
    refine integrable_finsetSum T fun k _ ↦ (integrable_indicator_iff (hcell_meas k)).mpr ?_
    exact integrableOn_const (hs := by rw [volume_gridCell hε k]; exact ENNReal.ofReal_ne_top)
  have hnorm_sq : (eLpNorm (meshExtend ε w) 2 volume).toReal ^ 2 = ∫ x, (meshExtend ε w x) ^ 2 := by
    rw [← Lp.norm_toLp (meshExtend ε w) hmem_w, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hmem_w.coeFn_toLp.mono fun x hx ↦ by
      simp [hx, Real.norm_eq_abs, sq_abs])
  have hsum_le : ∫ x, (meshExtend ε w x) ^ 2 ≤ discreteH10NormSq Q Λ hQ ε hε u := by
    have hint_eq : ∫ x, (meshExtend ε w x) ^ 2 = ε ^ 2 * ∑ k ∈ T, (w k) ^ 2 := by
      calc ∫ x, (meshExtend ε w x) ^ 2
          = ∫ x, meshExtend ε w x * meshExtend ε w x := by simp_rw [sq]
        _ = ε ^ 2 * ∑ k ∈ T, w k * w k := integral_meshExtend_mul hε hwT
        _ = ε ^ 2 * ∑ k ∈ T, (w k) ^ 2 := by simp_rw [sq]
    rw [hint_eq, discreteH10NormSq_def]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ Finset.single_le_sum
      (f := fun i : Λ ↦ (latticeDiffOp ε i.1 u k) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ ⟨z, hz⟩)) (pow_nonneg hε.le 2)
  rw [← ENNReal.ofReal_toReal hmem_w.eLpNorm_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal (by
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg, hnorm_sq]
    exact Real.sqrt_le_sqrt hsum_le)

/-- **Erratum counterexample for unannotated planar isotropy**: `anisoWalkWeights2D` is a stationary
reversible elliptic walk on `Λ₂` depending measurably (trivially) on
$\{\kappa_r(x + z) \mid z \in \Lambda_2\}$ that satisfies `IsReversibleEllipticWalk`, yet for NO
real scalar $a_0$ does `randomWalkMatrix Λ₂ anisoWalkWeights2D` discretely $H$-converge on
$B(0, 1) \subseteq \mathbb{R}^2$ to $a_0 I_2$ (proved under standard Lean axioms). -/
theorem not_isHomogenizedMatrix_isotropic_anisotropicWalk :
    ¬ ∃ a₀ : ℝ, IsHomogenizedMatrix (Metric.ball (0 : E2) 1) Metric.isOpen_ball Λ₂
      (fun k ↦ randomWalkMatrix Λ₂ anisoWalkWeights2D k) (a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rintro ⟨a₀, ha₀⟩
  let Q : Set E2 := Metric.ball 0 1
  let ΩQ : Opens E2 := ⟨Q, Metric.isOpen_ball⟩
  have hUnif : IsUniformlyEllipticDiscrete Q Metric.isBounded_ball Λ₂
      (fun _ k ↦ randomWalkMatrix Λ₂ anisoWalkWeights2D k) :=
    isUniformlyEllipticDiscrete_randomWalkMatrix Q Metric.isBounded_ball
      (isSymmetricStencil_nearestNeighborStencil 2) (containsCoordBasis_nearestNeighborStencil 2)
      (fun _ _ ↦ isReversibleEllipticWalk_anisoWalkWeights2D)
  obtain ⟨ε₁, hε₁, C, hC, hsol⟩ := existsUnique_and_uniformBound_of_isUniformlyEllipticDiscrete
    (d := 2) one_pos Subset.rfl Metric.isBounded_ball (isSymmetricStencil_nearestNeighborStencil 2)
    (containsCoordBasis_nearestNeighborStencil 2) hUnif
  obtain ⟨φ, -, hint_φ⟩ := exists_testFunction_ball_integral_sq_pos
  obtain ⟨hψ_lp, hψ_cont, hψ_cs, hu₀_sol⟩ := isWeakSolutionDirichlet_scalar_ofTestFunction a₀ φ
  let u₀ : W1p0 volume ΩQ 2 :=
    ⟨W1p.ofTestFunctionₗ volume ΩQ 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  let f := hψ_lp.toLp (fun x ↦ -a₀ * planarLaplacian φ x)
  let f_fam : ℝ → Z2 → ℝ := fun ε k ↦ -a₀ * planarLaplacian φ (gridPoint ε k)
  have hf_conv := tendsto_meshExtend_gridPoint_ball1 hψ_cont hψ_cs
  have hf_conv' : Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (f_fam ε) x - f x) 2
      (volume.restrict Q)) (𝓝[>] 0) (𝓝 0) :=
    hf_conv.congr fun ε ↦ eLpNorm_congr_ae (hψ_lp.coeFn_toLp.symm.mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx])
  have hex_u : ∀ ε : ℝ, ∃ u : Z2 → ℝ, 0 < ε → ε < ε₁ → IsSupportedOnGrid Q ε u ∧
      ∀ k ∈ discreteGrid Q ε,
        discreteDivOp ε Λ₂ (fun k ↦ randomWalkMatrix Λ₂ anisoWalkWeights2D k) u k = f_fam ε k :=
    fun ε ↦ by
      by_cases hε : 0 < ε ∧ ε < ε₁
      · exact ⟨(hsol ε hε.1 hε.2 (f_fam ε)).1.choose,
          fun _ _ ↦ (hsol ε hε.1 hε.2 (f_fam ε)).1.choose_spec.1⟩
      · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hε⟩
  choose u_fam hu_fam using hex_u
  have hu_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSupportedOnGrid Q ε (u_fam ε) ∧
      ∀ k ∈ discreteGrid Q ε,
        discreteDivOp ε Λ₂ (fun k ↦ randomWalkMatrix Λ₂ anisoWalkWeights2D k) (u_fam ε) k =
          f_fam ε k := by
    filter_upwards [Ioo_mem_nhdsGT hε₁] with ε hε; exact hu_fam ε hε.1 hε.2
  obtain ⟨_, hgrad_lim, hflux_lim⟩ :=
    (discreteHConvergesOn_iff.mp (isHomogenizedMatrix_iff.mp ha₀)) f f_fam hf_conv' u_fam hu_ev
      u₀ hu₀_sol
  obtain ⟨C₀, hC₀⟩ := hψ_cs.isCompact.exists_bound_of_continuousOn hψ_cont.continuousOn
  let M_f : ℝ := max C₀ 0
  have hMf_le : ∀ x : E2, ‖-a₀ * planarLaplacian φ x‖ ≤ M_f := fun x ↦ by
    by_cases hx : x ∈ tsupport fun y ↦ -a₀ * planarLaplacian φ y
    · exact (hC₀ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  have hMf_nn : 0 ≤ M_f := (norm_nonneg _).trans (hMf_le 0)
  let B_H : ℝ := C * (5 * M_f)
  have hBH_nn : 0 ≤ B_H := by positivity
  have hw_bd (r : Fin 2) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      eLpNorm (meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε))) 2 volume ≤
        ENNReal.ofReal B_H := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ one_pos)] with ε ⟨hε0, hε_lt⟩
    have hε1 : ε ≤ 1 := (hε_lt.trans_le (min_le_right _ _)).le
    have hε_lt1 : ε < ε₁ := hε_lt.trans_le (min_le_left _ _)
    obtain ⟨hu_s, hu_e⟩ := hu_fam ε hε0 hε_lt1
    have hL2_f : discreteL2NormSq Q Metric.isBounded_ball ε hε0 (f_fam ε) ≤ 25 * M_f ^ 2 := by
      rw [discreteL2NormSq_def]
      have hpt : ∀ k : Z2, (f_fam ε k) ^ 2 ≤ M_f ^ 2 := fun k ↦ by
        rw [← sq_abs (f_fam ε k)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [f_fam, Real.norm_eq_abs] using hMf_le (gridPoint ε k)) 2
      have hsum_le : ∑ k ∈ discreteGridFinset Q Metric.isBounded_ball hε0, (f_fam ε k) ^ 2 ≤
          (discreteGridFinset Q Metric.isBounded_ball hε0).card * M_f ^ 2 :=
        (Finset.sum_le_sum fun k _ ↦ hpt k).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
      calc ε ^ 2 * ∑ k ∈ discreteGridFinset Q Metric.isBounded_ball hε0, (f_fam ε k) ^ 2
          ≤ ε ^ 2 * ((discreteGridFinset Q Metric.isBounded_ball hε0).card * M_f ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (sq_nonneg ε)
        _ = (ε ^ 2 * (discreteGridFinset Q Metric.isBounded_ball hε0).card) * M_f ^ 2 := by ring
        _ ≤ 25 * M_f ^ 2 := mul_le_mul_of_nonneg_right
            (discreteGridFinset_ball1_volume_le hε0 hε1) (sq_nonneg M_f)
    have hH := (hsol ε hε0 hε_lt1 (f_fam ε)).2 (u_fam ε) hu_s hu_e
    have hH_le : discreteH10NormSq Q Λ₂ Metric.isBounded_ball ε hε0 (u_fam ε) ≤ B_H ^ 2 :=
      calc discreteH10NormSq Q Λ₂ Metric.isBounded_ball ε hε0 (u_fam ε)
          ≤ C ^ 2 * discreteL2NormSq Q Metric.isBounded_ball ε hε0 (f_fam ε) := hH.1
        _ ≤ C ^ 2 * (25 * M_f ^ 2) := mul_le_mul_of_nonneg_left hL2_f (sq_nonneg C)
        _ = B_H ^ 2 := by dsimp only [B_H]; ring
    refine (eLpNorm_meshExtend_latticeDiffOp_volume_le Metric.isBounded_ball
      (isSymmetricStencil_nearestNeighborStencil 2) hε0 hu_s
      (containsCoordBasis_nearestNeighborStencil 2 r).1).trans ?_
    exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt hH_le).trans_eq (Real.sqrt_sq hBH_nn))
  let gfn : Fin 2 → E2 → ℝ := fun r ↦ if r = 0 then partialX1 φ else partialX2 φ
  have hg_mem (r : Fin 2) : MemLp (gfn r) 2 (volume.restrict Q) := by
    have hdir_mem (w : E2) : MemLp (dirDeriv w (φ : E2 → ℝ)) 2 (volume.restrict Q) := by
      have hcont : Continuous (dirDeriv w (φ : E2 → ℝ)) :=
        ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hcs : HasCompactSupport (dirDeriv w (φ : E2 → ℝ)) :=
        HasCompactSupport.intro φ.hasCompactSupport.isCompact fun x hx ↦ by
          simp [dirDeriv_def, (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq]
      exact (hcont.memLp_of_hasCompactSupport hcs).restrict Q
    fin_cases r
    · simpa [gfn, partialX1_def, dirDeriv1_def] using hdir_mem (horizVec1 0)
    · simpa [gfn, partialX2_def, dirDeriv2_def] using hdir_mem (horizVec2 0)
  have hgrad_ae (r : Fin 2) :
      (fun x ↦ W1p.gradient (u₀ : W1p volume ΩQ 2) x r) =ᵐ[volume.restrict Q] gfn r := by
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := ΩQ) 2 φ] with x hx
    change (W1p.gradient (W1p.ofTestFunctionₗ volume ΩQ 2 φ) x) r = _
    rw [W1p.gradient_ofTestFunctionₗ φ, hx]
    have hg_coord : gradient (φ : E2 → ℝ) x r =
        fderiv ℝ (φ : E2 → ℝ) x (EuclideanSpace.single r 1) := by
      have h := EuclideanSpace.inner_single_right (𝕜 := ℝ) r 1 (gradient (φ : E2 → ℝ) x)
      rw [conj_trivial, one_mul, inner_gradient_left] at h; exact h.symm
    fin_cases r
    · simpa [gfn, partialX1_def, dirDeriv1_def, dirDeriv_def, horizVec1_zero_eq_single] using
        hg_coord
    · simpa [gfn, partialX2_def, dirDeriv2_def, dirDeriv_def, horizVec2_zero_eq_single] using
        hg_coord
  have hint_pos (r : Fin 2) : 0 < ∫ x in Q, (gfn r x) ^ 2 := by
    have hφ_pos : 0 < ∫ x in Q, (φ x) ^ 2 := hint_φ
    match r with
    | 0 =>
      obtain ⟨C₀, -, hP₀⟩ := norm_lp2_le_dirDeriv1_of_subset_ball (Q := ΩQ) one_pos subset_rfl 0
      have hle : ∫ x in Q, (φ x) ^ 2 ≤ C₀ ^ 2 * ∫ x in Q, (dirDeriv1 0 φ x) ^ 2 := hP₀ φ
      have hsq : ∫ x in Q, (dirDeriv1 0 φ x) ^ 2 = ∫ x in Q, (gfn 0 x) ^ 2 := by
        simp [gfn, partialX1_def]
      rw [hsq] at hle
      nlinarith [sq_nonneg C₀, hle, hφ_pos]
    | 1 =>
      obtain ⟨C₁, -, hP₁⟩ :=
        norm_lp2_le_dirDeriv1_of_subset_ball (Q := ΩQ) one_pos subset_rfl (Real.pi / 2)
      have hv : horizVec1 (Real.pi / 2) = horizVec2 0 := by
        ext i; fin_cases i <;> simp
      have hle : ∫ x in Q, (φ x) ^ 2 ≤
          C₁ ^ 2 * ∫ x in Q, (dirDeriv1 (Real.pi / 2) φ x) ^ 2 := hP₁ φ
      have hsq : ∫ x in Q, (dirDeriv1 (Real.pi / 2) φ x) ^ 2 = ∫ x in Q, (gfn 1 x) ^ 2 := by
        simp [gfn, partialX2_def, dirDeriv2_def, hv]
      rw [hsq] at hle
      nlinarith [sq_nonneg C₁, hle, hφ_pos]
  have hneg_lim (r : Fin 2) :
      Tendsto (fun ε ↦ ∫ x in Q,
          meshExtend ε (latticeDiffOp ε (Pi.single r (-1)) (u_fam ε)) x * gfn r x) (𝓝[>] 0)
        (𝓝 (-∫ x in Q, (gfn r x) ^ 2)) := by
    have hpt (ε : ℝ) (k : Z2) : latticeDiffOp ε (Pi.single r (-1)) (u_fam ε) k =
        -latticeDiffOp ε (Pi.single r 1) (u_fam ε) (k - Pi.single r 1) := by
      have hk1 : k - Pi.single r 1 + Pi.single r 1 = k := sub_add_cancel k _
      have hk2 : k - Pi.single r 1 = k + Pi.single r (-1) := by
        ext s; by_cases hs : s = r
        · subst hs; simp; ring
        · simp [hs]
      rw [latticeDiffOp_def, latticeDiffOp_def, hk1, hk2]; ring
    have heq_int : ∫ x in Q, W1p.gradient (u₀ : W1p volume ΩQ 2) x r * gfn r x =
        ∫ x in Q, (gfn r x) ^ 2 :=
      integral_congr_ae ((hgrad_ae r).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, sq])
    have hgrad_g : Tendsto (fun ε ↦ ∫ x in Q,
        meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε)) x * gfn r x) (𝓝[>] 0)
        (𝓝 (∫ x in Q, (gfn r x) ^ 2)) :=
      heq_int ▸ hgrad_lim r (gfn r) (hg_mem r)
    have hsh_lim : Tendsto (fun ε ↦ ∫ x in Q,
        meshExtend ε (fun k ↦ latticeDiffOp ε (Pi.single r 1) (u_fam ε) (k - Pi.single r 1)) x *
          gfn r x) (𝓝[>] 0) (𝓝 (∫ x in Q, (gfn r x) ^ 2)) := by
      have hcomb := (tendsto_meshExtend_shift_neg_single hBH_nn r (hw_bd r) (hg_mem r)).add hgrad_g
      rw [zero_add] at hcomb
      exact hcomb.congr fun ε ↦ sub_add_cancel _ _
    refine hsh_lim.neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    rw [← integral_neg]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
    simp [meshExtend_def, hpt]
  have hpos_lim (r : Fin 2) :
      Tendsto (fun ε ↦ ∫ x in Q,
          meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε)) x * gfn r x) (𝓝[>] 0)
        (𝓝 (∫ x in Q, (gfn r x) ^ 2)) := by
    convert hgrad_lim r (gfn r) (hg_mem r) using 2
    exact integral_congr_ae ((hgrad_ae r).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, sq])
  have hflux_target (r : Fin 2) :
      Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε
          (fun k ↦ discreteFluxVec ε Λ₂ (fun m ↦ randomWalkMatrix Λ₂ anisoWalkWeights2D m)
            (u_fam ε) k r) x * gfn r x) (𝓝[>] 0)
        (𝓝 (a₀ * ∫ x in Q, (gfn r x) ^ 2)) := by
    convert hflux_lim r (gfn r) (hg_mem r) using 2
    rw [← integral_const_mul]
    exact integral_congr_ae ((hgrad_ae r).mono fun x hx ↦ by
      dsimp only at hx ⊢; simp [Matrix.smul_mulVec, Matrix.one_mulVec, hx]; ring)
  have hint_diff (r : Fin 2) (s : ℤ) {ε : ℝ} (hε : 0 < ε) :
      IntegrableOn (fun x ↦ meshExtend ε (latticeDiffOp ε (Pi.single r s) (u_fam ε)) x * gfn r x)
        Q volume := by
    let w := latticeDiffOp ε (Pi.single r s) (u_fam ε)
    let B : ℤ := ⌊1 / ε⌋ + 1
    let S : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
    have : IsFiniteMeasure (volume.restrict Q) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hme : MemLp (meshExtend ε w) 2 (volume.restrict Q) := by
      refine MemLp.of_bound (measurable_meshExtend ε w).aestronglyMeasurable
        (∑ p ∈ S, |w ![p.1, p.2]|) (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet
          fun x hx ↦ ?_)
      have hm (t : Fin 2) : meshIndex ε x t ∈ Finset.Icc (-B) B := by
        have hxt : |x t| < 1 := by
          have := (PiLp.norm_apply_le x t).trans_lt (by simpa [Q, dist_zero_right] using hx)
          simpa only [Real.norm_eq_abs] using this
        have hxt' := abs_lt.mp hxt
        have h1 : x t / ε < 1 / ε := div_lt_div_of_pos_right hxt'.2 hε
        have h2 : -(1 / ε) < x t / ε := by
          simpa [neg_div] using div_lt_div_of_pos_right hxt'.1 hε
        have hB : (1 / ε : ℝ) < (B : ℝ) := by
          dsimp only [B]; push_cast; exact Int.lt_floor_add_one (1 / ε)
        have hupZ : ⌊x t / ε + 1 / 2⌋ < B + 1 := by
          rw [Int.floor_lt]; push_cast; linarith
        have hlowZ : -B - 1 < ⌊x t / ε + 1 / 2⌋ := by
          rw [← Int.cast_lt (R := ℝ)]; push_cast
          linarith [Int.sub_one_lt_floor (x t / ε + 1 / 2)]
        rw [meshIndex_apply]
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hpair : (meshIndex ε x 0, meshIndex ε x 1) ∈ S := Finset.mem_product.mpr ⟨hm 0, hm 1⟩
      rw [Real.norm_eq_abs, meshExtend_def,
        show meshIndex ε x = ![meshIndex ε x 0, meshIndex ε x 1] by
          ext t; fin_cases t <;> rfl]
      exact Finset.single_le_sum (f := fun p : ℤ × ℤ ↦ |w ![p.1, p.2]|)
        (fun _ _ ↦ abs_nonneg _) hpair
    exact hme.integrable_mul (hg_mem r)
  have hflux_zero_eq : (3 / 8 : ℝ) * ∫ x in Q, (gfn 0 x) ^ 2 = a₀ * ∫ x in Q, (gfn 0 x) ^ 2 := by
    have hcomb := ((hpos_lim 0).const_mul (3 / 16 : ℝ)).sub ((hneg_lim 0).const_mul (3 / 16 : ℝ))
    have hlim_eq : (3 / 16 : ℝ) * (∫ x in Q, (gfn 0 x) ^ 2) -
        (3 / 16 : ℝ) * (-∫ x in Q, (gfn 0 x) ^ 2) = (3 / 8 : ℝ) * ∫ x in Q, (gfn 0 x) ^ 2 := by
      ring
    rw [hlim_eq] at hcomb
    have hflux0 : Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε
        (fun k ↦ discreteFluxVec ε Λ₂ (fun m ↦ randomWalkMatrix Λ₂ anisoWalkWeights2D m)
          (u_fam ε) k 0) x * gfn 0 x) (𝓝[>] 0)
        (𝓝 ((3 / 8 : ℝ) * ∫ x in Q, (gfn 0 x) ^ 2)) := by
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have h1 := (hint_diff 0 1 hε).const_mul (3 / 16 : ℝ)
      have h2 := (hint_diff 0 (-1) hε).const_mul (3 / 16 : ℝ)
      simp_rw [← integral_const_mul]
      rw [← integral_sub h1 h2]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
      simp only [meshExtend_def, (aniso_flux_eq_diff ε (u_fam ε) (meshIndex ε x)).1]; ring
    exact tendsto_nhds_unique hflux0 (hflux_target 0)
  have hflux_one_eq : (1 / 8 : ℝ) * ∫ x in Q, (gfn 1 x) ^ 2 = a₀ * ∫ x in Q, (gfn 1 x) ^ 2 := by
    have hcomb := ((hpos_lim 1).const_mul (1 / 16 : ℝ)).sub ((hneg_lim 1).const_mul (1 / 16 : ℝ))
    have hlim_eq : (1 / 16 : ℝ) * (∫ x in Q, (gfn 1 x) ^ 2) -
        (1 / 16 : ℝ) * (-∫ x in Q, (gfn 1 x) ^ 2) = (1 / 8 : ℝ) * ∫ x in Q, (gfn 1 x) ^ 2 := by
      ring
    rw [hlim_eq] at hcomb
    have hflux1 : Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε
        (fun k ↦ discreteFluxVec ε Λ₂ (fun m ↦ randomWalkMatrix Λ₂ anisoWalkWeights2D m)
          (u_fam ε) k 1) x * gfn 1 x) (𝓝[>] 0)
        (𝓝 ((1 / 8 : ℝ) * ∫ x in Q, (gfn 1 x) ^ 2)) := by
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have h1 := (hint_diff 1 1 hε).const_mul (1 / 16 : ℝ)
      have h2 := (hint_diff 1 (-1) hε).const_mul (1 / 16 : ℝ)
      simp_rw [← integral_const_mul]
      rw [← integral_sub h1 h2]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
      simp only [meshExtend_def, (aniso_flux_eq_diff ε (u_fam ε) (meshIndex ε x)).2]; ring
    exact tendsto_nhds_unique hflux1 (hflux_target 1)
  have ha₀_0 : a₀ = 3 / 8 := mul_right_cancel₀ (hint_pos 0).ne' hflux_zero_eq.symm
  have ha₀_1 : a₀ = 1 / 8 := mul_right_cancel₀ (hint_pos 1).ne' hflux_one_eq.symm
  linarith

end Papers.arxiv_2206_06895
end
