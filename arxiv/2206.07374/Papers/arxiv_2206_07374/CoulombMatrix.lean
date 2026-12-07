module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.CentrifugalDefs
public import Papers.arxiv_2206_07374.CoulombChargeDefs
public import Papers.arxiv_2206_07374.MatrixCalculus

import Papers.arxiv_2206_07374.ShortRangeProjection
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Three-Body Coulomb Potential $S^5$ Integrability and Charge Matrix Reduction

Formalization under standard Lean axioms of the $S^5$ integrability of pair Coulomb potentials,
the charge matrix reduction $V_{K,K'}(R) = C_{K,K'}/R$, Hermiticity of the Coulomb charge matrix
$\mathbb{C}$, the $S^5$-Galerkin coupled-channel matrix ODE reduction, and the unconditional
infinite-series $L^2(S^5)$ coupled-channel Coulomb expansion from Section 3 of S. L. Yakovlev,
*Wave function asymptotics for scattering of three particles with Coulomb interaction*
(`arXiv:2206.07374`).

## Main declarations

* `integrable_inv_jacobiX_on_sphere`, `integrable_inv_jacobiX_sq_on_sphere`,
  `integrable_inv_cos_hyperangle`, `integrable_threeBodyCoulombPotential_on_sphere`.
* `memLp_inv_jacobiX_two`, `memLp_inv_cos_hyperangle_two`, `memLp_threeBodyCoulombPotential_two`.
* `channelPotential_threeBodyCoulombPotential`, `coulombChargeMatrix_isHermitian`,
  `threeBodyCoulomb_eq_coulombMatrixResidual`.
* `integral_star_Y_mul_threeBodyCoulomb_hasSum`, `threeBodyCoulomb_infinite_eq_coupledChannel`,
  `exists_nonzero_threeBodyCoulomb_infinite_hasSum`,
  `exists_nonzero_threeBodyCoulomb_infinite_coupledChannel`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 231–277):
  - Pair Coulomb potential and $L^1(S^5)/L^2(S^5)$ integrability (`Eq. C-KK`):
    `integrable_inv_cos_hyperangle`, `integrable_threeBodyCoulombPotential_on_sphere`,
    `memLp_inv_cos_hyperangle_two`, `memLp_threeBodyCoulombPotential_two`,
    `channelPotential_threeBodyCoulombPotential`.
  - Coupled-channel Coulomb equations (`Eqs. CCE-Coulomb`, `CCE-Matr`):
    `coulombChargeMatrix_isHermitian`, `threeBodyCoulomb_eq_coulombMatrixResidual`,
    `integral_star_Y_mul_threeBodyCoulomb_hasSum`, `threeBodyCoulomb_infinite_eq_coupledChannel`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Matrix.Norms.Frobenius Real Topology

namespace Papers.arxiv_2206_07374

/-! ### 1. $S^5$ integrability of pair Coulomb potentials and charge matrix reduction -/

private lemma integrableOn_inv_norm_rpow_ball_three {α : ℝ} (hα : α < 3) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ (-α)) (ball 0 1) volume := by
  refine MeasureTheory.integrableOn_ball_of_norm_le_rpow (α := α) (C := 1) ?_ ?_ ?_ ?_
  · rw [finrank_euclideanSpace_fin]; norm_num
  · rw [finrank_euclideanSpace_fin]; exact_mod_cast hα
  · refine Eventually.of_forall fun x ↦ ?_
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable

private lemma integrable_inv_jacobiX_rpow_on_sphere {α : ℝ} (hα : α < 3) :
    Integrable (fun u : HyperSphere ↦ ‖jacobiX (u : ConfigSpace)‖ ^ (-α))
      hyperSphereMeasure := by
  let f₃ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    (ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator fun x ↦ ‖x‖ ^ (-α)
  let g₃ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    (ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator fun _ ↦ (1 : ℝ)
  have hf₃ : Integrable f₃ volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_inv_norm_rpow_ball_three hα)
  have hg₃ : Integrable g₃ volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const (measure_ball_lt_top.ne))
  have hprod : Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ f₃ p.1 * g₃ p.2)
      volume := by rw [Measure.volume_eq_prod]; exact hf₃.mul_prod hg₃
  let emb : ConfigSpace ≃ᵐ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    jacobiSplit.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm
  have hmp : MeasurePreserving emb volume volume :=
    (jacobiSplit.measurePreserving).trans
      (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
  have hcomp : Integrable (fun X : ConfigSpace ↦ f₃ (jacobiX X) * g₃ (jacobiY X)) volume := by
    have heq : (fun X : ConfigSpace ↦ f₃ (jacobiX X) * g₃ (jacobiY X)) =
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ f₃ p.1 * g₃ p.2) ∘
          emb := by
      ext X; simp [emb, jacobiX_def, jacobiY_def, LinearIsometryEquiv.coe_toMeasurableEquiv]
    rw [heq]; exact (hmp.integrable_comp_emb emb.measurableEmbedding).mpr hprod
  have hF_ball : IntegrableOn (fun X : ConfigSpace ↦ ‖jacobiX X‖ ^ (-α)) (ball 0 1) volume := by
    refine (hcomp.integrableOn).congr_fun (fun X hX ↦ ?_) measurableSet_ball
    have hXnorm : ‖X‖ < 1 := mem_ball_zero_iff.mp hX
    have hx_lt : ‖jacobiX X‖ < 1 := by
      have hsq : ‖jacobiX X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
        rw [norm_sq_eq_jacobi_norm_sq]; linarith [sq_nonneg ‖jacobiY X‖]
      nlinarith [norm_nonneg (jacobiX X), norm_nonneg X]
    have hy_lt : ‖jacobiY X‖ < 1 := by
      have hsq : ‖jacobiY X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
        rw [norm_sq_eq_jacobi_norm_sq]; linarith [sq_nonneg ‖jacobiX X‖]
      nlinarith [norm_nonneg (jacobiY X), norm_nonneg X]
    simp [f₃, g₃, mem_ball_zero_iff.mpr hx_lt, mem_ball_zero_iff.mpr hy_lt]
  let F : ConfigSpace → ℝ := (ball (0 : ConfigSpace) 1).indicator fun X ↦ ‖jacobiX X‖ ^ (-α)
  have hae : ∀ᵐ r : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      IntegrableOn F (sphere (0 : ConfigSpace) r) μHE[5] := by
    simpa [finrank_euclideanSpace_fin] using TauCeti.ae_integrableOn_sphere (0 : ConfigSpace)
      ((integrable_indicator_iff measurableSet_ball).mpr hF_ball)
  have hnonempty : (Ioo (0 : ℝ) 1 ∩
      {r : ℝ | IntegrableOn F (sphere (0 : ConfigSpace) r) μHE[5]}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hpos : (volume.restrict (Ioi (0 : ℝ))) (Ioo (0 : ℝ) 1) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, Ioo_inter_Ioi, max_self, Real.volume_Ioo]
      simp
    exact hpos (measure_mono_null (fun r hr ↦ by
      intro hmem; exact Set.eq_empty_iff_forall_notMem.mp hempty r ⟨hr, hmem⟩) hae)
  obtain ⟨r, ⟨hr0, hr1⟩, hrInt⟩ := hnonempty
  have hpull : IntegrableOn (fun u : ConfigSpace ↦ F (r • u)) (sphere (0 : ConfigSpace) 1)
      μHE[5] := by
    simpa [zero_add] using (TauCeti.integrableOn_sphere_iff 5 (0 : ConfigSpace) hr0).mp hrInt
  have hpull_clean : IntegrableOn (fun u : ConfigSpace ↦ ‖jacobiX u‖ ^ (-α))
      (sphere (0 : ConfigSpace) 1) μHE[5] := by
    have hcongr : IntegrableOn (fun u : ConfigSpace ↦ r ^ (-α) * ‖jacobiX u‖ ^ (-α))
        (sphere (0 : ConfigSpace) 1) μHE[5] := by
      refine hpull.congr_fun (fun u hu ↦ ?_) isClosed_sphere.measurableSet
      have hru : r • u ∈ ball (0 : ConfigSpace) 1 := by
        rw [mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp hu, mul_one,
          Real.norm_of_nonneg hr0.le]
        exact hr1
      simp only [F, indicator_of_mem hru, jacobiX_smul, norm_smul, Real.norm_of_nonneg hr0.le,
        Real.mul_rpow hr0.le (norm_nonneg _)]
    have hmul : IntegrableOn (fun u : ConfigSpace ↦ r ^ α * (r ^ (-α) * ‖jacobiX u‖ ^ (-α)))
        (sphere (0 : ConfigSpace) 1) μHE[5] := hcongr.const_mul (r ^ α)
    refine hmul.congr_fun (fun u _ ↦ ?_) isClosed_sphere.measurableSet
    dsimp only; rw [← mul_assoc, Real.rpow_neg hr0.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hr0 α).ne', one_mul]
  rw [Integrable, hyperSphereMeasure_def,
    TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure, finrank_euclideanSpace_fin]
  have hemb := MeasurableEmbedding.subtype_coe
    (isClosed_sphere (x := (0 : ConfigSpace)) (ε := 1)).measurableSet
  exact (⟨hemb.measurable, by rw [hemb.map_comap, Subtype.range_coe]⟩ :
    MeasurePreserving ((↑) : HyperSphere → ConfigSpace)
      (Measure.comap ((↑) : HyperSphere → ConfigSpace) μHE[5])
      ((μHE[5] : Measure ConfigSpace).restrict (sphere (0 : ConfigSpace) 1))).integrable_comp_emb
    hemb |>.mpr hpull_clean

/-- Integrability of $\|\bm{x}\|^{-1}$ over the unit hypersphere $S^5$. -/
theorem integrable_inv_jacobiX_on_sphere :
    Integrable (fun u : HyperSphere ↦ (‖jacobiX (u : ConfigSpace)‖)⁻¹) hyperSphereMeasure := by
  refine (integrable_inv_jacobiX_rpow_on_sphere (α := 1) (by norm_num)).congr
    (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [Real.rpow_neg (norm_nonneg _), Real.rpow_one]

/-- Integrability of $\|\bm{x}\|^{-2}$ over the unit hypersphere $S^5$ (showing
$1 / \|\bm{x}\| \in L^2(S^5)$). -/
theorem integrable_inv_jacobiX_sq_on_sphere :
    Integrable (fun u : HyperSphere ↦ (‖jacobiX (u : ConfigSpace)‖)⁻¹ ^ 2)
      hyperSphereMeasure := by
  refine (integrable_inv_jacobiX_rpow_on_sphere (α := 2) (by norm_num)).congr
    (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, inv_pow]

/-- Integrability of $1 / \cos \alpha_\beta(\hat X)$ over $S^5$ for every Jacobi frame and
channel $\beta \in \{0, 1, 2\}$. -/
theorem integrable_inv_cos_hyperangle (frame : JacobiFrame) (β : Fin 3) :
    Integrable
      (fun u : HyperSphere ↦ (Real.cos (hyperangle (jacobiXβ frame β u) (jacobiYβ frame β u)))⁻¹)
      hyperSphereMeasure := by
  let rotSphere : HyperSphere → HyperSphere :=
    Subtype.map (frame.rot β) fun x hx ↦ by simpa using hx
  have hmp : MeasurePreserving rotSphere (volume : Measure ConfigSpace).toSphere
      (volume : Measure ConfigSpace).toSphere :=
    ⟨(frame.rot β).continuous.measurable.subtype_map _, by
      dsimp only [rotSphere]
      rw [LinearIsometryEquiv.map_toSphere (frame.rot β) (volume : Measure ConfigSpace),
        (frame.rot β).measurePreserving.map_eq]⟩
  have hcongr : (fun u : HyperSphere ↦
        (Real.cos (hyperangle (jacobiXβ frame β u) (jacobiYβ frame β u)))⁻¹) =
      fun u : HyperSphere ↦ (‖jacobiX (rotSphere u : ConfigSpace)‖)⁻¹ := by
    ext u; rw [(cos_sin_hyperangle_on_sphere frame β u).1, jacobiXβ_def]; rfl
  rw [hcongr, hyperSphereMeasure_def]
  exact hmp.integrable_comp_of_integrable
    (by simpa [← hyperSphereMeasure_def] using integrable_inv_jacobiX_on_sphere)

/-- Integrability on $S^5$ of the three-body Coulomb potential $X \mapsto V(R \hat X)$ at any
hyperradius $R > 0$. -/
theorem integrable_threeBodyCoulombPotential_on_sphere (frame : JacobiFrame) (c : Fin 3 → ℝ)
    {R : ℝ} (hR : 0 < R) :
    Integrable (fun u : HyperSphere ↦ threeBodyCoulombPotential frame c (R • (u : ConfigSpace)))
      hyperSphereMeasure := by
  have heq : (fun u : HyperSphere ↦ threeBodyCoulombPotential frame c (R • (u : ConfigSpace))) =
      fun u : HyperSphere ↦ ∑ β : Fin 3, ((c β / R : ℝ) : ℂ) *
        ((Real.cos (hyperangle (jacobiXβ frame β u) (jacobiYβ frame β u)))⁻¹ : ℂ) := by
    ext u; rw [threeBodyCoulombPotential_def, threeBodyPotential_def]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [coulombPairPotential_apply, jacobiXβ_smul, norm_smul, Real.norm_of_nonneg hR.le,
      ← (cos_sin_hyperangle_on_sphere frame β u).1]
    push_cast; ring
  rw [heq]
  refine integrable_finsetSum Finset.univ fun β _ ↦ ?_
  exact (((integrable_inv_cos_hyperangle frame β).ofReal (𝕜 := ℂ)).congr
    (Eventually.of_forall fun u ↦ by simp)).const_mul ((c β / R : ℝ) : ℂ)

/-- Reduction of the three-body Coulomb potential matrix element to $C_{K, K'} / R$
(`Eq. C-KK`). -/
theorem channelPotential_threeBodyCoulombPotential (frame : JacobiFrame)
    (B : HypersphericalHarmonicBasis) (c : Fin 3 → ℝ) (K K' : ℕ) {R : ℝ} (hR : 0 < R) :
    channelPotential B (threeBodyCoulombPotential frame c) K K' R =
      (R : ℂ)⁻¹ * coulombChargeEntry frame B c K K' := by
  rw [channelPotential_def, coulombChargeEntry_def, Finset.mul_sum]
  have hint_cos : ∀ β : Fin 3, Integrable (fun u : HyperSphere ↦
      (star (B.Y K u) * B.Y K' u) /
        (Real.cos (hyperangle (jacobiXβ frame β u) (jacobiYβ frame β u)) : ℂ))
      hyperSphereMeasure := fun β ↦ by
    obtain ⟨CK, _, hCK⟩ := B.exists_norm_le K
    obtain ⟨CK', _, hCK'⟩ := B.exists_norm_le K'
    have hinv : Integrable (fun u : HyperSphere ↦
        ((Real.cos (hyperangle (jacobiXβ frame β u) (jacobiYβ frame β u)))⁻¹ : ℂ))
        hyperSphereMeasure := by
      simpa using (integrable_inv_cos_hyperangle frame β).ofReal (𝕜 := ℂ)
    refine (hinv.bdd_mul ((B.continuous K).star.mul (B.continuous K')).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        change ‖star (B.Y K u) * B.Y K' u‖ ≤ CK * CK'
        rw [norm_mul, norm_star]
        exact mul_le_mul (hCK u) (hCK' u) (norm_nonneg _) (by positivity))).congr
      (Eventually.of_forall fun u ↦ by simp only [Pi.mul_apply, Pi.star_apply, div_eq_mul_inv])
  have hcongr : (fun u : HyperSphere ↦ star (B.Y K u) *
        threeBodyCoulombPotential frame c (R • (u : ConfigSpace)) * B.Y K' u) =
      fun u : HyperSphere ↦ ∑ β : Fin 3, (R : ℂ)⁻¹ * (c β : ℂ) *
        ((star (B.Y K u) * B.Y K' u) /
          (Real.cos (hyperangle (jacobiXβ frame β u) (jacobiYβ frame β u)) : ℂ)) := by
    ext u
    rw [threeBodyCoulombPotential_def, threeBodyPotential_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [coulombPairPotential_apply, jacobiXβ_smul, norm_smul, Real.norm_of_nonneg hR.le,
      ← (cos_sin_hyperangle_on_sphere frame β u).1]
    push_cast; ring
  rw [hcongr, integral_finsetSum Finset.univ fun β _ ↦ (hint_cos β).const_mul _]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [integral_const_mul]; ring

/-- Hermiticity of the finite-channel Coulomb charge matrix $\mathbb{C}$. -/
theorem coulombChargeMatrix_isHermitian {ι : Type*} (frame : JacobiFrame)
    (B : HypersphericalHarmonicBasis) (c : Fin 3 → ℝ) (modes : ι → ℕ) :
    (coulombChargeMatrix frame B c modes).IsHermitian := by
  apply Matrix.IsHermitian.ext; intro i j
  rw [coulombChargeMatrix_apply frame B, coulombChargeMatrix_apply frame B,
    coulombChargeEntry_def frame B, coulombChargeEntry_def frame B, Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [map_div₀, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Complex.conj_ofReal]
  ring

/-- Reduction of the three-body Coulomb Schrödinger $S^5$-Galerkin projection to the matrix radial
ODE $\bigl(-\frac{d^2}{dR^2} - P^2 + \frac{1}{R}\mathbb{C} + \frac{1}{R^2}\mathbb{L}\bigr)
\mathbb{F}(R) = 0$ (`Eq. CCE-Matr`). -/
theorem threeBodyCoulomb_eq_coulombMatrixResidual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (frame : JacobiFrame) (B : HypersphericalHarmonicBasis) (c : Fin 3 → ℝ)
    (modes : ι → ℕ) (hmodes : Function.Injective modes)
    (deg : ι → ℕ) (hdeg : ∀ i : ι, B.deg (modes i) = deg i)
    (F : ℝ → Matrix ι ι ℂ) {P R : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hF : ∀ i j : ι, ContDiffAt ℝ 2 (fun r ↦ F r i j) R)
    (hGal : ∀ i j : ι, ∫ u : HyperSphere, star (B.Y (modes i) u) *
      (threeBodyHamiltonian frame (coulombPairPotential c)
          (hypersphericalWave B (Finset.image modes Finset.univ)
            (fun K r ↦ if h : ∃ l : ι, modes l = K then F r h.choose j else 0) P)
          (R • (u : ConfigSpace)) -
        (P : ℂ) ^ 2 *
          hypersphericalWave B (Finset.image modes Finset.univ)
            (fun K r ↦ if h : ∃ l : ι, modes l = K then F r h.choose j else 0) P
            (R • (u : ConfigSpace))) ∂hyperSphereMeasure = 0) :
    coulombMatrixResidual (coulombChargeMatrix frame B c modes) (centrifugalMatrix deg) P F R =
      0 := by
  ext i j
  let S : Finset ℕ := Finset.image modes Finset.univ
  let ψ : ℕ → ℝ → ℂ := fun K r ↦ if h : ∃ l : ι, modes l = K then F r h.choose j else 0
  have hψ_eq : ∀ l : ι, ψ (modes l) = fun r ↦ F r l j := fun l ↦ by
    ext r; dsimp [ψ]; split_ifs with h
    · exact congrArg (fun l' ↦ F r l' j) (hmodes h.choose_spec)
    · exact (h ⟨l, rfl⟩).elim
  have hψ_cd : ∀ K' ∈ S, ContDiffAt ℝ 2 (ψ K') R := fun K' hK' ↦ by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hK'; rw [hψ_eq l]; exact hF l j
  have hV : Integrable (fun u : HyperSphere ↦
      threeBodyPotential frame (coulombPairPotential c) (R • (u : ConfigSpace)))
      hyperSphereMeasure := by
    have hpot_eq : (fun u : HyperSphere ↦
        threeBodyPotential frame (coulombPairPotential c) (R • (u : ConfigSpace))) =
        fun u : HyperSphere ↦ threeBodyCoulombPotential frame c (R • (u : ConfigSpace)) :=
      funext fun u ↦ (threeBodyCoulombPotential_def frame c (R • (u : ConfigSpace))).symm
    rw [hpot_eq]
    exact integrable_threeBodyCoulombPotential_on_sphere frame c hR
  have hproj := threeBodySchrodinger_eq_coupledChannel frame B S ψ (coulombPairPotential c)
    hP hR hψ_cd hV (Finset.mem_image_of_mem modes (Finset.mem_univ i)) (hGal i j)
  rw [hψ_eq i] at hproj
  have hF_nhds : ∀ᶠ r in 𝓝 R, ∀ a b : ι, ContDiffAt ℝ 2 (fun t ↦ F t a b) r :=
    eventually_all.mpr fun a ↦ eventually_all.mpr fun b ↦ (hF a b).eventually (by norm_num)
  have hderiv1 : deriv F =ᶠ[𝓝 R] fun r ↦ Matrix.of fun a b ↦ deriv (fun t ↦ F t a b) r := by
    filter_upwards [hF_nhds] with r hr; ext a b
    exact deriv_matrix_apply (fun x y ↦ (hr x y).differentiableAt (by norm_num)) a b
  have hderiv2 : deriv (deriv F) R i j = deriv (fun t ↦ deriv (fun s ↦ F s i j) t) R := by
    have hd_diff : ∀ a b : ι, DifferentiableAt ℝ (fun r ↦ deriv (fun t ↦ F t a b) r) R :=
      fun a b ↦ (((hF a b).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ fderiv_apply_one_eq_deriv) |>.differentiableAt one_ne_zero
    exact (congrFun (congrFun hderiv1.deriv_eq i) j).trans (deriv_matrix_apply hd_diff i j)
  rw [coulombMatrixResidual_def]
  simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, hderiv2]
  have hsum_eq : ∑ l : ι,
      (((R : ℂ)⁻¹ * coulombChargeMatrix frame B c modes i l) +
        (((R : ℂ) ^ 2)⁻¹ * centrifugalMatrix deg i l)) * F R l j =
      (∑ K' ∈ S, channelPotential B (threeBodyPotential frame (coulombPairPotential c))
          (modes i) K' R * ψ K' R) +
        ((hyperEll (deg i) * (hyperEll (deg i) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 * F R i j := by
    have hdiag_cent : ∑ l : ι, (((R : ℂ) ^ 2)⁻¹ * centrifugalMatrix deg i l) * F R l j =
        ((hyperEll (deg i) * (hyperEll (deg i) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 * F R i j := by
      rw [Finset.sum_eq_single i]
      · rw [centrifugalMatrix_apply_same, div_eq_mul_inv]; ring
      · intro l _ hli; rw [centrifugalMatrix_apply_ne deg hli.symm, mul_zero, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [add_mul, Finset.sum_add_distrib, hdiag_cent]
    rw [Finset.sum_image (fun a _ b _ hab ↦ hmodes hab)]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hψ_eq l, coulombChargeMatrix_apply]
    have hpot_eq : threeBodyPotential frame (coulombPairPotential c) =
        threeBodyCoulombPotential frame c :=
      funext fun X ↦ (threeBodyCoulombPotential_def frame c X).symm
    change (R : ℂ)⁻¹ * coulombChargeEntry frame B c (modes i) (modes l) * F R l j =
      channelPotential B (threeBodyPotential frame (coulombPairPotential c))
        (modes i) (modes l) R * F R l j
    rw [hpot_eq, channelPotential_threeBodyCoulombPotential frame B c (modes i) (modes l) hR]
  rw [hsum_eq, ← hdeg i, div_eq_mul_inv]
  rw [div_eq_mul_inv] at hproj
  linear_combination hproj

/-! ### 2. $L^2(S^5)$ Coulomb integrability and infinite-series `Eq. CCE-Coulomb` -/

/-- Square-integrability of $1 / \|\bm{x}\|$ over the unit hypersphere $S^5$. -/
theorem memLp_inv_jacobiX_two :
    MemLp (fun u : HyperSphere ↦ (‖jacobiX (u : ConfigSpace)‖)⁻¹) 2 hyperSphereMeasure := by
  have hint : Integrable (fun u : HyperSphere ↦ ‖(‖jacobiX (u : ConfigSpace)‖)⁻¹‖ ^ (2 : ℝ))
      hyperSphereMeasure := by
    refine integrable_inv_jacobiX_sq_on_sphere.congr (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), Real.rpow_two]
  have hm : MemLp
      (fun u : HyperSphere ↦ ‖(‖jacobiX (u : ConfigSpace)‖)⁻¹‖ ^ (2 : ℝ≥0∞).toReal)
      ((2 : ℝ≥0∞) / 2) hyperSphereMeasure := by
    rw [ENNReal.div_self (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    exact memLp_one_iff_integrable.mpr hint
  exact (memLp_norm_rpow_iff integrable_inv_jacobiX_on_sphere.aestronglyMeasurable
    (by norm_num) (by norm_num)).mp hm

/-- Square-integrability of $1 / \cos \alpha_\beta(\hat X)$ over $S^5$ for every Jacobi frame and
channel $\beta \in \{0, 1, 2\}$. -/
theorem memLp_inv_cos_hyperangle_two (frame : JacobiFrame) (β : Fin 3) :
    MemLp
      (fun u : HyperSphere ↦ (Real.cos (hyperangle (jacobiXβ frame β u) (jacobiYβ frame β u)))⁻¹)
      2 hyperSphereMeasure := by
  let rotSphere : HyperSphere → HyperSphere :=
    Subtype.map (frame.rot β) fun x hx ↦ by simpa using hx
  have hmp : MeasurePreserving rotSphere hyperSphereMeasure hyperSphereMeasure :=
    ⟨(frame.rot β).continuous.measurable.subtype_map _, by
      dsimp only [rotSphere]
      rw [hyperSphereMeasure_def,
        LinearIsometryEquiv.map_toSphere (frame.rot β) (volume : Measure ConfigSpace),
        (frame.rot β).measurePreserving.map_eq]⟩
  have hcongr : (fun u : HyperSphere ↦
        (Real.cos (hyperangle (jacobiXβ frame β u) (jacobiYβ frame β u)))⁻¹) =
      fun u : HyperSphere ↦ (‖jacobiX (rotSphere u : ConfigSpace)‖)⁻¹ := by
    ext u; rw [(cos_sin_hyperangle_on_sphere frame β u).1, jacobiXβ_def]; rfl
  rw [hcongr]
  exact memLp_inv_jacobiX_two.comp_measurePreserving hmp

/-- Square-integrability on $S^5$ of the three-body Coulomb potential $X \mapsto V(R \hat X)$ at
any hyperradius $R > 0$. -/
theorem memLp_threeBodyCoulombPotential_two (frame : JacobiFrame) (c : Fin 3 → ℝ)
    {R : ℝ} (hR : 0 < R) :
    MemLp (fun u : HyperSphere ↦ threeBodyCoulombPotential frame c (R • (u : ConfigSpace)))
      2 hyperSphereMeasure := by
  have heq : (fun u : HyperSphere ↦ threeBodyCoulombPotential frame c (R • (u : ConfigSpace))) =
      fun u : HyperSphere ↦ ∑ β : Fin 3, ((c β / R : ℝ) : ℂ) *
        ((Real.cos (hyperangle (jacobiXβ frame β u) (jacobiYβ frame β u)))⁻¹ : ℂ) := by
    ext u; rw [threeBodyCoulombPotential_def, threeBodyPotential_def]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [coulombPairPotential_apply, jacobiXβ_smul, norm_smul, Real.norm_of_nonneg hR.le,
      ← (cos_sin_hyperangle_on_sphere frame β u).1]
    push_cast; ring
  rw [heq]
  have hterm : ∀ β : Fin 3, MemLp (fun u : HyperSphere ↦ ((c β / R : ℝ) : ℂ) *
      ((Real.cos (hyperangle (jacobiXβ frame β u) (jacobiYβ frame β u)) : ℂ)⁻¹))
      2 hyperSphereMeasure := fun β ↦ by
    have hm := (memLp_inv_cos_hyperangle_two frame β).const_mul (c β / R)
    refine hm.of_le ?_ (Eventually.of_forall fun u ↦ ?_)
    · have haes := Complex.continuous_ofReal.comp_aestronglyMeasurable
        (memLp_inv_cos_hyperangle_two frame β).aestronglyMeasurable
      exact (haes.const_mul ((c β / R : ℝ) : ℂ)).congr (Eventually.of_forall fun u ↦ by
        simp [Complex.ofReal_inv])
    · rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real, mul_comm]
  rw [show (fun u : HyperSphere ↦ ∑ β : Fin 3, ((c β / R : ℝ) : ℂ) *
      ((Real.cos (hyperangle (jacobiXβ frame β u) (jacobiYβ frame β u)) : ℂ)⁻¹)) =
      (fun u : HyperSphere ↦
        ((c 0 / R : ℝ) : ℂ) *
          ((Real.cos (hyperangle (jacobiXβ frame 0 u) (jacobiYβ frame 0 u)) : ℂ)⁻¹)) +
      (fun u : HyperSphere ↦
        ((c 1 / R : ℝ) : ℂ) *
          ((Real.cos (hyperangle (jacobiXβ frame 1 u) (jacobiYβ frame 1 u)) : ℂ)⁻¹)) +
      (fun u : HyperSphere ↦
        ((c 2 / R : ℝ) : ℂ) *
          ((Real.cos (hyperangle (jacobiXβ frame 2 u) (jacobiYβ frame 2 u)) : ℂ)⁻¹)) from
      funext fun u ↦ Fin.sum_univ_three _]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

/-- **Infinite-series $L^2(S^5)$ Coulomb coupling expansion**: for any
$\varphi \in L^2(S^5; \mathbb{C})$ and $R > 0$, the three-body Coulomb potential coupling integral
expands unconditionally as the convergent infinite series
$$\int_{S^5} Y_K^*(\hat X) V_{\mathrm{Coul}}(R\hat X)\varphi(\hat X)\,d\hat X =
\sum_{K'=0}^{\infty} \frac{C_{K, K'}}{R}\,\langle Y_{K'}, \varphi \rangle_{L^2(S^5)}.$$ -/
theorem integral_star_Y_mul_threeBodyCoulomb_hasSum
    (frame : JacobiFrame) (c : Fin 3 → ℝ) {R : ℝ} (hR : 0 < R)
    (φ : Lp ℂ 2 hyperSphereMeasure) (K : ℕ) :
    HasSum
      (fun K' : ℕ ↦
        ((R : ℂ)⁻¹ * coulombChargeEntry frame completeHypersphericalHarmonics c K K') *
          ⟪completeHypersphericalHilbertBasis K', φ⟫_ℂ)
      (∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y K u) *
        threeBodyCoulombPotential frame c (R • (u : ConfigSpace)) * φ u
          ∂hyperSphereMeasure) := by
  have hsum := integral_star_Y_mul_potential_hasSum (threeBodyCoulombPotential frame c)
    (memLp_threeBodyCoulombPotential_two frame c hR) φ K
  refine hsum.congr_fun fun K' ↦ ?_
  rw [channelPotential_threeBodyCoulombPotential frame completeHypersphericalHarmonics c K K' hR]

/-- **Infinite-series coupled-channel Coulomb radial Schrödinger equation (`Eq. CCE-Coulomb`)**:
for any three-body wave function $\Psi$ whose $S^5$-slice $(PR)^{5/2}\Psi(R\hat X)$ belongs to
$L^2(S^5; \mathbb{C})$ with hyperspherical coefficients $\psi_{K'}(R)$ and whose $Y_K$-projected
kinetic operator is the limit of its finite-mode partial sums, the full infinite Coulomb coupling
series converges and satisfies
$$-\psi_K''(R) + \left(\frac{\ell_{k(K)}(\ell_{k(K)} + 1)}{R^2} - P^2\right)\psi_K(R) =
-\frac{1}{R}\sum_{K'=0}^{\infty} C_{K, K'}\,\psi_{K'}(R).$$ -/
theorem threeBodyCoulomb_infinite_eq_coupledChannel
    (frame : JacobiFrame) (c : Fin 3 → ℝ) (Ψ : ConfigSpace → ℂ) (ψ : ℕ → ℝ → ℂ)
    {P R : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hψ : ∀ K' : ℕ, ContDiffAt ℝ 2 (ψ K') R)
    (φ : Lp ℂ 2 hyperSphereMeasure)
    (hφ_coeff : ∀ K' : ℕ, ⟪completeHypersphericalHilbertBasis K', φ⟫_ℂ = ψ K' R)
    (hΨ_L2 : (fun u : HyperSphere ↦
      ((P : ℂ) ^ ((5 : ℂ) / 2)) * ((R : ℂ) ^ ((5 : ℂ) / 2)) *
        Ψ (R • (u : ConfigSpace))) =ᵐ[hyperSphereMeasure] φ)
    (K : ℕ)
    (hLap_int : Integrable (fun u : HyperSphere ↦
      star (completeHypersphericalHarmonics.Y K u) *
        (-Laplacian.laplacian Ψ (R • (u : ConfigSpace)))) hyperSphereMeasure)
    (hLap_lim : Tendsto (fun N : ℕ ↦
      ∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y K u) *
        (-Laplacian.laplacian
          (hypersphericalWave completeHypersphericalHarmonics (Finset.range N) ψ P)
          (R • (u : ConfigSpace))) ∂hyperSphereMeasure)
      atTop (𝓝 (∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y K u) *
        (-Laplacian.laplacian Ψ (R • (u : ConfigSpace))) ∂hyperSphereMeasure)))
    (hGal : ∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y K u) *
      (threeBodyHamiltonian frame (coulombPairPotential c) Ψ (R • (u : ConfigSpace)) -
        (P : ℂ) ^ 2 * Ψ (R • (u : ConfigSpace))) ∂hyperSphereMeasure = 0) :
    Summable (fun K' : ℕ ↦
      ((R : ℂ)⁻¹ * coulombChargeEntry frame completeHypersphericalHarmonics c K K') *
        ψ K' R) ∧
    -deriv (deriv (ψ K)) R +
      (((hyperEll (completeHypersphericalHarmonics.deg K) *
          (hyperEll (completeHypersphericalHarmonics.deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 -
        (P : ℂ) ^ 2) * ψ K R =
      - ∑' K' : ℕ,
        ((R : ℂ)⁻¹ * coulombChargeEntry frame completeHypersphericalHarmonics c K K') *
          ψ K' R := by
  have hV : MemLp (fun u : HyperSphere ↦
      threeBodyPotential frame (coulombPairPotential c) (R • (u : ConfigSpace)))
      2 hyperSphereMeasure := by
    simpa only [← threeBodyCoulombPotential_def] using
      memLp_threeBodyCoulombPotential_two frame c hR
  have hres := threeBodySchrodinger_infinite_eq_coupledChannel frame Ψ ψ
    (coulombPairPotential c) hP hR hψ φ hφ_coeff hΨ_L2 hV K hLap_int hLap_lim hGal
  have hcongr : (fun K' : ℕ ↦
      channelPotential completeHypersphericalHarmonics
        (threeBodyPotential frame (coulombPairPotential c)) K K' R * ψ K' R) =
      fun K' : ℕ ↦
        ((R : ℂ)⁻¹ * coulombChargeEntry frame completeHypersphericalHarmonics c K K') *
          ψ K' R := funext fun K' ↦ by
    rw [show threeBodyPotential frame (coulombPairPotential c) =
        threeBodyCoulombPotential frame c from
      funext fun X ↦ (threeBodyCoulombPotential_def frame c X).symm,
      channelPotential_threeBodyCoulombPotential frame completeHypersphericalHarmonics c K K' hR]
  simpa only [hcongr] using hres

/-- **Non-vacuity witness** for the infinite-series $L^2(S^5)$ Coulomb coupling expansion
`integral_star_Y_mul_threeBodyCoulomb_hasSum`: on the canonical Jacobi frame with unit charges
$c_\beta = 1$ and the constant nonvanishing state $\varphi = 1 \in L^2(S^5)$, the full Coulomb
potential lies in $L^2(S^5)$ and its $S^5$ projection expands as a convergent infinite series. -/
theorem exists_nonzero_threeBodyCoulomb_infinite_hasSum {R : ℝ} (hR : 0 < R) :
    let c : Fin 3 → ℝ := fun _ ↦ 1
    let φcont : C(HyperSphere, ℂ) := ⟨fun _ ↦ 1, continuous_const⟩
    let φ : Lp ℂ 2 hyperSphereMeasure := ContinuousMap.toLp 2 hyperSphereMeasure ℂ φcont
    MemLp (fun u : HyperSphere ↦
      threeBodyCoulombPotential canonicalJacobiFrame c (R • (u : ConfigSpace)))
      2 hyperSphereMeasure ∧
    φ ≠ 0 ∧
    HasSum
      (fun K' : ℕ ↦
        ((R : ℂ)⁻¹ * coulombChargeEntry canonicalJacobiFrame completeHypersphericalHarmonics c
          0 K') * ⟪completeHypersphericalHilbertBasis K', φ⟫_ℂ)
      (∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y 0 u) *
        threeBodyCoulombPotential canonicalJacobiFrame c (R • (u : ConfigSpace)) * φ u
          ∂hyperSphereMeasure) := by
  intro c φcont φ
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hφ_eq : ContinuousMap.toLp 2 hyperSphereMeasure ℂ φcont = 0 := h0
    have hpt : (φcont : HyperSphere → ℂ) = 0 := by
      have hae : (φcont : HyperSphere → ℂ) =ᵐ[hyperSphereMeasure] 0 :=
        (φcont.coeFn_toLp (p := 2) (𝕜 := ℂ) hyperSphereMeasure).symm.trans
          (hφ_eq ▸ Lp.coeFn_zero ℂ 2 hyperSphereMeasure)
      exact Continuous.ae_eq_iff_eq hyperSphereMeasure φcont.continuous continuous_zero |>.mp hae
    let u₀ : HyperSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hval := congrFun hpt u₀
    simp [φcont] at hval
  exact ⟨memLp_threeBodyCoulombPotential_two canonicalJacobiFrame c hR, hφ_ne,
    integral_star_Y_mul_threeBodyCoulomb_hasSum canonicalJacobiFrame c hR φ 0⟩

private lemma quadratic_profile_contDiff_deriv2_cm (a b : ℂ) (R : ℝ) :
    ContDiff ℝ 2 (fun r : ℝ ↦ a + (1 / 2 : ℂ) * b * (((r - R : ℝ) : ℂ) * ((r - R : ℝ) : ℂ))) ∧
    deriv (deriv (fun r : ℝ ↦ a + (1 / 2 : ℂ) * b * (((r - R : ℝ) : ℂ) * ((r - R : ℝ) : ℂ)))) R =
      b := by
  let q : ℝ → ℂ := fun r ↦ a + (1 / 2 : ℂ) * b * (((r - R : ℝ) : ℂ) * ((r - R : ℝ) : ℂ))
  have hg : ContDiff ℝ 2 (fun r : ℝ ↦ ((r - R : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)
  have hcd : ContDiff ℝ 2 q := contDiff_const.add (contDiff_const.mul (hg.mul hg))
  have hd1 : ∀ t : ℝ, HasDerivAt q (b * ((t - R : ℝ) : ℂ)) t := fun t ↦ by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hdiff : (fun h : ℝ ↦ q (t + h) - q t - h • (b * ((t - R : ℝ) : ℂ))) =
        fun h : ℝ ↦ ((1 / 2 : ℂ) * b) * ((h : ℂ) * (h : ℂ)) := by
      ext h; dsimp [q]; push_cast; ring
    rw [hdiff]
    have ho : (fun h : ℝ ↦ (h : ℂ) * (h : ℂ)) =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
      rw [mem_ball_zero_iff] at hh
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
    exact ho.const_mul_left ((1 / 2 : ℂ) * b)
  have hd_eq : deriv q = fun t : ℝ ↦ b * ((t - R : ℝ) : ℂ) := funext fun t ↦ (hd1 t).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ b * ((t - R : ℝ) : ℂ)) b R := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hdiff : (fun h : ℝ ↦ b * ((R + h - R : ℝ) : ℂ) - b * ((R - R : ℝ) : ℂ) - h • b) =
        fun _ : ℝ ↦ (0 : ℂ) := by
      ext h; simp only [Complex.real_smul]; push_cast; ring
    rw [hdiff]
    exact Asymptotics.isLittleO_zero _ _
  exact ⟨hcd, by rw [hd_eq, hd2.deriv]⟩

/-- **Non-vacuity witness** for the infinite-series coupled-channel Coulomb radial Schrödinger
equation `threeBodyCoulomb_infinite_eq_coupledChannel` (`Eq. CCE-Coulomb`): for any `P > 0`,
`R > 0`, and nonzero Coulomb charges `c = ![1, 0, 0]`, there exist a wave function `Ψ`, radial
profiles `ψ` with `ψ 0 R = 1 ≠ 0`, and `φ ≠ 0` in `L^2(S^5)` satisfying every hypothesis of
`threeBodyCoulomb_infinite_eq_coupledChannel` at mode `K = 0` together with its convergent
infinite-series coupled-channel conclusion. -/
theorem exists_nonzero_threeBodyCoulomb_infinite_coupledChannel {P R : ℝ}
    (hP : 0 < P) (hR : 0 < R) :
    let c : Fin 3 → ℝ := ![1, 0, 0]
    ∃ (Ψ : ConfigSpace → ℂ) (ψ : ℕ → ℝ → ℂ) (φ : Lp ℂ 2 hyperSphereMeasure),
      ψ 0 R ≠ 0 ∧
      φ ≠ 0 ∧
      (∀ K' : ℕ, ContDiffAt ℝ 2 (ψ K') R) ∧
      (∀ K' : ℕ, ⟪completeHypersphericalHilbertBasis K', φ⟫_ℂ = ψ K' R) ∧
      ((fun u : HyperSphere ↦
        ((P : ℂ) ^ ((5 : ℂ) / 2)) * ((R : ℂ) ^ ((5 : ℂ) / 2)) *
          Ψ (R • (u : ConfigSpace))) =ᵐ[hyperSphereMeasure] φ) ∧
      Integrable (fun u : HyperSphere ↦
        star (completeHypersphericalHarmonics.Y 0 u) *
          (-Laplacian.laplacian Ψ (R • (u : ConfigSpace)))) hyperSphereMeasure ∧
      Tendsto (fun N : ℕ ↦
        ∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y 0 u) *
          (-Laplacian.laplacian
            (hypersphericalWave completeHypersphericalHarmonics (Finset.range N) ψ P)
            (R • (u : ConfigSpace))) ∂hyperSphereMeasure)
        atTop (𝓝 (∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y 0 u) *
          (-Laplacian.laplacian Ψ (R • (u : ConfigSpace))) ∂hyperSphereMeasure)) ∧
      (∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y 0 u) *
        (threeBodyHamiltonian canonicalJacobiFrame (coulombPairPotential c) Ψ
            (R • (u : ConfigSpace)) -
          (P : ℂ) ^ 2 * Ψ (R • (u : ConfigSpace))) ∂hyperSphereMeasure = 0) ∧
      Summable (fun K' : ℕ ↦
        ((R : ℂ)⁻¹ * coulombChargeEntry canonicalJacobiFrame completeHypersphericalHarmonics c
          0 K') * ψ K' R) ∧
      -deriv (deriv (ψ 0)) R +
        (((hyperEll (completeHypersphericalHarmonics.deg 0) *
            (hyperEll (completeHypersphericalHarmonics.deg 0) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 -
          (P : ℂ) ^ 2) * ψ 0 R =
        - ∑' K' : ℕ,
          ((R : ℂ)⁻¹ * coulombChargeEntry canonicalJacobiFrame completeHypersphericalHarmonics c
            0 K') * ψ K' R := by
  intro c
  let B := completeHypersphericalHarmonics
  let b : ℂ :=
    (((hyperEll (B.deg 0) * (hyperEll (B.deg 0) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 - (P : ℂ) ^ 2) +
      (R : ℂ)⁻¹ * coulombChargeEntry canonicalJacobiFrame B c 0 0
  let q0 : ℝ → ℂ := fun r ↦ 1 + (1 / 2 : ℂ) * b * (((r - R : ℝ) : ℂ) * ((r - R : ℝ) : ℂ))
  let ψ : ℕ → ℝ → ℂ := fun K' r ↦ if K' = 0 then q0 r else 0
  let Ψ : ConfigSpace → ℂ := hypersphericalWave B ({0} : Finset ℕ) ψ P
  let φ : Lp ℂ 2 hyperSphereMeasure := completeHypersphericalHilbertBasis 0
  have hquad := quadratic_profile_contDiff_deriv2_cm 1 b R
  have hq0_R : q0 R = 1 := by simp [q0]
  have hψ0_eq : ψ 0 = q0 := funext fun r ↦ by simp [ψ]
  have hψ_ne0 : ∀ K' : ℕ, K' ≠ 0 → ψ K' = 0 := fun K' hK' ↦ funext fun r ↦ by simp [ψ, hK']
  have hψ_cd : ∀ K' : ℕ, ContDiffAt ℝ 2 (ψ K') R := fun K' ↦ by
    by_cases hK' : K' = 0
    · subst hK'; rw [hψ0_eq]; exact hquad.1.contDiffAt
    · rw [hψ_ne0 K' hK']; exact contDiffAt_const
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hn : ‖φ‖ = 0 := by rw [h0, norm_zero]
    have h1 : ‖φ‖ = 1 := completeHypersphericalHilbertBasis.orthonormal.norm_eq_one 0
    linarith
  have hφ_coeff : ∀ K' : ℕ, ⟪completeHypersphericalHilbertBasis K', φ⟫_ℂ = ψ K' R := fun K' ↦ by
    have hor := orthonormal_iff_ite.mp completeHypersphericalHilbertBasis.orthonormal K' 0
    change ⟪completeHypersphericalHilbertBasis K',
      completeHypersphericalHilbertBasis 0⟫_ℂ = _ at hor
    dsimp only [φ]
    rw [hor]
    by_cases hK' : K' = 0
    · subst hK'; simp [ψ, q0]
    · simp [ψ, hK']
  have hΨ_L2 : (fun u : HyperSphere ↦
      ((P : ℂ) ^ ((5 : ℂ) / 2)) * ((R : ℂ) ^ ((5 : ℂ) / 2)) * Ψ (R • (u : ConfigSpace))) =ᵐ[
      hyperSphereMeasure] φ := by
    let Y0 : C(HyperSphere, ℂ) := ⟨B.Y 0, B.continuous 0⟩
    have hcoe : (φ : HyperSphere → ℂ) =ᵐ[hyperSphereMeasure] Y0 := by
      have h1 : φ = ContinuousMap.toLp 2 hyperSphereMeasure ℂ Y0 :=
        completeHypersphericalHilbertBasis_apply 0
      simpa only [h1] using Y0.coeFn_toLp (p := 2) (𝕜 := ℂ) hyperSphereMeasure
    filter_upwards [hcoe] with u hu
    have hnorm : ‖R • (u : ConfigSpace)‖ = R := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp u.2, mul_one, Real.norm_of_nonneg hR.le]
    have hpow : ((P : ℂ) ^ ((5 : ℂ) / 2)) * ((R : ℂ) ^ ((5 : ℂ) / 2)) *
        ((P * R : ℂ) ^ (-(5 : ℂ) / 2)) = 1 := by
      have hP0 : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
      have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have hmul : ((P * R : ℂ) ^ (-(5 : ℂ) / 2)) =
          ((P : ℂ) ^ (-(5 : ℂ) / 2)) * ((R : ℂ) ^ (-(5 : ℂ) / 2)) := by
        rw [Complex.mul_cpow_ofReal_nonneg hP.le hR.le]
      rw [hmul]
      calc ((P : ℂ) ^ ((5 : ℂ) / 2)) * ((R : ℂ) ^ ((5 : ℂ) / 2)) *
            (((P : ℂ) ^ (-(5 : ℂ) / 2)) * ((R : ℂ) ^ (-(5 : ℂ) / 2)))
          = (((P : ℂ) ^ ((5 : ℂ) / 2)) * ((P : ℂ) ^ (-(5 : ℂ) / 2))) *
              (((R : ℂ) ^ ((5 : ℂ) / 2)) * ((R : ℂ) ^ (-(5 : ℂ) / 2))) := by ring
        _ = 1 * 1 := by
            rw [← Complex.cpow_add _ _ hP0, ← Complex.cpow_add _ _ hR0]
            norm_num
        _ = 1 := one_mul 1
    dsimp only [Ψ]
    rw [hypersphericalWave_def, hnorm, unitSphereProj_smul hR u, Finset.sum_singleton, hψ0_eq,
      hq0_R, one_mul, ← mul_assoc, hpow, one_mul, hu]
    rfl
  have hLap_int : Integrable (fun u : HyperSphere ↦
      star (B.Y 0 u) * (-Laplacian.laplacian Ψ (R • (u : ConfigSpace)))) hyperSphereMeasure := by
    let cLap : ℂ := -(((P : ℂ) ^ (-(5 : ℂ) / 2)) * ((R : ℂ) ^ (-(5 : ℂ) / 2)) *
      (b - ((hyperEll (B.deg 0) * (hyperEll (B.deg 0) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2))
    have hcongr : (fun u : HyperSphere ↦
        star (B.Y 0 u) * (-Laplacian.laplacian Ψ (R • (u : ConfigSpace)))) =
        fun u : HyperSphere ↦ cLap * (star (B.Y 0 u) * B.Y 0 u) := by
      ext u
      set X : ConfigSpace := R • (u : ConfigSpace)
      have hX_norm : ‖X‖ = R := by
        rw [norm_smul, mem_sphere_zero_iff_norm.mp u.2, mul_one, Real.norm_of_nonneg hR.le]
      have hX_ne : X ≠ 0 := norm_pos_iff.mp (hX_norm ▸ hR)
      obtain ⟨hcd, hlap⟩ := radialMode_laplacian B 0 hX_ne (hX_norm ▸ hψ_cd 0)
      have hwave_eq : Ψ =ᶠ[𝓝 X] ((P : ℂ) ^ (-(5 : ℂ) / 2)) •
          (fun y : ConfigSpace ↦ ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ 0 ‖y‖ *
            B.Y 0 (unitSphereProj y)) := by
        filter_upwards [isOpen_ne.mem_nhds hX_ne] with y hy
        dsimp only [Ψ]
        rw [hypersphericalWave_def, Finset.sum_singleton,
          Complex.mul_cpow_ofReal_nonneg hP.le (norm_nonneg y)]
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hlapΨ : Laplacian.laplacian Ψ X =
          ((P : ℂ) ^ (-(5 : ℂ) / 2)) * ((R : ℂ) ^ (-(5 : ℂ) / 2)) *
            (b - ((hyperEll (B.deg 0) * (hyperEll (B.deg 0) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2) *
            B.Y 0 u := by
        rw [(laplacian_congr_nhds hwave_eq).eq_of_nhds,
          laplacian_smul ((P : ℂ) ^ (-(5 : ℂ) / 2)) hcd, smul_eq_mul, hlap,
          hX_norm, unitSphereProj_smul hR u, hψ0_eq, hquad.2, hq0_R, mul_one]
        ring
      rw [hlapΨ]
      dsimp only [cLap]; ring
    rw [hcongr]
    exact (((B.continuous 0).star.mul (B.continuous 0)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul cLap
  have hwave_range : ∀ N : ℕ, 1 ≤ N →
      hypersphericalWave B (Finset.range N) ψ P = Ψ := fun N hN ↦ by
    ext X
    dsimp only [Ψ]
    rw [hypersphericalWave_def, hypersphericalWave_def, Finset.sum_singleton]
    congr 1
    have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
    rw [Finset.sum_eq_single 0 (fun K' _ hK' ↦ by simp [ψ, hK']) (fun h ↦ absurd h0 h)]
  have hLap_lim : Tendsto (fun N : ℕ ↦
      ∫ u : HyperSphere, star (B.Y 0 u) *
        (-Laplacian.laplacian (hypersphericalWave B (Finset.range N) ψ P)
          (R • (u : ConfigSpace))) ∂hyperSphereMeasure)
      atTop (𝓝 (∫ u : HyperSphere, star (B.Y 0 u) *
        (-Laplacian.laplacian Ψ (R • (u : ConfigSpace))) ∂hyperSphereMeasure)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    rw [hwave_range N hN]
  have hGal : ∫ u : HyperSphere, star (B.Y 0 u) *
      (threeBodyHamiltonian canonicalJacobiFrame (coulombPairPotential c) Ψ
          (R • (u : ConfigSpace)) -
        (P : ℂ) ^ 2 * Ψ (R • (u : ConfigSpace))) ∂hyperSphereMeasure = 0 := by
    have hV_int : Integrable (fun u : HyperSphere ↦
        threeBodyPotential canonicalJacobiFrame (coulombPairPotential c)
          (R • (u : ConfigSpace))) hyperSphereMeasure := by
      simpa only [← threeBodyCoulombPotential_def] using
        integrable_threeBodyCoulombPotential_on_sphere canonicalJacobiFrame c hR
    have hS := integral_star_Y_mul_schrodinger_eq B ({0} : Finset ℕ) ψ
      (threeBodyPotential canonicalJacobiFrame (coulombPairPotential c))
      hP hR (fun K' _ ↦ hψ_cd K') hV_int (Finset.mem_singleton_self 0)
    have hcongr : (fun u : HyperSphere ↦ star (B.Y 0 u) *
        (threeBodyHamiltonian canonicalJacobiFrame (coulombPairPotential c) Ψ
            (R • (u : ConfigSpace)) -
          (P : ℂ) ^ 2 * Ψ (R • (u : ConfigSpace)))) =
        fun u : HyperSphere ↦ star (B.Y 0 u) *
          (-Laplacian.laplacian Ψ (R • (u : ConfigSpace)) +
            (threeBodyPotential canonicalJacobiFrame (coulombPairPotential c)
                (R • (u : ConfigSpace)) - (P : ℂ) ^ 2) * Ψ (R • (u : ConfigSpace))) := by
      ext u; rw [threeBodyHamiltonian_def]; ring
    rw [hcongr, hS, Finset.sum_singleton, hψ0_eq, hquad.2, hq0_R, mul_one, mul_one,
      show threeBodyPotential canonicalJacobiFrame (coulombPairPotential c) =
          threeBodyCoulombPotential canonicalJacobiFrame c from
        funext fun X ↦ (threeBodyCoulombPotential_def canonicalJacobiFrame c X).symm,
      channelPotential_threeBodyCoulombPotential canonicalJacobiFrame B c 0 0 hR]
    dsimp only [b]
    rw [show -((((hyperEll (B.deg 0) * (hyperEll (B.deg 0) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 -
          (P : ℂ) ^ 2) + (R : ℂ)⁻¹ * coulombChargeEntry canonicalJacobiFrame B c 0 0) +
        (((hyperEll (B.deg 0) * (hyperEll (B.deg 0) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 -
          (P : ℂ) ^ 2) + (R : ℂ)⁻¹ * coulombChargeEntry canonicalJacobiFrame B c 0 0 = 0 by ring,
      mul_zero]
  obtain ⟨hsumm, heq⟩ := threeBodyCoulomb_infinite_eq_coupledChannel canonicalJacobiFrame c Ψ ψ
    hP hR hψ_cd φ hφ_coeff hΨ_L2 0 hLap_int hLap_lim hGal
  exact ⟨Ψ, ψ, φ, by simp [ψ, q0], hφ_ne, hψ_cd, hφ_coeff, hΨ_L2, hLap_int, hLap_lim, hGal,
    hsumm, heq⟩

end Papers.arxiv_2206_07374
