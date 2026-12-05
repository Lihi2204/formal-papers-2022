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
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Three-Body Coulomb Potential $S^5$ Integrability and Charge Matrix Reduction

Formalization under standard Lean axioms of the $S^5$ integrability of pair Coulomb potentials,
the charge matrix reduction $V_{K,K'}(R) = C_{K,K'}/R$, Hermiticity of the Coulomb charge matrix
$\mathbb{C}$, and the $S^5$-Galerkin coupled-channel matrix ODE reduction from Section 3 of
S. L. Yakovlev, *Wave function asymptotics for scattering of three particles with Coulomb
interaction* (`arXiv:2206.07374`).

## Main declarations

* `integrable_inv_jacobiX_on_sphere`, `integrable_inv_jacobiX_sq_on_sphere`,
  `integrable_inv_cos_hyperangle`, `integrable_threeBodyCoulombPotential_on_sphere`.
* `channelPotential_threeBodyCoulombPotential`, `coulombChargeMatrix_isHermitian`,
  `threeBodyCoulomb_eq_coulombMatrixResidual`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 231–277):
  - Pair Coulomb potential and $S^5$ integrability (`Eq. C-KK`):
    `integrable_inv_cos_hyperangle`, `integrable_threeBodyCoulombPotential_on_sphere`,
    `channelPotential_threeBodyCoulombPotential`.
  - Coupled-channel Coulomb matrix ODE (`Eqs. CCE-Coulomb`, `CCE-Matr`):
    `coulombChargeMatrix_isHermitian`, `threeBodyCoulomb_eq_coulombMatrixResidual`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Matrix.Norms.Frobenius Real Topology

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
  rw [coulombChargeMatrix_apply, coulombChargeMatrix_apply, coulombChargeEntry_def,
    coulombChargeEntry_def, Complex.star_def, map_sum]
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

end Papers.arxiv_2206_07374
