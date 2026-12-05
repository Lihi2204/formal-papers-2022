module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loc H. Nguyen, Huong T. Vu, "Reconstructing
   a space-dependent source term via the quasi-reversibility method", arXiv:2210.09112,
   https://arxiv.org/abs/2210.09112, DOI: https://doi.org/10.1090/conm/784/15755. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Papers.arxiv_2210_09112.CarlemanEstimate

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Unweighted $H^1(\Omega)^N$ Carleman Coercivity for Coupled Second-Order Elliptic Systems

Formalization of the unweighted $H^1(\Omega)$ and $H^1(\Omega)^N$ coercivity estimates on
$W_0^{2,2}(\Omega)$ and $H_0^2(\Omega; \mathbb{C})^N$ for coupled second-order elliptic systems
with essentially bounded lower-order coefficients on bounded open domains
$\Omega \subset \mathbb{R}^d$, deduced from the global Carleman inequality in
`Papers.arxiv_2210_09112.CarlemanEstimate` and used in Section 4 of
Loc H. Nguyen and Huong T. T. Vu,
*Reconstructing a space-dependent source term via the quasi-reversibility method*
(arXiv:2210.09112), proved purely under standard Lean axioms.

## Main declarations

* **Scalar unweighted $H^1(\Omega)$ coercivity**:
  * `Papers.arxiv_2210_09112.carlemanCoercivityConst`,
    `Papers.arxiv_2210_09112.carlemanCoercivityConst_pos`: explicit Carleman coercivity constant
    $C_{\mathrm{Carl}}(R, M_0, M_1) > 0$.
  * `Papers.arxiv_2210_09112.norm_lowerOrder_sq_le_of_wkpWeakLaplacian_sub_ae_le`,
    `Papers.arxiv_2210_09112.exists_carlemanCoercivityConst_of_isBounded`: unweighted
    $H^1(\Omega)$ coercivity on `TauCeti.Wkp0 volume Ω 2 2` under lower-order perturbations.
* **Vector-valued complex $H^1(\Omega)^N$ coercivity**:
  * `Papers.arxiv_2210_09112.ComplexH02`, `Papers.arxiv_2210_09112.ComplexH02Vec`,
    `Papers.arxiv_2210_09112.ComplexH1Vec`, `Papers.arxiv_2210_09112.ComplexL2Vec`:
    complex-valued Sobolev and Lebesgue product spaces represented via real and imaginary parts.
  * `Papers.arxiv_2210_09112.complexH02VecLowerOrder1`,
    `Papers.arxiv_2210_09112.complexH02VecLowerOrder1_apply`: componentwise order-lowering
    inclusion $H_0^2(\Omega; \mathbb{C})^N \toL[\mathbb{R}] H^1(\Omega; \mathbb{C})^N$.
  * `Papers.arxiv_2210_09112.norm_complexH02VecLowerOrder1_sq_le`,
    `Papers.arxiv_2210_09112.exists_complexCarlemanCoercivityConst_of_isBounded`:
    $N$-component complex vector-valued $H^1(\Omega)^N$ coercivity for coupled systems.

## Source correspondence

Corresponds to `LocNguyenR1.tex` (Section 4, lines 564–668).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian Topology

namespace Papers.arxiv_2210_09112

/-! ### Section 4: Lower-Order Absorption, $H^1(\Omega)$ Coercivity, and Vector Lifting -/

section Coercivity

private def piLp2Map1L {ι : Type*} [Fintype ι] {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) :
    PiLp 2 (fun _ : ι ↦ X) →L[ℝ] PiLp 2 (fun _ : ι ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ T (u i)
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add T (u i) (v i)
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ map_smul T c (u i) }
    1
    fun u ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg u)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hT (u i)) 2

private theorem piLp2Map1L_apply {ι : Type*} [Fintype ι] {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (u : PiLp 2 (fun _ : ι ↦ X)) (i : ι) :
    piLp2Map1L T hT u i = T (u i) := rfl

private theorem norm_piLp2Map1L_le {ι : Type*} [Fintype ι] {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (u : PiLp 2 (fun _ : ι ↦ X)) :
    ‖piLp2Map1L T hT u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hT (u i)) 2

private theorem integrable_exp_mul_norm_sq {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {xmin R lam : ℝ} (hlam : 0 ≤ lam)
    (hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), xmin ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ xmin + R)
    {G : Type*} [NormedAddCommGroup G]
    (g : Lp G 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ Real.exp (2 * carlemanPhase hd xmin lam x) * ‖g x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hg_sq := (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).1 (Lp.memLp g)
  refine (hg_sq.const_mul (Real.exp (2 * lam * (R + R ^ 2)))).mono'
    ((((Real.contDiff_exp.comp (contDiff_const.mul
      (contDiff_carlemanPhase hd xmin lam (n := 1)))).continuous).aestronglyMeasurable).mul
      ((Lp.memLp g).aestronglyMeasurable.norm.pow 2)) ?_
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  refine ae_of_all _ fun x hx ↦ ?_
  obtain ⟨hx1, hx2⟩ := hslab x hx
  have hhi : Real.exp (2 * carlemanPhase hd xmin lam x) ≤ Real.exp (2 * lam * (R + R ^ 2)) :=
    Real.exp_le_exp.mpr (by linarith [carlemanPhase_le hd hlam hx1 hx2])
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right hhi (sq_nonneg _)

private theorem norm_sq_le_integral_exp_mul_norm_sq {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {xmin R lam : ℝ} (hlam : 0 ≤ lam)
    (hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), xmin ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ xmin + R)
    {G : Type*} [NormedAddCommGroup G]
    (g : Lp G 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖g‖ ^ 2 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Real.exp (2 * carlemanPhase hd xmin lam x) * ‖g x‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq g]
  refine integral_mono_ae
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).1 (Lp.memLp g))
    (integrable_exp_mul_norm_sq hd Ω hlam hslab g) ?_
  rw [EventuallyLE, ae_restrict_iff' Ω.isOpen.measurableSet]
  refine ae_of_all _ fun x hx ↦ ?_
  have hlo : 1 ≤ Real.exp (2 * carlemanPhase hd xmin lam x) :=
    Real.one_le_exp (mul_nonneg zero_le_two (carlemanPhase_nonneg hd hlam (hslab x hx).1))
  nlinarith [sq_nonneg ‖g x‖]

private theorem integral_exp_mul_norm_sq_le {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {xmin R lam : ℝ} (hlam : 0 ≤ lam)
    (hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), xmin ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ xmin + R)
    {G : Type*} [NormedAddCommGroup G]
    (g : Lp G 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Real.exp (2 * carlemanPhase hd xmin lam x) * ‖g x‖ ^ 2 ≤
      Real.exp (2 * lam * (R + R ^ 2)) * ‖g‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq g, ← integral_const_mul]
  refine integral_mono_ae (integrable_exp_mul_norm_sq hd Ω hlam hslab g)
    (((memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).1
      (Lp.memLp g)).const_mul _) ?_
  rw [EventuallyLE, ae_restrict_iff' Ω.isOpen.measurableSet]
  refine ae_of_all _ fun x hx ↦ ?_
  obtain ⟨hx1, hx2⟩ := hslab x hx
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [carlemanPhase_le hd hlam hx1 hx2])) (sq_nonneg _)

/-- Explicit unweighted $H^1(\Omega)$ coercivity constant for second-order elliptic operators
with lower-order bounds $(M_0, M_1)$ on a slab of width $R$. -/
def carlemanCoercivityConst (R M₀ M₁ : ℝ) : ℝ :=
  let C₀ := carlemanTestConst R
  let lam := max 1 (max (6 * C₀ * M₀ ^ 2 + 2) (6 * C₀ * M₁ ^ 2 + 2))
  3 * C₀ * Real.exp (2 * lam * (R + R ^ 2))

/-- Positivity of `carlemanCoercivityConst`. -/
theorem carlemanCoercivityConst_pos (R M₀ M₁ : ℝ) : 0 < carlemanCoercivityConst R M₀ M₁ := by
  unfold carlemanCoercivityConst
  have hC0 := carlemanTestConst_pos R
  have hexp := Real.exp_pos (2 * max 1 (max (6 * carlemanTestConst R * M₀ ^ 2 + 2)
    (6 * carlemanTestConst R * M₁ ^ 2 + 2)) * (R + R ^ 2))
  positivity

/-- Scalar $H^1(\Omega)$ coercivity on $W_0^{2,2}(\Omega)$ under lower-order perturbations:
if $|\Delta_w u(x) - f(x)| \le M_0 |u(x)| + M_1 \|\nabla u(x)\|$ a.e. on $\Omega$, then
$\|u\|_{H^1(\Omega)}^2 \le C_{\mathrm{Carl}}(R, M_0, M_1) \|f\|_{L^2(\Omega)}^2$. -/
theorem norm_lowerOrder_sq_le_of_wkpWeakLaplacian_sub_ae_le {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {xmin R M₀ M₁ : ℝ} (hR : 0 ≤ R)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), xmin ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ xmin + R)
    (u : TauCeti.Wkp0 volume Ω 2 2)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hpde : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖wkpWeakLaplacian (u : TauCeti.Wkp volume Ω 2 2) x - f x‖ ≤
        M₀ * ‖TauCeti.Wkp.value 2 (u : TauCeti.Wkp volume Ω 2 2) x‖ +
          M₁ * ‖TauCeti.Wkp.iteratedGradient 0
            (TauCeti.Wkp.lowerOrder 1 (u : TauCeti.Wkp volume Ω 2 2)) x‖) :
    ‖TauCeti.Wkp.lowerOrder 1 (u : TauCeti.Wkp volume Ω 2 2)‖ ^ 2 ≤
      carlemanCoercivityConst R M₀ M₁ * ‖f‖ ^ 2 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let uw : TauCeti.Wkp volume Ω 2 2 := u
  let u0 := TauCeti.Wkp.value 2 uw
  let u1 := TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uw)
  let Δu := wkpWeakLaplacian uw
  let C₀ := carlemanTestConst R
  let lam := max 1 (max (6 * C₀ * M₀ ^ 2 + 2) (6 * C₀ * M₁ ^ 2 + 2))
  have hlam : 1 ≤ lam := le_max_left _ _
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam
  have hC0 : 0 < C₀ := carlemanTestConst_pos R
  have hcarl := carleman_estimate_wkp0 hd Ω hR hlam hslab u
  let η : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (2 * carlemanPhase hd xmin lam x)
  have hiΔ : Integrable (fun x ↦ η x * (Δu x) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using integrable_exp_mul_norm_sq hd Ω hlam0 hslab Δu
  have hif : Integrable (fun x ↦ η x * (f x) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using integrable_exp_mul_norm_sq hd Ω hlam0 hslab f
  have hiu0 : Integrable (fun x ↦ η x * (u0 x) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using integrable_exp_mul_norm_sq hd Ω hlam0 hslab u0
  have hiu1 : Integrable (fun x ↦ η x * ‖u1 x‖ ^ 2) μ :=
    integrable_exp_mul_norm_sq hd Ω hlam0 hslab u1
  have h3f : Integrable (fun x ↦ 3 * (η x * (f x) ^ 2)) μ := hif.const_mul 3
  have h3u0 : Integrable (fun x ↦ 3 * M₀ ^ 2 * (η x * (u0 x) ^ 2)) μ :=
    hiu0.const_mul (3 * M₀ ^ 2)
  have h3u1 : Integrable (fun x ↦ 3 * M₁ ^ 2 * (η x * ‖u1 x‖ ^ 2)) μ :=
    hiu1.const_mul (3 * M₁ ^ 2)
  have h3fu0 :
      Integrable (fun x ↦ 3 * (η x * (f x) ^ 2) + 3 * M₀ ^ 2 * (η x * (u0 x) ^ 2)) μ :=
    h3f.add h3u0
  have hΔ_sq :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η x * (Δu x) ^ 2) ≤
        (3 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η x * (f x) ^ 2) +
          (3 * M₀ ^ 2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η x * (u0 x) ^ 2) +
          3 * M₁ ^ 2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η x * ‖u1 x‖ ^ 2 := by
    have hpt : ∀ᵐ x ∂μ,
        η x * (Δu x) ^ 2 ≤
          3 * (η x * (f x) ^ 2) + 3 * M₀ ^ 2 * (η x * (u0 x) ^ 2) +
            3 * M₁ ^ 2 * (η x * ‖u1 x‖ ^ 2) := by
      filter_upwards [hpde] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hx
      have htri : |Δu x| ≤ M₀ * |u0 x| + M₁ * ‖u1 x‖ + |f x| := by
        dsimp only [Δu, u0, u1, uw]
        have htri_raw := abs_add_le
          (wkpWeakLaplacian (u : TauCeti.Wkp volume Ω 2 2) x - f x) (f x)
        rw [sub_add_cancel] at htri_raw
        linarith
      have hrhs_nonneg : 0 ≤ M₀ * |u0 x| + M₁ * ‖u1 x‖ + |f x| :=
        add_nonneg (add_nonneg (mul_nonneg hM₀ (abs_nonneg _)) (mul_nonneg hM₁ (norm_nonneg _)))
          (abs_nonneg _)
      have hsq1 : (Δu x) ^ 2 ≤ (M₀ * |u0 x| + M₁ * ‖u1 x‖ + |f x|) ^ 2 := by
        rw [← sq_abs (Δu x)]
        exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hrhs_nonneg]; exact htri)
      have hsq2 : (M₀ * |u0 x| + M₁ * ‖u1 x‖ + |f x|) ^ 2 ≤
          3 * ((M₀ * |u0 x|) ^ 2 + (M₁ * ‖u1 x‖) ^ 2 + |f x| ^ 2) := by
        nlinarith [sq_nonneg (M₀ * |u0 x| - M₁ * ‖u1 x‖),
          sq_nonneg (M₀ * |u0 x| - |f x|), sq_nonneg (M₁ * ‖u1 x‖ - |f x|)]
      rw [mul_pow, mul_pow, sq_abs, sq_abs] at hsq2
      have hmul := mul_le_mul_of_nonneg_left (hsq1.trans hsq2)
        (Real.exp_pos (2 * carlemanPhase hd xmin lam x)).le
      dsimp only [η]; linarith
    calc (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η x * (Δu x) ^ 2)
        ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (3 * (η x * (f x) ^ 2) + 3 * M₀ ^ 2 * (η x * (u0 x) ^ 2) +
              3 * M₁ ^ 2 * (η x * ‖u1 x‖ ^ 2)) :=
          integral_mono_ae hiΔ (h3fu0.add h3u1) hpt
      _ = _ := by
          rw [integral_add h3fu0 h3u1, integral_add h3f h3u0,
            integral_const_mul, integral_const_mul, integral_const_mul]
  have habsorb :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η x * (u0 x) ^ 2) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η x * ‖u1 x‖ ^ 2) ≤
      3 * C₀ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η x * (f x) ^ 2 := by
    have h1_bound : 6 * C₀ * M₀ ^ 2 + 2 ≤ lam := (le_max_left _ _).trans (le_max_right _ _)
    have h2_bound : 6 * C₀ * M₁ ^ 2 + 2 ≤ lam := (le_max_right _ _).trans (le_max_right _ _)
    have hlam_cube : lam ≤ lam ^ 3 := by
      calc lam = lam * 1 := by ring
        _ ≤ lam * lam ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hlam0
        _ = lam ^ 3 := by ring
    have hu0_nonneg : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η x * (u0 x) ^ 2 :=
      integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hu1_nonneg : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η x * ‖u1 x‖ ^ 2 :=
      integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    dsimp only [C₀, uw, u0, u1, Δu, η] at hcarl hΔ_sq ⊢
    nlinarith [mul_nonneg (pow_nonneg hM₀ 2) hu0_nonneg, mul_nonneg (pow_nonneg hM₁ 2) hu1_nonneg]
  have hu0_low : ‖u0‖ ^ 2 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η x * (u0 x) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      norm_sq_le_integral_exp_mul_norm_sq hd Ω hlam0 hslab u0
  have hu1_low : ‖u1‖ ^ 2 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η x * ‖u1 x‖ ^ 2 :=
    norm_sq_le_integral_exp_mul_norm_sq hd Ω hlam0 hslab u1
  have hf_high : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η x * (f x) ^ 2 ≤
      Real.exp (2 * lam * (R + R ^ 2)) * ‖f‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using integral_exp_mul_norm_sq_le hd Ω hlam0 hslab f
  have hH1_norm : ‖TauCeti.Wkp.lowerOrder 1 uw‖ ^ 2 = ‖u0‖ ^ 2 + ‖u1‖ ^ 2 := by
    have hw1 := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (TauCeti.Wkp.lowerOrder 1 uw)
    have hv : W1p.value (TauCeti.Wkp.lowerOrder 1 uw) = u0 := by
      rw [← TauCeti.Wkp.value_one (TauCeti.Wkp.lowerOrder 1 uw), ← TauCeti.Wkp.value_succ 1 uw]
    have hg : W1p.gradient (TauCeti.Wkp.lowerOrder 1 uw) = u1 := by
      rw [← TauCeti.Wkp.iteratedGradient_zero]
    exact hw1.trans (by rw [hv, hg])
  dsimp only [uw] at hH1_norm
  rw [hH1_norm]; unfold carlemanCoercivityConst; dsimp only [C₀, lam] at habsorb hf_high ⊢
  nlinarith

/-- Bounded-domain scalar $H^1(\Omega)$ coercivity on $W_0^{2,2}(\Omega)$. -/
theorem exists_carlemanCoercivityConst_of_isBounded {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {M₀ M₁ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) :
    ∃ C > 0, ∀ (u : TauCeti.Wkp0 volume Ω 2 2)
      (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖wkpWeakLaplacian (u : TauCeti.Wkp volume Ω 2 2) x - f x‖ ≤
          M₀ * ‖TauCeti.Wkp.value 2 (u : TauCeti.Wkp volume Ω 2 2) x‖ +
            M₁ * ‖TauCeti.Wkp.iteratedGradient 0
              (TauCeti.Wkp.lowerOrder 1 (u : TauCeti.Wkp volume Ω 2 2)) x‖) →
      ‖TauCeti.Wkp.lowerOrder 1 (u : TauCeti.Wkp volume Ω 2 2)‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
  obtain ⟨xmin, R, hR, hslab⟩ := exists_slab_bounds_of_isBounded hd hΩ
  exact ⟨carlemanCoercivityConst R M₀ M₁, carlemanCoercivityConst_pos R M₀ M₁,
    fun u f hpde ↦ norm_lowerOrder_sq_le_of_wkpWeakLaplacian_sub_ae_le hd Ω hR.le hM₀ hM₁ hslab u f
      hpde⟩

/-- Complex-valued zero-boundary second-order Sobolev space $H_0^2(\Omega; \mathbb{C})$ represented
via real and imaginary parts in `PiLp 2`. -/
abbrev ComplexH02 {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin 2 ↦ TauCeti.Wkp0 volume Ω 2 2)

/-- $N$-component complex-valued zero-boundary Sobolev space $H_0^2(\Omega; \mathbb{C})^N$. -/
abbrev ComplexH02Vec {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ) :=
  PiLp 2 (fun _ : Fin N ↦ ComplexH02 Ω)

/-- $N$-component complex-valued first-order Sobolev space $H^1(\Omega; \mathbb{C})^N$. -/
abbrev ComplexH1Vec {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ) :=
  PiLp 2 (fun _ : Fin N ↦ PiLp 2 (fun _ : Fin 2 ↦ TauCeti.W1p volume Ω 2))

/-- $N$-component complex-valued square-integrable space $L^2(\Omega; \mathbb{C})^N$. -/
abbrev ComplexL2Vec {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ) :=
  PiLp 2 (fun _ : Fin N ↦ PiLp 2
    (fun _ : Fin 2 ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))

private def scalarWkp0LowerOrder1 {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    TauCeti.Wkp0 volume Ω 2 2 →L[ℝ] TauCeti.W1p volume Ω 2 :=
  (TauCeti.Wkp.lowerOrderL 1).comp (TauCeti.wkp0Submodule volume Ω 2 2).toSubmodule.subtypeL

private theorem norm_scalarWkp0LowerOrder1_le {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : TauCeti.Wkp0 volume Ω 2 2) : ‖scalarWkp0LowerOrder1 Ω u‖ ≤ ‖u‖ := by
  have h1 : ‖(TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1)
      (u : TauCeti.Wkp volume Ω 2 2)‖ ≤ ‖(u : TauCeti.Wkp volume Ω 2 2)‖ := by
    rw [TauCeti.Wkp.lowerOrderL_apply]
    exact TauCeti.Wkp.norm_lowerOrder_le 1 (u : TauCeti.Wkp volume Ω 2 2)
  exact h1

/-- Continuous linear lower-order inclusion $H_0^2(\Omega; \mathbb{C})^N \toL[\mathbb{R}]
H^1(\Omega; \mathbb{C})^N$ forgetting second derivatives componentwise. -/
def complexH02VecLowerOrder1 {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    ComplexH02Vec Ω N →L[ℝ] ComplexH1Vec Ω N :=
  piLp2Map1L
    (piLp2Map1L (scalarWkp0LowerOrder1 Ω) (norm_scalarWkp0LowerOrder1_le Ω))
    (norm_piLp2Map1L_le (scalarWkp0LowerOrder1 Ω) (norm_scalarWkp0LowerOrder1_le Ω))

/-- Componentwise evaluation of `complexH02VecLowerOrder1`. -/
@[simp, grind =]
theorem complexH02VecLowerOrder1_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (U : ComplexH02Vec Ω N) (m : Fin N) (j : Fin 2) :
    complexH02VecLowerOrder1 Ω N U m j =
      TauCeti.Wkp.lowerOrder 1 (U m j : TauCeti.Wkp volume Ω 2 2) := by
  have h1 : (TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1)
      (U m j : TauCeti.Wkp volume Ω 2 2) =
      TauCeti.Wkp.lowerOrder 1 (U m j : TauCeti.Wkp volume Ω 2 2) :=
    TauCeti.Wkp.lowerOrderL_apply 1 (U m j : TauCeti.Wkp volume Ω 2 2)
  exact h1

/-- Unweighted $H^1(\Omega)^N$ coercivity for coupled $N$-component complex elliptic systems
on $H_0^2(\Omega; \mathbb{C})^N$. -/
theorem norm_complexH02VecLowerOrder1_sq_le {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ) {xmin R M₀ M₁ : ℝ} (hR : 0 ≤ R)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), xmin ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ xmin + R)
    (U : ComplexH02Vec Ω N) (F : ComplexL2Vec Ω N)
    (hpde : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∑ m : Fin N, ∑ j : Fin 2,
          ‖wkpWeakLaplacian (U m j : TauCeti.Wkp volume Ω 2 2) x - F m j x‖ ^ 2 ≤
        M₀ ^ 2 * ∑ m : Fin N, ∑ j : Fin 2,
          ‖TauCeti.Wkp.value 2 (U m j : TauCeti.Wkp volume Ω 2 2) x‖ ^ 2 +
        M₁ ^ 2 * ∑ m : Fin N, ∑ j : Fin 2,
          ‖TauCeti.Wkp.iteratedGradient 0
            (TauCeti.Wkp.lowerOrder 1 (U m j : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2) :
    ‖complexH02VecLowerOrder1 Ω N U‖ ^ 2 ≤
      carlemanCoercivityConst R M₀ M₁ * ‖F‖ ^ 2 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let C₀ := carlemanTestConst R
  let lam := max 1 (max (6 * C₀ * M₀ ^ 2 + 2) (6 * C₀ * M₁ ^ 2 + 2))
  have hlam : 1 ≤ lam := le_max_left _ _
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam
  have hC0 : 0 < C₀ := carlemanTestConst_pos R
  let η : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (2 * carlemanPhase hd xmin lam x)
  let S0 : ℝ := ∑ m : Fin N, ∑ j : Fin 2,
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      η x * (TauCeti.Wkp.value 2 (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2
  let S1 : ℝ := ∑ m : Fin N, ∑ j : Fin 2,
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      η x * ‖TauCeti.Wkp.iteratedGradient 0
        (TauCeti.Wkp.lowerOrder 1 (U m j : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2
  let SΔ : ℝ := ∑ m : Fin N, ∑ j : Fin 2,
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      η x * (wkpWeakLaplacian (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2
  let SF : ℝ := ∑ m : Fin N, ∑ j : Fin 2,
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η x * (F m j x) ^ 2
  have hiΔ_comp (m : Fin N) (j : Fin 2) :
      Integrable (fun x ↦ η x * (wkpWeakLaplacian (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      integrable_exp_mul_norm_sq hd Ω hlam0 hslab (wkpWeakLaplacian _)
  have hiF_comp (m : Fin N) (j : Fin 2) : Integrable (fun x ↦ η x * (F m j x) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using integrable_exp_mul_norm_sq hd Ω hlam0 hslab (F m j)
  have hiu0_comp (m : Fin N) (j : Fin 2) :
      Integrable
        (fun x ↦ η x * (TauCeti.Wkp.value 2 (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      integrable_exp_mul_norm_sq hd Ω hlam0 hslab (TauCeti.Wkp.value 2 _)
  have hiu1_comp (m : Fin N) (j : Fin 2) :
      Integrable (fun x ↦ η x * ‖TauCeti.Wkp.iteratedGradient 0
        (TauCeti.Wkp.lowerOrder 1 (U m j : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2) μ :=
    integrable_exp_mul_norm_sq hd Ω hlam0 hslab _
  have hsum_carl : lam ^ 3 * S0 + lam * S1 ≤ C₀ * SΔ := by
    dsimp only [S0, S1, SΔ, C₀, η]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ carleman_estimate_wkp0 hd Ω hR hlam hslab (U m j)
  have hsum_Δ : SΔ ≤ 2 * SF + 2 * M₀ ^ 2 * S0 + 2 * M₁ ^ 2 * S1 := by
    have hpt : ∀ᵐ x ∂μ,
        (∑ m : Fin N, ∑ j : Fin 2,
          η x * (wkpWeakLaplacian (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2) ≤
        2 * (∑ m : Fin N, ∑ j : Fin 2, η x * (F m j x) ^ 2) +
          2 * M₀ ^ 2 * (∑ m : Fin N, ∑ j : Fin 2,
            η x * (TauCeti.Wkp.value 2 (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2) +
          2 * M₁ ^ 2 * (∑ m : Fin N, ∑ j : Fin 2,
            η x * ‖TauCeti.Wkp.iteratedGradient 0
              (TauCeti.Wkp.lowerOrder 1 (U m j : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2) := by
      filter_upwards [hpde] with x hx
      simp_rw [Real.norm_eq_abs, sq_abs] at hx
      have hcomp_sq :
          (∑ m : Fin N, ∑ j : Fin 2,
            (wkpWeakLaplacian (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2) ≤
          2 * (∑ m : Fin N, ∑ j : Fin 2,
            (wkpWeakLaplacian (U m j : TauCeti.Wkp volume Ω 2 2) x - F m j x) ^ 2) +
          2 * (∑ m : Fin N, ∑ j : Fin 2, (F m j x) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        nlinarith [sq_nonneg (wkpWeakLaplacian (U m j : TauCeti.Wkp volume Ω 2 2) x - 2 * F m j x)]
      have hmul := mul_le_mul_of_nonneg_left (by linarith :
        (∑ m : Fin N, ∑ j : Fin 2,
          (wkpWeakLaplacian (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2) ≤
        2 * (∑ m : Fin N, ∑ j : Fin 2, (F m j x) ^ 2) +
          2 * M₀ ^ 2 * (∑ m : Fin N, ∑ j : Fin 2,
            (TauCeti.Wkp.value 2 (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2) +
          2 * M₁ ^ 2 * (∑ m : Fin N, ∑ j : Fin 2,
            ‖TauCeti.Wkp.iteratedGradient 0
              (TauCeti.Wkp.lowerOrder 1 (U m j : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2))
        (Real.exp_pos (2 * carlemanPhase hd xmin lam x)).le
      dsimp only [η]; simp_rw [← Finset.mul_sum]; linarith
    have hi1 : Integrable (fun x ↦ ∑ m : Fin N, ∑ j : Fin 2,
        η x * (wkpWeakLaplacian (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2) μ :=
      integrable_finsetSum Finset.univ fun m _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hiΔ_comp m j
    have hif : Integrable (fun x ↦ ∑ m : Fin N, ∑ j : Fin 2, η x * (F m j x) ^ 2) μ :=
      integrable_finsetSum Finset.univ fun m _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hiF_comp m j
    have hiu0 : Integrable (fun x ↦ ∑ m : Fin N, ∑ j : Fin 2,
        η x * (TauCeti.Wkp.value 2 (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2) μ :=
      integrable_finsetSum Finset.univ fun m _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hiu0_comp m j
    have hiu1 : Integrable (fun x ↦ ∑ m : Fin N, ∑ j : Fin 2,
        η x * ‖TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 (U m j : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2) μ :=
      integrable_finsetSum Finset.univ fun m _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hiu1_comp m j
    have hI0 : Integrable (fun x ↦ 2 * ∑ m : Fin N, ∑ j : Fin 2, η x * (F m j x) ^ 2) μ :=
      hif.const_mul 2
    have hI1 : Integrable (fun x ↦ 2 * M₀ ^ 2 * ∑ m : Fin N, ∑ j : Fin 2,
        η x * (TauCeti.Wkp.value 2 (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2) μ :=
      hiu0.const_mul (2 * M₀ ^ 2)
    have hI2 : Integrable (fun x ↦ 2 * M₁ ^ 2 * ∑ m : Fin N, ∑ j : Fin 2,
        η x * ‖TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 (U m j : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2) μ :=
      hiu1.const_mul (2 * M₁ ^ 2)
    have hI01 : Integrable (fun x ↦
        (2 * ∑ m : Fin N, ∑ j : Fin 2, η x * (F m j x) ^ 2) +
        (2 * M₀ ^ 2 * ∑ m : Fin N, ∑ j : Fin 2,
          η x * (TauCeti.Wkp.value 2 (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2)) μ :=
      hI0.add hI1
    have hint_le :
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∑ m : Fin N, ∑ j : Fin 2,
            η x * (wkpWeakLaplacian (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2) ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (2 * (∑ m : Fin N, ∑ j : Fin 2, η x * (F m j x) ^ 2) +
            2 * M₀ ^ 2 * (∑ m : Fin N, ∑ j : Fin 2,
              η x * (TauCeti.Wkp.value 2 (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2) +
            2 * M₁ ^ 2 * (∑ m : Fin N, ∑ j : Fin 2,
              η x * ‖TauCeti.Wkp.iteratedGradient 0
                (TauCeti.Wkp.lowerOrder 1 (U m j : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2)) :=
      integral_mono_ae hi1 (hI01.add hI2) hpt
    have hsum_int : ∀ (g : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ m j, Integrable (g m j) μ) →
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ m : Fin N, ∑ j : Fin 2, g m j x) =
          ∑ m : Fin N, ∑ j : Fin 2, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g m j x := by
      intro g hg
      change (∫ x, ∑ m : Fin N, ∑ j : Fin 2, g m j x ∂μ) =
        ∑ m : Fin N, ∑ j : Fin 2, ∫ x, g m j x ∂μ
      rw [integral_finsetSum Finset.univ fun m _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hg m j]
      exact Finset.sum_congr rfl fun m _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hg m j
    have heq_Δ : SΔ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ m : Fin N, ∑ j : Fin 2,
          η x * (wkpWeakLaplacian (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2 :=
      (hsum_int _ hiΔ_comp).symm
    have heq_rhs :
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (2 * (∑ m : Fin N, ∑ j : Fin 2, η x * (F m j x) ^ 2) +
            2 * M₀ ^ 2 * (∑ m : Fin N, ∑ j : Fin 2,
              η x * (TauCeti.Wkp.value 2 (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2) +
            2 * M₁ ^ 2 * (∑ m : Fin N, ∑ j : Fin 2,
              η x * ‖TauCeti.Wkp.iteratedGradient 0
                (TauCeti.Wkp.lowerOrder 1 (U m j : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2))) =
          (2 * SF) + (2 * M₀ ^ 2 * S0) + 2 * M₁ ^ 2 * S1 := by
      have hsplit_int :
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (2 * (∑ m : Fin N, ∑ j : Fin 2, η x * (F m j x) ^ 2) +
              2 * M₀ ^ 2 * (∑ m : Fin N, ∑ j : Fin 2,
                η x * (TauCeti.Wkp.value 2 (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2) +
              2 * M₁ ^ 2 * (∑ m : Fin N, ∑ j : Fin 2,
                η x * ‖TauCeti.Wkp.iteratedGradient 0
                  (TauCeti.Wkp.lowerOrder 1 (U m j : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2))) =
            ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              2 * (∑ m : Fin N, ∑ j : Fin 2, η x * (F m j x) ^ 2)) +
              (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                2 * M₀ ^ 2 * (∑ m : Fin N, ∑ j : Fin 2,
                  η x * (TauCeti.Wkp.value 2 (U m j : TauCeti.Wkp volume Ω 2 2) x) ^ 2))) +
              (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                2 * M₁ ^ 2 * (∑ m : Fin N, ∑ j : Fin 2,
                  η x * ‖TauCeti.Wkp.iteratedGradient 0
                    (TauCeti.Wkp.lowerOrder 1 (U m j : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2)) := by
        rw [← integral_add hI0 hI1, ← integral_add hI01 hI2]
      rw [hsplit_int, integral_const_mul, integral_const_mul, integral_const_mul]
      dsimp only [SF, S0, S1]
      rw [hsum_int _ hiF_comp, hsum_int _ hiu0_comp, hsum_int _ hiu1_comp]
    linarith
  have habsorb : S0 + S1 ≤ 3 * C₀ * SF := by
    have h1_bound : 6 * C₀ * M₀ ^ 2 + 2 ≤ lam := (le_max_left _ _).trans (le_max_right _ _)
    have h2_bound : 6 * C₀ * M₁ ^ 2 + 2 ≤ lam := (le_max_right _ _).trans (le_max_right _ _)
    have hlam_cube : lam ≤ lam ^ 3 := by
      calc lam = lam * 1 := by ring
        _ ≤ lam * lam ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hlam0
        _ = lam ^ 3 := by ring
    have hS0_nonneg : 0 ≤ S0 := Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun j _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hS1_nonneg : 0 ≤ S1 := Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun j _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hSF_nonneg : 0 ≤ SF := Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun j _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    nlinarith [mul_nonneg (pow_nonneg hM₀ 2) hS0_nonneg, mul_nonneg (pow_nonneg hM₁ 2) hS1_nonneg]
  have hH1_low : ‖complexH02VecLowerOrder1 Ω N U‖ ^ 2 ≤ S0 + S1 := by
    rw [PiLp.norm_sq_eq_of_L2]; dsimp only [S0, S1]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [complexH02VecLowerOrder1_apply]
    let uw : TauCeti.Wkp volume Ω 2 2 := U m j
    have hw1 := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (TauCeti.Wkp.lowerOrder 1 uw)
    have hv : W1p.value (TauCeti.Wkp.lowerOrder 1 uw) = TauCeti.Wkp.value 2 uw := by
      rw [← TauCeti.Wkp.value_one (TauCeti.Wkp.lowerOrder 1 uw), ← TauCeti.Wkp.value_succ 1 uw]
    have hg : W1p.gradient (TauCeti.Wkp.lowerOrder 1 uw) =
        TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uw) := by
      rw [← TauCeti.Wkp.iteratedGradient_zero]
    have hu0_low : ‖TauCeti.Wkp.value 2 uw‖ ^ 2 ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η x * (TauCeti.Wkp.value 2 uw x) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        norm_sq_le_integral_exp_mul_norm_sq hd Ω hlam0 hslab (TauCeti.Wkp.value 2 uw)
    have hu1_low : ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uw)‖ ^ 2 ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          η x * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uw) x‖ ^ 2 :=
      norm_sq_le_integral_exp_mul_norm_sq hd Ω hlam0 hslab _
    calc ‖TauCeti.Wkp.lowerOrder 1 (U m j : TauCeti.Wkp volume Ω 2 2)‖ ^ 2
        = ‖TauCeti.Wkp.value 2 uw‖ ^ 2 +
            ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uw)‖ ^ 2 :=
          hw1.trans (by rw [hv, hg])
      _ ≤ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η x * (TauCeti.Wkp.value 2 uw x) ^ 2) +
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              η x * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uw) x‖ ^ 2 :=
          add_le_add hu0_low hu1_low
  have hF_high : SF ≤ Real.exp (2 * lam * (R + R ^ 2)) * ‖F‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; dsimp only [SF]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa only [Real.norm_eq_abs, sq_abs] using
      integral_exp_mul_norm_sq_le hd Ω hlam0 hslab (F m j)
  unfold carlemanCoercivityConst; dsimp only [C₀, lam] at habsorb hF_high ⊢; nlinarith

/-- Bounded-domain $N$-component complex $H^1(\Omega)^N$ coercivity on
$H_0^2(\Omega; \mathbb{C})^N$. -/
theorem exists_complexCarlemanCoercivityConst_of_isBounded {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (N : ℕ) {M₀ M₁ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) :
    ∃ C > 0, ∀ (U : ComplexH02Vec Ω N) (F : ComplexL2Vec Ω N),
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ m : Fin N, ∑ j : Fin 2,
            ‖wkpWeakLaplacian (U m j : TauCeti.Wkp volume Ω 2 2) x - F m j x‖ ^ 2 ≤
          M₀ ^ 2 * ∑ m : Fin N, ∑ j : Fin 2,
            ‖TauCeti.Wkp.value 2 (U m j : TauCeti.Wkp volume Ω 2 2) x‖ ^ 2 +
          M₁ ^ 2 * ∑ m : Fin N, ∑ j : Fin 2,
            ‖TauCeti.Wkp.iteratedGradient 0
              (TauCeti.Wkp.lowerOrder 1 (U m j : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2) →
      ‖complexH02VecLowerOrder1 Ω N U‖ ^ 2 ≤ C * ‖F‖ ^ 2 := by
  obtain ⟨xmin, R, hR, hslab⟩ := exists_slab_bounds_of_isBounded hd hΩ
  exact ⟨carlemanCoercivityConst R M₀ M₁, carlemanCoercivityConst_pos R M₀ M₁,
    fun U F hpde ↦ norm_complexH02VecLowerOrder1_sq_le hd Ω N hR.le hM₀ hM₁ hslab U F hpde⟩

end Coercivity

end Papers.arxiv_2210_09112

end
