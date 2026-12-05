module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Mathiaud, Luc Mieussens, Marcel
   Pfeiffer, "An ES-BGK model for diatomic gases with correct relaxation rates for internal
   energies", arXiv:2202.10906 (v1), https://arxiv.org/abs/2202.10906, DOI:
   https://doi.org/10.1016/j.euromechflu.2022.07.003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2202_10906.Distributions
public import Papers.arxiv_2202_10906.MacroConservation
public import Papers.arxiv_2202_10906.Thermodynamics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# First-Order Linearization of the ES-BGK Target Gaussian

Proves the `O(Kn^2)` first-order Taylor linearizations of the translational, rotational,
vibrational, and full factored ES-BGK target Gaussian distributions (`esbgkGaussianTr`,
`esbgkGaussianRot`, `esbgkGaussianVib`, `esbgkGaussianParam`) around the local Maxwellian
`localMaxwellianParam` along `𝓝[≠] (0 : ℝ)`.

## Main declarations

- `esbgkGaussianTr_linearization`: `O(Kn^2)` linearization of the translational Gaussian factor.
- `esbgkGaussianRot_linearization`: `O(Kn^2)` linearization of the rotational Gamma factor.
- `esbgkGaussianVib_linearization`: `O(Kn^2)` linearization of the vibrational geometric factor.
- `esbgkGaussianParam_linearization`: `O(Kn^2)` linearization of the full ES-BGK target Gaussian.

## Source correspondence

- `ms.tex` (`arXiv:2202.10906v1`):
  Section 5, Chapman–Enskog expansion of `𝒢[f]` around `ℳ[f]` (lines 1388–1409).

## Formalization notes

None.
-/

public section

noncomputable section

open Real Set Filter Topology Matrix
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

namespace Papers.arxiv_2202_10906

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-! ### 1. Second-Order Taylor Bounds and Asymptotic Combinators -/

private lemma mvt_Icc_open {s : Set ℝ} {lo hi : ℝ} {g g' : ℝ → ℝ}
    (hsub : Icc lo hi ⊆ s) (hg : ∀ x ∈ s, HasDerivAt g (g' x) x)
    {a b : ℝ} (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) :
    ∃ ξ ∈ Icc lo hi, |ξ - b| ≤ |a - b| ∧ g a - g b = g' ξ * (a - b) := by
  have hlt : ∀ {x y : ℝ}, x < y → x ∈ Icc lo hi → y ∈ Icc lo hi →
      ∃ ξ ∈ Icc lo hi, ξ ∈ Icc x y ∧ g y - g x = g' ξ * (y - x) := by
    intro x y hxy hx hy
    have hIcc : Icc x y ⊆ Icc lo hi := fun z hz ↦ ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hxy
      (fun z hz ↦ (hg z (hsub (hIcc hz))).continuousAt.continuousWithinAt)
      (fun z hz ↦ hg z (hsub (hIcc ⟨hz.1.le, hz.2.le⟩)))
    refine ⟨ξ, hIcc ⟨hξ.1.le, hξ.2.le⟩, ⟨hξ.1.le, hξ.2.le⟩, ?_⟩
    have hmul := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hslope
    linarith
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨ξ, hξ, hξI, heq⟩ := hlt hab ha hb
    exact ⟨ξ, hξ, abs_le.mpr ⟨by linarith [hξI.1, neg_abs_le (a - b)],
      by linarith [hξI.2, abs_nonneg (a - b)]⟩, by linarith⟩
  · exact ⟨a, ha, by simp, by ring⟩
  · obtain ⟨ξ, hξ, hξI, heq⟩ := hlt hba hb ha
    exact ⟨ξ, hξ, abs_le.mpr ⟨by linarith [hξI.1, abs_nonneg (a - b)],
      by linarith [hξI.2, le_abs_self (a - b)]⟩, heq⟩

private lemma taylor_order2_Icc {s : Set ℝ} {lo hi : ℝ} {g g' : ℝ → ℝ}
    (hs : IsOpen s) (hsub : Icc lo hi ⊆ s)
    (hC2 : ContDiffOn ℝ 2 g s) (hg : ∀ x ∈ s, HasDerivAt g (g' x) x) :
    ∃ C ≥ 0, ∀ a ∈ Icc lo hi, ∀ b ∈ Icc lo hi,
      |g a - g b - g' b * (a - b)| ≤ C * (a - b) ^ 2 := by
  have h1 : ContDiffOn ℝ 1 (deriv g) s := hC2.deriv_of_isOpen hs (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((h1.continuousOn_deriv_of_isOpen hs le_rfl).mono hsub)
  refine ⟨max M 0, le_max_right M 0, fun a ha b hb ↦ ?_⟩
  obtain ⟨ξ, hξ, hξ_d, hslope⟩ := mvt_Icc_open hsub hg ha hb
  have hderiv_eq : ∀ x ∈ s, deriv g x = g' x := fun x hx ↦ (hg x hx).deriv
  have hlip : |g' ξ - g' b| ≤ max M 0 * |ξ - b| := by
    rw [← hderiv_eq ξ (hsub hξ), ← hderiv_eq b (hsub hb)]
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv g) (f' := deriv (deriv g)) (s := Icc lo hi) (C := max M 0)
      (fun x hx ↦ ((h1.differentiableOn one_ne_zero).differentiableAt
        (hs.mem_nhds (hsub hx))).hasDerivAt.hasDerivWithinAt)
      (fun x hx ↦ le_trans (hM x hx) (le_max_left M 0)) (convex_Icc lo hi) hb hξ
  rw [show g a - g b - g' b * (a - b) = (g' ξ - g' b) * (a - b) by linarith, abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_right hlip (abs_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hξ_d (le_max_right M 0)) (abs_nonneg _)) ?_
  rw [mul_assoc, ← sq, sq_abs]

private lemma isBigO_sq_of_isBigO_id {f : ℝ → ℝ} (hf : f =O[𝓝[≠] (0 : ℝ)] id) :
    (fun Kn ↦ f Kn ^ 2) =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2) := by
  simpa [sq] using hf.mul hf

private lemma isBigO_id_to_one : (id : ℝ → ℝ) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [nhdsWithin_le_nhds
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with Kn hKn
  simp only [id, Real.norm_eq_abs, norm_one, mul_one]
  exact abs_le.mpr ⟨hKn.1.le, hKn.2.le⟩

private lemma isBigO_mul_one {u v g : ℝ → ℝ}
    (hu : u =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ))) (hv : v =O[𝓝[≠] (0 : ℝ)] g) :
    (fun Kn ↦ u Kn * v Kn) =O[𝓝[≠] (0 : ℝ)] g := by
  simpa using hu.mul hv

private lemma eventually_mem_Icc_of_diff_isBigO {a b : ℝ → ℝ} {TMin TMax : ℝ}
    (hTMin : 0 < TMin)
    (hb : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), b Kn ∈ Icc TMin TMax)
    (hdiff : (fun Kn ↦ a Kn - b Kn) =O[𝓝[≠] (0 : ℝ)] id) :
    ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), a Kn ∈ Icc (TMin / 2) (TMax + TMin / 2) := by
  obtain ⟨C, hC⟩ := hdiff.bound
  have hC1 : (0 : ℝ) < max C 0 + 1 := by positivity
  set δ0 : ℝ := (TMin / 2) / (max C 0 + 1)
  have hδ0 : 0 < δ0 := div_pos (half_pos hTMin) hC1
  filter_upwards [hb, hC,
    nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ0) hδ0)] with Kn hbKn hCKn hKn
  simp only [id, Real.norm_eq_abs] at hCKn
  have h1 : C * |Kn| ≤ (max C 0 + 1) * δ0 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0]) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (abs_lt.mpr hKn).le hC1.le)
  rw [show (max C 0 + 1) * δ0 = TMin / 2 by dsimp [δ0]; field_simp [hC1.ne']] at h1
  have hle := abs_le.mp (le_trans hCKn h1)
  exact ⟨by linarith [hbKn.1, hle.1], by linarith [hbKn.2, hle.2]⟩

private lemma isBigO_taylor_Ioi {g g' : ℝ → ℝ} {TMin TMax : ℝ} {a b : ℝ → ℝ}
    (hTMin : 0 < TMin) (hC2 : ContDiffOn ℝ 2 g (Ioi 0))
    (hg : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (g' x) x)
    (hb : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), b Kn ∈ Icc TMin TMax)
    (hdiff : (fun Kn ↦ a Kn - b Kn) =O[𝓝[≠] (0 : ℝ)] id) :
    (fun Kn ↦ g (a Kn) - g (b Kn) - g' (b Kn) * (a Kn - b Kn))
      =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2) := by
  have ha_Icc := eventually_mem_Icc_of_diff_isBigO hTMin hb hdiff
  have hsub : Icc (TMin / 2) (TMax + TMin / 2) ⊆ Ioi (0 : ℝ) :=
    fun _ hx ↦ lt_of_lt_of_le (half_pos hTMin) hx.1
  obtain ⟨C, hC0, hC⟩ := taylor_order2_Icc isOpen_Ioi hsub hC2 hg
  obtain ⟨B, hB⟩ := (isBigO_sq_of_isBigO_id hdiff).bound
  refine Asymptotics.IsBigO.of_bound (C * B) ?_
  filter_upwards [hb, ha_Icc, hB] with Kn hbKn haKn hBKn
  have hb_big : b Kn ∈ Icc (TMin / 2) (TMax + TMin / 2) :=
    ⟨by linarith [hbKn.1, hTMin], by linarith [hbKn.2, hTMin]⟩
  rw [Real.norm_eq_abs]
  refine le_trans (hC (a Kn) haKn (b Kn) hb_big) ?_
  rw [mul_assoc]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hBKn
  exact mul_le_mul_of_nonneg_left hBKn hC0

private lemma isBigO_product_linearization {a₁ b₁ δ₁ a₂ b₂ δ₂ : ℝ → ℝ}
    (hb₁ : b₁ =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hb₂ : b₂ =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hδ₁ : δ₁ =O[𝓝[≠] (0 : ℝ)] id) (hδ₂ : δ₂ =O[𝓝[≠] (0 : ℝ)] id)
    (hr₁ : (fun Kn ↦ a₁ Kn - b₁ Kn - b₁ Kn * δ₁ Kn) =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2))
    (hr₂ : (fun Kn ↦ a₂ Kn - b₂ Kn - b₂ Kn * δ₂ Kn) =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2)) :
    (fun Kn ↦ a₁ Kn * a₂ Kn - b₁ Kn * b₂ Kn - b₁ Kn * b₂ Kn * (δ₁ Kn + δ₂ Kn))
      =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2) := by
  let r₁ : ℝ → ℝ := fun Kn ↦ a₁ Kn - b₁ Kn - b₁ Kn * δ₁ Kn
  let r₂ : ℝ → ℝ := fun Kn ↦ a₂ Kn - b₂ Kn - b₂ Kn * δ₂ Kn
  have heq : (fun Kn ↦ a₁ Kn * a₂ Kn - b₁ Kn * b₂ Kn - b₁ Kn * b₂ Kn * (δ₁ Kn + δ₂ Kn)) =
      fun Kn ↦ b₁ Kn * b₂ Kn * (δ₁ Kn * δ₂ Kn) + b₁ Kn * (1 + δ₁ Kn) * r₂ Kn +
        b₂ Kn * (1 + δ₂ Kn) * r₁ Kn + r₁ Kn * r₂ Kn := by
    ext Kn
    have ha₁ : a₁ Kn = b₁ Kn + b₁ Kn * δ₁ Kn + r₁ Kn := by dsimp [r₁]; ring
    have ha₂ : a₂ Kn = b₂ Kn + b₂ Kn * δ₂ Kn + r₂ Kn := by dsimp [r₂]; ring
    rw [ha₁, ha₂]; ring
  rw [heq]
  have hsq1 : (fun Kn : ℝ ↦ Kn ^ 2) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    simpa [sq] using isBigO_id_to_one.mul isBigO_id_to_one
  have h1 : (fun Kn ↦ b₁ Kn * b₂ Kn * (δ₁ Kn * δ₂ Kn)) =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2) :=
    isBigO_mul_one (by simpa using hb₁.mul hb₂) (by simpa [sq] using hδ₁.mul hδ₂)
  have h1δ₁ : (fun Kn ↦ 1 + δ₁ Kn) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    (Asymptotics.isBigO_refl _ _).add (hδ₁.trans isBigO_id_to_one)
  have h1δ₂ : (fun Kn ↦ 1 + δ₂ Kn) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    (Asymptotics.isBigO_refl _ _).add (hδ₂.trans isBigO_id_to_one)
  exact ((h1.add (isBigO_mul_one (by simpa using hb₁.mul h1δ₁) hr₂)).add
    (isBigO_mul_one (by simpa using hb₂.mul h1δ₂) hr₁)).add
    (isBigO_mul_one (hr₁.trans hsq1) hr₂)

/-! ### 2. Rotational ES-BGK Factor Linearization -/

private lemma hasDerivAt_esbgkGaussianRot {δ R ε T : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hT : 0 < T) :
    HasDerivAt (fun x ↦ esbgkGaussianRot δ R x ε)
      (esbgkGaussianRot δ R T ε * ((ε / (R * T) - δ / 2) / T)) T := by
  have hRT : 0 < R * T := mul_pos hR hT
  have heq : (fun x ↦ esbgkGaussianRot δ R x ε) =ᶠ[𝓝 T]
      fun x ↦ ((1 / Real.Gamma (δ / 2)) * ε ^ ((δ - 2) / 2)) *
        ((R * x) ^ (-(δ / 2)) * Real.exp (-ε / (R * x))) := by
    filter_upwards [isOpen_Ioi.mem_nhds hT] with x hx
    rw [esbgkGaussianRot_of_pos hε, Real.rpow_neg (mul_pos hR hx).le]; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd_mul : HasDerivAt (fun x ↦ R * x) R T := by simpa using (hasDerivAt_id T).const_mul R
  have hd_pow := hd_mul.rpow_const (p := -(δ / 2)) (Or.inl hRT.ne')
  have hd_arg : HasDerivAt (fun x ↦ -ε / (R * x)) (ε * R / (R * T) ^ 2) T := by
    convert (hasDerivAt_const T (-ε)).fun_div hd_mul hRT.ne' using 1; ring
  convert (hd_pow.mul hd_arg.exp).const_mul ((1 / Real.Gamma (δ / 2)) * ε ^ ((δ - 2) / 2)) using 1
  have hpow_split : (R * T) ^ (-(δ / 2) - 1) = (R * T) ^ (-(δ / 2)) * (R * T)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hRT, Real.rpow_neg_one]
  rw [esbgkGaussianRot_of_pos hε, hpow_split, Real.rpow_neg hRT.le]
  field_simp [hR.ne', hT.ne', hRT.ne', (Real.rpow_pos_of_pos hRT (δ / 2)).ne']; ring

private lemma contDiffOn_esbgkGaussianRot {δ R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ContDiffOn ℝ 2 (fun x ↦ esbgkGaussianRot δ R x ε) (Ioi 0) := by
  refine ContDiffOn.congr (f := fun x ↦ ((1 / Real.Gamma (δ / 2)) * ε ^ ((δ - 2) / 2)) *
      ((R * x) ^ (-(δ / 2)) * Real.exp (-ε / (R * x)))) ?_ (fun x hx ↦ by
    rw [esbgkGaussianRot_of_pos hε, Real.rpow_neg (mul_pos hR hx).le]; ring)
  have hmul : ContDiffOn ℝ 2 (fun x : ℝ ↦ R * x) (Ioi 0) := contDiffOn_const.mul contDiffOn_id
  have hne : ∀ x ∈ Ioi (0 : ℝ), R * x ≠ 0 := fun _ hx ↦ (mul_pos hR hx).ne'
  exact contDiffOn_const.mul
    ((hmul.rpow_const_of_ne hne).mul ((contDiffOn_const.div hmul hne).exp))

/-- First-order `O(Kn^2)` Taylor linearization of the rotational ES-BGK Gamma distribution
`𝒢_{rot}[T_{rot}^{rel}](ε)` around `𝒢_{rot}[T_{eq}](ε)`. -/
theorem esbgkGaussianRot_linearization {δ R TMin TMax ε : ℝ} {Teq TrotRel : ℝ → ℝ}
    (_hδ : 0 < δ) (hR : 0 < R) (hTMin : 0 < TMin) (hε : 0 < ε)
    (hTeq : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), Teq Kn ∈ Icc TMin TMax)
    (hTrot : (fun Kn ↦ TrotRel Kn - Teq Kn) =O[𝓝[≠] (0 : ℝ)] id) :
    (fun Kn ↦ esbgkGaussianRot δ R (TrotRel Kn) ε - esbgkGaussianRot δ R (Teq Kn) ε -
      esbgkGaussianRot δ R (Teq Kn) ε *
        ((ε / (R * Teq Kn) - δ / 2) * ((TrotRel Kn - Teq Kn) / Teq Kn)))
      =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2) := by
  have h := isBigO_taylor_Ioi hTMin (contDiffOn_esbgkGaussianRot (δ := δ) hR hε)
    (fun _ hx ↦ hasDerivAt_esbgkGaussianRot hR hε hx) hTeq hTrot
  refine h.congr' ?_ (Filter.EventuallyEq.refl _ _)
  filter_upwards with Kn; ring

/-! ### 3. Vibrational ES-BGK Factor Linearization -/

private lemma hasDerivAt_esbgkGaussianVib {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) (i : ℕ) :
    HasDerivAt (fun x ↦ esbgkGaussianVib T₀ x i)
      (esbgkGaussianVib T₀ T i * (((i : ℝ) * T₀ / T - vibDof T₀ T / 2) / T)) T := by
  have hfn : (fun x ↦ esbgkGaussianVib T₀ x i) =
      fun x ↦ (1 - Real.exp (-T₀ / x)) * Real.exp (-(i : ℝ) * (T₀ / x)) := by
    ext x; rw [esbgkGaussianVib_apply]
  rw [hfn]
  have hd_neg : HasDerivAt (fun x ↦ -T₀ / x) (T₀ / T ^ 2) T := by
    convert (hasDerivAt_const T (-T₀)).fun_div (hasDerivAt_id' T) hT.ne' using 1; ring
  have hd_f1 : HasDerivAt (fun x ↦ 1 - Real.exp (-T₀ / x))
      (-(Real.exp (-T₀ / T) * (T₀ / T ^ 2))) T := by
    convert (hasDerivAt_const T (1 : ℝ)).fun_sub hd_neg.exp using 1; ring
  have hd_arg2 : HasDerivAt (fun x ↦ -(i : ℝ) * (T₀ / x)) ((i : ℝ) * T₀ / T ^ 2) T := by
    have hd_div : HasDerivAt (fun x ↦ T₀ / x) (-T₀ / T ^ 2) T := by
      convert (hasDerivAt_const T T₀).fun_div (hasDerivAt_id' T) hT.ne' using 1; ring
    convert hd_div.const_mul (-(i : ℝ)) using 1; ring
  convert hd_f1.mul hd_arg2.exp using 1
  rw [esbgkGaussianVib_apply, vibDof_apply]
  have hexp_pos : 0 < Real.exp (T₀ / T) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hT₀ hT))
  rw [show Real.exp (-T₀ / T) = (Real.exp (T₀ / T))⁻¹ by
    rw [show -T₀ / T = -(T₀ / T) by ring, Real.exp_neg]]
  field_simp [hT.ne', hexp_pos.ne', (Real.exp_pos (T₀ / T)).ne']; ring

private lemma contDiffOn_esbgkGaussianVib {T₀ : ℝ} (i : ℕ) :
    ContDiffOn ℝ 2 (fun x ↦ esbgkGaussianVib T₀ x i) (Ioi 0) := by
  have hfn : (fun x ↦ esbgkGaussianVib T₀ x i) =
      fun x ↦ (1 - Real.exp (-T₀ / x)) * Real.exp (-(i : ℝ) * (T₀ / x)) := by
    ext x; rw [esbgkGaussianVib_apply]
  rw [hfn]
  have hne : ∀ x ∈ Ioi (0 : ℝ), x ≠ 0 := fun _ hx ↦ hx.ne'
  exact (contDiffOn_const.sub ((contDiffOn_const.div contDiffOn_id hne).exp)).mul
    ((contDiffOn_const.mul (contDiffOn_const.div contDiffOn_id hne)).exp)

/-- First-order `O(Kn^2)` Taylor linearization of the vibrational ES-BGK geometric distribution
`𝒢_{vib}[T₀, T_{vib}^{rel}](i)` around `𝒢_{vib}[T₀, T_{eq}](i)`. -/
theorem esbgkGaussianVib_linearization {T₀ TMin TMax : ℝ} {Teq TvibRel : ℝ → ℝ}
    (hT₀ : 0 < T₀) (hTMin : 0 < TMin) (i : ℕ)
    (hTeq : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), Teq Kn ∈ Icc TMin TMax)
    (hTvib : (fun Kn ↦ TvibRel Kn - Teq Kn) =O[𝓝[≠] (0 : ℝ)] id) :
    (fun Kn ↦ esbgkGaussianVib T₀ (TvibRel Kn) i - esbgkGaussianVib T₀ (Teq Kn) i -
      esbgkGaussianVib T₀ (Teq Kn) i *
        (((i : ℝ) * T₀ / Teq Kn - vibDof T₀ (Teq Kn) / 2) * ((TvibRel Kn - Teq Kn) / Teq Kn)))
      =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2) := by
  have h := isBigO_taylor_Ioi hTMin (contDiffOn_esbgkGaussianVib (T₀ := T₀) i)
    (fun _ hx ↦ hasDerivAt_esbgkGaussianVib hT₀ hx i) hTeq hTvib
  refine h.congr' ?_ (Filter.EventuallyEq.refl _ _)
  filter_upwards with Kn; ring

/-! ### 4. Matrix Perturbation Algebra and Translational Factor Linearization -/

private lemma entry_abs_le_norm (E : Mat3) (a b : Fin 3) : |E a b| ≤ ‖E‖ :=
  le_trans (norm_le_pi_norm (E a) b) (norm_le_pi_norm E a)

private lemma abs_trace_le {E : Mat3} {η : ℝ} (hE : ∀ a b : Fin 3, |E a b| ≤ η) :
    |E.trace| ≤ 3 * η := by
  rw [Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply]
  linarith [abs_add_le (E 0 0 + E 1 1) (E 2 2), abs_add_le (E 0 0) (E 1 1),
    hE 0 0, hE 1 1, hE 2 2]

private lemma quad_form_eq_doubleDot (V : Vec3) (M : Mat3) :
    ⟪V, M.toEuclideanLin V⟫ = matrixDoubleDot (outerProduct V V) M := by
  rw [PiLp.inner_apply, matrixDoubleDot_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (M.toEuclideanLin V).ofLp a * V.ofLp a = ∑ b : Fin 3, outerProduct V V a b * M a b
  have hmul : (M.toEuclideanLin V).ofLp a = ∑ b : Fin 3, M a b * V.ofLp b := rfl
  rw [hmul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [outerProduct_apply]; ring

private lemma doubleDot_sub_one (V : Vec3) (E : Mat3) :
    matrixDoubleDot (outerProduct V V - (1 : Mat3)) E =
      matrixDoubleDot (outerProduct V V) E - E.trace := by
  have h1 : matrixDoubleDot (1 : Mat3) E = E.trace := by
    rw [matrixDoubleDot_apply, Matrix.trace, Fin.sum_univ_three]
    simp [Fin.sum_univ_three, Matrix.one_apply]
  rw [← h1]
  simp only [matrixDoubleDot_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma abs_quad_form_le (V : Vec3) (M : Mat3) {B : ℝ}
    (hM : ∀ a b : Fin 3, |M a b| ≤ B) :
    |⟪V, M.toEuclideanLin V⟫| ≤ 9 * ‖V‖ ^ 2 * B := by
  rw [quad_form_eq_doubleDot, matrixDoubleDot_apply]
  have hterm : ∀ a b : Fin 3, |outerProduct V V a b * M a b| ≤ ‖V‖ ^ 2 * B := fun a b ↦ by
    rw [outerProduct_apply, abs_mul, abs_mul]
    have hprod : |V a| * |V b| ≤ ‖V‖ ^ 2 := by
      rw [sq]; exact mul_le_mul (PiLp.norm_apply_le V a) (PiLp.norm_apply_le V b)
        (abs_nonneg _) (norm_nonneg _)
    exact mul_le_mul hprod (hM a b) (abs_nonneg _) (sq_nonneg _)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ a : Fin 3, |∑ b : Fin 3, outerProduct V V a b * M a b|
      ≤ ∑ a : Fin 3, ∑ b : Fin 3, |outerProduct V V a b * M a b| :=
        Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, (‖V‖ ^ 2 * B) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm a b
    _ = 9 * ‖V‖ ^ 2 * B := by simp; ring

private lemma det_one_add_sub_one_add_trace_le {E : Mat3} {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hE : ∀ a b : Fin 3, |E a b| ≤ η) :
    |(1 + E).det - (1 + E.trace)| ≤ 12 * η ^ 2 := by
  have hdet : (1 + E).det - (1 + E.trace) =
      (E 0 0 * E 1 1 + E 0 0 * E 2 2 + E 1 1 * E 2 2
        - E 0 1 * E 1 0 - E 0 2 * E 2 0 - E 1 2 * E 2 1) +
      (E 0 0 * E 1 1 * E 2 2 + E 0 1 * E 1 2 * E 2 0 + E 0 2 * E 1 0 * E 2 1
        - E 0 0 * E 1 2 * E 2 1 - E 0 1 * E 1 0 * E 2 2 - E 0 2 * E 1 1 * E 2 0) := by
    rw [Matrix.det_fin_three, Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diag_apply]; norm_num; ring
  have h2 : ∀ a b c d : Fin 3, |E a b * E c d| ≤ η ^ 2 := fun a b c d ↦ by
    rw [abs_mul, sq]; exact mul_le_mul (hE a b) (hE c d) (abs_nonneg _) hη0
  have h3 : ∀ a b c d e f : Fin 3, |E a b * E c d * E e f| ≤ η ^ 2 := fun a b c d e f ↦ by
    rw [abs_mul]
    calc |E a b * E c d| * |E e f|
        ≤ η ^ 2 * η := mul_le_mul (h2 a b c d) (hE e f) (abs_nonneg _) (sq_nonneg _)
      _ ≤ η ^ 2 * 1 := mul_le_mul_of_nonneg_left hη1 (sq_nonneg _)
      _ = η ^ 2 := mul_one _
  rw [hdet]
  have habs_add : ∀ x y : ℝ, |x + y| ≤ |x| + |y| := abs_add_le
  have habs_sub : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := abs_sub
  linarith [habs_add
      (E 0 0 * E 1 1 + E 0 0 * E 2 2 + E 1 1 * E 2 2
        - E 0 1 * E 1 0 - E 0 2 * E 2 0 - E 1 2 * E 2 1)
      (E 0 0 * E 1 1 * E 2 2 + E 0 1 * E 1 2 * E 2 0 + E 0 2 * E 1 0 * E 2 1
        - E 0 0 * E 1 2 * E 2 1 - E 0 1 * E 1 0 * E 2 2 - E 0 2 * E 1 1 * E 2 0),
    habs_sub (E 0 0 * E 1 1 + E 0 0 * E 2 2 + E 1 1 * E 2 2 - E 0 1 * E 1 0 - E 0 2 * E 2 0)
      (E 1 2 * E 2 1),
    habs_sub (E 0 0 * E 1 1 + E 0 0 * E 2 2 + E 1 1 * E 2 2 - E 0 1 * E 1 0) (E 0 2 * E 2 0),
    habs_sub (E 0 0 * E 1 1 + E 0 0 * E 2 2 + E 1 1 * E 2 2) (E 0 1 * E 1 0),
    habs_add (E 0 0 * E 1 1 + E 0 0 * E 2 2) (E 1 1 * E 2 2),
    habs_add (E 0 0 * E 1 1) (E 0 0 * E 2 2),
    habs_sub (E 0 0 * E 1 1 * E 2 2 + E 0 1 * E 1 2 * E 2 0 + E 0 2 * E 1 0 * E 2 1
      - E 0 0 * E 1 2 * E 2 1 - E 0 1 * E 1 0 * E 2 2) (E 0 2 * E 1 1 * E 2 0),
    habs_sub (E 0 0 * E 1 1 * E 2 2 + E 0 1 * E 1 2 * E 2 0 + E 0 2 * E 1 0 * E 2 1
      - E 0 0 * E 1 2 * E 2 1) (E 0 1 * E 1 0 * E 2 2),
    habs_sub (E 0 0 * E 1 1 * E 2 2 + E 0 1 * E 1 2 * E 2 0 + E 0 2 * E 1 0 * E 2 1)
      (E 0 0 * E 1 2 * E 2 1),
    habs_add (E 0 0 * E 1 1 * E 2 2 + E 0 1 * E 1 2 * E 2 0) (E 0 2 * E 1 0 * E 2 1),
    habs_add (E 0 0 * E 1 1 * E 2 2) (E 0 1 * E 1 2 * E 2 0),
    h2 0 0 1 1, h2 0 0 2 2, h2 1 1 2 2, h2 0 1 1 0, h2 0 2 2 0, h2 1 2 2 1,
    h3 0 0 1 1 2 2, h3 0 1 1 2 2 0, h3 0 2 1 0 2 1,
    h3 0 0 1 2 2 1, h3 0 1 1 0 2 2, h3 0 2 1 1 2 0]

private lemma det_one_add_mem_Icc {E : Mat3} {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 12) (hE : ∀ a b : Fin 3, |E a b| ≤ η) :
    (1 + E).det ∈ Icc (1 / 2 : ℝ) 2 := by
  have hd := abs_le.mp (det_one_add_sub_one_add_trace_le hη0 (by linarith) hE)
  have ht := abs_le.mp (abs_trace_le hE)
  have hsq : 12 * η ^ 2 ≤ 1 / 12 := by nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma adjugate_entry_le_eight {A : Mat3} (hA : ∀ a b : Fin 3, |A a b| ≤ 2)
    (a b : Fin 3) : |A.adjugate a b| ≤ 8 := by
  have h4 : ∀ i j k l : Fin 3, |A i j * A k l| ≤ 4 := fun i j k l ↦ by
    rw [abs_mul]
    exact le_trans (mul_le_mul (hA i j) (hA k l) (abs_nonneg _) (by norm_num)) (by norm_num)
  have hsub8 : ∀ i j k l : Fin 3, |A i j * A k l - A i l * A k j| ≤ 8 := fun i j k l ↦
    by linarith [abs_sub (A i j * A k l) (A i l * A k j), h4 i j k l, h4 i l k j]
  have hneg8 : ∀ i j k l : Fin 3, |-(A i j * A k l) + A i l * A k j| ≤ 8 := fun i j k l ↦ by
    rw [show -(A i j * A k l) + A i l * A k j = A i l * A k j - A i j * A k l by ring]
    linarith [abs_sub (A i l * A k j) (A i j * A k l), h4 i l k j, h4 i j k l]
  fin_cases a <;> fin_cases b <;>
    (simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
      Pi.single_apply]; norm_num)
  · exact hsub8 1 1 2 2
  · exact hneg8 0 1 2 2
  · exact hsub8 0 1 1 2
  · exact hneg8 1 0 2 2
  · exact hsub8 0 0 2 2
  · exact hneg8 0 0 1 2
  · exact hsub8 1 0 2 1
  · exact hneg8 0 0 2 1
  · exact hsub8 0 0 1 1

private lemma inv_one_add_sub_one_sub_le {E : Mat3} {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 12) (hE : ∀ a b : Fin 3, |E a b| ≤ η)
    (a b : Fin 3) : |((1 + E)⁻¹ - (1 - E)) a b| ≤ 144 * η ^ 2 := by
  have hdetIcc := det_one_add_mem_Icc hη0 hη hE
  have hdet_pos : 0 < (1 + E).det := lt_of_lt_of_le (by norm_num) hdetIcc.1
  have hunit : IsUnit (1 + E).det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  have hneuman : (1 + E)⁻¹ - (1 - E) = (1 + E)⁻¹ * (E * E) := by
    have hmul : (1 + E)⁻¹ * (1 + E) = 1 := Matrix.nonsing_inv_mul (1 + E) hunit
    calc (1 + E)⁻¹ - (1 - E)
        = (1 + E)⁻¹ * 1 - ((1 + E)⁻¹ * (1 + E)) * (1 - E) := by rw [mul_one, hmul, one_mul]
      _ = (1 + E)⁻¹ * (1 - (1 + E) * (1 - E)) := by rw [mul_assoc, ← mul_sub]
      _ = (1 + E)⁻¹ * (E * E) := by congr 1; noncomm_ring
  have hA_le : ∀ i j : Fin 3, |(1 + E) i j| ≤ 2 := fun i j ↦ by
    rw [Matrix.add_apply]
    have h1 : |(1 : Mat3) i j| ≤ 1 := by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    linarith [abs_add_le ((1 : Mat3) i j) (E i j), hE i j]
  have hinv_le : ∀ i j : Fin 3, |(1 + E)⁻¹ i j| ≤ 16 := fun i j ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', abs_mul,
      abs_inv, abs_of_pos hdet_pos]
    have hinv_d : (1 + E).det⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hdet_pos (by norm_num)]; linarith [hdetIcc.1]
    exact le_trans (mul_le_mul hinv_d (adjugate_entry_le_eight hA_le i j)
      (abs_nonneg _) (by norm_num)) (by norm_num)
  have hEE_le : ∀ i j : Fin 3, |(E * E) i j| ≤ 3 * η ^ 2 := fun i j ↦ by
    rw [Matrix.mul_apply]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ k : Fin 3, |E i k * E k j|
        ≤ ∑ _k : Fin 3, η ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul, sq]; exact mul_le_mul (hE i k) (hE k j) (abs_nonneg _) hη0
      _ = 3 * η ^ 2 := by simp
  rw [hneuman, Matrix.mul_apply]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ k : Fin 3, |(1 + E)⁻¹ a k * (E * E) k b|
      ≤ ∑ _k : Fin 3, (16 * (3 * η ^ 2)) := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hinv_le a k) (hEE_le k b) (abs_nonneg _) (by norm_num)
    _ = 144 * η ^ 2 := by simp; ring

private lemma esbgkGaussianTr_factorization {ρ c : ℝ} {u v : Vec3} {Pi : Mat3}
    (hc : 0 < c) (hPi : Pi.PosDef) :
    let E : Mat3 := c⁻¹ • (Pi - c • (1 : Mat3))
    let V : Vec3 := (1 / Real.sqrt c) • (v - u)
    esbgkGaussianTr ρ u Pi v =
      esbgkGaussianTr ρ u (c • (1 : Mat3)) v *
        (1 + E).det ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 2) * ⟪V, ((1 + E)⁻¹ - (1 : Mat3)).toEuclideanLin V⟫) := by
  intro E V
  have hc_ne : c ≠ 0 := hc.ne'
  have hPi_eq : Pi = c • (1 + E) := by
    dsimp [E]; rw [smul_add, smul_smul, mul_inv_cancel₀ hc_ne, one_smul, add_sub_cancel]
  have h1_pos : (c • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul hc
  have hdet_E : 0 < (1 + E).det := by
    have hdet_Pi := hPi.det_pos
    rw [hPi_eq, Matrix.det_smul, Fintype.card_fin] at hdet_Pi
    exact pos_of_mul_pos_right hdet_Pi (by positivity)
  have hPi_inv : Pi⁻¹ = c⁻¹ • (1 + E)⁻¹ := by
    rw [hPi_eq]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul,
      Matrix.mul_nonsing_inv (1 + E) (isUnit_iff_ne_zero.mpr hdet_E.ne')]
  have hc1_inv : (c • (1 : Mat3))⁻¹ = c⁻¹ • (1 : Mat3) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul, mul_one]
  have hquad : ∀ M : Mat3,
      ⟪v - u, (c⁻¹ • M).toEuclideanLin (v - u)⟫ = ⟪V, M.toEuclideanLin V⟫ := fun M ↦ by
    rw [quad_form_eq_doubleDot, quad_form_eq_doubleDot, matrixDoubleDot_apply,
      matrixDoubleDot_apply]
    have hsq : (1 / Real.sqrt c) * (1 / Real.sqrt c) = c⁻¹ := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hc.le, one_div]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [outerProduct_apply, Matrix.smul_apply, smul_eq_mul, V, PiLp.smul_apply]
    calc (v - u) a * (v - u) b * (c⁻¹ * M a b)
        = (v - u) a * (v - u) b * ((1 / Real.sqrt c) * (1 / Real.sqrt c) * M a b) := by rw [hsq]
      _ = (1 / Real.sqrt c * (v - u) a) * (1 / Real.sqrt c * (v - u) b) * M a b := by ring
  rw [esbgkGaussianTr_eq_formula ρ u hPi v, esbgkGaussianTr_eq_formula ρ u h1_pos v,
    hPi_inv, hc1_inv, hquad (1 + E)⁻¹, hquad 1]
  have hdet_split : ((2 * Real.pi) • Pi).det =
      ((2 * Real.pi) • (c • (1 : Mat3))).det * (1 + E).det := by
    rw [hPi_eq, Matrix.det_smul, Matrix.det_smul, Matrix.det_smul, Matrix.det_smul,
      Fintype.card_fin, Matrix.det_one, mul_one]; ring
  have hdet_base_pos : 0 < ((2 * Real.pi) • (c • (1 : Mat3))).det := by
    rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]; positivity
  have hrpow : (Real.sqrt (1 + E).det)⁻¹ = (1 + E).det ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hdet_E.le]
  have hexp_diff :
      Real.exp (-(1 / 2) * ⟪V, (1 + E)⁻¹.toEuclideanLin V⟫) =
        Real.exp (-(1 / 2) * ⟪V, (1 : Mat3).toEuclideanLin V⟫) *
          Real.exp (-(1 / 2) * ⟪V, ((1 + E)⁻¹ - (1 : Mat3)).toEuclideanLin V⟫) := by
    rw [← Real.exp_add]; congr 1; rw [map_sub, LinearMap.sub_apply, inner_sub_right]; ring
  rw [hdet_split, Real.sqrt_mul hdet_base_pos.le, hexp_diff, div_mul_eq_div_div,
    div_eq_mul_inv (ρ / _), hrpow]
  ring

private lemma esbgkGaussianTr_iso_isBigO_one {R ρMin ρMax TMin TMax : ℝ}
    {ρ Teq : ℝ → ℝ} {u : ℝ → Vec3}
    (hR : 0 < R) (hρMin : 0 < ρMin) (hTMin : 0 < TMin) (v : Vec3)
    (hρ : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ρ Kn ∈ Icc ρMin ρMax)
    (hTeq : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), Teq Kn ∈ Icc TMin TMax) :
    (fun Kn ↦ esbgkGaussianTr (ρ Kn) (u Kn) ((R * Teq Kn) • (1 : Mat3)) v)
      =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound
    (max ρMax 0 / Real.sqrt ((2 * Real.pi * (R * TMin)) ^ 3)) ?_
  filter_upwards [hρ, hTeq] with Kn hρKn hTeqKn
  have hρ_pos : 0 < ρ Kn := lt_of_lt_of_le hρMin hρKn.1
  have hc_pos : 0 < R * Teq Kn := mul_pos hR (lt_of_lt_of_le hTMin hTeqKn.1)
  have hPi_pos : ((R * Teq Kn) • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul hc_pos
  rw [esbgkGaussianTr_eq_formula (ρ Kn) (u Kn) hPi_pos v, Real.norm_eq_abs, norm_one, mul_one]
  have hdet_ge : (2 * Real.pi * (R * TMin)) ^ 3 ≤
      ((2 * Real.pi) • ((R * Teq Kn) • (1 : Mat3))).det := by
    rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      show (2 * Real.pi) ^ 3 * (R * Teq Kn) ^ 3 = (2 * Real.pi * (R * Teq Kn)) ^ 3 by ring]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTeqKn.1 hR.le) (by positivity)) 3
  have hquad_nn : 0 ≤ ⟪v - u Kn, ((R * Teq Kn) • (1 : Mat3))⁻¹.toEuclideanLin (v - u Kn)⟫ := by
    have hinv : ((R * Teq Kn) • (1 : Mat3))⁻¹ = (R * Teq Kn)⁻¹ • (1 : Mat3) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul,
        mul_one]
    rw [hinv, map_smul, LinearMap.smul_apply, inner_smul_right, quad_form_eq_doubleDot,
      matrixDoubleDot_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_)
    by_cases hab : a = b
    · subst hab; simp only [outerProduct_apply, PiLp.sub_apply, one_apply_eq, mul_one]
      exact mul_self_nonneg _
    · simp [hab]
  have hexp_le : Real.exp (-(1 / 2) *
      ⟪v - u Kn, ((R * Teq Kn) • (1 : Mat3))⁻¹.toEuclideanLin (v - u Kn)⟫) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  rw [abs_of_nonneg (by positivity)]
  calc ρ Kn / Real.sqrt (((2 * Real.pi) • ((R * Teq Kn) • (1 : Mat3))).det) *
        Real.exp (-(1 / 2) *
          ⟪v - u Kn, ((R * Teq Kn) • (1 : Mat3))⁻¹.toEuclideanLin (v - u Kn)⟫)
      ≤ ρ Kn / Real.sqrt (((2 * Real.pi) • ((R * Teq Kn) • (1 : Mat3))).det) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ ≤ max ρMax 0 / Real.sqrt ((2 * Real.pi * (R * TMin)) ^ 3) := by
        rw [mul_one]
        exact div_le_div₀ (le_max_right _ _) (le_trans hρKn.2 (le_max_left _ _))
          (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hdet_ge)

private lemma normalized_E_isBigO {R TMin TMax : ℝ} {Teq : ℝ → ℝ} {Pi : ℝ → Mat3}
    (hR : 0 < R) (hTMin : 0 < TMin)
    (hTeq : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), Teq Kn ∈ Icc TMin TMax)
    (hPi_O : (fun Kn ↦ Pi Kn - (R * Teq Kn) • (1 : Mat3)) =O[𝓝[≠] (0 : ℝ)] id) :
    (fun Kn ↦ ‖(R * Teq Kn)⁻¹ • (Pi Kn - (R * Teq Kn) • (1 : Mat3))‖) =O[𝓝[≠] (0 : ℝ)] id := by
  obtain ⟨B, hB⟩ := hPi_O.bound
  refine Asymptotics.IsBigO.of_bound ((R * TMin)⁻¹ * max B 0) ?_
  filter_upwards [hTeq, hB] with Kn hTeqKn hBKn
  have hc_pos : 0 < R * Teq Kn := mul_pos hR (lt_of_lt_of_le hTMin hTeqKn.1)
  have hinv_le : (R * Teq Kn)⁻¹ ≤ (R * TMin)⁻¹ :=
    inv_anti₀ (mul_pos hR hTMin) (mul_le_mul_of_nonneg_left hTeqKn.1 hR.le)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hc_pos, mul_assoc]
  exact mul_le_mul hinv_le
    (le_trans hBKn (mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg _)))
    (norm_nonneg _) (by positivity)

private lemma eventually_norm_ceVel_le {R TMin TMax UMax : ℝ}
    {Teq : ℝ → ℝ} {u : ℝ → Vec3}
    (hR : 0 < R) (hTMin : 0 < TMin) (hUMax : 0 ≤ UMax) (v : Vec3)
    (hTeq : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), Teq Kn ∈ Icc TMin TMax)
    (hu : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ‖u Kn‖ ≤ UMax) :
    ∀ᶠ Kn in 𝓝[≠] (0 : ℝ),
      ‖(1 / Real.sqrt (R * Teq Kn)) • (v - u Kn)‖ ≤ (‖v‖ + UMax) / Real.sqrt (R * TMin) := by
  filter_upwards [hTeq, hu] with Kn hTeqKn huKn
  rw [norm_smul, Real.norm_eq_abs, one_div, abs_inv,
    abs_of_pos (Real.sqrt_pos.mpr (mul_pos hR (lt_of_lt_of_le hTMin hTeqKn.1))), inv_mul_eq_div]
  exact div_le_div₀ (by positivity)
    (le_trans (norm_sub_le v (u Kn)) (add_le_add le_rfl huKn))
    (Real.sqrt_pos.mpr (mul_pos hR hTMin))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hTeqKn.1 hR.le))

/-- First-order `O(Kn^2)` Taylor linearization of the translational ES-BGK Gaussian distribution
`𝒢_{tr}[ρ, u, Pi](v)` around the isotropic Maxwellian `𝒢_{tr}[ρ, u, R T_{eq} I](v)`. -/
theorem esbgkGaussianTr_linearization {R ρMin ρMax TMin TMax UMax : ℝ}
    {ρ Teq : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 3)} {Pi : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hR : 0 < R) (hρMin : 0 < ρMin) (hTMin : 0 < TMin) (hUMax : 0 ≤ UMax)
    (hρ : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ρ Kn ∈ Icc ρMin ρMax)
    (hTeq : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), Teq Kn ∈ Icc TMin TMax)
    (hu : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ‖u Kn‖ ≤ UMax)
    (hPi : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), (Pi Kn).PosDef)
    (hPi_O : (fun Kn ↦ Pi Kn - (R * Teq Kn) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      =O[𝓝[≠] (0 : ℝ)] id)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (fun Kn ↦ esbgkGaussianTr (ρ Kn) (u Kn) (Pi Kn) v -
      esbgkGaussianTr (ρ Kn) (u Kn) ((R * Teq Kn) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) v -
      esbgkGaussianTr (ρ Kn) (u Kn) ((R * Teq Kn) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) v *
        ((1 / 2) * matrixDoubleDot
          (outerProduct ((1 / Real.sqrt (R * Teq Kn)) • (v - u Kn))
            ((1 / Real.sqrt (R * Teq Kn)) • (v - u Kn)) - 1)
          ((R * Teq Kn)⁻¹ • (Pi Kn - (R * Teq Kn) • (1 : Matrix (Fin 3) (Fin 3) ℝ)))))
      =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2) := by
  let E : ℝ → Mat3 := fun Kn ↦ (R * Teq Kn)⁻¹ • (Pi Kn - (R * Teq Kn) • (1 : Mat3))
  let V : ℝ → Vec3 := fun Kn ↦ (1 / Real.sqrt (R * Teq Kn)) • (v - u Kn)
  let G0 : ℝ → ℝ := fun Kn ↦ esbgkGaussianTr (ρ Kn) (u Kn) ((R * Teq Kn) • (1 : Mat3)) v
  let VMax : ℝ := (‖v‖ + UMax) / Real.sqrt (R * TMin)
  have hE_O : (fun Kn ↦ ‖E Kn‖) =O[𝓝[≠] (0 : ℝ)] id := normalized_E_isBigO hR hTMin hTeq hPi_O
  have hV_le : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ‖V Kn‖ ≤ VMax :=
    eventually_norm_ceVel_le hR hTMin hUMax v hTeq hu
  have hE_small : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ‖E Kn‖ ≤ 1 / 12 := by
    obtain ⟨B, hB⟩ := hE_O.bound
    have hB1 : (0 : ℝ) < max B 0 + 1 := by positivity
    set δ0 : ℝ := (1 / 12) / (max B 0 + 1)
    have hδ0 : 0 < δ0 := div_pos (by norm_num) hB1
    filter_upwards [hB,
      nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ0) hδ0)] with Kn hBKn hKn
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), id, Real.norm_eq_abs] at hBKn
    have h1 : B * |Kn| ≤ (max B 0 + 1) * δ0 :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left B 0]) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (abs_lt.mpr hKn).le hB1.le)
    rw [show (max B 0 + 1) * δ0 = 1 / 12 by dsimp [δ0]; field_simp [hB1.ne']] at h1
    exact le_trans hBKn h1
  have hsqE := isBigO_sq_of_isBigO_id hE_O
  -- Step 1: `(1 + E).det ^ (-1/2) = 1 - (1/2) E.trace + O(Kn^2)`
  have hdet_rpow :
      (fun Kn ↦ (1 + E Kn).det ^ (-(1 / 2 : ℝ)) - 1 - (-(1 / 2 : ℝ) * (E Kn).trace))
        =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2) := by
    have hsub : Icc (1 / 2 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1
    obtain ⟨C, hC0, hC⟩ := taylor_order2_Icc (g := fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)))
      (g' := fun x : ℝ ↦ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ) - 1)) isOpen_Ioi hsub
      (contDiffOn_id.rpow_const_of_ne fun _ hx ↦ hx.ne')
      (fun x hx ↦ by simpa using (hasDerivAt_id x).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hx.ne'))
    obtain ⟨B, hB⟩ := hsqE.bound
    refine Asymptotics.IsBigO.of_bound ((16 * C + 6) * max B 0) ?_
    filter_upwards [hE_small, hB] with Kn hEsm hBKn
    have hEent := entry_abs_le_norm (E Kn)
    have htay := hC (1 + E Kn).det (det_one_add_mem_Icc (norm_nonneg _) hEsm hEent) 1
      ⟨by norm_num, by norm_num⟩
    simp only [Real.one_rpow, mul_one] at htay
    have hdet_approx := det_one_add_sub_one_add_trace_le (norm_nonneg _) (by linarith) hEent
    have htr := abs_trace_le hEent
    have hdet_sub1 : |(1 + E Kn).det - 1| ≤ 4 * ‖E Kn‖ := by
      have h12 : 12 * ‖E Kn‖ ^ 2 ≤ ‖E Kn‖ := by nlinarith [norm_nonneg (E Kn)]
      rw [show (1 + E Kn).det - 1 = ((1 + E Kn).det - (1 + (E Kn).trace)) + (E Kn).trace by ring]
      linarith [abs_add_le ((1 + E Kn).det - (1 + (E Kn).trace)) (E Kn).trace]
    have hsq_det : ((1 + E Kn).det - 1) ^ 2 ≤ 16 * ‖E Kn‖ ^ 2 := by
      rw [← sq_abs ((1 + E Kn).det - 1)]
      nlinarith [abs_nonneg ((1 + E Kn).det - 1), norm_nonneg (E Kn)]
    rw [Real.norm_eq_abs, show (1 + E Kn).det ^ (-(1 / 2 : ℝ)) - 1 - -(1 / 2 : ℝ) * (E Kn).trace =
        ((1 + E Kn).det ^ (-(1 / 2 : ℝ)) - 1 - -(1 / 2 : ℝ) * ((1 + E Kn).det - 1)) -
          (1 / 2 : ℝ) * ((1 + E Kn).det - (1 + (E Kn).trace)) by ring]
    have htri := abs_sub
      ((1 + E Kn).det ^ (-(1 / 2 : ℝ)) - 1 - -(1 / 2 : ℝ) * ((1 + E Kn).det - 1))
      ((1 / 2 : ℝ) * ((1 + E Kn).det - (1 + (E Kn).trace)))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    have hbound : |(1 + E Kn).det ^ (-(1 / 2 : ℝ)) - 1 - -(1 / 2 : ℝ) * ((1 + E Kn).det - 1) -
        1 / 2 * ((1 + E Kn).det - (1 + (E Kn).trace))| ≤ (16 * C + 6) * ‖E Kn‖ ^ 2 := by
      nlinarith [htay, hsq_det, hdet_approx]
    refine le_trans hbound ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hBKn
    exact le_trans hBKn (mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg _))
  -- Step 2: `exp (-(1/2) ⟨V, ((1 + E)⁻¹ - 1) V⟩) = 1 + (1/2) (V⊗V : E) + O(Kn^2)`
  let xFn : ℝ → ℝ := fun Kn ↦ -(1 / 2) * ⟪V Kn, ((1 + E Kn)⁻¹ - (1 : Mat3)).toEuclideanLin (V Kn)⟫
  let linExp : ℝ → ℝ := fun Kn ↦ (1 / 2) * matrixDoubleDot (outerProduct (V Kn) (V Kn)) (E Kn)
  have hexp_lin :
      (fun Kn ↦ Real.exp (xFn Kn) - 1 - linExp Kn) =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2) := by
    let Mexp : ℝ := 60 * VMax ^ 2
    obtain ⟨C, hC0, hC⟩ := taylor_order2_Icc (s := Set.univ) (lo := -Mexp) (hi := Mexp)
      isOpen_univ (subset_univ _) Real.contDiff_exp.contDiffOn
      (fun x _ ↦ Real.hasDerivAt_exp x)
    obtain ⟨B, hB⟩ := hsqE.bound
    let K : ℝ := C * (60 * VMax ^ 2) ^ 2 + 648 * VMax ^ 2
    refine Asymptotics.IsBigO.of_bound (K * max B 0) ?_
    filter_upwards [hE_small, hV_le, hB] with Kn hEsm hVKn hBKn
    have hEent := entry_abs_le_norm (E Kn)
    have hVsq : ‖V Kn‖ ^ 2 ≤ VMax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hVKn 2
    have hVE0 : 0 ≤ VMax ^ 2 * ‖E Kn‖ := mul_nonneg (sq_nonneg VMax) (norm_nonneg _)
    have hdiff_mat : xFn Kn - linExp Kn =
        -(1 / 2) * ⟪V Kn, ((1 + E Kn)⁻¹ - (1 - E Kn)).toEuclideanLin (V Kn)⟫ := by
      dsimp [xFn, linExp]; rw [← quad_form_eq_doubleDot]
      rw [show (1 + E Kn)⁻¹ - (1 - E Kn) = ((1 + E Kn)⁻¹ - (1 : Mat3)) + E Kn by abel,
        map_add, LinearMap.add_apply, inner_add_right]; ring
    have hdiff_le : |xFn Kn - linExp Kn| ≤ 648 * VMax ^ 2 * ‖E Kn‖ ^ 2 := by
      rw [hdiff_mat, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hq := abs_quad_form_le (V Kn) ((1 + E Kn)⁻¹ - (1 - E Kn))
        (inv_one_add_sub_one_sub_le (norm_nonneg _) hEsm hEent)
      nlinarith [sq_nonneg ‖E Kn‖]
    have hlin_le : |linExp Kn| ≤ (9 / 2) * VMax ^ 2 * ‖E Kn‖ := by
      dsimp [linExp]; rw [← quad_form_eq_doubleDot, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hq := abs_quad_form_le (V Kn) (E Kn) hEent
      nlinarith [norm_nonneg (E Kn)]
    have hx_le : |xFn Kn| ≤ 60 * VMax ^ 2 * ‖E Kn‖ := by
      rw [show xFn Kn = (xFn Kn - linExp Kn) + linExp Kn by ring]
      nlinarith [abs_add_le (xFn Kn - linExp Kn) (linExp Kn), hVE0]
    have hx_Icc : xFn Kn ∈ Icc (-Mexp) Mexp := abs_le.mp (by dsimp [Mexp]; nlinarith [hVE0])
    have h0_Icc : (0 : ℝ) ∈ Icc (-Mexp) Mexp :=
      ⟨by dsimp [Mexp]; linarith [sq_nonneg VMax], by dsimp [Mexp]; positivity⟩
    have htay := hC (xFn Kn) hx_Icc 0 h0_Icc
    simp only [Real.exp_zero, one_mul, sub_zero] at htay
    have hxsq : (xFn Kn) ^ 2 ≤ (60 * VMax ^ 2) ^ 2 * ‖E Kn‖ ^ 2 := by
      rw [← sq_abs (xFn Kn)]
      simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hx_le 2
    rw [Real.norm_eq_abs, show Real.exp (xFn Kn) - 1 - linExp Kn =
        (Real.exp (xFn Kn) - 1 - xFn Kn) + (xFn Kn - linExp Kn) by ring]
    have hbound : |Real.exp (xFn Kn) - 1 - xFn Kn + (xFn Kn - linExp Kn)| ≤ K * ‖E Kn‖ ^ 2 := by
      have htri := abs_add_le (Real.exp (xFn Kn) - 1 - xFn Kn) (xFn Kn - linExp Kn)
      dsimp [K]; nlinarith [htay, hxsq, hdiff_le]
    refine le_trans hbound ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by dsimp [K]; positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hBKn
    exact le_trans hBKn (mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg _))
  -- Step 3: Combine determinant and exponential factors and multiply by `G0`
  have htr_O : (fun Kn ↦ -(1 / 2 : ℝ) * (E Kn).trace) =O[𝓝[≠] (0 : ℝ)] id := by
    obtain ⟨B, hB⟩ := hE_O.bound
    refine Asymptotics.IsBigO.of_bound ((3 / 2) * max B 0) ?_
    filter_upwards [hB] with Kn hBKn
    have htr := abs_trace_le (entry_abs_le_norm (E Kn))
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hBKn
    have hle := le_trans hBKn (mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg _))
    linarith
  have hlinExp_O : linExp =O[𝓝[≠] (0 : ℝ)] id := by
    obtain ⟨B, hB⟩ := hE_O.bound
    refine Asymptotics.IsBigO.of_bound ((9 / 2) * VMax ^ 2 * max B 0) ?_
    filter_upwards [hV_le, hB] with Kn hVKn hBKn
    rw [Real.norm_eq_abs]
    dsimp [linExp]
    rw [← quad_form_eq_doubleDot, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hq := abs_quad_form_le (V Kn) (E Kn) (entry_abs_le_norm (E Kn))
    have hVsq : ‖V Kn‖ ^ 2 ≤ VMax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hVKn 2
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), id, Real.norm_eq_abs] at hBKn
    have hle : ‖E Kn‖ ≤ max B 0 * |Kn| :=
      le_trans hBKn (mul_le_mul_of_nonneg_right (le_max_left B 0) (abs_nonneg _))
    calc (1 / 2) * |⟪V Kn, (E Kn).toEuclideanLin (V Kn)⟫|
        ≤ (1 / 2) * (9 * VMax ^ 2 * ‖E Kn‖) := by nlinarith [norm_nonneg (E Kn)]
      _ ≤ (1 / 2) * (9 * VMax ^ 2 * (max B 0 * |Kn|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by norm_num)
      _ = (9 / 2) * VMax ^ 2 * max B 0 * |Kn| := by ring
  have hprod := isBigO_product_linearization
    (a₁ := fun Kn ↦ (1 + E Kn).det ^ (-(1 / 2 : ℝ))) (b₁ := fun _ ↦ (1 : ℝ))
    (δ₁ := fun Kn ↦ -(1 / 2 : ℝ) * (E Kn).trace)
    (a₂ := fun Kn ↦ Real.exp (xFn Kn)) (b₂ := fun _ ↦ (1 : ℝ)) (δ₂ := linExp)
    (Asymptotics.isBigO_refl _ _) (Asymptotics.isBigO_refl _ _) htr_O hlinExp_O
    (by simpa using hdet_rpow) (by simpa using hexp_lin)
  have hG0_O : G0 =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    esbgkGaussianTr_iso_isBigO_one hR hρMin hTMin v hρ hTeq
  have hfull := isBigO_mul_one hG0_O hprod
  refine hfull.congr' ?_ (Filter.EventuallyEq.refl _ _)
  filter_upwards [hTeq, hPi] with Kn hTeqKn hPiKn
  have hfac := esbgkGaussianTr_factorization (ρ := ρ Kn) (u := u Kn) (v := v)
    (mul_pos hR (lt_of_lt_of_le hTMin hTeqKn.1)) hPiKn
  dsimp only [G0, E, V, xFn, linExp] at hfac ⊢
  rw [hfac, doubleDot_sub_one]; ring

/-! ### 5. Full Factored ES-BGK Target Gaussian Linearization -/

/-- First-order `O(Kn^2)` Taylor linearization of the full factored ES-BGK target Gaussian
`𝒢[ρ, u, Pi, T_{rot}^{rel}, T_{vib}^{rel}](v, ε, i)` around the local Maxwellian
`ℳ[ρ, u, T_{eq}](v, ε, i)`. -/
theorem esbgkGaussianParam_linearization {δ R T₀ ρMin ρMax TMin TMax UMax : ℝ}
    {ρ Teq TrotRel TvibRel : ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3)} {Pi : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρMin : 0 < ρMin) (hTMin : 0 < TMin)
    (hUMax : 0 ≤ UMax)
    (hρ : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ρ Kn ∈ Icc ρMin ρMax)
    (hTeq : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), Teq Kn ∈ Icc TMin TMax)
    (hu : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ‖u Kn‖ ≤ UMax)
    (hPi : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), (Pi Kn).PosDef)
    (hPi_O : (fun Kn ↦ Pi Kn - (R * Teq Kn) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      =O[𝓝[≠] (0 : ℝ)] id)
    (hTrot : (fun Kn ↦ TrotRel Kn - Teq Kn) =O[𝓝[≠] (0 : ℝ)] id)
    (hTvib : (fun Kn ↦ TvibRel Kn - Teq Kn) =O[𝓝[≠] (0 : ℝ)] id)
    (v : EuclideanSpace ℝ (Fin 3)) {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    (fun Kn ↦ esbgkGaussianParam δ R T₀ (ρ Kn) (u Kn) (Pi Kn) (TrotRel Kn) (TvibRel Kn) v ε i -
      localMaxwellianParam δ R T₀ (ρ Kn) (u Kn) (Teq Kn) v ε i -
      localMaxwellianParam δ R T₀ (ρ Kn) (u Kn) (Teq Kn) v ε i *
        ((1 / 2) * matrixDoubleDot
            (outerProduct ((1 / Real.sqrt (R * Teq Kn)) • (v - u Kn))
              ((1 / Real.sqrt (R * Teq Kn)) • (v - u Kn)) - 1)
            ((R * Teq Kn)⁻¹ • (Pi Kn - (R * Teq Kn) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) +
          (ε / (R * Teq Kn) - δ / 2) * ((TrotRel Kn - Teq Kn) / Teq Kn) +
          ((i : ℝ) * T₀ / Teq Kn - vibDof T₀ (Teq Kn) / 2) * ((TvibRel Kn - Teq Kn) / Teq Kn)))
      =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2) := by
  let b₁ : ℝ → ℝ := fun Kn ↦ esbgkGaussianTr (ρ Kn) (u Kn) ((R * Teq Kn) • (1 : Mat3)) v
  let δ₁ : ℝ → ℝ := fun Kn ↦ (1 / 2) * matrixDoubleDot
    (outerProduct ((1 / Real.sqrt (R * Teq Kn)) • (v - u Kn))
      ((1 / Real.sqrt (R * Teq Kn)) • (v - u Kn)) - 1)
    ((R * Teq Kn)⁻¹ • (Pi Kn - (R * Teq Kn) • (1 : Mat3)))
  let b₂ : ℝ → ℝ := fun Kn ↦ esbgkGaussianRot δ R (Teq Kn) ε
  let δ₂ : ℝ → ℝ := fun Kn ↦ (ε / (R * Teq Kn) - δ / 2) * ((TrotRel Kn - Teq Kn) / Teq Kn)
  let b₃ : ℝ → ℝ := fun Kn ↦ esbgkGaussianVib T₀ (Teq Kn) i
  let δ₃ : ℝ → ℝ := fun Kn ↦
    ((i : ℝ) * T₀ / Teq Kn - vibDof T₀ (Teq Kn) / 2) * ((TvibRel Kn - Teq Kn) / Teq Kn)
  have hsub : Icc TMin TMax ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_of_lt_of_le hTMin hx.1
  have hcont_O : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc TMin TMax) →
      (fun Kn ↦ g (Teq Kn)) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := fun hg ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    refine Asymptotics.IsBigO.of_bound M ?_
    filter_upwards [hTeq] with Kn hTeqKn; simpa using hM (Teq Kn) hTeqKn
  have hb₁ : b₁ =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    esbgkGaussianTr_iso_isBigO_one hR hρMin hTMin v hρ hTeq
  have hb₂ : b₂ =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    hcont_O ((contDiffOn_esbgkGaussianRot (δ := δ) hR hε).continuousOn.mono hsub)
  have hb₃ : b₃ =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    hcont_O ((contDiffOn_esbgkGaussianVib (T₀ := T₀) i).continuousOn.mono hsub)
  have hδ₁ : δ₁ =O[𝓝[≠] (0 : ℝ)] id := by
    let VMax : ℝ := (‖v‖ + UMax) / Real.sqrt (R * TMin)
    obtain ⟨B, hB⟩ := (normalized_E_isBigO hR hTMin hTeq hPi_O).bound
    refine Asymptotics.IsBigO.of_bound (((9 / 2) * VMax ^ 2 + 3 / 2) * max B 0) ?_
    filter_upwards [eventually_norm_ceVel_le hR hTMin hUMax v hTeq hu, hB] with Kn hVKn hBKn
    set E := (R * Teq Kn)⁻¹ • (Pi Kn - (R * Teq Kn) • (1 : Mat3))
    set V := (1 / Real.sqrt (R * Teq Kn)) • (v - u Kn)
    have hVsq : ‖V‖ ^ 2 ≤ VMax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hVKn 2
    have hEent := entry_abs_le_norm E
    have htr := abs_trace_le hEent
    have hq : |matrixDoubleDot (outerProduct V V) E| ≤ 9 * ‖V‖ ^ 2 * ‖E‖ := by
      rw [← quad_form_eq_doubleDot]; exact abs_quad_form_le V E hEent
    rw [Real.norm_eq_abs]; dsimp [δ₁]
    rw [doubleDot_sub_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hBKn
    have hEle := le_trans hBKn (mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg _))
    have hdd : |matrixDoubleDot (outerProduct V V) E - E.trace| ≤ (9 * VMax ^ 2 + 3) * ‖E‖ := by
      have htri := abs_sub (matrixDoubleDot (outerProduct V V) E) E.trace
      nlinarith [norm_nonneg E, sq_nonneg VMax]
    calc (1 / 2) * |matrixDoubleDot (outerProduct V V) E - E.trace|
        ≤ ((9 / 2) * VMax ^ 2 + 3 / 2) * ‖E‖ := by linarith
      _ ≤ ((9 / 2) * VMax ^ 2 + 3 / 2) * (max B 0 * ‖id Kn‖) :=
          mul_le_mul_of_nonneg_left hEle (by positivity)
      _ = ((9 / 2) * VMax ^ 2 + 3 / 2) * max B 0 * ‖id Kn‖ := by ring
  have hδ₂ : δ₂ =O[𝓝[≠] (0 : ℝ)] id := by
    have hcoeff := hcont_O (g := fun T : ℝ ↦ (ε / (R * T) - δ / 2) / T) <|
      ((continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun T hT ↦ (mul_pos hR (hsub hT)).ne').sub continuousOn_const).div
        continuousOn_id (fun T hT ↦ (hsub hT).ne')
    refine (isBigO_mul_one hcoeff hTrot).congr' ?_ (Filter.EventuallyEq.refl _ _)
    filter_upwards with Kn; dsimp [δ₂]; ring
  have hδ₃ : δ₃ =O[𝓝[≠] (0 : ℝ)] id := by
    have hvib_cont : ContinuousOn (fun T : ℝ ↦ vibDof T₀ T) (Icc TMin TMax) := by
      rw [show (fun T : ℝ ↦ vibDof T₀ T) = fun T ↦ (2 * T₀ / T) / (Real.exp (T₀ / T) - 1) by
        ext T; rw [vibDof_apply]]
      exact (continuousOn_const.div continuousOn_id fun T hT ↦ (hsub hT).ne').div
        ((Real.continuous_exp.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun T hT ↦ (hsub hT).ne')).sub
          continuousOn_const)
        (fun T hT ↦ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hT₀ (hsub hT)))).ne')
    have hcoeff := hcont_O (g := fun T : ℝ ↦ ((i : ℝ) * T₀ / T - vibDof T₀ T / 2) / T) <|
      ((continuousOn_const.div continuousOn_id fun T hT ↦ (hsub hT).ne').sub
        (hvib_cont.div_const 2)).div continuousOn_id (fun T hT ↦ (hsub hT).ne')
    refine (isBigO_mul_one hcoeff hTvib).congr' ?_ (Filter.EventuallyEq.refl _ _)
    filter_upwards with Kn; dsimp [δ₃]; ring
  have h12 := isBigO_product_linearization hb₁ hb₂ hδ₁ hδ₂
    (esbgkGaussianTr_linearization hR hρMin hTMin hUMax hρ hTeq hu hPi hPi_O v)
    (esbgkGaussianRot_linearization hδ hR hTMin hε hTeq hTrot)
  have h123 := isBigO_product_linearization (by simpa using hb₁.mul hb₂) hb₃ (hδ₁.add hδ₂) hδ₃
    h12 (esbgkGaussianVib_linearization hT₀ hTMin i hTeq hTvib)
  refine h123.congr' ?_ (Filter.EventuallyEq.refl _ _)
  filter_upwards with Kn
  simp only [esbgkGaussianParam_apply, localMaxwellianParam_apply, b₁, δ₁, b₂, δ₂, b₃, δ₃]

end Papers.arxiv_2202_10906
