module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quinn T. Kolt, Steven J. Kilner, David L.
   Farnsworth, "A table of Legendre-transformation pairs with methodologies for construction,
   authentication, and approximation of pairs", arXiv:2208.05043 (v1),
   https://arxiv.org/abs/2208.05043. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2208_05043.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Section 5 and Trigonometric Legendre-Transformation Pairs

Formalization of Section 5 (`\eqref{usageex}`, Example , Figures
and ) and Table 1, Part IV, Entries `IV.1`–`IV.12` (*Trigonometric Functions*) from
Kolt, Kilner, and Farnsworth (`arXiv:2208.05043v1`).

## Formalization Notes

* Section 5 (line 337) describes `\eqref{usageex}` as extending the *first* part of Entry `IV.1`
  (`sin x` on `(-π / 2, 0)`, convex, supremum `-(π / 2) m + 1` for `m ≤ 0`), whereas
  `\eqref{usageex}` prints `(π / 2) m - 1` for `m ≤ 0` and `m \arccos m - \sqrt{1 - m^2}` for
  `0 < m < 1`, which is the concave infimum on `[0, π / 2]` (the *second* part of Entry `IV.1`).
* Table 1, Part IV, Entry `IV.2` (`cos x` on `π / 2 < x < π`, `-1 < m < 0`, line 855) omits the
  minus sign inside `\arccos` and prints `m \arccos \sqrt{1 - m^2} + \sqrt{1 - m^2}` instead of
  `m \arccos(-\sqrt{1 - m^2}) + \sqrt{1 - m^2}` (verified in `cos_Ioo_pos_printed_dual_ne`).
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2208_05043.LegendreTransform

/-! ### Internal symmetry, affine covariance, and trigonometric helpers -/

private lemma symm_Ioo_zero_iff (b x : ℝ) : x ∈ Set.Ioo (-b) 0 ↔ -x ∈ Set.Ioo 0 b :=
  ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩, fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
private lemma symm_Ioo_one_iff (m : ℝ) : m ∈ Set.Ioo (-1 : ℝ) 0 ↔ -m ∈ Set.Ioo (0 : ℝ) 1 :=
  symm_Ioo_zero_iff 1 m
private lemma sub_pi_Ioo_iff (x : ℝ) :
    x ∈ Set.Ioo (Real.pi / 2) Real.pi ↔ Real.pi - x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
  ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩, fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
private lemma neIoo {a b : ℝ} (h : a < b) : (Set.Ioo a b).Nonempty :=
  ⟨(a + b) / 2, by linarith, by linarith⟩

private lemma isLegendrePairOn_affine {f f₂ g g₂ : ℝ → ℝ} {U U' V V' : Set ℝ} (a s c d : ℝ)
    (ha : a ^ 2 = 1) (hs : s ^ 2 = 1) (hpair : IsLegendrePairOn f g U V)
    (hf₂ : ∀ x : ℝ, f₂ x = a * f (s * x + c) + d) (hU' : ∀ x : ℝ, x ∈ U' ↔ s * x + c ∈ U)
    (hV' : ∀ m : ℝ, m ∈ V' ↔ (a * s) * m ∈ V)
    (hg₂ : ∀ m ∈ V', g₂ m = a * g ((a * s) * m) - s * c * m - d) :
    IsLegendrePairOn f₂ g₂ U' V' := by
  have hd : ∀ x ∈ U', HasDerivAt f₂ (a * s * deriv f (s * x + c)) x := fun x hx ↦
    ((((hpair.hasDerivAt ((hU' x).mp hx)).comp x
      (((hasDerivAt_id x).const_mul s).add_const c)).const_mul a).add_const d |>.congr_deriv
      (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall hf₂)
  have hdeq : ∀ x ∈ U', deriv f₂ x = a * s * deriv f (s * x + c) := fun x hx ↦ (hd x hx).deriv
  have has2 : (a * s) * (a * s) = 1 := by linear_combination (a ^ 2) * hs + ha
  have hmaps : Set.MapsTo (deriv f₂) U' V' := fun x hx ↦ by
    rw [hdeq x hx, hV']; convert hpair.bijOn_deriv.mapsTo ((hU' x).mp hx) using 1
    linear_combination (a ^ 2 * deriv f (s * x + c)) * hs + deriv f (s * x + c) * ha
  refine isLegendrePairOn_iff.mpr ⟨fun x hx ↦ (hd x hx).differentiableAt, ⟨hmaps,
    fun x hx y hy hxy ↦ by
      rw [hdeq x hx, hdeq y hy] at hxy
      have h1 : deriv f (s * x + c) = deriv f (s * y + c) := by
        linear_combination (a * s) * hxy - (deriv f (s * x + c) - deriv f (s * y + c)) * has2
      linear_combination s * hpair.bijOn_deriv.injOn ((hU' x).mp hx) ((hU' y).mp hy) h1 -
        (x - y) * hs,
    fun m hm ↦ by
      obtain ⟨u, hu, hdu⟩ := hpair.bijOn_deriv.surjOn ((hV' m).mp hm)
      have hsu : s * (s * (u - c)) + c = u := by linear_combination (u - c) * hs
      refine ⟨s * (u - c), (hU' _).mpr (hsu.symm ▸ hu), ?_⟩
      rw [hdeq _ ((hU' _).mpr (hsu.symm ▸ hu)), hsu, hdu]; linear_combination m * has2⟩,
    fun x hx ↦ by
      have h1 : (a * s) * (a * s * deriv f (s * x + c)) = deriv f (s * x + c) := by
        linear_combination (deriv f (s * x + c)) * has2
      rw [hg₂ _ (hmaps hx), hdeq x hx, h1, hpair.dual_deriv_eq ((hU' x).mp hx), hf₂ x]
      linear_combination -(a * c * deriv f (s * x + c)) * hs⟩
private lemma isLegendrePairOn_odd_half_pi {f g g' : ℝ → ℝ} {V : Set ℝ}
    (hpair : IsLegendrePairOn f g (Set.Ioo 0 (Real.pi / 2)) V) (hodd : ∀ x : ℝ, f (-x) = -f x)
    (hg' : ∀ m ∈ V, g' m = -g m) : IsLegendrePairOn f g' (Set.Ioo (-(Real.pi / 2)) 0) V :=
  isLegendrePairOn_affine (-1) (-1) 0 0 (by norm_num) (by norm_num) hpair
    (fun x ↦ by simp [hodd x]) (fun x ↦ by simpa using symm_Ioo_zero_iff (Real.pi / 2) x)
    (fun _ ↦ by simp) (fun m hm ↦ by simp [hg' m hm])
private lemma convexOn_Ioo_of_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (hmono : MonotoneOn f' (Set.Ioo a b)) :
    ConvexOn ℝ (Set.Ioo a b) f :=
  MonotoneOn.convexOn_of_deriv (convex_Ioo _ _) hd.continuousOn (by rwa [isOpen_Ioo.interior_eq])
    (by rw [isOpen_Ioo.interior_eq]; exact hmono.congr fun x hx ↦ ((hf x hx).deriv).symm)
private lemma concaveOn_Ioo_of_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (hanti : AntitoneOn f' (Set.Ioo a b)) :
    ConcaveOn ℝ (Set.Ioo a b) f :=
  AntitoneOn.concaveOn_of_deriv (convex_Ioo _ _) hd.continuousOn (by rwa [isOpen_Ioo.interior_eq])
    (by rw [isOpen_Ioo.interior_eq]; exact hanti.congr fun x hx ↦ ((hf x hx).deriv).symm)
private lemma isConvexLegendreOn_Ioo {f f' g : ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (hab : a < b)
    (hpair : IsLegendrePairOn f g (Set.Ioo a b) V)
    (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (hmono : MonotoneOn f' (Set.Ioo a b)) :
    IsConvexLegendreOn f g (Set.Ioo a b) V :=
  hpair.isConvexLegendreOn (neIoo hab) (convexOn_Ioo_of_deriv hpair.differentiableOn hf hmono)
private lemma isConcaveLegendreOn_Ioo {f f' g : ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (hab : a < b)
    (hpair : IsLegendrePairOn f g (Set.Ioo a b) V)
    (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (hanti : AntitoneOn f' (Set.Ioo a b)) :
    IsConcaveLegendreOn f g (Set.Ioo a b) V :=
  hpair.isConcaveLegendreOn (neIoo hab) (concaveOn_Ioo_of_deriv hpair.differentiableOn hf hanti)
private lemma convexOn_affine_shift {f f₂ : ℝ → ℝ} {U U' : Set ℝ} (s c d : ℝ)
    (hconv : ConvexOn ℝ U f) (hU' : Convex ℝ U') (hf₂ : ∀ x : ℝ, f₂ x = f (s * x + c) + d)
    (hmap : ∀ x ∈ U', s * x + c ∈ U) : ConvexOn ℝ U' f₂ :=
  ⟨hU', fun x hx y hy u v hu hv huv ↦ by
    have h := hconv.2 (hmap x hx) (hmap y hy) hu hv huv; simp only [smul_eq_mul] at h ⊢
    have : u * d + v * d = d := by linear_combination d * huv
    rw [hf₂, hf₂, hf₂, show s * (u * x + v * y) + c = u * (s * x + c) + v * (s * y + c) by
      linear_combination -c * huv]; linarith⟩
private lemma isConcaveLegendreOn_of_affine {f f₂ g₂ : ℝ → ℝ} {U U' V' : Set ℝ} (a s c d : ℝ)
    (hne : U'.Nonempty) (hU' : Convex ℝ U') (hconv : ConvexOn ℝ U (fun x ↦ -(a * f x)))
    (hpair₂ : IsLegendrePairOn f₂ g₂ U' V') (hf₂ : ∀ x : ℝ, f₂ x = a * f (s * x + c) + d)
    (hmap : ∀ x ∈ U', s * x + c ∈ U) : IsConcaveLegendreOn f₂ g₂ U' V' := by
  have hc₁ : ConvexOn ℝ U' (fun x ↦ -(a * f (s * x + c)) + -d) :=
    convexOn_affine_shift s c (-d) hconv hU' (fun _ ↦ rfl) hmap
  exact hpair₂.isConcaveLegendreOn hne (by
    convert hc₁.neg using 1; ext x; dsimp only [Pi.neg_apply]; rw [hf₂ x]; ring)
private lemma isConcaveLegendreOn_of_odd_monotoneOn {f f' g g' : ℝ → ℝ} {b : ℝ} {V : Set ℝ}
    (hb : 0 < b) (hpair : IsLegendrePairOn f g (Set.Ioo 0 b) V) (hodd : ∀ x : ℝ, f (-x) = -f x)
    (hg' : ∀ m ∈ V, g' m = -g m) (hf : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Set.Ioo 0 b)) : IsConcaveLegendreOn f g' (Set.Ioo (-b) 0) V :=
  isConcaveLegendreOn_Ioo (by linarith)
    (isLegendrePairOn_affine (-1) (-1) 0 0 (by norm_num) (by norm_num) hpair
      (fun x ↦ by simp [hodd x]) (fun x ↦ by simpa using symm_Ioo_zero_iff b x)
      (fun _ ↦ by simp) (fun m hm ↦ by simp [hg' m hm]))
    (fun x hx ↦ (((hf (-x) ((symm_Ioo_zero_iff b x).mp hx)).comp x
      (hasDerivAt_id x).neg).neg.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [hodd t]))
    fun _ hx _ hy hxy ↦ hmono ((symm_Ioo_zero_iff b _).mp hy) ((symm_Ioo_zero_iff b _).mp hx)
      (neg_le_neg hxy)
private lemma sqrt_one_sub_sq_mem_Ioo {m : ℝ} (hm : m ∈ Set.Ioo (-1 : ℝ) 1) (hm0 : m ≠ 0) :
    √(1 - m ^ 2) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm0
  have hm2_lt : m ^ 2 < 1 := by nlinarith [hm.1, hm.2]
  exact ⟨Real.sqrt_pos.mpr (by linarith), (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩
private lemma cos_Ioo_pos_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    Real.cos x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩,
    Real.cos_zero ▸ Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hx.1.le, by linarith [hx.2, Real.pi_pos]⟩ hx.1⟩
private lemma sin_Ioo_pos_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    Real.sin x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos]),
    Real.sin_pi_div_two ▸ Real.strictMonoOn_sin ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩
      (Set.right_mem_Icc.mpr (by linarith [Real.pi_pos])) hx.2⟩
private lemma monotoneOn_sin_Ioo_pos : MonotoneOn Real.sin (Set.Ioo 0 (Real.pi / 2)) :=
  Real.strictMonoOn_sin.monotoneOn.mono <| Set.Ioo_subset_Icc_self.trans
    (Set.Icc_subset_Icc_left (by linarith [Real.pi_pos]))
private lemma antitoneOn_cos_Ioo_pos : AntitoneOn Real.cos (Set.Ioo 0 (Real.pi / 2)) :=
  Real.strictAntiOn_cos.antitoneOn.mono <| Set.Ioo_subset_Icc_self.trans
    (Set.Icc_subset_Icc_right (half_le_self Real.pi_pos.le))
private lemma hasDerivAt_mul_sub_sin (m t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ m * s - Real.sin s) (m - Real.cos t) t :=
  (((hasDerivAt_id t).const_mul m).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)
private lemma antitoneOn_mul_sub_sin {a b m : ℝ} (hm : m ≤ 0)
    (hsub : Set.Icc a b ⊆ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    AntitoneOn (fun t : ℝ ↦ m * t - Real.sin t) (Set.Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    ((continuous_const.mul continuous_id).sub Real.continuous_sin).continuousOn
    (fun t _ ↦ (hasDerivAt_mul_sub_sin m t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hasDerivAt_mul_sub_sin m t).deriv]
      linarith [Real.cos_nonneg_of_mem_Icc (hsub ⟨ht.1.le, ht.2.le⟩)]

/-! ### Section 5: Extended sine transform `\eqref{usageex}` and Example  -/

/-- Full supporting-line Legendre transform `\eqref{usageex}` of `Real.sin` on `[0, π / 2]`. -/
@[expose] def sinFullLegendre (m : ℝ) : ℝ :=
  if m ≤ 0 then (Real.pi / 2) * m - 1
  else if m < 1 then m * Real.arccos m - √(1 - m ^ 2) else 0
theorem sinFullLegendre_def (m : ℝ) :
    sinFullLegendre m = if m ≤ 0 then (Real.pi / 2) * m - 1
      else if m < 1 then m * Real.arccos m - √(1 - m ^ 2) else 0 := rfl
@[simp, grind =] theorem sinFullLegendre_of_le_zero {m : ℝ} (hm : m ≤ 0) :
    sinFullLegendre m = (Real.pi / 2) * m - 1 := by simp [sinFullLegendre_def, hm]
@[simp, grind =] theorem sinFullLegendre_of_mem_Ioo {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    sinFullLegendre m = m * Real.arccos m - √(1 - m ^ 2) := by
  simp [sinFullLegendre_def, not_le.mpr hm.1, hm.2]
@[simp, grind =] theorem sinFullLegendre_of_one_le {m : ℝ} (hm : 1 ≤ m) :
    sinFullLegendre m = 0 := by simp [sinFullLegendre_def, (by linarith : ¬ m ≤ 0), not_lt.mpr hm]
private lemma sinFullLegendre_attained (m : ℝ) :
    ∃ x₀ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), m * x₀ - Real.sin x₀ = sinFullLegendre m ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), sinFullLegendre m ≤ m * x - Real.sin x := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := (half_pos Real.pi_pos).le
  by_cases hm0 : m ≤ 0
  · refine ⟨Real.pi / 2, ⟨hpi2, le_rfl⟩,
      by rw [sinFullLegendre_of_le_zero hm0, Real.sin_pi_div_two]; ring, fun x hx ↦ ?_⟩
    have hle := antitoneOn_mul_sub_sin hm0
      (Set.Icc_subset_Icc_left (by linarith [Real.pi_pos])) hx ⟨hpi2, le_rfl⟩ hx.2
    dsimp only at hle; rw [Real.sin_pi_div_two] at hle; linarith [sinFullLegendre_of_le_zero hm0]
  · push Not at hm0; by_cases hm1 : m < 1
    · refine ⟨Real.arccos m, ⟨(Real.arccos_pos.mpr hm1).le, (Real.arccos_lt_pi_div_two.mpr hm0).le⟩,
        by rw [sinFullLegendre_of_mem_Ioo ⟨hm0, hm1⟩, Real.sin_arccos], fun x hx ↦ ?_⟩
      rw [sinFullLegendre_of_mem_Ioo ⟨hm0, hm1⟩]
      have hx₀ : Real.arccos m ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg m, Real.arccos_le_pi m⟩
      have hx' : x ∈ Set.Icc 0 Real.pi := ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
      have htan : Real.sin x - Real.sin (Real.arccos m) ≤
          deriv Real.sin (Real.arccos m) * (x - Real.arccos m) := by
        rcases lt_trichotomy x (Real.arccos m) with hlt | rfl | hgt
        · have h := strictConcaveOn_sin_Icc.concaveOn.deriv_le_slope hx' hx₀ hlt
            Real.differentiableAt_sin
          rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at h; linarith
        · simp
        · have h := strictConcaveOn_sin_Icc.concaveOn.slope_le_deriv hx₀ hx' hgt
            Real.differentiableAt_sin
          rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at h; linarith
      rw [Real.deriv_sin, Real.cos_arccos (by linarith) hm1.le, Real.sin_arccos] at htan; linarith
    · push Not at hm1
      refine ⟨0, ⟨le_rfl, hpi2⟩, by simp [sinFullLegendre_of_one_le hm1], fun x hx ↦ ?_⟩
      rw [sinFullLegendre_of_one_le hm1]
      have hmono : MonotoneOn (fun t : ℝ ↦ m * t - Real.sin t) (Set.Icc 0 (Real.pi / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          ((continuous_const.mul continuous_id).sub Real.continuous_sin).continuousOn
          (fun t _ ↦ (hasDerivAt_mul_sub_sin m t).differentiableAt.differentiableWithinAt)
          fun t _ ↦ by rw [(hasDerivAt_mul_sub_sin m t).deriv]; linarith [Real.cos_le_one t]
      simpa using hmono ⟨le_rfl, hpi2⟩ hx hx.1
/-- Variational concave Legendre–Fenchel transform of `Real.sin` on `[0, π / 2]` across `ℝ`. -/
theorem isConcaveLegendreOn_sin_Icc :
    IsConcaveLegendreOn Real.sin sinFullLegendre (Set.Icc 0 (Real.pi / 2)) Set.univ :=
  isConcaveLegendreOn_iff.mpr ⟨⟨0, le_rfl, (half_pos Real.pi_pos).le⟩, fun m _ ↦
    let ⟨x₀, hx₀, heq, hle⟩ := sinFullLegendre_attained m
    ⟨by rintro _ ⟨x, hx, rfl⟩; exact hle x hx, fun b hb ↦ heq ▸ hb ⟨x₀, hx₀, rfl⟩⟩⟩
/-- Greatest-lower-bound formula for `Real.sin` on `[0, π / 2]` across all `m : ℝ`. -/
theorem sInf_image_sub_sin_Icc_eq (m : ℝ) :
    sInf ((fun x ↦ m * x - Real.sin x) '' Set.Icc 0 (Real.pi / 2)) = sinFullLegendre m :=
  isConcaveLegendreOn_sin_Icc.sInf_eq (Set.mem_univ m)
/-- Second derivative of `Real.sin` equals `-Real.sin`. -/
theorem iteratedDeriv_two_sin (x : ℝ) : iteratedDeriv 2 Real.sin x = -Real.sin x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    Real.deriv_sin, Real.deriv_cos]
/-- On `(-π / 2, 0)`, `Real.sin` has strictly positive second derivative. -/
theorem iteratedDeriv_two_sin_pos_of_mem_Ioo_neg {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / 2)) 0) :
    0 < iteratedDeriv 2 Real.sin x := by
  rw [iteratedDeriv_two_sin, ← Real.sin_neg]
  exact (sin_Ioo_pos_mem_Ioo ((symm_Ioo_zero_iff (Real.pi / 2) x).mp hx)).1
/-- On `(0, π / 2)`, `Real.sin` has strictly negative second derivative. -/
private lemma iteratedDeriv_two_sin_neg_of_mem_Ioo_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    iteratedDeriv 2 Real.sin x < 0 := by
  rw [iteratedDeriv_two_sin, neg_lt_zero]; exact (sin_Ioo_pos_mem_Ioo hx).1
/-- Inflection point `(0, 0)` of `Real.sin` where `iteratedDeriv 2 Real.sin 0 = 0`. -/
private lemma iteratedDeriv_two_sin_zero : iteratedDeriv 2 Real.sin 0 = 0 := by
  simp [iteratedDeriv_two_sin]
/-- Strict convexity of `Real.sin` on `(-π / 2, 0)` (Example `conex`). -/
theorem strictConvexOn_sin_Ioo_neg : StrictConvexOn ℝ (Set.Ioo (-(Real.pi / 2)) 0) Real.sin := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo _ _) Real.continuous_sin.continuousOn ?_
  rw [isOpen_Ioo.interior_eq]; intro x hx y hy hxy
  rw [Real.deriv_sin, ← Real.cos_neg x, ← Real.cos_neg y]
  exact Real.strictAntiOn_cos ⟨by linarith [hy.2], by linarith [hy.1, Real.pi_pos]⟩
    ⟨by linarith [hx.2], by linarith [hx.1, Real.pi_pos]⟩ (neg_lt_neg hxy)
/-- Strict concavity of `Real.sin` on `(0, π / 2)` (Example `conex`). -/
theorem strictConcaveOn_sin_Ioo_pos : StrictConcaveOn ℝ (Set.Ioo 0 (Real.pi / 2)) Real.sin :=
  strictConcaveOn_sin_Icc.subset (Set.Ioo_subset_Icc_self.trans
    (Set.Icc_subset_Icc_right (half_le_self Real.pi_pos.le))) (convex_Ioo _ _)
/-- Parametric Legendre dual curve of `Real.sin` at any `x : ℝ`. -/
theorem legendreDualCurve_sin (x : ℝ) :
    legendreDualCurve Real.sin x = (Real.cos x, x * Real.cos x - Real.sin x) := by
  rw [legendreDualCurve_def, Real.deriv_sin]
/-- Inflection point `(0, 0)` maps to the dual cusp `(1, 0)` in Figure `Lsinfig`. -/
theorem legendreDualCurve_sin_zero : legendreDualCurve Real.sin 0 = (1, 0) := by
  simp [legendreDualCurve_sin]
/-- Reflection symmetry of the dual curve of `Real.sin` across the `m`-axis. -/
theorem legendreDualCurve_sin_neg (x : ℝ) :
    legendreDualCurve Real.sin (-x) = (Real.cos x, -(x * Real.cos x - Real.sin x)) := by
  rw [legendreDualCurve_sin, Real.cos_neg, Real.sin_neg]; exact Prod.ext rfl (by ring)
private lemma sin_gt_mul_cos_of_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    t * Real.cos t < Real.sin t := by
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Real.sin ht.1
    Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
  rw [Real.deriv_sin, Real.sin_zero, sub_zero, sub_zero, eq_div_iff ht.1.ne'] at hslope
  have hcos_lt := Real.strictAntiOn_cos ⟨hc.1.le, by linarith [hc.2, ht.2, Real.pi_pos]⟩
    ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩ hc.2
  nlinarith [ht.1]
/-- For nonzero `x ∈ (-π / 2, π / 2)`, `x` and `-x` share slope `Real.cos x ∈ (0, 1)` with
strictly distinct intercepts. -/
theorem legendreDualCurve_sin_snd_ne_of_ne_zero {x : ℝ}
    (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hne : x ≠ 0) :
    Real.cos x ∈ Set.Ioo (0 : ℝ) 1 ∧
      (legendreDualCurve Real.sin (-x)).2 ≠ (legendreDualCurve Real.sin x).2 := by
  refine ⟨⟨Real.cos_pos_of_mem_Ioo hx, ?_⟩, ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [← Real.cos_neg]; exact (cos_Ioo_pos_mem_Ioo ⟨by linarith, by linarith [hx.1]⟩).2
    · exact (cos_Ioo_pos_mem_Ioo ⟨hgt, hx.2⟩).2
  · rw [legendreDualCurve_sin_neg, legendreDualCurve_sin]; intro heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := sin_gt_mul_cos_of_Ioo (t := -x) ⟨by linarith, by linarith [hx.1]⟩
      rw [Real.sin_neg, Real.cos_neg] at h; linarith
    · linarith [sin_gt_mul_cos_of_Ioo ⟨hgt, hx.2⟩]
private lemma tendsto_legendreDualCurve_sin_nhdsWithin (a : ℝ) (s : Set ℝ) :
    Tendsto (legendreDualCurve Real.sin) (𝓝[s] a) (𝓝 (legendreDualCurve Real.sin a)) := by
  have hc : Continuous (fun x ↦ (Real.cos x, x * Real.cos x - Real.sin x)) :=
    Real.continuous_cos.prodMk ((continuous_id.mul Real.continuous_cos).sub Real.continuous_sin)
  simpa [funext legendreDualCurve_sin] using hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
/-- Left endpoint limit of `legendreDualCurve Real.sin` as `x → (-π / 2)⁺` is `(0, 1)`. -/
theorem tendsto_legendreDualCurve_sin_nhdsGT_neg_pi_div_two :
    Tendsto (legendreDualCurve Real.sin) (𝓝[>] (-(Real.pi / 2))) (𝓝 (0, 1)) := by
  convert tendsto_legendreDualCurve_sin_nhdsWithin (-(Real.pi / 2)) (Set.Ioi _) using 2
  rw [legendreDualCurve_sin, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
    Real.sin_pi_div_two]; exact Prod.ext rfl (by ring)
/-- Right endpoint limit of `legendreDualCurve Real.sin` as `x → (π / 2)⁻` is `(0, -1)`. -/
theorem tendsto_legendreDualCurve_sin_nhdsLT_pi_div_two :
    Tendsto (legendreDualCurve Real.sin) (𝓝[<] (Real.pi / 2)) (𝓝 (0, -1)) := by
  convert tendsto_legendreDualCurve_sin_nhdsWithin (Real.pi / 2) (Set.Iio _) using 2
  rw [legendreDualCurve_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; exact Prod.ext rfl (by ring)
/-- For `m ≤ 0`, `sSup ((fun x ↦ m * x - Real.sin x) '' [-π / 2, π / 2]) = -(π / 2) * m + 1`. -/
theorem sSup_image_sub_sin_Icc_symm_of_nonpos {m : ℝ} (hm : m ≤ 0) :
    sSup ((fun x ↦ m * x - Real.sin x) '' Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) =
      -(Real.pi / 2) * m + 1 := by
  have hanti := antitoneOn_mul_sub_sin hm (Set.Subset.refl _)
  refine IsLUB.csSup_eq ⟨?_, fun b hb ↦ ?_⟩
      ⟨_, ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, rfl⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hle := hanti ⟨le_rfl, by linarith [Real.pi_pos]⟩ hx hx.1
    dsimp only at hle; rw [Real.sin_neg, Real.sin_pi_div_two] at hle; linarith
  · have hmem := hb ⟨-(Real.pi / 2), ⟨le_rfl, by linarith [Real.pi_pos]⟩, rfl⟩
    dsimp only at hmem; rw [Real.sin_neg, Real.sin_pi_div_two] at hmem; linarith

/-! ### Entries `IV.1`–`IV.6`: Elementary trigonometric functions -/
private lemma isLegendrePairOn_pi2_sub {f f₂ g g₂ : ℝ → ℝ} {V V' : Set ℝ}
    (hp : IsLegendrePairOn f g (Set.Ioo 0 (Real.pi / 2)) V)
    (hf : ∀ x : ℝ, f₂ x = f (Real.pi / 2 - x)) (hV : ∀ m : ℝ, m ∈ V' ↔ -m ∈ V)
    (hg : ∀ m ∈ V', g₂ m = g (-m) + (Real.pi / 2) * m) :
    IsLegendrePairOn f₂ g₂ (Set.Ioo 0 (Real.pi / 2)) V' :=
  isLegendrePairOn_affine 1 (-1) (Real.pi / 2) 0 (by norm_num) (by norm_num) hp
    (fun x ↦ by rw [show (-1 : ℝ) * x + Real.pi / 2 = Real.pi / 2 - x by ring, hf x]; ring)
    (fun x ↦ ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩)
    (fun m ↦ by simpa using hV m) fun m hm ↦ by rw [hg m hm]; ring_nf
private lemma convexOn_pi2_sub {f f₂ : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Ioo 0 (Real.pi / 2)) f)
    (hf : ∀ x : ℝ, f₂ x = f (Real.pi / 2 - x)) : ConvexOn ℝ (Set.Ioo 0 (Real.pi / 2)) f₂ :=
  convexOn_affine_shift (-1) (Real.pi / 2) 0 hc (convex_Ioo _ _)
    (fun x ↦ by rw [show (-1 : ℝ) * x + Real.pi / 2 = Real.pi / 2 - x by ring, hf x]; ring)
    fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
private lemma isConcaveLegendreOn_odd_neg {f g : ℝ → ℝ} {V : Set ℝ}
    (hc : ConvexOn ℝ (Set.Ioo 0 (Real.pi / 2)) f) (hodd : ∀ x : ℝ, f (-x) = -f x)
    (hp : IsLegendrePairOn f g (Set.Ioo (-(Real.pi / 2)) 0) V) :
    IsConcaveLegendreOn f g (Set.Ioo (-(Real.pi / 2)) 0) V :=
  isConcaveLegendreOn_of_affine (-1) (-1) 0 0 (neIoo (by linarith [Real.pi_pos])) (convex_Ioo _ _)
    (U := Set.Ioo 0 (Real.pi / 2)) (f := f) (by convert hc using 1; ext x; ring) hp
    (fun x ↦ by rw [show (-1 : ℝ) * x + 0 = -x by ring, hodd x]; ring)
    fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
/-- Entry `IV.1` (concave branch): `Real.sin` on `(0, π / 2)` and `(0, 1)`. -/
theorem isLegendrePairOn_sin_Ioo_pos :
    IsLegendrePairOn Real.sin (fun m ↦ m * Real.arcsin √(1 - m ^ 2) - √(1 - m ^ 2))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioo 0 1) := by
  have hu : ∀ m ∈ Set.Ioo (0 : ℝ) 1, √(1 - m ^ 2) ∈ Set.Ioo (0 : ℝ) 1 :=
    fun _ hm ↦ sqrt_one_sub_sq_mem_Ioo ⟨by linarith [hm.1], hm.2⟩ hm.1.ne'
  exact IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := Real.cos) (xInv := fun m ↦ Real.arcsin √(1 - m ^ 2))
    (fun _ _ ↦ Real.hasDerivAt_sin _) (fun _ hx ↦ cos_Ioo_pos_mem_Ioo hx)
    (fun m hm ↦ ⟨Real.arcsin_pos.mpr (hu m hm).1, Real.arcsin_lt_pi_div_two.mpr (hu m hm).2⟩)
    (fun x hx ↦ by
      rw [show 1 - Real.cos x ^ 2 = Real.sin x ^ 2 by linarith [Real.sin_sq_add_cos_sq x],
        Real.sqrt_sq (sin_Ioo_pos_mem_Ioo hx).1.le,
        Real.arcsin_sin (by linarith [hx.1, Real.pi_pos]) hx.2.le])
    (fun m hm ↦ by
      rw [Real.cos_arcsin, Real.sq_sqrt (by nlinarith [hm.1, hm.2]), sub_sub_cancel,
        Real.sqrt_sq hm.1.le])
    (fun m hm ↦ by rw [Real.sin_arcsin (by linarith [(hu m hm).1]) (hu m hm).2.le])
/-- Entry `IV.1` (convex branch): `Real.sin` on `(-π / 2, 0)` and `(0, 1)`. -/
theorem isLegendrePairOn_sin_Ioo_neg :
    IsLegendrePairOn Real.sin (fun m ↦ -m * Real.arcsin √(1 - m ^ 2) + √(1 - m ^ 2))
      (Set.Ioo (-(Real.pi / 2)) 0) (Set.Ioo 0 1) :=
  isLegendrePairOn_odd_half_pi isLegendrePairOn_sin_Ioo_pos Real.sin_neg (fun _ _ ↦ by ring)
/-- Variational convex Legendre–Fenchel pair for `Real.sin` on `(-π / 2, 0)` and `(0, 1)`. -/
theorem isConvexLegendreOn_sin_Ioo_neg :
    IsConvexLegendreOn Real.sin (fun m ↦ -m * Real.arcsin √(1 - m ^ 2) + √(1 - m ^ 2))
      (Set.Ioo (-(Real.pi / 2)) 0) (Set.Ioo 0 1) :=
  isLegendrePairOn_sin_Ioo_neg.isConvexLegendreOn (neIoo (by linarith [Real.pi_pos]))
    strictConvexOn_sin_Ioo_neg.convexOn
/-- Variational concave Legendre–Fenchel pair for `Real.sin` on `(0, π / 2)` and `(0, 1)`. -/
theorem isConcaveLegendreOn_sin_Ioo_pos :
    IsConcaveLegendreOn Real.sin (fun m ↦ m * Real.arcsin √(1 - m ^ 2) - √(1 - m ^ 2))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioo 0 1) :=
  isLegendrePairOn_sin_Ioo_pos.isConcaveLegendreOn (neIoo (half_pos Real.pi_pos))
    strictConcaveOn_sin_Ioo_pos.concaveOn
/-- Entry `IV.2` (second concave branch): `Real.cos` on `(0, π / 2)` and `(-1, 0)`. -/
theorem isLegendrePairOn_cos_Ioo_mid :
    IsLegendrePairOn Real.cos (fun m ↦ m * Real.arccos √(1 - m ^ 2) - √(1 - m ^ 2))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioo (-1) 0) :=
  isLegendrePairOn_pi2_sub isLegendrePairOn_sin_Ioo_pos
    (fun x ↦ (Real.sin_pi_div_two_sub x).symm) symm_Ioo_one_iff fun _ _ ↦ by
      rw [neg_sq, Real.arccos_eq_pi_div_two_sub_arcsin]; ring
/-- Entry `IV.2` (first concave branch): `Real.cos` on `(-π / 2, 0)` and `(0, 1)`. -/
theorem isLegendrePairOn_cos_Ioo_neg :
    IsLegendrePairOn Real.cos (fun m ↦ -m * Real.arccos √(1 - m ^ 2) - √(1 - m ^ 2))
      (Set.Ioo (-(Real.pi / 2)) 0) (Set.Ioo 0 1) :=
  isLegendrePairOn_affine 1 (-1) 0 0 (by norm_num) (by norm_num) isLegendrePairOn_cos_Ioo_mid
    (fun x ↦ by rw [show (-1 : ℝ) * x + 0 = -x by ring, Real.cos_neg]; ring)
    (fun x ↦ by simpa using symm_Ioo_zero_iff (Real.pi / 2) x)
    (fun m ↦ by simpa [symm_Ioo_one_iff] using (symm_Ioo_one_iff (-m)).symm) fun _ _ ↦ by simp
/-- Entry `IV.2` (convex branch, corrected sign): `Real.cos` on `(π / 2, π)` and `(-1, 0)`. -/
theorem isLegendrePairOn_cos_Ioo_pos :
    IsLegendrePairOn Real.cos (fun m ↦ m * Real.arccos (-√(1 - m ^ 2)) + √(1 - m ^ 2))
      (Set.Ioo (Real.pi / 2) Real.pi) (Set.Ioo (-1) 0) :=
  isLegendrePairOn_affine (-1) (-1) Real.pi 0 (by norm_num) (by norm_num)
    isLegendrePairOn_cos_Ioo_mid
    (fun x ↦ by rw [show (-1 : ℝ) * x + Real.pi = Real.pi - x by ring, Real.cos_pi_sub]; ring)
    (fun x ↦ by simpa [sub_eq_neg_add] using sub_pi_Ioo_iff x)
    (fun _ ↦ by simp) fun _ _ ↦ by rw [Real.arccos_neg]; ring_nf
/-- Counterexample: the printed formula `m * arccos √(1 - m ^ 2) + √(1 - m ^ 2)` in Entry `IV.2`
(`π / 2 < x < π`) omits the minus sign inside `arccos`. -/
theorem cos_Ioo_pos_printed_dual_ne :
    let x := 3 * Real.pi / 4
    let m := deriv Real.cos x
    m * Real.arccos √(1 - m ^ 2) + √(1 - m ^ 2) ≠ x * deriv Real.cos x - Real.cos x := by
  intro x m; have h34 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  have hm : m = -(√2 / 2) := by
    simp only [m, x, Real.deriv_cos, h34, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hcos : Real.cos x = -(√2 / 2) := by simp only [x, h34, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsq : 1 - (-(√2 / 2)) ^ 2 = (√2 / 2) ^ 2 := by
    linear_combination -(1 / 2 : ℝ) * Real.sq_sqrt two_pos.le
  have harc : Real.arccos (√2 / 2) = Real.pi / 4 := by
    rw [← Real.cos_pi_div_four, Real.arccos_cos (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  rw [hm, hsq, Real.sqrt_sq (by positivity), harc, hcos]; simp only [x]
  intro h; nlinarith [Real.pi_pos, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
/-- Variational concave Legendre–Fenchel pair for `Real.cos` on `(0, π / 2)` and `(-1, 0)`. -/
theorem isConcaveLegendreOn_cos_Ioo_mid :
    IsConcaveLegendreOn Real.cos (fun m ↦ m * Real.arccos √(1 - m ^ 2) - √(1 - m ^ 2))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioo (-1) 0) :=
  isConcaveLegendreOn_Ioo (half_pos Real.pi_pos) isLegendrePairOn_cos_Ioo_mid
    (fun _ _ ↦ Real.hasDerivAt_cos _) fun _ hx _ hy hxy ↦
      neg_le_neg (monotoneOn_sin_Ioo_pos hx hy hxy)
/-- Variational concave Legendre–Fenchel pair for `Real.cos` on `(-π / 2, 0)` and `(0, 1)`. -/
theorem isConcaveLegendreOn_cos_Ioo_neg :
    IsConcaveLegendreOn Real.cos (fun m ↦ -m * Real.arccos √(1 - m ^ 2) - √(1 - m ^ 2))
      (Set.Ioo (-(Real.pi / 2)) 0) (Set.Ioo 0 1) :=
  isConcaveLegendreOn_Ioo (by linarith [Real.pi_pos]) isLegendrePairOn_cos_Ioo_neg
    (fun _ _ ↦ Real.hasDerivAt_cos _) fun x hx y hy hxy ↦ by
      have h := monotoneOn_sin_Ioo_pos ((symm_Ioo_zero_iff _ y).mp hy)
        ((symm_Ioo_zero_iff _ x).mp hx) (neg_le_neg hxy)
      rw [Real.sin_neg, Real.sin_neg] at h; linarith
/-- Variational convex Legendre–Fenchel pair for `Real.cos` on `(π / 2, π)` and `(-1, 0)`. -/
theorem isConvexLegendreOn_cos_Ioo_pos :
    IsConvexLegendreOn Real.cos (fun m ↦ m * Real.arccos (-√(1 - m ^ 2)) + √(1 - m ^ 2))
      (Set.Ioo (Real.pi / 2) Real.pi) (Set.Ioo (-1) 0) :=
  isConvexLegendreOn_Ioo (by linarith [Real.pi_pos]) isLegendrePairOn_cos_Ioo_pos
    (fun _ _ ↦ Real.hasDerivAt_cos _) fun x hx y hy hxy ↦ by
      rw [neg_le_neg_iff, ← Real.sin_pi_sub x, ← Real.sin_pi_sub y]
      exact monotoneOn_sin_Ioo_pos ((sub_pi_Ioo_iff y).mp hy) ((sub_pi_Ioo_iff x).mp hx)
        (by linarith)
private lemma hasDerivAt_tan_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt Real.tan (1 + Real.tan x ^ 2) x := by
  have hc := (cos_Ioo_pos_mem_Ioo hx).1
  refine (Real.hasDerivAt_tan hc.ne').congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]; field_simp [hc.ne']; linarith [Real.sin_sq_add_cos_sq x]
private lemma monotoneOn_one_add_tan_sq :
    MonotoneOn (fun x ↦ 1 + Real.tan x ^ 2) (Set.Ioo 0 (Real.pi / 2)) := fun x hx y hy hxy ↦ by
  have htx : 0 ≤ Real.tan x := (Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2).le
  have hle := Real.strictMonoOn_tan.monotoneOn
    ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩ ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩ hxy
  nlinarith
/-- Entry `IV.3` (convex branch): `Real.tan` on `(0, π / 2)` and `(1, ∞)`. -/
theorem isLegendrePairOn_tan_Ioo_pos :
    IsLegendrePairOn Real.tan (fun m ↦ m * Real.arctan √(m - 1) - √(m - 1))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioi 1) :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ 1 + Real.tan x ^ 2) (xInv := fun m ↦ Real.arctan √(m - 1))
    (fun _ hx ↦ hasDerivAt_tan_Ioo hx)
    (fun x hx ↦ Set.mem_Ioi.mpr
      (by linarith [sq_pos_of_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2)]))
    (fun m hm ↦ ⟨Real.arctan_pos.mpr (Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp hm])),
      Real.arctan_lt_pi_div_two _⟩)
    (fun x hx ↦ by
      rw [add_sub_cancel_left, Real.sqrt_sq (Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2).le,
        Real.arctan_tan (by linarith [hx.1, Real.pi_pos]) hx.2])
    (fun m hm ↦ by rw [Real.tan_arctan, Real.sq_sqrt (by linarith [Set.mem_Ioi.mp hm])]; ring)
    (fun _ _ ↦ by rw [Real.tan_arctan])
/-- Entry `IV.3` (concave branch): `Real.tan` on `(-π / 2, 0)` and `(1, ∞)`. -/
theorem isLegendrePairOn_tan_Ioo_neg :
    IsLegendrePairOn Real.tan (fun m ↦ -m * Real.arctan √(m - 1) + √(m - 1))
      (Set.Ioo (-(Real.pi / 2)) 0) (Set.Ioi 1) :=
  isLegendrePairOn_odd_half_pi isLegendrePairOn_tan_Ioo_pos Real.tan_neg (fun _ _ ↦ by ring)
/-- Variational convex Legendre–Fenchel pair for `Real.tan` on `(0, π / 2)` and `(1, ∞)`. -/
theorem isConvexLegendreOn_tan_Ioo_pos :
    IsConvexLegendreOn Real.tan (fun m ↦ m * Real.arctan √(m - 1) - √(m - 1))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioi 1) :=
  isConvexLegendreOn_Ioo (half_pos Real.pi_pos) isLegendrePairOn_tan_Ioo_pos
    (fun _ hx ↦ hasDerivAt_tan_Ioo hx) monotoneOn_one_add_tan_sq
/-- Variational concave Legendre–Fenchel pair for `Real.tan` on `(-π / 2, 0)` and `(1, ∞)`. -/
theorem isConcaveLegendreOn_tan_Ioo_neg :
    IsConcaveLegendreOn Real.tan (fun m ↦ -m * Real.arctan √(m - 1) + √(m - 1))
      (Set.Ioo (-(Real.pi / 2)) 0) (Set.Ioi 1) :=
  isConcaveLegendreOn_of_odd_monotoneOn (half_pos Real.pi_pos) isLegendrePairOn_tan_Ioo_pos
    Real.tan_neg (fun _ _ ↦ by ring) (fun _ hx ↦ hasDerivAt_tan_Ioo hx) monotoneOn_one_add_tan_sq
private lemma cot_neg_eq (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]
private lemma cot_eq_tan_pi2_sub (x : ℝ) : Real.cot x = Real.tan (Real.pi / 2 - x) := by
  rw [Real.cot_eq_cos_div_sin, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
private lemma convexOn_cot_Ioo_pos : ConvexOn ℝ (Set.Ioo 0 (Real.pi / 2)) Real.cot :=
  convexOn_pi2_sub (convexOn_Ioo_of_deriv isLegendrePairOn_tan_Ioo_pos.differentiableOn
    (fun _ hx ↦ hasDerivAt_tan_Ioo hx) monotoneOn_one_add_tan_sq) cot_eq_tan_pi2_sub
/-- Entry `IV.4` (convex branch): `Real.cot` on `(0, π / 2)` and `(-∞, -1)`. -/
theorem isLegendrePairOn_cot_Ioo_pos :
    IsLegendrePairOn Real.cot (fun m ↦ m * Real.arcsin (1 / √(-m)) - √(-m - 1))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Iio (-1)) :=
  isLegendrePairOn_pi2_sub isLegendrePairOn_tan_Ioo_pos cot_eq_tan_pi2_sub
    (fun _ ↦ by simp only [Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro <;> linarith)
    fun m hm ↦ by
      have hm1 : m < -1 := hm; have hr : 0 < √(-m) := Real.sqrt_pos.mpr (by linarith)
      have hu : 1 / √(-m) ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos one_pos hr,
        (div_lt_one hr).mpr (by
          simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith : (1 : ℝ) < -m))⟩
      have hy : Real.arcsin (1 / √(-m)) ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
        ⟨Real.arcsin_pos.mpr hu.1, Real.arcsin_lt_pi_div_two.mpr hu.2⟩
      have htan : Real.tan (Real.pi / 2 - Real.arcsin (1 / √(-m))) = √(-m - 1) := by
        rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div, Real.cos_arcsin,
          Real.sin_arcsin (by linarith [hu.1]) hu.2.le,
          show 1 - (1 / √(-m)) ^ 2 = (√(-m - 1) / √(-m)) ^ 2 by
            rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
            field_simp [(by linarith : (m : ℝ) ≠ 0)]; ring,
          Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hr.le)]; field_simp [hr.ne']
      rw [← htan, Real.arctan_tan (by linarith [hy.2, Real.pi_pos]) (by linarith [hy.1])]; ring_nf
/-- Entry `IV.4` (concave branch): `Real.cot` on `(-π / 2, 0)` and `(-∞, -1)`. -/
theorem isLegendrePairOn_cot_Ioo_neg :
    IsLegendrePairOn Real.cot (fun m ↦ -m * Real.arcsin (1 / √(-m)) + √(-m - 1))
      (Set.Ioo (-(Real.pi / 2)) 0) (Set.Iio (-1)) :=
  isLegendrePairOn_odd_half_pi isLegendrePairOn_cot_Ioo_pos cot_neg_eq (fun _ _ ↦ by ring)
/-- Variational convex Legendre–Fenchel pair for `Real.cot` on `(0, π / 2)` and `(-∞, -1)`. -/
theorem isConvexLegendreOn_cot_Ioo_pos :
    IsConvexLegendreOn Real.cot (fun m ↦ m * Real.arcsin (1 / √(-m)) - √(-m - 1))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Iio (-1)) :=
  isLegendrePairOn_cot_Ioo_pos.isConvexLegendreOn
    (neIoo (half_pos Real.pi_pos)) convexOn_cot_Ioo_pos
/-- Variational concave Legendre–Fenchel pair for `Real.cot` on `(-π / 2, 0)` and `(-∞, -1)`. -/
theorem isConcaveLegendreOn_cot_Ioo_neg :
    IsConcaveLegendreOn Real.cot (fun m ↦ -m * Real.arcsin (1 / √(-m)) + √(-m - 1))
      (Set.Ioo (-(Real.pi / 2)) 0) (Set.Iio (-1)) :=
  isConcaveLegendreOn_odd_neg convexOn_cot_Ioo_pos cot_neg_eq isLegendrePairOn_cot_Ioo_neg
private def secCscRad (m : ℝ) : ℝ := √(√(4 * m ^ 2 + 1) - 1) / (√2 * m)
private lemma hasDerivAt_inv_cos {x : ℝ} (hc : Real.cos x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (Real.cos t)⁻¹) (Real.sin x / Real.cos x ^ 2) x :=
  ((Real.hasDerivAt_cos x).inv hc).congr_deriv (by ring)
private lemma secCscRad_spec {m : ℝ} (hm : 0 < m) :
    secCscRad m ∈ Set.Ioo (0 : ℝ) 1 ∧ √(1 - secCscRad m ^ 2) / secCscRad m ^ 2 = m := by
  have hgt1 : 1 < √(4 * m ^ 2 + 1) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith [sq_pos_of_pos hm] : 1 < 4 * m ^ 2 + 1)
  have hlt : √(4 * m ^ 2 + 1) < 2 * m ^ 2 + 1 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * m ^ 2 + 1)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos (sq_pos_of_pos hm)])
  have hden : 0 < √2 * m := mul_pos (Real.sqrt_pos.mpr two_pos) hm
  have hu_pos : 0 < secCscRad m := div_pos (Real.sqrt_pos.mpr (by linarith)) hden
  refine ⟨⟨hu_pos, (div_lt_one hden).mpr ?_⟩, ?_⟩
  · rw [show √2 * m = √(2 * m ^ 2) by rw [Real.sqrt_mul two_pos.le, Real.sqrt_sq hm.le]]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  · have hu_sq : secCscRad m ^ 2 = (√(4 * m ^ 2 + 1) - 1) / (2 * m ^ 2) := by
      simp only [secCscRad]
      rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt two_pos.le]
    have hsub : 1 - secCscRad m ^ 2 = (m * secCscRad m ^ 2) ^ 2 := by
      rw [hu_sq]; field_simp [hm.ne']
      linear_combination -Real.sq_sqrt (by positivity : 0 ≤ 4 * m ^ 2 + 1)
    rw [hsub, Real.sqrt_sq (mul_nonneg hm.le (sq_nonneg _))]; field_simp [hu_pos.ne']
private lemma secCscRad_inv {a b : ℝ} (ha : a ≠ 0) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1) :
    secCscRad (b / a ^ 2) = |a| := by
  simp only [secCscRad]
  have hrad : 4 * (b / a ^ 2) ^ 2 + 1 = ((2 - a ^ 2) / a ^ 2) ^ 2 := by
    field_simp [ha]; linear_combination 4 * hab
  have hnum2 : (2 - a ^ 2) / a ^ 2 - 1 = (√2 * b / |a|) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt two_pos.le, sq_abs]; field_simp [ha]; linarith [hab]
  rw [hrad, Real.sqrt_sq (div_nonneg (by nlinarith [sq_nonneg b]) (sq_nonneg _)), hnum2,
    Real.sqrt_sq (by positivity), show a ^ 2 = |a| ^ 2 from (sq_abs a).symm]
  field_simp [abs_ne_zero.mpr ha, hb.ne']
/-- Entry `IV.5` (convex branch): `x ↦ (cos x)⁻¹` on `(0, π / 2)` and `(0, ∞)`. -/
theorem isLegendrePairOn_sec_Ioo_lt :
    IsLegendrePairOn (fun x ↦ (Real.cos x)⁻¹)
      (fun m ↦ m * Real.arccos (√(√(4 * m ^ 2 + 1) - 1) / (√2 * m)) -
        √2 * m / √(√(4 * m ^ 2 + 1) - 1))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioi 0) :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ Real.sin x / Real.cos x ^ 2) (xInv := fun m ↦ Real.arccos (secCscRad m))
    (fun _ hx ↦ hasDerivAt_inv_cos (cos_Ioo_pos_mem_Ioo hx).1.ne')
    (fun _ hx ↦ div_pos (sin_Ioo_pos_mem_Ioo hx).1 (sq_pos_of_pos (cos_Ioo_pos_mem_Ioo hx).1))
    (fun m hm ↦ ⟨Real.arccos_pos.mpr (secCscRad_spec hm).1.2,
      Real.arccos_lt_pi_div_two.mpr (secCscRad_spec hm).1.1⟩)
    (fun x hx ↦ by
      have hc := (cos_Ioo_pos_mem_Ioo hx).1
      rw [secCscRad_inv hc.ne' (sin_Ioo_pos_mem_Ioo hx).1 (by linarith [Real.sin_sq_add_cos_sq x]),
        abs_of_pos hc, Real.arccos_cos hx.1.le (by linarith [hx.2, Real.pi_pos])])
    (fun m hm ↦ by
      rw [Real.sin_arccos, Real.cos_arccos (by linarith [(secCscRad_spec hm).1.1])
        (secCscRad_spec hm).1.2.le]; exact (secCscRad_spec hm).2)
    (fun m hm ↦ by
      rw [Real.cos_arccos (by linarith [(secCscRad_spec hm).1.1]) (secCscRad_spec hm).1.2.le]
      simp only [secCscRad]; field_simp)
/-- Entry `IV.5` (concave branch): `x ↦ (cos x)⁻¹` on `(π / 2, π)` and `(0, ∞)`. -/
theorem isLegendrePairOn_sec_Ioo_gt :
    IsLegendrePairOn (fun x ↦ (Real.cos x)⁻¹)
      (fun m ↦ m * Real.arccos (-√(√(4 * m ^ 2 + 1) - 1) / (√2 * m)) +
        √2 * m / √(√(4 * m ^ 2 + 1) - 1))
      (Set.Ioo (Real.pi / 2) Real.pi) (Set.Ioi 0) :=
  isLegendrePairOn_affine (-1) (-1) Real.pi 0 (by norm_num) (by norm_num)
    isLegendrePairOn_sec_Ioo_lt
    (fun x ↦ by
      rw [show (-1 : ℝ) * x + Real.pi = Real.pi - x by ring, Real.cos_pi_sub, inv_neg]; ring)
    (fun x ↦ by simpa [sub_eq_neg_add] using sub_pi_Ioo_iff x) (fun _ ↦ by simp) fun m _ ↦ by
      rw [show -√(√(4 * m ^ 2 + 1) - 1) / (√2 * m) = -secCscRad m by simp [secCscRad, neg_div],
        Real.arccos_neg]; simp only [secCscRad]; ring_nf
private lemma convexOn_sec_Ioo_lt :
    ConvexOn ℝ (Set.Ioo 0 (Real.pi / 2)) (fun x ↦ (Real.cos x)⁻¹) :=
  convexOn_Ioo_of_deriv isLegendrePairOn_sec_Ioo_lt.differentiableOn
    (fun _ hx ↦ hasDerivAt_inv_cos (cos_Ioo_pos_mem_Ioo hx).1.ne') fun x hx y hy hxy ↦ by
      have hcy := (cos_Ioo_pos_mem_Ioo hy).1; have hc_le := antitoneOn_cos_Ioo_pos hx hy hxy
      rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hcy)]
      exact (mul_le_mul_of_nonneg_right (monotoneOn_sin_Ioo_pos hx hy hxy) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by nlinarith : Real.cos y ^ 2 ≤ Real.cos x ^ 2)
          (sin_Ioo_pos_mem_Ioo hy).1.le)
/-- Variational convex Legendre–Fenchel pair for `x ↦ (cos x)⁻¹` on `(0, π / 2)` and `(0, ∞)`. -/
theorem isConvexLegendreOn_sec_Ioo_lt :
    IsConvexLegendreOn (fun x ↦ (Real.cos x)⁻¹)
      (fun m ↦ m * Real.arccos (√(√(4 * m ^ 2 + 1) - 1) / (√2 * m)) -
        √2 * m / √(√(4 * m ^ 2 + 1) - 1))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioi 0) :=
  isLegendrePairOn_sec_Ioo_lt.isConvexLegendreOn (neIoo (half_pos Real.pi_pos)) convexOn_sec_Ioo_lt
/-- Variational concave Legendre–Fenchel pair for `x ↦ (cos x)⁻¹` on `(π / 2, π)` and `(0, ∞)`. -/
theorem isConcaveLegendreOn_sec_Ioo_gt :
    IsConcaveLegendreOn (fun x ↦ (Real.cos x)⁻¹)
      (fun m ↦ m * Real.arccos (-√(√(4 * m ^ 2 + 1) - 1) / (√2 * m)) +
        √2 * m / √(√(4 * m ^ 2 + 1) - 1))
      (Set.Ioo (Real.pi / 2) Real.pi) (Set.Ioi 0) :=
  isConcaveLegendreOn_of_affine (-1) (-1) Real.pi 0 (neIoo (by linarith [Real.pi_pos]))
    (convex_Ioo _ _) (U := Set.Ioo 0 (Real.pi / 2)) (f := fun x ↦ (Real.cos x)⁻¹)
    (by convert convexOn_sec_Ioo_lt using 1; ext x; ring) isLegendrePairOn_sec_Ioo_gt
    (fun x ↦ by
      rw [show (-1 : ℝ) * x + Real.pi = Real.pi - x by ring, Real.cos_pi_sub, inv_neg]; ring)
    fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
private lemma convexOn_csc_Ioo_pos :
    ConvexOn ℝ (Set.Ioo 0 (Real.pi / 2)) (fun x ↦ (Real.sin x)⁻¹) :=
  convexOn_pi2_sub convexOn_sec_Ioo_lt fun x ↦ by rw [Real.cos_pi_div_two_sub]
/-- Entry `IV.6` (convex branch): `x ↦ (sin x)⁻¹` on `(0, π / 2)` and `(-∞, 0)`. -/
theorem isLegendrePairOn_csc_Ioo_pos :
    IsLegendrePairOn (fun x ↦ (Real.sin x)⁻¹)
      (fun m ↦ -m * Real.arcsin (√(√(4 * m ^ 2 + 1) - 1) / (√2 * m)) +
        √2 * m / √(√(4 * m ^ 2 + 1) - 1))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Iio 0) :=
  isLegendrePairOn_pi2_sub isLegendrePairOn_sec_Ioo_lt (fun x ↦ by rw [Real.cos_pi_div_two_sub])
    (fun _ ↦ by simp only [Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro <;> linarith)
    fun m _ ↦ by
      have hneg : √(√(4 * (-m) ^ 2 + 1) - 1) / (√2 * -m) =
          -(√(√(4 * m ^ 2 + 1) - 1) / (√2 * m)) := by simp only [neg_sq]; ring
      change -m * Real.arcsin (√(√(4 * m ^ 2 + 1) - 1) / (√2 * m)) +
        √2 * m / √(√(4 * m ^ 2 + 1) - 1) =
        (-m) * Real.arccos (√(√(4 * (-m) ^ 2 + 1) - 1) / (√2 * -m)) -
          √2 * -m / √(√(4 * (-m) ^ 2 + 1) - 1) + (Real.pi / 2) * m
      rw [hneg, Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin, neg_sq]; ring_nf
/-- Entry `IV.6` (concave branch): `x ↦ (sin x)⁻¹` on `(-π / 2, 0)` and `(-∞, 0)`. -/
theorem isLegendrePairOn_csc_Ioo_neg :
    IsLegendrePairOn (fun x ↦ (Real.sin x)⁻¹)
      (fun m ↦ m * Real.arcsin (√(√(4 * m ^ 2 + 1) - 1) / (√2 * m)) -
        √2 * m / √(√(4 * m ^ 2 + 1) - 1))
      (Set.Ioo (-(Real.pi / 2)) 0) (Set.Iio 0) :=
  isLegendrePairOn_odd_half_pi isLegendrePairOn_csc_Ioo_pos
    (fun x ↦ by rw [Real.sin_neg, inv_neg]) (fun _ _ ↦ by ring)
/-- Variational convex Legendre–Fenchel pair for `x ↦ (sin x)⁻¹` on `(0, π / 2)` and `(-∞, 0)`. -/
theorem isConvexLegendreOn_csc_Ioo_pos :
    IsConvexLegendreOn (fun x ↦ (Real.sin x)⁻¹)
      (fun m ↦ -m * Real.arcsin (√(√(4 * m ^ 2 + 1) - 1) / (√2 * m)) +
        √2 * m / √(√(4 * m ^ 2 + 1) - 1))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Iio 0) :=
  isLegendrePairOn_csc_Ioo_pos.isConvexLegendreOn
    (neIoo (half_pos Real.pi_pos)) convexOn_csc_Ioo_pos
/-- Variational concave Legendre–Fenchel pair for `x ↦ (sin x)⁻¹` on `(-π / 2, 0)` and `(-∞, 0)`. -/
theorem isConcaveLegendreOn_csc_Ioo_neg :
    IsConcaveLegendreOn (fun x ↦ (Real.sin x)⁻¹)
      (fun m ↦ m * Real.arcsin (√(√(4 * m ^ 2 + 1) - 1) / (√2 * m)) -
        √2 * m / √(√(4 * m ^ 2 + 1) - 1))
      (Set.Ioo (-(Real.pi / 2)) 0) (Set.Iio 0) :=
  isConcaveLegendreOn_odd_neg convexOn_csc_Ioo_pos
    (fun x ↦ by rw [Real.sin_neg, inv_neg]) isLegendrePairOn_csc_Ioo_neg
/-! ### Entries `IV.7`–`IV.12`: Powers and composite trigonometric functions -/
private lemma hasDerivAt_sin_sq_trig (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (Real.sin (2 * x)) x :=
  ((Real.hasDerivAt_sin x).pow 2).congr_deriv (by rw [Real.sin_two_mul]; ring)
/-- Entry `IV.7`: `x ↦ sin x ^ 2` on `(-π / 4, π / 4)` and `(-1, 1)`. -/
theorem isLegendrePairOn_sin_sq :
    IsLegendrePairOn (fun x ↦ Real.sin x ^ 2)
      (fun m ↦ (1 / 2) * (m * Real.arcsin m + √(1 - m ^ 2) - 1))
      (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) (Set.Ioo (-1) 1) :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ Real.sin (2 * x)) (xInv := fun m ↦ Real.arcsin m / 2)
    (fun x _ ↦ hasDerivAt_sin_sq_trig x)
    (fun _ hx ↦ Real.mapsTo_sin_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun _ hm ↦ ⟨by linarith [Real.neg_pi_div_two_lt_arcsin.mpr hm.1],
      by linarith [Real.arcsin_lt_pi_div_two.mpr hm.2]⟩)
    (fun _ hx ↦ by rw [Real.arcsin_sin (by linarith [hx.1]) (by linarith [hx.2])]; ring)
    (fun m hm ↦ by
      rw [show 2 * (Real.arcsin m / 2) = Real.arcsin m by ring, Real.sin_arcsin hm.1.le hm.2.le])
    (fun m _ ↦ by
      have hcos : Real.cos (2 * (Real.arcsin m / 2)) = √(1 - m ^ 2) := by
        rw [show 2 * (Real.arcsin m / 2) = Real.arcsin m by ring, Real.cos_arcsin]
      rw [Real.cos_two_mul] at hcos; nlinarith [Real.sin_sq_add_cos_sq (Real.arcsin m / 2)])
private lemma convexOn_sin_sq :
    ConvexOn ℝ (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) (fun x ↦ Real.sin x ^ 2) :=
  convexOn_Ioo_of_deriv isLegendrePairOn_sin_sq.differentiableOn
    (fun x _ ↦ hasDerivAt_sin_sq_trig x) fun _ hx _ hy hxy ↦
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
/-- Variational convex Legendre–Fenchel pair for `x ↦ sin x ^ 2` on `(-π / 4, π / 4)`. -/
theorem isConvexLegendreOn_sin_sq :
    IsConvexLegendreOn (fun x ↦ Real.sin x ^ 2)
      (fun m ↦ (1 / 2) * (m * Real.arcsin m + √(1 - m ^ 2) - 1))
      (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) (Set.Ioo (-1) 1) :=
  isLegendrePairOn_sin_sq.isConvexLegendreOn (neIoo (by linarith [Real.pi_pos])) convexOn_sin_sq
/-- Entry `IV.8`: `x ↦ cos x ^ 2` on `(-π / 4, π / 4)` and `(-1, 1)`. -/
theorem isLegendrePairOn_cos_sq :
    IsLegendrePairOn (fun x ↦ Real.cos x ^ 2)
      (fun m ↦ -(1 / 2) * (m * Real.arcsin m + √(1 - m ^ 2) + 1))
      (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) (Set.Ioo (-1) 1) :=
  isLegendrePairOn_affine (-1) 1 0 1 (by norm_num) (by norm_num) isLegendrePairOn_sin_sq
    (fun x ↦ by rw [show (1 : ℝ) * x + 0 = x by ring]; linarith [Real.sin_sq_add_cos_sq x])
    (fun _ ↦ by simp)
    (fun _ ↦ by simp only [Set.mem_Ioo]; constructor <;> intro <;> constructor <;> linarith)
    fun m _ ↦ by
      have hmul : -1 * 1 * m = -m := by ring
      change -(1 / 2) * (m * Real.arcsin m + √(1 - m ^ 2) + 1) =
        -1 * ((1 / 2) * ((-1 * 1 * m) * Real.arcsin (-1 * 1 * m) +
          √(1 - (-1 * 1 * m) ^ 2) - 1)) - 1 * 0 * m - 1
      rw [hmul, Real.arcsin_neg, neg_sq]; ring_nf
/-- Variational concave Legendre–Fenchel pair for `x ↦ cos x ^ 2` on `(-π / 4, π / 4)`. -/
theorem isConcaveLegendreOn_cos_sq :
    IsConcaveLegendreOn (fun x ↦ Real.cos x ^ 2)
      (fun m ↦ -(1 / 2) * (m * Real.arcsin m + √(1 - m ^ 2) + 1))
      (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) (Set.Ioo (-1) 1) :=
  isConcaveLegendreOn_of_affine (-1) 1 0 1 (neIoo (by linarith [Real.pi_pos])) (convex_Ioo _ _)
    (U := Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) (f := fun x ↦ Real.sin x ^ 2)
    (by convert convexOn_sin_sq using 1; ext x; ring) isLegendrePairOn_cos_sq
    (fun x ↦ by rw [show (1 : ℝ) * x + 0 = x by ring]; linarith [Real.sin_sq_add_cos_sq x])
    fun _ hx ↦ by simpa using hx
private lemma hasDerivAt_two_sin_sqrt_sub {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.sin √t - 2 * √t * Real.cos √t) (Real.sin √x) x := by
  have hd := Real.hasDerivAt_sqrt hx.ne'; have hs := Real.sqrt_pos.mpr hx
  refine (((hd.sin).const_mul (2 : ℝ)).sub ((hd.const_mul (2 : ℝ)).mul hd.cos)).congr_deriv ?_
  field_simp [hs.ne']; ring
private lemma sqrt_lt_pi_div_two_of_lt {x : ℝ} (hx0 : 0 ≤ x) (hx : x < Real.pi ^ 2 / 4) :
    √x < Real.pi / 2 := by
  rw [show Real.pi / 2 = √(Real.pi ^ 2 / 4) by
    rw [show Real.pi ^ 2 / 4 = (Real.pi / 2) ^ 2 by ring, Real.sqrt_sq (half_pos Real.pi_pos).le]]
  exact Real.sqrt_lt_sqrt hx0 hx
/-- Entry `IV.9`: `x ↦ 2 * sin √x - 2 * √x * cos √x` on `(0, π ^ 2 / 4)` and `(0, 1)`. -/
theorem isLegendrePairOn_two_sin_sqrt_sub :
    IsLegendrePairOn (fun x ↦ 2 * Real.sin √x - 2 * √x * Real.cos √x)
      (fun m ↦ m * Real.arcsin m ^ 2 + 2 * √(1 - m ^ 2) * Real.arcsin m - 2 * m)
      (Set.Ioo 0 (Real.pi ^ 2 / 4)) (Set.Ioo 0 1) :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ Real.sin √x) (xInv := fun m ↦ Real.arcsin m ^ 2)
    (fun _ hx ↦ hasDerivAt_two_sin_sqrt_sub hx.1)
    (fun _ hx ↦ sin_Ioo_pos_mem_Ioo ⟨Real.sqrt_pos.mpr hx.1, sqrt_lt_pi_div_two_of_lt hx.1.le hx.2⟩)
    (fun m hm ↦ ⟨sq_pos_of_pos (Real.arcsin_pos.mpr hm.1),
      by nlinarith [Real.arcsin_pos.mpr hm.1, Real.arcsin_lt_pi_div_two.mpr hm.2]⟩)
    (fun x hx ↦ by rw [Real.arcsin_sin (by linarith [Real.sqrt_nonneg x, Real.pi_pos])
      (sqrt_lt_pi_div_two_of_lt hx.1.le hx.2).le, Real.sq_sqrt hx.1.le])
    (fun m hm ↦ by rw [Real.sqrt_sq (Real.arcsin_pos.mpr hm.1).le,
      Real.sin_arcsin (by linarith [hm.1]) hm.2.le])
    (fun m hm ↦ by rw [Real.sqrt_sq (Real.arcsin_pos.mpr hm.1).le,
      Real.sin_arcsin (by linarith [hm.1]) hm.2.le, Real.cos_arcsin]; ring)
/-- Variational convex Legendre–Fenchel pair for `x ↦ 2 * sin √x - 2 * √x * cos √x`. -/
theorem isConvexLegendreOn_two_sin_sqrt_sub :
    IsConvexLegendreOn (fun x ↦ 2 * Real.sin √x - 2 * √x * Real.cos √x)
      (fun m ↦ m * Real.arcsin m ^ 2 + 2 * √(1 - m ^ 2) * Real.arcsin m - 2 * m)
      (Set.Ioo 0 (Real.pi ^ 2 / 4)) (Set.Ioo 0 1) :=
  isConvexLegendreOn_Ioo (by have := Real.pi_pos; positivity) isLegendrePairOn_two_sin_sqrt_sub
    (fun _ hx ↦ hasDerivAt_two_sin_sqrt_sub hx.1) fun x hx y hy hxy ↦
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.sqrt_nonneg x, Real.pi_pos], (sqrt_lt_pi_div_two_of_lt hx.1.le hx.2).le⟩
        ⟨by linarith [Real.sqrt_nonneg y, Real.pi_pos], (sqrt_lt_pi_div_two_of_lt hy.1.le hy.2).le⟩
        (Real.sqrt_le_sqrt hxy)
private def oneSubTwoThirds (m : ℝ) : ℝ := (1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2)
private lemma oneSubTwoThirds_spec {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    0 < oneSubTwoThirds m ∧ oneSubTwoThirds m < 1 ∧ √(1 - oneSubTwoThirds m ^ 2) ^ 3 = m ∧
      oneSubTwoThirds m ^ 3 = (1 - m ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by
  have _ := Real.rpow_pos_of_pos hm.1 ((2 : ℝ) / 3)
  have _ := Real.rpow_lt_one hm.1.le hm.2 (by norm_num : (0 : ℝ) < 2 / 3)
  have h1u : 1 - oneSubTwoThirds m ^ 2 = m ^ ((2 : ℝ) / 3) := by
    simp only [oneSubTwoThirds]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by linarith), sub_sub_cancel]
  refine ⟨Real.rpow_pos_of_pos (by linarith) _,
    Real.rpow_lt_one (by linarith) (by linarith) (by norm_num), ?_, ?_⟩
  · rw [h1u, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hm.1.le]; norm_num
  · simp only [oneSubTwoThirds]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by linarith)]; norm_num
private lemma oneSubTwoThirds_cube {y : ℝ} (hy : 0 ≤ y) :
    oneSubTwoThirds (y ^ 3) = √(1 - y ^ 2) := by
  simp only [oneSubTwoThirds, ← Real.rpow_natCast y 3, ← Real.rpow_mul hy]
  norm_num [← Real.sqrt_eq_rpow]
private lemma hasDerivAt_sin_sub_third_cube (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin t - (1 / 3) * Real.sin t ^ 3) (Real.cos x ^ 3) x := by
  refine ((Real.hasDerivAt_sin x).sub
    (((Real.hasDerivAt_sin x).pow 3).const_mul (1 / 3))).congr_deriv ?_
  linear_combination -Real.cos x * Real.sin_sq_add_cos_sq x
private lemma antitoneOn_cos_cube :
    AntitoneOn (fun x ↦ Real.cos x ^ 3) (Set.Ioo 0 (Real.pi / 2)) := fun _ hx _ hy hxy ↦
  pow_le_pow_left₀ (cos_Ioo_pos_mem_Ioo hy).1.le (antitoneOn_cos_Ioo_pos hx hy hxy) 3
/-- Entry `IV.10` (concave branch): `x ↦ sin x - (1 / 3) * sin x ^ 3` on `(0, π / 2)`. -/
theorem isLegendrePairOn_sin_sub_third_cube_Ioo_pos :
    IsLegendrePairOn (fun x ↦ Real.sin x - (1 / 3) * Real.sin x ^ 3)
      (fun m ↦ m * Real.arcsin ((1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2)) -
        (1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2) +
        (1 / 3) * (1 - m ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioo 0 1) :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ Real.cos x ^ 3) (xInv := fun m ↦ Real.arcsin (oneSubTwoThirds m))
    (fun x _ ↦ hasDerivAt_sin_sub_third_cube x)
    (fun _ hx ↦ ⟨pow_pos (cos_Ioo_pos_mem_Ioo hx).1 3,
      pow_lt_one₀ (cos_Ioo_pos_mem_Ioo hx).1.le (cos_Ioo_pos_mem_Ioo hx).2 (by decide)⟩)
    (fun m hm ↦ ⟨Real.arcsin_pos.mpr (oneSubTwoThirds_spec hm).1,
      Real.arcsin_lt_pi_div_two.mpr (oneSubTwoThirds_spec hm).2.1⟩)
    (fun x hx ↦ by
      rw [oneSubTwoThirds_cube (cos_Ioo_pos_mem_Ioo hx).1.le,
        show 1 - Real.cos x ^ 2 = Real.sin x ^ 2 by linarith [Real.sin_sq_add_cos_sq x],
        Real.sqrt_sq (sin_Ioo_pos_mem_Ioo hx).1.le,
        Real.arcsin_sin (by linarith [hx.1, Real.pi_pos]) hx.2.le])
    (fun m hm ↦ by rw [Real.cos_arcsin]; exact (oneSubTwoThirds_spec hm).2.2.1)
    (fun m hm ↦ by
      rw [Real.sin_arcsin (by linarith [(oneSubTwoThirds_spec hm).1])
        (oneSubTwoThirds_spec hm).2.1.le, (oneSubTwoThirds_spec hm).2.2.2]
      simp only [oneSubTwoThirds]; ring_nf)
/-- Entry `IV.10` (convex branch): `x ↦ sin x - (1 / 3) * sin x ^ 3` on `(-π / 2, 0)`. -/
theorem isLegendrePairOn_sin_sub_third_cube_Ioo_neg :
    IsLegendrePairOn (fun x ↦ Real.sin x - (1 / 3) * Real.sin x ^ 3)
      (fun m ↦ -m * Real.arcsin ((1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2)) +
        (1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2) -
        (1 / 3) * (1 - m ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2))
      (Set.Ioo (-(Real.pi / 2)) 0) (Set.Ioo 0 1) :=
  isLegendrePairOn_odd_half_pi isLegendrePairOn_sin_sub_third_cube_Ioo_pos
    (fun x ↦ by rw [Real.sin_neg]; ring) (fun _ _ ↦ by ring)
private lemma concaveOn_sin_sub_third_cube_Ioo_pos :
    ConcaveOn ℝ (Set.Ioo 0 (Real.pi / 2)) (fun x ↦ Real.sin x - (1 / 3) * Real.sin x ^ 3) :=
  concaveOn_Ioo_of_deriv isLegendrePairOn_sin_sub_third_cube_Ioo_pos.differentiableOn
    (fun x _ ↦ hasDerivAt_sin_sub_third_cube x) antitoneOn_cos_cube
private lemma convexOn_sin_sub_third_cube_Ioo_neg :
    ConvexOn ℝ (Set.Ioo (-(Real.pi / 2)) 0) (fun x ↦ Real.sin x - (1 / 3) * Real.sin x ^ 3) :=
  convexOn_affine_shift (-1) 0 0 concaveOn_sin_sub_third_cube_Ioo_pos.neg (convex_Ioo _ _)
    (fun x ↦ by
      simp only [Pi.neg_apply]; rw [show (-1 : ℝ) * x + 0 = -x by ring, Real.sin_neg]; ring)
    fun x hx ↦ by simpa using (symm_Ioo_zero_iff (Real.pi / 2) x).mp hx
/-- Variational concave Legendre–Fenchel pair for `sin x - (1 / 3) * sin x ^ 3` on `(0, π / 2)`. -/
theorem isConcaveLegendreOn_sin_sub_third_cube_Ioo_pos :
    IsConcaveLegendreOn (fun x ↦ Real.sin x - (1 / 3) * Real.sin x ^ 3)
      (fun m ↦ m * Real.arcsin ((1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2)) -
        (1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2) +
        (1 / 3) * (1 - m ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioo 0 1) :=
  isLegendrePairOn_sin_sub_third_cube_Ioo_pos.isConcaveLegendreOn (neIoo (half_pos Real.pi_pos))
    concaveOn_sin_sub_third_cube_Ioo_pos
/-- Variational convex Legendre–Fenchel pair for `sin x - (1 / 3) * sin x ^ 3` on `(-π / 2, 0)`. -/
theorem isConvexLegendreOn_sin_sub_third_cube_Ioo_neg :
    IsConvexLegendreOn (fun x ↦ Real.sin x - (1 / 3) * Real.sin x ^ 3)
      (fun m ↦ -m * Real.arcsin ((1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2)) +
        (1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2) -
        (1 / 3) * (1 - m ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2))
      (Set.Ioo (-(Real.pi / 2)) 0) (Set.Ioo 0 1) :=
  isLegendrePairOn_sin_sub_third_cube_Ioo_neg.isConvexLegendreOn (neIoo (by linarith [Real.pi_pos]))
    convexOn_sin_sub_third_cube_Ioo_neg
private lemma neg_cos_add_third_cube_eq_shift (x : ℝ) :
    -Real.cos x + (1 / 3) * Real.cos x ^ 3 =
      1 * (Real.sin (1 * x + -(Real.pi / 2)) -
        (1 / 3) * Real.sin (1 * x + -(Real.pi / 2)) ^ 3) + 0 := by
  have hs : Real.sin (1 * x + -(Real.pi / 2)) = -Real.cos x := by
    rw [show 1 * x + -(Real.pi / 2) = x - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
  rw [hs]; ring
private lemma isLegendrePairOn_shift_neg_pi2 {f f₂ g g₂ : ℝ → ℝ} {U U' V : Set ℝ}
    (hp : IsLegendrePairOn f g U V) (hf : ∀ x : ℝ, f₂ x = 1 * f (1 * x + -(Real.pi / 2)) + 0)
    (hU : ∀ x : ℝ, x ∈ U' ↔ 1 * x + -(Real.pi / 2) ∈ U)
    (hg : ∀ m ∈ V, g₂ m = g m + (Real.pi / 2) * m) : IsLegendrePairOn f₂ g₂ U' V :=
  isLegendrePairOn_affine 1 1 (-(Real.pi / 2)) 0 (by norm_num) (by norm_num) hp hf hU
    (fun _ ↦ by simp) fun m hm ↦ by rw [hg m hm]; ring_nf
private lemma mem_Ioo_shift_pi2 (a b x : ℝ) :
    x ∈ Set.Ioo a b ↔ 1 * x + -(Real.pi / 2) ∈ Set.Ioo (a - Real.pi / 2) (b - Real.pi / 2) :=
  ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
/-- Entry `IV.11` (convex branch): `x ↦ -cos x + (1 / 3) * cos x ^ 3` on `(0, π / 2)`. -/
theorem isLegendrePairOn_neg_cos_add_third_cube_Ioo_lt :
    IsLegendrePairOn (fun x ↦ -Real.cos x + (1 / 3) * Real.cos x ^ 3)
      (fun m ↦ m * Real.arccos ((1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2)) +
        (1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2) -
        (1 / 3) * (1 - m ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioo 0 1) :=
  isLegendrePairOn_shift_neg_pi2 isLegendrePairOn_sin_sub_third_cube_Ioo_neg
    neg_cos_add_third_cube_eq_shift (fun x ↦ by simp)
    fun _ _ ↦ by rw [Real.arccos_eq_pi_div_two_sub_arcsin]; ring_nf
/-- Entry `IV.11` (concave branch): `x ↦ -cos x + (1 / 3) * cos x ^ 3` on `(π / 2, π)`. -/
theorem isLegendrePairOn_neg_cos_add_third_cube_Ioo_gt :
    IsLegendrePairOn (fun x ↦ -Real.cos x + (1 / 3) * Real.cos x ^ 3)
      (fun m ↦ m * Real.arccos (-((1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2))) -
        (1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2) +
        (1 / 3) * (1 - m ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2))
      (Set.Ioo (Real.pi / 2) Real.pi) (Set.Ioo 0 1) :=
  isLegendrePairOn_shift_neg_pi2 isLegendrePairOn_sin_sub_third_cube_Ioo_pos
    neg_cos_add_third_cube_eq_shift
    (fun x ↦ by
      rw [mem_Ioo_shift_pi2, sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring])
    fun _ _ ↦ by rw [Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin]; ring_nf
/-- Variational convex Legendre–Fenchel pair for `-cos x + (1 / 3) * cos x ^ 3` on `(0, π / 2)`. -/
theorem isConvexLegendreOn_neg_cos_add_third_cube_Ioo_lt :
    IsConvexLegendreOn (fun x ↦ -Real.cos x + (1 / 3) * Real.cos x ^ 3)
      (fun m ↦ m * Real.arccos ((1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2)) +
        (1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2) -
        (1 / 3) * (1 - m ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioo 0 1) :=
  isLegendrePairOn_neg_cos_add_third_cube_Ioo_lt.isConvexLegendreOn (neIoo (half_pos Real.pi_pos))
    (convexOn_affine_shift 1 (-(Real.pi / 2)) 0 convexOn_sin_sub_third_cube_Ioo_neg
      (convex_Ioo _ _) (fun x ↦ by have h := neg_cos_add_third_cube_eq_shift x; linarith)
      fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
/-- Variational concave Legendre–Fenchel pair for `-cos x + (1 / 3) * cos x ^ 3` on `(π / 2, π)`. -/
theorem isConcaveLegendreOn_neg_cos_add_third_cube_Ioo_gt :
    IsConcaveLegendreOn (fun x ↦ -Real.cos x + (1 / 3) * Real.cos x ^ 3)
      (fun m ↦ m * Real.arccos (-((1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2))) -
        (1 - m ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 2) +
        (1 / 3) * (1 - m ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2))
      (Set.Ioo (Real.pi / 2) Real.pi) (Set.Ioo 0 1) :=
  isConcaveLegendreOn_of_affine 1 1 (-(Real.pi / 2)) 0 (neIoo (by linarith [Real.pi_pos]))
    (convex_Ioo _ _) (U := Set.Ioo 0 (Real.pi / 2))
    (f := fun x ↦ Real.sin x - (1 / 3) * Real.sin x ^ 3)
    (by convert concaveOn_sin_sub_third_cube_Ioo_pos.neg using 1; ext x; simp)
    isLegendrePairOn_neg_cos_add_third_cube_Ioo_gt neg_cos_add_third_cube_eq_shift
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
private lemma hasDerivAt_tan_add_third_cube {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt (fun t : ℝ ↦ Real.tan t + (1 / 3) * Real.tan t ^ 3) ((1 + Real.tan x ^ 2) ^ 2) x :=
  ((hasDerivAt_tan_Ioo hx).add (((hasDerivAt_tan_Ioo hx).pow 3).const_mul (1 / 3))).congr_deriv
    (by ring)
private lemma monotoneOn_one_add_tan_sq_sq :
    MonotoneOn (fun x ↦ (1 + Real.tan x ^ 2) ^ 2) (Set.Ioo 0 (Real.pi / 2)) := fun x hx _ hy hxy ↦
  pow_le_pow_left₀ (by positivity) (monotoneOn_one_add_tan_sq hx hy hxy) 2
/-- Entry `IV.12` (convex branch): `x ↦ tan x + (1 / 3) * tan x ^ 3` on `(0, π / 2)`. -/
theorem isLegendrePairOn_tan_add_third_cube_Ioo_pos :
    IsLegendrePairOn (fun x ↦ Real.tan x + (1 / 3) * Real.tan x ^ 3)
      (fun m ↦ m * Real.arctan ((m ^ ((1 : ℝ) / 2) - 1) ^ ((1 : ℝ) / 2)) -
        (m ^ ((1 : ℝ) / 2) - 1) ^ ((1 : ℝ) / 2) -
        (1 / 3) * (m ^ ((1 : ℝ) / 2) - 1) ^ ((3 : ℝ) / 2))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioi 1) :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ (1 + Real.tan x ^ 2) ^ 2)
    (xInv := fun m ↦ Real.arctan ((m ^ ((1 : ℝ) / 2) - 1) ^ ((1 : ℝ) / 2)))
    (fun _ hx ↦ hasDerivAt_tan_add_third_cube hx)
    (fun _ hx ↦ Set.mem_Ioi.mpr (one_lt_pow₀
      (by linarith [sq_pos_of_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2)]) (by decide)))
    (fun m hm ↦ ⟨Real.arctan_pos.mpr
      (Real.rpow_pos_of_pos (by linarith [Real.one_lt_rpow hm (by norm_num : (0 : ℝ) < 1 / 2)]) _),
      Real.arctan_lt_pi_div_two _⟩)
    (fun x hx ↦ by
      rw [show ((1 + Real.tan x ^ 2) ^ 2) ^ ((1 : ℝ) / 2) = 1 + Real.tan x ^ 2 by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num,
        add_sub_cancel_left, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2).le,
        Real.arctan_tan (by linarith [hx.1, Real.pi_pos]) hx.2])
    (fun m hm ↦ by
      have h1 : 1 < m ^ ((1 : ℝ) / 2) := Real.one_lt_rpow hm (by norm_num)
      rw [Real.tan_arctan, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by linarith), add_sub_cancel,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (zero_lt_one.trans hm).le]; norm_num)
    (fun m hm ↦ by
      have h1 : 1 < m ^ ((1 : ℝ) / 2) := Real.one_lt_rpow hm (by norm_num)
      rw [Real.tan_arctan, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by linarith)]; norm_num; ring)
/-- Entry `IV.12` (concave branch): `x ↦ tan x + (1 / 3) * tan x ^ 3` on `(-π / 2, 0)`. -/
theorem isLegendrePairOn_tan_add_third_cube_Ioo_neg :
    IsLegendrePairOn (fun x ↦ Real.tan x + (1 / 3) * Real.tan x ^ 3)
      (fun m ↦ -m * Real.arctan ((m ^ ((1 : ℝ) / 2) - 1) ^ ((1 : ℝ) / 2)) +
        (m ^ ((1 : ℝ) / 2) - 1) ^ ((1 : ℝ) / 2) +
        (1 / 3) * (m ^ ((1 : ℝ) / 2) - 1) ^ ((3 : ℝ) / 2))
      (Set.Ioo (-(Real.pi / 2)) 0) (Set.Ioi 1) :=
  isLegendrePairOn_odd_half_pi isLegendrePairOn_tan_add_third_cube_Ioo_pos
    (fun x ↦ by rw [Real.tan_neg]; ring) (fun _ _ ↦ by ring)
/-- Variational convex Legendre–Fenchel pair for `tan x + (1 / 3) * tan x ^ 3` on `(0, π / 2)`. -/
theorem isConvexLegendreOn_tan_add_third_cube_Ioo_pos :
    IsConvexLegendreOn (fun x ↦ Real.tan x + (1 / 3) * Real.tan x ^ 3)
      (fun m ↦ m * Real.arctan ((m ^ ((1 : ℝ) / 2) - 1) ^ ((1 : ℝ) / 2)) -
        (m ^ ((1 : ℝ) / 2) - 1) ^ ((1 : ℝ) / 2) -
        (1 / 3) * (m ^ ((1 : ℝ) / 2) - 1) ^ ((3 : ℝ) / 2))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioi 1) :=
  isConvexLegendreOn_Ioo (half_pos Real.pi_pos) isLegendrePairOn_tan_add_third_cube_Ioo_pos
    (fun _ hx ↦ hasDerivAt_tan_add_third_cube hx) monotoneOn_one_add_tan_sq_sq
/-- Variational concave Legendre–Fenchel pair for `tan x + (1 / 3) * tan x ^ 3` on `(-π / 2, 0)`. -/
theorem isConcaveLegendreOn_tan_add_third_cube_Ioo_neg :
    IsConcaveLegendreOn (fun x ↦ Real.tan x + (1 / 3) * Real.tan x ^ 3)
      (fun m ↦ -m * Real.arctan ((m ^ ((1 : ℝ) / 2) - 1) ^ ((1 : ℝ) / 2)) +
        (m ^ ((1 : ℝ) / 2) - 1) ^ ((1 : ℝ) / 2) +
        (1 / 3) * (m ^ ((1 : ℝ) / 2) - 1) ^ ((3 : ℝ) / 2))
      (Set.Ioo (-(Real.pi / 2)) 0) (Set.Ioi 1) :=
  isConcaveLegendreOn_of_odd_monotoneOn (half_pos Real.pi_pos)
    isLegendrePairOn_tan_add_third_cube_Ioo_pos (fun x ↦ by rw [Real.tan_neg]; ring)
    (fun _ _ ↦ by ring) (fun _ hx ↦ hasDerivAt_tan_add_third_cube hx) monotoneOn_one_add_tan_sq_sq
end Papers.arxiv_2208_05043.LegendreTransform
end
end
