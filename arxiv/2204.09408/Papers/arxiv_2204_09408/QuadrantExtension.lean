module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "Curvilinear
   parallelogram identity and mean-value property for a semilinear hyperbolic equation of
   second-order", arXiv:2204.09408, https://arxiv.org/abs/2204.09408, DOI:
   https://doi.org/10.32523/2077-9879-2024-15-2-61-74. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09408.PlanarCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Half-Line and Quadrant `C¹` / `C²` Extensions

This module provides global `C¹` and `C²` extensions from `[0, ∞)` to `ℝ` (`extIciOne`,
`extIciTwo`) and global `C¹` Hestenes reflection from `[0, ∞) × [0, ∞)` to `ℝ × ℝ`
(`reflectFst`, `extFirstQuadOne`). They are used in `WaveMixed.lean` (Section 5.1.3 boundary
matching regularity) and `DarbouxLinear.lean` / `DarbouxNonlinear.lean` (Section 5.2
`darbouxCone` `C¹` source extension).

## Main declarations

* `extIciOne`: global `C¹(ℝ)` Taylor-1 extension of a `C¹([0, ∞))` function
  (`contDiff_one_extIciOne`, `extIciOne_eqOn`, `hasDerivAt_extIciOne`, `deriv_extIciOne`).
* `extIciTwo`: global `C²(ℝ)` Taylor-2 extension of a `C²([0, ∞))` function
  (`contDiff_two_extIciTwo`, `extIciTwo_eqOn`, `hasDerivAt_extIciTwo`, `deriv_extIciTwo`,
  `deriv_deriv_extIciTwo_of_nonneg`).
* `reflectFst`, `extFirstQuadOne`: first-order Hestenes reflection across coordinate boundaries,
  extending `C¹([0, ∞)²)` to `C¹(ℝ²)` (`contDiffOn_reflectFst`, `contDiff_one_extFirstQuadOne`,
  `extFirstQuadOne_eqOn`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09408

open Set Filter Topology

/-! ### 1D half-line Taylor-1 and Taylor-2 extensions -/

section HalfLineExtensions

/-- Global `C¹` extension of `ψ : ℝ → ℝ` from `[0, ∞)` to `ℝ` via its degree-1 Taylor polynomial
at `0`. -/
def extIciOne (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then ψ t else ψ 0 + derivWithin ψ (Ici 0) 0 * t

theorem extIciOne_def (ψ : ℝ → ℝ) :
    extIciOne ψ = fun t ↦ if 0 ≤ t then ψ t else ψ 0 + derivWithin ψ (Ici 0) 0 * t := by
  rfl

@[simp]
theorem extIciOne_apply (ψ : ℝ → ℝ) (t : ℝ) :
    extIciOne ψ t = if 0 ≤ t then ψ t else ψ 0 + derivWithin ψ (Ici 0) 0 * t := by
  rfl

theorem extIciOne_of_nonneg (ψ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    extIciOne ψ t = ψ t := by
  simp [extIciOne_apply, ht]

theorem extIciOne_eqOn (ψ : ℝ → ℝ) : EqOn (extIciOne ψ) ψ (Ici 0) :=
  fun _ ht ↦ extIciOne_of_nonneg ψ ht

private lemma hasDerivWithinAt_Ici_zero {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt ψ (derivWithin ψ (Ici 0) t) (Ici 0) t := by
  have hd := (hψ.differentiableOn one_ne_zero t ht).hasFDerivWithinAt.hasDerivWithinAt
  rw [hd.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  exact hd

private lemma continuousOn_derivWithin_Ici_zero {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) :
    ContinuousOn (derivWithin ψ (Ici 0)) (Ici 0) :=
  ((hψ.continuousOn_fderivWithin (uniqueDiffOn_Ici 0) le_rfl).clm_apply continuousOn_const).congr
    fun t ht ↦ ((hψ.differentiableOn one_ne_zero t ht).hasFDerivWithinAt.hasDerivWithinAt
      |>.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm

private lemma continuous_piecewise_zero {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Ici 0)) (hg₂ : ContinuousOn g₂ (Iic 0))
    (hmatch : g₁ 0 = g₂ 0) :
    Continuous (fun t ↦ if 0 ≤ t then g₁ t else g₂ t) := by
  let g : ℝ → ℝ := fun t ↦ if 0 ≤ t then g₁ t else g₂ t
  have heq₁ : EqOn g g₁ (Ici 0) := fun t ht ↦ by simp [g, mem_Ici.mp ht]
  have heq₂ : EqOn g g₂ (Iic 0) := fun t ht ↦ by
    by_cases h0 : 0 ≤ t
    · have ht0 : t = 0 := le_antisymm (mem_Iic.mp ht) h0
      simp [g, ht0, hmatch]
    · simp [g, h0]
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · exact ((hg₂ t hlt.le).congr heq₂ (heq₂ hlt.le)).continuousAt (Iic_mem_nhds hlt)
  · have hc1 : ContinuousWithinAt g (Ici 0) 0 := (hg₁ 0 le_rfl).congr heq₁ (heq₁ le_rfl)
    have hc2 : ContinuousWithinAt g (Iic 0) 0 := (hg₂ 0 le_rfl).congr heq₂ (heq₂ le_rfl)
    have hunion : Ici (0 : ℝ) ∪ Iic 0 = univ := by ext s; simp
    rw [← continuousWithinAt_univ, ← hunion]
    exact hc1.union hc2
  · exact ((hg₁ t hgt.le).congr heq₁ (heq₁ hgt.le)).continuousAt (Ici_mem_nhds hgt)

/-- Exact derivative of `extIciOne ψ` everywhere on `ℝ` when `ψ ∈ C¹([0, ∞))`. -/
theorem hasDerivAt_extIciOne {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) (t : ℝ) :
    HasDerivAt (extIciOne ψ)
      (if 0 ≤ t then derivWithin ψ (Ici 0) t else derivWithin ψ (Ici 0) 0) t := by
  let d : ℝ := derivWithin ψ (Ici 0) 0
  have haff : ∀ s : ℝ, HasDerivAt (fun x ↦ ψ 0 + d * x) d s := fun s ↦ by
    simpa using (hasDerivAt_const s (ψ 0)).fun_add
      (((hasDerivAt_id' s).const_mul d).congr_deriv (mul_one _))
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · simp only [hlt.not_ge, ↓reduceIte]
    have hev : extIciOne ψ =ᶠ[𝓝 t] fun x ↦ ψ 0 + d * x :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
        simp [extIciOne_apply, (mem_Iio.mp hs).not_ge, d]
    exact (haff t).congr_of_eventuallyEq hev
  · simp only [le_refl, ↓reduceIte]
    have h_pos : HasDerivWithinAt (extIciOne ψ) d (Ici 0) 0 :=
      (hasDerivWithinAt_Ici_zero hψ le_rfl).congr (fun s hs ↦ extIciOne_of_nonneg ψ hs)
        (extIciOne_of_nonneg ψ le_rfl)
    have h_neg : HasDerivWithinAt (extIciOne ψ) d (Iic 0) 0 := by
      have heq : EqOn (extIciOne ψ) (fun x ↦ ψ 0 + d * x) (Iic 0) := fun s hs ↦ by
        by_cases h0 : 0 ≤ s
        · have hs0 : s = 0 := le_antisymm (mem_Iic.mp hs) h0
          simp [extIciOne_apply, hs0]
        · simp [extIciOne_apply, h0, d]
      exact (haff 0).hasDerivWithinAt.congr heq (heq le_rfl)
    have hunion : Ici (0 : ℝ) ∪ Iic 0 = univ := by ext s; simp
    rw [← hasDerivWithinAt_univ, ← hunion]
    exact h_pos.union h_neg
  · simp only [hgt.le, ↓reduceIte]
    have hd : HasDerivAt ψ (derivWithin ψ (Ici 0) t) t :=
      (hasDerivWithinAt_Ici_zero hψ hgt.le).hasDerivAt (Ici_mem_nhds hgt)
    have hev : extIciOne ψ =ᶠ[𝓝 t] ψ :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦
        extIciOne_of_nonneg ψ (mem_Ioi.mp hs).le
    exact hd.congr_of_eventuallyEq hev

@[simp]
theorem deriv_extIciOne {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) (t : ℝ) :
    deriv (extIciOne ψ) t =
      if 0 ≤ t then derivWithin ψ (Ici 0) t else derivWithin ψ (Ici 0) 0 :=
  (hasDerivAt_extIciOne hψ t).deriv

/-- Global `C¹` regularity of `extIciOne ψ` when `ψ ∈ C¹([0, ∞))`. -/
theorem contDiff_one_extIciOne {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) :
    ContDiff ℝ 1 (extIciOne ψ) := by
  have hg_cont : Continuous (fun t ↦
      if 0 ≤ t then derivWithin ψ (Ici 0) t else derivWithin ψ (Ici 0) 0) :=
    continuous_piecewise_zero (continuousOn_derivWithin_Ici_zero hψ) continuousOn_const rfl
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t ↦ (hasDerivAt_extIciOne hψ t).differentiableAt,
    hg_cont.congr fun t ↦ (deriv_extIciOne hψ t).symm⟩

/-- Global `C²` extension of `φ : ℝ → ℝ` from `[0, ∞)` to `ℝ` via its degree-2 Taylor polynomial
at `0`. -/
def extIciTwo (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then φ t
  else φ 0 + derivWithin φ (Ici 0) 0 * t +
    (1 / 2 : ℝ) * derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0 * t ^ 2

theorem extIciTwo_def (φ : ℝ → ℝ) :
    extIciTwo φ = fun t ↦ if 0 ≤ t then φ t
      else φ 0 + derivWithin φ (Ici 0) 0 * t +
        (1 / 2 : ℝ) * derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0 * t ^ 2 := by
  rfl

@[simp]
theorem extIciTwo_apply (φ : ℝ → ℝ) (t : ℝ) :
    extIciTwo φ t = if 0 ≤ t then φ t
      else φ 0 + derivWithin φ (Ici 0) 0 * t +
        (1 / 2 : ℝ) * derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0 * t ^ 2 := by
  rfl

theorem extIciTwo_of_nonneg (φ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    extIciTwo φ t = φ t := by
  simp [extIciTwo_apply, ht]

theorem extIciTwo_eqOn (φ : ℝ → ℝ) : EqOn (extIciTwo φ) φ (Ici 0) :=
  fun _ ht ↦ extIciTwo_of_nonneg φ ht

private lemma contDiffOn_one_derivWithin_Ici_zero {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0)) :
    ContDiffOn ℝ 1 (derivWithin φ (Ici 0)) (Ici 0) := by
  have hfd := hφ.fderivWithin (uniqueDiffOn_Ici 0) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  refine (hfd.clm_apply (contDiffOn_const (c := (1 : ℝ)))).congr fun t ht ↦ ?_
  exact ((hφ.differentiableOn (by norm_num) t ht).hasFDerivWithinAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici 0 t ht)).symm

/-- Exact derivative of `extIciTwo φ` everywhere on `ℝ` when `φ ∈ C²([0, ∞))`: it equals
`extIciOne (derivWithin φ (Ici 0))`. -/
theorem hasDerivAt_extIciTwo {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (t : ℝ) :
    HasDerivAt (extIciTwo φ) (extIciOne (derivWithin φ (Ici 0)) t) t := by
  let d₁ : ℝ := derivWithin φ (Ici 0) 0
  let d₂ : ℝ := derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0
  have hpoly : ∀ s : ℝ, HasDerivAt (fun x ↦ φ 0 + d₁ * x + (1 / 2 : ℝ) * d₂ * x ^ 2)
      (d₁ + d₂ * s) s := fun s ↦ by
    have h1 : HasDerivAt (fun x ↦ φ 0 + d₁ * x) d₁ s := by
      simpa using (hasDerivAt_const s (φ 0)).fun_add
        (((hasDerivAt_id' s).const_mul d₁).congr_deriv (mul_one _))
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * d₂ * x ^ 2) (d₂ * s) s := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        ((hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * d₂)).congr_deriv (by ring)
    exact h1.fun_add h2
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : extIciTwo φ =ᶠ[𝓝 t] fun x ↦ φ 0 + d₁ * x + (1 / 2 : ℝ) * d₂ * x ^ 2 :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
        simp [extIciTwo_apply, (mem_Iio.mp hs).not_ge, d₁, d₂]
    have hval : extIciOne (derivWithin φ (Ici 0)) t = d₁ + d₂ * t := by
      simp [extIciOne_apply, hlt.not_ge, d₁, d₂]
    rw [hval]
    exact (hpoly t).congr_of_eventuallyEq hev
  · have h_pos : HasDerivWithinAt (extIciTwo φ) d₁ (Ici 0) 0 :=
      (hasDerivWithinAt_Ici_zero (hφ.of_le (by norm_num)) le_rfl).congr
        (fun s hs ↦ extIciTwo_of_nonneg φ hs) (extIciTwo_of_nonneg φ le_rfl)
    have h_neg : HasDerivWithinAt (extIciTwo φ) d₁ (Iic 0) 0 := by
      have heq : EqOn (extIciTwo φ)
          (fun x ↦ φ 0 + d₁ * x + (1 / 2 : ℝ) * d₂ * x ^ 2) (Iic 0) := fun s hs ↦ by
        by_cases h0 : 0 ≤ s
        · have hs0 : s = 0 := le_antisymm (mem_Iic.mp hs) h0
          simp [extIciTwo_apply, hs0]
        · simp [extIciTwo_apply, h0, d₁, d₂]
      exact ((hpoly 0).congr_deriv (by ring)).hasDerivWithinAt.congr heq (heq le_rfl)
    have hunion : Ici (0 : ℝ) ∪ Iic 0 = univ := by ext s; simp
    have hval : extIciOne (derivWithin φ (Ici 0)) 0 = d₁ := by
      simp [extIciOne_apply, d₁]
    rw [hval, ← hasDerivWithinAt_univ, ← hunion]
    exact h_pos.union h_neg
  · have hd : HasDerivAt φ (derivWithin φ (Ici 0) t) t :=
      (hasDerivWithinAt_Ici_zero (hφ.of_le (by norm_num)) hgt.le).hasDerivAt (Ici_mem_nhds hgt)
    have hev : extIciTwo φ =ᶠ[𝓝 t] φ :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦
        extIciTwo_of_nonneg φ (mem_Ioi.mp hs).le
    rw [extIciOne_of_nonneg _ hgt.le]
    exact hd.congr_of_eventuallyEq hev

@[simp]
theorem deriv_extIciTwo {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (t : ℝ) :
    deriv (extIciTwo φ) t = extIciOne (derivWithin φ (Ici 0)) t :=
  (hasDerivAt_extIciTwo hφ t).deriv

theorem deriv_extIciTwo_of_nonneg {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    deriv (extIciTwo φ) t = derivWithin φ (Ici 0) t := by
  rw [deriv_extIciTwo hφ, extIciOne_of_nonneg _ ht]

theorem deriv_deriv_extIciTwo_of_nonneg {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    deriv (deriv (extIciTwo φ)) t = derivWithin (derivWithin φ (Ici 0)) (Ici 0) t := by
  have h1 : ContDiffOn ℝ 1 (derivWithin φ (Ici 0)) (Ici 0) := contDiffOn_one_derivWithin_Ici_zero hφ
  have heq : deriv (extIciTwo φ) = extIciOne (derivWithin φ (Ici 0)) :=
    funext (deriv_extIciTwo hφ)
  rw [heq, deriv_extIciOne h1 t, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]

/-- Global `C²` regularity of `extIciTwo φ` when `φ ∈ C²([0, ∞))`. -/
theorem contDiff_two_extIciTwo {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0)) :
    ContDiff ℝ 2 (extIciTwo φ) := by
  have h1 : ContDiff ℝ 1 (extIciOne (derivWithin φ (Ici 0))) :=
    contDiff_one_extIciOne (contDiffOn_one_derivWithin_Ici_zero hφ)
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 by norm_num,
    contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_extIciTwo hφ t).differentiableAt,
    fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  rw [WithTop.coe_one]
  exact contDiffOn_univ.mp (h1.contDiffOn.congr fun t _ ↦ deriv_extIciTwo hφ t)

end HalfLineExtensions

/-! ### 2D half-plane and first-quadrant Hestenes `C¹` extensions -/

section QuadrantHestenes

/-- First-order Hestenes reflection across `{x : ℝ × ℝ | x.1 = 0}`:
`reflectFst F (x₁, x₂) = F (x₁, x₂)` for `0 ≤ x₁`, and `2 * F (0, x₂) - F (-x₁, x₂)` for
`x₁ < 0`. -/
def reflectFst (F : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  if 0 ≤ x.1 then F x else 2 * F (0, x.2) - F (-x.1, x.2)

theorem reflectFst_def (F : ℝ × ℝ → ℝ) :
    reflectFst F = fun x ↦ if 0 ≤ x.1 then F x else 2 * F (0, x.2) - F (-x.1, x.2) := by
  rfl

@[simp]
theorem reflectFst_apply (F : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    reflectFst F x = if 0 ≤ x.1 then F x else 2 * F (0, x.2) - F (-x.1, x.2) := by
  rfl

theorem reflectFst_of_nonneg (F : ℝ × ℝ → ℝ) {x : ℝ × ℝ} (hx : 0 ≤ x.1) :
    reflectFst F x = F x := by
  simp [reflectFst_apply, hx]

private lemma reflectFst_of_nonpos (F : ℝ × ℝ → ℝ) {x : ℝ × ℝ} (hx : x.1 ≤ 0) :
    reflectFst F x = 2 * F (0, x.2) - F (-x.1, x.2) := by
  by_cases h0 : 0 ≤ x.1
  · have hx0 : x.1 = 0 := le_antisymm hx h0
    have hxeq : x = (0, x.2) := Prod.ext hx0 rfl
    rw [hxeq, reflectFst_apply]
    simp only [le_refl, ↓reduceIte, neg_zero]
    ring
  · simp [reflectFst_apply, h0]

private lemma hasFDerivWithinAt_reflectFst_neg {F : ℝ × ℝ → ℝ} {J : Set ℝ}
    {p₁ p₂ : ℝ × ℝ → ℝ}
    (hF : ∀ y ∈ Ici (0 : ℝ) ×ˢ J, HasFDerivWithinAt F
      (p₁ y • ContinuousLinearMap.fst ℝ ℝ ℝ + p₂ y • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ici (0 : ℝ) ×ˢ J) y)
    {x : ℝ × ℝ} (hx1 : x.1 ≤ 0) (hx2 : x.2 ∈ J) :
    HasFDerivWithinAt (fun y : ℝ × ℝ ↦ 2 * F (0, y.2) - F (-y.1, y.2))
      (p₁ (-x.1, x.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p₂ (0, x.2) - p₂ (-x.1, x.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Iic (0 : ℝ) ×ˢ J) x := by
  have hx0_mem : (0, x.2) ∈ Ici (0 : ℝ) ×ˢ J := ⟨le_rfl, hx2⟩
  have hxm_mem : (-x.1, x.2) ∈ Ici (0 : ℝ) ×ˢ J := ⟨neg_nonneg.mpr hx1, hx2⟩
  have hmap0 : HasFDerivWithinAt (fun y : ℝ × ℝ ↦ ((0 : ℝ), y.2))
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (Iic (0 : ℝ) ×ˢ J) x :=
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x))).hasFDerivWithinAt
  have hF0 : HasFDerivWithinAt (fun y : ℝ × ℝ ↦ 2 * F (0, y.2))
      ((2 * p₂ (0, x.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (Iic (0 : ℝ) ×ˢ J) x := by
    have hcomp := HasFDerivWithinAt.comp (f := fun y : ℝ × ℝ ↦ ((0 : ℝ), y.2)) x
      (hF (0, x.2) hx0_mem) hmap0 (fun y hy ↦ ⟨le_rfl, hy.2⟩)
    exact (hcomp.const_mul 2).congr_fderiv (by ext <;> simp)
  have hmapm : HasFDerivWithinAt (fun y : ℝ × ℝ ↦ (-y.1, y.2))
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (Iic (0 : ℝ) ×ˢ J) x :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).fun_neg.prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x))).hasFDerivWithinAt
  have hFm : HasFDerivWithinAt (fun y : ℝ × ℝ ↦ F (-y.1, y.2))
      ((-p₁ (-x.1, x.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        p₂ (-x.1, x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (Iic (0 : ℝ) ×ˢ J) x := by
    have hcomp := HasFDerivWithinAt.comp (f := fun y : ℝ × ℝ ↦ (-y.1, y.2)) x
      (hF (-x.1, x.2) hxm_mem) hmapm (fun y hy ↦ ⟨neg_nonneg.mpr hy.1, hy.2⟩)
    exact hcomp.congr_fderiv (by ext <;> simp)
  exact (hF0.fun_sub hFm).congr_fderiv (by ext <;> simp)

private lemma continuousOn_piecewise_fst_zero {g₁ g₂ : ℝ × ℝ → ℝ} {J : Set ℝ}
    (hg₁ : ContinuousOn g₁ (Ici (0 : ℝ) ×ˢ J))
    (hg₂ : ContinuousOn g₂ (Iic (0 : ℝ) ×ˢ J))
    (hmatch : ∀ y ∈ J, g₁ (0, y) = g₂ (0, y)) :
    ContinuousOn (fun x : ℝ × ℝ ↦ if 0 ≤ x.1 then g₁ x else g₂ x) (univ ×ˢ J) := by
  let g : ℝ × ℝ → ℝ := fun x ↦ if 0 ≤ x.1 then g₁ x else g₂ x
  have heq₁ : EqOn g g₁ (Ici (0 : ℝ) ×ˢ J) := fun x hx ↦ by
    dsimp only [g]; rw [ite_eq_left_iff]; exact fun h ↦ absurd (mem_Ici.mp hx.1) h
  have heq₂ : EqOn g g₂ (Iic (0 : ℝ) ×ˢ J) := fun x hx ↦ by
    dsimp only [g]
    by_cases h0 : 0 ≤ x.1
    · have hx0 : x.1 = 0 := le_antisymm (mem_Iic.mp hx.1) h0
      have hx' : x = (0, x.2) := Prod.ext hx0 rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), hx', hmatch x.2 hx.2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
  have hunion : Ici (0 : ℝ) ×ˢ J ∪ Iic (0 : ℝ) ×ˢ J = univ ×ˢ J := by
    ext x
    simp only [mem_union, mem_prod, mem_Ici, mem_Iic, mem_univ, true_and]
    exact ⟨Or.rec And.right And.right, fun hx ↦ (le_total 0 x.1).imp (fun h ↦ ⟨h, hx⟩)
      (fun h ↦ ⟨h, hx⟩)⟩
  rw [← hunion]
  intro x hx
  have hxJ : x.2 ∈ J := by rcases hx with h | h <;> exact h.2
  rcases lt_trichotomy x.1 0 with hlt | h0 | hgt
  · have hmem : Iio (0 : ℝ) ×ˢ J ∈ 𝓝[Ici (0 : ℝ) ×ˢ J ∪ Iic (0 : ℝ) ×ˢ J] x := by
      rw [hunion]
      exact mem_nhdsWithin.mpr ⟨Iio 0 ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hlt, mem_univ _⟩,
        fun y hy ↦ ⟨hy.1.1, hy.2.2⟩⟩
    have hc : ContinuousWithinAt g (Iic (0 : ℝ) ×ˢ J) x :=
      (hg₂ x ⟨hlt.le, hxJ⟩).congr heq₂ (heq₂ ⟨hlt.le, hxJ⟩)
    exact (hc.mono fun y (hy : y ∈ Iio (0 : ℝ) ×ˢ J) ↦ ⟨hy.1.le, hy.2⟩).mono_of_mem_nhdsWithin hmem
  · exact ((hg₁ x ⟨h0.ge, hxJ⟩).congr heq₁ (heq₁ ⟨h0.ge, hxJ⟩)).union
      ((hg₂ x ⟨h0.le, hxJ⟩).congr heq₂ (heq₂ ⟨h0.le, hxJ⟩))
  · have hmem : Ioi (0 : ℝ) ×ˢ J ∈ 𝓝[Ici (0 : ℝ) ×ˢ J ∪ Iic (0 : ℝ) ×ˢ J] x := by
      rw [hunion]
      exact mem_nhdsWithin.mpr ⟨Ioi 0 ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨hgt, mem_univ _⟩,
        fun y hy ↦ ⟨hy.1.1, hy.2.2⟩⟩
    have hc : ContinuousWithinAt g (Ici (0 : ℝ) ×ˢ J) x :=
      (hg₁ x ⟨hgt.le, hxJ⟩).congr heq₁ (heq₁ ⟨hgt.le, hxJ⟩)
    exact (hc.mono fun y (hy : y ∈ Ioi (0 : ℝ) ×ˢ J) ↦ ⟨hy.1.le, hy.2⟩).mono_of_mem_nhdsWithin hmem

/-- `reflectFst F` extends `C¹([0, ∞) × J)` to `C¹(ℝ × J)` for any convex set `J ⊆ ℝ` with
nonempty interior. -/
theorem contDiffOn_reflectFst {F : ℝ × ℝ → ℝ} {J : Set ℝ}
    (hJc : Convex ℝ J) (hJi : (interior J).Nonempty)
    (hF : ContDiffOn ℝ 1 F (Ici 0 ×ˢ J)) :
    ContDiffOn ℝ 1 (reflectFst F) (univ ×ˢ J) := by
  let Q : Set (ℝ × ℝ) := Ici 0 ×ˢ J
  let Ω : Set (ℝ × ℝ) := univ ×ˢ J
  have hQ_uniq : UniqueDiffOn ℝ Q :=
    UniqueDiffOn.prod (uniqueDiffOn_Ici 0) (uniqueDiffOn_convex hJc hJi)
  have hΩ_uniq : UniqueDiffOn ℝ Ω :=
    UniqueDiffOn.prod uniqueDiffOn_univ (uniqueDiffOn_convex hJc hJi)
  let p₁ : ℝ × ℝ → ℝ := fun y ↦ fderivWithin ℝ F Q y (1, 0)
  let p₂ : ℝ × ℝ → ℝ := fun y ↦ fderivWithin ℝ F Q y (0, 1)
  have hp₁_cont : ContinuousOn p₁ Q :=
    (hF.continuousOn_fderivWithin hQ_uniq le_rfl).clm_apply continuousOn_const
  have hp₂_cont : ContinuousOn p₂ Q :=
    (hF.continuousOn_fderivWithin hQ_uniq le_rfl).clm_apply continuousOn_const
  have hF_fd : ∀ y ∈ Q, HasFDerivWithinAt F
      (p₁ y • ContinuousLinearMap.fst ℝ ℝ ℝ + p₂ y • ContinuousLinearMap.snd ℝ ℝ ℝ) Q y := by
    intro y hy
    have hfd := (hF.differentiableOn one_ne_zero y hy).hasFDerivWithinAt
    refine hfd.congr_fderiv ?_
    ext <;> simp [p₁, p₂, Q]
  let g₁ : ℝ × ℝ → ℝ := fun x ↦ if 0 ≤ x.1 then p₁ x else p₁ (-x.1, x.2)
  let g₂ : ℝ × ℝ → ℝ := fun x ↦ if 0 ≤ x.1 then p₂ x else 2 * p₂ (0, x.2) - p₂ (-x.1, x.2)
  have hg₁_cont : ContinuousOn g₁ Ω := by
    have hm : ContinuousOn (fun x : ℝ × ℝ ↦ p₁ (-x.1, x.2)) (Iic 0 ×ˢ J) :=
      hp₁_cont.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
        fun x hx ↦ ⟨neg_nonneg.mpr hx.1, hx.2⟩
    exact continuousOn_piecewise_fst_zero hp₁_cont hm fun y _ ↦ by simp
  have hg₂_cont : ContinuousOn g₂ Ω := by
    have hm0 : ContinuousOn (fun x : ℝ × ℝ ↦ p₂ (0, x.2)) (Iic 0 ×ˢ J) :=
      hp₂_cont.comp (continuous_const.prodMk continuous_snd).continuousOn
        fun x hx ↦ ⟨le_rfl, hx.2⟩
    have hmm : ContinuousOn (fun x : ℝ × ℝ ↦ p₂ (-x.1, x.2)) (Iic 0 ×ˢ J) :=
      hp₂_cont.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
        fun x hx ↦ ⟨neg_nonneg.mpr hx.1, hx.2⟩
    exact continuousOn_piecewise_fst_zero hp₂_cont ((continuousOn_const.mul hm0).sub hmm)
      fun y _ ↦ by ring
  have href_fd : ∀ x ∈ Ω, HasFDerivWithinAt (reflectFst F)
      (g₁ x • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ x • ContinuousLinearMap.snd ℝ ℝ ℝ) Ω x := by
    intro x hx
    have hxJ : x.2 ∈ J := hx.2
    have hunion : Q ∪ Iic 0 ×ˢ J = Ω := by
      ext y
      simp only [Q, Ω, mem_union, mem_prod, mem_Ici, mem_Iic, mem_univ, true_and]
      exact ⟨Or.rec And.right And.right, fun hy ↦ (le_total 0 y.1).imp (fun h ↦ ⟨h, hy⟩)
        (fun h ↦ ⟨h, hy⟩)⟩
    rcases lt_trichotomy x.1 0 with hlt | h0 | hgt
    · have hmem : Iio (0 : ℝ) ×ˢ J ∈ 𝓝[Ω] x :=
        mem_nhdsWithin.mpr ⟨Iio 0 ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hlt, mem_univ _⟩,
          fun y hy ↦ ⟨hy.1.1, hy.2.2⟩⟩
      have hfd_neg := (hasFDerivWithinAt_reflectFst_neg hF_fd hlt.le hxJ).congr
        (fun y hy ↦ reflectFst_of_nonpos F hy.1) (reflectFst_of_nonpos F hlt.le)
      have hL : g₁ x • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ x • ContinuousLinearMap.snd ℝ ℝ ℝ =
          p₁ (-x.1, x.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (2 * p₂ (0, x.2) - p₂ (-x.1, x.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        simp [g₁, g₂, hlt.not_ge]
      rw [hL]
      refine (hfd_neg.mono fun y (hy : y ∈ Iio (0 : ℝ) ×ˢ J) ↦ ⟨hy.1.le, hy.2⟩)
        |>.mono_of_mem_nhdsWithin hmem
    · have hfd_pos : HasFDerivWithinAt (reflectFst F)
          (g₁ x • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ x • ContinuousLinearMap.snd ℝ ℝ ℝ) Q x := by
        have hL : g₁ x • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ x • ContinuousLinearMap.snd ℝ ℝ ℝ =
            p₁ x • ContinuousLinearMap.fst ℝ ℝ ℝ + p₂ x • ContinuousLinearMap.snd ℝ ℝ ℝ := by
          simp [g₁, g₂, h0]
        rw [hL]
        exact (hF_fd x ⟨h0.ge, hxJ⟩).congr (fun y hy ↦ reflectFst_of_nonneg F hy.1)
          (reflectFst_of_nonneg F h0.ge)
      have hfd_neg : HasFDerivWithinAt (reflectFst F)
          (g₁ x • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ x • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (Iic 0 ×ˢ J) x := by
        have hx0 : ((0 : ℝ), x.2) = x := Prod.ext h0.symm rfl
        have hL : g₁ x • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ x • ContinuousLinearMap.snd ℝ ℝ ℝ =
            p₁ (-x.1, x.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (2 * p₂ (0, x.2) - p₂ (-x.1, x.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
          simp only [g₁, g₂, h0, le_refl, ↓reduceIte, neg_zero, hx0]
          ext <;> simp
          ring
        rw [hL]
        exact (hasFDerivWithinAt_reflectFst_neg hF_fd h0.le hxJ).congr
          (fun y hy ↦ reflectFst_of_nonpos F hy.1) (reflectFst_of_nonpos F h0.le)
      rw [← hunion]
      exact hfd_pos.union hfd_neg
    · have hmem : Q ∈ 𝓝[Ω] x :=
        mem_nhdsWithin.mpr ⟨Ioi 0 ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨hgt, mem_univ _⟩,
          fun y hy ↦ ⟨hy.1.1.le, hy.2.2⟩⟩
      have hL : g₁ x • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ x • ContinuousLinearMap.snd ℝ ℝ ℝ =
          p₁ x • ContinuousLinearMap.fst ℝ ℝ ℝ + p₂ x • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        simp [g₁, g₂, hgt.le]
      rw [hL]
      exact ((hF_fd x ⟨hgt.le, hxJ⟩).congr (fun y hy ↦ reflectFst_of_nonneg F hy.1)
        (reflectFst_of_nonneg F hgt.le)).mono_of_mem_nhdsWithin hmem
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_fderivWithin hΩ_uniq]
  refine ⟨fun x hx ↦ (href_fd x hx).differentiableWithinAt,
    fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  rw [WithTop.coe_zero, contDiffOn_zero]
  exact ((hg₁_cont.smul continuousOn_const).add (hg₂_cont.smul continuousOn_const)).congr
    fun x hx ↦ (href_fd x hx).fderivWithin (hΩ_uniq x hx)

/-- Global `C¹` Hestenes reflection of `f : ℝ × ℝ → ℝ` from `[0, ∞) × [0, ∞)` to `ℝ × ℝ`. -/
def extFirstQuadOne (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  reflectFst (fun y : ℝ × ℝ ↦ reflectFst f (y.2, y.1)) (x.2, x.1)

theorem extFirstQuadOne_def (f : ℝ × ℝ → ℝ) :
    extFirstQuadOne f = fun x : ℝ × ℝ ↦
      reflectFst (fun y : ℝ × ℝ ↦ reflectFst f (y.2, y.1)) (x.2, x.1) := by
  rfl

@[simp]
theorem extFirstQuadOne_apply (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    extFirstQuadOne f x =
      reflectFst (fun y : ℝ × ℝ ↦ reflectFst f (y.2, y.1)) (x.2, x.1) := by
  rfl

theorem extFirstQuadOne_of_mem (f : ℝ × ℝ → ℝ) {x : ℝ × ℝ} (hx : x ∈ Ici 0 ×ˢ Ici 0) :
    extFirstQuadOne f x = f x := by
  rw [extFirstQuadOne_apply, reflectFst_of_nonneg _ (x := (x.2, x.1)) hx.2,
    reflectFst_of_nonneg _ (x := x) hx.1]

theorem extFirstQuadOne_eqOn (f : ℝ × ℝ → ℝ) :
    EqOn (extFirstQuadOne f) f (Ici 0 ×ˢ Ici 0) :=
  fun _ hx ↦ extFirstQuadOne_of_mem f hx

/-- Global `C¹(ℝ × ℝ)` regularity of `extFirstQuadOne f` when `f ∈ C¹([0, ∞) × [0, ∞))`. -/
theorem contDiff_one_extFirstQuadOne {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0 ×ˢ Ici 0)) :
    ContDiff ℝ 1 (extFirstQuadOne f) := by
  have h1 : ContDiffOn ℝ 1 (reflectFst f) (univ ×ˢ Ici 0) :=
    contDiffOn_reflectFst (convex_Ici 0) ⟨1, by simp⟩ hf
  have hswap1 : ContDiffOn ℝ 1 (fun y : ℝ × ℝ ↦ reflectFst f (y.2, y.1)) (Ici 0 ×ˢ univ) :=
    h1.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun y hy ↦ ⟨mem_univ _, hy.1⟩
  have h2 : ContDiffOn ℝ 1 (reflectFst (fun y : ℝ × ℝ ↦ reflectFst f (y.2, y.1)))
      (univ ×ˢ (univ : Set ℝ)) :=
    contDiffOn_reflectFst convex_univ ⟨0, by simp⟩ hswap1
  have hcont : ContDiffOn ℝ 1 (extFirstQuadOne f) univ := by
    refine (h2.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩).congr fun x _ ↦ rfl
  exact contDiffOn_univ.mp hcont

end QuadrantHestenes

end Papers.arxiv_2204_09408

end
