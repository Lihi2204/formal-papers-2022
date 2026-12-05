module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makiko Sasada, Ryosuke Uozumi, "Yang-Baxter
   maps and independence preserving property", arXiv:2212.00963,
   https://arxiv.org/abs/2212.00963, DOI: https://doi.org/10.1214/24-ejp1107. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Basic Maps and Quadrirational Yang-Baxter Maps

This file defines the basic coordinate transformations (`I`, `\theta_\alpha`, `\pi`, and odds
maps), the auxiliary polynomials `\sigma_1, \dots, \sigma_4` and their identities, and the four
subtraction-free `[2:2]` quadrirational Yang-Baxter maps `H_I^+`, `H_{II}^+`, `H_{III,A}`, and
`F_{\mathrm{GIG}} = H_{III,B}`, together with domain preservation, involutivity, and measurability.

## Source correspondence

* Sasada & Uozumi (`arXiv:2212.00963`, `Yang-Baxter_submit_ver2.tex`):
  * Basic bijections `I`, `\theta_\alpha`, `\pi` (`subsec:notation`).
  * Quadrirational Yang-Baxter maps `H_I^+`, `H_{II}^+`, `H_{III,A}`, `F_{\mathrm{GIG}}`
    (Introduction and `sec:YB-map`).
  * Auxiliary polynomials `\sigma_1, \dots, \sigma_4` and identities (`sec:proof`).

## Formalization Notes

* None in the map definitions themselves.
-/

public section

namespace Papers.arxiv_2212_00963

noncomputable section

open Set

/-! ### Basic coordinate maps -/

/-- The multiplicative inversion map `I(x) = x⁻¹` on `ℝ`. -/
def invMap (x : ℝ) : ℝ := x⁻¹

theorem invMap_def : invMap = fun x ↦ x⁻¹ := by rfl

@[simp]
theorem invMap_apply (x : ℝ) : invMap x = x⁻¹ := by rfl

/-- The positive scaling map `\theta_\alpha(x) = \alpha x` on `ℝ`. -/
def scaleMap (α x : ℝ) : ℝ := α * x

theorem scaleMap_def (α : ℝ) : scaleMap α = fun x ↦ α * x := by rfl

@[simp]
theorem scaleMap_apply (α x : ℝ) : scaleMap α x = α * x := by rfl

/-- The coordinate transposition `\pi(x, y) = (y, x)` on `ℝ × ℝ`. -/
def swapMap (z : ℝ × ℝ) : ℝ × ℝ := (z.2, z.1)

theorem swapMap_def : swapMap = fun z ↦ (z.2, z.1) := by rfl

@[simp]
theorem swapMap_apply (x y : ℝ) : swapMap (x, y) = (y, x) := by rfl

/-- The odds map `x ↦ x / (1 - x)` mapping `(0, 1)` bijectively onto `(0, \infty)`. -/
def oddsMap (x : ℝ) : ℝ := x / (1 - x)

theorem oddsMap_def : oddsMap = fun x ↦ x / (1 - x) := by rfl

@[simp]
theorem oddsMap_apply (x : ℝ) : oddsMap x = x / (1 - x) := by rfl

/-- The inverse odds map `x ↦ x / (1 + x)` mapping `(0, \infty)` bijectively onto `(0, 1)`. -/
def oddsInvMap (x : ℝ) : ℝ := x / (1 + x)

theorem oddsInvMap_def : oddsInvMap = fun x ↦ x / (1 + x) := by rfl

@[simp]
theorem oddsInvMap_apply (x : ℝ) : oddsInvMap x = x / (1 + x) := by rfl

theorem invMap_mapsTo_Ioi : MapsTo invMap (Ioi 0) (Ioi 0) :=
  fun _ hx ↦ inv_pos.mpr hx

theorem invMap_invMap (x : ℝ) : invMap (invMap x) = x :=
  inv_inv x

theorem scaleMap_mapsTo_Ioi {α : ℝ} (hα : 0 < α) : MapsTo (scaleMap α) (Ioi 0) (Ioi 0) :=
  fun _ hx ↦ mul_pos hα hx

theorem scaleMap_comp_inv {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    scaleMap α (scaleMap α⁻¹ x) = x := by
  simp only [scaleMap_apply]
  field_simp

theorem inv_comp_scaleMap {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    scaleMap α⁻¹ (scaleMap α x) = x := by
  simp only [scaleMap_apply]
  field_simp

theorem swapMap_mapsTo_IoiProd : MapsTo swapMap (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) :=
  fun _ hz ↦ ⟨hz.2, hz.1⟩

theorem swapMap_swapMap (z : ℝ × ℝ) : swapMap (swapMap z) = z := by
  rcases z with ⟨x, y⟩
  simp

theorem oddsMap_mapsTo_Ioi {x : ℝ} (hx : x ∈ Ioo 0 1) : oddsMap x ∈ Ioi 0 :=
  div_pos hx.1 (sub_pos.mpr hx.2)

theorem oddsInvMap_mapsTo_Ioo {x : ℝ} (hx : x ∈ Ioi 0) : oddsInvMap x ∈ Ioo 0 1 := by
  have h1 : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
  exact ⟨div_pos hx h1, (div_lt_one h1).mpr (by linarith [mem_Ioi.mp hx])⟩

theorem oddsInvMap_oddsMap {x : ℝ} (hx : x ∈ Ioo 0 1) : oddsInvMap (oddsMap x) = x := by
  have h1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  simp only [oddsInvMap_apply, oddsMap_apply]
  field_simp
  ring

theorem oddsMap_oddsInvMap {x : ℝ} (hx : x ∈ Ioi 0) : oddsMap (oddsInvMap x) = x := by
  have h1 : 1 + x ≠ 0 := by linarith [mem_Ioi.mp hx]
  simp only [oddsMap_apply, oddsInvMap_apply]
  field_simp
  ring

@[fun_prop] theorem measurable_invMap : Measurable invMap := measurable_inv
@[fun_prop] theorem measurable_scaleMap (α : ℝ) : Measurable (scaleMap α) :=
  measurable_const.mul measurable_id
@[fun_prop] theorem measurable_swapMap : Measurable swapMap :=
  measurable_snd.prodMk measurable_fst
@[fun_prop] theorem measurable_oddsMap : Measurable oddsMap :=
  measurable_id.div (measurable_const.sub measurable_id)
@[fun_prop] theorem measurable_oddsInvMap : Measurable oddsInvMap :=
  measurable_id.div (measurable_const.add measurable_id)

/-! ### Auxiliary polynomials `\sigma_1, \dots, \sigma_4` -/

/-- First numerator polynomial `\sigma_1(x, y) = \beta + \alpha x + \beta y + \alpha \beta x y`. -/
def sigma1 (α β x y : ℝ) : ℝ := β + α * x + β * y + α * β * x * y

/-- First denominator polynomial `\sigma_2(x, y) = 1 + x + y + \beta x y`. -/
def sigma2 (β x y : ℝ) : ℝ := 1 + x + y + β * x * y

/-- Second numerator polynomial `\sigma_3(x, y) = \alpha + \alpha x + \beta y + \alpha \beta x y`.
-/
def sigma3 (α β x y : ℝ) : ℝ := α + α * x + β * y + α * β * x * y

/-- Second denominator polynomial `\sigma_4(x, y) = 1 + x + y + \alpha x y`. -/
def sigma4 (α x y : ℝ) : ℝ := 1 + x + y + α * x * y

theorem sigma1_apply (α β x y : ℝ) :
    sigma1 α β x y = β + α * x + β * y + α * β * x * y := by rfl
theorem sigma2_apply (β x y : ℝ) : sigma2 β x y = 1 + x + y + β * x * y := by rfl
theorem sigma3_apply (α β x y : ℝ) :
    sigma3 α β x y = α + α * x + β * y + α * β * x * y := by rfl
theorem sigma4_apply (α x y : ℝ) : sigma4 α x y = 1 + x + y + α * x * y := by rfl

theorem sigma1_pos {α β x y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) (hy : 0 < y) :
    0 < sigma1 α β x y := by unfold sigma1; positivity

theorem sigma2_pos {β x y : ℝ} (hβ : 0 ≤ β) (hx : 0 < x) (hy : 0 < y) :
    0 < sigma2 β x y := by unfold sigma2; positivity

theorem sigma3_pos {α β x y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) (hy : 0 < y) :
    0 < sigma3 α β x y := by unfold sigma3; positivity

theorem sigma4_pos {α x y : ℝ} (hα : 0 ≤ α) (hx : 0 < x) (hy : 0 < y) :
    0 < sigma4 α x y := by unfold sigma4; positivity

theorem sigma_id1 (α β x y : ℝ) :
    y * sigma1 α β x y + sigma2 β x y = sigma4 α x y * (1 + β * y) := by
  unfold sigma1 sigma2 sigma4; ring

theorem sigma_id2 (α β x y : ℝ) :
    y * sigma1 α β x y + α * sigma2 β x y = sigma3 α β x y * (1 + y) := by
  unfold sigma1 sigma2 sigma3; ring

theorem sigma_id3 (α β x y : ℝ) :
    x * sigma3 α β x y + sigma4 α x y = sigma2 β x y * (1 + α * x) := by
  unfold sigma2 sigma3 sigma4; ring

theorem sigma_id4 (α β x y : ℝ) :
    x * sigma3 α β x y + β * sigma4 α x y = sigma1 α β x y * (1 + x) := by
  unfold sigma1 sigma3 sigma4; ring

/-! ### The four subtraction-free `[2:2]` quadrirational Yang-Baxter maps -/

/-- The subtraction-free quadrirational Yang-Baxter map `H_I^{+,\alpha,\beta}`. -/
def HIPlus (α β : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.2 / α) * (sigma1 α β z.1 z.2 / sigma2 β z.1 z.2),
    (z.1 / β) * (sigma3 α β z.1 z.2 / sigma4 α z.1 z.2))

theorem HIPlus_def (α β : ℝ) (z : ℝ × ℝ) :
    HIPlus α β z =
      ((z.2 / α) * (sigma1 α β z.1 z.2 / sigma2 β z.1 z.2),
        (z.1 / β) * (sigma3 α β z.1 z.2 / sigma4 α z.1 z.2)) := by rfl

@[simp]
theorem HIPlus_apply (α β x y : ℝ) :
    HIPlus α β (x, y) =
      ((y / α) * (sigma1 α β x y / sigma2 β x y),
        (x / β) * (sigma3 α β x y / sigma4 α x y)) := by rfl

/-- The subtraction-free quadrirational Yang-Baxter map `H_{II}^{+,\alpha,\beta}`. -/
def HIIPlus (α β : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.2 / α) * ((β + α * z.1 + β * z.2) / (1 + z.1 + z.2)),
    (z.1 / β) * ((α + α * z.1 + β * z.2) / (1 + z.1 + z.2)))

theorem HIIPlus_def (α β : ℝ) (z : ℝ × ℝ) :
    HIIPlus α β z =
      ((z.2 / α) * ((β + α * z.1 + β * z.2) / (1 + z.1 + z.2)),
        (z.1 / β) * ((α + α * z.1 + β * z.2) / (1 + z.1 + z.2))) := by rfl

@[simp]
theorem HIIPlus_apply (α β x y : ℝ) :
    HIIPlus α β (x, y) =
      ((y / α) * ((β + α * x + β * y) / (1 + x + y)),
        (x / β) * ((α + α * x + β * y) / (1 + x + y))) := by rfl

/-- The subtraction-free quadrirational Yang-Baxter map `H_{III,A}^{\alpha,\beta}`. -/
def HIIIA (α β : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.2 / α) * ((α * z.1 + β * z.2) / (z.1 + z.2)),
    (z.1 / β) * ((α * z.1 + β * z.2) / (z.1 + z.2)))

theorem HIIIA_def (α β : ℝ) (z : ℝ × ℝ) :
    HIIIA α β z =
      ((z.2 / α) * ((α * z.1 + β * z.2) / (z.1 + z.2)),
        (z.1 / β) * ((α * z.1 + β * z.2) / (z.1 + z.2))) := by rfl

@[simp]
theorem HIIIA_apply (α β x y : ℝ) :
    HIIIA α β (x, y) =
      ((y / α) * ((α * x + β * y) / (x + y)),
        (x / β) * ((α * x + β * y) / (x + y))) := by rfl

/-- The discrete KdV Yang-Baxter map `F_{\mathrm{GIG}}^{\alpha,\beta} = H_{III,B}^{\alpha,\beta}`.
-/
def FGIG (α β : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 * (1 + β * z.1 * z.2) / (1 + α * z.1 * z.2),
    z.1 * (1 + α * z.1 * z.2) / (1 + β * z.1 * z.2))

theorem FGIG_def (α β : ℝ) (z : ℝ × ℝ) :
    FGIG α β z =
      (z.2 * (1 + β * z.1 * z.2) / (1 + α * z.1 * z.2),
        z.1 * (1 + α * z.1 * z.2) / (1 + β * z.1 * z.2)) := by rfl

@[simp]
theorem FGIG_apply (α β x y : ℝ) :
    FGIG α β (x, y) =
      (y * (1 + β * x * y) / (1 + α * x * y),
        x * (1 + α * x * y) / (1 + β * x * y)) := by rfl

/-- Alias for `FGIG` matching the notation `H_{III,B}^{\alpha,\beta}`. -/
abbrev HIIIB := FGIG

theorem HIPlus_mapsTo_IoiProd {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MapsTo (HIPlus α β) (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_prod, mem_Ioi] at hx hy ⊢
  exact ⟨mul_pos (div_pos hy hα)
      (div_pos (sigma1_pos hα hβ hx hy) (sigma2_pos hβ.le hx hy)),
    mul_pos (div_pos hx hβ)
      (div_pos (sigma3_pos hα hβ hx hy) (sigma4_pos hα.le hx hy))⟩

theorem HIIPlus_mapsTo_IoiProd {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MapsTo (HIIPlus α β) (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_prod, mem_Ioi] at hx hy ⊢
  have hd : 0 < 1 + x + y := by linarith
  exact ⟨mul_pos (div_pos hy hα) (div_pos (by positivity) hd),
    mul_pos (div_pos hx hβ) (div_pos (by positivity) hd)⟩

theorem HIIIA_mapsTo_IoiProd {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MapsTo (HIIIA α β) (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_prod, mem_Ioi] at hx hy ⊢
  have hd : 0 < x + y := add_pos hx hy
  have hn : 0 < α * x + β * y := by positivity
  exact ⟨mul_pos (div_pos hy hα) (div_pos hn hd),
    mul_pos (div_pos hx hβ) (div_pos hn hd)⟩

theorem FGIG_mapsTo_IoiProd {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    MapsTo (FGIG α β) (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_prod, mem_Ioi] at hx hy ⊢
  have ha : 0 < 1 + α * x * y := by positivity
  have hb : 0 < 1 + β * x * y := by positivity
  exact ⟨div_pos (mul_pos hy hb) ha, div_pos (mul_pos hx ha) hb⟩

theorem HIPlus_involutive {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : HIPlus α β (HIPlus α β z) = z := by
  have huv := HIPlus_mapsTo_IoiProd hα hβ hz
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioi] at hz huv
  obtain ⟨hx, hy⟩ := hz
  have hs1 : sigma1 α β x y ≠ 0 := (sigma1_pos hα hβ hx hy).ne'
  have hs2 : sigma2 β x y ≠ 0 := (sigma2_pos hβ.le hx hy).ne'
  have hs3 : sigma3 α β x y ≠ 0 := (sigma3_pos hα hβ hx hy).ne'
  have hs4 : sigma4 α x y ≠ 0 := (sigma4_pos hα.le hx hy).ne'
  have hs2u : sigma2 β (HIPlus α β (x, y)).1 (HIPlus α β (x, y)).2 ≠ 0 :=
    (sigma2_pos hβ.le huv.1 huv.2).ne'
  have hs4u : sigma4 α (HIPlus α β (x, y)).1 (HIPlus α β (x, y)).2 ≠ 0 :=
    (sigma4_pos hα.le huv.1 huv.2).ne'
  have ha : α ≠ 0 := hα.ne'
  have hb : β ≠ 0 := hβ.ne'
  simp only [HIPlus_apply] at hs2u hs4u ⊢
  apply Prod.ext
  · unfold sigma1 sigma2 sigma3 sigma4 at hs2u ⊢
    field_simp
    ring
  · unfold sigma1 sigma2 sigma3 sigma4 at hs4u ⊢
    field_simp
    ring

theorem HIIPlus_involutive {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : HIIPlus α β (HIIPlus α β z) = z := by
  have huv := HIIPlus_mapsTo_IoiProd hα hβ hz
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioi, HIIPlus_apply] at hz huv
  obtain ⟨hx, hy⟩ := hz
  have hd : 1 + x + y ≠ 0 := by linarith
  have h1 : β + α * x + β * y ≠ 0 := by positivity
  have h2 : α + α * x + β * y ≠ 0 := by positivity
  have hd2 : 1 + (y / α) * ((β + α * x + β * y) / (1 + x + y)) +
      (x / β) * ((α + α * x + β * y) / (1 + x + y)) ≠ 0 := by linarith
  have ha : α ≠ 0 := hα.ne'
  have hb : β ≠ 0 := hβ.ne'
  simp only [HIIPlus_apply]
  apply Prod.ext <;>
  · field_simp
    ring

theorem HIIIA_involutive {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : HIIIA α β (HIIIA α β z) = z := by
  have huv := HIIIA_mapsTo_IoiProd hα hβ hz
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioi, HIIIA_apply] at hz huv
  obtain ⟨hx, hy⟩ := hz
  have hd : x + y ≠ 0 := (add_pos hx hy).ne'
  have hn : α * x + β * y ≠ 0 := by positivity
  have hd2 : (y / α) * ((α * x + β * y) / (x + y)) +
      (x / β) * ((α * x + β * y) / (x + y)) ≠ 0 := (add_pos huv.1 huv.2).ne'
  have ha : α ≠ 0 := hα.ne'
  have hb : β ≠ 0 := hβ.ne'
  simp only [HIIIA_apply]
  apply Prod.ext <;>
  · field_simp
    ring

theorem FGIG_involutive {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : FGIG α β (FGIG α β z) = z := by
  have huv := FGIG_mapsTo_IoiProd hα hβ hz
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioi, FGIG_apply] at hz huv
  obtain ⟨hx, hy⟩ := hz
  have ha : 1 + α * x * y ≠ 0 := by positivity
  have hb : 1 + β * x * y ≠ 0 := by positivity
  set u := y * (1 + β * x * y) / (1 + α * x * y)
  set v := x * (1 + α * x * y) / (1 + β * x * y)
  have hprod : u * v = x * y := by
    simp only [u, v]
    field_simp
  have hauv : 1 + α * (u * v) ≠ 0 := by rw [hprod, ← mul_assoc]; exact ha
  have hbuv : 1 + β * (u * v) ≠ 0 := by rw [hprod, ← mul_assoc]; exact hb
  simp only [FGIG_apply]
  change (v * (1 + β * u * v) / (1 + α * u * v),
    u * (1 + α * u * v) / (1 + β * u * v)) = (x, y)
  rw [mul_assoc α u v, mul_assoc β u v, hprod]
  apply Prod.ext
  · simp only [v]; field_simp
  · simp only [u]; field_simp

@[fun_prop] theorem measurable_HIPlus (α β : ℝ) : Measurable (HIPlus α β) := by
  unfold HIPlus sigma1 sigma2 sigma3 sigma4; fun_prop
@[fun_prop] theorem measurable_HIIPlus (α β : ℝ) : Measurable (HIIPlus α β) := by
  unfold HIIPlus; fun_prop
@[fun_prop] theorem measurable_HIIIA (α β : ℝ) : Measurable (HIIIA α β) := by
  unfold HIIIA; fun_prop
@[fun_prop] theorem measurable_FGIG (α β : ℝ) : Measurable (FGIG α β) := by
  unfold FGIG; fun_prop

end

end Papers.arxiv_2212_00963
