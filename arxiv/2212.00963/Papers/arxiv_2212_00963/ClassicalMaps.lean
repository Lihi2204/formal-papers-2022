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

public import Papers.arxiv_2212_00963.Maps

/-!
# Classical, Zero-Temperature, and Normalized Independence Preserving Maps

This file defines the classical bijections with the independence preserving (IP) property from
the literature (`F_{\mathrm{N}}`, `F_{\mathrm{Ga}}`, `F_{\mathrm{Exp}}`, `F_{\mathrm{C}}`,
`F_{\mathrm{Be}}`, `F_{\mathrm{GIG-Ga}}`, `F_{\mathrm{K-Ga},A}`, `F_{\mathrm{Be}}^{\delta}`,
`F_{\mathrm{K-Ga},B}`), their zero-temperature tropical versions
(`F_{\mathrm{GIG,zero}}^{\alpha,\beta}`, `F_{\mathrm{Be,zero}}`,
`F_{\mathrm{GIG,zero}}^{0,\infty}`), and their positive-quadrant normalized representatives
(`F_{\mathrm{Be}}^{+,\delta}`, `F_{\mathrm{Be}}^+`, `F_{\mathrm{K-Ga},A}^+`,
`F_{\mathrm{K-Ga},B}^+`, `F_{\mathrm{Ga}}^+`, `F_{\mathrm{GIG}}^{+,\alpha,\beta}`,
`F_{\mathrm{GIG-Ga}}^+`), together with conjugations, domain preservation, involutivity/inverses,
and measurability.

## Source correspondence

* Sasada & Uozumi (`arXiv:2212.00963`, `Yang-Baxter_submit_ver2.tex`):
  * Historical IP maps (`F_{\mathrm{N}}`, `F_{\mathrm{Ga}}`, `F_{\mathrm{Exp}}`,
    `F_{\mathrm{C}}`, `F_{\mathrm{Be}}`, `F_{\mathrm{GIG-Ga}}`, `F_{\mathrm{K-Ga},A}`,
    `F_{\mathrm{Be}}^{\delta}`, `F_{\mathrm{K-Ga},B}`, `F_{\mathrm{GIG}}^{\alpha,\beta}`,
    and zero-temperature limits; `sec:IP`).
  * Normalized representatives on `\mathbb{R}_+^2` (`sec:IP`).

## Formalization Notes

* None in these map definitions or conjugations.
-/

public section

namespace Papers.arxiv_2212_00963

noncomputable section

open Set

/-- The Kac-Bernstein bijection `F_{\mathrm{N}}(x, y) = (x + y, x - y)` on `ℝ²`. -/
def FN (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + z.2, z.1 - z.2)

/-- The inverse of `F_{\mathrm{N}}` on `ℝ²`. -/
def FNInv (z : ℝ × ℝ) : ℝ × ℝ := ((z.1 + z.2) / 2, (z.1 - z.2) / 2)

/-- The Lukacs bijection `F_{\mathrm{Ga}}(x, y) = (x + y, x / y)` on `ℝ_+²`. -/
def FGa (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + z.2, z.1 / z.2)

/-- The inverse of `F_{\mathrm{Ga}}` on `ℝ_+²`. -/
def FGaInv (z : ℝ × ℝ) : ℝ × ℝ := (z.1 * z.2 / (1 + z.2), z.1 / (1 + z.2))

/-- The Ferguson bijection `F_{\mathrm{Exp}}(x, y) = (\min\{x, y\}, x - y)` on `ℝ²`. -/
def FExp (z : ℝ × ℝ) : ℝ × ℝ := (min z.1 z.2, z.1 - z.2)

/-- The inverse of `F_{\mathrm{Exp}}` on `ℝ²`. -/
def FExpInv (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + max z.2 0, z.1 - min z.2 0)

/-- The Arnold Cauchy-characterizing map `F_{\mathrm{C}}(x, y) = (y, (x+y)/(1-xy))`. -/
def FC (z : ℝ × ℝ) : ℝ × ℝ := (z.2, (z.1 + z.2) / (1 - z.1 * z.2))

/-- The inverse of `F_{\mathrm{C}}` on `{(u, v) | u * v ≠ -1}`. -/
def FCInv (z : ℝ × ℝ) : ℝ × ℝ := ((z.2 - z.1) / (1 + z.1 * z.2), z.1)

/-- The Wesolowski Beta bijection `F_{\mathrm{Be}}(x, y) = ((1 - y)/(1 - xy), 1 - xy)` on
`(0, 1)²`. -/
def FBe (z : ℝ × ℝ) : ℝ × ℝ := ((1 - z.2) / (1 - z.1 * z.2), 1 - z.1 * z.2)

/-- The Matsumoto-Yor involution `F_{\mathrm{GIG-Ga}}(x, y) = (1/(x+y), y/(x(x+y)))` on `ℝ_+²`. -/
def FGIGGa (z : ℝ × ℝ) : ℝ × ℝ := (1 / (z.1 + z.2), z.2 / (z.1 * (z.1 + z.2)))

/-- The Koudou-Vallois Kummer-Gamma map `F_{\mathrm{K-Ga},A}` on `ℝ_+² → ℝ_+ × (0, 1)`. -/
def FKGaA (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + z.2, (1 + 1 / (z.1 + z.2)) / (1 + 1 / z.1))

/-- The Koudou-Vallois Beta involution `F_{\mathrm{Be}}^\delta` on `(0, 1)²`. -/
def FBeDelta (δ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - z.1 * z.2) / (1 + (δ - 1) * z.1 * z.2),
    ((1 - z.1) / (1 + (δ - 1) * z.1)) * ((1 + (δ - 1) * z.1 * z.2) / (1 - z.1 * z.2)))

/-- The Hamza-Vallois Kummer-Gamma involution `F_{\mathrm{K-Ga},B}` on `ℝ_+²`. -/
def FKGaB (z : ℝ × ℝ) : ℝ × ℝ := (z.2 / (1 + z.1), z.1 * (1 + z.1 + z.2) / (1 + z.1))

/-- Normalized representative `F_{\mathrm{Be}}^{+,\delta}` on `ℝ_+²`. -/
def FBeDeltaPlus (δ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1 + z.1 + z.2) / (δ * z.1 * z.2),
    (1 + z.1 + z.2 + δ * z.1 * z.2) / (z.1 * (δ + δ * z.1)))

/-- Normalized representative `F_{\mathrm{Be}}^+ = F_{\mathrm{Be}}^{+,1}` on `ℝ_+²`. -/
def FBePlus (z : ℝ × ℝ) : ℝ × ℝ := ((1 + z.1 + z.2) / (z.1 * z.2), (1 + z.2) / z.1)

/-- Normalized representative `F_{\mathrm{K-Ga},A}^+` on `ℝ_+²`. -/
def FKGaAPlus (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + z.2, z.1 * (z.1 + z.2 + 1) / z.2)

/-- The inverse of `F_{\mathrm{K-Ga},A}^+` on `ℝ_+²`. -/
def FKGaAPlusInv (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * z.2 / (1 + z.1 + z.2), z.1 * (1 + z.1) / (1 + z.1 + z.2))

/-- Normalized representative `F_{\mathrm{Ga}}^+ = F_{\mathrm{Ga}}` on `ℝ_+²`. -/
abbrev FGaPlus := FGa

/-- Normalized representative `F_{\mathrm{K-Ga},B}^+ = F_{\mathrm{K-Ga},B}` on `ℝ_+²`. -/
abbrev FKGaBPlus := FKGaB

/-- Normalized representative `F_{\mathrm{GIG}}^{+,\alpha,\beta} = F_{\mathrm{GIG}}^{\alpha,\beta}`
on `ℝ_+²`. -/
abbrev FGIGPlus := FGIG

/-- Normalized representative `F_{\mathrm{GIG-Ga}}^+ = F_{\mathrm{GIG}}^{+,1,0}` on `ℝ_+²`. -/
def FGIGGaPlus (z : ℝ × ℝ) : ℝ × ℝ := (z.2 / (1 + z.1 * z.2), z.1 * (1 + z.1 * z.2))

/-- Zero-temperature map `F_{\mathrm{GIG,zero}}^{\alpha,\beta}` on `ℝ²`. -/
def FGIGZero (α β : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + min z.2 (α - z.1) - min z.1 (β - z.2),
    z.2 - min z.2 (α - z.1) + min z.1 (β - z.2))

/-- Zero-temperature map `F_{\mathrm{Be,zero}}` on `ℝ²`. -/
def FBeZero (z : ℝ × ℝ) : ℝ × ℝ := (min z.1 0 - z.2, min (min z.1 z.2) 0 - z.1 - z.2)

/-- Zero-temperature map `F_{\mathrm{GIG,zero}}^{0,\infty}` on `ℝ²`. -/
def FGIGZero0Inf (z : ℝ × ℝ) : ℝ × ℝ := (min z.2 (-z.1), z.2 + z.1 - min z.2 (-z.1))

@[simp] theorem FN_apply (x y : ℝ) : FN (x, y) = (x + y, x - y) := by rfl
@[simp] theorem FNInv_apply (x y : ℝ) :
    FNInv (x, y) = ((x + y) / 2, (x - y) / 2) := by rfl
@[simp] theorem FGa_apply (x y : ℝ) : FGa (x, y) = (x + y, x / y) := by rfl
@[simp] theorem FGaInv_apply (x y : ℝ) :
    FGaInv (x, y) = (x * y / (1 + y), x / (1 + y)) := by rfl
@[simp] theorem FExp_apply (x y : ℝ) : FExp (x, y) = (min x y, x - y) := by rfl
@[simp] theorem FExpInv_apply (x y : ℝ) :
    FExpInv (x, y) = (x + max y 0, x - min y 0) := by rfl
@[simp] theorem FC_apply (x y : ℝ) : FC (x, y) = (y, (x + y) / (1 - x * y)) := by rfl
@[simp] theorem FCInv_apply (x y : ℝ) : FCInv (x, y) = ((y - x) / (1 + x * y), x) := by rfl
@[simp] theorem FBe_apply (x y : ℝ) : FBe (x, y) = ((1 - y) / (1 - x * y), 1 - x * y) := by rfl
@[simp] theorem FGIGGa_apply (x y : ℝ) :
    FGIGGa (x, y) = (1 / (x + y), y / (x * (x + y))) := by rfl
@[simp] theorem FKGaA_apply (x y : ℝ) :
    FKGaA (x, y) = (x + y, (1 + 1 / (x + y)) / (1 + 1 / x)) := by rfl
@[simp] theorem FBeDelta_apply (δ x y : ℝ) :
    FBeDelta δ (x, y) =
      ((1 - x * y) / (1 + (δ - 1) * x * y),
        ((1 - x) / (1 + (δ - 1) * x)) * ((1 + (δ - 1) * x * y) / (1 - x * y))) := by rfl
@[simp] theorem FKGaB_apply (x y : ℝ) :
    FKGaB (x, y) = (y / (1 + x), x * (1 + x + y) / (1 + x)) := by rfl
@[simp] theorem FBeDeltaPlus_apply (δ x y : ℝ) :
    FBeDeltaPlus δ (x, y) =
      ((1 + x + y) / (δ * x * y), (1 + x + y + δ * x * y) / (x * (δ + δ * x))) := by rfl
@[simp] theorem FBePlus_apply (x y : ℝ) :
    FBePlus (x, y) = ((1 + x + y) / (x * y), (1 + y) / x) := by rfl
@[simp] theorem FKGaAPlus_apply (x y : ℝ) :
    FKGaAPlus (x, y) = (x + y, x * (x + y + 1) / y) := by rfl
@[simp] theorem FKGaAPlusInv_apply (x y : ℝ) :
    FKGaAPlusInv (x, y) = (x * y / (1 + x + y), x * (1 + x) / (1 + x + y)) := by rfl
@[simp] theorem FGIGGaPlus_apply (x y : ℝ) :
    FGIGGaPlus (x, y) = (y / (1 + x * y), x * (1 + x * y)) := by rfl
@[simp] theorem FGIGZero_apply (α β x y : ℝ) :
    FGIGZero α β (x, y) =
      (x + min y (α - x) - min x (β - y), y - min y (α - x) + min x (β - y)) := by rfl
@[simp] theorem FBeZero_apply (x y : ℝ) :
    FBeZero (x, y) = (min x 0 - y, min (min x y) 0 - x - y) := by rfl
@[simp] theorem FGIGZero0Inf_apply (x y : ℝ) :
    FGIGZero0Inf (x, y) = (min y (-x), y + x - min y (-x)) := by rfl

theorem FBePlus_eq_FBeDeltaPlus_one {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    FBePlus z = FBeDeltaPlus 1 z := by
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioi] at hz
  have hx : x ≠ 0 := hz.1.ne'
  have hx1 : 1 + x ≠ 0 := by linarith
  simp only [FBePlus_apply, FBeDeltaPlus_apply]
  apply Prod.ext
  · field_simp
  · field_simp; ring

theorem FGIGGaPlus_eq_FGIG_one_zero (z : ℝ × ℝ) :
    FGIGGaPlus z = FGIG 1 0 z := by
  rcases z with ⟨x, y⟩
  simp

theorem FBe_eq_swap_FBeDelta_one_swap {z : ℝ × ℝ} (hz : z ∈ Ioo 0 1 ×ˢ Ioo 0 1) :
    FBe z = swapMap (FBeDelta 1 (swapMap z)) := by
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioo] at hz
  have hxy : 1 - x * y ≠ 0 := sub_ne_zero.mpr (by nlinarith)
  have hyx : 1 - y * x ≠ 0 := by rw [mul_comm]; exact hxy
  simp only [FBe_apply, swapMap_apply, FBeDelta_apply]
  apply Prod.ext
  · field_simp; ring
  · field_simp; ring

theorem FGIGGa_eq_conj_FGIG {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    FGIGGa z = Prod.map id invMap (FGIG 1 0 (Prod.map id invMap z)) := by
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioi] at hz
  obtain ⟨hx, hy⟩ := hz
  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := hy.ne'
  have hxy : x + y ≠ 0 := (add_pos hx hy).ne'
  have hyx : y + x ≠ 0 := by linarith
  have hden : 1 + 1 * x * y⁻¹ ≠ 0 := (by positivity : 0 < 1 + 1 * x * y⁻¹).ne'
  simp only [FGIGGa_apply, Prod.map_apply, id_eq, invMap_apply, FGIG_apply]
  apply Prod.ext <;> (field_simp; ring)

theorem FBeDeltaPlus_conj_FBeDelta {δ : ℝ} (hδ : 0 < δ) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    FBeDeltaPlus δ z =
      Prod.map oddsMap oddsMap (FBeDelta δ (Prod.map oddsInvMap oddsInvMap z)) := by
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioi] at hz
  obtain ⟨hx, hy⟩ := hz
  have hx1 : 1 + x ≠ 0 := by linarith
  have hy1 : 1 + y ≠ 0 := by linarith
  have hxy : 1 + x + y ≠ 0 := by linarith
  have hdx : δ + δ * x ≠ 0 := by positivity
  have h1xy : 1 + x + y + δ * x * y ≠ 0 := by positivity
  have h1dx : 1 + δ * x ≠ 0 := by positivity
  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := hy.ne'
  have hδ0 : δ ≠ 0 := hδ.ne'
  have h1m : 1 - (x / (1 + x)) * (y / (1 + y)) = (1 + x + y) / ((1 + x) * (1 + y)) := by
    field_simp; ring
  have h2m : 1 + (δ - 1) * (x / (1 + x)) * (y / (1 + y)) =
      (1 + x + y + δ * x * y) / ((1 + x) * (1 + y)) := by
    field_simp; ring
  have h3m : 1 + (δ - 1) * (x / (1 + x)) = (1 + δ * x) / (1 + x) := by
    field_simp; ring
  have h4m : 1 - x / (1 + x) = 1 / (1 + x) := by field_simp; ring
  simp only [FBeDeltaPlus_apply, Prod.map_apply, oddsInvMap_apply, FBeDelta_apply,
    oddsMap_apply]
  rw [h1m, h2m, h3m, h4m]
  have hf : ((1 + x + y) / ((1 + x) * (1 + y))) /
      ((1 + x + y + δ * x * y) / ((1 + x) * (1 + y))) =
      (1 + x + y) / (1 + x + y + δ * x * y) := by field_simp
  have hs : (1 / (1 + x) / ((1 + δ * x) / (1 + x))) *
      (((1 + x + y + δ * x * y) / ((1 + x) * (1 + y))) /
        ((1 + x + y) / ((1 + x) * (1 + y)))) =
      (1 + x + y + δ * x * y) / ((1 + δ * x) * (1 + x + y)) := by field_simp
  rw [hf, hs]
  have hfden : 1 - (1 + x + y) / (1 + x + y + δ * x * y) ≠ 0 := by
    have : 1 - (1 + x + y) / (1 + x + y + δ * x * y) =
        (δ * x * y) / (1 + x + y + δ * x * y) := by field_simp; ring
    rw [this]; positivity
  have hsden : 1 - (1 + x + y + δ * x * y) / ((1 + δ * x) * (1 + x + y)) ≠ 0 := by
    have : 1 - (1 + x + y + δ * x * y) / ((1 + δ * x) * (1 + x + y)) =
        (x * (δ + δ * x)) / ((1 + δ * x) * (1 + x + y)) := by field_simp; ring
    rw [this]; positivity
  apply Prod.ext
  · field_simp; ring
  · field_simp
    rw [show (1 + x + y) * (1 + x * δ) - (1 + x + y + x * y * δ) = x * (1 + x) * δ by ring]
    exact (div_self (by positivity)).symm

theorem FKGaAPlus_conj_FKGaA {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    FKGaAPlus z = Prod.map id oddsMap (FKGaA z) := by
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioi] at hz
  obtain ⟨hx, hy⟩ := hz
  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := hy.ne'
  have hxy : x + y ≠ 0 := (add_pos hx hy).ne'
  have hx1 : x + 1 ≠ 0 := by linarith
  have hfrac : (1 + 1 / (x + y)) / (1 + 1 / x) =
      (x * (x + y + 1)) / ((x + y) * (x + 1)) := by field_simp
  simp only [FKGaAPlus_apply, Prod.map_apply, id_eq, FKGaA_apply, oddsMap_apply]
  rw [hfrac]
  have hden : 1 - (x * (x + y + 1)) / ((x + y) * (x + 1)) ≠ 0 := by
    have : 1 - (x * (x + y + 1)) / ((x + y) * (x + 1)) =
        y / ((x + y) * (x + 1)) := by field_simp; ring
    rw [this]; positivity
  apply Prod.ext
  · rfl
  · field_simp
    rw [show (x + y) * (x + 1) - x * (x + y + 1) = y by ring]
    exact (div_self hy0).symm

/-! ### Domain preservation, inverses, and measurability of classical maps -/

theorem FNInv_FN (z : ℝ × ℝ) : FNInv (FN z) = z := by
  rcases z with ⟨x, y⟩
  simp only [FNInv_apply, FN_apply]
  apply Prod.ext <;> ring

theorem FN_FNInv (z : ℝ × ℝ) : FN (FNInv z) = z := by
  rcases z with ⟨x, y⟩
  simp only [FN_apply, FNInv_apply]
  apply Prod.ext <;> ring

theorem FGa_mapsTo_IoiProd : MapsTo FGa (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_prod, mem_Ioi] at hx hy ⊢
  exact ⟨add_pos hx hy, div_pos hx hy⟩

theorem FGaInv_mapsTo_IoiProd : MapsTo FGaInv (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_prod, mem_Ioi] at hx hy ⊢
  have h1 : 0 < 1 + y := by linarith
  exact ⟨div_pos (mul_pos hx hy) h1, div_pos hx h1⟩

theorem FGaInv_FGa {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : FGaInv (FGa z) = z := by
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioi] at hz
  obtain ⟨hx, hy⟩ := hz
  have hy0 : y ≠ 0 := hy.ne'
  have hxy : x + y ≠ 0 := (add_pos hx hy).ne'
  have hyx : y + x ≠ 0 := by linarith
  have h1 : 1 + x / y ≠ 0 := (by positivity : 0 < 1 + x / y).ne'
  simp only [FGaInv_apply, FGa_apply]
  apply Prod.ext <;> (field_simp; ring)

theorem FGa_FGaInv {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : FGa (FGaInv z) = z := by
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioi] at hz
  have hx : x ≠ 0 := hz.1.ne'
  have h1 : 1 + y ≠ 0 := by linarith
  simp only [FGa_apply, FGaInv_apply]
  apply Prod.ext
  · field_simp; ring
  · field_simp

theorem FExpInv_FExp (z : ℝ × ℝ) : FExpInv (FExp z) = z := by
  rcases z with ⟨x, y⟩
  simp only [FExpInv_apply, FExp_apply]
  rcases le_total x y with h | h <;> simp [h]

theorem FExp_FExpInv (z : ℝ × ℝ) : FExp (FExpInv z) = z := by
  rcases z with ⟨x, y⟩
  simp only [FExp_apply, FExpInv_apply]
  rcases le_total 0 y with h | h <;> simp [h]

theorem FBeDeltaPlus_mapsTo_IoiProd {δ : ℝ} (hδ : 0 < δ) :
    MapsTo (FBeDeltaPlus δ) (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_prod, mem_Ioi] at hx hy ⊢
  exact ⟨div_pos (by linarith) (by positivity),
    div_pos (by positivity) (by positivity)⟩

theorem FBeDeltaPlus_involutive {δ : ℝ} (hδ : 0 < δ) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : FBeDeltaPlus δ (FBeDeltaPlus δ z) = z := by
  have huv := FBeDeltaPlus_mapsTo_IoiProd hδ hz
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioi, FBeDeltaPlus_apply] at hz huv
  obtain ⟨hx, hy⟩ := hz
  have h1 : 1 + x + y ≠ 0 := by linarith
  have h2 : 1 + x + y + δ * x * y ≠ 0 := by positivity
  have h3 : δ + δ * x ≠ 0 := by positivity
  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := hy.ne'
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hden2 : δ + δ * ((1 + x + y) / (δ * x * y)) ≠ 0 := by positivity
  have hu0 : (1 + x + y) / (δ * x * y) ≠ 0 := huv.1.ne'
  have hv0 : (1 + x + y + δ * x * y) / (x * (δ + δ * x)) ≠ 0 := huv.2.ne'
  simp only [FBeDeltaPlus_apply]
  apply Prod.ext <;> (field_simp; ring)

theorem FBePlus_mapsTo_IoiProd : MapsTo FBePlus (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_prod, mem_Ioi] at hx hy ⊢
  exact ⟨div_pos (by linarith) (mul_pos hx hy), div_pos (by linarith) hx⟩

theorem FKGaAPlus_mapsTo_IoiProd : MapsTo FKGaAPlus (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_prod, mem_Ioi] at hx hy ⊢
  exact ⟨add_pos hx hy, div_pos (mul_pos hx (by linarith)) hy⟩

theorem FKGaAPlusInv_mapsTo_IoiProd : MapsTo FKGaAPlusInv (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_prod, mem_Ioi] at hx hy ⊢
  have hd : 0 < 1 + x + y := by linarith
  exact ⟨div_pos (mul_pos hx hy) hd, div_pos (mul_pos hx (by linarith)) hd⟩

theorem FKGaAPlusInv_FKGaAPlus {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    FKGaAPlusInv (FKGaAPlus z) = z := by
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioi] at hz
  obtain ⟨hx, hy⟩ := hz
  have hy0 : y ≠ 0 := hy.ne'
  have hden : 1 + (x + y) + x * (x + y + 1) / y =
      ((x + y + 1) * (x + y)) / y := by field_simp; ring
  have hxy : x + y ≠ 0 := (add_pos hx hy).ne'
  have hxy1 : x + y + 1 ≠ 0 := by linarith
  simp only [FKGaAPlusInv_apply, FKGaAPlus_apply]
  rw [hden]
  apply Prod.ext
  · field_simp
  · field_simp; ring

theorem FKGaAPlus_FKGaAPlusInv {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    FKGaAPlus (FKGaAPlusInv z) = z := by
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioi] at hz
  obtain ⟨hx, hy⟩ := hz
  have hx0 : x ≠ 0 := hx.ne'
  have hx1 : 1 + x ≠ 0 := by linarith
  have hd : 1 + x + y ≠ 0 := by linarith
  simp only [FKGaAPlus_apply, FKGaAPlusInv_apply]
  apply Prod.ext
  · field_simp; ring
  · field_simp; ring

theorem FKGaB_mapsTo_IoiProd : MapsTo FKGaB (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_prod, mem_Ioi] at hx hy ⊢
  have h1 : 0 < 1 + x := by linarith
  exact ⟨div_pos hy h1, div_pos (mul_pos hx (by linarith)) h1⟩

theorem FKGaB_involutive {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    FKGaB (FKGaB z) = z := by
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioi] at hz
  have h1 : 1 + x ≠ 0 := by linarith
  have h2 : 1 + y / (1 + x) = (1 + x + y) / (1 + x) := by field_simp
  have hxy : 1 + x + y ≠ 0 := by linarith
  simp only [FKGaB_apply]
  rw [h2]
  apply Prod.ext
  · field_simp
  · field_simp

theorem FBe_mapsTo_IooProd : MapsTo FBe (Ioo 0 1 ×ˢ Ioo 0 1) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_prod, mem_Ioo, FBe_apply] at hx hy ⊢
  have hxy : x * y < y := by nlinarith
  have hden : 0 < 1 - x * y := by linarith
  exact ⟨⟨div_pos (sub_pos.mpr hy.2) hden, (div_lt_one hden).mpr (by linarith)⟩,
    ⟨hden, by nlinarith⟩⟩

theorem FBeDelta_mapsTo_IooProd {δ : ℝ} (hδ : 0 < δ) :
    MapsTo (FBeDelta δ) (Ioo 0 1 ×ˢ Ioo 0 1) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_prod, mem_Ioo, FBeDelta_apply] at hx hy ⊢
  have hxy1 : 0 < 1 - x * y := by nlinarith
  have hd1 : 0 < 1 + (δ - 1) * x * y := by nlinarith [mul_pos (mul_pos hδ hx.1) hy.1]
  have hd2 : 0 < 1 + (δ - 1) * x := by nlinarith [mul_pos hδ hx.1]
  refine ⟨⟨div_pos hxy1 hd1, (div_lt_one hd1).mpr (by nlinarith [mul_pos (mul_pos hδ hx.1) hy.1])⟩,
    ⟨mul_pos (div_pos (sub_pos.mpr hx.2) hd2) (div_pos hd1 hxy1), ?_⟩⟩
  rw [div_mul_div_comm, div_lt_one (mul_pos hd2 hxy1)]
  nlinarith [mul_pos hδ (mul_pos hx.1 (sub_pos.mpr hy.2))]

theorem FBeDelta_involutive {δ : ℝ} (hδ : 0 < δ) {z : ℝ × ℝ}
    (hz : z ∈ Ioo 0 1 ×ˢ Ioo 0 1) : FBeDelta δ (FBeDelta δ z) = z := by
  set w : ℝ × ℝ := (oddsMap z.1, oddsMap z.2)
  have hw : w ∈ Ioi 0 ×ˢ Ioi 0 :=
    ⟨oddsMap_mapsTo_Ioi hz.1, oddsMap_mapsTo_Ioi hz.2⟩
  have hzw : Prod.map oddsInvMap oddsInvMap w = z :=
    Prod.ext (oddsInvMap_oddsMap hz.1) (oddsInvMap_oddsMap hz.2)
  have hconj1 : FBeDeltaPlus δ w = Prod.map oddsMap oddsMap (FBeDelta δ z) := by
    rw [FBeDeltaPlus_conj_FBeDelta hδ hw, hzw]
  have hz' := FBeDelta_mapsTo_IooProd hδ hz
  have h1 : Prod.map oddsInvMap oddsInvMap (FBeDeltaPlus δ w) = FBeDelta δ z := by
    rw [hconj1]
    exact Prod.ext (oddsInvMap_oddsMap hz'.1) (oddsInvMap_oddsMap hz'.2)
  have hw' := FBeDeltaPlus_mapsTo_IoiProd hδ hw
  have hconj2 : FBeDeltaPlus δ (FBeDeltaPlus δ w) =
      Prod.map oddsMap oddsMap (FBeDelta δ (FBeDelta δ z)) := by
    rw [FBeDeltaPlus_conj_FBeDelta hδ hw', h1]
  rw [FBeDeltaPlus_involutive hδ hw] at hconj2
  have hz'' := FBeDelta_mapsTo_IooProd hδ hz'
  calc FBeDelta δ (FBeDelta δ z)
      = Prod.map oddsInvMap oddsInvMap (Prod.map oddsMap oddsMap (FBeDelta δ (FBeDelta δ z))) :=
          (Prod.ext (oddsInvMap_oddsMap hz''.1) (oddsInvMap_oddsMap hz''.2)).symm
    _ = Prod.map oddsInvMap oddsInvMap w := by rw [← hconj2]
    _ = z := hzw

theorem FGIGGa_mapsTo_IoiProd : MapsTo FGIGGa (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_prod, mem_Ioi] at hx hy ⊢
  exact ⟨one_div_pos.mpr (add_pos hx hy), div_pos hy (mul_pos hx (add_pos hx hy))⟩

theorem FGIGGa_involutive {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : FGIGGa (FGIGGa z) = z := by
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioi] at hz
  have hx : x ≠ 0 := hz.1.ne'
  have hxy : x + y ≠ 0 := (add_pos hz.1 hz.2).ne'
  have hd : 1 / (x + y) + y / (x * (x + y)) = 1 / x := by field_simp
  simp only [FGIGGa_apply]
  rw [hd]
  apply Prod.ext
  · field_simp
  · field_simp

theorem FKGaA_mapsTo_Ioi_Ioo : MapsTo FKGaA (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioo 0 1) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_prod, mem_Ioi, mem_Ioo] at hx hy ⊢
  have hxy : 0 < x + y := add_pos hx hy
  have h1x : 0 < 1 + 1 / x := by positivity
  have h1xy : 0 < 1 + 1 / (x + y) := by positivity
  have hlt : 1 + 1 / (x + y) < 1 + 1 / x := by gcongr; linarith
  exact ⟨hxy, ⟨div_pos h1xy h1x, (div_lt_one h1x).mpr hlt⟩⟩

theorem FCInv_FC {z : ℝ × ℝ} (hz : z.1 * z.2 ≠ 1) : FCInv (FC z) = z := by
  rcases z with ⟨x, y⟩
  have h1 : 1 - x * y ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h1' : 1 - y * x ≠ 0 := by rw [mul_comm]; exact h1
  have h2 : 1 + y * ((x + y) / (1 - x * y)) = (1 + y ^ 2) / (1 - x * y) := by
    field_simp; ring
  have hy2 : 1 + y ^ 2 ≠ 0 := by positivity
  simp only [FCInv_apply, FC_apply]
  rw [h2]
  apply Prod.ext
  · field_simp; ring
  · field_simp

theorem FC_FCInv {z : ℝ × ℝ} (hz : z.1 * z.2 ≠ -1) : FC (FCInv z) = z := by
  rcases z with ⟨u, v⟩
  have h1 : 1 + u * v ≠ 0 := fun h ↦ hz (by linarith)
  have h1' : 1 + v * u ≠ 0 := by rw [mul_comm]; exact h1
  have h2 : 1 - ((v - u) / (1 + u * v)) * u = (1 + u ^ 2) / (1 + u * v) := by
    field_simp; ring
  have hu2 : 1 + u ^ 2 ≠ 0 := by positivity
  simp only [FC_apply, FCInv_apply]
  rw [h2]
  apply Prod.ext
  · field_simp
  · field_simp; ring

@[fun_prop] theorem measurable_FN : Measurable FN := by unfold FN; fun_prop
@[fun_prop] theorem measurable_FNInv : Measurable FNInv := by unfold FNInv; fun_prop
@[fun_prop] theorem measurable_FGa : Measurable FGa := by unfold FGa; fun_prop
@[fun_prop] theorem measurable_FGaInv : Measurable FGaInv := by unfold FGaInv; fun_prop
@[fun_prop] theorem measurable_FExp : Measurable FExp := by unfold FExp; fun_prop
@[fun_prop] theorem measurable_FExpInv : Measurable FExpInv := by unfold FExpInv; fun_prop
@[fun_prop] theorem measurable_FC : Measurable FC := by unfold FC; fun_prop
@[fun_prop] theorem measurable_FCInv : Measurable FCInv := by unfold FCInv; fun_prop
@[fun_prop] theorem measurable_FBe : Measurable FBe := by unfold FBe; fun_prop
@[fun_prop] theorem measurable_FGIGGa : Measurable FGIGGa := by unfold FGIGGa; fun_prop
@[fun_prop] theorem measurable_FKGaA : Measurable FKGaA := by unfold FKGaA; fun_prop
@[fun_prop] theorem measurable_FBeDelta (δ : ℝ) : Measurable (FBeDelta δ) := by
  unfold FBeDelta; fun_prop
@[fun_prop] theorem measurable_FKGaB : Measurable FKGaB := by unfold FKGaB; fun_prop
@[fun_prop] theorem measurable_FBeDeltaPlus (δ : ℝ) : Measurable (FBeDeltaPlus δ) := by
  unfold FBeDeltaPlus; fun_prop
@[fun_prop] theorem measurable_FBePlus : Measurable FBePlus := by unfold FBePlus; fun_prop
@[fun_prop] theorem measurable_FKGaAPlus : Measurable FKGaAPlus := by unfold FKGaAPlus; fun_prop
@[fun_prop] theorem measurable_FKGaAPlusInv : Measurable FKGaAPlusInv := by
  unfold FKGaAPlusInv; fun_prop
@[fun_prop] theorem measurable_FGIGGaPlus : Measurable FGIGGaPlus := by
  unfold FGIGGaPlus; fun_prop
@[fun_prop] theorem measurable_FGIGZero (α β : ℝ) : Measurable (FGIGZero α β) := by
  unfold FGIGZero; fun_prop
@[fun_prop] theorem measurable_FBeZero : Measurable FBeZero := by unfold FBeZero; fun_prop
@[fun_prop] theorem measurable_FGIGZero0Inf : Measurable FGIGZero0Inf := by
  unfold FGIGZero0Inf; fun_prop

end

end Papers.arxiv_2212_00963
