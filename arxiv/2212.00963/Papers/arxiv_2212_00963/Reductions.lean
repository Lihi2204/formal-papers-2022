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
public import Papers.arxiv_2212_00963.ClassicalMaps
public import Papers.arxiv_2212_00963.Distributions
public import Papers.arxiv_2212_00963.DistributionsLimits
public import Papers.arxiv_2212_00963.IndependencePreserving
public import Papers.arxiv_2212_00963.MainTheorems

import Papers.arxiv_2212_00963.YangBaxter
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Reductions of Classical Independence Preserving Maps (`thm:relation` and `cor:ip`)

Formalizes Section 5 of Sasada & Uozumi (`arXiv:2212.00963`, `Yang-Baxter_submit_ver2.tex`):

1. **Interpolating families and `thm:relation (i)–(vi)`**: definitions, `MapsTo` on `(0, ∞)²`,
   inverses/involutivity, measurability, algebraic equalities, and removable-singularity / scaling
   limits linking `H_I^+`, `H_{II}^+`, and `H_{III,A}` to `F_{\mathrm{Be}}^{+,\delta}`,
   `F_{\mathrm{K-Ga},A}^+`, `F_{\mathrm{K-Ga},B}^+`, `F_{\mathrm{Ga}}^+`, and
   `F_{\mathrm{GIG}}^{+,\alpha,\beta}`.
2. **IP-equivalence diagram (`sec:intro` & `df:IPeq`)**: explicit `IntervalBijection` carriers
   and `IPEquiv` transfers from `H_I^+`, `H_{II}^+`, and `H_{III,A}`.
3. **Detailed balance and `IndepFun` reductions (`cor:ip (i)–(v)`)**: pushforward and `IndepFun`
   statements including the sharp repair `0 < \lambda / 2 < \min\{a, b\}` for
   `F_{\mathrm{Be}}^{+,\delta}` in `(i)` and the corrected parameter `a` for
   `U \sim \mathrm{GIG}(\lambda, b, a; \alpha, 1)` in `(v)`.

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2212_00963

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Part 1: Interpolating Families, Domain Preservation, and `thm:relation (i)–(vi)` -/

/-- Conjugated interpolating family `\tilde{H}_I^{\alpha,\beta}`. -/
def HtildeI (α β : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  Prod.map (invMap ∘ scaleMap α) (invMap ∘ scaleMap β) (HIPlus α β z)
theorem HtildeI_def (α β : ℝ) (z : ℝ × ℝ) :
    HtildeI α β z = Prod.map (invMap ∘ scaleMap α) (invMap ∘ scaleMap β) (HIPlus α β z) := by
  rfl
@[simp] theorem HtildeI_apply (α β x y : ℝ) : HtildeI α β (x, y) =
    ((α * (y / α * (sigma1 α β x y / sigma2 β x y)))⁻¹,
      (β * (x / β * (sigma3 α β x y / sigma4 α x y)))⁻¹) := by
  simp only [HtildeI_def, Prod.map_apply, Function.comp_apply, invMap_apply, scaleMap_apply,
    HIPlus_apply]

/-- Explicit rational form of `\tilde{H}_I^{\alpha,\beta}` regular at `\beta = 0`. -/
def HtildeIRat (α β : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (sigma2 β z.1 z.2 / (z.2 * sigma1 α β z.1 z.2),
    sigma4 α z.1 z.2 / (z.1 * sigma3 α β z.1 z.2))
theorem HtildeIRat_def (α β : ℝ) (z : ℝ × ℝ) : HtildeIRat α β z =
    (sigma2 β z.1 z.2 / (z.2 * sigma1 α β z.1 z.2),
      sigma4 α z.1 z.2 / (z.1 * sigma3 α β z.1 z.2)) := by rfl
@[simp] theorem HtildeIRat_apply (α β x y : ℝ) : HtildeIRat α β (x, y) =
    (sigma2 β x y / (y * sigma1 α β x y), sigma4 α x y / (x * sigma3 α β x y)) := by rfl

/-- Inverse of `\tilde{H}_I^{\alpha,\beta}` on `(0, ∞)²`. -/
def HtildeIInv (α β : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  HIPlus α β (Prod.map (scaleMap α⁻¹ ∘ invMap) (scaleMap β⁻¹ ∘ invMap) z)
theorem HtildeIInv_def (α β : ℝ) (z : ℝ × ℝ) : HtildeIInv α β z =
    HIPlus α β (Prod.map (scaleMap α⁻¹ ∘ invMap) (scaleMap β⁻¹ ∘ invMap) z) := by rfl
@[simp] theorem HtildeIInv_apply (α β x y : ℝ) : HtildeIInv α β (x, y) =
    (β⁻¹ * y⁻¹ / α *
        (sigma1 α β (α⁻¹ * x⁻¹) (β⁻¹ * y⁻¹) / sigma2 β (α⁻¹ * x⁻¹) (β⁻¹ * y⁻¹)),
      α⁻¹ * x⁻¹ / β *
        (sigma3 α β (α⁻¹ * x⁻¹) (β⁻¹ * y⁻¹) / sigma4 α (α⁻¹ * x⁻¹) (β⁻¹ * y⁻¹))) := by
  simp only [HtildeIInv_def, Prod.map_apply, Function.comp_apply, scaleMap_apply, invMap_apply,
    HIPlus_apply]

/-- Interpolating family `\tilde{H}_{II}^{\alpha,\beta}`. -/
def HtildeII (α β : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  HIIPlus α β (Prod.map (scaleMap α⁻¹) (scaleMap β⁻¹) z)
theorem HtildeII_def (α β : ℝ) (z : ℝ × ℝ) :
    HtildeII α β z = HIIPlus α β (Prod.map (scaleMap α⁻¹) (scaleMap β⁻¹) z) := by rfl
@[simp] theorem HtildeII_apply (α β x y : ℝ) : HtildeII α β (x, y) =
    (β⁻¹ * y / α * ((β + α * (α⁻¹ * x) + β * (β⁻¹ * y)) / (1 + α⁻¹ * x + β⁻¹ * y)),
      α⁻¹ * x / β * ((α + α * (α⁻¹ * x) + β * (β⁻¹ * y)) / (1 + α⁻¹ * x + β⁻¹ * y))) := by
  simp only [HtildeII_def, Prod.map_apply, scaleMap_apply, HIIPlus_apply]

/-- Explicit rational form of `\tilde{H}_{II}^{\alpha,\beta}` regular at `\beta = 0`. -/
def HtildeIIRat (α β : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 * (β + z.1 + z.2) / (α * β + α * z.2 + β * z.1),
    z.1 * (α + z.1 + z.2) / (α * β + α * z.2 + β * z.1))
theorem HtildeIIRat_def (α β : ℝ) (z : ℝ × ℝ) : HtildeIIRat α β z =
    (z.2 * (β + z.1 + z.2) / (α * β + α * z.2 + β * z.1),
      z.1 * (α + z.1 + z.2) / (α * β + α * z.2 + β * z.1)) := by rfl
@[simp] theorem HtildeIIRat_apply (α β x y : ℝ) : HtildeIIRat α β (x, y) =
    (y * (β + x + y) / (α * β + α * y + β * x),
      x * (α + x + y) / (α * β + α * y + β * x)) := by rfl

/-- Inverse of `\tilde{H}_{II}^{\alpha,\beta}` on `(0, ∞)²`. -/
def HtildeIIInv (α β : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  Prod.map (scaleMap α) (scaleMap β) (HIIPlus α β z)
theorem HtildeIIInv_def (α β : ℝ) (z : ℝ × ℝ) :
    HtildeIIInv α β z = Prod.map (scaleMap α) (scaleMap β) (HIIPlus α β z) := by rfl
@[simp] theorem HtildeIIInv_apply (α β x y : ℝ) : HtildeIIInv α β (x, y) =
    (α * (y / α * ((β + α * x + β * y) / (1 + x + y))),
      β * (x / β * ((α + α * x + β * y) / (1 + x + y)))) := by
  simp only [HtildeIIInv_def, Prod.map_apply, scaleMap_apply, HIIPlus_apply]

/-- Interpolating family `\hat{H}_{II}^{\alpha,\beta}`. -/
def HhatII (α β : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  Prod.map (scaleMap α⁻¹) (scaleMap β⁻¹) (HIIPlus α⁻¹ β⁻¹ (Prod.map (scaleMap α) (scaleMap β) z))
theorem HhatII_def (α β : ℝ) (z : ℝ × ℝ) : HhatII α β z =
    Prod.map (scaleMap α⁻¹) (scaleMap β⁻¹)
      (HIIPlus α⁻¹ β⁻¹ (Prod.map (scaleMap α) (scaleMap β) z)) := by rfl
@[simp] theorem HhatII_apply (α β x y : ℝ) : HhatII α β (x, y) =
    (α⁻¹ * (β * y / α⁻¹ * ((β⁻¹ + α⁻¹ * (α * x) + β⁻¹ * (β * y)) / (1 + α * x + β * y))),
      β⁻¹ * (α * x / β⁻¹ * ((α⁻¹ + α⁻¹ * (α * x) + β⁻¹ * (β * y)) / (1 + α * x + β * y)))) := by
  simp only [HhatII_def, Prod.map_apply, scaleMap_apply, HIIPlus_apply]

/-- Explicit rational form of `\hat{H}_{II}^{\alpha,\beta}` regular at `\beta = 0`. -/
def HhatIIRat (α β : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 * (β * z.1 + β * z.2 + 1) / (α * z.1 + β * z.2 + 1),
    z.1 * (α * z.1 + α * z.2 + 1) / (α * z.1 + β * z.2 + 1))
theorem HhatIIRat_def (α β : ℝ) (z : ℝ × ℝ) : HhatIIRat α β z =
    (z.2 * (β * z.1 + β * z.2 + 1) / (α * z.1 + β * z.2 + 1),
      z.1 * (α * z.1 + α * z.2 + 1) / (α * z.1 + β * z.2 + 1)) := by rfl
@[simp] theorem HhatIIRat_apply (α β x y : ℝ) : HhatIIRat α β (x, y) =
    (y * (β * x + β * y + 1) / (α * x + β * y + 1),
      x * (α * x + α * y + 1) / (α * x + β * y + 1)) := by rfl

/-- Scaling family `\tilde{F}_{\mathrm{K-Ga},A}^\varepsilon`. -/
def FKGaATilde (ε : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  Prod.map (scaleMap ε⁻¹) id (FKGaAPlus (Prod.map (scaleMap ε) (scaleMap ε) z))
theorem FKGaATilde_def (ε : ℝ) (z : ℝ × ℝ) : FKGaATilde ε z =
    Prod.map (scaleMap ε⁻¹) id (FKGaAPlus (Prod.map (scaleMap ε) (scaleMap ε) z)) := by rfl
@[simp] theorem FKGaATilde_apply (ε x y : ℝ) : FKGaATilde ε (x, y) =
    (ε⁻¹ * (ε * x + ε * y), ε * x * (ε * x + ε * y + 1) / (ε * y)) := by
  simp only [FKGaATilde_def, Prod.map_apply, id_eq, scaleMap_apply, FKGaAPlus_apply]

/-- Inverse of `\tilde{F}_{\mathrm{K-Ga},A}^\varepsilon` on `(0, ∞)²`. -/
def FKGaATildeInv (ε : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  Prod.map (scaleMap ε⁻¹) (scaleMap ε⁻¹) (FKGaAPlusInv (Prod.map (scaleMap ε) id z))
theorem FKGaATildeInv_def (ε : ℝ) (z : ℝ × ℝ) : FKGaATildeInv ε z =
    Prod.map (scaleMap ε⁻¹) (scaleMap ε⁻¹) (FKGaAPlusInv (Prod.map (scaleMap ε) id z)) := by rfl
@[simp] theorem FKGaATildeInv_apply (ε x y : ℝ) : FKGaATildeInv ε (x, y) =
    (ε⁻¹ * (ε * x * y / (1 + ε * x + y)), ε⁻¹ * (ε * x * (1 + ε * x) / (1 + ε * x + y))) := by
  simp only [FKGaATildeInv_def, Prod.map_apply, id_eq, scaleMap_apply, FKGaAPlusInv_apply]

/-- Scaling family `\tilde{F}_{\mathrm{K-Ga},B}^\varepsilon`. -/
def FKGaBTilde (ε : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  swapMap (Prod.map invMap (scaleMap ε)
    (FKGaBPlus (Prod.map (scaleMap ε⁻¹) (scaleMap ε⁻¹) z)))
theorem FKGaBTilde_def (ε : ℝ) (z : ℝ × ℝ) : FKGaBTilde ε z = swapMap
    (Prod.map invMap (scaleMap ε)
      (FKGaBPlus (Prod.map (scaleMap ε⁻¹) (scaleMap ε⁻¹) z))) := by rfl
@[simp] theorem FKGaBTilde_apply (ε x y : ℝ) : FKGaBTilde ε (x, y) =
    (ε * (ε⁻¹ * x * (1 + ε⁻¹ * x + ε⁻¹ * y) / (1 + ε⁻¹ * x)),
      (ε⁻¹ * y / (1 + ε⁻¹ * x))⁻¹) := by
  simp only [FKGaBTilde_def, Prod.map_apply, scaleMap_apply, FKGaB_apply, invMap_apply,
    swapMap_apply]

/-- Inverse of `\tilde{F}_{\mathrm{K-Ga},B}^\varepsilon` on `(0, ∞)²`. -/
def FKGaBTildeInv (ε : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  Prod.map (scaleMap ε) (scaleMap ε) (FKGaBPlus (Prod.map invMap (scaleMap ε⁻¹) (swapMap z)))
theorem FKGaBTildeInv_def (ε : ℝ) (z : ℝ × ℝ) : FKGaBTildeInv ε z =
    Prod.map (scaleMap ε) (scaleMap ε)
      (FKGaBPlus (Prod.map invMap (scaleMap ε⁻¹) (swapMap z))) := by rfl
@[simp] theorem FKGaBTildeInv_apply (ε x y : ℝ) : FKGaBTildeInv ε (x, y) =
    (ε * (ε⁻¹ * x / (1 + y⁻¹)), ε * (y⁻¹ * (1 + y⁻¹ + ε⁻¹ * x) / (1 + y⁻¹))) := by
  simp only [FKGaBTildeInv_def, swapMap_apply, Prod.map_apply, invMap_apply, scaleMap_apply,
    FKGaB_apply]

/-! #### Measurability, `MapsTo`, and inverse / involutivity identities -/

@[fun_prop] theorem measurable_HtildeI (α β : ℝ) : Measurable (HtildeI α β) := by
  rw [funext (HtildeI_def α β)]; fun_prop
@[fun_prop] theorem measurable_HtildeIInv (α β : ℝ) : Measurable (HtildeIInv α β) := by
  rw [funext (HtildeIInv_def α β)]; fun_prop
@[fun_prop] theorem measurable_HtildeII (α β : ℝ) : Measurable (HtildeII α β) := by
  rw [funext (HtildeII_def α β)]; fun_prop
@[fun_prop] theorem measurable_HtildeIIInv (α β : ℝ) : Measurable (HtildeIIInv α β) := by
  rw [funext (HtildeIIInv_def α β)]; fun_prop
@[fun_prop] theorem measurable_HhatII (α β : ℝ) : Measurable (HhatII α β) := by
  rw [funext (HhatII_def α β)]; fun_prop
@[fun_prop] theorem measurable_FKGaATilde (ε : ℝ) : Measurable (FKGaATilde ε) := by
  rw [funext (FKGaATilde_def ε)]; fun_prop
@[fun_prop] theorem measurable_FKGaATildeInv (ε : ℝ) : Measurable (FKGaATildeInv ε) := by
  rw [funext (FKGaATildeInv_def ε)]; fun_prop
@[fun_prop] theorem measurable_FKGaBTilde (ε : ℝ) : Measurable (FKGaBTilde ε) := by
  rw [funext (FKGaBTilde_def ε)]; fun_prop
@[fun_prop] theorem measurable_FKGaBTildeInv (ε : ℝ) : Measurable (FKGaBTildeInv ε) := by
  rw [funext (FKGaBTildeInv_def ε)]; fun_prop

private lemma prodMap_comp_eq_self {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hf : ∀ x, f₁ (f₂ x) = x)
    (hg : ∀ y, g₁ (g₂ y) = y) (z : ℝ × ℝ) : Prod.map f₁ g₁ (Prod.map f₂ g₂ z) = z := by
  rcases z with ⟨a, b⟩; simp only [Prod.map_apply, hf, hg]

theorem HtildeI_mapsTo_IoiProd {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MapsTo (HtildeI α β) (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩; have h := HIPlus_mapsTo_IoiProd hα hβ (mk_mem_prod hx hy)
  rw [HtildeI_def, Prod.map_apply]
  exact ⟨invMap_mapsTo_Ioi (scaleMap_mapsTo_Ioi hα h.1),
    invMap_mapsTo_Ioi (scaleMap_mapsTo_Ioi hβ h.2)⟩

theorem HtildeIInv_mapsTo_IoiProd {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MapsTo (HtildeIInv α β) (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩; rw [HtildeIInv_def, Prod.map_apply]
  exact HIPlus_mapsTo_IoiProd hα hβ (mk_mem_prod
    (scaleMap_mapsTo_Ioi (inv_pos.mpr hα) (invMap_mapsTo_Ioi hx))
    (scaleMap_mapsTo_Ioi (inv_pos.mpr hβ) (invMap_mapsTo_Ioi hy)))

theorem HtildeIInv_HtildeI {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : HtildeIInv α β (HtildeI α β z) = z := by
  rw [HtildeIInv_def, HtildeI_def, Prod.map_map]
  simp only [Function.comp_def, invMap_invMap, inv_comp_scaleMap hα.ne', inv_comp_scaleMap hβ.ne']
  exact HIPlus_involutive hα hβ hz

theorem HtildeI_HtildeIInv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : HtildeI α β (HtildeIInv α β z) = z := by
  rcases z with ⟨x, y⟩; simp only [mem_prod] at hz
  have hz' := mk_mem_prod (scaleMap_mapsTo_Ioi (inv_pos.mpr hα) (invMap_mapsTo_Ioi hz.1))
    (scaleMap_mapsTo_Ioi (inv_pos.mpr hβ) (invMap_mapsTo_Ioi hz.2))
  rw [HtildeI_def, HtildeIInv_def]; simp only [Prod.map_apply, Function.comp_apply]
  rw [HIPlus_involutive hα hβ hz']
  simp only [Prod.map_apply, Function.comp_apply, scaleMap_comp_inv hα.ne',
    scaleMap_comp_inv hβ.ne', invMap_invMap]

theorem HtildeII_mapsTo_IoiProd {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MapsTo (HtildeII α β) (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩; rw [HtildeII_def, Prod.map_apply]
  exact HIIPlus_mapsTo_IoiProd hα hβ (mk_mem_prod
    (scaleMap_mapsTo_Ioi (inv_pos.mpr hα) hx) (scaleMap_mapsTo_Ioi (inv_pos.mpr hβ) hy))

theorem HtildeIIInv_mapsTo_IoiProd {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MapsTo (HtildeIIInv α β) (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ hz; have h := HIIPlus_mapsTo_IoiProd hα hβ hz; rw [HtildeIIInv_def, Prod.map_apply]
  exact ⟨scaleMap_mapsTo_Ioi hα h.1, scaleMap_mapsTo_Ioi hβ h.2⟩

theorem HtildeIIInv_HtildeII {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : HtildeIIInv α β (HtildeII α β z) = z := by
  rcases z with ⟨x, y⟩; simp only [mem_prod] at hz
  have hz' := mk_mem_prod (scaleMap_mapsTo_Ioi (inv_pos.mpr hα) hz.1)
    (scaleMap_mapsTo_Ioi (inv_pos.mpr hβ) hz.2)
  rw [HtildeIIInv_def, HtildeII_def]; simp only [Prod.map_apply]; rw [HIIPlus_involutive hα hβ hz']
  simp only [Prod.map_apply, scaleMap_comp_inv hα.ne', scaleMap_comp_inv hβ.ne']

theorem HtildeII_HtildeIIInv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : HtildeII α β (HtildeIIInv α β z) = z := by
  rw [HtildeII_def, HtildeIIInv_def, Prod.map_map]
  simp only [Function.comp_def, inv_comp_scaleMap hα.ne', inv_comp_scaleMap hβ.ne']
  exact HIIPlus_involutive hα hβ hz

theorem HhatII_mapsTo_IoiProd {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MapsTo (HhatII α β) (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩; rw [HhatII_def]; simp only [Prod.map_apply]
  have h := HIIPlus_mapsTo_IoiProd (inv_pos.mpr hα) (inv_pos.mpr hβ)
    (mk_mem_prod (scaleMap_mapsTo_Ioi hα hx) (scaleMap_mapsTo_Ioi hβ hy))
  exact ⟨scaleMap_mapsTo_Ioi (inv_pos.mpr hα) h.1, scaleMap_mapsTo_Ioi (inv_pos.mpr hβ) h.2⟩

theorem HhatII_involutive {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : HhatII α β (HhatII α β z) = z := by
  rcases z with ⟨x, y⟩; simp only [mem_prod] at hz
  have hz' := mk_mem_prod (scaleMap_mapsTo_Ioi hα hz.1) (scaleMap_mapsTo_Ioi hβ hz.2)
  rw [HhatII_def]; rw [HhatII_def]; simp only [Prod.map_apply]
  rw [prodMap_comp_eq_self (scaleMap_comp_inv hα.ne') (scaleMap_comp_inv hβ.ne'),
    HIIPlus_involutive (inv_pos.mpr hα) (inv_pos.mpr hβ) hz']
  simp only [Prod.map_apply, inv_comp_scaleMap hα.ne', inv_comp_scaleMap hβ.ne']

theorem FKGaATilde_mapsTo_IoiProd {ε : ℝ} (hε : 0 < ε) :
    MapsTo (FKGaATilde ε) (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩; rw [FKGaATilde_def]; simp only [Prod.map_apply]
  have h := FKGaAPlus_mapsTo_IoiProd
    (mk_mem_prod (scaleMap_mapsTo_Ioi hε hx) (scaleMap_mapsTo_Ioi hε hy))
  exact ⟨scaleMap_mapsTo_Ioi (inv_pos.mpr hε) h.1, h.2⟩

theorem FKGaATildeInv_mapsTo_IoiProd {ε : ℝ} (hε : 0 < ε) :
    MapsTo (FKGaATildeInv ε) (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩; rw [FKGaATildeInv_def]; simp only [Prod.map_apply]
  have h := FKGaAPlusInv_mapsTo_IoiProd (mk_mem_prod (scaleMap_mapsTo_Ioi hε hx) hy)
  exact ⟨scaleMap_mapsTo_Ioi (inv_pos.mpr hε) h.1, scaleMap_mapsTo_Ioi (inv_pos.mpr hε) h.2⟩

theorem FKGaATildeInv_FKGaATilde {ε : ℝ} (hε : 0 < ε) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : FKGaATildeInv ε (FKGaATilde ε z) = z := by
  rcases z with ⟨x, y⟩; simp only [mem_prod] at hz
  have hz' := mk_mem_prod (scaleMap_mapsTo_Ioi hε hz.1) (scaleMap_mapsTo_Ioi hε hz.2)
  rw [FKGaATildeInv_def, FKGaATilde_def]; simp only [Prod.map_apply]
  rw [prodMap_comp_eq_self (scaleMap_comp_inv hε.ne') (fun _ ↦ rfl), FKGaAPlusInv_FKGaAPlus hz']
  simp only [Prod.map_apply, inv_comp_scaleMap hε.ne']

theorem FKGaATilde_FKGaATildeInv {ε : ℝ} (hε : 0 < ε) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : FKGaATilde ε (FKGaATildeInv ε z) = z := by
  rcases z with ⟨x, y⟩; simp only [mem_prod] at hz
  have hz' := mk_mem_prod (scaleMap_mapsTo_Ioi hε hz.1) hz.2
  rw [FKGaATilde_def, FKGaATildeInv_def]; simp only [Prod.map_apply, id_eq]
  rw [prodMap_comp_eq_self (scaleMap_comp_inv hε.ne') (scaleMap_comp_inv hε.ne'),
    FKGaAPlus_FKGaAPlusInv hz']
  simp only [Prod.map_apply, id_eq, inv_comp_scaleMap hε.ne']

theorem FKGaBTilde_mapsTo_IoiProd {ε : ℝ} (hε : 0 < ε) :
    MapsTo (FKGaBTilde ε) (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩; rw [FKGaBTilde_def]; simp only [Prod.map_apply]
  have h := FKGaB_mapsTo_IoiProd (mk_mem_prod
    (scaleMap_mapsTo_Ioi (inv_pos.mpr hε) hx) (scaleMap_mapsTo_Ioi (inv_pos.mpr hε) hy))
  exact swapMap_mapsTo_IoiProd ⟨invMap_mapsTo_Ioi h.1, scaleMap_mapsTo_Ioi hε h.2⟩

theorem FKGaBTildeInv_mapsTo_IoiProd {ε : ℝ} (hε : 0 < ε) :
    MapsTo (FKGaBTildeInv ε) (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩; rw [FKGaBTildeInv_def]; simp only [swapMap_apply, Prod.map_apply]
  have h := FKGaB_mapsTo_IoiProd
    (mk_mem_prod (invMap_mapsTo_Ioi hy) (scaleMap_mapsTo_Ioi (inv_pos.mpr hε) hx))
  exact ⟨scaleMap_mapsTo_Ioi hε h.1, scaleMap_mapsTo_Ioi hε h.2⟩

theorem FKGaBTildeInv_FKGaBTilde {ε : ℝ} (hε : 0 < ε) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : FKGaBTildeInv ε (FKGaBTilde ε z) = z := by
  rcases z with ⟨x, y⟩; simp only [mem_prod] at hz
  have hz' := mk_mem_prod
    (scaleMap_mapsTo_Ioi (inv_pos.mpr hε) hz.1) (scaleMap_mapsTo_Ioi (inv_pos.mpr hε) hz.2)
  have hinv : FKGaBPlus (FKGaBPlus (scaleMap ε⁻¹ x, scaleMap ε⁻¹ y)) =
      (scaleMap ε⁻¹ x, scaleMap ε⁻¹ y) := FKGaB_involutive hz'
  rw [FKGaBTildeInv_def, FKGaBTilde_def]; simp only [Prod.map_apply]
  rw [swapMap_swapMap, prodMap_comp_eq_self invMap_invMap (inv_comp_scaleMap hε.ne'), hinv]
  simp only [Prod.map_apply, scaleMap_comp_inv hε.ne']

theorem FKGaBTilde_FKGaBTildeInv {ε : ℝ} (hε : 0 < ε) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : FKGaBTilde ε (FKGaBTildeInv ε z) = z := by
  rcases z with ⟨x, y⟩; simp only [mem_prod] at hz
  have hz' := mk_mem_prod (invMap_mapsTo_Ioi hz.2) (scaleMap_mapsTo_Ioi (inv_pos.mpr hε) hz.1)
  have hinv : FKGaBPlus (FKGaBPlus (invMap y, scaleMap ε⁻¹ x)) =
      (invMap y, scaleMap ε⁻¹ x) := FKGaB_involutive hz'
  rw [FKGaBTilde_def, FKGaBTildeInv_def]; simp only [swapMap_apply, Prod.map_apply]
  rw [prodMap_comp_eq_self (inv_comp_scaleMap hε.ne') (inv_comp_scaleMap hε.ne'), hinv]
  simp only [Prod.map_apply, invMap_invMap, scaleMap_comp_inv hε.ne', swapMap_apply]

/-! #### `thm:relation` (i)–(vi): rational forms, singular limits, and conjugations -/

private lemma tendsto_ratPair_nhdsGT {f : ℝ → ℝ × ℝ} {n₁ d₁ n₂ d₂ : ℝ → ℝ} {y₀ : ℝ × ℝ}
    (hf : ∀ᶠ t in 𝓝[>] 0, f t = (n₁ t / d₁ t, n₂ t / d₂ t))
    (hn₁ : ContinuousAt n₁ 0) (hd₁ : ContinuousAt d₁ 0) (hd₁0 : d₁ 0 ≠ 0)
    (hn₂ : ContinuousAt n₂ 0) (hd₂ : ContinuousAt d₂ 0) (hd₂0 : d₂ 0 ≠ 0)
    (hy : (n₁ 0 / d₁ 0, n₂ 0 / d₂ 0) = y₀) : Tendsto f (𝓝[>] 0) (𝓝 y₀) := by
  rw [← hy]
  exact ((hn₁.div hd₁ hd₁0).prodMk (hn₂.div hd₂ hd₂0)).tendsto.mono_left
    nhdsWithin_le_nhds |>.congr' (hf.mono fun _ h ↦ h.symm)

theorem HtildeI_eq_HtildeIRat {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : HtildeI α β z = HtildeIRat α β z := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; obtain ⟨hx, hy⟩ := hz
  have hs1 := (sigma1_pos hα hβ hx hy).ne'; have hs2 := (sigma2_pos hβ.le hx hy).ne'
  have hs3 := (sigma3_pos hα hβ hx hy).ne'; have hs4 := (sigma4_pos hα.le hx hy).ne'
  simp only [HtildeI_apply, HtildeIRat_apply]; apply Prod.ext <;> field_simp

theorem HtildeIRat_zero_eq_FBeDeltaPlus (δ : ℝ) (z : ℝ × ℝ) :
    HtildeIRat δ 0 z = FBeDeltaPlus δ z := by
  rcases z with ⟨x, y⟩
  simp only [HtildeIRat_apply, FBeDeltaPlus_apply, sigma1_apply, sigma2_apply, sigma3_apply,
    sigma4_apply]
  apply Prod.ext <;> ring_nf

theorem tendsto_HtildeI_nhdsGT_FBeDeltaPlus {δ : ℝ} (hδ : 0 < δ) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    Tendsto (fun β ↦ HtildeI δ β z) (𝓝[>] 0) (𝓝 (FBeDeltaPlus δ z)) := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; obtain ⟨hx, hy⟩ := hz
  refine tendsto_ratPair_nhdsGT (eventually_nhdsWithin_of_forall fun β (hβ : 0 < β) ↦ by
      simpa only [HtildeIRat_apply, sigma1_apply, sigma2_apply, sigma3_apply, sigma4_apply] using
        HtildeI_eq_HtildeIRat hδ hβ (mk_mem_prod hx hy))
    (by fun_prop) (by fun_prop) (by positivity) (by fun_prop) (by fun_prop) (by positivity)
    (by simpa only [HtildeIRat_apply, sigma1_apply, sigma2_apply, sigma3_apply, sigma4_apply] using
      HtildeIRat_zero_eq_FBeDeltaPlus δ (x, y))

theorem HtildeII_eq_HtildeIIRat {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : HtildeII α β z = HtildeIIRat α β z := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; obtain ⟨hx, hy⟩ := hz
  have hd : 1 + α⁻¹ * x + β⁻¹ * y ≠ 0 := by positivity
  simp only [HtildeII_apply, HtildeIIRat_apply]; apply Prod.ext <;> (field_simp; ring)

theorem HtildeIIRat_one_zero_eq_FKGaAPlus {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    HtildeIIRat 1 0 z = FKGaAPlus z := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; have hy : y ≠ 0 := hz.2.ne'
  have hden : (1 : ℝ) * 0 + 1 * y + 0 * x = y := by ring
  simp only [HtildeIIRat_apply, FKGaAPlus_apply]; rw [hden]; apply Prod.ext <;> (field_simp; ring)

theorem tendsto_HtildeII_nhdsGT_FKGaAPlus {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    Tendsto (fun β ↦ HtildeII 1 β z) (𝓝[>] 0) (𝓝 (FKGaAPlus z)) := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; obtain ⟨hx, hy⟩ := hz
  refine tendsto_ratPair_nhdsGT (eventually_nhdsWithin_of_forall fun β (hβ : 0 < β) ↦ by
      simpa only [HtildeIIRat_apply] using HtildeII_eq_HtildeIIRat one_pos hβ (mk_mem_prod hx hy))
    (by fun_prop) (by fun_prop) (by positivity) (by fun_prop) (by fun_prop) (by positivity)
    (by simpa only [HtildeIIRat_apply] using HtildeIIRat_one_zero_eq_FKGaAPlus (mk_mem_prod hx hy))

theorem HhatII_eq_HhatIIRat {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : HhatII α β z = HhatIIRat α β z := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; obtain ⟨hx, hy⟩ := hz
  have hd : 1 + α * x + β * y ≠ 0 := by positivity
  simp only [HhatII_apply, HhatIIRat_apply]; apply Prod.ext <;> (field_simp; ring)

theorem HhatIIRat_one_zero_eq_FKGaBPlus (z : ℝ × ℝ) : HhatIIRat 1 0 z = FKGaBPlus z := by
  rcases z with ⟨x, y⟩; simp only [HhatIIRat_apply, FKGaB_apply]; apply Prod.ext <;> ring_nf

theorem tendsto_HhatII_nhdsGT_FKGaBPlus {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    Tendsto (fun β ↦ HhatII 1 β z) (𝓝[>] 0) (𝓝 (FKGaBPlus z)) := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; obtain ⟨hx, hy⟩ := hz
  refine tendsto_ratPair_nhdsGT (eventually_nhdsWithin_of_forall fun β (hβ : 0 < β) ↦ by
      simpa only [HhatIIRat_apply] using HhatII_eq_HhatIIRat one_pos hβ (mk_mem_prod hx hy))
    (by fun_prop) (by fun_prop) (by positivity) (by fun_prop) (by fun_prop) (by positivity)
    (by simpa only [HhatIIRat_apply] using HhatIIRat_one_zero_eq_FKGaBPlus (x, y))

theorem FKGaATilde_eq {ε : ℝ} (hε : 0 < ε) {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    FKGaATilde ε z = (z.1 + z.2, z.1 * (ε * z.1 + ε * z.2 + 1) / z.2) := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; have hy : y ≠ 0 := hz.2.ne'
  simp only [FKGaATilde_apply]; apply Prod.ext <;> field_simp

theorem tendsto_FKGaATilde_nhdsGT_FGaPlus {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    Tendsto (fun ε ↦ FKGaATilde ε z) (𝓝[>] 0) (𝓝 (FGaPlus z)) := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; obtain ⟨hx, hy⟩ := hz
  refine tendsto_ratPair_nhdsGT (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by
      simpa only [div_one] using FKGaATilde_eq hε (mk_mem_prod hx hy))
    continuousAt_const continuousAt_const one_ne_zero (by fun_prop) continuousAt_const hy.ne'
    (by simp [FGa_apply])

theorem FKGaBTilde_eq {ε : ℝ} (hε : 0 < ε) {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    FKGaBTilde ε z = (z.1 * (ε + z.1 + z.2) / (ε + z.1), (ε + z.1) / z.2) := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; obtain ⟨hx, hy⟩ := hz
  have hd : 1 + ε⁻¹ * x ≠ 0 := by positivity
  simp only [FKGaBTilde_apply]; apply Prod.ext <;> field_simp

theorem tendsto_FKGaBTilde_nhdsGT_FGaPlus {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    Tendsto (fun ε ↦ FKGaBTilde ε z) (𝓝[>] 0) (𝓝 (FGaPlus z)) := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; obtain ⟨hx, hy⟩ := hz
  refine tendsto_ratPair_nhdsGT (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
      FKGaBTilde_eq hε (mk_mem_prod hx hy))
    (by fun_prop) (by fun_prop) (by linarith) (by fun_prop) continuousAt_const hy.ne'
    (by simp only [FGa_apply, zero_add]; exact Prod.ext (by field_simp) rfl)

theorem thm_relation_vi {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : FGIG α β z =
      Prod.map (invMap ∘ scaleMap α) id (HIIIA α β (Prod.map id (invMap ∘ scaleMap β) z)) :=
  HIIIB_eq_conj_HIIIA hα hβ hz

/-! ### Part 2: IP-Equivalence Diagram Transfers (`sec:intro` & `df:IPeq`) -/

private def mkPosBijection (F Finv : ℝ × ℝ → ℝ × ℝ) (hFm : Measurable F)
    (hFinvm : Measurable Finv) (hmap : MapsTo F (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0))
    (hmap_inv : MapsTo Finv (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0))
    (hleft : LeftInvOn Finv F (Ioi 0 ×ˢ Ioi 0))
    (hright : RightInvOn Finv F (Ioi 0 ×ˢ Ioi 0)) : IntervalBijection :=
  let hm : MapsTo F (openIntervalPos.carrier ×ˢ openIntervalPos.carrier)
      (openIntervalPos.carrier ×ˢ openIntervalPos.carrier) := by
    simpa only [openIntervalPos_carrier] using hmap
  let hmi : MapsTo Finv (openIntervalPos.carrier ×ˢ openIntervalPos.carrier)
      (openIntervalPos.carrier ×ˢ openIntervalPos.carrier) := by
    simpa only [openIntervalPos_carrier] using hmap_inv
  { I₁ := openIntervalPos, I₂ := openIntervalPos, J₁ := openIntervalPos, J₂ := openIntervalPos
    toEquiv :=
      { toFun := fun z ↦ ⟨F z.1, hm z.2⟩, invFun := fun w ↦ ⟨Finv w.1, hmi w.2⟩
        left_inv := fun z ↦ Subtype.ext (hleft (openIntervalPos_carrier ▸ z.2))
        right_inv := fun w ↦ Subtype.ext (hright (openIntervalPos_carrier ▸ w.2))
        measurable_toFun := (hFm.comp measurable_subtype_coe).subtype_mk
        measurable_invFun := (hFinvm.comp measurable_subtype_coe).subtype_mk } }

private lemma mkPosBijection_toFun (F Finv : ℝ × ℝ → ℝ × ℝ) (hFm : Measurable F)
    (hFinvm : Measurable Finv) (hmap : MapsTo F (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0))
    (hmap_inv : MapsTo Finv (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0))
    (hleft : LeftInvOn Finv F (Ioi 0 ×ˢ Ioi 0))
    (hright : RightInvOn Finv F (Ioi 0 ×ˢ Ioi 0)) {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    (mkPosBijection F Finv hFm hFinvm hmap hmap_inv hleft hright).toFun z = F z :=
  IntervalBijection.toFun_eq _ (by
    simpa only [show (mkPosBijection F Finv hFm hFinvm hmap hmap_inv hleft hright).I₁ =
        openIntervalPos by rfl,
      show (mkPosBijection F Finv hFm hFinvm hmap hmap_inv hleft hright).I₂ =
        openIntervalPos by rfl, openIntervalPos_carrier] using hz)

private def posEquivOfMapsTo (f finv : ℝ → ℝ) (hfm : Measurable f) (hfinvm : Measurable finv)
    (hf : MapsTo f (Ioi 0) (Ioi 0)) (hfinv : MapsTo finv (Ioi 0) (Ioi 0))
    (hl : LeftInvOn finv f (Ioi 0)) (hr : RightInvOn finv f (Ioi 0)) :
    ↥openIntervalPos.carrier ≃ᵐ ↥openIntervalPos.carrier :=
  { toFun := fun x ↦ ⟨f x.1, by
      simpa only [openIntervalPos_carrier] using hf (openIntervalPos_carrier ▸ x.2)⟩
    invFun := fun y ↦ ⟨finv y.1, by
      simpa only [openIntervalPos_carrier] using hfinv (openIntervalPos_carrier ▸ y.2)⟩
    left_inv := fun x ↦ Subtype.ext (hl (openIntervalPos_carrier ▸ x.2))
    right_inv := fun y ↦ Subtype.ext (hr (openIntervalPos_carrier ▸ y.2))
    measurable_toFun := (hfm.comp measurable_subtype_coe).subtype_mk
    measurable_invFun := (hfinvm.comp measurable_subtype_coe).subtype_mk }

private def posIdEquiv : ↥openIntervalPos.carrier ≃ᵐ ↥openIntervalPos.carrier :=
  posEquivOfMapsTo id id measurable_id measurable_id (mapsTo_id _) (mapsTo_id _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def posScaleEquiv {α : ℝ} (hα : 0 < α) :
    ↥openIntervalPos.carrier ≃ᵐ ↥openIntervalPos.carrier :=
  posEquivOfMapsTo (scaleMap α) (scaleMap α⁻¹) (measurable_scaleMap α) (measurable_scaleMap α⁻¹)
    (scaleMap_mapsTo_Ioi hα) (scaleMap_mapsTo_Ioi (inv_pos.mpr hα))
    (fun x _ ↦ inv_comp_scaleMap hα.ne' x) (fun x _ ↦ scaleMap_comp_inv hα.ne' x)

private def posInvScaleEquiv {α : ℝ} (hα : 0 < α) :
    ↥openIntervalPos.carrier ≃ᵐ ↥openIntervalPos.carrier :=
  posEquivOfMapsTo (invMap ∘ scaleMap α) (scaleMap α⁻¹ ∘ invMap)
    (measurable_invMap.comp (measurable_scaleMap α))
    ((measurable_scaleMap α⁻¹).comp measurable_invMap)
    (fun _ hx ↦ invMap_mapsTo_Ioi (scaleMap_mapsTo_Ioi hα hx))
    (fun _ hx ↦ scaleMap_mapsTo_Ioi (inv_pos.mpr hα) (invMap_mapsTo_Ioi hx))
    (fun x _ ↦ by simp only [Function.comp_apply, invMap_invMap, inv_comp_scaleMap hα.ne'])
    (fun x _ ↦ by simp only [Function.comp_apply, scaleMap_comp_inv hα.ne', invMap_invMap])

private lemma extend_posId {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    extendIntervalMap posIdEquiv x = x :=
  extendIntervalMap_eq _ (by simpa only [openIntervalPos_carrier] using hx)

private lemma extend_posScale {α x : ℝ} (hα : 0 < α) (hx : x ∈ Ioi (0 : ℝ)) :
    extendIntervalMap (posScaleEquiv hα) x = scaleMap α x :=
  extendIntervalMap_eq _ (by simpa only [openIntervalPos_carrier] using hx)

private lemma extend_posInvScale {α x : ℝ} (hα : 0 < α) (hx : x ∈ Ioi (0 : ℝ)) :
    extendIntervalMap (posInvScaleEquiv hα) x = (invMap ∘ scaleMap α) x :=
  extendIntervalMap_eq _ (by simpa only [openIntervalPos_carrier] using hx)

/-- `\tilde{H}_I^{\alpha,\beta}` as an `IntervalBijection` on `(0, ∞)²`. -/
def HtildeIPosIntervalBijection {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : IntervalBijection :=
  mkPosBijection (HtildeI α β) (HtildeIInv α β) (measurable_HtildeI α β)
    (measurable_HtildeIInv α β) (HtildeI_mapsTo_IoiProd hα hβ) (HtildeIInv_mapsTo_IoiProd hα hβ)
    (fun _ hz ↦ HtildeIInv_HtildeI hα hβ hz) (fun _ hz ↦ HtildeI_HtildeIInv hα hβ hz)
@[simp] theorem HtildeIPosIntervalBijection_I₁ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HtildeIPosIntervalBijection hα hβ).I₁ = openIntervalPos := by rfl
@[simp] theorem HtildeIPosIntervalBijection_I₂ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HtildeIPosIntervalBijection hα hβ).I₂ = openIntervalPos := by rfl
@[simp] theorem HtildeIPosIntervalBijection_J₁ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HtildeIPosIntervalBijection hα hβ).J₁ = openIntervalPos := by rfl
@[simp] theorem HtildeIPosIntervalBijection_J₂ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HtildeIPosIntervalBijection hα hβ).J₂ = openIntervalPos := by rfl
@[simp] theorem HtildeIPosIntervalBijection_toFun {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    (HtildeIPosIntervalBijection hα hβ).toFun z = HtildeI α β z :=
  mkPosBijection_toFun _ _ _ _ _ _ _ _ hz

/-- `\tilde{H}_{II}^{\alpha,\beta}` as an `IntervalBijection` on `(0, ∞)²`. -/
def HtildeIIPosIntervalBijection {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : IntervalBijection :=
  mkPosBijection (HtildeII α β) (HtildeIIInv α β) (measurable_HtildeII α β)
    (measurable_HtildeIIInv α β) (HtildeII_mapsTo_IoiProd hα hβ) (HtildeIIInv_mapsTo_IoiProd hα hβ)
    (fun _ hz ↦ HtildeIIInv_HtildeII hα hβ hz) (fun _ hz ↦ HtildeII_HtildeIIInv hα hβ hz)
@[simp] theorem HtildeIIPosIntervalBijection_I₁ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HtildeIIPosIntervalBijection hα hβ).I₁ = openIntervalPos := by rfl
@[simp] theorem HtildeIIPosIntervalBijection_I₂ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HtildeIIPosIntervalBijection hα hβ).I₂ = openIntervalPos := by rfl
@[simp] theorem HtildeIIPosIntervalBijection_J₁ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HtildeIIPosIntervalBijection hα hβ).J₁ = openIntervalPos := by rfl
@[simp] theorem HtildeIIPosIntervalBijection_J₂ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HtildeIIPosIntervalBijection hα hβ).J₂ = openIntervalPos := by rfl
@[simp] theorem HtildeIIPosIntervalBijection_toFun {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    (HtildeIIPosIntervalBijection hα hβ).toFun z = HtildeII α β z :=
  mkPosBijection_toFun _ _ _ _ _ _ _ _ hz

/-- `\hat{H}_{II}^{\alpha,\beta}` as an `IntervalBijection` on `(0, ∞)²`. -/
def HhatIIPosIntervalBijection {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : IntervalBijection :=
  mkPosBijection (HhatII α β) (HhatII α β) (measurable_HhatII α β) (measurable_HhatII α β)
    (HhatII_mapsTo_IoiProd hα hβ) (HhatII_mapsTo_IoiProd hα hβ)
    (fun _ hz ↦ HhatII_involutive hα hβ hz) (fun _ hz ↦ HhatII_involutive hα hβ hz)
@[simp] theorem HhatIIPosIntervalBijection_I₁ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HhatIIPosIntervalBijection hα hβ).I₁ = openIntervalPos := by rfl
@[simp] theorem HhatIIPosIntervalBijection_I₂ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HhatIIPosIntervalBijection hα hβ).I₂ = openIntervalPos := by rfl
@[simp] theorem HhatIIPosIntervalBijection_J₁ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HhatIIPosIntervalBijection hα hβ).J₁ = openIntervalPos := by rfl
@[simp] theorem HhatIIPosIntervalBijection_J₂ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HhatIIPosIntervalBijection hα hβ).J₂ = openIntervalPos := by rfl
@[simp] theorem HhatIIPosIntervalBijection_toFun {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    (HhatIIPosIntervalBijection hα hβ).toFun z = HhatII α β z :=
  mkPosBijection_toFun _ _ _ _ _ _ _ _ hz

/-- `F_{\mathrm{GIG}}^{\alpha,\beta} = H_{III,B}^{\alpha,\beta}` as an `IntervalBijection`
on `(0, ∞)²`. -/
def FGIGPosIntervalBijection {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : IntervalBijection :=
  mkPosBijection (FGIG α β) (FGIG α β) (measurable_FGIG α β) (measurable_FGIG α β)
    (FGIG_mapsTo_IoiProd hα.le hβ.le) (FGIG_mapsTo_IoiProd hα.le hβ.le)
    (fun _ hz ↦ FGIG_involutive hα.le hβ.le hz) (fun _ hz ↦ FGIG_involutive hα.le hβ.le hz)
@[simp] theorem FGIGPosIntervalBijection_I₁ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (FGIGPosIntervalBijection hα hβ).I₁ = openIntervalPos := by rfl
@[simp] theorem FGIGPosIntervalBijection_I₂ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (FGIGPosIntervalBijection hα hβ).I₂ = openIntervalPos := by rfl
@[simp] theorem FGIGPosIntervalBijection_J₁ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (FGIGPosIntervalBijection hα hβ).J₁ = openIntervalPos := by rfl
@[simp] theorem FGIGPosIntervalBijection_J₂ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (FGIGPosIntervalBijection hα hβ).J₂ = openIntervalPos := by rfl
@[simp] theorem FGIGPosIntervalBijection_toFun {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    (FGIGPosIntervalBijection hα hβ).toFun z = FGIG α β z :=
  mkPosBijection_toFun _ _ _ _ _ _ _ _ hz

private def univPosEquiv : ↥openIntervalUniv.carrier ≃ᵐ ↥openIntervalPos.carrier :=
  let hexp (x : ↥openIntervalUniv.carrier) : Real.exp x.1 ∈ openIntervalPos.carrier := by
    simp only [openIntervalPos_carrier, mem_Ioi]; exact Real.exp_pos _
  let hlog (y : ↥openIntervalPos.carrier) : Real.log y.1 ∈ openIntervalUniv.carrier := by
    simp only [openIntervalUniv_carrier, mem_univ]
  { toFun := fun x ↦ ⟨Real.exp x.1, hexp x⟩
    invFun := fun y ↦ ⟨Real.log y.1, hlog y⟩
    left_inv := fun x ↦ Subtype.ext (Real.log_exp x.1)
    right_inv := fun y ↦ Subtype.ext
      (Real.exp_log (mem_Ioi.mp (by simpa only [openIntervalPos_carrier] using y.2)))
    measurable_toFun := by
      change Measurable fun x : ↥openIntervalUniv.carrier ↦
        (⟨Real.exp x.1, hexp x⟩ : ↥openIntervalPos.carrier)
      exact (Real.measurable_exp.comp measurable_subtype_coe).subtype_mk
    measurable_invFun := by
      change Measurable fun y : ↥openIntervalPos.carrier ↦
        (⟨Real.log y.1, hlog y⟩ : ↥openIntervalUniv.carrier)
      exact (Real.measurable_log.comp measurable_subtype_coe).subtype_mk }

private def castCod {A I I' : OpenInterval} (h : I = I') (e : ↥A.carrier ≃ᵐ ↥I'.carrier) :
    ↥A.carrier ≃ᵐ ↥I.carrier := h ▸ e
private def castDom {I I' B : OpenInterval} (h : I = I') (e : ↥I'.carrier ≃ᵐ ↥B.carrier) :
    ↥I.carrier ≃ᵐ ↥B.carrier := h ▸ e
private lemma extend_castCod {A I I' : OpenInterval} (h : I = I')
    (e : ↥A.carrier ≃ᵐ ↥I'.carrier) :
    extendIntervalMap (castCod h e) = extendIntervalMap e := by subst h; rfl
private lemma extend_castDom {I I' B : OpenInterval} (h : I = I')
    (e : ↥I'.carrier ≃ᵐ ↥B.carrier) :
    extendIntervalMap (castDom h e) = extendIntervalMap e := by subst h; rfl

private lemma prodMap_extend_symm {I₁ I₂ J₁ J₂ : OpenInterval}
    (e₁ : ↥I₁.carrier ≃ᵐ ↥J₁.carrier) (e₂ : ↥I₂.carrier ≃ᵐ ↥J₂.carrier) {z : ℝ × ℝ}
    (hz : z ∈ I₁.carrier ×ˢ I₂.carrier) :
    Prod.map (extendIntervalMap e₁.symm) (extendIntervalMap e₂.symm)
      (Prod.map (extendIntervalMap e₁) (extendIntervalMap e₂) z) = z := by
  rcases z with ⟨a, b⟩
  simp only [Prod.map_apply, extendIntervalMap_symm_apply e₁ hz.1,
    extendIntervalMap_symm_apply e₂ hz.2]

private lemma prodMap_extend_apply_symm {I₁ I₂ J₁ J₂ : OpenInterval}
    (e₁ : ↥I₁.carrier ≃ᵐ ↥J₁.carrier) (e₂ : ↥I₂.carrier ≃ᵐ ↥J₂.carrier) {w : ℝ × ℝ}
    (hw : w ∈ J₁.carrier ×ˢ J₂.carrier) :
    Prod.map (extendIntervalMap e₁) (extendIntervalMap e₂)
      (Prod.map (extendIntervalMap e₁.symm) (extendIntervalMap e₂.symm) w) = w := by
  rcases w with ⟨a, b⟩
  simp only [Prod.map_apply, extendIntervalMap_apply_symm e₁ hw.1,
    extendIntervalMap_apply_symm e₂ hw.2]

private lemma extend_univPos_trans (e : ↥openIntervalPos.carrier ≃ᵐ ↥openIntervalPos.carrier)
    (x : ℝ) : extendIntervalMap (univPosEquiv.trans e) x =
      extendIntervalMap e (extendIntervalMap univPosEquiv x) := by
  have hx : x ∈ openIntervalUniv.carrier := by simp only [openIntervalUniv_carrier, mem_univ]
  rw [extendIntervalMap_eq _ hx, extendIntervalMap_eq _ hx,
    extendIntervalMap_eq _ (univPosEquiv ⟨x, hx⟩).2]; rfl

private lemma extend_trans_univPos_symm (e : ↥openIntervalPos.carrier ≃ᵐ ↥openIntervalPos.carrier)
    {y : ℝ} (hy : y ∈ Ioi (0 : ℝ)) : extendIntervalMap (e.trans univPosEquiv.symm) y =
      extendIntervalMap univPosEquiv.symm (extendIntervalMap e y) := by
  have hy' : y ∈ openIntervalPos.carrier := by simpa only [openIntervalPos_carrier] using hy
  rw [extendIntervalMap_eq _ hy', extendIntervalMap_eq _ hy',
    extendIntervalMap_eq _ (e ⟨y, hy'⟩).2]; rfl

private lemma prodMap_univPos_trans (g₁ g₂ : ↥openIntervalPos.carrier ≃ᵐ ↥openIntervalPos.carrier)
    (z : ℝ × ℝ) :
    Prod.map (extendIntervalMap (univPosEquiv.trans g₁))
      (extendIntervalMap (univPosEquiv.trans g₂)) z =
    Prod.map (extendIntervalMap g₁) (extendIntervalMap g₂)
      (Prod.map (extendIntervalMap univPosEquiv) (extendIntervalMap univPosEquiv) z) := by
  rcases z with ⟨x, y⟩; simp only [Prod.map_apply, extend_univPos_trans]

private lemma prodMap_trans_univPos_symm
    (h₁ h₂ : ↥openIntervalPos.carrier ≃ᵐ ↥openIntervalPos.carrier)
    {w : ℝ × ℝ} (hw : w ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) :
    Prod.map (extendIntervalMap (h₁.trans univPosEquiv.symm))
      (extendIntervalMap (h₂.trans univPosEquiv.symm)) w =
    Prod.map (extendIntervalMap univPosEquiv.symm) (extendIntervalMap univPosEquiv.symm)
      (Prod.map (extendIntervalMap h₁) (extendIntervalMap h₂) w) := by
  rcases w with ⟨u, v⟩
  simp only [Prod.map_apply, extend_trans_univPos_symm _ hw.1, extend_trans_univPos_symm _ hw.2]

private lemma conj_univ_intervals (B : IntervalBijection) {A₁ A₂ B₁ B₂ : OpenInterval}
    (hA₁ : A₁ = openIntervalUniv) (hA₂ : A₂ = openIntervalUniv)
    (hB₁ : B₁ = openIntervalUniv) (hB₂ : B₂ = openIntervalUniv)
    (g₁ : ↥A₁.carrier ≃ᵐ ↥B.I₁.carrier) (g₂ : ↥A₂.carrier ≃ᵐ ↥B.I₂.carrier)
    (h₁ : ↥B.J₁.carrier ≃ᵐ ↥B₁.carrier) (h₂ : ↥B.J₂.carrier ≃ᵐ ↥B₂.carrier) :
    (B.conj g₁ g₂ h₁ h₂).I₁ = openIntervalUniv ∧ (B.conj g₁ g₂ h₁ h₂).I₂ = openIntervalUniv ∧
      (B.conj g₁ g₂ h₁ h₂).J₁ = openIntervalUniv ∧ (B.conj g₁ g₂ h₁ h₂).J₂ = openIntervalUniv := by
  subst hA₁ hA₂ hB₁ hB₂
  let C := B.conj g₁ g₂ h₁ h₂
  let φ : ℝ × ℝ → ℝ × ℝ := fun z ↦ Prod.map (extendIntervalMap h₁) (extendIntervalMap h₂)
    (B.toFun (Prod.map (extendIntervalMap g₁) (extendIntervalMap g₂) z))
  let ψ : ℝ × ℝ → ℝ × ℝ := fun w ↦ Prod.map (extendIntervalMap g₁.symm) (extendIntervalMap g₂.symm)
    (B.symm.toFun (Prod.map (extendIntervalMap h₁.symm) (extendIntervalMap h₂.symm) w))
  have hCφ : ∀ z : ℝ × ℝ, C.toFun z = φ z := fun z ↦
    B.conj_toFun g₁ g₂ h₁ h₂ (by simp only [openIntervalUniv_carrier, univ_prod_univ, mem_univ])
  have hψφ : ∀ z, ψ (φ z) = z := fun z ↦ by
    have hu : z ∈ openIntervalUniv.carrier ×ˢ openIntervalUniv.carrier := by
      simp only [openIntervalUniv_carrier, univ_prod_univ, mem_univ]
    have hz₁ : Prod.map (extendIntervalMap g₁) (extendIntervalMap g₂) z ∈
        B.I₁.carrier ×ˢ B.I₂.carrier :=
      ⟨extendIntervalMap_mem g₁ hu.1, extendIntervalMap_mem g₂ hu.2⟩
    dsimp only [ψ, φ]
    rw [prodMap_extend_symm h₁ h₂ (B.toFun_mem hz₁), B.symm_toFun_toFun hz₁,
      prodMap_extend_symm g₁ g₂ hu]
  have hφψ : ∀ w, φ (ψ w) = w := fun w ↦ by
    have hu : w ∈ openIntervalUniv.carrier ×ˢ openIntervalUniv.carrier := by
      simp only [openIntervalUniv_carrier, univ_prod_univ, mem_univ]
    have hw₁ : Prod.map (extendIntervalMap h₁.symm) (extendIntervalMap h₂.symm) w ∈
        B.J₁.carrier ×ˢ B.J₂.carrier :=
      ⟨extendIntervalMap_mem h₁.symm hu.1, extendIntervalMap_mem h₂.symm hu.2⟩
    have hw₂ : B.symm.toFun (Prod.map (extendIntervalMap h₁.symm) (extendIntervalMap h₂.symm) w) ∈
        B.I₁.carrier ×ˢ B.I₂.carrier := by
      simpa only [B.symm_J₁, B.symm_J₂] using
        B.symm.toFun_mem (by simpa only [B.symm_I₁, B.symm_I₂] using hw₁)
    dsimp only [φ, ψ]
    rw [prodMap_extend_apply_symm g₁ g₂ hw₂, B.toFun_symm_toFun hw₁,
      prodMap_extend_apply_symm h₁ h₂ hu]
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by rw [← hψφ a, ← hψφ b, hab]
  have hzero : ∀ z ∉ C.I₁.carrier ×ˢ C.I₂.carrier, φ z = (0, 0) := fun z hz ↦ by
    have hnr : z ∉ range (Subtype.val : ↥(C.I₁.carrier ×ˢ C.I₂.carrier) → ℝ × ℝ) :=
      fun ⟨⟨w, hw⟩, h⟩ ↦ hz (h ▸ hw)
    rw [← hCφ z, IntervalBijection.toFun_def, Function.extend_apply' _ _ _ hnr]
  have hnot_pair : ∀ (I : OpenInterval), (∀ x x', x ∉ I.carrier → x' ∉ I.carrier → x = x') →
      I = openIntervalUniv := fun I huniq ↦ by
    ext x; simp only [openIntervalUniv_carrier, mem_univ, iff_true]; by_contra hx
    obtain ⟨a, ha⟩ := I.nonempty; have hne : x ≠ a := fun h ↦ hx (h ▸ ha)
    rcases lt_or_gt_of_ne hne with hxa | hax
    · have hx' : x - 1 ∉ I.carrier := fun hm ↦
        hx (I.ordConnected.out hm ha ⟨by linarith, hxa.le⟩)
      linarith [huniq x (x - 1) hx hx']
    · have hx' : x + 1 ∉ I.carrier := fun hm ↦
        hx (I.ordConnected.out ha hm ⟨hax.le, by linarith⟩)
      linarith [huniq x (x + 1) hx hx']
  have hI₁ : C.I₁ = openIntervalUniv := hnot_pair C.I₁ fun x x' hx hx' ↦
    congrArg Prod.fst (hφ_inj ((hzero (x, 0) fun h ↦ hx h.1).trans
      (hzero (x', 0) fun h ↦ hx' h.1).symm))
  have hI₂ : C.I₂ = openIntervalUniv := hnot_pair C.I₂ fun y y' hy hy' ↦
    congrArg Prod.snd (hφ_inj ((hzero (0, y) fun h ↦ hy h.2).trans
      (hzero (0, y') fun h ↦ hy' h.2).symm))
  have hmemJ : ∀ w : ℝ × ℝ, w ∈ C.J₁.carrier ×ˢ C.J₂.carrier := fun w ↦ by
    rw [← hφψ w, ← hCφ (ψ w)]
    exact C.toFun_mem (by
      rw [hI₁, hI₂]; simp only [openIntervalUniv_carrier, univ_prod_univ, mem_univ])
  exact ⟨hI₁, hI₂, by ext u; simpa [openIntervalUniv_carrier] using (hmemJ (u, 0)).1,
    by ext v; simpa [openIntervalUniv_carrier] using (hmemJ (0, v)).2⟩

private lemma ipRelStep_conj_univ (B : IntervalBijection)
    (g₁ : ↥openIntervalUniv.carrier ≃ᵐ ↥B.I₁.carrier)
    (g₂ : ↥openIntervalUniv.carrier ≃ᵐ ↥B.I₂.carrier)
    (h₁ : ↥B.J₁.carrier ≃ᵐ ↥openIntervalUniv.carrier)
    (h₂ : ↥B.J₂.carrier ≃ᵐ ↥openIntervalUniv.carrier) :
    IPRelStep B (B.conj g₁ g₂ h₁ h₂) := by
  let U := B.conj g₁ g₂ h₁ h₂
  obtain ⟨h1, h2, h3, h4⟩ := conj_univ_intervals B rfl rfl rfl rfl g₁ g₂ h₁ h₂
  let U' := B.conj (castDom h1 g₁) (castDom h2 g₂) (castCod h3 h₁) (castCod h4 h₂)
  obtain ⟨h1', h2', h3', h4'⟩ := conj_univ_intervals B h1 h2 h3 h4
    (castDom h1 g₁) (castDom h2 g₂) (castCod h3 h₁) (castCod h4 h₂)
  have heq : U = U' := IntervalBijection.ext (h1.trans h1'.symm) (h2.trans h2'.symm)
    (h3.trans h3'.symm) (h4.trans h4'.symm) fun z _ ↦ by
      have hzU : z ∈ openIntervalUniv.carrier ×ˢ openIntervalUniv.carrier := by
        simp only [openIntervalUniv_carrier, univ_prod_univ, mem_univ]
      have hzU' : z ∈ U.I₁.carrier ×ˢ U.I₂.carrier := by rwa [h1, h2]
      rw [B.conj_toFun g₁ g₂ h₁ h₂ hzU, B.conj_toFun _ _ _ _ hzU',
        extend_castDom h1, extend_castDom h2, extend_castCod h3, extend_castCod h4]
  rw [ipRelStep_def]
  exact Or.inl ⟨castDom h1 g₁, castDom h2 g₂, castCod h3 h₁, castCod h4 h₂, heq⟩

private lemma ipEquiv_of_posConj (F Ftilde : IntervalBijection)
    (hI₁ : F.I₁ = openIntervalPos) (hI₂ : F.I₂ = openIntervalPos)
    (hJ₁ : F.J₁ = openIntervalPos) (hJ₂ : F.J₂ = openIntervalPos)
    (hI₁' : Ftilde.I₁ = openIntervalPos) (hI₂' : Ftilde.I₂ = openIntervalPos)
    (hJ₁' : Ftilde.J₁ = openIntervalPos) (hJ₂' : Ftilde.J₂ = openIntervalPos)
    (g₁ g₂ h₁ h₂ : ↥openIntervalPos.carrier ≃ᵐ ↥openIntervalPos.carrier)
    (hfun : ∀ z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0, Ftilde.toFun z =
      Prod.map (extendIntervalMap h₁) (extendIntervalMap h₂)
        (F.toFun (Prod.map (extendIntervalMap g₁) (extendIntervalMap g₂) z))) :
    IPEquiv F Ftilde := by
  let g₁F := castCod hI₁ (univPosEquiv.trans g₁); let g₂F := castCod hI₂ (univPosEquiv.trans g₂)
  let h₁F := castDom hJ₁ (h₁.trans univPosEquiv.symm)
  let h₂F := castDom hJ₂ (h₂.trans univPosEquiv.symm)
  let g₁T := castCod hI₁' univPosEquiv; let g₂T := castCod hI₂' univPosEquiv
  let h₁T := castDom hJ₁' univPosEquiv.symm; let h₂T := castDom hJ₂' univPosEquiv.symm
  let U₁ := F.conj g₁F g₂F h₁F h₂F; let U₂ := Ftilde.conj g₁T g₂T h₁T h₂T
  obtain ⟨u1, u2, u3, u4⟩ := conj_univ_intervals F rfl rfl rfl rfl g₁F g₂F h₁F h₂F
  obtain ⟨v1, v2, v3, v4⟩ := conj_univ_intervals Ftilde rfl rfl rfl rfl g₁T g₂T h₁T h₂T
  have heq : U₁ = U₂ := IntervalBijection.ext (u1.trans v1.symm) (u2.trans v2.symm)
    (u3.trans v3.symm) (u4.trans v4.symm) fun z _ ↦ by
      have hzU : z ∈ openIntervalUniv.carrier ×ˢ openIntervalUniv.carrier := by
        simp only [openIntervalUniv_carrier, univ_prod_univ, mem_univ]
      rw [F.conj_toFun _ _ _ _ hzU, Ftilde.conj_toFun _ _ _ _ hzU]
      simp only [g₁F, g₂F, h₁F, h₂F, g₁T, g₂T, h₁T, h₂T, extend_castCod, extend_castDom]
      have hw₀ : Prod.map (extendIntervalMap univPosEquiv) (extendIntervalMap univPosEquiv) z ∈
          openIntervalPos.carrier ×ˢ openIntervalPos.carrier := by
        rw [Prod.map_apply']
        exact ⟨extendIntervalMap_mem univPosEquiv (by simp [openIntervalUniv_carrier]),
          extendIntervalMap_mem univPosEquiv (by simp [openIntervalUniv_carrier])⟩
      have hz0 : Prod.map (extendIntervalMap univPosEquiv) (extendIntervalMap univPosEquiv) z ∈
          Ioi (0 : ℝ) ×ˢ Ioi 0 := by simpa only [openIntervalPos_carrier] using hw₀
      have hg : Prod.map (extendIntervalMap g₁) (extendIntervalMap g₂)
          (Prod.map (extendIntervalMap univPosEquiv) (extendIntervalMap univPosEquiv) z) ∈
          F.I₁.carrier ×ˢ F.I₂.carrier := by
        rw [hI₁, hI₂, Prod.map_apply']
        exact ⟨extendIntervalMap_mem g₁ hw₀.1, extendIntervalMap_mem g₂ hw₀.2⟩
      have hFz0 : F.toFun (Prod.map (extendIntervalMap g₁) (extendIntervalMap g₂)
          (Prod.map (extendIntervalMap univPosEquiv) (extendIntervalMap univPosEquiv) z)) ∈
          Ioi (0 : ℝ) ×ˢ Ioi 0 := by
        simpa only [hJ₁, hJ₂, openIntervalPos_carrier] using F.toFun_mem hg
      rw [prodMap_univPos_trans g₁ g₂ z, prodMap_trans_univPos_symm h₁ h₂ hFz0, ← hfun _ hz0]
  have hstep2 : IPRelStep U₂ Ftilde := ipRelStep_symm (ipRelStep_conj_univ Ftilde _ _ _ _)
  rw [← heq] at hstep2
  rw [ipEquiv_def]
  exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (ipRelStep_conj_univ F _ _ _ _))
    (Relation.ReflTransGen.single hstep2)

/-- IP-equivalence `H_I^{+,\alpha,\beta} \sim_{IP} \tilde{H}_I^{\alpha,\beta}`. -/
theorem ipEquiv_HIPlus_HtildeI {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IPEquiv (HIPlusPosIntervalBijection hα hβ) (HtildeIPosIntervalBijection hα hβ) := by
  refine ipEquiv_of_posConj _ _ (HIPlusPosIntervalBijection_I₁ hα hβ)
    (HIPlusPosIntervalBijection_I₂ hα hβ) (HIPlusPosIntervalBijection_J₁ hα hβ)
    (HIPlusPosIntervalBijection_J₂ hα hβ) rfl rfl rfl rfl
    posIdEquiv posIdEquiv (posInvScaleEquiv hα) (posInvScaleEquiv hβ) fun ⟨x, y⟩ hz ↦ ?_
  have hHI := HIPlus_mapsTo_IoiProd hα hβ hz
  rw [HtildeIPosIntervalBijection_toFun hα hβ hz, HtildeI_def]
  simp only [Prod.map_apply, extend_posId hz.1, extend_posId hz.2]
  rw [HIPlusPosIntervalBijection_toFun hα hβ hz, Prod.map_apply', Prod.map_apply',
    extend_posInvScale hα hHI.1, extend_posInvScale hβ hHI.2]

/-- IP-equivalence `H_{II}^{+,\alpha,\beta} \sim_{IP} \tilde{H}_{II}^{\alpha,\beta}`. -/
theorem ipEquiv_HIIPlus_HtildeII {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IPEquiv (HIIPlusPosIntervalBijection hα hβ) (HtildeIIPosIntervalBijection hα hβ) := by
  refine ipEquiv_of_posConj _ _ (HIIPlusPosIntervalBijection_I₁ hα hβ)
    (HIIPlusPosIntervalBijection_I₂ hα hβ) (HIIPlusPosIntervalBijection_J₁ hα hβ)
    (HIIPlusPosIntervalBijection_J₂ hα hβ) rfl rfl rfl rfl
    (posScaleEquiv (inv_pos.mpr hα)) (posScaleEquiv (inv_pos.mpr hβ)) posIdEquiv posIdEquiv
    fun ⟨x, y⟩ hz ↦ ?_
  have hz' : (scaleMap α⁻¹ x, scaleMap β⁻¹ y) ∈ Ioi 0 ×ˢ Ioi 0 :=
    mk_mem_prod (scaleMap_mapsTo_Ioi (inv_pos.mpr hα) hz.1)
      (scaleMap_mapsTo_Ioi (inv_pos.mpr hβ) hz.2)
  have hHII := HIIPlus_mapsTo_IoiProd hα hβ hz'
  rw [HtildeIIPosIntervalBijection_toFun hα hβ hz, HtildeII_def]
  simp only [Prod.map_apply, extend_posScale (inv_pos.mpr hα) hz.1,
    extend_posScale (inv_pos.mpr hβ) hz.2]
  rw [HIIPlusPosIntervalBijection_toFun hα hβ hz', Prod.map_apply',
    extend_posId hHII.1, extend_posId hHII.2, Prod.mk.eta]

/-- IP-equivalence `H_{II}^{+,\alpha^{-1},\beta^{-1}} \sim_{IP} \hat{H}_{II}^{\alpha,\beta}`.
-/
theorem ipEquiv_HIIPlus_HhatII {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hα' : 0 < α⁻¹ := inv_pos.mpr hα) (hβ' : 0 < β⁻¹ := inv_pos.mpr hβ) :
    IPEquiv (HIIPlusPosIntervalBijection hα' hβ') (HhatIIPosIntervalBijection hα hβ) := by
  refine ipEquiv_of_posConj _ _ (HIIPlusPosIntervalBijection_I₁ hα' hβ')
    (HIIPlusPosIntervalBijection_I₂ hα' hβ') (HIIPlusPosIntervalBijection_J₁ hα' hβ')
    (HIIPlusPosIntervalBijection_J₂ hα' hβ') rfl rfl rfl rfl (posScaleEquiv hα)
    (posScaleEquiv hβ) (posScaleEquiv hα') (posScaleEquiv hβ') fun ⟨x, y⟩ hz ↦ ?_
  have hz' : (scaleMap α x, scaleMap β y) ∈ Ioi 0 ×ˢ Ioi 0 :=
    mk_mem_prod (scaleMap_mapsTo_Ioi hα hz.1) (scaleMap_mapsTo_Ioi hβ hz.2)
  have hHII := HIIPlus_mapsTo_IoiProd hα' hβ' hz'
  rw [HhatIIPosIntervalBijection_toFun hα hβ hz, HhatII_def]
  simp only [Prod.map_apply, extend_posScale hα hz.1, extend_posScale hβ hz.2]
  rw [HIIPlusPosIntervalBijection_toFun hα' hβ' hz', Prod.map_apply', Prod.map_apply',
    extend_posScale hα' hHII.1, extend_posScale hβ' hHII.2]

/-- IP-equivalence `H_{III,A}^{\alpha,\beta} \sim_{IP} F_{\mathrm{GIG}}^{\alpha,\beta}`. -/
theorem ipEquiv_HIIIA_FGIG {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IPEquiv (HIIIAPosIntervalBijection hα hβ) (FGIGPosIntervalBijection hα hβ) := by
  refine ipEquiv_of_posConj _ _ (HIIIAPosIntervalBijection_I₁ hα hβ)
    (HIIIAPosIntervalBijection_I₂ hα hβ) (HIIIAPosIntervalBijection_J₁ hα hβ)
    (HIIIAPosIntervalBijection_J₂ hα hβ) rfl rfl rfl rfl
    posIdEquiv (posInvScaleEquiv hβ) (posInvScaleEquiv hα) posIdEquiv fun ⟨x, y⟩ hz ↦ ?_
  have hz' : (x, (invMap ∘ scaleMap β) y) ∈ Ioi 0 ×ˢ Ioi 0 :=
    mk_mem_prod hz.1 (invMap_mapsTo_Ioi (scaleMap_mapsTo_Ioi hβ hz.2))
  have hHIII := HIIIA_mapsTo_IoiProd hα hβ hz'
  rw [FGIGPosIntervalBijection_toFun hα hβ hz, thm_relation_vi hα hβ hz]
  simp only [Prod.map_apply, id_eq, extend_posId hz.1, extend_posInvScale hβ hz.2]
  rw [HIIIAPosIntervalBijection_toFun hα hβ hz', Prod.map_apply', Prod.map_apply',
    extend_posInvScale hα hHIII.1, extend_posId hHIII.2]; rfl

theorem HtildeI_hasIPProperty {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasIPProperty (HtildeIPosIntervalBijection hα hβ) :=
  (hasIPProperty_iff_of_ipEquiv (ipEquiv_HIPlus_HtildeI hα hβ)).mp (HIPlus_hasIPProperty hα hβ)

theorem HtildeII_hasIPProperty {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasIPProperty (HtildeIIPosIntervalBijection hα hβ) :=
  (hasIPProperty_iff_of_ipEquiv (ipEquiv_HIIPlus_HtildeII hα hβ)).mp (HIIPlus_hasIPProperty hα hβ)

theorem HhatII_hasIPProperty {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasIPProperty (HhatIIPosIntervalBijection hα hβ) :=
  (hasIPProperty_iff_of_ipEquiv (ipEquiv_HIIPlus_HhatII hα hβ)).mp
    (HIIPlus_hasIPProperty (inv_pos.mpr hα) (inv_pos.mpr hβ))

theorem FGIG_hasIPProperty {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasIPProperty (FGIGPosIntervalBijection hα hβ) :=
  (hasIPProperty_iff_of_ipEquiv (ipEquiv_HIIIA_FGIG hα hβ)).mp (HIIIA_hasIPProperty hα hβ)

/-! ### Part 3: Reductions of Detailed Balance and `IndepFun` (`cor:ip (i)–(v)`) -/

private lemma ae_mem_IoiProd {μ ν : Measure ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ)) (hν : ∀ᵐ y ∂ν, y ∈ Ioi (0 : ℝ)) :
    ∀ᵐ z ∂(μ.prod ν), z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0 :=
  (Measure.quasiMeasurePreserving_fst.ae hμ).and (Measure.quasiMeasurePreserving_snd.ae hν)

private lemma isProb_genBetaPrime (lam a b p q : ℝ)
    (h : (0 < p ∧ 0 < q ∧ -b < lam / 2 ∧ lam / 2 < a) ∨
      (p = 0 ∧ 0 < q ∧ -b < lam / 2 ∧ lam < 0)) :
    IsProbabilityMeasure (genBetaPrimeMeasure lam a b p q) :=
  (isProbabilityMeasure_genBetaPrimeMeasure_iff _ _ _ _ _).mpr <| by
    rcases h with h | h; exacts [Or.inl h, Or.inr (Or.inr h)]

private lemma isProb_kummer (lam a b p q : ℝ) (ha : 0 < a)
    (h : (0 < p ∧ 0 < q ∧ -b < lam / 2) ∨ (0 < p ∧ q = 0 ∧ 0 < lam) ∨
      (p = 0 ∧ 0 < q ∧ -b < lam / 2 ∧ lam < 0)) :
    IsProbabilityMeasure (kummerMeasure lam a b p q) :=
  (isProbabilityMeasure_kummerMeasure_iff _ _ _ _ _).mpr ⟨ha, h⟩

private lemma isProb_gig5 (lam a b p q : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hq : 0 < q) : IsProbabilityMeasure (gig5Measure lam a b p q) :=
  (isProbabilityMeasure_gig5Measure_iff _ _ _ _ _).mpr
    ⟨ha.le, hb.le, hp.le, hq.le, Or.inl ⟨mul_pos ha hp, mul_pos hb hq⟩⟩

private lemma genBetaPrime_wd (lam a b p q : ℝ) : genBetaPrimeMeasure lam a b p q =
    volume.withDensity (fun x ↦ ENNReal.ofReal (genBetaPrimePDFReal lam a b p q x)) :=
  (genBetaPrimeMeasure_eq_withDensity _ _ _ _ _).trans
    (congrArg _ (funext (genBetaPrimePDF_eq_ofReal _ _ _ _ _)))

private lemma kummer_wd (lam a b p q : ℝ) : kummerMeasure lam a b p q =
    volume.withDensity (fun x ↦ ENNReal.ofReal (kummerPDFReal lam a b p q x)) :=
  (kummerMeasure_eq_withDensity _ _ _ _ _).trans
    (congrArg _ (funext (kummerPDF_eq_ofReal _ _ _ _ _)))

private lemma gamma_wd (a r : ℝ) : gammaMeasure a r =
    volume.withDensity (fun x ↦ ENNReal.ofReal (gammaPDFReal a r x)) :=
  TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal a r

private lemma indepFun_of_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ × ℝ → ℝ × ℝ} (hFm : Measurable F)
    {μ ν μ' ν' : Measure ℝ} [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    {X Y : Ω → ℝ} (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hXY : IndepFun X Y P)
    (hmap : (μ.prod ν).map F = μ'.prod ν') :
    IndepFun (fun ω ↦ (F (X ω, Y ω)).1) (fun ω ↦ (F (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (F (X ω, Y ω)).1) μ' P ∧ HasLaw (fun ω ↦ (F (X ω, Y ω)).2) ν' P :=
  let ⟨hU, hV, hUV⟩ := (detailedBalance_iff_indepFun hFm hX hY hXY).mp hmap
  ⟨hUV, hU, hV⟩

private def clampPos (ε : ℝ) : ℝ := if 0 < ε then ε else 1
private lemma clampPos_pos (ε : ℝ) : 0 < clampPos ε := by
  change 0 < if 0 < ε then ε else 1; split_ifs with h <;> [exact h; exact one_pos]
private lemma clampPos_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, clampPos ε = ε :=
  eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ite_eq_left_iff.mpr fun h ↦ absurd hε h

private lemma tendsto_probMeasure_const {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {ρs : ℝ → ProbabilityMeasure ℝ} (h : ∀ᶠ ε in 𝓝[>] 0, (ρs ε : Measure ℝ) = μ₀) :
    Tendsto ρs (𝓝[>] 0) (𝓝 μ₀.toProbabilityMeasure) :=
  tendsto_const_nhds.congr' (h.mono fun _ hε ↦
    Subtype.ext (hε.trans (Measure.coe_toProbabilityMeasure _).symm).symm)

private lemma tendsto_zero_l1 (f : ℝ → ℝ) :
    Tendsto (fun _ : ℝ ↦ ∫ x, ‖f x - f x‖) (𝓝[>] 0) (𝓝 0) := by
  simp only [sub_self, norm_zero, integral_zero]; exact tendsto_const_nhds

private lemma detailedBalance_nhdsGT {μ₀ ν₀ μ'₀ ν'₀ : Measure ℝ}
    {μs νs μ's ν's : ℝ → Measure ℝ} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure μ'₀] [IsProbabilityMeasure ν'₀]
    (hμp : ∀ ε, 0 < ε → IsProbabilityMeasure (μs ε))
    (hνp : ∀ ε, 0 < ε → IsProbabilityMeasure (νs ε))
    (hμ'p : ∀ ε, 0 < ε → IsProbabilityMeasure (μ's ε))
    (hν'p : ∀ ε, 0 < ε → IsProbabilityMeasure (ν's ε))
    {f g : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hf : ∀ ε, 0 < ε → Integrable (f ε)) (hf₀ : Integrable f₀)
    (hg : ∀ ε, 0 < ε → Integrable (g ε)) (hg₀ : Integrable g₀)
    (hf_nn : ∀ ε x, 0 < ε → 0 ≤ f ε x) (hf₀_nn : ∀ x, 0 ≤ f₀ x)
    (hg_nn : ∀ ε y, 0 < ε → 0 ≤ g ε y) (hg₀_nn : ∀ y, 0 ≤ g₀ y)
    (hμs : ∀ ε, 0 < ε → μs ε = volume.withDensity fun x ↦ ENNReal.ofReal (f ε x))
    (hμ₀ : μ₀ = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
    (hνs : ∀ ε, 0 < ε → νs ε = volume.withDensity fun y ↦ ENNReal.ofReal (g ε y))
    (hν₀ : ν₀ = volume.withDensity fun y ↦ ENNReal.ofReal (g₀ y))
    (hf_lim : Tendsto (fun ε ↦ ∫ x, ‖f ε x - f₀ x‖) (𝓝[>] 0) (𝓝 0))
    (hg_lim : Tendsto (fun ε ↦ ∫ y, ‖g ε y - g₀ y‖) (𝓝[>] 0) (𝓝 0))
    (hμ' : ∀ ρs : ℝ → ProbabilityMeasure ℝ,
      (∀ᶠ ε in 𝓝[>] 0, (ρs ε : Measure ℝ) = μ's ε) →
      Tendsto ρs (𝓝[>] 0) (𝓝 μ'₀.toProbabilityMeasure))
    (hν' : ∀ ρs : ℝ → ProbabilityMeasure ℝ,
      (∀ᶠ ε in 𝓝[>] 0, (ρs ε : Measure ℝ) = ν's ε) →
      Tendsto ρs (𝓝[>] 0) (𝓝 ν'₀.toProbabilityMeasure))
    {F : ℝ → ℝ × ℝ → ℝ × ℝ} {F₀ : ℝ × ℝ → ℝ × ℝ}
    (hFm : ∀ ε, 0 < ε → Measurable (F ε)) (hF₀m : Measurable F₀)
    (hDB : ∀ ε, 0 < ε → ((μs ε).prod (νs ε)).map (F ε) = (μ's ε).prod (ν's ε))
    (hμ₀_ae : ∀ᵐ x ∂μ₀, x ∈ Ioi (0 : ℝ)) (hν₀_ae : ∀ᵐ y ∂ν₀, y ∈ Ioi (0 : ℝ))
    (hF_lim : ∀ z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0, Tendsto (fun ε ↦ F ε z) (𝓝[>] 0) (𝓝 (F₀ z))) :
    (μ₀.prod ν₀).map F₀ = μ'₀.prod ν'₀ := by
  let _ (ε : ℝ) := hμp _ (clampPos_pos ε); let _ (ε : ℝ) := hνp _ (clampPos_pos ε)
  let _ (ε : ℝ) := hμ'p _ (clampPos_pos ε); let _ (ε : ℝ) := hν'p _ (clampPos_pos ε)
  simpa only [Measure.coe_toProbabilityMeasure] using
    detailedBalance_of_tendsto_density_pointwise (m₁ := volume) (m₂ := volume)
      (μs := fun ε ↦ (μs (clampPos ε)).toProbabilityMeasure)
      (νs := fun ε ↦ (νs (clampPos ε)).toProbabilityMeasure)
      (μ's := fun ε ↦ (μ's (clampPos ε)).toProbabilityMeasure)
      (ν's := fun ε ↦ (ν's (clampPos ε)).toProbabilityMeasure)
      (μ₀ := μ₀.toProbabilityMeasure) (ν₀ := ν₀.toProbabilityMeasure)
      (μ'₀ := μ'₀.toProbabilityMeasure) (ν'₀ := ν'₀.toProbabilityMeasure)
      (fun ε ↦ hf _ (clampPos_pos ε)) hf₀ (fun ε ↦ hg _ (clampPos_pos ε)) hg₀
      (fun ε ↦ ae_of_all _ (hf_nn _ · (clampPos_pos ε))) (ae_of_all _ hf₀_nn)
      (fun ε ↦ ae_of_all _ (hg_nn _ · (clampPos_pos ε))) (ae_of_all _ hg₀_nn)
      (fun ε ↦ hμs _ (clampPos_pos ε)) hμ₀ (fun ε ↦ hνs _ (clampPos_pos ε)) hν₀
      (hf_lim.congr' (clampPos_ev.mono fun ε hε ↦ by dsimp only; rw [hε]))
      (hg_lim.congr' (clampPos_ev.mono fun ε hε ↦ by dsimp only; rw [hε]))
      (hμ' _ (clampPos_ev.mono fun ε hε ↦ by simp only [Measure.coe_toProbabilityMeasure, hε]))
      (hν' _ (clampPos_ev.mono fun ε hε ↦ by simp only [Measure.coe_toProbabilityMeasure, hε]))
      (fun ε ↦ hFm _ (clampPos_pos ε)) hF₀m
      (fun ε ↦ by simpa only [Measure.coe_toProbabilityMeasure] using hDB _ (clampPos_pos ε))
      ((ae_mem_IoiProd hμ₀_ae hν₀_ae).mono fun z hz ↦
        (hF_lim z hz).congr' (clampPos_ev.mono fun ε hε ↦ by dsimp only; rw [hε]))

private lemma map_comp_prodMap_left {μ ν : Measure ℝ} {F : ℝ × ℝ → ℝ × ℝ} {h₁ h₂ : ℝ → ℝ}
    (hFm : Measurable F) (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) :
    (μ.prod ν).map (fun z ↦ Prod.map h₁ h₂ (F z)) =
      ((μ.prod ν).map F).map (Prod.map h₁ h₂) :=
  (Measure.map_map (hh₁.prodMap hh₂) hFm).symm

private lemma map_comp_prodMap_right {μ ν : Measure ℝ} [SFinite ν] {F : ℝ × ℝ → ℝ × ℝ}
    {g₁ g₂ : ℝ → ℝ} (hFm : Measurable F) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    (μ.prod ν).map (fun z ↦ F (Prod.map g₁ g₂ z)) = ((μ.map g₁).prod (ν.map g₂)).map F := by
  change (μ.prod ν).map (F ∘ Prod.map g₁ g₂) = _
  rw [← Measure.map_map hFm (hg₁.prodMap hg₂), ← Measure.map_prod_map μ ν hg₁ hg₂]

private lemma map_prod_comp {μ ν : Measure ℝ} [SFinite ν] {F : ℝ × ℝ → ℝ × ℝ}
    {h₁ h₂ g₁ g₂ : ℝ → ℝ} (hFm : Measurable F) (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    (μ.prod ν).map (fun z ↦ Prod.map h₁ h₂ (F (Prod.map g₁ g₂ z))) =
      (((μ.map g₁).prod (ν.map g₂)).map F).map (Prod.map h₁ h₂) :=
  (map_comp_prodMap_left (hFm.comp (hg₁.prodMap hg₂)) hh₁ hh₂).trans
    (congrArg _ (map_comp_prodMap_right hFm hg₁ hg₂))

/-! #### Corollary `cor:ip (i)`: `\tilde{H}_I^{\alpha,\beta}` and `F_{\mathrm{Be}}^{+,\delta}` -/

/-- Corollary `cor:ip (i)` for `\tilde{H}_I^{\alpha,\beta}`, measure pushforward form
(note `0 < a, b` follow from `-\min\{a, b\} < \lambda / 2 < \min\{a, b\}`). -/
theorem cor_ip_i_HtildeI_map {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hmin1 : -min a b < lam / 2) (hmin2 : lam / 2 < min a b) :
    ((genBetaPrimeMeasure lam a b α 1).prod (genBetaPrimeMeasure (-lam) a b β 1)).map
        (HtildeI α β) =
      (genBetaPrimeMeasure lam b a α 1).prod (genBetaPrimeMeasure (-lam) b a β 1) := by
  have _ := isProb_genBetaPrime (-lam) a b α 1
    (Or.inl ⟨hα, one_pos, by linarith [min_le_right a b], by linarith [min_le_left a b]⟩)
  have _ := isProb_genBetaPrime lam a b β 1
    (Or.inl ⟨hβ, one_pos, (neg_le_neg (min_le_right a b)).trans_lt hmin1,
      hmin2.trans_le (min_le_left a b)⟩)
  rw [funext (HtildeI_def α β), map_comp_prodMap_left (measurable_HIPlus α β)
      (measurable_invMap.comp (measurable_scaleMap α))
      (measurable_invMap.comp (measurable_scaleMap β)),
    thm_ip_i_map hα hβ hmin1 hmin2,
    ← Measure.map_prod_map _ _ (measurable_invMap.comp (measurable_scaleMap α))
      (measurable_invMap.comp (measurable_scaleMap β)),
    ← Measure.map_map measurable_invMap (measurable_scaleMap α),
    ← Measure.map_map measurable_invMap (measurable_scaleMap β),
    map_scaleMap_genBetaPrimeMeasure (-lam) a b α 1 hα,
    map_scaleMap_genBetaPrimeMeasure lam a b β 1 hβ,
    div_self hα.ne', div_self hβ.ne', mul_one, mul_one,
    map_invMap_genBetaPrimeMeasure (-lam) a b 1 α,
    map_invMap_genBetaPrimeMeasure lam a b 1 β, neg_neg]

/-- Corollary `cor:ip (i)` for `F_{\mathrm{Be}}^{+,\delta}`, measure pushforward form under the
sharp parameter range `0 < \lambda / 2 < \min\{a, b\}` (note `0 < a, b` follow). -/
theorem cor_ip_i_FBeDeltaPlus_map {δ a b lam : ℝ} (hδ : 0 < δ)
    (hlam_pos : 0 < lam / 2) (hlam_lt : lam / 2 < min a b) :
    ((genBetaPrimeMeasure lam a b δ 1).prod (genBetaPrimeMeasure (-lam) a b 0 1)).map
        (FBeDeltaPlus δ) =
      (genBetaPrimeMeasure lam b a δ 1).prod (genBetaPrimeMeasure (-lam) b a 0 1) := by
  have hla : lam / 2 < a := hlam_lt.trans_le (min_le_left a b)
  have hlb : lam / 2 < b := hlam_lt.trans_le (min_le_right a b)
  have hmin1 : -min a b < lam / 2 := (neg_lt_zero.mpr (hlam_pos.trans hlam_lt)).trans hlam_pos
  have hneg : -lam < 0 := by linarith
  have _ := isProb_genBetaPrime lam a b δ 1 (Or.inl ⟨hδ, one_pos, by linarith, hla⟩)
  have _ := isProb_genBetaPrime (-lam) a b 0 1 (Or.inr ⟨rfl, one_pos, by linarith, hneg⟩)
  have _ := isProb_genBetaPrime lam b a δ 1 (Or.inl ⟨hδ, one_pos, by linarith, hlb⟩)
  have _ := isProb_genBetaPrime (-lam) b a 0 1 (Or.inr ⟨rfl, one_pos, by linarith, hneg⟩)
  refine detailedBalance_nhdsGT (fun _ _ ↦ inferInstance)
    (fun β hβ ↦ isProb_genBetaPrime (-lam) a b β 1 (Or.inl ⟨hβ, one_pos, by linarith, by linarith⟩))
    (fun _ _ ↦ inferInstance)
    (fun β hβ ↦ isProb_genBetaPrime (-lam) b a β 1 (Or.inl ⟨hβ, one_pos, by linarith, by linarith⟩))
    (fun _ _ ↦ integrable_genBetaPrimePDFReal _ _ _ _ _) (integrable_genBetaPrimePDFReal _ _ _ _ _)
    (fun _ _ ↦ integrable_genBetaPrimePDFReal _ _ _ _ _) (integrable_genBetaPrimePDFReal _ _ _ _ _)
    (fun _ x _ ↦ genBetaPrimePDFReal_nonneg _ _ _ _ _ x) (genBetaPrimePDFReal_nonneg _ _ _ _ _)
    (fun _ y _ ↦ genBetaPrimePDFReal_nonneg _ _ _ _ _ y) (genBetaPrimePDFReal_nonneg _ _ _ _ _)
    (fun _ _ ↦ genBetaPrime_wd _ _ _ _ _) (genBetaPrime_wd _ _ _ _ _)
    (fun _ _ ↦ genBetaPrime_wd _ _ _ _ _) (genBetaPrime_wd _ _ _ _ _) (tendsto_zero_l1 _)
    (tendsto_l1_genBetaPrimePDFReal_nhdsGT_zero_left (-lam) a b 1 hneg (by linarith)
      (by linarith) one_pos)
    (fun _ ↦ tendsto_probMeasure_const)
    (fun _ hu ↦ tendsto_probMeasure_genBetaPrimeMeasure_nhdsGT_zero_left tendsto_id hneg
      (by linarith) (by linarith) one_pos hu (Measure.coe_toProbabilityMeasure _))
    (fun β _ ↦ measurable_HtildeI δ β) (measurable_FBeDeltaPlus δ)
    (fun β hβ ↦ cor_ip_i_HtildeI_map hδ hβ hmin1 hlam_lt)
    (ae_mem_Ioi_genBetaPrimeMeasure _ _ _ _ _) (ae_mem_Ioi_genBetaPrimeMeasure _ _ _ _ _)
    fun _ hz ↦ tendsto_HtildeI_nhdsGT_FBeDeltaPlus hδ hz

/-- Corollary `cor:ip (i)` for `F_{\mathrm{Be}}^{+,\delta}` in terms of `betaPrimeDeltaMeasure`
and `TauCeti.Probability.betaPrimeMeasure`. -/
theorem cor_ip_i_FBeDeltaPlus_betaPrimeDelta_map {δ a b lam : ℝ} (hδ : 0 < δ)
    (hlam_pos : 0 < lam / 2) (hlam_lt : lam / 2 < min a b) :
    ((betaPrimeDeltaMeasure (b + lam / 2) (a - lam / 2) (-a - lam / 2) δ).prod
        (TauCeti.Probability.betaPrimeMeasure (b - lam / 2) lam)).map (FBeDeltaPlus δ) =
      (betaPrimeDeltaMeasure (a + lam / 2) (b - lam / 2) (-b - lam / 2) δ).prod
        (TauCeti.Probability.betaPrimeMeasure (a - lam / 2) lam) := by
  simpa only [genBetaPrimeMeasure_eq_betaPrimeDeltaMeasure hδ, genBetaPrimeMeasure_zero_one,
    neg_div, ← sub_eq_add_neg, neg_neg] using cor_ip_i_FBeDeltaPlus_map hδ hlam_pos hlam_lt

/-- Corollary `cor:ip (i)` for `F_{\mathrm{Be}}^{+,\delta}`, random-variable `IndepFun` form. -/
theorem cor_ip_i_FBeDeltaPlus_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {δ a b lam : ℝ} (hδ : 0 < δ)
    (hlam_pos : 0 < lam / 2) (hlam_lt : lam / 2 < min a b) {X Y : Ω → ℝ}
    (hX : HasLaw X (betaPrimeDeltaMeasure (b + lam / 2) (a - lam / 2) (-a - lam / 2) δ) P)
    (hY : HasLaw Y (TauCeti.Probability.betaPrimeMeasure (b - lam / 2) lam) P)
    (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (FBeDeltaPlus δ (X ω, Y ω)).1)
        (fun ω ↦ (FBeDeltaPlus δ (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (FBeDeltaPlus δ (X ω, Y ω)).1)
        (betaPrimeDeltaMeasure (a + lam / 2) (b - lam / 2) (-b - lam / 2) δ) P ∧
      HasLaw (fun ω ↦ (FBeDeltaPlus δ (X ω, Y ω)).2)
        (TauCeti.Probability.betaPrimeMeasure (a - lam / 2) lam) P := by
  have _ := hlam_pos.trans (hlam_lt.trans_le (min_le_left a b))
  have _ : IsProbabilityMeasure
      (betaPrimeDeltaMeasure (a + lam / 2) (b - lam / 2) (-b - lam / 2) δ) :=
    isProbabilityMeasure_betaPrimeDeltaMeasure (by linarith)
      (sub_pos.mpr (hlam_lt.trans_le (min_le_right a b))) hδ
  have _ : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure (a - lam / 2) lam) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure
      (sub_pos.mpr (hlam_lt.trans_le (min_le_left a b))) (by linarith)
  exact indepFun_of_map (measurable_FBeDeltaPlus δ) hX hY hXY
    (cor_ip_i_FBeDeltaPlus_betaPrimeDelta_map hδ hlam_pos hlam_lt)

/-! #### Corollary `cor:ip (ii)`: `\tilde{H}_{II}^{\alpha,\beta}` and `F_{\mathrm{K-Ga},A}^+` -/

/-- Corollary `cor:ip (ii)` for `\tilde{H}_{II}^{\alpha,\beta}`, measure pushforward form
(note `0 < b` follows from `-b < \lambda / 2 < b`). -/
theorem cor_ip_ii_HtildeII_map {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a)
    (hlam1 : -b < lam / 2) (hlam2 : lam / 2 < b) :
    ((kummerMeasure lam a b 1 α).prod (kummerMeasure (-lam) a b 1 β)).map (HtildeII α β) =
      (kummerMeasure (-lam) a b α 1).prod (kummerMeasure lam a b β 1) := by
  have _ := isProb_kummer lam a b 1 α ha (Or.inl ⟨one_pos, hα, hlam1⟩)
  have _ := isProb_kummer (-lam) a b 1 β ha (Or.inl ⟨one_pos, hβ, by linarith⟩)
  rw [funext (HtildeII_def α β), map_comp_prodMap_right (measurable_HIIPlus α β)
      (measurable_scaleMap α⁻¹) (measurable_scaleMap β⁻¹),
    map_scaleMap_kummerMeasure lam a b 1 α (inv_pos.mpr hα),
    map_scaleMap_kummerMeasure (-lam) a b 1 β (inv_pos.mpr hβ)]
  simp only [div_inv_eq_mul, one_mul, inv_mul_cancel₀ hα.ne', inv_mul_cancel₀ hβ.ne']
  exact thm_ip_ii_map hα hβ ha hlam1 hlam2

/-- Corollary `cor:ip (ii)` for `F_{\mathrm{K-Ga},A}^+`, measure pushforward form
(note `0 < b` follows from `\lambda < 0` and `-b < \lambda / 2`). -/
theorem cor_ip_ii_FKGaAPlus_map {a b lam : ℝ} (ha : 0 < a) (hlam_neg : lam < 0)
    (hb : -b < lam / 2) :
    ((kummerMeasure lam a b 1 1).prod (kummerMeasure (-lam) a b 1 0)).map FKGaAPlus =
      (kummerMeasure (-lam) a b 1 1).prod (kummerMeasure lam a b 0 1) := by
  have hlam_lt : lam / 2 < b := by linarith
  have _ := isProb_kummer lam a b 1 1 ha (Or.inl ⟨one_pos, one_pos, hb⟩)
  have _ := isProb_kummer (-lam) a b 1 0 ha (Or.inr (Or.inl ⟨one_pos, rfl, by linarith⟩))
  have _ := isProb_kummer (-lam) a b 1 1 ha (Or.inl ⟨one_pos, one_pos, by linarith⟩)
  have _ := isProb_kummer lam a b 0 1 ha (Or.inr (Or.inr ⟨rfl, one_pos, hb, hlam_neg⟩))
  refine detailedBalance_nhdsGT (fun _ _ ↦ inferInstance)
    (fun β hβ ↦ isProb_kummer (-lam) a b 1 β ha (Or.inl ⟨one_pos, hβ, by linarith⟩))
    (fun _ _ ↦ inferInstance)
    (fun β hβ ↦ isProb_kummer lam a b β 1 ha (Or.inl ⟨hβ, one_pos, hb⟩))
    (fun _ _ ↦ integrable_kummerPDFReal _ _ _ _ _) (integrable_kummerPDFReal _ _ _ _ _)
    (fun _ _ ↦ integrable_kummerPDFReal _ _ _ _ _) (integrable_kummerPDFReal _ _ _ _ _)
    (fun _ x _ ↦ kummerPDFReal_nonneg _ _ _ _ _ x) (kummerPDFReal_nonneg _ _ _ _ _)
    (fun _ y _ ↦ kummerPDFReal_nonneg _ _ _ _ _ y) (kummerPDFReal_nonneg _ _ _ _ _)
    (fun _ _ ↦ kummer_wd _ _ _ _ _) (kummer_wd _ _ _ _ _)
    (fun _ _ ↦ kummer_wd _ _ _ _ _) (kummer_wd _ _ _ _ _) (tendsto_zero_l1 _)
    (tendsto_l1_kummerPDFReal_nhdsGT_zero_right (-lam) a b 1 (neg_pos.mpr hlam_neg) ha
      one_pos (by linarith))
    (fun _ ↦ tendsto_probMeasure_const)
    (fun _ hu ↦ tendsto_probMeasure_kummerMeasure_nhdsGT_zero_left tendsto_id hlam_neg ha one_pos
      hb hu (Measure.coe_toProbabilityMeasure _))
    (fun β _ ↦ measurable_HtildeII 1 β) measurable_FKGaAPlus
    (fun β hβ ↦ cor_ip_ii_HtildeII_map one_pos hβ ha hb hlam_lt)
    (ae_mem_Ioi_kummerMeasure _ _ _ _ _) (ae_mem_Ioi_kummerMeasure _ _ _ _ _)
    fun _ hz ↦ tendsto_HtildeII_nhdsGT_FKGaAPlus hz

/-- Corollary `cor:ip (ii)` for `F_{\mathrm{K-Ga},A}^+` in terms of `kummerTypeTwoMeasure`,
`gammaMeasure`, and `TauCeti.Probability.betaPrimeMeasure`. -/
theorem cor_ip_ii_FKGaAPlus_classical_map {a b lam : ℝ} (ha : 0 < a) (hlam_neg : lam < 0)
    (hb : -b < lam / 2) :
    ((kummerTypeTwoMeasure (b + lam / 2) (-lam) a).prod (gammaMeasure (-lam) a)).map FKGaAPlus =
      (kummerTypeTwoMeasure (b - lam / 2) lam a).prod
        (TauCeti.Probability.betaPrimeMeasure (b + lam / 2) (-lam)) := by
  have h := cor_ip_ii_FKGaAPlus_map ha hlam_neg hb
  have h1 := kummerMeasure_eq_kummerTypeTwoMeasure (lam := lam) (b := b) ha zero_le_one
  have h2 := kummerMeasure_eq_kummerTypeTwoMeasure (lam := -lam) (b := b) ha zero_le_one
  have h3 := kummerMeasure_p_zero (lam := -lam) b (neg_pos.mpr hlam_neg) ha one_pos
  have h4 := kummerMeasure_zero_one (lam := lam) (b := b) ha
  simp only [mul_one, neg_div, ← sub_eq_add_neg, neg_neg] at h1 h2 h3 h4
  rwa [h1, h2, h3, h4] at h

/-- Corollary `cor:ip (ii)` for `F_{\mathrm{K-Ga},A}^+`, random-variable `IndepFun` form. -/
theorem cor_ip_ii_FKGaAPlus_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b lam : ℝ} (ha : 0 < a) (hlam_neg : lam < 0) (hb : -b < lam / 2)
    {X Y : Ω → ℝ} (hX : HasLaw X (kummerTypeTwoMeasure (b + lam / 2) (-lam) a) P)
    (hY : HasLaw Y (gammaMeasure (-lam) a) P) (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (FKGaAPlus (X ω, Y ω)).1) (fun ω ↦ (FKGaAPlus (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (FKGaAPlus (X ω, Y ω)).1) (kummerTypeTwoMeasure (b - lam / 2) lam a) P ∧
      HasLaw (fun ω ↦ (FKGaAPlus (X ω, Y ω)).2)
        (TauCeti.Probability.betaPrimeMeasure (b + lam / 2) (-lam)) P := by
  have _ : IsProbabilityMeasure (kummerTypeTwoMeasure (b - lam / 2) lam a) :=
    isProbabilityMeasure_kummerTypeTwoMeasure lam (by linarith) ha
  have _ : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure (b + lam / 2) (-lam)) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure (by linarith) (neg_pos.mpr hlam_neg)
  exact indepFun_of_map measurable_FKGaAPlus hX hY hXY
    (cor_ip_ii_FKGaAPlus_classical_map ha hlam_neg hb)

/-! #### Corollary `cor:ip (iii)`: `\hat{H}_{II}^{\alpha,\beta}` and `F_{\mathrm{K-Ga},B}^+` -/

/-- Corollary `cor:ip (iii)` for `\hat{H}_{II}^{\alpha,\beta}`, measure pushforward form
(note `0 < b` follows from `-b < \lambda / 2 < b`). -/
theorem cor_ip_iii_HhatII_map {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a)
    (hlam1 : -b < lam / 2) (hlam2 : lam / 2 < b) :
    ((kummerMeasure lam a b 1 α⁻¹).prod (kummerMeasure (-lam) a b 1 β⁻¹)).map (HhatII α β) =
      (kummerMeasure (-lam) a b 1 α⁻¹).prod (kummerMeasure lam a b 1 β⁻¹) := by
  have _ := isProb_kummer lam a b 1 α⁻¹ ha (Or.inl ⟨one_pos, inv_pos.mpr hα, hlam1⟩)
  have _ := isProb_kummer (-lam) a b 1 β⁻¹ ha (Or.inl ⟨one_pos, inv_pos.mpr hβ, by linarith⟩)
  have _ := isProb_kummer (-lam) a b α⁻¹ 1 ha (Or.inl ⟨inv_pos.mpr hα, one_pos, by linarith⟩)
  have _ := isProb_kummer lam a b β⁻¹ 1 ha (Or.inl ⟨inv_pos.mpr hβ, one_pos, hlam1⟩)
  rw [funext (HhatII_def α β),
    map_prod_comp (measurable_HIIPlus α⁻¹ β⁻¹) (measurable_scaleMap α⁻¹)
      (measurable_scaleMap β⁻¹) (measurable_scaleMap α) (measurable_scaleMap β),
    map_scaleMap_kummerMeasure lam a b 1 α⁻¹ hα,
    map_scaleMap_kummerMeasure (-lam) a b 1 β⁻¹ hβ,
    mul_inv_cancel₀ hα.ne', mul_inv_cancel₀ hβ.ne', one_div, one_div,
    thm_ip_ii_map (inv_pos.mpr hα) (inv_pos.mpr hβ) ha hlam1 hlam2,
    ← Measure.map_prod_map _ _ (measurable_scaleMap α⁻¹) (measurable_scaleMap β⁻¹),
    map_scaleMap_kummerMeasure (-lam) a b α⁻¹ 1 (inv_pos.mpr hα),
    map_scaleMap_kummerMeasure lam a b β⁻¹ 1 (inv_pos.mpr hβ),
    div_self (inv_pos.mpr hα).ne', div_self (inv_pos.mpr hβ).ne', mul_one, mul_one]

/-- Corollary `cor:ip (iii)` for `F_{\mathrm{K-Ga},B}^+ = F_{\mathrm{K-Ga},B}`, measure pushforward
form (note `0 < b` follows from `-b < \lambda / 2 < b`). -/
theorem cor_ip_iii_FKGaB_map {a b lam : ℝ} (ha : 0 < a)
    (hlam1 : -b < lam / 2) (hlam2 : lam / 2 < b) :
    ((kummerMeasure lam a b 1 1).prod (gammaMeasure (b - lam / 2) a)).map FKGaB =
      (kummerMeasure (-lam) a b 1 1).prod (gammaMeasure (b + lam / 2) a) := by
  have hm1 : 0 < b - lam / 2 := by linarith
  have hp1 : 0 < b + lam / 2 := by linarith
  have _ := isProb_kummer lam a b 1 1 ha (Or.inl ⟨one_pos, one_pos, hlam1⟩)
  have _ := isProbabilityMeasure_gammaMeasure hm1 ha
  have _ := isProb_kummer (-lam) a b 1 1 ha (Or.inl ⟨one_pos, one_pos, by linarith⟩)
  have _ := isProbabilityMeasure_gammaMeasure hp1 ha
  have hL1 : Tendsto (fun β ↦ ∫ x, ‖kummerPDFReal (-lam) a b 1 β⁻¹ x -
      gammaPDFReal (b - lam / 2) a x‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_div, ← sub_eq_add_neg, mul_one] using
      tendsto_l1_kummerPDFReal_inv_nhdsGT_gammaPDFReal (-lam) a b 1 ha one_pos (by linarith)
  refine detailedBalance_nhdsGT (fun _ _ ↦ inferInstance)
    (fun β hβ ↦ isProb_kummer (-lam) a b 1 β⁻¹ ha (Or.inl ⟨one_pos, inv_pos.mpr hβ, by linarith⟩))
    (fun _ _ ↦ inferInstance)
    (fun β hβ ↦ isProb_kummer lam a b 1 β⁻¹ ha (Or.inl ⟨one_pos, inv_pos.mpr hβ, hlam1⟩))
    (fun _ _ ↦ integrable_kummerPDFReal _ _ _ _ _) (integrable_kummerPDFReal _ _ _ _ _)
    (fun _ _ ↦ integrable_kummerPDFReal _ _ _ _ _)
    (TauCeti.Probability.integrable_gammaPDFReal hm1 ha)
    (fun _ x _ ↦ kummerPDFReal_nonneg _ _ _ _ _ x) (kummerPDFReal_nonneg _ _ _ _ _)
    (fun _ y _ ↦ kummerPDFReal_nonneg _ _ _ _ _ y) (ProbabilityTheory.gammaPDFReal_nonneg hm1 ha)
    (fun _ _ ↦ kummer_wd _ _ _ _ _) (kummer_wd _ _ _ _ _) (fun _ _ ↦ kummer_wd _ _ _ _ _)
    (gamma_wd _ _) (tendsto_zero_l1 _) hL1 (fun _ ↦ tendsto_probMeasure_const)
    (fun _ hu ↦ tendsto_probMeasure_kummerMeasure_inv_nhdsGT_gammaMeasure tendsto_id ha one_pos
      hlam1 hu (by simp only [Measure.coe_toProbabilityMeasure, mul_one]))
    (fun β _ ↦ measurable_HhatII 1 β) measurable_FKGaB
    (fun β hβ ↦ by simpa only [inv_one] using cor_ip_iii_HhatII_map one_pos hβ ha hlam1 hlam2)
    (ae_mem_Ioi_kummerMeasure _ _ _ _ _) (TauCeti.Probability.ae_pos_gammaMeasure _ _)
    fun _ hz ↦ tendsto_HhatII_nhdsGT_FKGaBPlus hz

/-- Corollary `cor:ip (iii)` for `F_{\mathrm{K-Ga},B}` in terms of `kummerTypeTwoMeasure` and
`gammaMeasure`. -/
theorem cor_ip_iii_FKGaB_classical_map {a b lam : ℝ} (ha : 0 < a)
    (hlam1 : -b < lam / 2) (hlam2 : lam / 2 < b) :
    ((kummerTypeTwoMeasure (b + lam / 2) (-lam) a).prod (gammaMeasure (b - lam / 2) a)).map
        FKGaB =
      (kummerTypeTwoMeasure (b - lam / 2) lam a).prod (gammaMeasure (b + lam / 2) a) := by
  have h := cor_ip_iii_FKGaB_map ha hlam1 hlam2
  have h1 := kummerMeasure_eq_kummerTypeTwoMeasure (lam := lam) (b := b) ha zero_le_one
  have h2 := kummerMeasure_eq_kummerTypeTwoMeasure (lam := -lam) (b := b) ha zero_le_one
  simp only [mul_one, neg_div, ← sub_eq_add_neg, neg_neg] at h1 h2
  rwa [h1, h2] at h

/-- Corollary `cor:ip (iii)` for `F_{\mathrm{K-Ga},B}`, random-variable `IndepFun` form. -/
theorem cor_ip_iii_FKGaB_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b lam : ℝ} (ha : 0 < a)
    (hlam1 : -b < lam / 2) (hlam2 : lam / 2 < b) {X Y : Ω → ℝ}
    (hX : HasLaw X (kummerTypeTwoMeasure (b + lam / 2) (-lam) a) P)
    (hY : HasLaw Y (gammaMeasure (b - lam / 2) a) P) (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (FKGaB (X ω, Y ω)).1) (fun ω ↦ (FKGaB (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (FKGaB (X ω, Y ω)).1) (kummerTypeTwoMeasure (b - lam / 2) lam a) P ∧
      HasLaw (fun ω ↦ (FKGaB (X ω, Y ω)).2) (gammaMeasure (b + lam / 2) a) P := by
  have _ : IsProbabilityMeasure (kummerTypeTwoMeasure (b - lam / 2) lam a) :=
    isProbabilityMeasure_kummerTypeTwoMeasure lam (by linarith) ha
  have _ : IsProbabilityMeasure (gammaMeasure (b + lam / 2) a) :=
    isProbabilityMeasure_gammaMeasure (by linarith) ha
  exact indepFun_of_map measurable_FKGaB hX hY hXY
    (cor_ip_iii_FKGaB_classical_map ha hlam1 hlam2)

/-! #### Corollary `cor:ip (iv)`: `\tilde{F}_{\mathrm{K-Ga},A}^\varepsilon` and `F_{\mathrm{Ga}}^+`
-/

/-- Corollary `cor:ip (iv)` for `\tilde{F}_{\mathrm{K-Ga},A}^\varepsilon`, measure pushforward
form (note `0 < b` follows from `\lambda < 0` and `-b < \lambda / 2`). -/
theorem cor_ip_iv_FKGaATilde_map {ε a b lam : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hlam_neg : lam < 0) (hb : -b < lam / 2) :
    ((kummerMeasure lam a b ε ε⁻¹).prod (kummerMeasure (-lam) a b ε 0)).map (FKGaATilde ε) =
      (kummerMeasure (-lam) a b ε ε⁻¹).prod (kummerMeasure lam a b 0 1) := by
  have _ := isProb_kummer lam a b ε ε⁻¹ ha (Or.inl ⟨hε, inv_pos.mpr hε, hb⟩)
  have _ := isProb_kummer (-lam) a b ε 0 ha (Or.inr (Or.inl ⟨hε, rfl, by linarith⟩))
  have _ := isProb_kummer (-lam) a b 1 1 ha (Or.inl ⟨one_pos, one_pos, by linarith⟩)
  have _ := isProb_kummer lam a b 0 1 ha (Or.inr (Or.inr ⟨rfl, one_pos, hb, hlam_neg⟩))
  rw [funext (FKGaATilde_def ε),
    map_prod_comp measurable_FKGaAPlus (measurable_scaleMap ε⁻¹) measurable_id
      (measurable_scaleMap ε) (measurable_scaleMap ε),
    map_scaleMap_kummerMeasure lam a b ε ε⁻¹ hε,
    map_scaleMap_kummerMeasure (-lam) a b ε 0 hε,
    div_self hε.ne', mul_inv_cancel₀ hε.ne', mul_zero,
    cor_ip_ii_FKGaAPlus_map ha hlam_neg hb,
    ← Measure.map_prod_map _ _ (measurable_scaleMap ε⁻¹) measurable_id,
    map_scaleMap_kummerMeasure (-lam) a b 1 1 (inv_pos.mpr hε),
    Measure.map_id, div_inv_eq_mul, one_mul, mul_one]

/-- Corollary `cor:ip (iv)` for `F_{\mathrm{Ga}}^+ = F_{\mathrm{Ga}}`, measure pushforward form
(note `0 < b` follows from `\lambda < 0` and `-b < \lambda / 2`). -/
theorem cor_ip_iv_FGaPlus_map {a b lam : ℝ} (ha : 0 < a) (hlam_neg : lam < 0)
    (hb : -b < lam / 2) :
    ((gammaMeasure (b + lam / 2) a).prod (kummerMeasure (-lam) a b 1 0)).map FGaPlus =
      (gammaMeasure (b - lam / 2) a).prod (kummerMeasure lam a b 0 1) := by
  have hp1 : 0 < b + lam / 2 := by linarith
  have hm1 : 0 < b - lam / 2 := by linarith
  have hmul (s q ε : ℝ) (hε : 0 < ε) : kummerMeasure s (a / ε) b ε q = kummerMeasure s a b 1 q :=
    (kummerMeasure_mul_left s (a / ε) b ε q hε).symm.trans
      (by rw [div_mul_cancel₀ _ hε.ne', div_self hε.ne'])
  have _ := isProb_kummer (-lam) a b 1 0 ha (Or.inr (Or.inl ⟨one_pos, rfl, by linarith⟩))
  have _ := isProbabilityMeasure_gammaMeasure hp1 ha
  have _ := isProbabilityMeasure_gammaMeasure hm1 ha
  have _ := isProb_kummer lam a b 0 1 ha (Or.inr (Or.inr ⟨rfl, one_pos, hb, hlam_neg⟩))
  have hDB : ∀ ε, 0 < ε →
      ((kummerMeasure lam a b 1 ε⁻¹).prod (kummerMeasure (-lam) a b 1 0)).map (FKGaATilde ε) =
        (kummerMeasure (-lam) a b 1 ε⁻¹).prod (kummerMeasure lam a b 0 1) := fun ε hε ↦ by
    have hc := cor_ip_iv_FKGaATilde_map hε (div_pos ha hε) hlam_neg hb
    rwa [hmul lam ε⁻¹ ε hε, hmul (-lam) 0 ε hε, hmul (-lam) ε⁻¹ ε hε,
      kummerMeasure_zero_one (div_pos ha hε), ← kummerMeasure_zero_one ha] at hc
  have hL1 : Tendsto (fun ε ↦ ∫ x, ‖kummerPDFReal lam a b 1 ε⁻¹ x -
      gammaPDFReal (b + lam / 2) a x‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_one] using
      tendsto_l1_kummerPDFReal_inv_nhdsGT_gammaPDFReal lam a b 1 ha one_pos hb
  refine detailedBalance_nhdsGT
    (fun ε hε ↦ isProb_kummer lam a b 1 ε⁻¹ ha (Or.inl ⟨one_pos, inv_pos.mpr hε, hb⟩))
    (fun _ _ ↦ inferInstance)
    (fun ε hε ↦ isProb_kummer (-lam) a b 1 ε⁻¹ ha (Or.inl ⟨one_pos, inv_pos.mpr hε, by linarith⟩))
    (fun _ _ ↦ inferInstance) (fun _ _ ↦ integrable_kummerPDFReal _ _ _ _ _)
    (TauCeti.Probability.integrable_gammaPDFReal hp1 ha)
    (fun _ _ ↦ integrable_kummerPDFReal _ _ _ _ _) (integrable_kummerPDFReal _ _ _ _ _)
    (fun _ x _ ↦ kummerPDFReal_nonneg _ _ _ _ _ x) (ProbabilityTheory.gammaPDFReal_nonneg hp1 ha)
    (fun _ y _ ↦ kummerPDFReal_nonneg _ _ _ _ _ y) (kummerPDFReal_nonneg _ _ _ _ _)
    (fun _ _ ↦ kummer_wd _ _ _ _ _) (gamma_wd _ _) (fun _ _ ↦ kummer_wd _ _ _ _ _)
    (kummer_wd _ _ _ _ _) hL1 (tendsto_zero_l1 _)
    (fun _ hu ↦ tendsto_probMeasure_kummerMeasure_inv_nhdsGT_gammaMeasure tendsto_id ha one_pos
      (by linarith) hu (by simp only [Measure.coe_toProbabilityMeasure, mul_one, neg_div,
        ← sub_eq_add_neg]))
    (fun _ ↦ tendsto_probMeasure_const) (fun ε _ ↦ measurable_FKGaATilde ε) measurable_FGa hDB
    (TauCeti.Probability.ae_pos_gammaMeasure _ _) (ae_mem_Ioi_kummerMeasure _ _ _ _ _)
    fun _ hz ↦ tendsto_FKGaATilde_nhdsGT_FGaPlus hz

/-- Corollary `cor:ip (iv)` for `F_{\mathrm{Ga}}^+ = F_{\mathrm{Ga}}` in terms of `gammaMeasure`
and `TauCeti.Probability.betaPrimeMeasure` (Lukacs' theorem). -/
theorem cor_ip_iv_FGaPlus_gamma_map {a b lam : ℝ} (ha : 0 < a) (hlam_neg : lam < 0)
    (hb : -b < lam / 2) :
    ((gammaMeasure (b + lam / 2) a).prod (gammaMeasure (-lam) a)).map FGaPlus =
      (gammaMeasure (b - lam / 2) a).prod
        (TauCeti.Probability.betaPrimeMeasure (b + lam / 2) (-lam)) := by
  have h := cor_ip_iv_FGaPlus_map ha hlam_neg hb
  have h1 := kummerMeasure_p_zero (lam := -lam) b (neg_pos.mpr hlam_neg) ha one_pos
  have h2 := kummerMeasure_zero_one (lam := lam) (b := b) ha
  simp only [mul_one] at h1
  rwa [h1, h2] at h

/-- Corollary `cor:ip (iv)` for `F_{\mathrm{Ga}}^+`, random-variable `IndepFun` form. -/
theorem cor_ip_iv_FGaPlus_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b lam : ℝ} (ha : 0 < a) (hlam_neg : lam < 0) (hb : -b < lam / 2)
    {X Y : Ω → ℝ} (hX : HasLaw X (gammaMeasure (b + lam / 2) a) P)
    (hY : HasLaw Y (gammaMeasure (-lam) a) P) (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (FGaPlus (X ω, Y ω)).1) (fun ω ↦ (FGaPlus (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (FGaPlus (X ω, Y ω)).1) (gammaMeasure (b - lam / 2) a) P ∧
      HasLaw (fun ω ↦ (FGaPlus (X ω, Y ω)).2)
        (TauCeti.Probability.betaPrimeMeasure (b + lam / 2) (-lam)) P := by
  have _ : IsProbabilityMeasure (gammaMeasure (b - lam / 2) a) :=
    isProbabilityMeasure_gammaMeasure (by linarith) ha
  have _ : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure (b + lam / 2) (-lam)) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure (by linarith) (neg_pos.mpr hlam_neg)
  exact indepFun_of_map measurable_FGa hX hY hXY (cor_ip_iv_FGaPlus_gamma_map ha hlam_neg hb)

/-! #### Corollary `cor:ip (v)`: `F_{\mathrm{GIG}}^{\alpha,\beta}` (sharp parameter repair) -/

/-- Corollary `cor:ip (v)` for `F_{\mathrm{GIG}}^{\alpha,\beta}`, five-parameter `gig5Measure` form
with the corrected right-hand side `U \sim \mathrm{GIG}(\lambda, b, a; \alpha, 1)`. -/
theorem cor_ip_v_FGIG_map {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a)
    (hb : 0 < b) :
    ((gig5Measure lam a b α 1).prod (gig5Measure lam b a β 1)).map (FGIG α β) =
      (gig5Measure lam b a α 1).prod (gig5Measure lam a b β 1) := by
  have _ := isProb_gig5 lam a b α 1 ha hb hα one_pos
  have _ := isProb_gig5 lam b a β 1 hb ha hβ one_pos
  have _ := isProb_gig5 (-lam) a b β 1 ha hb hβ one_pos
  have _ := isProb_gig5 (-lam) a b α 1 ha hb hα one_pos
  have _ := isProb_gig5 lam a b β 1 ha hb hβ one_pos
  rw [Measure.map_congr ((ae_mem_IoiProd (ae_mem_Ioi_gig5Measure _ _ _ _ _)
      (ae_mem_Ioi_gig5Measure _ _ _ _ _)).mono fun z hz ↦ HIIIB_eq_conj_HIIIA hα hβ hz),
    map_prod_comp (measurable_HIIIA α β) (measurable_invMap.comp (measurable_scaleMap α))
      measurable_id measurable_id (measurable_invMap.comp (measurable_scaleMap β)),
    Measure.map_id, ← Measure.map_map measurable_invMap (measurable_scaleMap β),
    map_scaleMap_gig5Measure lam b a β 1 hβ, div_self hβ.ne', mul_one,
    map_invMap_gig5Measure lam b a 1 β, thm_ip_iii_map hα hβ ha hb,
    ← Measure.map_prod_map _ _ (measurable_invMap.comp (measurable_scaleMap α)) measurable_id,
    Measure.map_id, ← Measure.map_map measurable_invMap (measurable_scaleMap α),
    map_scaleMap_gig5Measure (-lam) a b α 1 hα, div_self hα.ne', mul_one,
    map_invMap_gig5Measure (-lam) a b 1 α, neg_neg]

/-- Corollary `cor:ip (v)` for `F_{\mathrm{GIG}}^{\alpha,\beta}`, three-parameter `gigPaperMeasure`
form with corrected parameter `a` on `U`. -/
theorem cor_ip_v_FGIG_gigPaper_map {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a)
    (hb : 0 < b) :
    ((gigPaperMeasure lam (a * α) b).prod (gigPaperMeasure lam (b * β) a)).map (FGIG α β) =
      (gigPaperMeasure lam (b * α) a).prod (gigPaperMeasure lam (a * β) b) := by
  simpa only [gig5Measure_eq_gigPaperMeasure ha.le hb.le hα.le zero_le_one,
    gig5Measure_eq_gigPaperMeasure hb.le ha.le hβ.le zero_le_one,
    gig5Measure_eq_gigPaperMeasure hb.le ha.le hα.le zero_le_one,
    gig5Measure_eq_gigPaperMeasure ha.le hb.le hβ.le zero_le_one, mul_one] using
    cor_ip_v_FGIG_map (lam := lam) hα hβ ha hb

/-- Corollary `cor:ip (v)` for `F_{\mathrm{GIG}}^{\alpha,\beta}`, canonical
`ProbabilityTheory.gigMeasure` form. -/
theorem cor_ip_v_FGIG_gigMeasure_map {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a)
    (hb : 0 < b) :
    ((ProbabilityTheory.gigMeasure lam (2 * a * α) (2 * b)).prod
        (ProbabilityTheory.gigMeasure lam (2 * b * β) (2 * a))).map (FGIG α β) =
      (ProbabilityTheory.gigMeasure lam (2 * b * α) (2 * a)).prod
        (ProbabilityTheory.gigMeasure lam (2 * a * β) (2 * b)) := by
  simpa only [gig5Measure_eq_gigMeasure ha hb hα one_pos,
    gig5Measure_eq_gigMeasure hb ha hβ one_pos,
    gig5Measure_eq_gigMeasure hb ha hα one_pos,
    gig5Measure_eq_gigMeasure ha hb hβ one_pos, mul_one] using
    cor_ip_v_FGIG_map (lam := lam) hα hβ ha hb

/-- Corollary `cor:ip (v)` for `F_{\mathrm{GIG}}^{\alpha,\beta}`, random-variable `IndepFun`
form. -/
theorem cor_ip_v_FGIG_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a)
    (hb : 0 < b) {X Y : Ω → ℝ}
    (hX : HasLaw X (ProbabilityTheory.gigMeasure lam (2 * a * α) (2 * b)) P)
    (hY : HasLaw Y (ProbabilityTheory.gigMeasure lam (2 * b * β) (2 * a)) P)
    (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (FGIG α β (X ω, Y ω)).1) (fun ω ↦ (FGIG α β (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (FGIG α β (X ω, Y ω)).1)
        (ProbabilityTheory.gigMeasure lam (2 * b * α) (2 * a)) P ∧
      HasLaw (fun ω ↦ (FGIG α β (X ω, Y ω)).2)
        (ProbabilityTheory.gigMeasure lam (2 * a * β) (2 * b)) P := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.gigMeasure lam (2 * b * α) (2 * a)) :=
    ProbabilityTheory.isProbabilityMeasure_gigMeasure lam
      (mul_pos (mul_pos two_pos hb) hα) (mul_pos two_pos ha)
  have _ : IsProbabilityMeasure (ProbabilityTheory.gigMeasure lam (2 * a * β) (2 * b)) :=
    ProbabilityTheory.isProbabilityMeasure_gigMeasure lam
      (mul_pos (mul_pos two_pos ha) hβ) (mul_pos two_pos hb)
  exact indepFun_of_map (measurable_FGIG α β) hX hY hXY
    (cor_ip_v_FGIG_gigMeasure_map hα hβ ha hb)

end

end Papers.arxiv_2212_00963
