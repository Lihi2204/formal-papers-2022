module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Turner, Timo Berthold, Mathieu
   Besançon, Thorsten Koch, "Cutting Plane Selection with Analytic Centers and Multiregression",
   arXiv:2212.07231, https://arxiv.org/abs/2212.07231. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07231.Basic

/-!
# Classical, Multi-LP, and Density Cut Quality Measures

Formalization of the classical cut selection distance measures (efficacy, directed cutoff distance,
expected improvement), multiple-LP extensions (average and minimum efficacy), and cut density /
relative density filtering from Turner, Berthold, Besançon, and Koch (`arXiv:2212.07231`).

## Main declarations

- `eff`, `dirUnit`, `dcd`, `dirProj`, `expImprov`: efficacy, unit direction vector, directed
  cutoff distance, directed segment projection, and expected improvement.
- `eff_eq_sInf_eucDist_hyperplane`, `eff_eq_sInf_eucDist_halfspace`, `dirProj_mem_segment`,
  `eff_le_dcd`, `expImprov_eq_dotProduct_orthProj`: geometric distance, LP-feasibility, and
  objective-change identities.
- `avgEff`, `lpCentroid`, `minEff`, `activeLPPoints`: multiple-LP average and minimum efficacy,
  centroid linearity (`avgEff_eq_eff_centroid`), and `minEff_le_avgEff`.
- `cutDens`, `cutRelDens`, `densityFilter`, `binaryStabilityCut_props`,
  `exists_binaryStabilityCut_coord_lt`: cut density, threshold filtering, and binary stability.

## Source correspondence

Corresponds to `main.tex`:

- Section 1 (lines 176–190): `eff`, `dirUnit`, `dcd`, `dirProj`, `expImprov`,
  `abs_eff_eq_eucDist_orthProj`, `eff_eq_sInf_eucDist_hyperplane`,
  `eff_eq_sInf_eucDist_halfspace`, `dirProj_mem_segment`, `eff_le_dcd`,
  `expImprov_eq_dotProduct_orthProj`.
- Section 3.2 (`\label{subsec:multiple_lp}`, lines 458–466, 596–598): `avgEff`, `lpCentroid`,
  `avgEff_eq_eff_centroid`, `minEff`, `activeLPPoints`, `minEff_le_avgEff`,
  `activeLPPoints_nonempty`.
- Appendix A (`\label{sec:density}`, lines 916–931): `cutDens`, `cutRelDens`, `densityFilter`,
  `densityFilter_mono_threshold`, `binaryStabilityCut_props`,
  `exists_binaryStabilityCut_coord_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter
open scoped Matrix BigOperators

namespace Papers.arxiv_2212_07231

/-! ### Classical cut quality measures: efficacy, DCD, and expected improvement -/

section CutMeasures

variable {n : Type*} [Fintype n]

/-- Efficacy (cutoff distance) of a cut `αᵀ z ≤ β` at a point `x`:
$(\alpha^\top x - \beta) / \|\alpha\|_2$. -/
noncomputable def eff (α : n → ℝ) (β : ℝ) (x : n → ℝ) : ℝ :=
  (α ⬝ᵥ x - β) / eucNorm α

/-- Definitional equality for `eff`. -/
lemma eff_def (α : n → ℝ) (β : ℝ) (x : n → ℝ) :
    eff α β x = (α ⬝ᵥ x - β) / eucNorm α :=
  rfl

/-- For `α ≠ 0`, `eff α β x > 0` if and only if `β < α ⬝ᵥ x` (i.e. `x` violates the cut). -/
lemma eff_pos_iff {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {x : n → ℝ} :
    0 < eff α β x ↔ β < α ⬝ᵥ x := by
  rw [eff_def, div_pos_iff_of_pos_right (eucNorm_pos_iff.mpr hα), sub_pos]

/-- For `α ≠ 0`, `eff α β x ≥ 0` if and only if `β ≤ α ⬝ᵥ x`. -/
lemma eff_nonneg_iff {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {x : n → ℝ} :
    0 ≤ eff α β x ↔ β ≤ α ⬝ᵥ x := by
  rw [eff_def, div_nonneg_iff]
  have hpos : 0 < eucNorm α := eucNorm_pos_iff.mpr hα
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact sub_nonneg.mp h1
    · linarith
  · intro hle
    exact Or.inl ⟨sub_nonneg.mpr hle, hpos.le⟩

/-- For `α ≠ 0`, `eff α β x = 0` if and only if `α ⬝ᵥ x = β`. -/
lemma eff_eq_zero_iff {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {x : n → ℝ} :
    eff α β x = 0 ↔ α ⬝ᵥ x = β := by
  rw [eff_def, div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (eucNorm_pos_iff.mpr hα).ne', fun h ↦ Or.inl h⟩

/-- Positive scaling `(k • α, k * β)` (`k > 0`) leaves `eff` invariant. -/
theorem eff_smul {k : ℝ} (hk : 0 < k) (α : n → ℝ) (β : ℝ) (x : n → ℝ) :
    eff (k • α) (k * β) x = eff α β x := by
  rw [eff_def, eff_def, smul_dotProduct, smul_eq_mul, eucNorm_smul, abs_of_pos hk, ← mul_sub,
    mul_div_mul_left _ _ hk.ne']

/-- `eff α β` is affine in `x`: `eff α β (a • x + b • y) = a * eff α β x + b * eff α β y` when
`a + b = 1`. -/
theorem eff_affine_comb (α : n → ℝ) (β : ℝ) {x y : n → ℝ} {a b : ℝ} (hab : a + b = 1) :
    eff α β (a • x + b • y) = a * eff α β x + b * eff α β y := by
  rw [eff_def, eff_def, eff_def, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  have hnum : a * (α ⬝ᵥ x) + b * (α ⬝ᵥ y) - β = a * (α ⬝ᵥ x - β) + b * (α ⬝ᵥ y - β) := by
    linear_combination β * hab
  rw [hnum, add_div, mul_div_assoc, mul_div_assoc]

/-- For `α ≠ 0`, `|eff α β x|` equals the Euclidean distance from `x` to `orthProj α β x`. -/
theorem abs_eff_eq_eucDist_orthProj {α : n → ℝ} (hα : α ≠ 0) (β : ℝ) (x : n → ℝ) :
    |eff α β x| = eucDist x (orthProj α β x) := by
  have hnorm_pos : 0 < eucNorm α := eucNorm_pos_iff.mpr hα
  have hdiff : x - orthProj α β x = ((α ⬝ᵥ x - β) / (α ⬝ᵥ α)) • α := by
    simp [orthProj_def]
  rw [eucDist_def, hdiff, eucNorm_smul, abs_div, ← eucNorm_sq, abs_of_pos (sq_pos_of_pos hnorm_pos),
    sq, div_mul_eq_mul_div, mul_div_mul_right _ _ hnorm_pos.ne', eff_def, abs_div,
    abs_of_pos hnorm_pos]

/-- For `α ≠ 0` and `β ≤ α ⬝ᵥ x`, `eff α β x = eucDist x (orthProj α β x)`. -/
theorem eff_eq_eucDist_orthProj {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {x : n → ℝ} (hviol : β ≤ α ⬝ᵥ x) :
    eff α β x = eucDist x (orthProj α β x) := by
  rw [← abs_eff_eq_eucDist_orthProj hα β x, abs_of_nonneg ((eff_nonneg_iff hα).mpr hviol)]

/-- For `α ≠ 0`, every point `z` satisfying `α ⬝ᵥ z ≤ β` has Euclidean distance at least
`eff α β x` from `x`. -/
theorem eff_le_eucDist_of_dotProduct_le {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {x z : n → ℝ}
    (hz : α ⬝ᵥ z ≤ β) :
    eff α β x ≤ eucDist x z := by
  have hnorm_pos : 0 < eucNorm α := eucNorm_pos_iff.mpr hα
  have h1 : α ⬝ᵥ x - β ≤ α ⬝ᵥ (x - z) := by
    rw [dotProduct_sub]
    linarith
  have h2 : α ⬝ᵥ (x - z) ≤ eucNorm α * eucDist x z :=
    dotProduct_le_eucNorm_mul α (x - z)
  rw [eff_def, div_le_iff₀ hnorm_pos]
  linarith [mul_comm (eucNorm α) (eucDist x z)]

/-- When `α ≠ 0` and `β ≤ α ⬝ᵥ x`, `eff α β x` equals the shortest Euclidean distance from `x`
to the cut hyperplane $\{z \mid \alpha^\top z = \beta\}$. -/
theorem eff_eq_sInf_eucDist_hyperplane {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {x : n → ℝ}
    (hviol : β ≤ α ⬝ᵥ x) :
    eff α β x = sInf (eucDist x '' {z | α ⬝ᵥ z = β}) := by
  apply le_antisymm
  · refine le_csInf ⟨_, orthProj α β x, dotProduct_orthProj_eq hα β x, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact eff_le_eucDist_of_dotProduct_le hα hz.le
  · refine csInf_le ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ eucDist_nonneg x _⟩ ?_
    exact ⟨orthProj α β x, dotProduct_orthProj_eq hα β x, (eff_eq_eucDist_orthProj hα hviol).symm⟩

/-- When `α ≠ 0` and `β ≤ α ⬝ᵥ x`, `eff α β x` equals the shortest Euclidean distance from `x`
to the cut half-space $\{z \mid \alpha^\top z \le \beta\}$. -/
theorem eff_eq_sInf_eucDist_halfspace {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {x : n → ℝ}
    (hviol : β ≤ α ⬝ᵥ x) :
    eff α β x = sInf (eucDist x '' {z | α ⬝ᵥ z ≤ β}) := by
  apply le_antisymm
  · refine le_csInf ⟨_, orthProj α β x, (dotProduct_orthProj_eq hα β x).le, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact eff_le_eucDist_of_dotProduct_le hα hz
  · refine csInf_le ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ eucDist_nonneg x _⟩ ?_
    exact ⟨orthProj α β x, (dotProduct_orthProj_eq hα β x).le,
      (eff_eq_eucDist_orthProj hα hviol).symm⟩

/-- Unit direction vector from `xLP` toward `xHat`:
$\frac{\hat{x} - x^{LP}}{\|\hat{x} - x^{LP}\|_2}$. -/
noncomputable def dirUnit (xLP xHat : n → ℝ) : n → ℝ :=
  (1 / eucNorm (xHat - xLP)) • (xHat - xLP)

/-- Definitional equality for `dirUnit`. -/
lemma dirUnit_def (xLP xHat : n → ℝ) :
    dirUnit xLP xHat = (1 / eucNorm (xHat - xLP)) • (xHat - xLP) :=
  rfl

/-- Whenever `xHat ≠ xLP`, `dirUnit xLP xHat` has unit Euclidean norm. -/
theorem eucNorm_dirUnit {xLP xHat : n → ℝ} (hne : xHat ≠ xLP) :
    eucNorm (dirUnit xLP xHat) = 1 := by
  have hpos : 0 < eucNorm (xHat - xLP) := eucNorm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [dirUnit_def, eucNorm_smul, abs_of_pos (one_div_pos.mpr hpos), one_div_mul_cancel hpos.ne']

/-- Directed cutoff distance (DCD) of cut `αᵀ z ≤ β` from `xLP` in the direction of `xHat`:
$\frac{\alpha^\top x^{LP} - \beta}{|\alpha^\top \mathbf{y}|}$ where
$\mathbf{y} = \frac{\hat{x} - x^{LP}}{\|\hat{x} - x^{LP}\|_2}$. -/
noncomputable def dcd (α : n → ℝ) (β : ℝ) (xLP xHat : n → ℝ) : ℝ :=
  (α ⬝ᵥ xLP - β) / |α ⬝ᵥ dirUnit xLP xHat|

/-- Definitional equality for `dcd`. -/
lemma dcd_def (α : n → ℝ) (β : ℝ) (xLP xHat : n → ℝ) :
    dcd α β xLP xHat = (α ⬝ᵥ xLP - β) / |α ⬝ᵥ dirUnit xLP xHat| :=
  rfl

/-- Positive scaling `(k • α, k * β)` (`k > 0`) leaves `dcd` invariant. -/
theorem dcd_smul {k : ℝ} (hk : 0 < k) (α : n → ℝ) (β : ℝ) (xLP xHat : n → ℝ) :
    dcd (k • α) (k * β) xLP xHat = dcd α β xLP xHat := by
  rw [dcd_def, dcd_def, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_sub, abs_mul, abs_of_pos hk, mul_div_mul_left _ _ hk.ne']

/-- Directed projection of `xLP` onto the cut hyperplane along `dirUnit xLP xHat`:
$x^{LP} + \mathtt{dcd}(\alpha, \beta, x^{LP}, \hat{x})\,\mathbf{y}$. -/
noncomputable def dirProj (α : n → ℝ) (β : ℝ) (xLP xHat : n → ℝ) : n → ℝ :=
  xLP + dcd α β xLP xHat • dirUnit xLP xHat

/-- Definitional equality for `dirProj`. -/
lemma dirProj_def (α : n → ℝ) (β : ℝ) (xLP xHat : n → ℝ) :
    dirProj α β xLP xHat = xLP + dcd α β xLP xHat • dirUnit xLP xHat :=
  rfl

/-- Explicit formula for `dcd α β xLP xHat` when `xHat ≠ xLP`. -/
theorem dcd_eq_mul_eucNorm {α : n → ℝ} {β : ℝ} {xLP xHat : n → ℝ} (hne : xHat ≠ xLP) :
    dcd α β xLP xHat = ((α ⬝ᵥ xLP - β) / |α ⬝ᵥ (xHat - xLP)|) * eucNorm (xHat - xLP) := by
  have hpos : 0 < eucNorm (xHat - xLP) := eucNorm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [dcd_def, dirUnit_def, dotProduct_smul, smul_eq_mul, abs_mul,
    abs_of_pos (one_div_pos.mpr hpos), one_div, inv_mul_eq_div, div_div_eq_mul_div,
    mul_div_right_comm]

/-- When `α ⬝ᵥ xHat < α ⬝ᵥ xLP`, `dcd` simplifies to
`(α ⬝ᵥ xLP - β) / (α ⬝ᵥ xLP - α ⬝ᵥ xHat) * eucNorm (xHat - xLP)`. -/
theorem dcd_eq_of_dotProduct_lt {α : n → ℝ} {β : ℝ} {xLP xHat : n → ℝ}
    (hlt : α ⬝ᵥ xHat < α ⬝ᵥ xLP) :
    dcd α β xLP xHat =
      ((α ⬝ᵥ xLP - β) / (α ⬝ᵥ xLP - α ⬝ᵥ xHat)) * eucNorm (xHat - xLP) := by
  have hne : xHat ≠ xLP := fun h ↦ by subst h; exact lt_irrefl _ hlt
  have hneg : α ⬝ᵥ (xHat - xLP) < 0 := by rw [dotProduct_sub]; linarith
  have habs : |α ⬝ᵥ (xHat - xLP)| = α ⬝ᵥ xLP - α ⬝ᵥ xHat := by
    rw [abs_of_neg hneg, dotProduct_sub]; ring
  rw [dcd_eq_mul_eucNorm hne, habs]

/-- Whenever `α ⬝ᵥ xHat ≤ β < α ⬝ᵥ xLP`, `dirProj α β xLP xHat` lies on the closed line segment
between `xLP` and `xHat`. -/
theorem dirProj_mem_segment {α : n → ℝ} {β : ℝ} {xLP xHat : n → ℝ}
    (hhat : α ⬝ᵥ xHat ≤ β) (hviol : β < α ⬝ᵥ xLP) :
    dirProj α β xLP xHat ∈ segment ℝ xLP xHat := by
  have hlt : α ⬝ᵥ xHat < α ⬝ᵥ xLP := hhat.trans_lt hviol
  have hne : xHat ≠ xLP := fun h ↦ by subst h; exact lt_irrefl _ hlt
  have hpos : 0 < eucNorm (xHat - xLP) := eucNorm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let t : ℝ := (α ⬝ᵥ xLP - β) / (α ⬝ᵥ xLP - α ⬝ᵥ xHat)
  have hden : 0 < α ⬝ᵥ xLP - α ⬝ᵥ xHat := sub_pos.mpr hlt
  have ht0 : 0 ≤ t := div_nonneg (sub_pos.mpr hviol).le hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, ?_⟩
  rw [dirProj_def, dcd_eq_of_dotProduct_lt hlt, dirUnit_def, smul_smul,
    show t * eucNorm (xHat - xLP) * (1 / eucNorm (xHat - xLP)) = t by field_simp [hpos.ne']]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Whenever `xLP` and `xHat` belong to a convex set `P` (such as `lpRelaxSet A b l u`) and
`α ⬝ᵥ xHat ≤ β < α ⬝ᵥ xLP`, the directed projection `dirProj α β xLP xHat` belongs to `P`. -/
theorem dirProj_mem_of_convex {P : Set (n → ℝ)} (hP : Convex ℝ P) {α : n → ℝ} {β : ℝ}
    {xLP xHat : n → ℝ} (hxLP : xLP ∈ P) (hxHat : xHat ∈ P)
    (hhat : α ⬝ᵥ xHat ≤ β) (hviol : β < α ⬝ᵥ xLP) :
    dirProj α β xLP xHat ∈ P :=
  hP.segment_subset hxLP hxHat (dirProj_mem_segment hhat hviol)

/-- Whenever `α ⬝ᵥ xHat < α ⬝ᵥ xLP`, `dirProj α β xLP xHat` lies on the cut hyperplane
$\alpha^\top z = \beta$. -/
theorem dotProduct_dirProj_eq {α : n → ℝ} {β : ℝ} {xLP xHat : n → ℝ}
    (hlt : α ⬝ᵥ xHat < α ⬝ᵥ xLP) :
    α ⬝ᵥ dirProj α β xLP xHat = β := by
  have hne : xHat ≠ xLP := fun h ↦ by subst h; exact lt_irrefl _ hlt
  have hpos : 0 < eucNorm (xHat - xLP) := eucNorm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [dirProj_def, dcd_eq_of_dotProduct_lt hlt, dirUnit_def, smul_smul,
    show ((α ⬝ᵥ xLP - β) / (α ⬝ᵥ xLP - α ⬝ᵥ xHat)) * eucNorm (xHat - xLP) *
      (1 / eucNorm (xHat - xLP)) = (α ⬝ᵥ xLP - β) / (α ⬝ᵥ xLP - α ⬝ᵥ xHat) by
        field_simp [hpos.ne'],
    dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sub]
  have hden : α ⬝ᵥ xLP - α ⬝ᵥ xHat ≠ 0 := (sub_pos.mpr hlt).ne'
  have heq : α ⬝ᵥ xHat - α ⬝ᵥ xLP = -(α ⬝ᵥ xLP - α ⬝ᵥ xHat) := by ring
  rw [heq, mul_neg, div_mul_cancel₀ _ hden]
  ring

/-- Whenever `α ⬝ᵥ xHat ≤ β < α ⬝ᵥ xLP`, the Euclidean distance from `xLP` to `dirProj α β xLP xHat`
equals `dcd α β xLP xHat`. -/
theorem eucDist_dirProj_eq_dcd {α : n → ℝ} {β : ℝ} {xLP xHat : n → ℝ}
    (hhat : α ⬝ᵥ xHat ≤ β) (hviol : β < α ⬝ᵥ xLP) :
    eucDist xLP (dirProj α β xLP xHat) = dcd α β xLP xHat := by
  have hlt : α ⬝ᵥ xHat < α ⬝ᵥ xLP := hhat.trans_lt hviol
  have hne : xHat ≠ xLP := fun h ↦ by subst h; exact lt_irrefl _ hlt
  have hdcd_nonneg : 0 ≤ dcd α β xLP xHat := by
    rw [dcd_eq_of_dotProduct_lt hlt]
    exact mul_nonneg (div_nonneg (sub_pos.mpr hviol).le (sub_pos.mpr hlt).le) (eucNorm_nonneg _)
  have hdiff : xLP - dirProj α β xLP xHat = (-dcd α β xLP xHat) • dirUnit xLP xHat := by
    ext i
    simp [dirProj_def]
  rw [eucDist_def, hdiff, eucNorm_smul, abs_neg, abs_of_nonneg hdcd_nonneg, eucNorm_dirUnit hne,
    mul_one]

/-- When `xHat ≠ xLP`, `α ⬝ᵥ xHat ≠ α ⬝ᵥ xLP`, and `β ≤ α ⬝ᵥ xLP`, the directed cutoff distance
dominates the orthogonal efficacy: `eff α β xLP ≤ dcd α β xLP xHat`. -/
theorem eff_le_dcd {α : n → ℝ} {β : ℝ} {xLP xHat : n → ℝ}
    (hne : xHat ≠ xLP) (hdir : α ⬝ᵥ xHat ≠ α ⬝ᵥ xLP) (hviol : β ≤ α ⬝ᵥ xLP) :
    eff α β xLP ≤ dcd α β xLP xHat := by
  have hunit : eucNorm (dirUnit xLP xHat) = 1 := eucNorm_dirUnit hne
  have hdot_pos : 0 < |α ⬝ᵥ dirUnit xLP xHat| := by
    rw [abs_pos, dirUnit_def, dotProduct_smul, smul_eq_mul, mul_ne_zero_iff]
    have hnorm_pos : 0 < eucNorm (xHat - xLP) := eucNorm_pos_iff.mpr (sub_ne_zero.mpr hne)
    refine ⟨(one_div_pos.mpr hnorm_pos).ne', ?_⟩
    rw [dotProduct_sub]
    exact sub_ne_zero.mpr hdir
  have hcs : |α ⬝ᵥ dirUnit xLP xHat| ≤ eucNorm α := by
    simpa [hunit] using abs_dotProduct_le_eucNorm_mul α (dirUnit xLP xHat)
  rw [eff_def, dcd_def]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hviol) hdot_pos hcs

/-- Expected improvement measure of a cut `αᵀ z ≤ β` at `xLP` for objective `c`:
$\|\mathbf{c}\|_2 \cdot \frac{\alpha^\top \mathbf{c}}{\|\alpha\|_2 \|\mathbf{c}\|_2} \cdot
\mathtt{eff}(\alpha, \beta, x^{LP})$. -/
noncomputable def expImprov (α : n → ℝ) (β : ℝ) (c xLP : n → ℝ) : ℝ :=
  eucNorm c * ((α ⬝ᵥ c) / (eucNorm α * eucNorm c)) * eff α β xLP

/-- Definitional equality for `expImprov`. -/
lemma expImprov_def (α : n → ℝ) (β : ℝ) (c xLP : n → ℝ) :
    expImprov α β c xLP = eucNorm c * ((α ⬝ᵥ c) / (eucNorm α * eucNorm c)) * eff α β xLP :=
  rfl

/-- Positive scaling `(k • α, k * β)` (`k > 0`) leaves `expImprov` invariant. -/
theorem expImprov_smul_cut {k : ℝ} (hk : 0 < k) (α : n → ℝ) (β : ℝ) (c xLP : n → ℝ) :
    expImprov (k • α) (k * β) c xLP = expImprov α β c xLP := by
  rw [expImprov_def, expImprov_def, eff_smul hk, smul_dotProduct, smul_eq_mul, eucNorm_smul,
    abs_of_pos hk]
  have hfrac : (k * (α ⬝ᵥ c)) / (k * eucNorm α * eucNorm c) =
      (α ⬝ᵥ c) / (eucNorm α * eucNorm c) := by
    rw [mul_assoc k (eucNorm α) (eucNorm c), mul_div_mul_left _ _ hk.ne']
  rw [hfrac]

/-- When `α ≠ 0` and `c ≠ 0`, `expImprov α β c xLP` simplifies to
$\frac{(\alpha^\top c)(\alpha^\top x^{LP} - \beta)}{\alpha^\top \alpha}$. -/
theorem expImprov_eq_of_ne_zero {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {c : n → ℝ} (hc : c ≠ 0)
    (xLP : n → ℝ) :
    expImprov α β c xLP = ((α ⬝ᵥ c) * (α ⬝ᵥ xLP - β)) / (α ⬝ᵥ α) := by
  have hαn : eucNorm α ≠ 0 := (eucNorm_pos_iff.mpr hα).ne'
  have hcn : eucNorm c ≠ 0 := (eucNorm_pos_iff.mpr hc).ne'
  rw [expImprov_def, eff_def, ← eucNorm_sq]
  field_simp [hαn, hcn]

/-- Exact objective-difference identity: for `α ≠ 0` and `c ≠ 0`, `expImprov α β c xLP` equals
$c^\top x^{LP} - c^\top x^{\perp}$, the difference in objective between `xLP` and its orthogonal
projection `orthProj α β xLP`. -/
theorem expImprov_eq_dotProduct_orthProj {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {c : n → ℝ}
    (hc : c ≠ 0) (xLP : n → ℝ) :
    expImprov α β c xLP = c ⬝ᵥ xLP - c ⬝ᵥ orthProj α β xLP := by
  rw [expImprov_eq_of_ne_zero hα hc xLP, orthProj_def, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dotProduct_comm α c]
  ring

/-- Negated form of the objective-difference identity: the minimization dual-bound change
$c^\top x^{\perp} - c^\top x^{LP}$ equals `-expImprov α β c xLP`. -/
theorem dotProduct_orthProj_sub_eq_neg_expImprov {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {c : n → ℝ}
    (hc : c ≠ 0) (xLP : n → ℝ) :
    c ⬝ᵥ orthProj α β xLP - c ⬝ᵥ xLP = -expImprov α β c xLP := by
  rw [expImprov_eq_dotProduct_orthProj hα hc xLP]
  ring

/-- Whenever `xLP` minimizes `c ⬝ᵥ ·` on `lpRelaxSet A b l u` and `orthProj α β xLP` is
LP-feasible, `expImprov α β c xLP ≤ 0` (so the nonnegative dual-bound improvement is
`-expImprov α β c xLP`). -/
theorem expImprov_nonpos_of_feasible_orthProj {m' : Type*} {A : Matrix m' n ℝ} {b : m' → ℝ}
    {c l u α : n → ℝ} {β : ℝ} {xLP : n → ℝ}
    (hopt : xLP ∈ lpOptimalFace A b c l u)
    (hfeas : orthProj α β xLP ∈ lpRelaxSet A b l u)
    (hα : α ≠ 0) (hc : c ≠ 0) :
    expImprov α β c xLP ≤ 0 := by
  rw [expImprov_eq_dotProduct_orthProj hα hc xLP]
  exact sub_nonpos.mpr (hopt.2 _ hfeas)

end CutMeasures

/-! ### Multiple-LP cut quality measures: average and minimum efficacy -/

section CentroidBasic

variable {n : Type*}

/-- Centroid $\frac{1}{|S|} \sum_{x \in S} x$ of a finite set of points `S`. -/
noncomputable def lpCentroid (S : Finset (n → ℝ)) : n → ℝ :=
  (S.card : ℝ)⁻¹ • ∑ x ∈ S, x

/-- Definitional equality for `lpCentroid`. -/
lemma lpCentroid_def (S : Finset (n → ℝ)) :
    lpCentroid S = (S.card : ℝ)⁻¹ • ∑ x ∈ S, x :=
  rfl

/-- Whenever `S ⊆ P` is nonempty and `P` is convex, `lpCentroid S ∈ P`. -/
theorem lpCentroid_mem_of_convex {P : Set (n → ℝ)} (hP : Convex ℝ P) {S : Finset (n → ℝ)}
    (hSP : (S : Set (n → ℝ)) ⊆ P) (hS : S.Nonempty) :
    lpCentroid S ∈ P := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hsum : lpCentroid S = ∑ x ∈ S, (S.card : ℝ)⁻¹ • x := by
    rw [lpCentroid_def, Finset.smul_sum]
  rw [hsum]
  refine hP.sum_mem (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) ?_ (fun x hx ↦ hSP hx)
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]

end CentroidBasic

section MultipleLPMeasures

variable {n : Type*} [Fintype n]

/-- Average efficacy over a finite collection `S` of LP solutions:
$\sum_{\mathbf{x} \in S} \frac{\mathtt{eff}(\alpha, \beta, \mathbf{x})}{|S|}$. -/
noncomputable def avgEff (α : n → ℝ) (β : ℝ) (S : Finset (n → ℝ)) : ℝ :=
  ∑ x ∈ S, eff α β x / (S.card : ℝ)

/-- Definitional equality for `avgEff`. -/
lemma avgEff_def (α : n → ℝ) (β : ℝ) (S : Finset (n → ℝ)) :
    avgEff α β S = ∑ x ∈ S, eff α β x / (S.card : ℝ) :=
  rfl

/-- `avgEff α β S` equals `(∑ x ∈ S, eff α β x) / (S.card : ℝ)`. -/
lemma avgEff_eq_sum_div (α : n → ℝ) (β : ℝ) (S : Finset (n → ℝ)) :
    avgEff α β S = (∑ x ∈ S, eff α β x) / (S.card : ℝ) := by
  rw [avgEff_def, Finset.sum_div]

/-- Linearity of `eff`: for any nonempty finite set `S`, `avgEff α β S` equals `eff α β`
evaluated at the centroid `lpCentroid S`. -/
theorem avgEff_eq_eff_centroid (α : n → ℝ) (β : ℝ) {S : Finset (n → ℝ)} (hS : S.Nonempty) :
    avgEff α β S = eff α β (lpCentroid S) := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [avgEff_eq_sum_div, eff_def, lpCentroid_def, dotProduct_smul, smul_eq_mul,
    dotProduct_sum]
  simp only [eff_def, ← Finset.sum_div]
  have hsum_sub : ∑ x ∈ S, (α ⬝ᵥ x - β) = (∑ x ∈ S, α ⬝ᵥ x) - (S.card : ℝ) * β := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_sub, div_div, mul_comm (eucNorm α) (S.card : ℝ), ← div_div]
  congr 1
  field_simp [hcard]

/-- Positive scaling `(k • α, k * β)` (`k > 0`) leaves `avgEff` invariant. -/
theorem avgEff_smul {k : ℝ} (hk : 0 < k) (α : n → ℝ) (β : ℝ) (S : Finset (n → ℝ)) :
    avgEff (k • α) (k * β) S = avgEff α β S := by
  simp [avgEff_def, eff_smul hk]

/-- On a singleton `{x}`, `avgEff α β {x} = eff α β x`. -/
@[simp]
lemma avgEff_singleton (α : n → ℝ) (β : ℝ) (x : n → ℝ) :
    avgEff α β {x} = eff α β x := by
  simp [avgEff_def]

/-- Minimum efficacy over a nonempty finite set `S` of LP solutions:
$\min_{\mathbf{x} \in S} \mathtt{eff}(\alpha, \beta, \mathbf{x})$. -/
noncomputable def minEff (α : n → ℝ) (β : ℝ) (S : Finset (n → ℝ)) (hS : S.Nonempty) : ℝ :=
  S.inf' hS (fun x ↦ eff α β x)

/-- Definitional equality for `minEff`. -/
lemma minEff_def (α : n → ℝ) (β : ℝ) (S : Finset (n → ℝ)) (hS : S.Nonempty) :
    minEff α β S hS = S.inf' hS (fun x ↦ eff α β x) :=
  rfl

/-- `minEff` is at most `eff α β x` for every `x ∈ S`. -/
lemma minEff_le (α : n → ℝ) (β : ℝ) {S : Finset (n → ℝ)} (hS : S.Nonempty) {x : n → ℝ}
    (hx : x ∈ S) :
    minEff α β S hS ≤ eff α β x :=
  Finset.inf'_le (fun y ↦ eff α β y) hx

/-- Lower-bound characterization for `minEff`. -/
lemma le_minEff_iff {α : n → ℝ} {β : ℝ} {S : Finset (n → ℝ)} {hS : S.Nonempty} {r : ℝ} :
    r ≤ minEff α β S hS ↔ ∀ x ∈ S, r ≤ eff α β x :=
  Finset.le_inf'_iff hS (fun x ↦ eff α β x)

/-- Positive scaling `(k • α, k * β)` (`k > 0`) leaves `minEff` invariant. -/
theorem minEff_smul {k : ℝ} (hk : 0 < k) (α : n → ℝ) (β : ℝ) {S : Finset (n → ℝ)}
    (hS : S.Nonempty) :
    minEff (k • α) (k * β) S hS = minEff α β S hS := by
  simp [minEff_def, eff_smul hk]

/-- On a singleton `{x}`, `minEff α β {x} _ = eff α β x`. -/
@[simp]
lemma minEff_singleton (α : n → ℝ) (β : ℝ) (x : n → ℝ) :
    minEff α β {x} (Finset.singleton_nonempty x) = eff α β x := by
  simp [minEff_def]

/-- For every nonempty finite set `S`, `minEff α β S hS ≤ avgEff α β S`. -/
theorem minEff_le_avgEff (α : n → ℝ) (β : ℝ) {S : Finset (n → ℝ)} (hS : S.Nonempty) :
    minEff α β S hS ≤ avgEff α β S := by
  have hcard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [avgEff_eq_sum_div, le_div_iff₀ hcard]
  calc minEff α β S hS * (S.card : ℝ)
      = ∑ _x ∈ S, minEff α β S hS := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ S, eff α β x := Finset.sum_le_sum fun x hx ↦ minEff_le α β hS hx

/-- Active LP solutions for a cut `(α, β)` on `S`:
$\arg\min_{\mathbf{x} \in S} \mathtt{eff}(\alpha, \beta, \mathbf{x})$. -/
noncomputable def activeLPPoints (α : n → ℝ) (β : ℝ) (S : Finset (n → ℝ))
    (hS : S.Nonempty) : Finset (n → ℝ) := by
  classical
  exact S.filter (fun x ↦ eff α β x = minEff α β S hS)

/-- Membership characterization for `activeLPPoints`. -/
@[simp, grind =]
lemma mem_activeLPPoints_iff {α : n → ℝ} {β : ℝ} {S : Finset (n → ℝ)} {hS : S.Nonempty}
    {x : n → ℝ} :
    x ∈ activeLPPoints α β S hS ↔ x ∈ S ∧ eff α β x = minEff α β S hS := by
  classical
  simp [activeLPPoints]

/-- Every active LP solution set is a subset of `S`. -/
lemma activeLPPoints_subset (α : n → ℝ) (β : ℝ) (S : Finset (n → ℝ)) (hS : S.Nonempty) :
    activeLPPoints α β S hS ⊆ S := by
  intro x hx
  exact (mem_activeLPPoints_iff.mp hx).1

/-- Every nonempty finite set `S` admits at least one active LP solution attaining `minEff`. -/
theorem activeLPPoints_nonempty (α : n → ℝ) (β : ℝ) (S : Finset (n → ℝ)) (hS : S.Nonempty) :
    (activeLPPoints α β S hS).Nonempty := by
  obtain ⟨x, hxS, hmin⟩ := Finset.exists_mem_eq_inf' hS (fun y ↦ eff α β y)
  exact ⟨x, mem_activeLPPoints_iff.mpr ⟨hxS, hmin.symm⟩⟩

end MultipleLPMeasures

/-! ### Cut density, relative density filtering, and binary stability example -/

section CutDensity

variable {n : Type*} [Fintype n]

/-- Number of nonzero coefficients of a cut vector `α : n → ℝ`:
$\mathtt{dens}(\alpha) := |\{i \in \{1, \dots, n\} \mid \alpha_i \neq 0\}|$. -/
noncomputable def cutDens (α : n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : n ↦ α i ≠ 0).card

/-- `cutDens α` equals `Set.ncard {i : n | α i ≠ 0}`. -/
theorem cutDens_eq_ncard (α : n → ℝ) :
    cutDens α = ({i : n | α i ≠ 0} : Set n).ncard := by
  classical
  rw [cutDens, Set.ncard_eq_toFinset_card']
  congr 1
  ext i
  simp

/-- `cutDens α` is bounded above by the ambient dimension `Fintype.card n`. -/
theorem cutDens_le_card (α : n → ℝ) :
    cutDens α ≤ Fintype.card n := by
  classical
  exact (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_univ)

/-- `cutDens 0 = 0`. -/
@[simp]
lemma cutDens_zero :
    cutDens (0 : n → ℝ) = 0 := by
  classical
  simp [cutDens]

/-- Nonzero scalar multiplication preserves `cutDens`. -/
theorem cutDens_smul {k : ℝ} (hk : k ≠ 0) (α : n → ℝ) :
    cutDens (k • α) = cutDens α := by
  classical
  simp only [cutDens, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hk, false_or]

/-- Relative cut density $\mathtt{reldens}(\alpha) := \mathtt{dens}(\alpha) / n$. -/
noncomputable def cutRelDens (α : n → ℝ) : ℝ :=
  (cutDens α : ℝ) / (Fintype.card n : ℝ)

/-- Definitional equality for `cutRelDens`. -/
lemma cutRelDens_def (α : n → ℝ) :
    cutRelDens α = (cutDens α : ℝ) / (Fintype.card n : ℝ) :=
  rfl

/-- `0 ≤ cutRelDens α`. -/
lemma cutRelDens_nonneg (α : n → ℝ) :
    0 ≤ cutRelDens α :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `cutRelDens α ≤ 1`. -/
theorem cutRelDens_le_one (α : n → ℝ) :
    cutRelDens α ≤ 1 := by
  rw [cutRelDens_def]
  by_cases h0 : (Fintype.card n : ℝ) = 0
  · simp [h0]
  · have hpos : 0 < (Fintype.card n : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    exact (div_le_one hpos).mpr (by exact_mod_cast cutDens_le_card α)

/-- Nonzero scalar multiplication preserves `cutRelDens`. -/
theorem cutRelDens_smul {k : ℝ} (hk : k ≠ 0) (α : n → ℝ) :
    cutRelDens (k • α) = cutRelDens α := by
  rw [cutRelDens_def, cutRelDens_def, cutDens_smul hk]

/-- Pre-scoring relative density filter removing any candidate cut `(α, β)` whose relative density
exceeds threshold `τ`. -/
def densityFilter (τ : ℝ) (C : Set ((n → ℝ) × ℝ)) : Set ((n → ℝ) × ℝ) :=
  {c ∈ C | cutRelDens c.1 ≤ τ}

/-- Definitional equality for `densityFilter`. -/
lemma densityFilter_def (τ : ℝ) (C : Set ((n → ℝ) × ℝ)) :
    densityFilter τ C = {c ∈ C | cutRelDens c.1 ≤ τ} :=
  rfl

/-- Membership characterization for `densityFilter`. -/
@[simp, grind =]
lemma mem_densityFilter_iff {τ : ℝ} {C : Set ((n → ℝ) × ℝ)} {c : (n → ℝ) × ℝ} :
    c ∈ densityFilter τ C ↔ c ∈ C ∧ cutRelDens c.1 ≤ τ :=
  Iff.rfl

/-- `densityFilter τ C` is a subset of `C`. -/
lemma densityFilter_subset (τ : ℝ) (C : Set ((n → ℝ) × ℝ)) :
    densityFilter τ C ⊆ C :=
  fun _ hc ↦ hc.1

/-- Monotonicity of `densityFilter` in the relative density threshold `τ`. -/
theorem densityFilter_mono_threshold {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (C : Set ((n → ℝ) × ℝ)) :
    densityFilter τ₁ C ⊆ densityFilter τ₂ C :=
  fun _ hc ↦ ⟨hc.1, hc.2.trans hτ⟩

/-- Any threshold `τ ≥ 1` retains every candidate cut in `C`. -/
theorem densityFilter_of_one_le {τ : ℝ} (hτ : 1 ≤ τ) (C : Set ((n → ℝ) × ℝ)) :
    densityFilter τ C = C := by
  ext c
  exact ⟨fun hc ↦ hc.1, fun hc ↦ ⟨hc, (cutRelDens_le_one c.1).trans hτ⟩⟩

/-- Any negative threshold `τ < 0` removes all candidate cuts. -/
theorem densityFilter_of_lt_zero {τ : ℝ} (hτ : τ < 0) (C : Set ((n → ℝ) × ℝ)) :
    densityFilter τ C = ∅ := by
  ext c
  simp only [mem_densityFilter_iff, Set.mem_empty_iff_false, iff_false, not_and, not_le]
  intro _
  exact hτ.trans_le (cutRelDens_nonneg c.1)

/-- Binary stability cut $\sum_{i=1}^N x_i \ge 1$ and fractional point $x_i = 1/N$:
for every $N \ge 1$, the point $x_i = 1/N$ lies in $[0, 1]^N$ and satisfies $\sum_{i=1}^N x_i = 1$,
while for $N \ge 2$ it is strictly fractional and has full cut density $\mathtt{reldens} = 1$. -/
theorem binaryStabilityCut_props {N : ℕ} (hN : 1 ≤ N) :
    let x : Fin N → ℝ := fun _ ↦ 1 / (N : ℝ)
    let α : Fin N → ℝ := fun _ ↦ 1
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      ∑ i : Fin N, x i = 1 ∧
      (2 ≤ N → ∀ i, 0 < x i ∧ x i < 1) ∧
      cutDens α = N ∧
      cutRelDens α = 1 := by
  intro x α
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨fun i ↦ ⟨div_nonneg zero_le_one hN_pos.le, ?_⟩, ?_, fun hN2 i ↦ ?_, ?_, ?_⟩
  · exact (div_le_one hN_pos).mpr (by exact_mod_cast hN)
  · simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  · have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hN2
    exact ⟨div_pos zero_lt_one hN_pos, (div_lt_one hN_pos).mpr hN_gt1⟩
  · classical
    simp [cutDens, α]
  · classical
    simp [cutRelDens_def, cutDens, α, hN_pos.ne']

/-- For any tolerance `ε > 0`, there exists `N ≥ 2` such that the binary stability solution
`x_i = 1 / N` has every coordinate strictly smaller than `ε` while still satisfying
`∑_{i : Fin N} x_i = 1`. -/
theorem exists_binaryStabilityCut_coord_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ i : Fin N, (fun _ : Fin N ↦ (1 : ℝ) / (N : ℝ)) i < ε ∧
      ∑ j : Fin N, (fun _ : Fin N ↦ (1 : ℝ) / (N : ℝ)) j = 1 := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨k + 2, Nat.le_add_left 2 k, fun _ ↦ ⟨?_, ?_⟩⟩
  · have hle : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (k : ℝ) + 1 ≤ ((k + 2 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact one_div_le_one_div_of_le hk1 hk2
    exact hle.trans_lt hk
  · have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hpos.ne']

end CutDensity

end Papers.arxiv_2212_07231
