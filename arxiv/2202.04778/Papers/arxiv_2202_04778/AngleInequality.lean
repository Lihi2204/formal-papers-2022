module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Dubrovskiy, "Quasi-triangle
   inequality for absolute correlation distance", arXiv:2202.04778 (v1),
   https://arxiv.org/abs/2202.04778. Original paper copyright (c) 2022 Stanislav Dubrovskiy,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Trigonometric Quasi-Triangle Angle Inequality (`arXiv:2202.04778v1`)

Formalization of the scalar angle inequality underlying the $K$-relaxed triangle inequality for
absolute correlation distance (`corrF` and `corrG`) from Stanislav Dubrovskiy,
*"Quasi-triangle inequality for absolute correlation distance"* (`arXiv:2202.04778v1`,
`main.tex`, lines 47–60 and 86–172).

1. **Core trigonometric functions (`corrF`, `corrG`)**: basic bounds, symmetry, $\pi$-reflection
   and $\pi$-shift invariance, and monotonicity of `corrF` on $[0, \pi / 2]$ and $[\pi / 2, \pi]$.
2. **Region $R_1 = [0, \pi / 2] \times [0, \pi / 2]$**: diagonal level-line minimum, diagonal bound
   on $[0, \pi / 4]$, strict lower bound above $1$ on the upper-right triangle $\alpha + \beta \ge
   \pi / 2$, and full inequality `corrF γ ≤ corrG K α β` for $0 \le \gamma \le \alpha + \beta$.
3. **Region $R_2 = [\pi / 2, \pi] \times [0, \pi / 2]$**: monotonicity along constant-sum lines,
   bottom and right boundary estimates for $1 \le K$, additive inequality, and full inequality
   `corrF γ ≤ corrG K α β` for $|\alpha - \beta| \le \gamma \le \pi$.
4. **Regions $R_3, R_4$, full square additive bound, and three-angle theorem
   (`corrF_add_le_corrG`, `corrF_le_corrG`)**: additive inequality `corrF (α + β) ≤ corrG K α β`
   across $[0, \pi] \times [0, \pi]$, and reflection $(\alpha, \beta) \mapsto (\pi - \alpha,
   \pi - \beta)$ reducing $R_3$ and $R_4$ to $R_2$ and $R_1$ under the spherical-triangle bounds
   $|\alpha - \beta| \le \gamma \le \alpha + \beta$ and $\alpha + \beta + \gamma \le 2\pi$.
5. **Motivating example and sharpness of $K = 2$**: explicit counterexample at
   $(\pi / 2, \pi / 4, \pi / 4)$ forcing $K \ge 1 / (2 - \sqrt{2})$, exact quotient formula
   `corrF (2 * α) / corrG 1 α α = 1 + Real.cos α` on $(0, \pi / 4)$, its right-hand limit $2$ as
   $\alpha \to 0^+$, and failure of the inequality for every $K < 2$.

## Main declarations

- `CorrelationDistance.corrF`, `CorrelationDistance.corrF_def`, `CorrelationDistance.corrF_apply`,
  `CorrelationDistance.corrG`, `CorrelationDistance.corrG_def`, `CorrelationDistance.corrG_apply`,
  `CorrelationDistance.corrF_nonneg`, `CorrelationDistance.corrF_le_one`,
  `CorrelationDistance.corrG_nonneg`, `CorrelationDistance.corrG_comm`,
  `CorrelationDistance.corrF_pi_sub`, `CorrelationDistance.corrF_add_pi`,
  `CorrelationDistance.corrG_pi_sub_left`, `CorrelationDistance.corrG_pi_sub_right`,
  `CorrelationDistance.monotoneOn_corrF_Icc_zero_pi_div_two`,
  `CorrelationDistance.antitoneOn_corrF_Icc_pi_div_two_pi`.
- `CorrelationDistance.corrG_diag_le_of_mem_R1`,
  `CorrelationDistance.corrF_two_mul_le_corrG_diag_low`,
  `CorrelationDistance.one_lt_corrG_diag_pi_div_four`,
  `CorrelationDistance.one_lt_corrG_of_mem_R1_high`,
  `CorrelationDistance.corrF_add_le_corrG_R1`, `CorrelationDistance.corrF_le_corrG_R1`.
- `CorrelationDistance.corrG_level_antitone_R2`,
  `CorrelationDistance.corrF_add_le_corrG_R2_bottom`,
  `CorrelationDistance.corrF_add_le_corrG_R2_right`,
  `CorrelationDistance.corrF_add_le_corrG_R2`, `CorrelationDistance.corrF_le_corrG_R2`.
- `CorrelationDistance.corrF_add_le_corrG`, `CorrelationDistance.corrF_le_corrG`.
- `CorrelationDistance.corrF_pi_div_two`, `CorrelationDistance.corrF_pi_div_four`,
  `CorrelationDistance.corrG_one_pi_div_four_lt_corrF_pi_div_two`,
  `CorrelationDistance.corrF_pi_div_two_le_corrG_pi_div_four_iff`,
  `CorrelationDistance.corrG_one_diag_pos`,
  `CorrelationDistance.corrF_two_mul_div_corrG_one_diag`,
  `CorrelationDistance.tendsto_corrF_two_mul_div_corrG_one_diag`,
  `CorrelationDistance.exists_small_angle_corrG_lt_corrF_two_mul`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2202.04778v1`):

- Lines 47–60 (`exmpl`, `qT`): `corrF_pi_div_two`, `corrF_pi_div_four`,
  `corrG_one_pi_div_four_lt_corrF_pi_div_two`, `corrF_pi_div_two_le_corrG_pi_div_four_iff`.
- Lines 86–89 ($f$, $g$): `corrF`, `corrG`.
- Lines 91–125 (`fqTi`, `cts`, `midway`): `corrG_diag_le_of_mem_R1`,
  `corrF_two_mul_le_corrG_diag_low`, `one_lt_corrG_diag_pi_div_four`, `corrF_add_le_corrG_R1`,
  `corrF_add_le_corrG`.
- Line 126 ($R_2$): `corrG_level_antitone_R2`, `corrF_add_le_corrG_R2_bottom`,
  `corrF_add_le_corrG_R2_right`, `corrF_add_le_corrG_R2`.
- Lines 130–136 (`abve1`): `one_lt_corrG_of_mem_R1_high`, `corrF_le_corrG_R1`.
- Lines 137–155 (`mirror_chain`, `range`, `kill`): `corrF_le_corrG_R2`.
- Lines 156–168 (`tiRG2`): `corrF_le_corrG`.
- Lines 170–171 (sharpness): `corrG_one_diag_pos`, `corrF_two_mul_div_corrG_one_diag`,
  `tendsto_corrF_two_mul_div_corrG_one_diag`, `exists_small_angle_corrG_lt_corrF_two_mul`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_04778

namespace CorrelationDistance

open scoped Real Topology

/-! ### 1. Core trigonometric functions and basic properties -/

/-- Absolute-correlation objective function $f(\gamma) = 1 - |\cos \gamma|$. -/
def corrF (γ : ℝ) : ℝ :=
  1 - |Real.cos γ|

/-- Symmetric $K$-scaled bound $g(\alpha, \beta) = K (1 - |\cos \alpha| + (1 - |\cos \beta|))$. -/
def corrG (K α β : ℝ) : ℝ :=
  K * (1 - |Real.cos α| + (1 - |Real.cos β|))

/-- Definitional equality for `corrF`. -/
theorem corrF_def : corrF = fun γ ↦ 1 - |Real.cos γ| :=
  rfl

/-- Evaluation of `corrF` at `γ`. -/
@[simp, grind =]
theorem corrF_apply (γ : ℝ) : corrF γ = 1 - |Real.cos γ| :=
  rfl

/-- Definitional equality for `corrG`. -/
theorem corrG_def : corrG = fun K α β ↦ K * (1 - |Real.cos α| + (1 - |Real.cos β|)) :=
  rfl

/-- Evaluation of `corrG` at `K`, `α`, `β`. -/
@[simp, grind =]
theorem corrG_apply (K α β : ℝ) :
    corrG K α β = K * (1 - |Real.cos α| + (1 - |Real.cos β|)) :=
  rfl

private lemma cos_nonneg_of_mem_Icc_zero_pi_div_two {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) :
    0 ≤ Real.cos x :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩

private lemma cos_nonpos_of_mem_Icc_pi_div_two_pi {x : ℝ} (hx : x ∈ Set.Icc (π / 2) π) :
    Real.cos x ≤ 0 :=
  Real.cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [Real.pi_pos, hx.2])

/-- `corrF` is everywhere nonnegative. -/
theorem corrF_nonneg (γ : ℝ) : 0 ≤ corrF γ := by
  rw [corrF_apply, sub_nonneg]
  exact Real.abs_cos_le_one γ

/-- `corrF` is everywhere bounded above by `1`. -/
theorem corrF_le_one (γ : ℝ) : corrF γ ≤ 1 := by
  rw [corrF_apply, sub_le_self_iff]
  exact abs_nonneg (Real.cos γ)

/-- `corrG K α β` is nonnegative whenever `0 ≤ K`. -/
theorem corrG_nonneg {K : ℝ} (α β : ℝ) (hK : 0 ≤ K) : 0 ≤ corrG K α β := by
  rw [corrG_apply]
  have hα : 0 ≤ 1 - |Real.cos α| := by rw [← corrF_apply]; exact corrF_nonneg α
  have hβ : 0 ≤ 1 - |Real.cos β| := by rw [← corrF_apply]; exact corrF_nonneg β
  positivity

/-- Symmetry of `corrG` in its two angle arguments. -/
theorem corrG_comm (K α β : ℝ) : corrG K α β = corrG K β α := by
  simp only [corrG_apply, add_comm]

/-- Reflection symmetry of `corrF` across `π / 2`: `corrF (π - γ) = corrF γ`. -/
theorem corrF_pi_sub (γ : ℝ) : corrF (π - γ) = corrF γ := by
  simp only [corrF_apply, Real.cos_pi_sub, abs_neg]

/-- Shift invariance of `corrF` by `π`: `corrF (π + γ) = corrF γ`. -/
theorem corrF_add_pi (γ : ℝ) : corrF (π + γ) = corrF γ := by
  simp only [corrF_apply, add_comm π γ, Real.cos_add_pi, abs_neg]

/-- Reflection symmetry of `corrG` in its first angle argument:
`corrG K (π - α) β = corrG K α β`. -/
theorem corrG_pi_sub_left (K α β : ℝ) : corrG K (π - α) β = corrG K α β := by
  simp only [corrG_apply, Real.cos_pi_sub, abs_neg]

/-- Reflection symmetry of `corrG` in its second angle argument:
`corrG K α (π - β) = corrG K α β`. -/
theorem corrG_pi_sub_right (K α β : ℝ) : corrG K α (π - β) = corrG K α β := by
  simp only [corrG_apply, Real.cos_pi_sub, abs_neg]

/-- `corrF` is monotone on `[0, π / 2]`. -/
theorem monotoneOn_corrF_Icc_zero_pi_div_two : MonotoneOn corrF (Set.Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  have hxcos : 0 ≤ Real.cos x := cos_nonneg_of_mem_Icc_zero_pi_div_two hx
  have hycos : 0 ≤ Real.cos y := cos_nonneg_of_mem_Icc_zero_pi_div_two hy
  have hcos : Real.cos y ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith [Real.pi_pos, hy.2]) hxy
  simp only [corrF_apply, abs_of_nonneg hxcos, abs_of_nonneg hycos]
  linarith

/-- `corrF` is antitone on `[π / 2, π]`. -/
theorem antitoneOn_corrF_Icc_pi_div_two_pi : AntitoneOn corrF (Set.Icc (π / 2) π) := by
  intro x hx y hy hxy
  have hx_mem : π - x ∈ Set.Icc 0 (π / 2) := ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩
  have hy_mem : π - y ∈ Set.Icc 0 (π / 2) := ⟨sub_nonneg.mpr hy.2, by linarith [hy.1]⟩
  rw [← corrF_pi_sub x, ← corrF_pi_sub y]
  exact monotoneOn_corrF_Icc_zero_pi_div_two hy_mem hx_mem (sub_le_sub_left hxy π)

/-! ### 2. Region $R_1 = [0, \pi / 2] \times [0, \pi / 2]$ -/

/-- Along any constant-sum line in $R_1 = [0, \pi / 2] \times [0, \pi / 2]$, `corrG K` is
minimized on the diagonal $\alpha = \beta$ when `0 ≤ K`. -/
theorem corrG_diag_le_of_mem_R1 {K α β : ℝ} (hK : 0 ≤ K)
    (hα : α ∈ Set.Icc 0 (π / 2)) (hβ : β ∈ Set.Icc 0 (π / 2)) :
    corrG K ((α + β) / 2) ((α + β) / 2) ≤ corrG K α β := by
  have hm : (α + β) / 2 ∈ Set.Icc 0 (π / 2) :=
    ⟨by linarith [hα.1, hβ.1], by linarith [hα.2, hβ.2]⟩
  have hcα : 0 ≤ Real.cos α := cos_nonneg_of_mem_Icc_zero_pi_div_two hα
  have hcβ : 0 ≤ Real.cos β := cos_nonneg_of_mem_Icc_zero_pi_div_two hβ
  have hcm : 0 ≤ Real.cos ((α + β) / 2) := cos_nonneg_of_mem_Icc_zero_pi_div_two hm
  have hsum : Real.cos α + Real.cos β ≤ 2 * Real.cos ((α + β) / 2) := by
    rw [Real.cos_add_cos]
    exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
  simp only [corrG_apply, abs_of_nonneg hcα, abs_of_nonneg hcβ, abs_of_nonneg hcm]
  nlinarith

/-- Diagonal bound on $[0, \pi / 4]$: `corrF (2 * t) ≤ corrG K t t` whenever `t ∈ [0, π / 4]`
and `2 ≤ K`. -/
theorem corrF_two_mul_le_corrG_diag_low {t K : ℝ}
    (ht : t ∈ Set.Icc 0 (π / 4)) (hK : 2 ≤ K) :
    corrF (2 * t) ≤ corrG K t t := by
  have ht_mem : t ∈ Set.Icc 0 (π / 2) := ⟨ht.1, by linarith [Real.pi_pos, ht.2]⟩
  have h2t_mem : 2 * t ∈ Set.Icc 0 (π / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hct : 0 ≤ Real.cos t := cos_nonneg_of_mem_Icc_zero_pi_div_two ht_mem
  have hc2t : 0 ≤ Real.cos (2 * t) := cos_nonneg_of_mem_Icc_zero_pi_div_two h2t_mem
  have h1 : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
  have h2 : 1 + Real.cos t ≤ K := by linarith [Real.cos_le_one t]
  rw [corrF_apply, corrG_apply, abs_of_nonneg hct, abs_of_nonneg hc2t, Real.cos_two_mul]
  nlinarith

/-- At the midpoint $(\pi / 4, \pi / 4)$ of $R_1$, `1 < corrG K (π / 4) (π / 4)` for `2 ≤ K`. -/
theorem one_lt_corrG_diag_pi_div_four {K : ℝ} (hK : 2 ≤ K) :
    1 < corrG K (π / 4) (π / 4) := by
  have hsqrt : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : 0 < √2 / 2 := by positivity
  simp only [corrG_apply, Real.cos_pi_div_four, abs_of_pos hpos]
  nlinarith

/-- Strict lower bound `1 < corrG K α β` on the upper-right triangle of $R_1$
($\alpha, \beta \in [0, \pi / 2]$ with $\pi / 2 \le \alpha + \beta$) for `2 ≤ K`. -/
theorem one_lt_corrG_of_mem_R1_high {K α β : ℝ} (hK : 2 ≤ K)
    (hα : α ∈ Set.Icc 0 (π / 2)) (hβ : β ∈ Set.Icc 0 (π / 2)) (hsum : π / 2 ≤ α + β) :
    1 < corrG K α β := by
  have hm_mem : (α + β) / 2 ∈ Set.Icc 0 (π / 2) :=
    ⟨by linarith [hα.1, hβ.1], by linarith [hα.2, hβ.2]⟩
  have hpi4_mem : π / 4 ∈ Set.Icc 0 (π / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hf_le : corrF (π / 4) ≤ corrF ((α + β) / 2) :=
    monotoneOn_corrF_Icc_zero_pi_div_two hpi4_mem hm_mem (by linarith)
  have hdiag : corrG K (π / 4) (π / 4) ≤ corrG K ((α + β) / 2) ((α + β) / 2) := by
    simp only [corrG_apply]
    rw [← corrF_apply (π / 4), ← corrF_apply ((α + β) / 2)]
    nlinarith
  exact (one_lt_corrG_diag_pi_div_four hK).trans_le
    (hdiag.trans (corrG_diag_le_of_mem_R1 (by linarith) hα hβ))

/-- Additive inequality on $R_1$: `corrF (α + β) ≤ corrG K α β` for
$\alpha, \beta \in [0, \pi / 2]$ and `2 ≤ K`. -/
theorem corrF_add_le_corrG_R1 {α β K : ℝ}
    (hα : α ∈ Set.Icc 0 (π / 2)) (hβ : β ∈ Set.Icc 0 (π / 2)) (hK : 2 ≤ K) :
    corrF (α + β) ≤ corrG K α β := by
  rcases le_total (α + β) (π / 2) with hle | hge
  · have hm : (α + β) / 2 ∈ Set.Icc 0 (π / 4) :=
      ⟨by linarith [hα.1, hβ.1], by linarith⟩
    calc
      corrF (α + β) = corrF (2 * ((α + β) / 2)) := by ring_nf
      _ ≤ corrG K ((α + β) / 2) ((α + β) / 2) := corrF_two_mul_le_corrG_diag_low hm hK
      _ ≤ corrG K α β := corrG_diag_le_of_mem_R1 (by linarith) hα hβ
  · exact (corrF_le_one _).trans (one_lt_corrG_of_mem_R1_high hK hα hβ hge).le

/-- Full inequality on $R_1$: `corrF γ ≤ corrG K α β` for $\alpha, \beta \in [0, \pi / 2]$,
$0 \le \gamma \le \alpha + \beta$, and `2 ≤ K`. -/
theorem corrF_le_corrG_R1 {α β γ K : ℝ}
    (hα : α ∈ Set.Icc 0 (π / 2)) (hβ : β ∈ Set.Icc 0 (π / 2))
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ α + β) (hK : 2 ≤ K) :
    corrF γ ≤ corrG K α β := by
  rcases le_total (α + β) (π / 2) with hle | hge
  · have hγ_mem : γ ∈ Set.Icc 0 (π / 2) := ⟨hγ0, hγ.trans hle⟩
    have hsum_mem : α + β ∈ Set.Icc 0 (π / 2) := ⟨by linarith [hα.1, hβ.1], hle⟩
    exact (monotoneOn_corrF_Icc_zero_pi_div_two hγ_mem hsum_mem hγ).trans
      (corrF_add_le_corrG_R1 hα hβ hK)
  · exact (corrF_le_one _).trans (one_lt_corrG_of_mem_R1_high hK hα hβ hge).le

/-! ### 3. Region $R_2 = [\pi / 2, \pi] \times [0, \pi / 2]$ -/

/-- Along any constant-sum line $\alpha + \beta = C$ in $R_2 = [\pi / 2, \pi] \times [0, \pi / 2]$,
`corrG K` decreases as $\alpha$ increases when `0 ≤ K`. -/
theorem corrG_level_antitone_R2 {K α₁ α₂ β₁ β₂ : ℝ} (hK : 0 ≤ K)
    (hα₁ : α₁ ∈ Set.Icc (π / 2) π) (hα₂ : α₂ ∈ Set.Icc (π / 2) π)
    (hβ₁ : β₁ ∈ Set.Icc 0 (π / 2)) (hβ₂ : β₂ ∈ Set.Icc 0 (π / 2))
    (hα : α₁ ≤ α₂) (hsum : α₁ + β₁ = α₂ + β₂) :
    corrG K α₂ β₂ ≤ corrG K α₁ β₁ := by
  have hcα₁ : Real.cos α₁ ≤ 0 := cos_nonpos_of_mem_Icc_pi_div_two_pi hα₁
  have hcα₂ : Real.cos α₂ ≤ 0 := cos_nonpos_of_mem_Icc_pi_div_two_pi hα₂
  have hcβ₁ : 0 ≤ Real.cos β₁ := cos_nonneg_of_mem_Icc_zero_pi_div_two hβ₁
  have hcβ₂ : 0 ≤ Real.cos β₂ := cos_nonneg_of_mem_Icc_zero_pi_div_two hβ₂
  have hcosα : Real.cos α₂ ≤ Real.cos α₁ :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos, hα₁.1]) hα₂.2 hα
  have hcosβ : Real.cos β₁ ≤ Real.cos β₂ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hβ₂.1 (by linarith [Real.pi_pos, hβ₁.2]) (by linarith)
  simp only [corrG_apply, abs_of_nonpos hcα₁, abs_of_nonpos hcα₂,
    abs_of_nonneg hcβ₁, abs_of_nonneg hcβ₂]
  nlinarith

/-- Bottom-edge estimate on $R_2$: `corrF α ≤ corrG K α 0` for $\alpha \in [\pi / 2, \pi]$
and `1 ≤ K`. -/
theorem corrF_add_le_corrG_R2_bottom {α K : ℝ}
    (hα : α ∈ Set.Icc (π / 2) π) (hK : 1 ≤ K) :
    corrF α ≤ corrG K α 0 := by
  have hcα : Real.cos α ≤ 0 := cos_nonpos_of_mem_Icc_pi_div_two_pi hα
  have hnn : 0 ≤ 1 + Real.cos α := by linarith [Real.neg_one_le_cos α]
  simp only [corrF_apply, corrG_apply, abs_of_nonpos hcα, Real.cos_zero, abs_one, sub_self,
    add_zero, sub_neg_eq_add]
  exact le_mul_of_one_le_left hnn hK

/-- Right-edge estimate on $R_2$: `corrF (π + β) ≤ corrG K π β` for $\beta \in [0, \pi / 2]$
and `1 ≤ K`. -/
theorem corrF_add_le_corrG_R2_right {β K : ℝ}
    (hβ : β ∈ Set.Icc 0 (π / 2)) (hK : 1 ≤ K) :
    corrF (π + β) ≤ corrG K π β := by
  have hcβ : 0 ≤ Real.cos β := cos_nonneg_of_mem_Icc_zero_pi_div_two hβ
  have hnn : 0 ≤ 1 - Real.cos β := by linarith [Real.cos_le_one β]
  rw [corrF_add_pi]
  simp only [corrF_apply, corrG_apply, Real.cos_pi, abs_neg, abs_one, sub_self, zero_add,
    abs_of_nonneg hcβ]
  exact le_mul_of_one_le_left hnn hK

/-- Additive inequality on $R_2$: `corrF (α + β) ≤ corrG K α β` for
$\alpha \in [\pi / 2, \pi]$, $\beta \in [0, \pi / 2]$, and `2 ≤ K`. -/
theorem corrF_add_le_corrG_R2 {α β K : ℝ}
    (hα : α ∈ Set.Icc (π / 2) π) (hβ : β ∈ Set.Icc 0 (π / 2)) (hK : 2 ≤ K) :
    corrF (α + β) ≤ corrG K α β := by
  rcases le_total (α + β) π with hle | hge
  · have hα₂ : α + β ∈ Set.Icc (π / 2) π := ⟨by linarith [hα.1, hβ.1], hle⟩
    have hβ₂ : (0 : ℝ) ∈ Set.Icc 0 (π / 2) := ⟨le_rfl, by positivity⟩
    have hbot : corrF (α + β) ≤ corrG K (α + β) 0 :=
      corrF_add_le_corrG_R2_bottom hα₂ (by linarith)
    have hlev : corrG K (α + β) 0 ≤ corrG K α β :=
      corrG_level_antitone_R2 (by linarith) hα hα₂ hβ hβ₂ (by linarith [hβ.1]) (by ring)
    exact hbot.trans hlev
  · have hα₂ : π ∈ Set.Icc (π / 2) π := ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hβ₂ : α + β - π ∈ Set.Icc 0 (π / 2) :=
      ⟨sub_nonneg.mpr hge, by linarith [hα.2, hβ.2]⟩
    have hr : corrF (π + (α + β - π)) ≤ corrG K π (α + β - π) :=
      corrF_add_le_corrG_R2_right hβ₂ (by linarith)
    have hlev : corrG K π (α + β - π) ≤ corrG K α β :=
      corrG_level_antitone_R2 (by linarith) hα hα₂ hβ hβ₂ hα.2 (by ring)
    simpa only [add_sub_cancel] using hr.trans hlev

/-- Full inequality on $R_2$: `corrF γ ≤ corrG K α β` for $\alpha \in [\pi / 2, \pi]$,
$\beta \in [0, \pi / 2]$, $|\alpha - \beta| \le \gamma \le \pi$, and `2 ≤ K`. -/
theorem corrF_le_corrG_R2 {α β γ K : ℝ}
    (hα : α ∈ Set.Icc (π / 2) π) (hβ : β ∈ Set.Icc 0 (π / 2))
    (hγ1 : |α - β| ≤ γ) (hγ2 : γ ≤ π) (hK : 2 ≤ K) :
    corrF γ ≤ corrG K α β := by
  have hpiα : π - α ∈ Set.Icc 0 (π / 2) := ⟨sub_nonneg.mpr hα.2, by linarith [hα.1]⟩
  rcases le_total (α - β) (π / 2) with hle | hge
  · have hsum : π / 2 ≤ (π - α) + β := by linarith
    have hgt : 1 < corrG K (π - α) β := one_lt_corrG_of_mem_R1_high hK hpiα hβ hsum
    rw [corrG_pi_sub_left] at hgt
    exact (corrF_le_one γ).trans hgt.le
  · have hab : 0 ≤ α - β := by linarith [Real.pi_pos]
    have hle_γ : α - β ≤ γ := by simpa only [abs_of_nonneg hab] using hγ1
    have hsub_mem : α - β ∈ Set.Icc (π / 2) π := ⟨hge, by linarith [hα.2, hβ.1]⟩
    have hγ_mem : γ ∈ Set.Icc (π / 2) π := ⟨hge.trans hle_γ, hγ2⟩
    have h1 : corrF γ ≤ corrF (α - β) :=
      antitoneOn_corrF_Icc_pi_div_two_pi hsub_mem hγ_mem hle_γ
    have h2 : corrF (α - β) = corrF ((π - α) + β) := by
      rw [← corrF_pi_sub (α - β)]
      ring_nf
    have h3 : corrF ((π - α) + β) ≤ corrG K (π - α) β :=
      corrF_add_le_corrG_R1 hpiα hβ hK
    rw [corrG_pi_sub_left] at h3
    exact h1.trans (h2 ▸ h3)

/-! ### 4. Regions $R_3, R_4$ and full three-angle theorem -/

/-- Additive quasi-triangle inequality on $[0, \pi] \times [0, \pi]$: for
$\alpha, \beta \in [0, \pi]$ and $K \ge 2$, `corrF (α + β) ≤ corrG K α β`. -/
theorem corrF_add_le_corrG {α β K : ℝ}
    (hα : α ∈ Set.Icc 0 π) (hβ : β ∈ Set.Icc 0 π) (hK : 2 ≤ K) :
    corrF (α + β) ≤ corrG K α β := by
  rcases le_total β (π / 2) with hβ_le | hβ_ge
  · rcases le_total α (π / 2) with hα_le | hα_ge
    · exact corrF_add_le_corrG_R1 ⟨hα.1, hα_le⟩ ⟨hβ.1, hβ_le⟩ hK
    · exact corrF_add_le_corrG_R2 ⟨hα_ge, hα.2⟩ ⟨hβ.1, hβ_le⟩ hK
  · rcases le_total α (π / 2) with hα_le | hα_ge
    · rw [add_comm, corrG_comm]
      exact corrF_add_le_corrG_R2 ⟨hβ_ge, hβ.2⟩ ⟨hα.1, hα_le⟩ hK
    · have hA : π - α ∈ Set.Icc 0 (π / 2) := ⟨sub_nonneg.mpr hα.2, by linarith⟩
      have hB : π - β ∈ Set.Icc 0 (π / 2) := ⟨sub_nonneg.mpr hβ.2, by linarith⟩
      have h_eq : corrF (α + β) = corrF ((π - α) + (π - β)) := by
        have hring : (π - α) + (π - β) = π + (π - (α + β)) := by ring
        rw [hring, corrF_add_pi, corrF_pi_sub]
      rw [h_eq, ← corrG_pi_sub_left, ← corrG_pi_sub_right]
      exact corrF_add_le_corrG_R1 hA hB hK

/-- Full three-angle quasi-triangle inequality: for $\alpha, \beta, \gamma \in [0, \pi]$
satisfying $|\alpha - \beta| \le \gamma \le \alpha + \beta$ and
$\alpha + \beta + \gamma \le 2\pi$, and any $K \ge 2$, `corrF γ ≤ corrG K α β`. -/
theorem corrF_le_corrG {α β γ K : ℝ}
    (hα0 : 0 ≤ α) (hαπ : α ≤ π) (hβ0 : 0 ≤ β) (hβπ : β ≤ π)
    (hγ0 : 0 ≤ γ) (hγπ : γ ≤ π) (h_tri1 : |α - β| ≤ γ) (h_tri2 : γ ≤ α + β)
    (h_sum : α + β + γ ≤ 2 * π) (hK : 2 ≤ K) :
    corrF γ ≤ corrG K α β := by
  rcases le_total β (π / 2) with hβ_le | hβ_ge
  · rcases le_total α (π / 2) with hα_le | hα_ge
    · exact corrF_le_corrG_R1 ⟨hα0, hα_le⟩ ⟨hβ0, hβ_le⟩ hγ0 h_tri2 hK
    · exact corrF_le_corrG_R2 ⟨hα_ge, hαπ⟩ ⟨hβ0, hβ_le⟩ h_tri1 hγπ hK
  · have hB : π - β ∈ Set.Icc 0 (π / 2) := ⟨sub_nonneg.mpr hβπ, by linarith⟩
    rw [← corrG_pi_sub_left, ← corrG_pi_sub_right]
    rcases le_total α (π / 2) with hα_le | hα_ge
    · have hA : π - α ∈ Set.Icc (π / 2) π := ⟨by linarith, sub_le_self π hα0⟩
      have hdiff : |(π - α) - (π - β)| ≤ γ := by
        simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using h_tri1
      exact corrF_le_corrG_R2 hA hB hdiff hγπ hK
    · have hA : π - α ∈ Set.Icc 0 (π / 2) := ⟨sub_nonneg.mpr hαπ, by linarith⟩
      exact corrF_le_corrG_R1 hA hB hγ0 (by linarith) hK

/-! ### 5. Motivating example and sharpness of $K = 2$ -/

/-- Evaluation of `corrF` at `π / 2`: `corrF (π / 2) = 1`. -/
theorem corrF_pi_div_two : corrF (π / 2) = 1 := by
  simp only [corrF_apply, Real.cos_pi_div_two, abs_zero, sub_zero]

/-- Evaluation of `corrF` at `π / 4`: `corrF (π / 4) = 1 - √2 / 2`. -/
theorem corrF_pi_div_four : corrF (π / 4) = 1 - √2 / 2 := by
  have hpos : 0 ≤ √2 / 2 := by positivity
  simp only [corrF_apply, Real.cos_pi_div_four, abs_of_nonneg hpos]

/-- Failure of the unrelaxed triangle inequality (`K = 1`) at angles
$(\pi / 2, \pi / 4, \pi / 4)$. -/
theorem corrG_one_pi_div_four_lt_corrF_pi_div_two :
    corrG 1 (π / 4) (π / 4) < corrF (π / 2) := by
  have hsqrt : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hpos : 0 ≤ √2 / 2 := by positivity
  rw [corrF_pi_div_two]
  simp only [corrG_apply, Real.cos_pi_div_four, abs_of_nonneg hpos, one_mul]
  linarith

/-- Sharp threshold for the $(\pi / 2, \pi / 4, \pi / 4)$ example:
`corrF (π / 2) ≤ corrG K (π / 4) (π / 4) ↔ 1 / (2 - √2) ≤ K`. -/
theorem corrF_pi_div_two_le_corrG_pi_div_four_iff (K : ℝ) :
    corrF (π / 2) ≤ corrG K (π / 4) (π / 4) ↔ 1 / (2 - √2) ≤ K := by
  have hsqrt : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hden : 0 < 2 - √2 := sub_pos.mpr hsqrt
  have hpos : 0 ≤ √2 / 2 := by positivity
  rw [corrF_pi_div_two]
  simp only [corrG_apply, Real.cos_pi_div_four, abs_of_nonneg hpos]
  have hring : 1 - √2 / 2 + (1 - √2 / 2) = 2 - √2 := by ring
  rw [hring, div_le_iff₀ hden]

/-- Strict positivity of `corrG 1 α α` for `α ∈ (0, π / 4)`. -/
theorem corrG_one_diag_pos {α : ℝ} (hα : α ∈ Set.Ioo 0 (π / 4)) : 0 < corrG 1 α α := by
  have hα_mem : α ∈ Set.Icc 0 (π / 2) := ⟨hα.1.le, by linarith [Real.pi_pos, hα.2]⟩
  have hcα : 0 ≤ Real.cos α := cos_nonneg_of_mem_Icc_zero_pi_div_two hα_mem
  have hlt : Real.cos α < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα.1.le, by linarith [Real.pi_pos, hα.2]⟩ hα.1
  simp only [corrG_apply, abs_of_nonneg hcα, one_mul]
  linarith

/-- Exact ratio identity `corrF (2 * α) / corrG 1 α α = 1 + Real.cos α` for
`α ∈ (0, π / 4)`. -/
theorem corrF_two_mul_div_corrG_one_diag {α : ℝ} (hα : α ∈ Set.Ioo 0 (π / 4)) :
    corrF (2 * α) / corrG 1 α α = 1 + Real.cos α := by
  have hpos : 0 < corrG 1 α α := corrG_one_diag_pos hα
  have hα_mem : α ∈ Set.Icc 0 (π / 2) := ⟨hα.1.le, by linarith [Real.pi_pos, hα.2]⟩
  have h2α_mem : 2 * α ∈ Set.Icc 0 (π / 2) := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hcα : 0 ≤ Real.cos α := cos_nonneg_of_mem_Icc_zero_pi_div_two hα_mem
  have hc2α : 0 ≤ Real.cos (2 * α) := cos_nonneg_of_mem_Icc_zero_pi_div_two h2α_mem
  rw [div_eq_iff hpos.ne', corrF_apply, corrG_apply, abs_of_nonneg hcα, abs_of_nonneg hc2α,
    Real.cos_two_mul, one_mul]
  ring

/-- Right-hand limit of `corrF (2 * α) / corrG 1 α α` as `α → 0⁺` equals `2`. -/
theorem tendsto_corrF_two_mul_div_corrG_one_diag :
    Filter.Tendsto (fun α ↦ corrF (2 * α) / corrG 1 α α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
  have hlim : Filter.Tendsto (fun α ↦ 1 + Real.cos α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have h0 : (1 : ℝ) + Real.cos 0 = 2 := by norm_num
    rw [← h0]
    exact (continuous_const.add Real.continuous_cos).continuousWithinAt.tendsto
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 4)] with α hα
  exact (corrF_two_mul_div_corrG_one_diag hα).symm

/-- Sharpness of `K = 2`: for every `K < 2`, there exists `α ∈ (0, π / 4)` with
`corrG K α α < corrF (2 * α)`. -/
theorem exists_small_angle_corrG_lt_corrF_two_mul {K : ℝ} (hK : K < 2) :
    ∃ α ∈ Set.Ioo 0 (π / 4), corrG K α α < corrF (2 * α) := by
  have h_ev : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      α ∈ Set.Ioo 0 (π / 4) ∧ K < corrF (2 * α) / corrG 1 α α := by
    have h1 : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0), α ∈ Set.Ioo 0 (π / 4) :=
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 4)
    have h2 : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0), K < corrF (2 * α) / corrG 1 α α :=
      tendsto_corrF_two_mul_div_corrG_one_diag.eventually (Ioi_mem_nhds hK)
    exact h1.and h2
  obtain ⟨α, hα, hlt⟩ := h_ev.exists
  refine ⟨α, hα, ?_⟩
  have hpos : 0 < corrG 1 α α := corrG_one_diag_pos hα
  have hmul : K * corrG 1 α α < corrF (2 * α) := (lt_div_iff₀ hpos).mp hlt
  have hG : corrG K α α = K * corrG 1 α α := by
    simp only [corrG_apply, one_mul]
  rwa [hG]

end CorrelationDistance

end Papers.arxiv_2202_04778
