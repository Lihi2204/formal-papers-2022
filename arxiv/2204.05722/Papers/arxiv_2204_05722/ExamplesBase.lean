module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Amigó, Angel Giménez, "A simplified
   algorithm for the topological entropy of multimodal maps", arXiv:2204.05722 (v1),
   https://arxiv.org/abs/2204.05722, DOI: https://doi.org/10.3390/e16020627. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05722.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Section 6.1–6.3 Multimodal Test-Map Families

Formalizes the smooth unimodal, bimodal, and trimodal test-map families from Sections 6.1–6.3 of
Amigó and Giménez, *"A simplified algorithm for the topological entropy of multimodal maps"*,
`arXiv:2204.05722v1`:

- `Papers.arxiv_2204_05722.gaussianUnimodal`,
  `Papers.arxiv_2204_05722.gaussianUnimodal_isMultimodal`,
  `Papers.arxiv_2204_05722.gaussianUnimodal_half_isMultimodal`,
  `Papers.arxiv_2204_05722.refute_gaussianUnimodal_mapsTo`:
  the 1-modal Gaussian family $f_{\alpha,\beta}(x) = e^{-\alpha^2 x^2} + \beta$ on
  $[-(1 + \beta), 1 + \beta]$ for $\alpha > 0$, $-1 < \beta \le 0$.
- `Papers.arxiv_2204_05722.cubicBimodal`,
  `Papers.arxiv_2204_05722.cubicBimodal_isMultimodal`,
  `Papers.arxiv_2204_05722.cubicBimodal_isBoundaryAnchored_iff`:
  the 2-modal cubic family on $[0, 1]$ with fixed critical points $c_1 = 1/4, c_2 = 3/4$.
- `Papers.arxiv_2204_05722.quarticTrimodal`,
  `Papers.arxiv_2204_05722.quarticCrit1`,
  `Papers.arxiv_2204_05722.quarticTrimodal_hasDerivAt`,
  `Papers.arxiv_2204_05722.quarticTrimodal_isMultimodal`,
  `Papers.arxiv_2204_05722.refute_quarticTrimodal_ordering`,
  `Papers.arxiv_2204_05722.refute_quarticTrimodal_degenerate`:
  the 3-modal quartic polynomial family on $[0, 1]$, its critical points, boundary values,
  derivative factorization, and 3-modality on the ordered-critical-point locus.

## Source correspondence

- `SIMPLIFIEDALGOarXiv2022.tex:764-775`: `gaussianUnimodal`, `gaussianUnimodal_isMultimodal`,
  `gaussianUnimodal_half_isMultimodal`, `gaussianUnimodal_not_isBoundaryAnchored_of_half`,
  `refute_gaussianUnimodal_mapsTo`.
- `SIMPLIFIEDALGOarXiv2022.tex:841-862`: `cubicBimodal`, `cubicBimodal_crit_vals`,
  `cubicBimodal_endpoints`, `cubicBimodal_isMultimodal`, `cubicBimodal_isBoundaryAnchored_iff`.
- `SIMPLIFIEDALGOarXiv2022.tex:913-938`: `quarticTrimodal`, `quarticCrit1`,
  `quarticTrimodal_zero`, `quarticTrimodal_half`, `quarticTrimodal_c3`, `quarticTrimodal_one`,
  `quarticTrimodal_hasDerivAt`, `quarticTrimodal_deriv_crits`, `quarticTrimodal_isMultimodal`,
  `quarticTrimodal_table3_isMultimodal`, `refute_quarticTrimodal_ordering`,
  `refute_quarticTrimodal_degenerate`.

## Formalization Notes

- `SIMPLIFIEDALGOarXiv2022.tex:766-771` (§6.1): the self-map property on
  $[-(1 + \beta), 1 + \beta]$ requires $-(1 + \beta) \le e^{-\alpha^2(1 + \beta)^2} + \beta$
  (automatic for $-1/2 \le \beta \le 0$) and fails at $\alpha = 4, \beta = -3/4$
  (`refute_gaussianUnimodal_mapsTo`).
- `SIMPLIFIEDALGOarXiv2022.tex:915-929` (§6.3): the ordering $c_1 < 1/2$ and 3-modality
  require $(24 - \sqrt{2}) v_2 < (16 + 4\sqrt{2}) v_3$ (satisfied by Table 3 and Fig. 6) and
  fail otherwise (`refute_quarticTrimodal_ordering`, `refute_quarticTrimodal_degenerate`).
- None for Section 6.2.
-/

public section

namespace Papers.arxiv_2204_05722

open Set

/-! ### Section 6.1: 1-Modal Gaussian Family -/

/-- One-modal Gaussian family $f_{\alpha,\beta}(x) = e^{-\alpha^2 x^2} + \beta$. -/
noncomputable def gaussianUnimodal (α β x : ℝ) : ℝ :=
  Real.exp (-α ^ 2 * x ^ 2) + β

/-- Definitional expansion of `gaussianUnimodal`. -/
lemma gaussianUnimodal_def (α β : ℝ) :
    gaussianUnimodal α β = fun x ↦ Real.exp (-α ^ 2 * x ^ 2) + β := by
  unfold gaussianUnimodal; rfl

/-- Evaluation of `gaussianUnimodal` at `x`. -/
@[simp]
lemma gaussianUnimodal_apply (α β x : ℝ) :
    gaussianUnimodal α β x = Real.exp (-α ^ 2 * x ^ 2) + β := by
  unfold gaussianUnimodal; rfl

/-- Critical value of `gaussianUnimodal` at $c_0 = 0$. -/
lemma gaussianUnimodal_crit_val (α β : ℝ) :
    gaussianUnimodal α β 0 = 1 + β := by
  simp

/-- The Gaussian family $f_{\alpha,\beta}$ is a positive-shape unimodal self-map of
$[-(1 + \beta), 1 + \beta]$ with critical point $c_0 = 0$ whenever $\alpha > 0$,
$-1 < \beta$ (in particular $-1 < \beta \le 0$), and
$f_{\alpha,\beta}(1 + \beta) \ge -(1 + \beta)$. -/
theorem gaussianUnimodal_isMultimodal {α β : ℝ} (hα : 0 < α) (hβ1 : -1 < β)
    (hmap : -(1 + β) ≤ Real.exp (-α ^ 2 * (1 + β) ^ 2) + β) :
    IsMultimodal (gaussianUnimodal α β) (-(1 + β)) (1 + β) 1 (fun _ ↦ 0) true := by
  refine ⟨Nat.one_pos, by linarith, fun i j hij ↦ by omega,
    fun _ ↦ ⟨by linarith, by linarith⟩, ?_, ?_, fun j ↦ ?_⟩
  · have hcont : Continuous (fun x : ℝ ↦ Real.exp (-α ^ 2 * x ^ 2) + β) := by fun_prop
    simpa [gaussianUnimodal_def] using hcont.continuousOn
  · intro x hx
    have hx_abs : |x| ≤ 1 + β := abs_le.mpr ⟨hx.1, hx.2⟩
    have hx_sq : x ^ 2 ≤ (1 + β) ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    have hα_sq : 0 ≤ α ^ 2 := sq_nonneg α
    have hlo : -α ^ 2 * (1 + β) ^ 2 ≤ -α ^ 2 * x ^ 2 := by nlinarith
    have hhi : -α ^ 2 * x ^ 2 ≤ 0 := by nlinarith [sq_nonneg x]
    have hexp_lo : Real.exp (-α ^ 2 * (1 + β) ^ 2) ≤ Real.exp (-α ^ 2 * x ^ 2) :=
      Real.exp_le_exp.mpr hlo
    have hexp_hi : Real.exp (-α ^ 2 * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr hhi
    simp only [gaussianUnimodal_apply]
    exact ⟨by linarith, by linarith⟩
  · fin_cases j
    · split_ifs with hcond
      · change StrictMonoOn (gaussianUnimodal α β)
          (Icc (bp (-(1 + β)) (1 + β) (fun _ ↦ 0) 0)
            (bp (-(1 + β)) (1 + β) (fun _ ↦ 0) 1))
        rw [bp_zero, show (1 : Fin 3) = (0 : Fin 1).succ.castSucc from rfl, bp_succ_castSucc]
        intro x hx y hy hxy
        simp only [gaussianUnimodal_apply]
        have hsq : y ^ 2 < x ^ 2 := by nlinarith [hx.2, hy.2]
        have harg : -α ^ 2 * x ^ 2 < -α ^ 2 * y ^ 2 := by nlinarith [sq_pos_of_pos hα]
        exact add_lt_add_left (Real.exp_lt_exp.mpr harg) β
      · exfalso; revert hcond; decide
    · split_ifs with hcond
      · exfalso; revert hcond; decide
      · change StrictAntiOn (gaussianUnimodal α β)
          (Icc (bp (-(1 + β)) (1 + β) (fun _ ↦ 0) 1)
            (bp (-(1 + β)) (1 + β) (fun _ ↦ 0) 2))
        rw [show (1 : Fin 3) = (0 : Fin 1).succ.castSucc from rfl, bp_succ_castSucc,
          show (2 : Fin 3) = Fin.last 2 from rfl, bp_last]
        intro x hx y hy hxy
        simp only [gaussianUnimodal_apply]
        have hsq : x ^ 2 < y ^ 2 := by nlinarith [hx.1, hy.1]
        have harg : -α ^ 2 * y ^ 2 < -α ^ 2 * x ^ 2 := by nlinarith [sq_pos_of_pos hα]
        exact add_lt_add_left (Real.exp_lt_exp.mpr harg) β

/-- For $\alpha > 0$ and $-1/2 \le \beta$ (in particular $-1/2 \le \beta \le 0$), the self-map
condition holds automatically, so `gaussianUnimodal α β` is unimodal on
$[-(1 + \beta), 1 + \beta]$. -/
theorem gaussianUnimodal_half_isMultimodal {α β : ℝ} (hα : 0 < α) (hβ1 : -1 / 2 ≤ β) :
    IsMultimodal (gaussianUnimodal α β) (-(1 + β)) (1 + β) 1 (fun _ ↦ 0) true :=
  gaussianUnimodal_isMultimodal hα (by linarith)
    (by linarith [Real.exp_pos (-α ^ 2 * (1 + β) ^ 2)])

/-- When $\alpha > 0$ and $-1/2 \le \beta$, `gaussianUnimodal α β` is not boundary-anchored on
$[-(1 + \beta), 1 + \beta]$. -/
theorem gaussianUnimodal_not_isBoundaryAnchored_of_half {α β : ℝ} (hα : 0 < α)
    (hβ1 : -1 / 2 ≤ β) :
    ¬ IsBoundaryAnchored (gaussianUnimodal α β) (-(1 + β)) (1 + β) := by
  rw [isBoundaryAnchored_def]
  intro ⟨hmem, _⟩
  have hneg : -α ^ 2 * (-(1 + β)) ^ 2 < 0 := by
    have hpos : 0 < 1 + β := by linarith
    nlinarith [sq_pos_of_pos hα, sq_pos_of_pos hpos]
  have hexp_lt : Real.exp (-α ^ 2 * (-(1 + β)) ^ 2) < 1 := Real.exp_lt_one_iff.mpr hneg
  have hexp_pos : 0 < Real.exp (-α ^ 2 * (-(1 + β)) ^ 2) := Real.exp_pos _
  simp only [gaussianUnimodal_apply, mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with hleft | hright <;> linarith

/-- **Counterexample to unguarded §6.1 Gaussian self-map claim**
(`SIMPLIFIEDALGOarXiv2022.tex:766-771`): for $\alpha = 4 > 0$ and $-1 < \beta = -3/4 \le 0$,
`gaussianUnimodal 4 (-3 / 4)` does not map $[-(1 + \beta), 1 + \beta] = [-1/4, 1/4]$ into
itself (so it is neither `IsMultimodal` nor `IsMultimodalMap` on $[-(1 + \beta), 1 + \beta]$). -/
theorem refute_gaussianUnimodal_mapsTo :
    (0 : ℝ) < 4 ∧ (-1 : ℝ) < -3 / 4 ∧ (-3 / 4 : ℝ) ≤ 0 ∧
      ¬ MapsTo (gaussianUnimodal 4 (-3 / 4))
          (Icc (-(1 + (-3 / 4))) (1 + (-3 / 4)))
          (Icc (-(1 + (-3 / 4))) (1 + (-3 / 4))) ∧
      (∀ (c : Fin 1 → ℝ) (posShape : Bool),
        ¬ IsMultimodal (gaussianUnimodal 4 (-3 / 4))
          (-(1 + (-3 / 4))) (1 + (-3 / 4)) 1 c posShape) ∧
      (∀ c : Fin 1 → ℝ,
        ¬ IsMultimodalMap (gaussianUnimodal 4 (-3 / 4))
          (-(1 + (-3 / 4))) (1 + (-3 / 4)) 1 c) := by
  have h2e : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos 1) zero_lt_two).mpr h2e
  have hval : gaussianUnimodal 4 (-3 / 4) (1 + (-3 / 4)) < -(1 + (-3 / 4)) := by
    simp only [gaussianUnimodal_apply]
    have heq : -(4 : ℝ) ^ 2 * (1 + (-3 / 4)) ^ 2 = -1 := by norm_num
    rw [heq]; linarith
  have hnot :
      ¬ MapsTo (gaussianUnimodal 4 (-3 / 4))
        (Icc (-(1 + (-3 / 4))) (1 + (-3 / 4)))
        (Icc (-(1 + (-3 / 4))) (1 + (-3 / 4))) :=
    fun h ↦ absurd (h ⟨by norm_num, by norm_num⟩).1 (not_le_of_gt hval)
  exact ⟨by norm_num, by norm_num, by norm_num, hnot,
    fun _ _ hf ↦ hnot hf.hf_maps,
    fun _ h ↦ by rw [isMultimodalMap_def] at h; obtain ⟨_, hf⟩ := h; exact hnot hf.hf_maps⟩

/-! ### Section 6.2: 2-Modal Cubic Family -/

/-- Two-modal cubic family $f_{v_1, v_2}(x) = (v_1 - v_2)(16x^3 - 24x^2 + 9x) + v_2$ on
$[0, 1]$. -/
def cubicBimodal (v₁ v₂ x : ℝ) : ℝ :=
  (v₁ - v₂) * (16 * x ^ 3 - 24 * x ^ 2 + 9 * x) + v₂

/-- Definitional expansion of `cubicBimodal`. -/
lemma cubicBimodal_def (v₁ v₂ : ℝ) :
    cubicBimodal v₁ v₂ = fun x ↦ (v₁ - v₂) * (16 * x ^ 3 - 24 * x ^ 2 + 9 * x) + v₂ := by
  unfold cubicBimodal; rfl

/-- Evaluation of `cubicBimodal` at `x`. -/
@[simp]
lemma cubicBimodal_apply (v₁ v₂ x : ℝ) :
    cubicBimodal v₁ v₂ x = (v₁ - v₂) * (16 * x ^ 3 - 24 * x ^ 2 + 9 * x) + v₂ := by
  unfold cubicBimodal; rfl

/-- Critical values of `cubicBimodal v₁ v₂` at the fixed critical points $c_1 = 1/4$ and
$c_2 = 3/4$. -/
lemma cubicBimodal_crit_vals (v₁ v₂ : ℝ) :
    cubicBimodal v₁ v₂ (1 / 4) = v₁ ∧ cubicBimodal v₁ v₂ (3 / 4) = v₂ := by
  constructor <;> simp only [cubicBimodal_apply] <;> ring

/-- Endpoint values of `cubicBimodal v₁ v₂` at $0$ and $1$. -/
lemma cubicBimodal_endpoints (v₁ v₂ : ℝ) :
    cubicBimodal v₁ v₂ 0 = v₂ ∧ cubicBimodal v₁ v₂ 1 = v₁ := by
  constructor <;> simp only [cubicBimodal_apply] <;> ring

private lemma cubicBimodal_sub_factor (v₁ v₂ x y : ℝ) :
    cubicBimodal v₁ v₂ y - cubicBimodal v₁ v₂ x =
      (v₁ - v₂) * (y - x) * (16 * (y ^ 2 + x * y + x ^ 2) - 24 * (y + x) + 9) := by
  simp only [cubicBimodal_apply]
  ring

/-- For $0 \le v_2 < v_1 \le 1$, `cubicBimodal v₁ v₂` is a positive-shape 2-modal map on $[0, 1]$
with critical points $c_1 = 1/4$ and $c_2 = 3/4$. -/
theorem cubicBimodal_isMultimodal {v₁ v₂ : ℝ} (hv2 : 0 ≤ v₂) (hv : v₂ < v₁) (hv1 : v₁ ≤ 1) :
    IsMultimodal (cubicBimodal v₁ v₂) 0 1 2 (fun i ↦ if i.1 = 0 then 1 / 4 else 3 / 4) true := by
  let c : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 1 / 4 else 3 / 4
  have hc0 : c 0 = 1 / 4 := rfl
  have hc1 : c 1 = 3 / 4 := rfl
  have hbp0 : bp (0 : ℝ) 1 c 0 = 0 := bp_zero 0 1 c
  have hbp1 : bp (0 : ℝ) 1 c 1 = 1 / 4 := by
    rw [show (1 : Fin 4) = (0 : Fin 2).succ.castSucc from rfl, bp_succ_castSucc, hc0]
  have hbp2 : bp (0 : ℝ) 1 c 2 = 3 / 4 := by
    rw [show (2 : Fin 4) = (1 : Fin 2).succ.castSucc from rfl, bp_succ_castSucc, hc1]
  have hbp3 : bp (0 : ℝ) 1 c 3 = 1 := bp_last 0 1 c
  have hdiff : 0 < v₁ - v₂ := sub_pos.mpr hv
  have hmono0 : StrictMonoOn (cubicBimodal v₁ v₂) (Icc 0 (1 / 4)) := by
    intro x hx y hy hxy
    have hfac : 16 * (y ^ 2 + x * y + x ^ 2) - 24 * (y + x) + 9 =
        12 * ((1 / 4 - x) + (1 / 4 - y)) +
          16 * ((1 / 4 - x) ^ 2 + (1 / 4 - x) * (1 / 4 - y) + (1 / 4 - y) ^ 2) := by ring
    have hQ : 0 < 16 * (y ^ 2 + x * y + x ^ 2) - 24 * (y + x) + 9 := by
      rw [hfac]; nlinarith [hx.2, hy.2]
    have hsub := cubicBimodal_sub_factor v₁ v₂ x y
    nlinarith [sub_pos.mpr hxy, mul_pos (mul_pos hdiff (sub_pos.mpr hxy)) hQ]
  have hanti1 : StrictAntiOn (cubicBimodal v₁ v₂) (Icc (1 / 4) (3 / 4)) := by
    intro x hx y hy hxy
    have hfac : 16 * (y ^ 2 + x * y + x ^ 2) - 24 * (y + x) + 9 =
        24 * ((x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2) - 8 * (y - x) ^ 2 - 3 := by ring
    have hx_sq : (x - 1 / 2) ^ 2 ≤ 1 / 16 := by nlinarith [hx.1, hx.2]
    have hy_sq : (y - 1 / 2) ^ 2 ≤ 1 / 16 := by nlinarith [hy.1, hy.2]
    have hxy_sq : 0 < (y - x) ^ 2 := sq_pos_of_pos (sub_pos.mpr hxy)
    have hQ : 16 * (y ^ 2 + x * y + x ^ 2) - 24 * (y + x) + 9 < 0 := by
      rw [hfac]; linarith
    have hsub := cubicBimodal_sub_factor v₁ v₂ x y
    have hneg : (v₁ - v₂) * (y - x) *
        (16 * (y ^ 2 + x * y + x ^ 2) - 24 * (y + x) + 9) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hdiff (sub_pos.mpr hxy)) hQ
    linarith
  have hmono2 : StrictMonoOn (cubicBimodal v₁ v₂) (Icc (3 / 4) 1) := by
    intro x hx y hy hxy
    have hfac : 16 * (y ^ 2 + x * y + x ^ 2) - 24 * (y + x) + 9 =
        12 * ((x - 3 / 4) + (y - 3 / 4)) +
          16 * ((x - 3 / 4) ^ 2 + (x - 3 / 4) * (y - 3 / 4) + (y - 3 / 4) ^ 2) := by ring
    have hQ : 0 < 16 * (y ^ 2 + x * y + x ^ 2) - 24 * (y + x) + 9 := by
      rw [hfac]; nlinarith [hx.1, hy.1]
    have hsub := cubicBimodal_sub_factor v₁ v₂ x y
    nlinarith [sub_pos.mpr hxy, mul_pos (mul_pos hdiff (sub_pos.mpr hxy)) hQ]
  have hcont : ContinuousOn (cubicBimodal v₁ v₂) (Icc 0 1) := by
    have hc : Continuous (fun x : ℝ ↦ (v₁ - v₂) * (16 * x ^ 3 - 24 * x ^ 2 + 9 * x) + v₂) := by
      fun_prop
    simpa [cubicBimodal_def] using hc.continuousOn
  have hmaps : MapsTo (cubicBimodal v₁ v₂) (Icc 0 1) (Icc 0 1) := fun x hx ↦ by
    obtain ⟨hc1v, hc2v⟩ := cubicBimodal_crit_vals v₁ v₂
    obtain ⟨he0, he1⟩ := cubicBimodal_endpoints v₁ v₂
    rcases le_or_gt x (1 / 4) with hx1 | hx1
    · have hm0 := hmono0.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hx.1, hx1⟩ hx.1
      have hm1 := hmono0.monotoneOn ⟨hx.1, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1
      exact ⟨by linarith, by linarith⟩
    · rcases le_or_gt x (3 / 4) with hx2 | hx2
      · have hm0 := hanti1.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨hx1.le, hx2⟩ hx1.le
        have hm1 := hanti1.antitoneOn ⟨hx1.le, hx2⟩ ⟨by norm_num, le_rfl⟩ hx2
        exact ⟨by linarith, by linarith⟩
      · have hm0 := hmono2.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hx2.le, hx.2⟩ hx2.le
        have hm1 := hmono2.monotoneOn ⟨hx2.le, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2
        exact ⟨by linarith, by linarith⟩
  refine ⟨by norm_num, zero_lt_one, ?_, ?_, hcont, hmaps, fun j ↦ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij; norm_num
  · intro k
    fin_cases k <;> exact ⟨by norm_num, by norm_num⟩
  · fin_cases j
    · split_ifs with hcond
      · change StrictMonoOn (cubicBimodal v₁ v₂) (Icc (bp 0 1 c 0) (bp 0 1 c 1))
        rwa [hbp0, hbp1]
      · exfalso; revert hcond; decide
    · split_ifs with hcond
      · exfalso; revert hcond; decide
      · change StrictAntiOn (cubicBimodal v₁ v₂) (Icc (bp 0 1 c 1) (bp 0 1 c 2))
        rwa [hbp1, hbp2]
    · split_ifs with hcond
      · change StrictMonoOn (cubicBimodal v₁ v₂) (Icc (bp 0 1 c 2) (bp 0 1 c 3))
        rwa [hbp2, hbp3]
      · exfalso; revert hcond; decide

/-- For $0 \le v_2 < v_1 \le 1$, `cubicBimodal v₁ v₂` is boundary-anchored on $[0, 1]$ if and
only if $v_1 = 1$ and $v_2 = 0$. -/
theorem cubicBimodal_isBoundaryAnchored_iff {v₁ v₂ : ℝ} (hv2 : 0 ≤ v₂) (hv : v₂ < v₁)
    (hv1 : v₁ ≤ 1) :
    IsBoundaryAnchored (cubicBimodal v₁ v₂) 0 1 ↔ v₁ = 1 ∧ v₂ = 0 := by
  rw [isBoundaryAnchored_def]
  obtain ⟨he0, he1⟩ := cubicBimodal_endpoints v₁ v₂
  rw [he0, he1]
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h0 | h0, h1 | h1⟩
    · exact ⟨by linarith, h0⟩
    · exact ⟨h1, h0⟩
    · linarith
    · linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨Or.inl rfl, Or.inr rfl⟩

/-! ### Section 6.3: 3-Modal Quartic Family -/

/-- Three-modal quartic polynomial family $f_{v_2, v_3}$ on $[0, 1]$ parametrized by
$0 \le v_2 < v_3 \le 1$. -/
noncomputable def quarticTrimodal (v₂ v₃ x : ℝ) : ℝ :=
  (4 * ((2 * Real.sqrt 2 - 1) * v₂ - 2 * v₃) * x /
      (2 * (2 * Real.sqrt 2 + 1) * v₃ - 7 * v₂)) *
    (4 * (1 + 2 * Real.sqrt 2) * (x - 1) * (1 - 2 * x) ^ 2 * v₃ +
      (-56 * x ^ 3 + 20 * (4 + Real.sqrt 2) * x ^ 2 -
        (37 + 18 * Real.sqrt 2) * x + 3 * Real.sqrt 2 + 5) * v₂)

/-- Definitional expansion of `quarticTrimodal`. -/
lemma quarticTrimodal_def (v₂ v₃ : ℝ) :
    quarticTrimodal v₂ v₃ = fun x ↦
      (4 * ((2 * Real.sqrt 2 - 1) * v₂ - 2 * v₃) * x /
          (2 * (2 * Real.sqrt 2 + 1) * v₃ - 7 * v₂)) *
        (4 * (1 + 2 * Real.sqrt 2) * (x - 1) * (1 - 2 * x) ^ 2 * v₃ +
          (-56 * x ^ 3 + 20 * (4 + Real.sqrt 2) * x ^ 2 -
            (37 + 18 * Real.sqrt 2) * x + 3 * Real.sqrt 2 + 5) * v₂) := by
  unfold quarticTrimodal; rfl

/-- Evaluation of `quarticTrimodal` at `x`. -/
@[simp]
lemma quarticTrimodal_apply (v₂ v₃ x : ℝ) :
    quarticTrimodal v₂ v₃ x =
      (4 * ((2 * Real.sqrt 2 - 1) * v₂ - 2 * v₃) * x /
          (2 * (2 * Real.sqrt 2 + 1) * v₃ - 7 * v₂)) *
        (4 * (1 + 2 * Real.sqrt 2) * (x - 1) * (1 - 2 * x) ^ 2 * v₃ +
          (-56 * x ^ 3 + 20 * (4 + Real.sqrt 2) * x ^ 2 -
            (37 + 18 * Real.sqrt 2) * x + 3 * Real.sqrt 2 + 5) * v₂) := by
  unfold quarticTrimodal; rfl

/-- First critical point $c_1(v_2, v_3)$ of `quarticTrimodal v₂ v₃`. -/
noncomputable def quarticCrit1 (v₂ v₃ : ℝ) : ℝ :=
  (-Real.sqrt 2 * v₂ - 4 * v₂ + 12 * Real.sqrt 2 * v₃ - 8 * v₃) /
    (8 * (-7 * v₂ + 4 * Real.sqrt 2 * v₃ + 2 * v₃))

/-- Definitional expansion of `quarticCrit1`. -/
lemma quarticCrit1_def (v₂ v₃ : ℝ) :
    quarticCrit1 v₂ v₃ =
      (-Real.sqrt 2 * v₂ - 4 * v₂ + 12 * Real.sqrt 2 * v₃ - 8 * v₃) /
        (8 * (-7 * v₂ + 4 * Real.sqrt 2 * v₃ + 2 * v₃)) := by
  unfold quarticCrit1; rfl

private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt2_cube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
  calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
    _ = 2 * Real.sqrt 2 := by rw [sqrt2_sq]

private lemma sqrt2_four : Real.sqrt 2 ^ 4 = 4 := by
  calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
    _ = 4 := by rw [sqrt2_sq]; norm_num

private lemma sqrt2_five : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
  calc Real.sqrt 2 ^ 5 = Real.sqrt 2 ^ 4 * Real.sqrt 2 := by ring
    _ = 4 * Real.sqrt 2 := by rw [sqrt2_four]

private lemma sqrt2_six : Real.sqrt 2 ^ 6 = 8 := by
  calc Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
    _ = 8 := by rw [sqrt2_sq]; norm_num

private lemma sqrt2_gt : (5 : ℝ) < 4 * Real.sqrt 2 := by
  nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]

private lemma quarticTrimodal_denom_pos {v₂ v₃ : ℝ} (hv2 : 0 ≤ v₂) (hv : v₂ < v₃) :
    0 < 2 * (2 * Real.sqrt 2 + 1) * v₃ - 7 * v₂ := by
  nlinarith [sqrt2_gt]

/-- Evaluation of `quarticTrimodal` at $x = 0$: $f_{v_2, v_3}(0) = 0$ for $0 \le v_2 < v_3$. -/
lemma quarticTrimodal_zero {v₂ v₃ : ℝ} (hv2 : 0 ≤ v₂) (hv : v₂ < v₃) :
    quarticTrimodal v₂ v₃ 0 = 0 := by
  have hD : 2 * (2 * Real.sqrt 2 + 1) * v₃ - 7 * v₂ ≠ 0 :=
    (quarticTrimodal_denom_pos hv2 hv).ne'
  rw [quarticTrimodal_apply, div_mul_eq_mul_div, div_eq_iff hD]
  ring

/-- Evaluation of `quarticTrimodal` at $c_2 = 1/2$: $f_{v_2, v_3}(1/2) = v_2$. -/
lemma quarticTrimodal_half {v₂ v₃ : ℝ} (hv2 : 0 ≤ v₂) (hv : v₂ < v₃) :
    quarticTrimodal v₂ v₃ (1 / 2) = v₂ := by
  have hD : 2 * (2 * Real.sqrt 2 + 1) * v₃ - 7 * v₂ ≠ 0 :=
    (quarticTrimodal_denom_pos hv2 hv).ne'
  rw [quarticTrimodal_apply, div_mul_eq_mul_div, div_eq_iff hD]
  ring_nf
  rw [sqrt2_sq]
  ring

/-- Evaluation of `quarticTrimodal` at $c_3 = (2 + \sqrt{2})/4$: $f_{v_2, v_3}(c_3) = v_3$. -/
lemma quarticTrimodal_c3 {v₂ v₃ : ℝ} (hv2 : 0 ≤ v₂) (hv : v₂ < v₃) :
    quarticTrimodal v₂ v₃ ((2 + Real.sqrt 2) / 4) = v₃ := by
  have hD : 2 * (2 * Real.sqrt 2 + 1) * v₃ - 7 * v₂ ≠ 0 :=
    (quarticTrimodal_denom_pos hv2 hv).ne'
  rw [quarticTrimodal_apply, div_mul_eq_mul_div, div_eq_iff hD]
  ring_nf
  rw [sqrt2_six, sqrt2_five, sqrt2_four, sqrt2_cube, sqrt2_sq]
  ring

/-- Evaluation of `quarticTrimodal` at $x = 1$ for $0 \le v_2 < v_3$. -/
lemma quarticTrimodal_one {v₂ v₃ : ℝ} (hv2 : 0 ≤ v₂) (hv : v₂ < v₃) :
    quarticTrimodal v₂ v₃ 1 =
      4 * (5 * Real.sqrt 2 - 8) * v₂ * ((2 * Real.sqrt 2 - 1) * v₂ - 2 * v₃) /
        (-7 * v₂ + 4 * Real.sqrt 2 * v₃ + 2 * v₃) := by
  have hDeq : 2 * (2 * Real.sqrt 2 + 1) * v₃ - 7 * v₂ =
      -7 * v₂ + 4 * Real.sqrt 2 * v₃ + 2 * v₃ := by ring
  have hD : -7 * v₂ + 4 * Real.sqrt 2 * v₃ + 2 * v₃ ≠ 0 := by
    rw [← hDeq]
    exact (quarticTrimodal_denom_pos hv2 hv).ne'
  rw [quarticTrimodal_apply, hDeq, div_mul_eq_mul_div, div_eq_div_iff hD hD]
  ring

private lemma quarticTrimodal_one_nonneg {v₂ v₃ : ℝ} (hv2 : 0 ≤ v₂) (hv : v₂ < v₃) :
    0 ≤ quarticTrimodal v₂ v₃ 1 := by
  rw [quarticTrimodal_one hv2 hv]
  have hden : 0 < -7 * v₂ + 4 * Real.sqrt 2 * v₃ + 2 * v₃ := by
    have := quarticTrimodal_denom_pos hv2 hv
    linarith
  have h5 : 5 * Real.sqrt 2 - 8 ≤ 0 := by nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]
  have h2 : (2 * Real.sqrt 2 - 1) * v₂ - 2 * v₃ ≤ 0 := by
    have hs : 2 * Real.sqrt 2 - 1 < 2 := by nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]
    nlinarith
  have hnum : 0 ≤ 4 * (5 * Real.sqrt 2 - 8) * v₂ * ((2 * Real.sqrt 2 - 1) * v₂ - 2 * v₃) := by
    have hle : 4 * (5 * Real.sqrt 2 - 8) * v₂ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hv2
    exact mul_nonneg_of_nonpos_of_nonpos hle h2
  exact div_nonneg hnum hden.le

private lemma quarticTrimodal_hasDerivAt_aux {v₂ v₃ : ℝ} (hv2 : 0 ≤ v₂) (hv : v₂ < v₃)
    (x : ℝ) :
    HasDerivAt (quarticTrimodal v₂ v₃)
      (-128 * (2 * v₃ - (2 * Real.sqrt 2 - 1) * v₂) *
        (x - quarticCrit1 v₂ v₃) * (x - 1 / 2) * (x - (2 + Real.sqrt 2) / 4)) x := by
  let D : ℝ := 2 * (2 * Real.sqrt 2 + 1) * v₃ - 7 * v₂
  let K : ℝ := 4 * ((2 * Real.sqrt 2 - 1) * v₂ - 2 * v₃) / D
  let g : ℝ → ℝ := fun t ↦ K * t
  let h : ℝ → ℝ := fun t ↦
    4 * (1 + 2 * Real.sqrt 2) * ((t - 1) * (1 - 2 * t) ^ 2) * v₃ +
      (-56 * t ^ 3 + 20 * (4 + Real.sqrt 2) * t ^ 2 -
        (37 + 18 * Real.sqrt 2) * t + 3 * Real.sqrt 2 + 5) * v₂
  have hg : HasDerivAt g K x := by
    simpa [g] using (hasDerivAt_id' x).const_mul K
  have hh1 : HasDerivAt (fun t : ℝ ↦ (t - 1) * (1 - 2 * t) ^ 2)
      (1 * (1 - 2 * x) ^ 2 + (x - 1) * (2 * (1 - 2 * x) ^ 1 * (-2))) x := by
    have hA : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id' x).sub_const 1
    have hB : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) x :=
      (((hasDerivAt_id' x).const_mul 2).const_sub 1).congr_deriv (by ring)
    exact (HasDerivAt.fun_mul hA (HasDerivAt.fun_pow hB 2)).congr_deriv (by norm_num)
  have hh2 : HasDerivAt
      (fun t : ℝ ↦ -56 * t ^ 3 + 20 * (4 + Real.sqrt 2) * t ^ 2 -
        (37 + 18 * Real.sqrt 2) * t + 3 * Real.sqrt 2 + 5)
      (-56 * (3 * x ^ 2) + 20 * (4 + Real.sqrt 2) * (2 * x) - (37 + 18 * Real.sqrt 2)) x := by
    have p3 : HasDerivAt (fun t : ℝ ↦ -56 * t ^ 3) (-56 * (3 * x ^ 2)) x :=
      ((hasDerivAt_pow 3 x).const_mul (-56)).congr_deriv (by ring)
    have p2 : HasDerivAt (fun t : ℝ ↦ 20 * (4 + Real.sqrt 2) * t ^ 2)
        (20 * (4 + Real.sqrt 2) * (2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_mul (20 * (4 + Real.sqrt 2))).congr_deriv (by ring)
    have p1 : HasDerivAt (fun t : ℝ ↦ (37 + 18 * Real.sqrt 2) * t)
        (37 + 18 * Real.sqrt 2) x := by
      simpa using (hasDerivAt_id' x).const_mul (37 + 18 * Real.sqrt 2)
    exact (((HasDerivAt.fun_add p3 p2).fun_sub p1).add_const (3 * Real.sqrt 2)).add_const 5
  have hh : HasDerivAt h
      (4 * (1 + 2 * Real.sqrt 2) *
          (1 * (1 - 2 * x) ^ 2 + (x - 1) * (2 * (1 - 2 * x) ^ 1 * (-2))) * v₃ +
        (-56 * (3 * x ^ 2) + 20 * (4 + Real.sqrt 2) * (2 * x) -
          (37 + 18 * Real.sqrt 2)) * v₂) x :=
    HasDerivAt.fun_add ((hh1.const_mul (4 * (1 + 2 * Real.sqrt 2))).mul_const v₃)
      (hh2.mul_const v₂)
  have hprod : HasDerivAt (fun t ↦ g t * h t) _ x := HasDerivAt.fun_mul hg hh
  have hfun : (fun t ↦ g t * h t) = quarticTrimodal v₂ v₃ := by
    ext t
    simp only [g, h, K, D, quarticTrimodal_apply]
    ring
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  let D' : ℝ := -7 * v₂ + 4 * Real.sqrt 2 * v₃ + 2 * v₃
  have hD' : D' ≠ 0 := by
    have hD0 := (quarticTrimodal_denom_pos hv2 hv).ne'
    have heq : 2 * (2 * Real.sqrt 2 + 1) * v₃ - 7 * v₂ = D' := by dsimp [D']; ring
    rwa [heq] at hD0
  have h8D : 8 * D' ≠ 0 := mul_ne_zero (by norm_num) hD'
  have hDeq : D = D' := by dsimp [D, D']; ring
  have hc1 : quarticCrit1 v₂ v₃ * (8 * D') =
      -Real.sqrt 2 * v₂ - 4 * v₂ + 12 * Real.sqrt 2 * v₃ - 8 * v₃ := by
    rw [quarticCrit1_def]
    change (_ / (8 * D')) * (8 * D') = _
    rw [div_mul_cancel₀ _ h8D]
  have hKD : K * D' = 4 * ((2 * Real.sqrt 2 - 1) * v₂ - 2 * v₃) := by
    dsimp [K]
    rw [hDeq, div_mul_cancel₀ _ hD']
  have hgD : g x * D' = 4 * ((2 * Real.sqrt 2 - 1) * v₂ - 2 * v₃) * x := by
    dsimp [g]
    rw [mul_right_comm, hKD]
  apply mul_right_cancel₀ h8D
  have hlhs : (K * h x + g x * (4 * (1 + 2 * Real.sqrt 2) *
      (1 * (1 - 2 * x) ^ 2 + (x - 1) * (2 * (1 - 2 * x) ^ 1 * (-2))) * v₃ +
      (-56 * (3 * x ^ 2) + 20 * (4 + Real.sqrt 2) * (2 * x) -
        (37 + 18 * Real.sqrt 2)) * v₂)) * (8 * D') =
      8 * ((K * D') * h x + (g x * D') * (4 * (1 + 2 * Real.sqrt 2) *
        (1 * (1 - 2 * x) ^ 2 + (x - 1) * (2 * (1 - 2 * x) ^ 1 * (-2))) * v₃ +
        (-56 * (3 * x ^ 2) + 20 * (4 + Real.sqrt 2) * (2 * x) -
          (37 + 18 * Real.sqrt 2)) * v₂)) := by ring
  have hrhs : (-128 * (2 * v₃ - (2 * Real.sqrt 2 - 1) * v₂) *
      (x - quarticCrit1 v₂ v₃) * (x - 1 / 2) * (x - (2 + Real.sqrt 2) / 4)) * (8 * D') =
      -128 * (2 * v₃ - (2 * Real.sqrt 2 - 1) * v₂) *
        (x * (8 * D') - quarticCrit1 v₂ v₃ * (8 * D')) *
        (x - 1 / 2) * (x - (2 + Real.sqrt 2) / 4) := by ring
  rw [hlhs, hrhs, hKD, hgD, hc1]
  dsimp [h, D']
  ring_nf
  rw [sqrt2_cube, sqrt2_sq]
  ring

/-- Exact derivative of `quarticTrimodal v₂ v₃` factored over its three critical points. -/
theorem quarticTrimodal_hasDerivAt {v₂ v₃ : ℝ} (hv2 : 0 ≤ v₂) (hv : v₂ < v₃) (x : ℝ) :
    HasDerivAt (quarticTrimodal v₂ v₃)
      (-128 * (2 * v₃ - (2 * Real.sqrt 2 - 1) * v₂) *
        (x - quarticCrit1 v₂ v₃) * (x - 1 / 2) * (x - (2 + Real.sqrt 2) / 4)) x :=
  quarticTrimodal_hasDerivAt_aux hv2 hv x

/-- The derivative of `quarticTrimodal v₂ v₃` vanishes at
$c_1, c_2 = 1/2, c_3 = (2 + \sqrt{2})/4$. -/
lemma quarticTrimodal_deriv_crits {v₂ v₃ : ℝ} (hv2 : 0 ≤ v₂) (hv : v₂ < v₃) :
    deriv (quarticTrimodal v₂ v₃) (quarticCrit1 v₂ v₃) = 0 ∧
      deriv (quarticTrimodal v₂ v₃) (1 / 2) = 0 ∧
      deriv (quarticTrimodal v₂ v₃) ((2 + Real.sqrt 2) / 4) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(quarticTrimodal_hasDerivAt hv2 hv _).deriv]; ring
  · rw [(quarticTrimodal_hasDerivAt hv2 hv _).deriv]; ring
  · rw [(quarticTrimodal_hasDerivAt hv2 hv _).deriv]; ring

/-- The first critical point $c_1(v_2, v_3)$ is strictly positive for $0 \le v_2 < v_3$. -/
lemma quarticCrit1_pos {v₂ v₃ : ℝ} (hv2 : 0 ≤ v₂) (hv : v₂ < v₃) :
    0 < quarticCrit1 v₂ v₃ := by
  have hD : 0 < 8 * (-7 * v₂ + 4 * Real.sqrt 2 * v₃ + 2 * v₃) := by
    have := quarticTrimodal_denom_pos hv2 hv
    linarith
  have hnum : 0 < -Real.sqrt 2 * v₂ - 4 * v₂ + 12 * Real.sqrt 2 * v₃ - 8 * v₃ := by
    have h11 : (12 : ℝ) < 11 * Real.sqrt 2 := by
      nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]
    nlinarith [sqrt2_gt]
  rw [quarticCrit1_def]
  exact div_pos hnum hD

/-- Criterion for the critical-point ordering $c_1(v_2, v_3) < 1/2$. -/
lemma quarticCrit1_lt_half_iff {v₂ v₃ : ℝ} (hv2 : 0 ≤ v₂) (hv : v₂ < v₃) :
    quarticCrit1 v₂ v₃ < 1 / 2 ↔ (24 - Real.sqrt 2) * v₂ < (16 + 4 * Real.sqrt 2) * v₃ := by
  have hD : 0 < 8 * (-7 * v₂ + 4 * Real.sqrt 2 * v₃ + 2 * v₃) := by
    have := quarticTrimodal_denom_pos hv2 hv
    linarith
  rw [quarticCrit1_def, div_lt_iff₀ hD]
  constructor <;> intro h <;> linarith

/-- Global upper bound $f_{v_2, v_3}(x) \le v_3$ for all $x \in \mathbb{R}$ when
$0 \le v_2 < v_3$. -/
lemma quarticTrimodal_le_v3 {v₂ v₃ : ℝ} (hv2 : 0 ≤ v₂) (hv : v₂ < v₃) (x : ℝ) :
    quarticTrimodal v₂ v₃ x ≤ v₃ := by
  let a₂ : ℝ := 32 * (2 * v₃ - (2 * Real.sqrt 2 - 1) * v₂)
  let a₁ : ℝ := 32 * ((Real.sqrt 2 - 1) * v₂ + (Real.sqrt 2 - 2) * v₃)
  have ha₂ : 0 < a₂ := by
    have hs : 2 * Real.sqrt 2 - 1 < 2 := by nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]
    dsimp [a₂]; nlinarith
  let D : ℝ := 2 * (2 * Real.sqrt 2 + 1) * v₃ - 7 * v₂
  have hD : D ≠ 0 := (quarticTrimodal_denom_pos hv2 hv).ne'
  have hf_mul : quarticTrimodal v₂ v₃ x * D =
      4 * ((2 * Real.sqrt 2 - 1) * v₂ - 2 * v₃) * x *
        (4 * (1 + 2 * Real.sqrt 2) * (x - 1) * (1 - 2 * x) ^ 2 * v₃ +
          (-56 * x ^ 3 + 20 * (4 + Real.sqrt 2) * x ^ 2 -
            (37 + 18 * Real.sqrt 2) * x + 3 * Real.sqrt 2 + 5) * v₂) := by
    rw [quarticTrimodal_apply]
    change (_ / D) * _ * D = _
    rw [mul_right_comm, div_mul_cancel₀ _ hD]
  have hid : 4 * a₂ * (v₃ - quarticTrimodal v₂ v₃ x) =
      (x - (2 + Real.sqrt 2) / 4) ^ 2 *
        ((2 * a₂ * x + a₁) ^ 2 + 1024 * (3 - 2 * Real.sqrt 2) * v₂ * (v₃ - v₂)) := by
    apply mul_right_cancel₀ hD
    calc 4 * a₂ * (v₃ - quarticTrimodal v₂ v₃ x) * D
        = 4 * a₂ * (v₃ * D - quarticTrimodal v₂ v₃ x * D) := by ring
      _ = (x - (2 + Real.sqrt 2) / 4) ^ 2 *
            ((2 * a₂ * x + a₁) ^ 2 +
              1024 * (3 - 2 * Real.sqrt 2) * v₂ * (v₃ - v₂)) * D := by
          rw [hf_mul]
          dsimp [D, a₂, a₁]
          ring_nf
          rw [sqrt2_five, sqrt2_four, sqrt2_cube, sqrt2_sq]
          ring
  have h3 : 0 ≤ 3 - 2 * Real.sqrt 2 := by nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]
  have hrhs : 0 ≤ (x - (2 + Real.sqrt 2) / 4) ^ 2 *
      ((2 * a₂ * x + a₁) ^ 2 + 1024 * (3 - 2 * Real.sqrt 2) * v₂ * (v₃ - v₂)) := by
    refine mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h3) hv2) (sub_nonneg.mpr hv.le)
  rw [← hid] at hrhs
  nlinarith

/-- For $0 \le v_2 < v_3 \le 1$ with $(24 - \sqrt{2}) v_2 < (16 + 4\sqrt{2}) v_3$,
`quarticTrimodal v₂ v₃` is a positive-shape 3-modal map on $[0, 1]$ with critical points
$c_1(v_2, v_3) < 1/2 < (2 + \sqrt{2})/4$. -/
theorem quarticTrimodal_isMultimodal {v₂ v₃ : ℝ} (hv2 : 0 ≤ v₂) (hv : v₂ < v₃) (hv1 : v₃ ≤ 1)
    (hord : (24 - Real.sqrt 2) * v₂ < (16 + 4 * Real.sqrt 2) * v₃) :
    IsMultimodal (quarticTrimodal v₂ v₃) 0 1 3
      ![quarticCrit1 v₂ v₃, 1 / 2, (2 + Real.sqrt 2) / 4] true := by
  let c₁ := quarticCrit1 v₂ v₃
  let c₃ := (2 + Real.sqrt 2) / 4
  let c : Fin 3 → ℝ := ![c₁, 1 / 2, c₃]
  let A := 2 * v₃ - (2 * Real.sqrt 2 - 1) * v₂
  have hc₁_pos : 0 < c₁ := quarticCrit1_pos hv2 hv
  have hc₁_lt : c₁ < 1 / 2 := (quarticCrit1_lt_half_iff hv2 hv).mpr hord
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_lt : Real.sqrt 2 < 2 := by nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]
  have hc₂_lt : (1 / 2 : ℝ) < c₃ := by dsimp [c₃]; linarith
  have hc₃_lt : c₃ < 1 := by dsimp [c₃]; linarith
  have hA : 0 < A := by
    have hs : 2 * Real.sqrt 2 - 1 < 2 := by nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]
    dsimp [A]; nlinarith
  have hcont_all : Continuous (quarticTrimodal v₂ v₃) :=
    continuous_iff_continuousAt.mpr fun x ↦ (quarticTrimodal_hasDerivAt hv2 hv x).continuousAt
  have hmono0 : StrictMonoOn (quarticTrimodal v₂ v₃) (Icc 0 c₁) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont_all.continuousOn
      (fun x _ ↦ (quarticTrimodal_hasDerivAt hv2 hv x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have h1 : x - c₁ < 0 := sub_neg.mpr hx.2
    have h2 : x - 1 / 2 < 0 := sub_neg.mpr (hx.2.trans hc₁_lt)
    have h3 : x - c₃ < 0 := sub_neg.mpr (hx.2.trans (hc₁_lt.trans hc₂_lt))
    have hp : (x - c₁) * (x - 1 / 2) * (x - c₃) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h1 h2) h3
    change 0 < -128 * A * (x - c₁) * (x - 1 / 2) * (x - c₃)
    nlinarith [mul_neg_of_neg_of_pos (show -128 * A < 0 by linarith)
      (mul_pos_of_neg_of_neg h1 h2)]
  have hanti1 : StrictAntiOn (quarticTrimodal v₂ v₃) (Icc c₁ (1 / 2)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hcont_all.continuousOn
      (fun x _ ↦ (quarticTrimodal_hasDerivAt hv2 hv x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have h1 : 0 < x - c₁ := sub_pos.mpr hx.1
    have h2 : x - 1 / 2 < 0 := sub_neg.mpr hx.2
    have h3 : x - c₃ < 0 := sub_neg.mpr (hx.2.trans hc₂_lt)
    have hp : 0 < (x - c₁) * (x - 1 / 2) * (x - c₃) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h1 h2) h3
    change -128 * A * (x - c₁) * (x - 1 / 2) * (x - c₃) < 0
    have hneg : -128 * A < 0 := by linarith
    have : -128 * A * (x - c₁) * (x - 1 / 2) * (x - c₃) =
        (-128 * A) * ((x - c₁) * (x - 1 / 2) * (x - c₃)) := by ring
    rw [this]
    exact mul_neg_of_neg_of_pos hneg hp
  have hmono2 : StrictMonoOn (quarticTrimodal v₂ v₃) (Icc (1 / 2) c₃) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont_all.continuousOn
      (fun x _ ↦ (quarticTrimodal_hasDerivAt hv2 hv x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have h1 : 0 < x - c₁ := sub_pos.mpr (hc₁_lt.trans hx.1)
    have h2 : 0 < x - 1 / 2 := sub_pos.mpr hx.1
    have h3 : x - c₃ < 0 := sub_neg.mpr hx.2
    have hp : (x - c₁) * (x - 1 / 2) * (x - c₃) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos h1 h2) h3
    change 0 < -128 * A * (x - c₁) * (x - 1 / 2) * (x - c₃)
    have hneg : -128 * A < 0 := by linarith
    have : -128 * A * (x - c₁) * (x - 1 / 2) * (x - c₃) =
        (-128 * A) * ((x - c₁) * (x - 1 / 2) * (x - c₃)) := by ring
    rw [this]
    exact mul_pos_of_neg_of_neg hneg hp
  have hanti3 : StrictAntiOn (quarticTrimodal v₂ v₃) (Icc c₃ 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hcont_all.continuousOn
      (fun x _ ↦ (quarticTrimodal_hasDerivAt hv2 hv x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have h1 : 0 < x - c₁ := sub_pos.mpr ((hc₁_lt.trans hc₂_lt).trans hx.1)
    have h2 : 0 < x - 1 / 2 := sub_pos.mpr (hc₂_lt.trans hx.1)
    have h3 : 0 < x - c₃ := sub_pos.mpr hx.1
    have hp : 0 < (x - c₁) * (x - 1 / 2) * (x - c₃) :=
      mul_pos (mul_pos h1 h2) h3
    change -128 * A * (x - c₁) * (x - 1 / 2) * (x - c₃) < 0
    have hneg : -128 * A < 0 := by linarith
    have : -128 * A * (x - c₁) * (x - 1 / 2) * (x - c₃) =
        (-128 * A) * ((x - c₁) * (x - 1 / 2) * (x - c₃)) := by ring
    rw [this]
    exact mul_neg_of_neg_of_pos hneg hp
  have hmaps : MapsTo (quarticTrimodal v₂ v₃) (Icc 0 1) (Icc 0 1) := fun x hx ↦ by
    refine ⟨?_, (quarticTrimodal_le_v3 hv2 hv x).trans hv1⟩
    rcases le_or_gt x c₁ with hx1 | hx1
    · have h0 := hmono0.monotoneOn ⟨le_rfl, hc₁_pos.le⟩ ⟨hx.1, hx1⟩ hx.1
      rwa [quarticTrimodal_zero hv2 hv] at h0
    · rcases le_or_gt x (1 / 2) with hx2 | hx2
      · have h1 := hanti1.antitoneOn ⟨hx1.le, hx2⟩ ⟨hc₁_lt.le, le_rfl⟩ hx2
        rw [quarticTrimodal_half hv2 hv] at h1
        exact hv2.trans h1
      · rcases le_or_gt x c₃ with hx3 | hx3
        · have h2 := hmono2.monotoneOn ⟨le_rfl, hc₂_lt.le⟩ ⟨hx2.le, hx3⟩ hx2.le
          rw [quarticTrimodal_half hv2 hv] at h2
          exact hv2.trans h2
        · have h3 := hanti3.antitoneOn ⟨hx3.le, hx.2⟩ ⟨hc₃_lt.le, le_rfl⟩ hx.2
          exact (quarticTrimodal_one_nonneg hv2 hv).trans h3
  have hbp0 : bp (0 : ℝ) 1 c 0 = 0 := bp_zero 0 1 c
  have hbp1 : bp (0 : ℝ) 1 c 1 = c₁ := by
    rw [show (1 : Fin 5) = (0 : Fin 3).succ.castSucc from rfl, bp_succ_castSucc]; rfl
  have hbp2 : bp (0 : ℝ) 1 c 2 = 1 / 2 := by
    rw [show (2 : Fin 5) = (1 : Fin 3).succ.castSucc from rfl, bp_succ_castSucc]; rfl
  have hbp3 : bp (0 : ℝ) 1 c 3 = c₃ := by
    rw [show (3 : Fin 5) = (2 : Fin 3).succ.castSucc from rfl, bp_succ_castSucc]; rfl
  have hbp4 : bp (0 : ℝ) 1 c 4 = 1 := bp_last 0 1 c
  refine ⟨by norm_num, zero_lt_one, ?_, ?_, hcont_all.continuousOn, hmaps, fun j ↦ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [c] <;> linarith
  · intro k
    fin_cases k
    · exact ⟨hc₁_pos, hc₁_lt.trans (by norm_num)⟩
    · exact ⟨by norm_num, by norm_num⟩
    · change c₃ ∈ Ioo 0 1
      exact ⟨by linarith, hc₃_lt⟩
  · fin_cases j
    · split_ifs with hcond
      · change StrictMonoOn (quarticTrimodal v₂ v₃) (Icc (bp 0 1 c 0) (bp 0 1 c 1))
        rwa [hbp0, hbp1]
      · exfalso; revert hcond; decide
    · split_ifs with hcond
      · exfalso; revert hcond; decide
      · change StrictAntiOn (quarticTrimodal v₂ v₃) (Icc (bp 0 1 c 1) (bp 0 1 c 2))
        rwa [hbp1, hbp2]
    · split_ifs with hcond
      · change StrictMonoOn (quarticTrimodal v₂ v₃) (Icc (bp 0 1 c 2) (bp 0 1 c 3))
        rwa [hbp2, hbp3]
      · exfalso; revert hcond; decide
    · split_ifs with hcond
      · exfalso; revert hcond; decide
      · change StrictAntiOn (quarticTrimodal v₂ v₃) (Icc (bp 0 1 c 3) (bp 0 1 c 4))
        rwa [hbp3, hbp4]

/-- Specialization of `quarticTrimodal_isMultimodal` to the parameters $v_2 = 0.7$, $v_3 = 1$. -/
theorem quarticTrimodal_table3_isMultimodal :
    IsMultimodal (quarticTrimodal (7 / 10) 1) 0 1 3
      ![quarticCrit1 (7 / 10) 1, 1 / 2, (2 + Real.sqrt 2) / 4] true := by
  refine quarticTrimodal_isMultimodal (by norm_num) (by norm_num) le_rfl ?_
  nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]

/-- **Counterexample to unguarded §6.3 critical-point ordering**
(`SIMPLIFIEDALGOarXiv2022.tex:915-929`): for $v_2 = 99/100$ and $v_3 = 1$ (satisfying
$0 \le v_2 < v_3 \le 1$ and Fig. 5's domain), we have $1/2 < c_1(v_2, v_3)$, reversing the
claimed ordering $c_1 < c_2 = 1/2 < c_3$. -/
theorem refute_quarticTrimodal_ordering :
    (0 : ℝ) ≤ 99 / 100 ∧ (99 / 100 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      1 / 2 < quarticCrit1 (99 / 100) 1 := by
  have hD : 0 < 8 * (-7 * (99 / 100 : ℝ) + 4 * Real.sqrt 2 * 1 + 2 * 1) := by
    have := quarticTrimodal_denom_pos (v₂ := 99 / 100) (v₃ := 1) (by norm_num) (by norm_num)
    linarith
  refine ⟨by norm_num, by norm_num, le_rfl, ?_⟩
  rw [quarticCrit1_def, lt_div_iff₀ hD]
  nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]

/-- **Counterexample to unguarded §6.3 3-modality** (`SIMPLIFIEDALGOarXiv2022.tex:915-929`):
at the Fig. 5 boundary parameter $v_2 = \frac{16 + 4\sqrt{2}}{24 - \sqrt{2}} \in (0, 1)$, $v_3 = 1$,
we have $c_1 = 1/2$ and `quarticTrimodal v₂ 1` is strictly increasing on $[0, c_3]$ and strictly
decreasing on $[c_3, 1]$, so it is not 3-modal on $[0, 1]$ for any critical tuple or shape. -/
theorem refute_quarticTrimodal_degenerate :
    let v₂ : ℝ := (16 + 4 * Real.sqrt 2) / (24 - Real.sqrt 2)
    0 ≤ v₂ ∧ v₂ < 1 ∧ quarticCrit1 v₂ 1 = 1 / 2 ∧
      (∀ (c : Fin 3 → ℝ) (posShape : Bool),
        ¬ IsMultimodal (quarticTrimodal v₂ 1) 0 1 3 c posShape) ∧
      (∀ c : Fin 3 → ℝ, ¬ IsMultimodalMap (quarticTrimodal v₂ 1) 0 1 3 c) := by
  let v₂ : ℝ := (16 + 4 * Real.sqrt 2) / (24 - Real.sqrt 2)
  have h24 : (0 : ℝ) < 24 - Real.sqrt 2 := by nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]
  have hv2 : 0 ≤ v₂ := div_nonneg (by positivity) h24.le
  have hv : v₂ < 1 := (div_lt_one h24).mpr (by nlinarith [sqrt2_sq, Real.sqrt_nonneg 2])
  have hcrit1 : quarticCrit1 v₂ 1 = 1 / 2 := by
    have hD : 8 * (-7 * v₂ + 4 * Real.sqrt 2 * 1 + 2 * 1) ≠ 0 := by
      have := quarticTrimodal_denom_pos hv2 hv; linarith
    rw [quarticCrit1_def, div_eq_iff hD]
    dsimp only [v₂]
    field_simp [h24.ne']
    ring
  let c₃ : ℝ := (2 + Real.sqrt 2) / 4
  have hc₃_gt : (1 / 2 : ℝ) < c₃ := by
    dsimp [c₃]; nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]
  have hc₃_lt : c₃ < 1 := by
    dsimp [c₃]; nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]
  have hA : 0 < 2 * (1 : ℝ) - (2 * Real.sqrt 2 - 1) * v₂ := by
    have hs : 2 * Real.sqrt 2 - 1 < 2 := by nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]
    nlinarith
  have hderiv : ∀ x : ℝ, HasDerivAt (quarticTrimodal v₂ 1)
      (128 * (2 * 1 - (2 * Real.sqrt 2 - 1) * v₂) * (x - 1 / 2) ^ 2 * (c₃ - x)) x :=
    fun x ↦ (quarticTrimodal_hasDerivAt hv2 hv x).congr_deriv (by rw [hcrit1]; ring)
  have hcont : Continuous (quarticTrimodal v₂ 1) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt
  have hmono01 : StrictMonoOn (quarticTrimodal v₂ 1) (Icc 0 (1 / 2)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont.continuousOn
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact mul_pos (mul_pos (mul_pos (by norm_num) hA) (sq_pos_of_ne_zero (by linarith [hx.2])))
      (by linarith [hx.2])
  have hmono12 : StrictMonoOn (quarticTrimodal v₂ 1) (Icc (1 / 2) c₃) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont.continuousOn
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact mul_pos (mul_pos (mul_pos (by norm_num) hA) (sq_pos_of_ne_zero (by linarith [hx.1])))
      (by linarith [hx.2])
  have hmono : StrictMonoOn (quarticTrimodal v₂ 1) (Icc 0 c₃) := by
    intro x hx y hy hxy
    rcases le_or_gt y (1 / 2) with hy1 | hy1
    · exact hmono01 ⟨hx.1, hxy.le.trans hy1⟩ ⟨hy.1, hy1⟩ hxy
    · rcases lt_or_ge x (1 / 2) with hx1 | hx1
      · calc quarticTrimodal v₂ 1 x < quarticTrimodal v₂ 1 (1 / 2) :=
              hmono01 ⟨hx.1, hx1.le⟩ ⟨by norm_num, le_rfl⟩ hx1
          _ < quarticTrimodal v₂ 1 y := hmono12 ⟨le_rfl, hc₃_gt.le⟩ ⟨hy1.le, hy.2⟩ hy1
      · exact hmono12 ⟨hx1, hx.2⟩ ⟨hy1.le, hy.2⟩ hxy
  have hanti : StrictAntiOn (quarticTrimodal v₂ 1) (Icc c₃ 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hcont.continuousOn
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (by norm_num) hA) (sq_pos_of_ne_zero (by linarith [hx.1])))
      (by linarith [hx.1])
  have hnot : ∀ (c : Fin 3 → ℝ) (posShape : Bool),
      ¬ IsMultimodal (quarticTrimodal v₂ 1) 0 1 3 c posShape := by
    intro c posShape hf
    have hc0 : c 0 ∈ Ioo 0 1 := hf.hc_mem 0
    have hc2 : c 2 ∈ Ioo 0 1 := hf.hc_mem 2
    have h01 : c 0 < c 1 := hf.hc_strict (by decide)
    have h12 : c 1 < c 2 := hf.hc_strict (by decide)
    have hbp0 : bp (0 : ℝ) 1 c 0 = 0 := bp_zero 0 1 c
    have hbp1 : bp (0 : ℝ) 1 c 1 = c 0 := by
      rw [show (1 : Fin 5) = (0 : Fin 3).succ.castSucc from rfl, bp_succ_castSucc]
    have hbp2 : bp (0 : ℝ) 1 c 2 = c 1 := by
      rw [show (2 : Fin 5) = (1 : Fin 3).succ.castSucc from rfl, bp_succ_castSucc]
    have hbp3 : bp (0 : ℝ) 1 c 3 = c 2 := by
      rw [show (3 : Fin 5) = (2 : Fin 3).succ.castSucc from rfl, bp_succ_castSucc]
    have hbp4 : bp (0 : ℝ) 1 c 4 = 1 := bp_last 0 1 c
    rcases le_or_gt (c 1) c₃ with hc1 | hc1
    · cases posShape
      · have hlap := hf.hf_laps 0
        have hcond : (false == decide (Even (0 : Fin 4).1)) = false := by decide
        rw [hcond, ite_eq_right Bool.false_ne_true, show (0 : Fin 4).castSucc = 0 from rfl, hbp0,
          show (0 : Fin 4).succ = 1 from rfl, hbp1] at hlap
        exact absurd (hlap ⟨le_rfl, hc0.1.le⟩ ⟨hc0.1.le, le_rfl⟩ hc0.1)
          (not_lt_of_gt (hmono ⟨le_rfl, hc0.1.le.trans (h01.le.trans hc1)⟩
            ⟨hc0.1.le, h01.le.trans hc1⟩ hc0.1))
      · have hlap := hf.hf_laps 1
        have hcond : (true == decide (Even (1 : Fin 4).1)) = false := by decide
        rw [hcond, ite_eq_right Bool.false_ne_true, show (1 : Fin 4).castSucc = 1 from rfl, hbp1,
          show (1 : Fin 4).succ = 2 from rfl, hbp2] at hlap
        exact absurd (hlap ⟨le_rfl, h01.le⟩ ⟨h01.le, le_rfl⟩ h01)
          (not_lt_of_gt (hmono ⟨hc0.1.le, h01.le.trans hc1⟩ ⟨(hc0.1.trans h01).le, hc1⟩ h01))
    · cases posShape
      · have hlap := hf.hf_laps 3
        have hcond : (false == decide (Even (3 : Fin 4).1)) = true := by decide
        rw [hcond, ite_eq_left rfl, show (3 : Fin 4).castSucc = 3 from rfl, hbp3,
          show (3 : Fin 4).succ = 4 from rfl, hbp4] at hlap
        exact absurd (hlap ⟨le_rfl, hc2.2.le⟩ ⟨hc2.2.le, le_rfl⟩ hc2.2)
          (not_lt_of_gt (hanti ⟨(hc1.trans h12).le, hc2.2.le⟩ ⟨hc₃_lt.le, le_rfl⟩ hc2.2))
      · have hlap := hf.hf_laps 2
        have hcond : (true == decide (Even (2 : Fin 4).1)) = true := by decide
        rw [hcond, ite_eq_left rfl, show (2 : Fin 4).castSucc = 2 from rfl, hbp2,
          show (2 : Fin 4).succ = 3 from rfl, hbp3] at hlap
        exact absurd (hlap ⟨le_rfl, h12.le⟩ ⟨h12.le, le_rfl⟩ h12)
          (not_lt_of_gt (hanti ⟨hc1.le, (h12.trans hc2.2).le⟩ ⟨(hc1.trans h12).le, hc2.2.le⟩ h12))
  exact ⟨hv2, hv, hcrit1, hnot,
    fun c h ↦ by rw [isMultimodalMap_def] at h; obtain ⟨p, hf⟩ := h; exact hnot c p hf⟩

end Papers.arxiv_2204_05722
