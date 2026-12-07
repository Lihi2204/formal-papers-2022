module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang,
   Cheng-Shang Chang, Duan-Shin Lee, "Degree-degree Correlated Low-density Parity-check Codes
   Over a Binary Erasure Channel", arXiv:2211.07085 (v2), https://arxiv.org/abs/2211.07085.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07085.Defs
import Papers.arxiv_2211_07085.GeneralConstruction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marginal-Preserving Coupling Polytopes and Benchmark LDPC Ensembles (`arXiv:2211.07085v2`)

Marginal-invariance of induced node distributions and normalized load across bivariate couplings,
exact characterization of the `4 × 2` marginal-preserving edge-degree coupling polytope, and
concrete correlated vs. independent benchmark ensembles (Shokrollahi–Storn, Richardson–Urbanke,
and the Bazzi–Richardson–Urbanke parametric rate-one-half family) for Hsiao-Wen Yu, Cheng-En Lee,
Ruhui Zhang, Cheng-Shang Chang, and Duan-Shin Lee, *Degree-degree Correlated Low-density
Parity-check Codes Over a Binary Erasure Channel* (`arXiv:2211.07085v2`), formalized under
standard Lean axioms.

## Main declarations

- **Marginal-preserving coupling invariance and `4 × 2` coupling polytope**:
  `BivariateEdgeEnsemble.invariants_eq_of_marginals_eq`, `fourByTwoJointProb`,
  `eq_fourByTwoJointProb_of_marginals`, `fourByTwoJointProb_nonneg_iff`,
  `fourByTwo_independent_bounds`, `fourByTwoEnsemble`, `fourByTwoIndependentEnsemble`,
  `fourByTwoEnsemble_varEdgeMarginal`, `fourByTwoEnsemble_checkEdgeMarginal`,
  `fourByTwoIndependentEnsemble_jointProb_eq_mul`, `fourByTwoEnsemble_invariants_eq`.
- **Shokrollahi and Storn (2000) benchmark ensembles**:
  `shokrollahiStornIndependent`, `shokrollahiStornCorrelated`,
  `shokrollahiStornIndependent_jointProb_eq_mul`, `shokrollahiStornCorrelated_ne_independent`,
  `shokrollahiStorn_preserves_invariants`, `shokrollahiStornIndependent_normalizedLoad_approx`.
- **Richardson and Urbanke (2008) benchmark ensembles**:
  `richardsonUrbankeIndependent`, `richardsonUrbankeCorrelated`,
  `richardsonUrbankeIndependent_jointProb_eq_mul`, `richardsonUrbankeCorrelated_ne_independent`,
  `richardsonUrbanke_preserves_invariants`, `richardsonUrbankeIndependent_normalizedLoad_approx`.
- **Bazzi, Richardson, and Urbanke (2004) parametric family**:
  `bazziIndependentEnsemble`, `bazziIndependentEnsemble_jointProb_eq`,
  `bazziIndependentEnsemble_varEdgeMarginal`, `bazziIndependentEnsemble_checkEdgeMarginal`,
  `bazziIndependentEnsemble_jointProb_eq_mul`, `bazziIndependentEnsemble_avgVarDeg`,
  `bazziIndependentEnsemble_avgCheckDeg`, `bazziIndependentEnsemble_normalizedLoad`,
  `bazziIndependentEnsemble_varNodeDist_three`, `bazziIndependentEnsemble_varNodeDist_four`,
  `bazziIndependentEnsemble_checkNodeDist_seven`, `bazziIndependentEnsemble_checkNodeDist_eight`,
  `bazziCorrelatedJointProb`, `bazziCorrelatedJointProb_nonneg_iff`, `bazziCorrelatedEnsemble`,
  `bazziCorrelatedEnsemble_eq_independent`, `bazziCorrelatedEnsemble_preserves_invariants`,
  `bazziCorrelatedEnsemble_stubConservation`, `bazziIndependent01115`, `bazziCorrelated01115`,
  `bazziCorrelated01115_ne_independent`, `bazzi01115_preserves_invariants`.

## Source correspondence

Anchored to `arXiv2023.tex` (`arXiv:2211.07085v2`):
- Section IV-B and Appendix D.1
  (`\label{sec:appdetail}`, `\label{eq:ss0000app}`–`\label{eq:impr1111a}`):
  `fourByTwoJointProb`, `fourByTwoJointProb_nonneg_iff`, `fourByTwoEnsemble`,
  `shokrollahiStornIndependent`, `shokrollahiStornCorrelated`.
- Section IV-B and Appendix D.2 (`\label{eq:modern0000}`–`\label{eq:impr1111b}`):
  `richardsonUrbankeIndependent`, `richardsonUrbankeCorrelated`.
- Appendix D.3 (`\label{eq:bazz0000}`–`\label{eq:impr1111c}`):
  `bazziIndependentEnsemble`, `bazziCorrelatedEnsemble`, `bazziIndependent01115`,
  `bazziCorrelated01115`.
-/

public section

namespace Papers.arxiv_2211_07085

open scoped BigOperators
open Finset

/-! ### 1. Marginal-Invariance and the General `4 × 2` Coupling Polytope -/

/-- Any two `BivariateEdgeEnsemble`s with identical degree supports and identical variable-end and
check-end edge marginals induce identical inverse average degrees, average degrees, normalized
load, and variable- and check-node degree distributions. -/
theorem BivariateEdgeEnsemble.invariants_eq_of_marginals_eq {B₁ B₂ : BivariateEdgeEnsemble}
    (hvar : B₁.varDegs = B₂.varDegs) (hcheck : B₁.checkDegs = B₂.checkDegs)
    (hvm : B₁.varEdgeMarginal = B₂.varEdgeMarginal)
    (hcm : B₁.checkEdgeMarginal = B₂.checkEdgeMarginal) :
    B₁.invAvgVarDeg = B₂.invAvgVarDeg ∧ B₁.invAvgCheckDeg = B₂.invAvgCheckDeg ∧
      B₁.avgVarDeg = B₂.avgVarDeg ∧ B₁.avgCheckDeg = B₂.avgCheckDeg ∧
      B₁.normalizedLoad = B₂.normalizedLoad ∧
      B₁.varNodeDist = B₂.varNodeDist ∧ B₁.checkNodeDist = B₂.checkNodeDist := by
  have hiv : B₁.invAvgVarDeg = B₂.invAvgVarDeg := by
    rw [B₁.invAvgVarDeg_def, B₂.invAvgVarDeg_def, hvar, hvm]
  have hic : B₁.invAvgCheckDeg = B₂.invAvgCheckDeg := by
    rw [B₁.invAvgCheckDeg_def, B₂.invAvgCheckDeg_def, hcheck, hcm]
  have hav : B₁.avgVarDeg = B₂.avgVarDeg := by rw [B₁.avgVarDeg_def, B₂.avgVarDeg_def, hiv]
  have hac : B₁.avgCheckDeg = B₂.avgCheckDeg := by
    rw [B₁.avgCheckDeg_def, B₂.avgCheckDeg_def, hic]
  exact ⟨hiv, hic, hav, hac, by rw [B₁.normalizedLoad_def, B₂.normalizedLoad_def, hac, hav],
    by rw [B₁.varNodeDist_def, B₂.varNodeDist_def, hvar, hvm, hiv],
    by rw [B₁.checkNodeDist_def, B₂.checkNodeDist_def, hcheck, hcm, hic]⟩

/-- Joint probability function on `{d₁, d₂, d₃, d₄} × {c₁, c₂}` determined by variable-edge
marginal weights `(px₁, px₂, px₃, px₄)`, first check-edge marginal weight `qy₁`, and first-column
entries `(p₁₁, p₂₁, p₃₁)`. -/
noncomputable def fourByTwoJointProb (d₁ d₂ d₃ d₄ c₁ c₂ : ℕ)
    (px₁ px₂ px₃ px₄ qy₁ p₁₁ p₂₁ p₃₁ : ℝ) (x y : ℕ) : ℝ :=
  if x = d₁ ∧ y = c₁ then p₁₁ else if x = d₁ ∧ y = c₂ then px₁ - p₁₁
  else if x = d₂ ∧ y = c₁ then p₂₁ else if x = d₂ ∧ y = c₂ then px₂ - p₂₁
  else if x = d₃ ∧ y = c₁ then p₃₁ else if x = d₃ ∧ y = c₂ then px₃ - p₃₁
  else if x = d₄ ∧ y = c₁ then qy₁ - (p₁₁ + p₂₁ + p₃₁)
  else if x = d₄ ∧ y = c₂ then px₄ - (qy₁ - (p₁₁ + p₂₁ + p₃₁)) else 0

lemma fourByTwoJointProb_def (d₁ d₂ d₃ d₄ c₁ c₂ : ℕ) (px₁ px₂ px₃ px₄ qy₁ p₁₁ p₂₁ p₃₁ : ℝ) :
    fourByTwoJointProb d₁ d₂ d₃ d₄ c₁ c₂ px₁ px₂ px₃ px₄ qy₁ p₁₁ p₂₁ p₃₁ = fun x y : ℕ ↦
      if x = d₁ ∧ y = c₁ then p₁₁ else if x = d₁ ∧ y = c₂ then px₁ - p₁₁
      else if x = d₂ ∧ y = c₁ then p₂₁ else if x = d₂ ∧ y = c₂ then px₂ - p₂₁
      else if x = d₃ ∧ y = c₁ then p₃₁ else if x = d₃ ∧ y = c₂ then px₃ - p₃₁
      else if x = d₄ ∧ y = c₁ then qy₁ - (p₁₁ + p₂₁ + p₃₁)
      else if x = d₄ ∧ y = c₂ then px₄ - (qy₁ - (p₁₁ + p₂₁ + p₃₁)) else 0 := by rfl

@[simp, grind =]
theorem fourByTwoJointProb_apply (d₁ d₂ d₃ d₄ c₁ c₂ : ℕ) (px₁ px₂ px₃ px₄ qy₁ p₁₁ p₂₁ p₃₁ : ℝ)
    (x y : ℕ) :
    fourByTwoJointProb d₁ d₂ d₃ d₄ c₁ c₂ px₁ px₂ px₃ px₄ qy₁ p₁₁ p₂₁ p₃₁ x y =
      if x = d₁ ∧ y = c₁ then p₁₁ else if x = d₁ ∧ y = c₂ then px₁ - p₁₁
      else if x = d₂ ∧ y = c₁ then p₂₁ else if x = d₂ ∧ y = c₂ then px₂ - p₂₁
      else if x = d₃ ∧ y = c₁ then p₃₁ else if x = d₃ ∧ y = c₂ then px₃ - p₃₁
      else if x = d₄ ∧ y = c₁ then qy₁ - (p₁₁ + p₂₁ + p₃₁)
      else if x = d₄ ∧ y = c₂ then px₄ - (qy₁ - (p₁₁ + p₂₁ + p₃₁)) else 0 := by rfl

private lemma nodup_four_ne {d₁ d₂ d₃ d₄ : ℕ} (hnodup : [d₁, d₂, d₃, d₄].Nodup) :
    d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₁ ≠ d₄ ∧ d₂ ≠ d₃ ∧ d₂ ≠ d₄ ∧ d₃ ≠ d₄ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnodup
  exact ⟨hnodup.1.1, hnodup.1.2.1, hnodup.1.2.2, hnodup.2.1.1, hnodup.2.1.2, hnodup.2.2⟩

private lemma sum_four {d₁ d₂ d₃ d₄ : ℕ} (hnodup : [d₁, d₂, d₃, d₄].Nodup) (g : ℕ → ℝ) :
    ∑ x ∈ ({d₁, d₂, d₃, d₄} : Finset ℕ), g x = g d₁ + g d₂ + g d₃ + g d₄ := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := nodup_four_ne hnodup
  rw [Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
    Finset.sum_pair h34]
  ring

/-- Uniqueness of `fourByTwoJointProb`: any function `f : ℕ → ℕ → ℝ` supported on
`{d₁, d₂, d₃, d₄} × {c₁, c₂}` with row sums `(px₁, px₂, px₃, px₄)`, first-column sum `qy₁`,
and `f d₁ c₁ = p₁₁`, `f d₂ c₁ = p₂₁`, `f d₃ c₁ = p₃₁` coincides with `fourByTwoJointProb`. -/
theorem eq_fourByTwoJointProb_of_marginals {d₁ d₂ d₃ d₄ c₁ c₂ : ℕ}
    (hnodup : [d₁, d₂, d₃, d₄].Nodup) (hcne : c₁ ≠ c₂)
    {px₁ px₂ px₃ px₄ qy₁ p₁₁ p₂₁ p₃₁ : ℝ} {f : ℕ → ℕ → ℝ}
    (hsupp : ∀ x y, (x ∉ ({d₁, d₂, d₃, d₄} : Finset ℕ) ∨ y ∉ ({c₁, c₂} : Finset ℕ)) → f x y = 0)
    (hrow₁ : ∑ y ∈ ({c₁, c₂} : Finset ℕ), f d₁ y = px₁)
    (hrow₂ : ∑ y ∈ ({c₁, c₂} : Finset ℕ), f d₂ y = px₂)
    (hrow₃ : ∑ y ∈ ({c₁, c₂} : Finset ℕ), f d₃ y = px₃)
    (hrow₄ : ∑ y ∈ ({c₁, c₂} : Finset ℕ), f d₄ y = px₄)
    (hcol₁ : ∑ x ∈ ({d₁, d₂, d₃, d₄} : Finset ℕ), f x c₁ = qy₁)
    (hf₁₁ : f d₁ c₁ = p₁₁) (hf₂₁ : f d₂ c₁ = p₂₁) (hf₃₁ : f d₃ c₁ = p₃₁) :
    f = fourByTwoJointProb d₁ d₂ d₃ d₄ c₁ c₂ px₁ px₂ px₃ px₄ qy₁ p₁₁ p₂₁ p₃₁ := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := nodup_four_ne hnodup
  rw [Finset.sum_pair hcne] at hrow₁ hrow₂ hrow₃ hrow₄; rw [sum_four hnodup] at hcol₁
  ext x y; rw [fourByTwoJointProb_apply]
  by_cases hx : x ∈ ({d₁, d₂, d₃, d₄} : Finset ℕ)
  · by_cases hy : y ∈ ({c₁, c₂} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl
      exacts [by simp [hf₁₁], by simp [hcne.symm]; linarith, by simp [h12.symm, hf₂₁],
        by simp [h12.symm, hcne.symm]; linarith, by simp [h13.symm, h23.symm, hf₃₁],
        by simp [h13.symm, h23.symm, hcne.symm]; linarith,
        by simp [h14.symm, h24.symm, h34.symm]; linarith,
        by simp [h14.symm, h24.symm, h34.symm, hcne.symm]; linarith]
    · rw [hsupp x y (Or.inr hy)]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy; simp [hy.1, hy.2]
  · rw [hsupp x y (Or.inl hx)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

/-- Exact linear-inequality characterization of the `4 × 2` marginal-preserving coupling polytope:
`fourByTwoJointProb` is pointwise nonnegative if and only if `(p₁₁, p₂₁, p₃₁)` satisfies
`0 ≤ pᵢ₁ ≤ pxᵢ` (`i = 1, 2, 3`) and `px₁ + px₂ + px₃ - qy₂ ≤ p₁₁ + p₂₁ + p₃₁ ≤ qy₁`. -/
theorem fourByTwoJointProb_nonneg_iff {d₁ d₂ d₃ d₄ c₁ c₂ : ℕ}
    (hnodup : [d₁, d₂, d₃, d₄].Nodup) (hcne : c₁ ≠ c₂) {px₁ px₂ px₃ px₄ qy₁ qy₂ : ℝ}
    (hpx_sum : px₁ + px₂ + px₃ + px₄ = 1) (hqy_sum : qy₁ + qy₂ = 1) (p₁₁ p₂₁ p₃₁ : ℝ) :
    (∀ x y, 0 ≤ fourByTwoJointProb d₁ d₂ d₃ d₄ c₁ c₂ px₁ px₂ px₃ px₄ qy₁ p₁₁ p₂₁ p₃₁ x y) ↔
      (0 ≤ p₁₁ ∧ p₁₁ ≤ px₁ ∧ 0 ≤ p₂₁ ∧ p₂₁ ≤ px₂ ∧ 0 ≤ p₃₁ ∧ p₃₁ ≤ px₃ ∧
        px₁ + px₂ + px₃ - qy₂ ≤ p₁₁ + p₂₁ + p₃₁ ∧ p₁₁ + p₂₁ + p₃₁ ≤ qy₁) := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := nodup_four_ne hnodup
  refine ⟨fun h ↦ ?_, fun ⟨hp10, hp1, hp20, hp2, hp30, hp3, hlo, hhi⟩ x y ↦ ?_⟩
  · have h11 : 0 ≤ p₁₁ := by simpa using h d₁ c₁
    have h12' : 0 ≤ px₁ - p₁₁ := by simpa [hcne.symm] using h d₁ c₂
    have h21 : 0 ≤ p₂₁ := by simpa [h12.symm] using h d₂ c₁
    have h22 : 0 ≤ px₂ - p₂₁ := by simpa [h12.symm, hcne.symm] using h d₂ c₂
    have h31 : 0 ≤ p₃₁ := by simpa [h13.symm, h23.symm] using h d₃ c₁
    have h32 : 0 ≤ px₃ - p₃₁ := by simpa [h13.symm, h23.symm, hcne.symm] using h d₃ c₂
    have h41 : 0 ≤ qy₁ - (p₁₁ + p₂₁ + p₃₁) := by
      simpa [h14.symm, h24.symm, h34.symm] using h d₄ c₁
    have h42 : 0 ≤ px₄ - (qy₁ - (p₁₁ + p₂₁ + p₃₁)) := by
      simpa [h14.symm, h24.symm, h34.symm, hcne.symm] using h d₄ c₂
    exact ⟨h11, by linarith, h21, by linarith, h31, by linarith, by linarith, by linarith⟩
  · rw [fourByTwoJointProb_apply]; split_ifs <;> linarith

/-- The independent product parameters `(px₁ * qy₁, px₂ * qy₁, px₃ * qy₁)` always lie in the
`4 × 2` marginal-preserving coupling polytope. -/
theorem fourByTwo_independent_bounds {px₁ px₂ px₃ px₄ qy₁ qy₂ : ℝ}
    (hpx₁ : 0 ≤ px₁) (hpx₂ : 0 ≤ px₂) (hpx₃ : 0 ≤ px₃) (hpx₄ : 0 ≤ px₄)
    (hpx_sum : px₁ + px₂ + px₃ + px₄ = 1)
    (hqy₁ : 0 ≤ qy₁) (hqy₂ : 0 ≤ qy₂) (hqy_sum : qy₁ + qy₂ = 1) :
    0 ≤ px₁ * qy₁ ∧ px₁ * qy₁ ≤ px₁ ∧ 0 ≤ px₂ * qy₁ ∧ px₂ * qy₁ ≤ px₂ ∧
      0 ≤ px₃ * qy₁ ∧ px₃ * qy₁ ≤ px₃ ∧
      px₁ + px₂ + px₃ - qy₂ ≤ px₁ * qy₁ + px₂ * qy₁ + px₃ * qy₁ ∧
      px₁ * qy₁ + px₂ * qy₁ + px₃ * qy₁ ≤ qy₁ :=
  ⟨mul_nonneg hpx₁ hqy₁, by nlinarith, mul_nonneg hpx₂ hqy₁, by nlinarith,
    mul_nonneg hpx₃ hqy₁, by nlinarith, by nlinarith, by nlinarith⟩

section FourByTwoEnsemble

variable (d₁ d₂ d₃ d₄ c₁ c₂ : ℕ)
  (hd : 0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧ 0 < d₄) (hnodup : [d₁, d₂, d₃, d₄].Nodup)
  (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hcne : c₁ ≠ c₂)
  (px₁ px₂ px₃ px₄ qy₁ qy₂ : ℝ)
  (hpx_sum : px₁ + px₂ + px₃ + px₄ = 1) (hqy_sum : qy₁ + qy₂ = 1)

/-- General `4 × 2` `BivariateEdgeEnsemble` on `{d₁, d₂, d₃, d₄} × {c₁, c₂}` parameterized by
`(p₁₁, p₂₁, p₃₁)` in the marginal-preserving coupling polytope. -/
noncomputable def fourByTwoEnsemble (p₁₁ p₂₁ p₃₁ : ℝ)
    (hp : 0 ≤ p₁₁ ∧ p₁₁ ≤ px₁ ∧ 0 ≤ p₂₁ ∧ p₂₁ ≤ px₂ ∧ 0 ≤ p₃₁ ∧ p₃₁ ≤ px₃ ∧
      px₁ + px₂ + px₃ - qy₂ ≤ p₁₁ + p₂₁ + p₃₁ ∧ p₁₁ + p₂₁ + p₃₁ ≤ qy₁) :
    BivariateEdgeEnsemble where
  varDegs := {d₁, d₂, d₃, d₄}
  checkDegs := {c₁, c₂}
  jointProb := fourByTwoJointProb d₁ d₂ d₃ d₄ c₁ c₂ px₁ px₂ px₃ px₄ qy₁ p₁₁ p₂₁ p₃₁
  varDegs_pos := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl; exacts [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
  checkDegs_pos := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl; exacts [hc₁, hc₂]
  jointProb_nonneg :=
    (fourByTwoJointProb_nonneg_iff hnodup hcne hpx_sum hqy_sum p₁₁ p₂₁ p₃₁).mpr hp
  jointProb_support := fun x y hxy ↦ by
    rw [fourByTwoJointProb_apply]
    rcases hxy with hx | hy
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy; simp [hy.1, hy.2]
  sum_jointProb := by
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := nodup_four_ne hnodup
    rw [sum_four hnodup]
    simp only [Finset.sum_pair hcne, fourByTwoJointProb_apply, and_self, ↓reduceIte, hcne.symm,
      and_false, h12.symm, false_and, h13.symm, h23.symm, h14.symm, h24.symm, h34.symm]
    linarith

local notation "F42" => (fourByTwoEnsemble d₁ d₂ d₃ d₄ c₁ c₂ hd hnodup hc₁ hc₂ hcne
  px₁ px₂ px₃ px₄ qy₁ qy₂ hpx_sum hqy_sum)

section FixedCoupling

variable (p₁₁ p₂₁ p₃₁ : ℝ)
  (hp : 0 ≤ p₁₁ ∧ p₁₁ ≤ px₁ ∧ 0 ≤ p₂₁ ∧ p₂₁ ≤ px₂ ∧ 0 ≤ p₃₁ ∧ p₃₁ ≤ px₃ ∧
    px₁ + px₂ + px₃ - qy₂ ≤ p₁₁ + p₂₁ + p₃₁ ∧ p₁₁ + p₂₁ + p₃₁ ≤ qy₁)

@[simp, grind =] theorem fourByTwoEnsemble_varDegs :
    (F42 p₁₁ p₂₁ p₃₁ hp).varDegs = {d₁, d₂, d₃, d₄} := by rfl

@[simp, grind =] theorem fourByTwoEnsemble_checkDegs :
    (F42 p₁₁ p₂₁ p₃₁ hp).checkDegs = {c₁, c₂} := by rfl

@[simp, grind =] theorem fourByTwoEnsemble_jointProb (x y : ℕ) :
    (F42 p₁₁ p₂₁ p₃₁ hp).jointProb x y =
      fourByTwoJointProb d₁ d₂ d₃ d₄ c₁ c₂ px₁ px₂ px₃ px₄ qy₁ p₁₁ p₂₁ p₃₁ x y := by rfl

/-- Variable-end edge marginal of `fourByTwoEnsemble`, independent of `(p₁₁, p₂₁, p₃₁)`. -/
theorem fourByTwoEnsemble_varEdgeMarginal (x : ℕ) :
    (F42 p₁₁ p₂₁ p₃₁ hp).varEdgeMarginal x =
      if x = d₁ then px₁ else if x = d₂ then px₂ else if x = d₃ then px₃
      else if x = d₄ then px₄ else 0 := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := nodup_four_ne hnodup
  rw [BivariateEdgeEnsemble.varEdgeMarginal_apply, fourByTwoEnsemble_checkDegs,
    Finset.sum_pair hcne, fourByTwoEnsemble_jointProb, fourByTwoEnsemble_jointProb,
    fourByTwoJointProb_apply, fourByTwoJointProb_apply]
  rcases eq_or_ne x d₁ with rfl | hx1; · simp [hcne.symm]
  rcases eq_or_ne x d₂ with rfl | hx2; · simp [h12.symm, hcne.symm]
  rcases eq_or_ne x d₃ with rfl | hx3; · simp [h13.symm, h23.symm, hcne.symm]
  rcases eq_or_ne x d₄ with rfl | hx4; · simp [h14.symm, h24.symm, h34.symm, hcne.symm]
  simp [hx1, hx2, hx3, hx4]

/-- Check-end edge marginal of `fourByTwoEnsemble`, independent of `(p₁₁, p₂₁, p₃₁)`. -/
theorem fourByTwoEnsemble_checkEdgeMarginal (y : ℕ) :
    (F42 p₁₁ p₂₁ p₃₁ hp).checkEdgeMarginal y =
      if y = c₁ then qy₁ else if y = c₂ then qy₂ else 0 := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := nodup_four_ne hnodup
  rw [BivariateEdgeEnsemble.checkEdgeMarginal_apply, fourByTwoEnsemble_varDegs, sum_four hnodup]
  simp only [fourByTwoEnsemble_jointProb, fourByTwoJointProb_apply, true_and, h12.symm, false_and,
    ↓reduceIte, h13.symm, h23.symm, h14.symm, h24.symm, h34.symm]
  rcases eq_or_ne y c₁ with rfl | hy1; · simp
  rcases eq_or_ne y c₂ with rfl | hy2; · simp [hy1]; linarith
  simp [hy1, hy2]

private lemma fourByTwoEnsemble_normalizedLoad_eq :
    (F42 p₁₁ p₂₁ p₃₁ hp).normalizedLoad =
      (1 / (qy₁ / c₁ + qy₂ / c₂)) / (1 / (px₁ / d₁ + px₂ / d₂ + px₃ / d₃ + px₄ / d₄)) := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := nodup_four_ne hnodup
  rw [BivariateEdgeEnsemble.normalizedLoad_def, BivariateEdgeEnsemble.avgCheckDeg_def,
    BivariateEdgeEnsemble.avgVarDeg_def, BivariateEdgeEnsemble.invAvgCheckDeg_def,
    BivariateEdgeEnsemble.invAvgVarDeg_def, fourByTwoEnsemble_checkDegs, fourByTwoEnsemble_varDegs,
    Finset.sum_pair hcne, sum_four hnodup]
  simp only [fourByTwoEnsemble_checkEdgeMarginal, fourByTwoEnsemble_varEdgeMarginal, ↓reduceIte,
    hcne.symm, h12.symm, h13.symm, h23.symm, h14.symm, h24.symm, h34.symm]

end FixedCoupling

/-- Any two parameter triples `(p₁₁, p₂₁, p₃₁)` and `(p₁₁', p₂₁', p₃₁')` in the `4 × 2` coupling
polytope produce `BivariateEdgeEnsemble`s with identical edge marginals, inverse average degrees,
average degrees, normalized load, and induced node degree distributions. -/
theorem fourByTwoEnsemble_invariants_eq (p₁₁ p₂₁ p₃₁ : ℝ)
    (hp : 0 ≤ p₁₁ ∧ p₁₁ ≤ px₁ ∧ 0 ≤ p₂₁ ∧ p₂₁ ≤ px₂ ∧ 0 ≤ p₃₁ ∧ p₃₁ ≤ px₃ ∧
      px₁ + px₂ + px₃ - qy₂ ≤ p₁₁ + p₂₁ + p₃₁ ∧ p₁₁ + p₂₁ + p₃₁ ≤ qy₁)
    (p₁₁' p₂₁' p₃₁' : ℝ)
    (hp' : 0 ≤ p₁₁' ∧ p₁₁' ≤ px₁ ∧ 0 ≤ p₂₁' ∧ p₂₁' ≤ px₂ ∧ 0 ≤ p₃₁' ∧ p₃₁' ≤ px₃ ∧
      px₁ + px₂ + px₃ - qy₂ ≤ p₁₁' + p₂₁' + p₃₁' ∧ p₁₁' + p₂₁' + p₃₁' ≤ qy₁) :
    let B := F42 p₁₁ p₂₁ p₃₁ hp
    let B' := F42 p₁₁' p₂₁' p₃₁' hp'
    B.varEdgeMarginal = B'.varEdgeMarginal ∧ B.checkEdgeMarginal = B'.checkEdgeMarginal ∧
      B.invAvgVarDeg = B'.invAvgVarDeg ∧ B.invAvgCheckDeg = B'.invAvgCheckDeg ∧
      B.avgVarDeg = B'.avgVarDeg ∧ B.avgCheckDeg = B'.avgCheckDeg ∧
      B.normalizedLoad = B'.normalizedLoad ∧
      B.varNodeDist = B'.varNodeDist ∧ B.checkNodeDist = B'.checkNodeDist := by
  dsimp only
  have hvm : (F42 p₁₁ p₂₁ p₃₁ hp).varEdgeMarginal = (F42 p₁₁' p₂₁' p₃₁' hp').varEdgeMarginal := by
    ext x; rw [fourByTwoEnsemble_varEdgeMarginal, fourByTwoEnsemble_varEdgeMarginal]
  have hcm : (F42 p₁₁ p₂₁ p₃₁ hp).checkEdgeMarginal =
      (F42 p₁₁' p₂₁' p₃₁' hp').checkEdgeMarginal := by
    ext y; rw [fourByTwoEnsemble_checkEdgeMarginal, fourByTwoEnsemble_checkEdgeMarginal]
  exact ⟨hvm, hcm, BivariateEdgeEnsemble.invariants_eq_of_marginals_eq (by simp) (by simp) hvm hcm⟩

/-- Independent `4 × 2` `BivariateEdgeEnsemble` obtained by specializing `fourByTwoEnsemble` to
`(px₁ * qy₁, px₂ * qy₁, px₃ * qy₁)`. -/
noncomputable def fourByTwoIndependentEnsemble
    (hpx₁ : 0 ≤ px₁) (hpx₂ : 0 ≤ px₂) (hpx₃ : 0 ≤ px₃) (hpx₄ : 0 ≤ px₄)
    (hqy₁ : 0 ≤ qy₁) (hqy₂ : 0 ≤ qy₂) : BivariateEdgeEnsemble :=
  F42 (px₁ * qy₁) (px₂ * qy₁) (px₃ * qy₁)
    (fourByTwo_independent_bounds hpx₁ hpx₂ hpx₃ hpx₄ hpx_sum hqy₁ hqy₂ hqy_sum)

lemma fourByTwoIndependentEnsemble_def
    (hpx₁ : 0 ≤ px₁) (hpx₂ : 0 ≤ px₂) (hpx₃ : 0 ≤ px₃) (hpx₄ : 0 ≤ px₄)
    (hqy₁ : 0 ≤ qy₁) (hqy₂ : 0 ≤ qy₂) :
    fourByTwoIndependentEnsemble d₁ d₂ d₃ d₄ c₁ c₂ hd hnodup hc₁ hc₂ hcne px₁ px₂ px₃ px₄ qy₁ qy₂
      hpx_sum hqy_sum hpx₁ hpx₂ hpx₃ hpx₄ hqy₁ hqy₂ =
      F42 (px₁ * qy₁) (px₂ * qy₁) (px₃ * qy₁)
        (fourByTwo_independent_bounds hpx₁ hpx₂ hpx₃ hpx₄ hpx_sum hqy₁ hqy₂ hqy_sum) := by rfl

/-- Exact product factorization $\Pr(X_e = x, Y_e = y) = p_{X_e}(x)\, p_{Y_e}(y)$ for
`fourByTwoIndependentEnsemble`. -/
theorem fourByTwoIndependentEnsemble_jointProb_eq_mul
    (hpx₁ : 0 ≤ px₁) (hpx₂ : 0 ≤ px₂) (hpx₃ : 0 ≤ px₃) (hpx₄ : 0 ≤ px₄)
    (hqy₁ : 0 ≤ qy₁) (hqy₂ : 0 ≤ qy₂) (x y : ℕ) :
    let B := fourByTwoIndependentEnsemble d₁ d₂ d₃ d₄ c₁ c₂ hd hnodup hc₁ hc₂ hcne
      px₁ px₂ px₃ px₄ qy₁ qy₂ hpx_sum hqy_sum hpx₁ hpx₂ hpx₃ hpx₄ hqy₁ hqy₂
    B.jointProb x y = B.varEdgeMarginal x * B.checkEdgeMarginal y := by
  dsimp only
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := nodup_four_ne hnodup
  rw [fourByTwoIndependentEnsemble_def, fourByTwoEnsemble_jointProb,
    fourByTwoEnsemble_varEdgeMarginal, fourByTwoEnsemble_checkEdgeMarginal,
    fourByTwoJointProb_apply]
  rcases eq_or_ne y c₁ with rfl | hy1
  · rcases eq_or_ne x d₁ with rfl | hx1; · simp
    rcases eq_or_ne x d₂ with rfl | hx2; · simp [h12.symm]
    rcases eq_or_ne x d₃ with rfl | hx3; · simp [h13.symm, h23.symm]
    rcases eq_or_ne x d₄ with rfl | hx4; · simp [h14.symm, h24.symm, h34.symm]; nlinarith
    simp [hx1, hx2, hx3, hx4]
  · rcases eq_or_ne y c₂ with rfl | hy2
    · rcases eq_or_ne x d₁ with rfl | hx1; · simp [hy1]; nlinarith
      rcases eq_or_ne x d₂ with rfl | hx2; · simp [h12.symm, hy1]; nlinarith
      rcases eq_or_ne x d₃ with rfl | hx3; · simp [h13.symm, h23.symm, hy1]; nlinarith
      rcases eq_or_ne x d₄ with rfl | hx4; · simp [h14.symm, h24.symm, h34.symm, hy1]; nlinarith
      simp [hx1, hx2, hx3, hx4]
    · simp [hy1, hy2]

end FourByTwoEnsemble

/-! ### 2. Shokrollahi and Storn (2000) Benchmark Ensembles -/

/-- Independent Shokrollahi–Storn LDPC edge ensemble on `{2, 3, 7, 30} × {8, 9}` with variable
edge marginals `(0.2633, 0.1802, 0.2700, 0.2865)` and check edge marginals `(0.6341, 0.3659)`. -/
noncomputable def shokrollahiStornIndependent : BivariateEdgeEnsemble :=
  fourByTwoIndependentEnsemble 2 3 7 30 8 9 (by decide) (by decide) (by decide) (by decide)
    (by decide) (2633 / 10000) (1802 / 10000) (2700 / 10000) (2865 / 10000)
    (6341 / 10000) (3659 / 10000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma shokrollahiStornIndependent_def : shokrollahiStornIndependent =
    fourByTwoIndependentEnsemble 2 3 7 30 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (2633 / 10000) (1802 / 10000) (2700 / 10000) (2865 / 10000)
      (6341 / 10000) (3659 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := by rfl

@[simp, grind =] theorem shokrollahiStornIndependent_varDegs :
    shokrollahiStornIndependent.varDegs = {2, 3, 7, 30} := by
  rw [shokrollahiStornIndependent_def, fourByTwoIndependentEnsemble_def, fourByTwoEnsemble_varDegs]

@[simp, grind =] theorem shokrollahiStornIndependent_checkDegs :
    shokrollahiStornIndependent.checkDegs = {8, 9} := by
  rw [shokrollahiStornIndependent_def, fourByTwoIndependentEnsemble_def,
    fourByTwoEnsemble_checkDegs]

theorem shokrollahiStornIndependent_varEdgeMarginal (x : ℕ) :
    shokrollahiStornIndependent.varEdgeMarginal x =
      if x = 2 then 2633 / 10000 else if x = 3 then 1802 / 10000
      else if x = 7 then 2700 / 10000 else if x = 30 then 2865 / 10000 else 0 := by
  rw [shokrollahiStornIndependent_def, fourByTwoIndependentEnsemble_def,
    fourByTwoEnsemble_varEdgeMarginal]

theorem shokrollahiStornIndependent_checkEdgeMarginal (y : ℕ) :
    shokrollahiStornIndependent.checkEdgeMarginal y =
      if y = 8 then 6341 / 10000 else if y = 9 then 3659 / 10000 else 0 := by
  rw [shokrollahiStornIndependent_def, fourByTwoIndependentEnsemble_def,
    fourByTwoEnsemble_checkEdgeMarginal]

/-- Correlated Shokrollahi–Storn LDPC edge ensemble with `(p₁₁, p₂₁, p₃₁) =
(0.1534, 0.1789, 0.1035)` sharing the exact edge marginals of `shokrollahiStornIndependent`. -/
noncomputable def shokrollahiStornCorrelated : BivariateEdgeEnsemble :=
  fourByTwoEnsemble 2 3 7 30 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (2633 / 10000) (1802 / 10000) (2700 / 10000) (2865 / 10000)
    (6341 / 10000) (3659 / 10000) (by norm_num) (by norm_num)
    (1534 / 10000) (1789 / 10000) (1035 / 10000) (by norm_num)

lemma shokrollahiStornCorrelated_def : shokrollahiStornCorrelated =
    fourByTwoEnsemble 2 3 7 30 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (2633 / 10000) (1802 / 10000) (2700 / 10000) (2865 / 10000)
      (6341 / 10000) (3659 / 10000) (by norm_num) (by norm_num)
      (1534 / 10000) (1789 / 10000) (1035 / 10000) (by norm_num) := by rfl

@[simp, grind =] theorem shokrollahiStornCorrelated_varDegs :
    shokrollahiStornCorrelated.varDegs = {2, 3, 7, 30} := by
  rw [shokrollahiStornCorrelated_def, fourByTwoEnsemble_varDegs]

@[simp, grind =] theorem shokrollahiStornCorrelated_checkDegs :
    shokrollahiStornCorrelated.checkDegs = {8, 9} := by
  rw [shokrollahiStornCorrelated_def, fourByTwoEnsemble_checkDegs]

@[simp, grind =] theorem shokrollahiStornCorrelated_jointProb (x y : ℕ) :
    shokrollahiStornCorrelated.jointProb x y = fourByTwoJointProb 2 3 7 30 8 9
      (2633 / 10000) (1802 / 10000) (2700 / 10000) (2865 / 10000)
      (6341 / 10000) (1534 / 10000) (1789 / 10000) (1035 / 10000) x y := by
  rw [shokrollahiStornCorrelated_def, fourByTwoEnsemble_jointProb]

/-- Product factorization of `shokrollahiStornIndependent`. -/
theorem shokrollahiStornIndependent_jointProb_eq_mul (x y : ℕ) :
    shokrollahiStornIndependent.jointProb x y =
      shokrollahiStornIndependent.varEdgeMarginal x *
        shokrollahiStornIndependent.checkEdgeMarginal y :=
  fourByTwoIndependentEnsemble_jointProb_eq_mul 2 3 7 30 8 9 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    x y

/-- `shokrollahiStornCorrelated` is genuinely non-independent and distinct from
`shokrollahiStornIndependent`. -/
theorem shokrollahiStornCorrelated_ne_independent :
    shokrollahiStornCorrelated ≠ shokrollahiStornIndependent := by
  intro h
  have h28 : shokrollahiStornCorrelated.jointProb 2 8 =
      shokrollahiStornIndependent.jointProb 2 8 := congrArg (fun B ↦ B.jointProb 2 8) h
  rw [shokrollahiStornCorrelated, shokrollahiStornIndependent, fourByTwoIndependentEnsemble_def,
    fourByTwoEnsemble_jointProb, fourByTwoEnsemble_jointProb] at h28
  norm_num [fourByTwoJointProb_apply] at h28

/-- `shokrollahiStornCorrelated` and `shokrollahiStornIndependent` have identical edge marginals,
induced node degree distributions, and normalized load. -/
theorem shokrollahiStorn_preserves_invariants :
    shokrollahiStornCorrelated.varEdgeMarginal = shokrollahiStornIndependent.varEdgeMarginal ∧
      shokrollahiStornCorrelated.checkEdgeMarginal =
        shokrollahiStornIndependent.checkEdgeMarginal ∧
      shokrollahiStornCorrelated.varNodeDist = shokrollahiStornIndependent.varNodeDist ∧
      shokrollahiStornCorrelated.checkNodeDist = shokrollahiStornIndependent.checkNodeDist ∧
      shokrollahiStornCorrelated.normalizedLoad = shokrollahiStornIndependent.normalizedLoad := by
  rw [shokrollahiStornCorrelated, shokrollahiStornIndependent, fourByTwoIndependentEnsemble_def]
  obtain ⟨hvm, hcm, -, -, -, -, hload, hvn, hcn⟩ :=
    fourByTwoEnsemble_invariants_eq 2 3 7 30 8 9 _ _ _ _ _ _ _ _ _ _ _ _ _
      (1534 / 10000) (1789 / 10000) (1035 / 10000) _ _ _ _ _
  exact ⟨hvm, hcm, hvn, hcn, hload⟩

/-- The normalized load of `shokrollahiStornIndependent` (and hence `shokrollahiStornCorrelated`)
lies within `10⁻⁴` of `2`. -/
theorem shokrollahiStornIndependent_normalizedLoad_approx :
    |shokrollahiStornIndependent.normalizedLoad - 2| < 1 / 10000 := by
  rw [shokrollahiStornIndependent, fourByTwoIndependentEnsemble_def,
    fourByTwoEnsemble_normalizedLoad_eq]
  norm_num

/-! ### 3. Richardson and Urbanke (2008) Example 3.63 Benchmark Ensembles -/

/-- Independent Richardson–Urbanke Example 3.63 LDPC edge ensemble on `{2, 3, 11, 20} × {8, 9}`
with variable edge marginals `(0.10626, 0.48666, 0.01039, 0.39669)` and check edge marginals
`(0.5, 0.5)`. -/
noncomputable def richardsonUrbankeIndependent : BivariateEdgeEnsemble :=
  fourByTwoIndependentEnsemble 2 3 11 20 8 9 (by decide) (by decide) (by decide) (by decide)
    (by decide) (10626 / 100000) (48666 / 100000) (1039 / 100000) (39669 / 100000)
    (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma richardsonUrbankeIndependent_def : richardsonUrbankeIndependent =
    fourByTwoIndependentEnsemble 2 3 11 20 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (10626 / 100000) (48666 / 100000) (1039 / 100000) (39669 / 100000)
      (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := by rfl

@[simp, grind =] theorem richardsonUrbankeIndependent_varDegs :
    richardsonUrbankeIndependent.varDegs = {2, 3, 11, 20} := by
  rw [richardsonUrbankeIndependent_def, fourByTwoIndependentEnsemble_def,
    fourByTwoEnsemble_varDegs]

@[simp, grind =] theorem richardsonUrbankeIndependent_checkDegs :
    richardsonUrbankeIndependent.checkDegs = {8, 9} := by
  rw [richardsonUrbankeIndependent_def, fourByTwoIndependentEnsemble_def,
    fourByTwoEnsemble_checkDegs]

theorem richardsonUrbankeIndependent_varEdgeMarginal (x : ℕ) :
    richardsonUrbankeIndependent.varEdgeMarginal x =
      if x = 2 then 10626 / 100000 else if x = 3 then 48666 / 100000
      else if x = 11 then 1039 / 100000 else if x = 20 then 39669 / 100000 else 0 := by
  rw [richardsonUrbankeIndependent_def, fourByTwoIndependentEnsemble_def,
    fourByTwoEnsemble_varEdgeMarginal]

theorem richardsonUrbankeIndependent_checkEdgeMarginal (y : ℕ) :
    richardsonUrbankeIndependent.checkEdgeMarginal y =
      if y = 8 then 1 / 2 else if y = 9 then 1 / 2 else 0 := by
  rw [richardsonUrbankeIndependent_def, fourByTwoIndependentEnsemble_def,
    fourByTwoEnsemble_checkEdgeMarginal]

/-- Correlated Richardson–Urbanke LDPC edge ensemble with `(p₁₁, p₂₁, p₃₁) = (0, 0.274, 0.007)`
sharing the exact edge marginals of `richardsonUrbankeIndependent`. -/
noncomputable def richardsonUrbankeCorrelated : BivariateEdgeEnsemble :=
  fourByTwoEnsemble 2 3 11 20 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (10626 / 100000) (48666 / 100000) (1039 / 100000) (39669 / 100000)
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) 0 (274 / 1000) (7 / 1000) (by norm_num)

lemma richardsonUrbankeCorrelated_def : richardsonUrbankeCorrelated =
    fourByTwoEnsemble 2 3 11 20 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (10626 / 100000) (48666 / 100000) (1039 / 100000) (39669 / 100000)
      (1 / 2) (1 / 2) (by norm_num) (by norm_num) 0 (274 / 1000) (7 / 1000)
      (by norm_num) := by rfl

@[simp, grind =] theorem richardsonUrbankeCorrelated_varDegs :
    richardsonUrbankeCorrelated.varDegs = {2, 3, 11, 20} := by
  rw [richardsonUrbankeCorrelated_def, fourByTwoEnsemble_varDegs]

@[simp, grind =] theorem richardsonUrbankeCorrelated_checkDegs :
    richardsonUrbankeCorrelated.checkDegs = {8, 9} := by
  rw [richardsonUrbankeCorrelated_def, fourByTwoEnsemble_checkDegs]

@[simp, grind =] theorem richardsonUrbankeCorrelated_jointProb (x y : ℕ) :
    richardsonUrbankeCorrelated.jointProb x y = fourByTwoJointProb 2 3 11 20 8 9
      (10626 / 100000) (48666 / 100000) (1039 / 100000) (39669 / 100000)
      (1 / 2) 0 (274 / 1000) (7 / 1000) x y := by
  rw [richardsonUrbankeCorrelated_def, fourByTwoEnsemble_jointProb]

/-- Product factorization of `richardsonUrbankeIndependent`. -/
theorem richardsonUrbankeIndependent_jointProb_eq_mul (x y : ℕ) :
    richardsonUrbankeIndependent.jointProb x y =
      richardsonUrbankeIndependent.varEdgeMarginal x *
        richardsonUrbankeIndependent.checkEdgeMarginal y :=
  fourByTwoIndependentEnsemble_jointProb_eq_mul 2 3 11 20 8 9 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    x y

/-- `richardsonUrbankeCorrelated` is genuinely non-independent and distinct from
`richardsonUrbankeIndependent`. -/
theorem richardsonUrbankeCorrelated_ne_independent :
    richardsonUrbankeCorrelated ≠ richardsonUrbankeIndependent := by
  intro h
  have h28 : richardsonUrbankeCorrelated.jointProb 2 8 =
      richardsonUrbankeIndependent.jointProb 2 8 := congrArg (fun B ↦ B.jointProb 2 8) h
  rw [richardsonUrbankeCorrelated, richardsonUrbankeIndependent, fourByTwoIndependentEnsemble_def,
    fourByTwoEnsemble_jointProb, fourByTwoEnsemble_jointProb] at h28
  norm_num [fourByTwoJointProb_apply] at h28

/-- `richardsonUrbankeCorrelated` and `richardsonUrbankeIndependent` have identical edge marginals,
induced node degree distributions, and normalized load. -/
theorem richardsonUrbanke_preserves_invariants :
    richardsonUrbankeCorrelated.varEdgeMarginal = richardsonUrbankeIndependent.varEdgeMarginal ∧
      richardsonUrbankeCorrelated.checkEdgeMarginal =
        richardsonUrbankeIndependent.checkEdgeMarginal ∧
      richardsonUrbankeCorrelated.varNodeDist = richardsonUrbankeIndependent.varNodeDist ∧
      richardsonUrbankeCorrelated.checkNodeDist = richardsonUrbankeIndependent.checkNodeDist ∧
      richardsonUrbankeCorrelated.normalizedLoad = richardsonUrbankeIndependent.normalizedLoad := by
  rw [richardsonUrbankeCorrelated, richardsonUrbankeIndependent, fourByTwoIndependentEnsemble_def]
  obtain ⟨hvm, hcm, -, -, -, -, hload, hvn, hcn⟩ :=
    fourByTwoEnsemble_invariants_eq 2 3 11 20 8 9 _ _ _ _ _ _ _ _ _ _ _ _ _
      0 (274 / 1000) (7 / 1000) _ _ _ _ _
  exact ⟨hvm, hcm, hvn, hcn, hload⟩

/-- The normalized load of `richardsonUrbankeIndependent` (and hence
`richardsonUrbankeCorrelated`) lies within `10⁻³` of `2`. -/
theorem richardsonUrbankeIndependent_normalizedLoad_approx :
    |richardsonUrbankeIndependent.normalizedLoad - 2| < 1 / 1000 := by
  rw [richardsonUrbankeIndependent, fourByTwoIndependentEnsemble_def,
    fourByTwoEnsemble_normalizedLoad_eq]
  norm_num

/-! ### 4. Bazzi, Richardson, and Urbanke (2004) Parametric Rate-One-Half Family -/

section BazziIndependent

variable (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 3 / 7)

/-- Parametric independent LDPC edge ensemble of Bazzi, Richardson, and Urbanke on
`{3, 4} × {7, 8}` with variable edge marginals `(a, 1 - a)` and check edge marginals
`(7 * a / 3, 1 - 7 * a / 3)` for `0 ≤ a ≤ 3 / 7`. -/
noncomputable def bazziIndependentEnsemble : BivariateEdgeEnsemble where
  varDegs := {3, 4}
  checkDegs := {7, 8}
  jointProb := fun x y ↦
    if x = 3 ∧ y = 7 then a * (7 * a / 3) else if x = 3 ∧ y = 8 then a * (1 - 7 * a / 3)
    else if x = 4 ∧ y = 7 then (1 - a) * (7 * a / 3)
    else if x = 4 ∧ y = 8 then (1 - a) * (1 - 7 * a / 3) else 0
  varDegs_pos := fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega
  checkDegs_pos := fun y hy ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hy; omega
  jointProb_nonneg := fun _ _ ↦ by
    split_ifs
    exacts [mul_nonneg ha0 (by linarith), mul_nonneg ha0 (by linarith),
      mul_nonneg (by linarith) (by linarith), mul_nonneg (by linarith) (by linarith), le_rfl]
  jointProb_support := fun x y hxy ↦ by
    rcases hxy with hx | hy
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; simp [hx.1, hx.2]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy; simp [hy.1, hy.2]
  sum_jointProb := by
    rw [Finset.sum_pair (by decide : (3 : ℕ) ≠ 4), Finset.sum_pair (by decide : (7 : ℕ) ≠ 8),
      Finset.sum_pair (by decide : (7 : ℕ) ≠ 8)]; norm_num; ring

local notation "BI" => (bazziIndependentEnsemble a ha0 ha1)

@[simp, grind =] theorem bazziIndependentEnsemble_varDegs : (BI).varDegs = {3, 4} := by rfl
@[simp, grind =] theorem bazziIndependentEnsemble_checkDegs : (BI).checkDegs = {7, 8} := by rfl

/-- Pointwise formula for `jointProb` of `bazziIndependentEnsemble`. -/
theorem bazziIndependentEnsemble_jointProb_eq (x y : ℕ) :
    (BI).jointProb x y =
      if x = 3 ∧ y = 7 then a * (7 * a / 3) else if x = 3 ∧ y = 8 then a * (1 - 7 * a / 3)
      else if x = 4 ∧ y = 7 then (1 - a) * (7 * a / 3)
      else if x = 4 ∧ y = 8 then (1 - a) * (1 - 7 * a / 3) else 0 := by rfl

/-- Variable-end edge marginals of `bazziIndependentEnsemble`: `a` at `3` and `1 - a` at `4`. -/
theorem bazziIndependentEnsemble_varEdgeMarginal (x : ℕ) :
    (BI).varEdgeMarginal x = if x = 3 then a else if x = 4 then 1 - a else 0 := by
  rw [BivariateEdgeEnsemble.varEdgeMarginal_apply, bazziIndependentEnsemble_checkDegs,
    Finset.sum_pair (by decide : (7 : ℕ) ≠ 8), bazziIndependentEnsemble_jointProb_eq,
    bazziIndependentEnsemble_jointProb_eq]
  rcases eq_or_ne x 3 with rfl | hx3; · norm_num; ring
  rcases eq_or_ne x 4 with rfl | hx4 <;> [norm_num; simp [hx3, hx4]]; ring

/-- Check-end edge marginals of `bazziIndependentEnsemble`: `7 * a / 3` at `7` and
`1 - 7 * a / 3` at `8`. -/
theorem bazziIndependentEnsemble_checkEdgeMarginal (y : ℕ) :
    (BI).checkEdgeMarginal y =
      if y = 7 then 7 * a / 3 else if y = 8 then 1 - 7 * a / 3 else 0 := by
  rw [BivariateEdgeEnsemble.checkEdgeMarginal_apply, bazziIndependentEnsemble_varDegs,
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4), bazziIndependentEnsemble_jointProb_eq,
    bazziIndependentEnsemble_jointProb_eq]
  rcases eq_or_ne y 7 with rfl | hy7; · norm_num; ring
  rcases eq_or_ne y 8 with rfl | hy8 <;> [norm_num; simp [hy7, hy8]]; ring

/-- Product factorization $\Pr(X_e = x, Y_e = y) = p_{X_e}(x)\, p_{Y_e}(y)$ for
`bazziIndependentEnsemble`. -/
theorem bazziIndependentEnsemble_jointProb_eq_mul (x y : ℕ) :
    (BI).jointProb x y = (BI).varEdgeMarginal x * (BI).checkEdgeMarginal y := by
  rw [bazziIndependentEnsemble_jointProb_eq, bazziIndependentEnsemble_varEdgeMarginal,
    bazziIndependentEnsemble_checkEdgeMarginal]
  rcases eq_or_ne x 3 with rfl | hx3
  · rcases eq_or_ne y 7 with rfl | hy7; · simp
    rcases eq_or_ne y 8 with rfl | hy8 <;> simp [*]
  · rcases eq_or_ne x 4 with rfl | hx4
    · rcases eq_or_ne y 7 with rfl | hy7; · simp
      rcases eq_or_ne y 8 with rfl | hy8 <;> simp [*]
    · simp [hx3, hx4]

private lemma bazziIndependentEnsemble_invAvgVarDeg : (BI).invAvgVarDeg = (a + 3) / 12 := by
  rw [BivariateEdgeEnsemble.invAvgVarDeg_def, bazziIndependentEnsemble_varDegs,
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4), bazziIndependentEnsemble_varEdgeMarginal,
    bazziIndependentEnsemble_varEdgeMarginal]; norm_num; ring

private lemma bazziIndependentEnsemble_invAvgCheckDeg : (BI).invAvgCheckDeg = (a + 3) / 24 := by
  rw [BivariateEdgeEnsemble.invAvgCheckDeg_def, bazziIndependentEnsemble_checkDegs,
    Finset.sum_pair (by decide : (7 : ℕ) ≠ 8), bazziIndependentEnsemble_checkEdgeMarginal,
    bazziIndependentEnsemble_checkEdgeMarginal]; norm_num; ring

/-- Average variable-node degree $\mathbf{E}[X] = 12 / (a + 3)$ of `bazziIndependentEnsemble`. -/
@[simp, grind =] theorem bazziIndependentEnsemble_avgVarDeg : (BI).avgVarDeg = 12 / (a + 3) := by
  rw [BivariateEdgeEnsemble.avgVarDeg_def, bazziIndependentEnsemble_invAvgVarDeg]
  field_simp [show a + 3 ≠ 0 by linarith]

/-- Average check-node degree $\mathbf{E}[Y] = 24 / (a + 3)$ of `bazziIndependentEnsemble`. -/
@[simp, grind =] theorem bazziIndependentEnsemble_avgCheckDeg :
    (BI).avgCheckDeg = 24 / (a + 3) := by
  rw [BivariateEdgeEnsemble.avgCheckDeg_def, bazziIndependentEnsemble_invAvgCheckDeg]
  field_simp [show a + 3 ≠ 0 by linarith]

/-- Exact normalized load $G = \mathbf{E}[Y] / \mathbf{E}[X] = 2$ of `bazziIndependentEnsemble`. -/
@[simp, grind =] theorem bazziIndependentEnsemble_normalizedLoad : (BI).normalizedLoad = 2 := by
  rw [BivariateEdgeEnsemble.normalizedLoad_def, bazziIndependentEnsemble_avgCheckDeg,
    bazziIndependentEnsemble_avgVarDeg]; field_simp [show a + 3 ≠ 0 by linarith]; ring

/-- Induced degree-`3` variable-node probability $p_X(3) = 4 a / (a + 3)$. -/
theorem bazziIndependentEnsemble_varNodeDist_three : (BI).varNodeDist 3 = 4 * a / (a + 3) := by
  rw [(BI).varNodeDist_of_mem (by simp), bazziIndependentEnsemble_varEdgeMarginal,
    bazziIndependentEnsemble_invAvgVarDeg]; norm_num; field_simp [show a + 3 ≠ 0 by linarith]; ring

/-- Induced degree-`4` variable-node probability $p_X(4) = 1 - 4 a / (a + 3)$. -/
theorem bazziIndependentEnsemble_varNodeDist_four : (BI).varNodeDist 4 = 1 - 4 * a / (a + 3) := by
  rw [(BI).varNodeDist_of_mem (by simp), bazziIndependentEnsemble_varEdgeMarginal,
    bazziIndependentEnsemble_invAvgVarDeg]; norm_num; field_simp [show a + 3 ≠ 0 by linarith]; ring

/-- Induced degree-`7` check-node probability $p_Y(7) = 8 a / (a + 3)$. -/
theorem bazziIndependentEnsemble_checkNodeDist_seven : (BI).checkNodeDist 7 = 8 * a / (a + 3) := by
  rw [(BI).checkNodeDist_of_mem (by simp), bazziIndependentEnsemble_checkEdgeMarginal,
    bazziIndependentEnsemble_invAvgCheckDeg]; norm_num
  field_simp [show a + 3 ≠ 0 by linarith]; ring

/-- Induced degree-`8` check-node probability $p_Y(8) = 1 - 8 a / (a + 3)$. -/
theorem bazziIndependentEnsemble_checkNodeDist_eight :
    (BI).checkNodeDist 8 = 1 - 8 * a / (a + 3) := by
  rw [(BI).checkNodeDist_of_mem (by simp), bazziIndependentEnsemble_checkEdgeMarginal,
    bazziIndependentEnsemble_invAvgCheckDeg]; norm_num
  field_simp [show a + 3 ≠ 0 by linarith]; ring

end BazziIndependent

/-- Joint probability function on `{3, 4} × {7, 8}` with variable edge marginals `(a, 1 - a)`,
check edge marginals `(7 * a / 3, 1 - 7 * a / 3)`, and `(3, 7)` entry `p₁₁`. -/
noncomputable def bazziCorrelatedJointProb (a p₁₁ : ℝ) (x y : ℕ) : ℝ :=
  if x = 3 ∧ y = 7 then p₁₁ else if x = 3 ∧ y = 8 then a - p₁₁
  else if x = 4 ∧ y = 7 then 7 * a / 3 - p₁₁
  else if x = 4 ∧ y = 8 then 1 - 10 * a / 3 + p₁₁ else 0

lemma bazziCorrelatedJointProb_def (a p₁₁ : ℝ) :
    bazziCorrelatedJointProb a p₁₁ = fun x y : ℕ ↦
      if x = 3 ∧ y = 7 then p₁₁ else if x = 3 ∧ y = 8 then a - p₁₁
      else if x = 4 ∧ y = 7 then 7 * a / 3 - p₁₁
      else if x = 4 ∧ y = 8 then 1 - 10 * a / 3 + p₁₁ else 0 := by rfl

@[simp, grind =] theorem bazziCorrelatedJointProb_apply (a p₁₁ : ℝ) (x y : ℕ) :
    bazziCorrelatedJointProb a p₁₁ x y =
      if x = 3 ∧ y = 7 then p₁₁ else if x = 3 ∧ y = 8 then a - p₁₁
      else if x = 4 ∧ y = 7 then 7 * a / 3 - p₁₁
      else if x = 4 ∧ y = 8 then 1 - 10 * a / 3 + p₁₁ else 0 := by rfl

/-- For `a ≤ 3 / 10`, `bazziCorrelatedJointProb a p₁₁` is pointwise nonnegative if and only if
`0 ≤ p₁₁ ≤ a`. -/
theorem bazziCorrelatedJointProb_nonneg_iff {a : ℝ} (ha310 : a ≤ 3 / 10) (p₁₁ : ℝ) :
    (∀ x y, 0 ≤ bazziCorrelatedJointProb a p₁₁ x y) ↔ (0 ≤ p₁₁ ∧ p₁₁ ≤ a) := by
  refine ⟨fun h ↦ ?_, fun ⟨hp0, hpa⟩ x y ↦ ?_⟩
  · have h37 : 0 ≤ p₁₁ := by simpa using h 3 7
    have h38 : 0 ≤ a - p₁₁ := by simpa using h 3 8
    exact ⟨h37, by linarith⟩
  · rw [bazziCorrelatedJointProb_apply]; split_ifs <;> linarith

/-- The independent parameter $p_{11} = 7 a^2 / 3$ satisfies $0 \le p_{11} \le a$ whenever
$0 \le a \le 3 / 10$. -/
theorem bazziCorrelated_indep_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha310 : a ≤ 3 / 10) :
    0 ≤ 7 * a ^ 2 / 3 ∧ 7 * a ^ 2 / 3 ≤ a :=
  ⟨by positivity, by nlinarith⟩

section BazziCorrelated

variable (a : ℝ) (ha0 : 0 ≤ a) (ha310 : a ≤ 3 / 10) (p₁₁ : ℝ) (hp0 : 0 ≤ p₁₁) (hpa : p₁₁ ≤ a)

/-- Correlated `2 × 2` Bazzi–Richardson–Urbanke `BivariateEdgeEnsemble` on `{3, 4} × {7, 8}` for
`0 ≤ a ≤ 3 / 10` and `0 ≤ p₁₁ ≤ a`. -/
noncomputable def bazziCorrelatedEnsemble : BivariateEdgeEnsemble where
  varDegs := {3, 4}
  checkDegs := {7, 8}
  jointProb := bazziCorrelatedJointProb a p₁₁
  varDegs_pos := fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega
  checkDegs_pos := fun y hy ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hy; omega
  jointProb_nonneg := fun x y ↦ by
    have ha7 : a ≤ 7 * a / 3 := by linarith [ha0]
    rw [bazziCorrelatedJointProb_apply]; split_ifs <;> linarith
  jointProb_support := fun x y hxy ↦ by
    rw [bazziCorrelatedJointProb_apply]
    rcases hxy with hx | hy
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; simp [hx.1, hx.2]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy; simp [hy.1, hy.2]
  sum_jointProb := by
    rw [Finset.sum_pair (by decide : (3 : ℕ) ≠ 4), Finset.sum_pair (by decide : (7 : ℕ) ≠ 8),
      Finset.sum_pair (by decide : (7 : ℕ) ≠ 8)]
    norm_num [bazziCorrelatedJointProb_apply]; ring

local notation "BC" => (bazziCorrelatedEnsemble a ha0 ha310 p₁₁ hp0 hpa)

@[simp, grind =] theorem bazziCorrelatedEnsemble_varDegs : (BC).varDegs = {3, 4} := by rfl
@[simp, grind =] theorem bazziCorrelatedEnsemble_checkDegs : (BC).checkDegs = {7, 8} := by rfl

@[simp, grind =] theorem bazziCorrelatedEnsemble_jointProb (x y : ℕ) :
    (BC).jointProb x y = bazziCorrelatedJointProb a p₁₁ x y := by rfl

/-- Every `p₁₁ ∈ [0, a]` in `bazziCorrelatedEnsemble` preserves all edge marginals, average
degrees (`12 / (a + 3)` and `24 / (a + 3)`), exact normalized load `2`, and induced node degree
distributions of `bazziIndependentEnsemble`. -/
theorem bazziCorrelatedEnsemble_preserves_invariants :
    let Bi := bazziIndependentEnsemble a ha0 (by linarith)
    (BC).varEdgeMarginal = Bi.varEdgeMarginal ∧ (BC).checkEdgeMarginal = Bi.checkEdgeMarginal ∧
      (BC).avgVarDeg = 12 / (a + 3) ∧ (BC).avgCheckDeg = 24 / (a + 3) ∧
      (BC).normalizedLoad = 2 ∧
      (BC).varNodeDist = Bi.varNodeDist ∧ (BC).checkNodeDist = Bi.checkNodeDist := by
  dsimp only
  have hvm : (BC).varEdgeMarginal =
      (bazziIndependentEnsemble a ha0 (by linarith)).varEdgeMarginal := by
    ext x; rw [BivariateEdgeEnsemble.varEdgeMarginal_apply, bazziCorrelatedEnsemble_checkDegs,
      Finset.sum_pair (by decide : (7 : ℕ) ≠ 8), bazziCorrelatedEnsemble_jointProb,
      bazziCorrelatedEnsemble_jointProb, bazziCorrelatedJointProb_apply,
      bazziCorrelatedJointProb_apply, bazziIndependentEnsemble_varEdgeMarginal]
    rcases eq_or_ne x 3 with rfl | hx3; · norm_num
    rcases eq_or_ne x 4 with rfl | hx4 <;> [norm_num; simp [hx3, hx4]]; ring
  have hcm : (BC).checkEdgeMarginal =
      (bazziIndependentEnsemble a ha0 (by linarith)).checkEdgeMarginal := by
    ext y; rw [BivariateEdgeEnsemble.checkEdgeMarginal_apply, bazziCorrelatedEnsemble_varDegs,
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 4), bazziCorrelatedEnsemble_jointProb,
      bazziCorrelatedEnsemble_jointProb, bazziCorrelatedJointProb_apply,
      bazziCorrelatedJointProb_apply, bazziIndependentEnsemble_checkEdgeMarginal]
    rcases eq_or_ne y 7 with rfl | hy7; · norm_num
    rcases eq_or_ne y 8 with rfl | hy8 <;> [norm_num; simp [hy7, hy8]]; ring
  obtain ⟨-, -, havg_v, havg_c, hload, hvn, hcn⟩ :=
    BivariateEdgeEnsemble.invariants_eq_of_marginals_eq (by simp) (by simp) hvm hcm
  rw [bazziIndependentEnsemble_avgVarDeg] at havg_v
  rw [bazziIndependentEnsemble_avgCheckDeg] at havg_c
  rw [bazziIndependentEnsemble_normalizedLoad] at hload
  exact ⟨hvm, hcm, havg_v, havg_c, hload, hvn, hcn⟩

/-- Rate-one-half (`n = 2 m`) endpoint stub conservation for `bazziCorrelatedEnsemble`. -/
theorem bazziCorrelatedEnsemble_stubConservation {m : ℕ} (hm : 0 < m)
    {x y : ℕ} (hx : x ∈ ({3, 4} : Finset ℕ)) (hy : y ∈ ({7, 8} : Finset ℕ)) :
    ((2 * m : ℕ) : ℝ) * (x : ℝ) * (BC).varNodeDist x * (BC).condCheckGivenVar x y =
      (m : ℝ) * (y : ℝ) * (BC).checkNodeDist y * (BC).condVarGivenCheck x y := by
  have hload : ((2 * m : ℕ) : ℝ) / (m : ℝ) = (BC).normalizedLoad := by
    rw [(bazziCorrelatedEnsemble_preserves_invariants a ha0 ha310 p₁₁ hp0 hpa).2.2.2.2.1]
    push_cast; exact mul_div_cancel_right₀ 2 (Nat.cast_ne_zero.mpr hm.ne')
  exact ((BC).stubConservation_of_normalizedLoad hm hload hx hy).2.2.2.2

end BazziCorrelated

/-- Choosing $p_{11} = 7 a^2 / 3$ in `bazziCorrelatedEnsemble` recovers `bazziIndependentEnsemble`.
-/
theorem bazziCorrelatedEnsemble_eq_independent (a : ℝ) (ha0 : 0 ≤ a) (ha310 : a ≤ 3 / 10) :
    bazziCorrelatedEnsemble a ha0 ha310 (7 * a ^ 2 / 3)
      (bazziCorrelated_indep_bounds ha0 ha310).1 (bazziCorrelated_indep_bounds ha0 ha310).2 =
      bazziIndependentEnsemble a ha0 (by linarith) := by
  ext x y; · rfl
  · rfl
  · rw [bazziCorrelatedEnsemble_jointProb, bazziCorrelatedJointProb_apply,
      bazziIndependentEnsemble_jointProb_eq]; split_ifs <;> ring

/-- Concrete Bazzi–Richardson–Urbanke independent benchmark ensemble at $a = 0.1115$. -/
noncomputable def bazziIndependent01115 : BivariateEdgeEnsemble :=
  bazziIndependentEnsemble (1115 / 10000) (by norm_num) (by norm_num)

lemma bazziIndependent01115_def : bazziIndependent01115 =
    bazziIndependentEnsemble (1115 / 10000) (by norm_num) (by norm_num) := by rfl

@[simp, grind =] theorem bazziIndependent01115_varDegs :
    bazziIndependent01115.varDegs = {3, 4} := by
  rw [bazziIndependent01115_def, bazziIndependentEnsemble_varDegs]

@[simp, grind =] theorem bazziIndependent01115_checkDegs :
    bazziIndependent01115.checkDegs = {7, 8} := by
  rw [bazziIndependent01115_def, bazziIndependentEnsemble_checkDegs]

theorem bazziIndependent01115_varEdgeMarginal (x : ℕ) :
    bazziIndependent01115.varEdgeMarginal x =
      if x = 3 then (1115 / 10000 : ℝ) else if x = 4 then 1 - 1115 / 10000 else 0 := by
  rw [bazziIndependent01115_def, bazziIndependentEnsemble_varEdgeMarginal]

theorem bazziIndependent01115_checkEdgeMarginal (y : ℕ) :
    bazziIndependent01115.checkEdgeMarginal y =
      if y = 7 then 7 * (1115 / 10000 : ℝ) / 3
      else if y = 8 then 1 - 7 * (1115 / 10000 : ℝ) / 3 else 0 := by
  rw [bazziIndependent01115_def, bazziIndependentEnsemble_checkEdgeMarginal]

theorem bazziIndependent01115_jointProb_eq_mul (x y : ℕ) :
    bazziIndependent01115.jointProb x y =
      bazziIndependent01115.varEdgeMarginal x * bazziIndependent01115.checkEdgeMarginal y := by
  rw [bazziIndependent01115_def, bazziIndependentEnsemble_jointProb_eq_mul]

/-- Concrete Bazzi–Richardson–Urbanke correlated benchmark ensemble at $a = 0.1115$ and
$p_{11} = 0$. -/
noncomputable def bazziCorrelated01115 : BivariateEdgeEnsemble :=
  bazziCorrelatedEnsemble (1115 / 10000) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)

lemma bazziCorrelated01115_def : bazziCorrelated01115 =
    bazziCorrelatedEnsemble (1115 / 10000) (by norm_num) (by norm_num) 0
      (by norm_num) (by norm_num) := by rfl

@[simp, grind =] theorem bazziCorrelated01115_varDegs :
    bazziCorrelated01115.varDegs = {3, 4} := by
  rw [bazziCorrelated01115_def, bazziCorrelatedEnsemble_varDegs]

@[simp, grind =] theorem bazziCorrelated01115_checkDegs :
    bazziCorrelated01115.checkDegs = {7, 8} := by
  rw [bazziCorrelated01115_def, bazziCorrelatedEnsemble_checkDegs]

@[simp, grind =] theorem bazziCorrelated01115_jointProb (x y : ℕ) :
    bazziCorrelated01115.jointProb x y = bazziCorrelatedJointProb (1115 / 10000) 0 x y := by
  rw [bazziCorrelated01115_def, bazziCorrelatedEnsemble_jointProb]

/-- At $a = 0.1115$, the boundary correlated ensemble $p_{11} = 0$ is strictly distinct from the
independent ensemble (`bazziIndependent01115.jointProb 3 7 ≈ 0.029`). -/
theorem bazziCorrelated01115_ne_independent :
    bazziCorrelated01115 ≠ bazziIndependent01115 := by
  intro h
  have h37 : bazziCorrelated01115.jointProb 3 7 = bazziIndependent01115.jointProb 3 7 :=
    congrArg (fun B ↦ B.jointProb 3 7) h
  rw [bazziCorrelated01115, bazziIndependent01115, bazziCorrelatedEnsemble_jointProb,
    bazziCorrelatedJointProb_apply, bazziIndependentEnsemble_jointProb_eq] at h37
  norm_num at h37

/-- `bazziCorrelated01115` and `bazziIndependent01115` share identical edge marginals, induced
node degree distributions, and exact normalized load `2`. -/
theorem bazzi01115_preserves_invariants :
    bazziCorrelated01115.varEdgeMarginal = bazziIndependent01115.varEdgeMarginal ∧
      bazziCorrelated01115.checkEdgeMarginal = bazziIndependent01115.checkEdgeMarginal ∧
      bazziCorrelated01115.varNodeDist = bazziIndependent01115.varNodeDist ∧
      bazziCorrelated01115.checkNodeDist = bazziIndependent01115.checkNodeDist ∧
      bazziCorrelated01115.normalizedLoad = 2 ∧
      bazziIndependent01115.normalizedLoad = 2 := by
  rw [bazziCorrelated01115, bazziIndependent01115]
  obtain ⟨hvm, hcm, -, -, hload, hvn, hcn⟩ :=
    bazziCorrelatedEnsemble_preserves_invariants (1115 / 10000) (by norm_num) (by norm_num)
      0 (by norm_num) (by norm_num)
  exact ⟨hvm, hcm, hvn, hcn, hload,
    bazziIndependentEnsemble_normalizedLoad (1115 / 10000) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2211_07085

end
