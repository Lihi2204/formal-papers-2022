module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03111.EuclideanTrigLemma24

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Deformed $BC_n(q,r,s;\underline{m})$ Configuration: Commutativity and Identity Field

This module formalizes the deformed configuration $BC_n(q,r,s;\underline{m}) \subset \mathbb{C}^n$
(`\eqref{rest of BCn.orthogonal}`, `main.tex:1247-1274`) of Maali Alkadhem and Misha Feigin,
*Commutativity equations and their trigonometric solutions* (`arXiv:2210.03111v1`), under standard
Lean axioms: `deformedBCConfig μ`, `deformedBCMultiplicity q r s m μ`, commutativity of
$\widetilde{F}$ (`satisfiesCommutativityOn_deformedBC`) for $\mu_i^2 m_i = 1$ and
$r = -8s - 2q(\sum_i m_i - 2)$, and the bilinear cotangent identity `\eqref{new identity for e}`
(`deformedBC_universal_identity_sum`) for Theorem 8.5 Case (5) (`main.tex:2668-2672`).

## Main declarations

- `Papers.«arxiv-2210.03111».deformedBCConfig`, `Papers.«arxiv-2210.03111».deformedBCMultiplicity`
- `Papers.«arxiv-2210.03111».satisfiesCommutativityOn_deformedBC` (`main.tex:1268-1274`)
- `Papers.«arxiv-2210.03111».deformedBC_universal_identity_sum` (`main.tex:2668-2672, 2685`)
-/

public section

namespace Papers.arxiv_2210_03111

open scoped BigOperators Matrix

noncomputable section

/-! ### Trigonometric Cotangent Combination Lemmas -/

section TrigIdentities

private lemma sin_add_mul_sin_sub (A B : ℂ) :
    Complex.sin (A + B) * Complex.sin (A - B) = Complex.sin A ^ 2 - Complex.sin B ^ 2 := by
  rw [Complex.sin_add, Complex.sin_sub]
  linear_combination
    (Complex.sin A ^ 2) * Complex.sin_sq_add_cos_sq B -
      (Complex.sin B ^ 2) * Complex.sin_sq_add_cos_sq A

private lemma cot_add_add_cot_sub {A B : ℂ}
    (h1 : Complex.sin (A + B) ≠ 0) (h2 : Complex.sin (A - B) ≠ 0) :
    Complex.cot (A + B) + Complex.cot (A - B) =
      2 * Complex.sin A * Complex.cos A / (Complex.sin A ^ 2 - Complex.sin B ^ 2) := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, div_add_div _ _ h1 h2,
    sin_add_mul_sin_sub]
  congr 1
  rw [Complex.cos_add, Complex.sin_sub, Complex.sin_add, Complex.cos_sub]
  linear_combination 2 * Complex.sin A * Complex.cos A * Complex.sin_sq_add_cos_sq B

private lemma cot_add_sub_cot_sub {A B : ℂ}
    (h1 : Complex.sin (A + B) ≠ 0) (h2 : Complex.sin (A - B) ≠ 0) :
    Complex.cot (A + B) - Complex.cot (A - B) =
      -2 * Complex.sin B * Complex.cos B / (Complex.sin A ^ 2 - Complex.sin B ^ 2) := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, div_sub_div _ _ h1 h2,
    sin_add_mul_sin_sub]
  congr 1
  rw [Complex.cos_add, Complex.sin_sub, Complex.sin_add, Complex.cos_sub]
  linear_combination -2 * Complex.sin B * Complex.cos B * Complex.sin_sq_add_cos_sq A

private lemma cot_two_mul_eq {A : ℂ} :
    Complex.cot (2 * A) =
      (1 - 2 * Complex.sin A ^ 2) / (2 * Complex.sin A * Complex.cos A) := by
  have h2A : 2 * A = A + A := two_mul A
  rw [Complex.cot_eq_cos_div_sin, h2A, Complex.cos_add, Complex.sin_add]
  congr 1
  · linear_combination Complex.sin_sq_add_cos_sq A
  · ring

end TrigIdentities

/-! ### Deformed $BC_n(q,r,s;\underline{m})$ Configuration and Multiplicities -/

section ConfigAndMultiplicity

/-- Short root vector $\mu_i e_i \in \mathbb{C}^n$ (`main.tex:1258`). -/
@[expose]
def bcShortVec {n : ℕ} (μ : Fin n → ℂ) (i : Fin n) : Fin n → ℂ :=
  μ i • stdBasisVec i
theorem bcShortVec_def {n : ℕ} (μ : Fin n → ℂ) (i : Fin n) :
    bcShortVec μ i = μ i • stdBasisVec i := rfl
/-- Double root vector $2 \mu_i e_i \in \mathbb{C}^n$ (`main.tex:1259`). -/
@[expose]
def bcDoubleVec {n : ℕ} (μ : Fin n → ℂ) (i : Fin n) : Fin n → ℂ :=
  (2 * μ i) • stdBasisVec i
theorem bcDoubleVec_def {n : ℕ} (μ : Fin n → ℂ) (i : Fin n) :
    bcDoubleVec μ i = (2 * μ i) • stdBasisVec i := rfl
/-- Sum root vector $\mu_i e_i + \mu_j e_j \in \mathbb{C}^n$ (`main.tex:1260`). -/
@[expose]
def bcPlusVec {n : ℕ} (μ : Fin n → ℂ) (i j : Fin n) : Fin n → ℂ :=
  μ i • stdBasisVec i + μ j • stdBasisVec j
theorem bcPlusVec_def {n : ℕ} (μ : Fin n → ℂ) (i j : Fin n) :
    bcPlusVec μ i j = μ i • stdBasisVec i + μ j • stdBasisVec j := rfl
/-- Difference root vector $\mu_i e_i - \mu_j e_j \in \mathbb{C}^n$ (`main.tex:1260`). -/
@[expose]
def bcMinusVec {n : ℕ} (μ : Fin n → ℂ) (i j : Fin n) : Fin n → ℂ :=
  μ i • stdBasisVec i - μ j • stdBasisVec j
theorem bcMinusVec_def {n : ℕ} (μ : Fin n → ℂ) (i j : Fin n) :
    bcMinusVec μ i j = μ i • stdBasisVec i - μ j • stdBasisVec j := rfl

/-- Ordered index pairs $\{(i, j) \in \mathrm{Fin}\, n \times \mathrm{Fin}\, n \mid i < j\}$. -/
@[expose]
def orderedFinPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2
@[simp]
theorem mem_orderedFinPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ orderedFinPairs n ↔ p.1 < p.2 := by
  simp [orderedFinPairs]

/-- The deformed configuration $BC_n(q,r,s;\underline{m}) \subset \mathbb{C}^n$
(`main.tex:1257-1261`) parameterized by $\mu_i = m_i^{-1/2}$ ($\mu_i^2 m_i = 1$). -/
@[expose]
def deformedBCConfig {n : ℕ} (μ : Fin n → ℂ) : Finset (Fin n → ℂ) :=
  by classical exact
    (Finset.univ.image (bcShortVec μ)) ∪
    (Finset.univ.image (bcDoubleVec μ)) ∪
    ((orderedFinPairs n).image fun p ↦ bcPlusVec μ p.1 p.2) ∪
    ((orderedFinPairs n).image fun p ↦ bcMinusVec μ p.1 p.2)
theorem deformedBCConfig_def {n : ℕ} (μ : Fin n → ℂ) :
    deformedBCConfig μ = (by classical exact
      (Finset.univ.image (bcShortVec μ)) ∪
      (Finset.univ.image (bcDoubleVec μ)) ∪
      ((orderedFinPairs n).image fun p ↦ bcPlusVec μ p.1 p.2) ∪
      ((orderedFinPairs n).image fun p ↦ bcMinusVec μ p.1 p.2)) := rfl

/-- Multiplicity function $c_\alpha$ of $BC_n(q,r,s;\underline{m})$ (`main.tex:1257-1261`):
- $r m_i$ on $\mu_i e_i$,
- $s m_i + \frac{1}{2} q m_i (m_i - 1)$ on $2 \mu_i e_i$,
- $q m_i m_j$ on $\mu_i e_i \pm \mu_j e_j$ ($i < j$). -/
@[expose]
def deformedBCMultiplicity {n : ℕ} (q r s : ℂ) (m μ : Fin n → ℂ) (α : Fin n → ℂ) : ℂ :=
  by classical exact
    (∑ i : Fin n, if α = bcShortVec μ i then r * m i else 0) +
    (∑ i : Fin n,
      if α = bcDoubleVec μ i then s * m i + (1 / 2 : ℂ) * q * m i * (m i - 1) else 0) +
    (∑ p ∈ orderedFinPairs n, if α = bcPlusVec μ p.1 p.2 then q * m p.1 * m p.2 else 0) +
    (∑ p ∈ orderedFinPairs n, if α = bcMinusVec μ p.1 p.2 then q * m p.1 * m p.2 else 0)

/-- Auxiliary weight $\bar{c}_\alpha = c_\alpha|_{q = s = 0}$ (`main.tex:2671`), equal to $r m_i$ on
$\mu_i e_i$ and $0$ on all other vectors of $BC_n(q,r,s;\underline{m})$. -/
@[expose]
def deformedBCBarMultiplicity {n : ℕ} (r : ℂ) (m μ : Fin n → ℂ) (α : Fin n → ℂ) : ℂ :=
  deformedBCMultiplicity 0 r 0 m μ α

theorem bcShortVec_mem_deformedBCConfig {n : ℕ} (μ : Fin n → ℂ) (i : Fin n) :
    bcShortVec μ i ∈ deformedBCConfig μ := by
  classical
  dsimp [deformedBCConfig]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

theorem bcDoubleVec_mem_deformedBCConfig {n : ℕ} (μ : Fin n → ℂ) (i : Fin n) :
    bcDoubleVec μ i ∈ deformedBCConfig μ := by
  classical
  dsimp [deformedBCConfig]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

theorem bcPlusVec_mem_deformedBCConfig {n : ℕ} (μ : Fin n → ℂ) {i j : Fin n} (hij : i < j) :
    bcPlusVec μ i j ∈ deformedBCConfig μ := by
  classical
  dsimp [deformedBCConfig]
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(i, j), mem_orderedFinPairs.mpr hij, rfl⟩))

theorem bcMinusVec_mem_deformedBCConfig {n : ℕ} (μ : Fin n → ℂ) {i j : Fin n} (hij : i < j) :
    bcMinusVec μ i j ∈ deformedBCConfig μ := by
  classical
  dsimp [deformedBCConfig]
  exact Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(i, j), mem_orderedFinPairs.mpr hij, rfl⟩)

/-- Every vector in `deformedBCConfig μ` is nonzero whenever all $\mu_i \neq 0$. -/
theorem ne_zero_of_mem_deformedBCConfig {n : ℕ} {μ : Fin n → ℂ} (hμ : ∀ i, μ i ≠ 0) :
    ∀ α ∈ deformedBCConfig μ, α ≠ 0 := by
  classical
  intro α hα h0
  dsimp [deformedBCConfig] at hα
  rcases Finset.mem_union.mp hα with h123 | h4
  · rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        exact hμ i (by simpa [bcShortVec, stdBasisVec_apply] using congrFun h0 i)
      · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
        exact mul_ne_zero two_ne_zero (hμ i)
          (by simpa [bcDoubleVec, stdBasisVec_apply] using congrFun h0 i)
    · rcases Finset.mem_image.mp h3 with ⟨⟨i, j⟩, hp, rfl⟩
      have hij : i ≠ j := (mem_orderedFinPairs.mp hp).ne
      exact hμ i (by simpa [bcPlusVec, stdBasisVec_apply, hij] using congrFun h0 i)
  · rcases Finset.mem_image.mp h4 with ⟨⟨i, j⟩, hp, rfl⟩
    have hij : i ≠ j := (mem_orderedFinPairs.mp hp).ne
    exact hμ i (by simpa [bcMinusVec, stdBasisVec_apply, hij] using congrFun h0 i)

/-- Pointwise multiplicity evaluations confirming exact 1-to-1 agreement of
`deformedBCMultiplicity q r s m μ` with `\eqref{rest of BCn.orthogonal}` (`main.tex:1257-1261`)
whenever $\mu_i \neq 0$ for all $i$. -/
theorem deformedBCMultiplicity_values {n : ℕ} (q r s : ℂ) (m : Fin n → ℂ)
    {μ : Fin n → ℂ} (hμ : ∀ i, μ i ≠ 0) :
    (∀ i : Fin n, deformedBCMultiplicity q r s m μ (bcShortVec μ i) = r * m i) ∧
      (∀ i : Fin n, deformedBCMultiplicity q r s m μ (bcDoubleVec μ i) =
        s * m i + (1 / 2 : ℂ) * q * m i * (m i - 1)) ∧
      (∀ i j : Fin n, i < j →
        deformedBCMultiplicity q r s m μ (bcPlusVec μ i j) = q * m i * m j) ∧
      (∀ i j : Fin n, i < j →
        deformedBCMultiplicity q r s m μ (bcMinusVec μ i j) = q * m i * m j) := by
  classical
  have hS_inj : ∀ i k : Fin n, bcShortVec μ i = bcShortVec μ k ↔ i = k := fun i k ↦
    ⟨fun h ↦ by
      by_contra hik
      exact hμ i (by simpa [bcShortVec, stdBasisVec_apply, hik] using congrFun h i),
     fun h ↦ h ▸ rfl⟩
  have hD_inj : ∀ i k : Fin n, bcDoubleVec μ i = bcDoubleVec μ k ↔ i = k := fun i k ↦
    ⟨fun h ↦ by
      by_contra hik
      exact mul_ne_zero two_ne_zero (hμ i)
        (by simpa [bcDoubleVec, stdBasisVec_apply, hik] using congrFun h i),
     fun h ↦ h ▸ rfl⟩
  have hS_ne_D : ∀ i k : Fin n, bcShortVec μ i ≠ bcDoubleVec μ k := fun i k h ↦ by
    by_cases hik : i = k
    · subst hik
      have hc : μ i = 2 * μ i := by
        simpa [bcShortVec, bcDoubleVec, stdBasisVec_apply] using congrFun h i
      exact hμ i (by linear_combination -hc)
    · exact hμ i (by simpa [bcShortVec, bcDoubleVec, stdBasisVec_apply, hik] using congrFun h i)
  have h1_ne_P : ∀ (i : Fin n) (p : Fin n × Fin n), p ∈ orderedFinPairs n →
      bcShortVec μ i ≠ bcPlusVec μ p.1 p.2 ∧ bcDoubleVec μ i ≠ bcPlusVec μ p.1 p.2 := by
    intro i ⟨a, b⟩ hp
    have hab : a ≠ b := (mem_orderedFinPairs.mp hp).ne
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_cases hia : i = a
      · subst hia
        exact hμ b (by simpa [bcShortVec, bcPlusVec, stdBasisVec_apply, hab, hab.symm] using
          (congrFun h b).symm)
      · exact hμ a (by simpa [bcShortVec, bcPlusVec, stdBasisVec_apply,
          hia, (Ne.symm hia), hab] using (congrFun h a).symm)
    · by_cases hia : i = a
      · subst hia
        exact hμ b (by simpa [bcDoubleVec, bcPlusVec, stdBasisVec_apply, hab, hab.symm] using
          (congrFun h b).symm)
      · exact hμ a (by simpa [bcDoubleVec, bcPlusVec, stdBasisVec_apply,
          hia, (Ne.symm hia), hab] using (congrFun h a).symm)
  have h1_ne_M : ∀ (i : Fin n) (p : Fin n × Fin n), p ∈ orderedFinPairs n →
      bcShortVec μ i ≠ bcMinusVec μ p.1 p.2 ∧ bcDoubleVec μ i ≠ bcMinusVec μ p.1 p.2 := by
    intro i ⟨a, b⟩ hp
    have hab : a ≠ b := (mem_orderedFinPairs.mp hp).ne
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_cases hia : i = a
      · subst hia
        exact neg_ne_zero.mpr (hμ b) (by
          simpa [bcShortVec, bcMinusVec, stdBasisVec_apply, hab, hab.symm] using
            (congrFun h b).symm)
      · exact hμ a (by simpa [bcShortVec, bcMinusVec, stdBasisVec_apply,
          hia, (Ne.symm hia), hab] using (congrFun h a).symm)
    · by_cases hia : i = a
      · subst hia
        exact neg_ne_zero.mpr (hμ b) (by
          simpa [bcDoubleVec, bcMinusVec, stdBasisVec_apply, hab, hab.symm] using
            (congrFun h b).symm)
      · exact hμ a (by simpa [bcDoubleVec, bcMinusVec, stdBasisVec_apply,
          hia, (Ne.symm hia), hab] using (congrFun h a).symm)
  have hP_ne_M : ∀ p₁ ∈ orderedFinPairs n, ∀ p₂ ∈ orderedFinPairs n,
      bcPlusVec μ p₁.1 p₁.2 ≠ bcMinusVec μ p₂.1 p₂.2 := by
    rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ h
    have hij₁ : i₁ < j₁ := mem_orderedFinPairs.mp hp₁
    have hij₂ : i₂ < j₂ := mem_orderedFinPairs.mp hp₂
    by_cases hj : j₁ = j₂
    · subst hj
      have hne₁ : i₁ ≠ j₁ := hij₁.ne
      have hne₂ : i₂ ≠ j₁ := hij₂.ne
      have hc : μ j₁ = -μ j₁ := by
        simpa [bcPlusVec, bcMinusVec, stdBasisVec_apply, hne₁.symm, hne₂.symm] using congrFun h j₁
      exact mul_ne_zero two_ne_zero (hμ j₁) (by linear_combination hc)
    · rcases lt_or_gt_of_ne hj with hlt | hgt
      · have hj₂_ne_i₁ : j₂ ≠ i₁ := (hij₁.trans hlt).ne'
        exact neg_ne_zero.mpr (hμ j₂) (by
          simpa [bcPlusVec, bcMinusVec, stdBasisVec_apply, hj₂_ne_i₁, (Ne.symm hj), hij₂.ne'] using
            (congrFun h j₂).symm)
      · have hj₁_ne_i₂ : j₁ ≠ i₂ := (hij₂.trans hgt).ne'
        exact hμ j₁ (by
          simpa [bcPlusVec, bcMinusVec, stdBasisVec_apply, hj₁_ne_i₂, hj, hij₁.ne'] using
            congrFun h j₁)
  have hP_inj : ∀ p₁ ∈ orderedFinPairs n, ∀ p₂ ∈ orderedFinPairs n,
      bcPlusVec μ p₁.1 p₁.2 = bcPlusVec μ p₂.1 p₂.2 → p₁ = p₂ := by
    rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ h
    have hij₁ : i₁ < j₁ := mem_orderedFinPairs.mp hp₁
    have hij₂ : i₂ < j₂ := mem_orderedFinPairs.mp hp₂
    have hi : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hi₁_ne_j₂ : i₁ ≠ j₂ := (hlt.trans hij₂).ne
        exact hμ i₁ (by
          simpa [bcPlusVec, stdBasisVec_apply, hij₁.ne, hne, hi₁_ne_j₂] using congrFun h i₁)
      · have hi₂_ne_j₁ : i₂ ≠ j₁ := (hgt.trans hij₁).ne
        exact hμ i₂ (by
          simpa [bcPlusVec, stdBasisVec_apply, hij₂.ne, (Ne.symm hne), hi₂_ne_j₁] using
            (congrFun h i₂).symm)
    subst hi
    have hj : j₁ = j₂ := by
      by_contra hne
      exact hμ j₁ (by
        simpa [bcPlusVec, stdBasisVec_apply, hij₁.ne', hne] using congrFun h j₁)
    subst hj; rfl
  have hM_inj : ∀ p₁ ∈ orderedFinPairs n, ∀ p₂ ∈ orderedFinPairs n,
      bcMinusVec μ p₁.1 p₁.2 = bcMinusVec μ p₂.1 p₂.2 → p₁ = p₂ := by
    rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ h
    have hij₁ : i₁ < j₁ := mem_orderedFinPairs.mp hp₁
    have hij₂ : i₂ < j₂ := mem_orderedFinPairs.mp hp₂
    have hi : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hi₁_ne_j₂ : i₁ ≠ j₂ := (hlt.trans hij₂).ne
        exact hμ i₁ (by
          simpa [bcMinusVec, stdBasisVec_apply, hij₁.ne, hne, hi₁_ne_j₂] using congrFun h i₁)
      · have hi₂_ne_j₁ : i₂ ≠ j₁ := (hgt.trans hij₁).ne
        exact hμ i₂ (by
          simpa [bcMinusVec, stdBasisVec_apply, hij₂.ne, (Ne.symm hne), hi₂_ne_j₁] using
            (congrFun h i₂).symm)
    subst hi
    have hj : j₁ = j₂ := by
      by_contra hne
      exact neg_ne_zero.mpr (hμ j₁) (by
        simpa [bcMinusVec, stdBasisVec_apply, hij₁.ne', hne] using congrFun h j₁)
    subst hj; rfl
  have hite0 : ∀ {P : Prop} [Decidable P] (v : ℂ), ¬P → (if P then v else 0) = 0 :=
    fun _ hn ↦ ite_eq_right_iff.mpr fun hp ↦ False.elim (hn hp)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp [deformedBCMultiplicity]
    simp only [hS_inj i, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_zero (fun k _ ↦ hite0 _ (hS_ne_D i k)),
      Finset.sum_eq_zero (fun p hp ↦ hite0 _ (h1_ne_P i p hp).1),
      Finset.sum_eq_zero (fun p hp ↦ hite0 _ (h1_ne_M i p hp).1)]
    ring
  · dsimp [deformedBCMultiplicity]
    simp only [hD_inj i, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_zero (fun k _ ↦ hite0 _ fun h ↦ hS_ne_D k i h.symm),
      Finset.sum_eq_zero (fun p hp ↦ hite0 _ (h1_ne_P i p hp).2),
      Finset.sum_eq_zero (fun p hp ↦ hite0 _ (h1_ne_M i p hp).2)]
    ring
  · dsimp [deformedBCMultiplicity]
    have hp₀ : (i, j) ∈ orderedFinPairs n := mem_orderedFinPairs.mpr hij
    rw [Finset.sum_eq_zero (fun k _ ↦ hite0 _ fun h ↦ (h1_ne_P k (i, j) hp₀).1 h.symm),
      Finset.sum_eq_zero (fun k _ ↦ hite0 _ fun h ↦ (h1_ne_P k (i, j) hp₀).2 h.symm),
      Finset.sum_eq_zero (fun p hp ↦ hite0 _ (hP_ne_M (i, j) hp₀ p hp)),
      Finset.sum_eq_single (i, j)
        (fun p hp hne ↦ hite0 _ fun heq ↦ hne (hP_inj (i, j) hp₀ p hp heq).symm)
        (fun hnot ↦ False.elim (hnot hp₀))]
    simp
  · dsimp [deformedBCMultiplicity]
    have hp₀ : (i, j) ∈ orderedFinPairs n := mem_orderedFinPairs.mpr hij
    rw [Finset.sum_eq_zero (fun k _ ↦ hite0 _ fun h ↦ (h1_ne_M k (i, j) hp₀).1 h.symm),
      Finset.sum_eq_zero (fun k _ ↦ hite0 _ fun h ↦ (h1_ne_M k (i, j) hp₀).2 h.symm),
      Finset.sum_eq_zero (fun p hp ↦ hite0 _ fun h ↦ hP_ne_M p hp (i, j) hp₀ h.symm),
      Finset.sum_eq_single (i, j)
        (fun p hp hne ↦ hite0 _ fun heq ↦ hne (hM_inj (i, j) hp₀ p hp heq).symm)
        (fun hnot ↦ False.elim (hnot hp₀))]
    simp

/-- Weighted sum expansion over `deformedBCConfig μ`: for any function `g : (Fin n → ℂ) → ℂ`,
summing `deformedBCMultiplicity q r s m μ α * g α` over `deformedBCConfig μ` expands directly into
the four root families of `\eqref{rest of BCn.orthogonal}` (`main.tex:1257-1261`). -/
theorem sum_deformedBCConfig_mul {n : ℕ} (q r s : ℂ) (m μ : Fin n → ℂ)
    (g : (Fin n → ℂ) → ℂ) :
    ∑ α ∈ deformedBCConfig μ, deformedBCMultiplicity q r s m μ α * g α =
      (∑ i : Fin n, r * m i * g (bcShortVec μ i)) +
      (∑ i : Fin n,
        (s * m i + (1 / 2 : ℂ) * q * m i * (m i - 1)) * g (bcDoubleVec μ i)) +
      (∑ p ∈ orderedFinPairs n, q * m p.1 * m p.2 * g (bcPlusVec μ p.1 p.2)) +
      (∑ p ∈ orderedFinPairs n, q * m p.1 * m p.2 * g (bcMinusVec μ p.1 p.2)) := by
  classical
  have hmul : ∀ α : Fin n → ℂ, deformedBCMultiplicity q r s m μ α * g α =
      (∑ i : Fin n, if α = bcShortVec μ i then r * m i * g α else 0) +
      (∑ i : Fin n, if α = bcDoubleVec μ i then
        (s * m i + (1 / 2 : ℂ) * q * m i * (m i - 1)) * g α else 0) +
      (∑ p ∈ orderedFinPairs n, if α = bcPlusVec μ p.1 p.2 then
        q * m p.1 * m p.2 * g α else 0) +
      (∑ p ∈ orderedFinPairs n, if α = bcMinusVec μ p.1 p.2 then
        q * m p.1 * m p.2 * g α else 0) := fun α ↦ by
    dsimp [deformedBCMultiplicity]
    simp only [add_mul, Finset.sum_mul, ite_mul, zero_mul]
  simp_rw [hmul, Finset.sum_add_distrib]
  have hs1 : (∑ α ∈ deformedBCConfig μ, ∑ i : Fin n,
      if α = bcShortVec μ i then r * m i * g α else 0) =
      ∑ i : Fin n, r * m i * g (bcShortVec μ i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Finset.sum_ite_eq', bcShortVec_mem_deformedBCConfig]
  have hs2 : (∑ α ∈ deformedBCConfig μ, ∑ i : Fin n,
      if α = bcDoubleVec μ i then
        (s * m i + (1 / 2 : ℂ) * q * m i * (m i - 1)) * g α else 0) =
      ∑ i : Fin n, (s * m i + (1 / 2 : ℂ) * q * m i * (m i - 1)) * g (bcDoubleVec μ i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Finset.sum_ite_eq', bcDoubleVec_mem_deformedBCConfig]
  have hs3 : (∑ α ∈ deformedBCConfig μ, ∑ p ∈ orderedFinPairs n,
      if α = bcPlusVec μ p.1 p.2 then q * m p.1 * m p.2 * g α else 0) =
      ∑ p ∈ orderedFinPairs n, q * m p.1 * m p.2 * g (bcPlusVec μ p.1 p.2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp [Finset.sum_ite_eq', bcPlusVec_mem_deformedBCConfig μ (mem_orderedFinPairs.mp hp)]
  have hs4 : (∑ α ∈ deformedBCConfig μ, ∑ p ∈ orderedFinPairs n,
      if α = bcMinusVec μ p.1 p.2 then q * m p.1 * m p.2 * g α else 0) =
      ∑ p ∈ orderedFinPairs n, q * m p.1 * m p.2 * g (bcMinusVec μ p.1 p.2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp [Finset.sum_ite_eq', bcMinusVec_mem_deformedBCConfig μ (mem_orderedFinPairs.mp hp)]
  rw [hs1, hs2, hs3, hs4]

/-- Specialization of `deformedBCMultiplicity` at $m_i = 1, \mu_i = 1$ (`main.tex:1264`):
$c_{e_i} = r$, $c_{2e_i} = s$, and $c_{e_i \pm e_j} = q$ ($i < j$). -/
theorem deformedBCMultiplicity_unit_weights {n : ℕ} (q r s : ℂ) :
    let m1 : Fin n → ℂ := fun _ ↦ 1
    (∀ i : Fin n, deformedBCMultiplicity q r s m1 m1 (stdBasisVec i) = r) ∧
      (∀ i : Fin n, deformedBCMultiplicity q r s m1 m1 ((2 : ℂ) • stdBasisVec i) = s) ∧
      (∀ i j : Fin n, i < j →
        deformedBCMultiplicity q r s m1 m1 (stdBasisVec i + stdBasisVec j) = q) ∧
      (∀ i j : Fin n, i < j →
        deformedBCMultiplicity q r s m1 m1 (stdBasisVec i - stdBasisVec j) = q) := by
  intro m1
  obtain ⟨h1, h2, h3, h4⟩ := deformedBCMultiplicity_values q r s m1 (μ := m1) (fun _ ↦ one_ne_zero)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa [bcShortVec, m1] using h1 i
  · simpa [bcDoubleVec, m1] using h2 i
  · simpa [bcPlusVec, m1] using h3 i j hij
  · simpa [bcMinusVec, m1] using h4 i j hij

end ConfigAndMultiplicity

/-! ### Partial Derivatives and Commutativity for $BC_n(q,r,s;\underline{m})$ -/

section CommutativityProof

private lemma stdComplexBilin_bcShort {n : ℕ} (μ : Fin n → ℂ) (i : Fin n) (x : Fin n → ℂ) :
    stdComplexBilin n (bcShortVec μ i) x = μ i * x i := by
  simp [bcShortVec, stdComplexBilin_apply, stdBasisVec_apply]

private lemma stdComplexBilin_bcDouble {n : ℕ} (μ : Fin n → ℂ) (i : Fin n) (x : Fin n → ℂ) :
    stdComplexBilin n (bcDoubleVec μ i) x = 2 * (μ i * x i) := by
  simp [bcDoubleVec, stdComplexBilin_apply, stdBasisVec_apply, mul_assoc]

private lemma stdComplexBilin_bcPlus {n : ℕ} (μ : Fin n → ℂ) (i j : Fin n) (x : Fin n → ℂ) :
    stdComplexBilin n (bcPlusVec μ i j) x = μ i * x i + μ j * x j := by
  simp [bcPlusVec, map_add, stdComplexBilin_apply, stdBasisVec_apply]

private lemma stdComplexBilin_bcMinus {n : ℕ} (μ : Fin n → ℂ) (i j : Fin n) (x : Fin n → ℂ) :
    stdComplexBilin n (bcMinusVec μ i j) x = μ i * x i - μ j * x j := by
  simp [bcMinusVec, map_sub, stdComplexBilin_apply, stdBasisVec_apply]

private lemma reg_conditions_of_mem_trigRegDomain_deformedBC {n : ℕ} {μ : Fin n → ℂ}
    {x : Fin n → ℂ} (hx : x ∈ TrigRegDomain (stdComplexBilin n) (deformedBCConfig μ)) :
    (∀ i : Fin n, Complex.sin (μ i * x i) ≠ 0) ∧
      (∀ i : Fin n, Complex.cos (μ i * x i) ≠ 0) ∧
      (∀ i j : Fin n, i ≠ j →
        Complex.sin (μ i * x i + μ j * x j) ≠ 0 ∧
        Complex.sin (μ i * x i - μ j * x j) ≠ 0 ∧
        Complex.sin (μ i * x i) ^ 2 - Complex.sin (μ j * x j) ^ 2 ≠ 0) := by
  have hreg := mem_trigRegDomain.mp hx
  have hsin : ∀ i : Fin n, Complex.sin (μ i * x i) ≠ 0 := fun i ↦ by
    have h := hreg _ (bcShortVec_mem_deformedBCConfig μ i)
    rwa [stdComplexBilin_bcShort] at h
  have hcos : ∀ i : Fin n, Complex.cos (μ i * x i) ≠ 0 := fun i hc0 ↦ by
    have h := hreg _ (bcDoubleVec_mem_deformedBCConfig μ i)
    rw [stdComplexBilin_bcDouble, Complex.sin_two_mul, hc0, mul_zero] at h
    exact h rfl
  refine ⟨hsin, hcos, fun i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hp := hreg _ (bcPlusVec_mem_deformedBCConfig μ hlt)
    rw [stdComplexBilin_bcPlus] at hp
    have hm := hreg _ (bcMinusVec_mem_deformedBCConfig μ hlt)
    rw [stdComplexBilin_bcMinus] at hm
    refine ⟨hp, hm, ?_⟩
    rw [← sin_add_mul_sin_sub]
    exact mul_ne_zero hp hm
  · have hp := hreg _ (bcPlusVec_mem_deformedBCConfig μ hgt)
    rw [stdComplexBilin_bcPlus, add_comm] at hp
    have hm0 := hreg _ (bcMinusVec_mem_deformedBCConfig μ hgt)
    rw [stdComplexBilin_bcMinus] at hm0
    have hm : Complex.sin (μ i * x i - μ j * x j) ≠ 0 := fun hs0 ↦ hm0 (by
      rw [show μ j * x j - μ i * x i = -(μ i * x i - μ j * x j) by ring,
        Complex.sin_neg, hs0, neg_zero])
    refine ⟨hp, hm, ?_⟩
    rw [← sin_add_mul_sin_sub]
    exact mul_ne_zero hp hm

private lemma thirdPartial_deformedBC_three_distinct {n : ℕ} (q r s : ℂ) (m μ : Fin n → ℂ)
    {x : Fin n → ℂ} (hx : x ∈ TrigAnalyticDomain (stdComplexBilin n) (deformedBCConfig μ))
    {a b k : Fin n} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) :
    thirdPartial (coordTrigPrepotential (deformedBCConfig μ) (deformedBCMultiplicity q r s m μ))
      x a b k = 0 := by
  rw [thirdPartial_coordTrigPrepotential _ _ hx]
  simp only [stdComplexBilin_apply]
  have hrew : (∑ α ∈ deformedBCConfig μ,
      deformedBCMultiplicity q r s m μ α * α a * α b * α k *
        Complex.cot (∑ l : Fin n, α l * x l)) =
      ∑ α ∈ deformedBCConfig μ,
        deformedBCMultiplicity q r s m μ α *
          (α a * α b * α k * Complex.cot (∑ l : Fin n, α l * x l)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, sum_deformedBCConfig_mul]
  have h1 : (∑ i : Fin n, r * m i *
      (bcShortVec μ i a * bcShortVec μ i b * bcShortVec μ i k *
        Complex.cot (∑ l : Fin n, bcShortVec μ i l * x l))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hia : a = i
      · subst hia; simp [bcShortVec, stdBasisVec_apply, hab.symm]
      · simp [bcShortVec, stdBasisVec_apply, hia]
  have h2 : (∑ i : Fin n, (s * m i + (1 / 2 : ℂ) * q * m i * (m i - 1)) *
      (bcDoubleVec μ i a * bcDoubleVec μ i b * bcDoubleVec μ i k *
        Complex.cot (∑ l : Fin n, bcDoubleVec μ i l * x l))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hia : a = i
      · subst hia; simp [bcDoubleVec, stdBasisVec_apply, hab.symm]
      · simp [bcDoubleVec, stdBasisVec_apply, hia]
  have h3 : (∑ p ∈ orderedFinPairs n, q * m p.1 * m p.2 *
      (bcPlusVec μ p.1 p.2 a * bcPlusVec μ p.1 p.2 b * bcPlusVec μ p.1 p.2 k *
        Complex.cot (∑ l : Fin n, bcPlusVec μ p.1 p.2 l * x l))) = 0 :=
    Finset.sum_eq_zero fun ⟨i, j⟩ _ ↦ by
      have hzero : bcPlusVec μ i j a * bcPlusVec μ i j b * bcPlusVec μ i j k = 0 := by
        by_cases ha : a = i ∨ a = j
        · by_cases hb : b = i ∨ b = j
          · have hk_not : k ≠ i ∧ k ≠ j := by
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact False.elim (hab rfl)
              · exact ⟨hak.symm, hbk.symm⟩
              · exact ⟨hbk.symm, hak.symm⟩
              · exact False.elim (hab rfl)
            simp [bcPlusVec, stdBasisVec_apply, hk_not.1, hk_not.2]
          · push Not at hb; simp [bcPlusVec, stdBasisVec_apply, hb.1, hb.2]
        · push Not at ha; simp [bcPlusVec, stdBasisVec_apply, ha.1, ha.2]
      rw [hzero, zero_mul, mul_zero]
  have h4 : (∑ p ∈ orderedFinPairs n, q * m p.1 * m p.2 *
      (bcMinusVec μ p.1 p.2 a * bcMinusVec μ p.1 p.2 b * bcMinusVec μ p.1 p.2 k *
        Complex.cot (∑ l : Fin n, bcMinusVec μ p.1 p.2 l * x l))) = 0 :=
    Finset.sum_eq_zero fun ⟨i, j⟩ _ ↦ by
      have hzero : bcMinusVec μ i j a * bcMinusVec μ i j b * bcMinusVec μ i j k = 0 := by
        by_cases ha : a = i ∨ a = j
        · by_cases hb : b = i ∨ b = j
          · have hk_not : k ≠ i ∧ k ≠ j := by
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact False.elim (hab rfl)
              · exact ⟨hak.symm, hbk.symm⟩
              · exact ⟨hbk.symm, hak.symm⟩
              · exact False.elim (hab rfl)
            simp [bcMinusVec, stdBasisVec_apply, hk_not.1, hk_not.2]
          · push Not at hb; simp [bcMinusVec, stdBasisVec_apply, hb.1, hb.2]
        · push Not at ha; simp [bcMinusVec, stdBasisVec_apply, ha.1, ha.2]
      rw [hzero, zero_mul, mul_zero]
  rw [h1, h2, h3, h4]; ring

private lemma thirdPartial_deformedBC_two_eq {n : ℕ} (q r s : ℂ) {m μ : Fin n → ℂ}
    (hμm : ∀ i, μ i ^ 2 * m i = 1)
    {x : Fin n → ℂ} (hx : x ∈ TrigAnalyticDomain (stdComplexBilin n) (deformedBCConfig μ))
    {a k : Fin n} (hak : a ≠ k) :
    thirdPartial (coordTrigPrepotential (deformedBCConfig μ) (deformedBCMultiplicity q r s m μ))
      x a a k =
      -2 * q * m k * μ k * Complex.sin (μ k * x k) * Complex.cos (μ k * x k) /
        (Complex.sin (μ a * x a) ^ 2 - Complex.sin (μ k * x k) ^ 2) := by
  have hx_reg := trigAnalyticDomain_subset_trigRegDomain _ _ hx
  obtain ⟨_, _, hpair_reg⟩ := reg_conditions_of_mem_trigRegDomain_deformedBC hx_reg
  rw [thirdPartial_coordTrigPrepotential _ _ hx]
  simp only [stdComplexBilin_apply]
  have hrew : (∑ α ∈ deformedBCConfig μ,
      deformedBCMultiplicity q r s m μ α * α a * α a * α k *
        Complex.cot (∑ l : Fin n, α l * x l)) =
      ∑ α ∈ deformedBCConfig μ,
        deformedBCMultiplicity q r s m μ α *
          (α a * α a * α k * Complex.cot (∑ l : Fin n, α l * x l)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, sum_deformedBCConfig_mul]
  have h1 : (∑ i : Fin n, r * m i *
      (bcShortVec μ i a * bcShortVec μ i a * bcShortVec μ i k *
        Complex.cot (∑ l : Fin n, bcShortVec μ i l * x l))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hia : a = i
      · subst hia; simp [bcShortVec, stdBasisVec_apply, hak.symm]
      · simp [bcShortVec, stdBasisVec_apply, hia]
  have h2 : (∑ i : Fin n, (s * m i + (1 / 2 : ℂ) * q * m i * (m i - 1)) *
      (bcDoubleVec μ i a * bcDoubleVec μ i a * bcDoubleVec μ i k *
        Complex.cot (∑ l : Fin n, bcDoubleVec μ i l * x l))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hia : a = i
      · subst hia; simp [bcDoubleVec, stdBasisVec_apply, hak.symm]
      · simp [bcDoubleVec, stdBasisVec_apply, hia]
  rw [h1, h2, zero_add, zero_add, ← Finset.sum_add_distrib]
  rcases lt_or_gt_of_ne hak with hlt | hgt
  · have hp₀ : (a, k) ∈ orderedFinPairs n := mem_orderedFinPairs.mpr hlt
    rw [Finset.sum_eq_single (a, k) (fun ⟨i, j⟩ hp hne ↦ ?_) (fun hn ↦ False.elim (hn hp₀))]
    · have hsum_p : (∑ l : Fin n, bcPlusVec μ a k l * x l) = μ a * x a + μ k * x k := by
        simpa only [stdComplexBilin_apply] using stdComplexBilin_bcPlus μ a k x
      have hsum_m : (∑ l : Fin n, bcMinusVec μ a k l * x l) = μ a * x a - μ k * x k := by
        simpa only [stdComplexBilin_apply] using stdComplexBilin_bcMinus μ a k x
      rw [hsum_p, hsum_m]
      simp only [bcPlusVec, bcMinusVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        stdBasisVec_apply, ↓reduceIte, hak, hak.symm, smul_eq_mul, mul_one, mul_zero,
        add_zero, zero_add, sub_zero, zero_sub]
      have hcomb : q * m a * m k * (μ a * μ a * μ k * Complex.cot (μ a * x a + μ k * x k)) +
          q * m a * m k * (μ a * μ a * -μ k * Complex.cot (μ a * x a - μ k * x k)) =
          q * (μ a ^ 2 * m a) * m k * μ k *
            (Complex.cot (μ a * x a + μ k * x k) - Complex.cot (μ a * x a - μ k * x k)) := by ring
      rw [hcomb, hμm a, cot_add_sub_cot_sub (hpair_reg a k hak).1 (hpair_reg a k hak).2.1]
      ring
    · have hij : i < j := mem_orderedFinPairs.mp hp
      have hzero : bcPlusVec μ i j a * bcPlusVec μ i j k = 0 ∧
          bcMinusVec μ i j a * bcMinusVec μ i j k = 0 := by
        by_cases ha : a = i ∨ a = j
        · by_cases hk : k = i ∨ k = j
          · exfalso
            rcases ha with rfl | rfl <;> rcases hk with rfl | rfl
            · exact hak rfl
            · exact hne rfl
            · exact lt_asymm hij hlt
            · exact hak rfl
          · push Not at hk; simp [bcPlusVec, bcMinusVec, stdBasisVec_apply, hk.1, hk.2]
        · push Not at ha; simp [bcPlusVec, bcMinusVec, stdBasisVec_apply, ha.1, ha.2]
      have h0p : bcPlusVec μ i j a * bcPlusVec μ i j a * bcPlusVec μ i j k = 0 := by
        linear_combination bcPlusVec μ i j a * hzero.1
      have h0m : bcMinusVec μ i j a * bcMinusVec μ i j a * bcMinusVec μ i j k = 0 := by
        linear_combination bcMinusVec μ i j a * hzero.2
      rw [h0p, h0m]; ring
  · have hp₀ : (k, a) ∈ orderedFinPairs n := mem_orderedFinPairs.mpr hgt
    rw [Finset.sum_eq_single (k, a) (fun ⟨i, j⟩ hp hne ↦ ?_) (fun hn ↦ False.elim (hn hp₀))]
    · have hsum_p : (∑ l : Fin n, bcPlusVec μ k a l * x l) = μ k * x k + μ a * x a := by
        simpa only [stdComplexBilin_apply] using stdComplexBilin_bcPlus μ k a x
      have hsum_m : (∑ l : Fin n, bcMinusVec μ k a l * x l) = μ k * x k - μ a * x a := by
        simpa only [stdComplexBilin_apply] using stdComplexBilin_bcMinus μ k a x
      rw [hsum_p, hsum_m]
      simp only [bcPlusVec, bcMinusVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        stdBasisVec_apply, ↓reduceIte, hak, hak.symm, smul_eq_mul, mul_one, mul_zero,
        add_zero, zero_add, sub_zero, zero_sub]
      have hcomb : q * m k * m a * (μ a * μ a * μ k * Complex.cot (μ k * x k + μ a * x a)) +
          q * m k * m a * (-μ a * -μ a * μ k * Complex.cot (μ k * x k - μ a * x a)) =
          q * (μ a ^ 2 * m a) * m k * μ k *
            (Complex.cot (μ k * x k + μ a * x a) + Complex.cot (μ k * x k - μ a * x a)) := by ring
      rw [hcomb, hμm a, cot_add_add_cot_sub (hpair_reg k a hak.symm).1
        (hpair_reg k a hak.symm).2.1]
      have hden_neg : Complex.sin (μ k * x k) ^ 2 - Complex.sin (μ a * x a) ^ 2 =
          -(Complex.sin (μ a * x a) ^ 2 - Complex.sin (μ k * x k) ^ 2) := by ring
      rw [hden_neg, div_neg]
      ring
    · have hij : i < j := mem_orderedFinPairs.mp hp
      have hzero : bcPlusVec μ i j a * bcPlusVec μ i j k = 0 ∧
          bcMinusVec μ i j a * bcMinusVec μ i j k = 0 := by
        by_cases ha : a = i ∨ a = j
        · by_cases hk : k = i ∨ k = j
          · exfalso
            rcases ha with rfl | rfl <;> rcases hk with rfl | rfl
            · exact hak rfl
            · exact lt_asymm hij hgt
            · exact hne rfl
            · exact hak rfl
          · push Not at hk; simp [bcPlusVec, bcMinusVec, stdBasisVec_apply, hk.1, hk.2]
        · push Not at ha; simp [bcPlusVec, bcMinusVec, stdBasisVec_apply, ha.1, ha.2]
      have h0p : bcPlusVec μ i j a * bcPlusVec μ i j a * bcPlusVec μ i j k = 0 := by
        linear_combination bcPlusVec μ i j a * hzero.1
      have h0m : bcMinusVec μ i j a * bcMinusVec μ i j a * bcMinusVec μ i j k = 0 := by
        linear_combination bcMinusVec μ i j a * hzero.2
      rw [h0p, h0m]; ring

private lemma thirdPartial_deformedBC_diag {n : ℕ} (q r s : ℂ) {m μ : Fin n → ℂ}
    (hμm : ∀ i, μ i ^ 2 * m i = 1)
    {x : Fin n → ℂ} (hx : x ∈ TrigAnalyticDomain (stdComplexBilin n) (deformedBCConfig μ))
    (i : Fin n) :
    thirdPartial (coordTrigPrepotential (deformedBCConfig μ) (deformedBCMultiplicity q r s m μ))
      x i i i =
      r * μ i * (Complex.cos (μ i * x i) / Complex.sin (μ i * x i)) +
      (4 * s + 2 * q * (m i - 1)) * μ i *
        ((1 - 2 * Complex.sin (μ i * x i) ^ 2) /
          (Complex.sin (μ i * x i) * Complex.cos (μ i * x i))) +
      ∑ l ∈ Finset.univ.erase i,
        q * μ i * m l *
          (2 * Complex.sin (μ i * x i) * Complex.cos (μ i * x i) /
            (Complex.sin (μ i * x i) ^ 2 - Complex.sin (μ l * x l) ^ 2)) := by
  have hx_reg := trigAnalyticDomain_subset_trigRegDomain _ _ hx
  obtain ⟨hsin, hcos, hpair_reg⟩ := reg_conditions_of_mem_trigRegDomain_deformedBC hx_reg
  rw [thirdPartial_coordTrigPrepotential _ _ hx]
  simp only [stdComplexBilin_apply]
  have hrew : (∑ α ∈ deformedBCConfig μ,
      deformedBCMultiplicity q r s m μ α * α i * α i * α i *
        Complex.cot (∑ l : Fin n, α l * x l)) =
      ∑ α ∈ deformedBCConfig μ,
        deformedBCMultiplicity q r s m μ α *
          (α i * α i * α i * Complex.cot (∑ l : Fin n, α l * x l)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, sum_deformedBCConfig_mul]
  have h1 : (∑ k : Fin n, r * m k *
      (bcShortVec μ k i * bcShortVec μ k i * bcShortVec μ k i *
        Complex.cot (∑ l : Fin n, bcShortVec μ k l * x l))) =
      r * μ i * (Complex.cos (μ i * x i) / Complex.sin (μ i * x i)) := by
    rw [Finset.sum_eq_single i
      (fun k _ hki ↦ by simp [bcShortVec, stdBasisVec_apply, hki.symm])
      (fun hn ↦ False.elim (hn (Finset.mem_univ i)))]
    have harg : (∑ l : Fin n, bcShortVec μ i l * x l) = μ i * x i := by
      simpa only [stdComplexBilin_apply] using stdComplexBilin_bcShort μ i x
    rw [harg, Complex.cot_eq_cos_div_sin]
    simp only [bcShortVec, Pi.smul_apply, stdBasisVec_apply, ↓reduceIte, smul_eq_mul, mul_one]
    linear_combination r * μ i * (Complex.cos (μ i * x i) / Complex.sin (μ i * x i)) * hμm i
  have h2 : (∑ k : Fin n, (s * m k + (1 / 2 : ℂ) * q * m k * (m k - 1)) *
      (bcDoubleVec μ k i * bcDoubleVec μ k i * bcDoubleVec μ k i *
        Complex.cot (∑ l : Fin n, bcDoubleVec μ k l * x l))) =
      (4 * s + 2 * q * (m i - 1)) * μ i *
        ((1 - 2 * Complex.sin (μ i * x i) ^ 2) /
          (Complex.sin (μ i * x i) * Complex.cos (μ i * x i))) := by
    rw [Finset.sum_eq_single i
      (fun k _ hki ↦ by simp [bcDoubleVec, stdBasisVec_apply, hki.symm])
      (fun hn ↦ False.elim (hn (Finset.mem_univ i)))]
    have harg : (∑ l : Fin n, bcDoubleVec μ i l * x l) = 2 * (μ i * x i) := by
      simpa only [stdComplexBilin_apply] using stdComplexBilin_bcDouble μ i x
    rw [harg, cot_two_mul_eq]
    simp only [bcDoubleVec, Pi.smul_apply, stdBasisVec_apply, ↓reduceIte, smul_eq_mul, mul_one]
    have h2div : (1 - 2 * Complex.sin (μ i * x i) ^ 2) /
        (2 * Complex.sin (μ i * x i) * Complex.cos (μ i * x i)) =
        (1 / 2 : ℂ) * ((1 - 2 * Complex.sin (μ i * x i) ^ 2) /
          (Complex.sin (μ i * x i) * Complex.cos (μ i * x i))) := by
      field_simp [hsin i, hcos i]
    rw [h2div]
    linear_combination (4 * s + 2 * q * (m i - 1)) * μ i *
      ((1 - 2 * Complex.sin (μ i * x i) ^ 2) /
        (Complex.sin (μ i * x i) * Complex.cos (μ i * x i))) * hμm i
  rw [h1, h2, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  -- Partition `Finset.univ.erase i` into `{l | i < l}` and `{l | l < i}`:
  have hpair_eval : ∀ p ∈ orderedFinPairs n,
      q * m p.1 * m p.2 *
          (bcPlusVec μ p.1 p.2 i * bcPlusVec μ p.1 p.2 i * bcPlusVec μ p.1 p.2 i *
            Complex.cot (∑ l : Fin n, bcPlusVec μ p.1 p.2 l * x l)) +
        q * m p.1 * m p.2 *
          (bcMinusVec μ p.1 p.2 i * bcMinusVec μ p.1 p.2 i * bcMinusVec μ p.1 p.2 i *
            Complex.cot (∑ l : Fin n, bcMinusVec μ p.1 p.2 l * x l)) =
      (if p.1 = i then
          q * μ i * m p.2 *
            (2 * Complex.sin (μ i * x i) * Complex.cos (μ i * x i) /
              (Complex.sin (μ i * x i) ^ 2 - Complex.sin (μ p.2 * x p.2) ^ 2))
        else 0) +
      (if p.2 = i then
          q * μ i * m p.1 *
            (2 * Complex.sin (μ i * x i) * Complex.cos (μ i * x i) /
              (Complex.sin (μ i * x i) ^ 2 - Complex.sin (μ p.1 * x p.1) ^ 2))
        else 0) := by
    rintro ⟨a, b⟩ hp
    have hab : a < b := mem_orderedFinPairs.mp hp
    have hsum_p : (∑ l : Fin n, bcPlusVec μ a b l * x l) = μ a * x a + μ b * x b := by
      simpa only [stdComplexBilin_apply] using stdComplexBilin_bcPlus μ a b x
    have hsum_m : (∑ l : Fin n, bcMinusVec μ a b l * x l) = μ a * x a - μ b * x b := by
      simpa only [stdComplexBilin_apply] using stdComplexBilin_bcMinus μ a b x
    rw [hsum_p, hsum_m]
    by_cases hai : a = i
    · subst hai
      have hbi : b ≠ a := hab.ne'
      simp only [↓reduceIte, hbi, bcPlusVec, bcMinusVec, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, stdBasisVec_apply, hab.ne, smul_eq_mul, mul_one, mul_zero,
        add_zero, sub_zero]
      have hcomb : q * m a * m b * (μ a * μ a * μ a * Complex.cot (μ a * x a + μ b * x b)) +
          q * m a * m b * (μ a * μ a * μ a * Complex.cot (μ a * x a - μ b * x b)) =
          q * (μ a ^ 2 * m a) * μ a * m b *
            (Complex.cot (μ a * x a + μ b * x b) + Complex.cot (μ a * x a - μ b * x b)) := by ring
      rw [hcomb, hμm a, cot_add_add_cot_sub (hpair_reg a b hab.ne).1 (hpair_reg a b hab.ne).2.1]
      ring
    · by_cases hbi : b = i
      · subst hbi
        have hba : b ≠ a := Ne.symm hai
        simp only [↓reduceIte, hai, hba, bcPlusVec, bcMinusVec, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, stdBasisVec_apply, smul_eq_mul, mul_one, mul_zero, zero_add, zero_sub]
        have hcomb : q * m a * m b * (μ b * μ b * μ b * Complex.cot (μ a * x a + μ b * x b)) +
            q * m a * m b * (-μ b * -μ b * -μ b * Complex.cot (μ a * x a - μ b * x b)) =
            q * (μ b ^ 2 * m b) * μ b * m a *
              (Complex.cot (μ a * x a + μ b * x b) - Complex.cot (μ a * x a - μ b * x b)) := by ring
        rw [hcomb, hμm b, cot_add_sub_cot_sub (hpair_reg a b hab.ne).1 (hpair_reg a b hab.ne).2.1]
        have hden : Complex.sin (μ a * x a) ^ 2 - Complex.sin (μ b * x b) ^ 2 =
            -(Complex.sin (μ b * x b) ^ 2 - Complex.sin (μ a * x a) ^ 2) := by ring
        rw [hden, div_neg]
        ring
      · simp [hai, hbi, bcPlusVec, bcMinusVec, stdBasisVec_apply, (Ne.symm hai), (Ne.symm hbi)]
  rw [Finset.sum_congr rfl hpair_eval, Finset.sum_add_distrib]
  let termL : Fin n → ℂ := fun l ↦
    q * μ i * m l *
      (2 * Complex.sin (μ i * x i) * Complex.cos (μ i * x i) /
        (Complex.sin (μ i * x i) ^ 2 - Complex.sin (μ l * x l) ^ 2))
  have hsR : (∑ p ∈ orderedFinPairs n, if p.1 = i then termL p.2 else 0) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ i < l), termL l := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ p.2)
      (fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hp0, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_orderedFinPairs.mp hp0⟩)
      (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext
        ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h)
      (fun l hl ↦ ⟨(i, l), Finset.mem_filter.mpr
        ⟨mem_orderedFinPairs.mpr (Finset.mem_filter.mp hl).2, rfl⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsL : (∑ p ∈ orderedFinPairs n, if p.2 = i then termL p.1 else 0) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < i), termL l := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hp0, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_orderedFinPairs.mp hp0⟩)
      (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
        ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
      (fun l hl ↦ ⟨(l, i), Finset.mem_filter.mpr
        ⟨mem_orderedFinPairs.mpr (Finset.mem_filter.mp hl).2, rfl⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  change (∑ p ∈ orderedFinPairs n, if p.1 = i then termL p.2 else 0) +
      (∑ p ∈ orderedFinPairs n, if p.2 = i then termL p.1 else 0) =
      ∑ l ∈ Finset.univ.erase i, termL l
  rw [hsR, hsL, ← Finset.sum_union
    (Finset.disjoint_left.mpr fun l h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]
  congr 1
  ext l
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  exact ⟨fun h ↦ ⟨h.elim (fun h1 ↦ h1.ne') (fun h2 ↦ h2.ne), trivial⟩,
    fun ⟨hne, _⟩ ↦ (lt_or_gt_of_ne hne).symm⟩

private lemma comm_entry_three_deformedBC {n : ℕ} {q r s : ℂ} {m μ : Fin n → ℂ}
    (hμm : ∀ i, μ i ^ 2 * m i = 1)
    {x : Fin n → ℂ} (hx : x ∈ TrigAnalyticDomain (stdComplexBilin n) (deformedBCConfig μ))
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let F := coordTrigPrepotential (deformedBCConfig μ) (deformedBCMultiplicity q r s m μ)
    (∑ l : Fin n,
      (thirdPartial F x i i l * thirdPartial F x l j k -
        thirdPartial F x j i l * thirdPartial F x l i k)) = 0 := by
  intro F
  have hx_reg := trigAnalyticDomain_subset_trigRegDomain _ _ hx
  obtain ⟨_, _, hpair_reg⟩ := reg_conditions_of_mem_trigRegDomain_deformedBC hx_reg
  have hC3 : ContDiffAt ℂ 3 F x := contDiffAt_coordTrigPrepotential _ _ hx
  have hsym12 : ∀ a b c, thirdPartial F x a b c = thirdPartial F x b a c :=
    fun a b c ↦ thirdPartial_comm₁₂ hC3 a b c
  have hsym23 : ∀ a b c, thirdPartial F x a b c = thirdPartial F x a c b :=
    fun a b c ↦ thirdPartial_comm₂₃ hC3 a b c
  have h3_zero : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w → thirdPartial F x u v w = 0 :=
    fun u v w huv huw hvw ↦ thirdPartial_deformedBC_three_distinct q r s m μ hx huv huw hvw
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm,
      Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩)]
  have hrest0 : (∑ l ∈ ((Finset.univ.erase i).erase j).erase k,
      (thirdPartial F x i i l * thirdPartial F x l j k -
        thirdPartial F x j i l * thirdPartial F x l i k)) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).1
      rw [h3_zero l j k hlj hlk hjk, h3_zero j i l hij.symm hlj.symm hli.symm]; ring
  rw [hrest0, add_zero, h3_zero i j k hij hik hjk, mul_zero, zero_sub,
    h3_zero j i k hij.symm hjk hik, mul_zero, zero_mul, sub_zero, sub_zero,
    hsym12 j i i, hsym23 i j i, hsym23 k j k]
  rw [thirdPartial_deformedBC_two_eq q r s hμm hx hij,
    thirdPartial_deformedBC_two_eq q r s hμm hx hik,
    thirdPartial_deformedBC_two_eq q r s hμm hx hjk,
    thirdPartial_deformedBC_two_eq q r s hμm hx hjk.symm]
  have hd_ij : Complex.sin (μ i * x i) ^ 2 - Complex.sin (μ j * x j) ^ 2 ≠ 0 :=
    (hpair_reg i j hij).2.2
  have hd_ik : Complex.sin (μ i * x i) ^ 2 - Complex.sin (μ k * x k) ^ 2 ≠ 0 :=
    (hpair_reg i k hik).2.2
  have hd_jk : Complex.sin (μ j * x j) ^ 2 - Complex.sin (μ k * x k) ^ 2 ≠ 0 :=
    (hpair_reg j k hjk).2.2
  rw [show Complex.sin (μ k * x k) ^ 2 - Complex.sin (μ j * x j) ^ 2 =
      -(Complex.sin (μ j * x j) ^ 2 - Complex.sin (μ k * x k) ^ 2) by ring]
  field_simp [hd_ij, hd_ik, hd_jk]
  ring

private lemma comm_entry_pair_deformedBC {n : ℕ} {q r s : ℂ} {m μ : Fin n → ℂ}
    (hμm : ∀ i, μ i ^ 2 * m i = 1)
    (hr : r = -8 * s - 2 * q * ((∑ i : Fin n, m i) - 2))
    {x : Fin n → ℂ} (hx : x ∈ TrigAnalyticDomain (stdComplexBilin n) (deformedBCConfig μ))
    {i j : Fin n} (hij : i ≠ j) :
    let F := coordTrigPrepotential (deformedBCConfig μ) (deformedBCMultiplicity q r s m μ)
    (∑ l : Fin n,
      (thirdPartial F x i i l * thirdPartial F x l j j -
        thirdPartial F x j i l * thirdPartial F x l i j)) = 0 := by
  intro F
  have hx_reg := trigAnalyticDomain_subset_trigRegDomain _ _ hx
  obtain ⟨hsin, hcos, hpair_reg⟩ := reg_conditions_of_mem_trigRegDomain_deformedBC hx_reg
  have hC3 : ContDiffAt ℂ 3 F x := contDiffAt_coordTrigPrepotential _ _ hx
  have hsym12 : ∀ a b c, thirdPartial F x a b c = thirdPartial F x b a c :=
    fun a b c ↦ thirdPartial_comm₁₂ hC3 a b c
  have hsym23 : ∀ a b c, thirdPartial F x a b c = thirdPartial F x a c b :=
    fun a b c ↦ thirdPartial_comm₂₃ hC3 a b c
  have h3_zero : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w → thirdPartial F x u v w = 0 :=
    fun u v w huv huw hvw ↦ thirdPartial_deformedBC_three_distinct q r s m μ hx huv huw hvw
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hsym_iij : thirdPartial F x j i i = thirdPartial F x i i j := by
    rw [hsym12 j i i, hsym23 i j i]
  have hsym_jji : thirdPartial F x i j j = thirdPartial F x j j i ∧
      thirdPartial F x j i j = thirdPartial F x j j i :=
    ⟨by rw [hsym12 i j j, hsym23 j i j], hsym23 j i j⟩
  rw [hsym_iij, hsym_jji.1, hsym_jji.2]
  have herase_term : ∀ l ∈ (Finset.univ.erase i).erase j,
      thirdPartial F x i i l * thirdPartial F x l j j -
        thirdPartial F x j i l * thirdPartial F x l i j =
      thirdPartial F x i i l * thirdPartial F x j j l := by
    intro l hl
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    rw [h3_zero j i l hij.symm hlj.symm hli.symm, zero_mul, sub_zero,
      hsym12 l j j, hsym23 j l j]
  rw [Finset.sum_congr rfl herase_term]
  let S : Fin n → ℂ := fun k ↦ Complex.sin (μ k * x k)
  let C : Fin n → ℂ := fun k ↦ Complex.cos (μ k * x k)
  have hSC : ∀ k : Fin n, C k ^ 2 = 1 - S k ^ 2 := fun k ↦ by
    dsimp only [S, C]; linear_combination Complex.sin_sq_add_cos_sq (μ k * x k)
  have hFiij : thirdPartial F x i i j =
      -2 * q * m j * μ j * S j * C j / (S i ^ 2 - S j ^ 2) :=
    thirdPartial_deformedBC_two_eq q r s hμm hx hij
  have hFjji : thirdPartial F x j j i =
      -2 * q * m i * μ i * S i * C i / (S j ^ 2 - S i ^ 2) :=
    thirdPartial_deformedBC_two_eq q r s hμm hx hij.symm
  have hFiii := thirdPartial_deformedBC_diag q r s hμm hx i
  have hFjjj := thirdPartial_deformedBC_diag q r s hμm hx j
  have hFiii_split : (∑ l ∈ Finset.univ.erase i,
      q * μ i * m l * (2 * S i * C i / (S i ^ 2 - S l ^ 2))) =
      q * μ i * m j * (2 * S i * C i / (S i ^ 2 - S j ^ 2)) +
        ∑ l ∈ (Finset.univ.erase i).erase j,
          q * μ i * m l * (2 * S i * C i / (S i ^ 2 - S l ^ 2)) :=
    (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).symm
  have herase_comm : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j := by
    ext l; simp [and_comm]
  have hFjjj_split : (∑ l ∈ Finset.univ.erase j,
      q * μ j * m l * (2 * S j * C j / (S j ^ 2 - S l ^ 2))) =
      q * μ j * m i * (2 * S j * C j / (S j ^ 2 - S i ^ 2)) +
        ∑ l ∈ (Finset.univ.erase i).erase j,
          q * μ j * m l * (2 * S j * C j / (S j ^ 2 - S l ^ 2)) := by
    rw [← herase_comm]
    exact (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)).symm
  have hd_ij : S i ^ 2 - S j ^ 2 ≠ 0 := (hpair_reg i j hij).2.2
  have hd_ji : S j ^ 2 - S i ^ 2 ≠ 0 := (hpair_reg j i hij.symm).2.2
  have hl_const : ∀ l ∈ (Finset.univ.erase i).erase j,
      (q * μ i * m l * (2 * S i * C i / (S i ^ 2 - S l ^ 2))) * thirdPartial F x j j i +
        thirdPartial F x i i j * (q * μ j * m l * (2 * S j * C j / (S j ^ 2 - S l ^ 2))) +
        thirdPartial F x i i l * thirdPartial F x j j l = -4 * q ^ 2 * m l := by
    intro l hl
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    rw [hFiij, hFjji, thirdPartial_deformedBC_two_eq q r s hμm hx hli.symm,
      thirdPartial_deformedBC_two_eq q r s hμm hx hlj.symm]
    change (q * μ i * m l * (2 * S i * C i / (S i ^ 2 - S l ^ 2))) *
        (-2 * q * m i * μ i * S i * C i / (S j ^ 2 - S i ^ 2)) +
      (-2 * q * m j * μ j * S j * C j / (S i ^ 2 - S j ^ 2)) *
        (q * μ j * m l * (2 * S j * C j / (S j ^ 2 - S l ^ 2))) +
      (-2 * q * m l * μ l * S l * C l / (S i ^ 2 - S l ^ 2)) *
        (-2 * q * m l * μ l * S l * C l / (S j ^ 2 - S l ^ 2)) = -4 * q ^ 2 * m l
    have hd_il : S i ^ 2 - S l ^ 2 ≠ 0 := (hpair_reg i l hli.symm).2.2
    have hd_jl : S j ^ 2 - S l ^ 2 ≠ 0 := (hpair_reg j l hlj.symm).2.2
    have p1 : (q * μ i * m l * (2 * S i * C i / (S i ^ 2 - S l ^ 2))) *
        (-2 * q * m i * μ i * S i * C i / (S j ^ 2 - S i ^ 2)) =
        4 * q ^ 2 * m l * S i ^ 2 * (1 - S i ^ 2) /
          ((S i ^ 2 - S l ^ 2) * (S i ^ 2 - S j ^ 2)) := by
      rw [show S j ^ 2 - S i ^ 2 = -(S i ^ 2 - S j ^ 2) by ring]
      trans (4 * q ^ 2 * m l * S i ^ 2 * C i ^ 2 * (μ i ^ 2 * m i)) /
        ((S i ^ 2 - S l ^ 2) * (S i ^ 2 - S j ^ 2))
      · field_simp [hd_il, hd_ij]; ring
      · rw [hμm i, hSC i]; ring
    have p2 : (-2 * q * m j * μ j * S j * C j / (S i ^ 2 - S j ^ 2)) *
        (q * μ j * m l * (2 * S j * C j / (S j ^ 2 - S l ^ 2))) =
        -4 * q ^ 2 * m l * S j ^ 2 * (1 - S j ^ 2) /
          ((S i ^ 2 - S j ^ 2) * (S j ^ 2 - S l ^ 2)) := by
      trans (-4 * q ^ 2 * m l * S j ^ 2 * C j ^ 2 * (μ j ^ 2 * m j)) /
        ((S i ^ 2 - S j ^ 2) * (S j ^ 2 - S l ^ 2))
      · field_simp [hd_ij, hd_jl]; ring
      · rw [hμm j, hSC j]; ring
    have p3 : (-2 * q * m l * μ l * S l * C l / (S i ^ 2 - S l ^ 2)) *
        (-2 * q * m l * μ l * S l * C l / (S j ^ 2 - S l ^ 2)) =
        4 * q ^ 2 * m l * S l ^ 2 * (1 - S l ^ 2) /
          ((S i ^ 2 - S l ^ 2) * (S j ^ 2 - S l ^ 2)) := by
      trans (4 * q ^ 2 * m l * S l ^ 2 * C l ^ 2 * (μ l ^ 2 * m l)) /
        ((S i ^ 2 - S l ^ 2) * (S j ^ 2 - S l ^ 2))
      · field_simp [hd_il, hd_jl]; ring
      · rw [hμm l, hSC l]; ring
    rw [p1, p2, p3]; field_simp [hd_ij, hd_il, hd_jl]; ring
  have hsum_m_erase : (∑ l ∈ (Finset.univ.erase i).erase j, (-4 * q ^ 2 * m l)) =
      -4 * q ^ 2 * ((∑ l : Fin n, m l) - m i - m j) := by
    rw [← Finset.mul_sum]
    have htot : ∑ l : Fin n, m l = m i + (m j + ∑ l ∈ (Finset.univ.erase i).erase j, m l) := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [htot]; ring
  have hpart_gen : ∀ a b : Fin n, a ≠ b →
      (r * μ a * (C a / S a) +
        (4 * s + 2 * q * (m a - 1)) * μ a * ((1 - 2 * S a ^ 2) / (S a * C a)) +
        q * μ a * m b * (2 * S a * C a / (S a ^ 2 - S b ^ 2))) *
        (-2 * q * m a * μ a * S a * C a / (S b ^ 2 - S a ^ 2)) -
      (-2 * q * m b * μ b * S b * C b / (S a ^ 2 - S b ^ 2)) *
        (-2 * q * m b * μ b * S b * C b / (S a ^ 2 - S b ^ 2)) =
      (-2 * q * r * (1 - S a ^ 2) - 2 * q * (4 * s + 2 * q * (m a - 1)) * (1 - 2 * S a ^ 2)) /
        (S b ^ 2 - S a ^ 2) -
      4 * q ^ 2 * m b * S a ^ 2 * (1 - S a ^ 2) / ((S a ^ 2 - S b ^ 2) * (S b ^ 2 - S a ^ 2)) -
      4 * q ^ 2 * m b * S b ^ 2 * (1 - S b ^ 2) / (S a ^ 2 - S b ^ 2) ^ 2 := by
    intro a b hab
    have hd_ab : S a ^ 2 - S b ^ 2 ≠ 0 := (hpair_reg a b hab).2.2
    have hd_ba : S b ^ 2 - S a ^ 2 ≠ 0 := (hpair_reg b a hab.symm).2.2
    have hs_a : S a ≠ 0 := hsin a
    have hc_a : C a ≠ 0 := hcos a
    rw [add_mul, add_mul]
    have t1 : (r * μ a * (C a / S a)) * (-2 * q * m a * μ a * S a * C a / (S b ^ 2 - S a ^ 2)) =
        -2 * q * r * (1 - S a ^ 2) / (S b ^ 2 - S a ^ 2) := by
      trans (-2 * q * r * C a ^ 2 * (μ a ^ 2 * m a)) / (S b ^ 2 - S a ^ 2)
      · field_simp [hs_a, hd_ba]
      · rw [hμm a, hSC a]; ring
    have t2 : ((4 * s + 2 * q * (m a - 1)) * μ a * ((1 - 2 * S a ^ 2) / (S a * C a))) *
        (-2 * q * m a * μ a * S a * C a / (S b ^ 2 - S a ^ 2)) =
        -2 * q * (4 * s + 2 * q * (m a - 1)) * (1 - 2 * S a ^ 2) / (S b ^ 2 - S a ^ 2) := by
      trans (-2 * q * (4 * s + 2 * q * (m a - 1)) * (1 - 2 * S a ^ 2) * (μ a ^ 2 * m a)) /
        (S b ^ 2 - S a ^ 2)
      · field_simp [hs_a, hc_a, hd_ba]
      · rw [hμm a]; ring
    have t3 : (q * μ a * m b * (2 * S a * C a / (S a ^ 2 - S b ^ 2))) *
        (-2 * q * m a * μ a * S a * C a / (S b ^ 2 - S a ^ 2)) =
        -4 * q ^ 2 * m b * S a ^ 2 * (1 - S a ^ 2) /
          ((S a ^ 2 - S b ^ 2) * (S b ^ 2 - S a ^ 2)) := by
      trans (-4 * q ^ 2 * m b * S a ^ 2 * C a ^ 2 * (μ a ^ 2 * m a)) /
        ((S a ^ 2 - S b ^ 2) * (S b ^ 2 - S a ^ 2))
      · field_simp [hd_ab, hd_ba]; ring
      · rw [hμm a, hSC a]; ring
    have t4 : (-2 * q * m b * μ b * S b * C b / (S a ^ 2 - S b ^ 2)) *
        (-2 * q * m b * μ b * S b * C b / (S a ^ 2 - S b ^ 2)) =
        4 * q ^ 2 * m b * S b ^ 2 * (1 - S b ^ 2) / (S a ^ 2 - S b ^ 2) ^ 2 := by
      trans (4 * q ^ 2 * m b * S b ^ 2 * C b ^ 2 * (μ b ^ 2 * m b)) / (S a ^ 2 - S b ^ 2) ^ 2
      · field_simp [hd_ab]; ring
      · rw [hμm b, hSC b]; ring
    rw [t1, t2, t3, t4, show S b ^ 2 - S a ^ 2 = -(S a ^ 2 - S b ^ 2) by ring]
    field_simp [hd_ab]; ring
  have hpart_i :
      (r * μ i * (C i / S i) +
        (4 * s + 2 * q * (m i - 1)) * μ i * ((1 - 2 * S i ^ 2) / (S i * C i)) +
        q * μ i * m j * (2 * S i * C i / (S i ^ 2 - S j ^ 2))) * thirdPartial F x j j i -
      thirdPartial F x i i j * thirdPartial F x i i j =
      (-2 * q * r * (1 - S i ^ 2) - 2 * q * (4 * s + 2 * q * (m i - 1)) * (1 - 2 * S i ^ 2)) /
        (S j ^ 2 - S i ^ 2) -
      4 * q ^ 2 * m j * S i ^ 2 * (1 - S i ^ 2) / ((S i ^ 2 - S j ^ 2) * (S j ^ 2 - S i ^ 2)) -
      4 * q ^ 2 * m j * S j ^ 2 * (1 - S j ^ 2) / (S i ^ 2 - S j ^ 2) ^ 2 := by
    rw [hFiij, hFjji]
    exact hpart_gen i j hij
  have hpart_j :
      thirdPartial F x i i j * (r * μ j * (C j / S j) +
        (4 * s + 2 * q * (m j - 1)) * μ j * ((1 - 2 * S j ^ 2) / (S j * C j)) +
        q * μ j * m i * (2 * S j * C j / (S j ^ 2 - S i ^ 2))) -
      thirdPartial F x j j i * thirdPartial F x j j i =
      (-2 * q * r * (1 - S j ^ 2) - 2 * q * (4 * s + 2 * q * (m j - 1)) * (1 - 2 * S j ^ 2)) /
        (S i ^ 2 - S j ^ 2) -
      4 * q ^ 2 * m i * S j ^ 2 * (1 - S j ^ 2) / ((S i ^ 2 - S j ^ 2) * (S j ^ 2 - S i ^ 2)) -
      4 * q ^ 2 * m i * S i ^ 2 * (1 - S i ^ 2) / (S j ^ 2 - S i ^ 2) ^ 2 := by
    rw [mul_comm (thirdPartial F x i i j), hFiij, hFjji]
    convert hpart_gen j i hij.symm using 2
    ring
  change (thirdPartial F x i i i * thirdPartial F x j j i -
      thirdPartial F x i i j * thirdPartial F x i i j) +
    ((thirdPartial F x i i j * thirdPartial F x j j j -
      thirdPartial F x j j i * thirdPartial F x j j i) +
    ∑ l ∈ (Finset.univ.erase i).erase j,
      thirdPartial F x i i l * thirdPartial F x j j l) = 0
  rw [hFiii, hFjjj]
  change ((r * μ i * (C i / S i) +
        (4 * s + 2 * q * (m i - 1)) * μ i * ((1 - 2 * S i ^ 2) / (S i * C i)) +
        ∑ l ∈ Finset.univ.erase i, q * μ i * m l * (2 * S i * C i / (S i ^ 2 - S l ^ 2))) *
      thirdPartial F x j j i - thirdPartial F x i i j * thirdPartial F x i i j) +
    ((thirdPartial F x i i j * (r * μ j * (C j / S j) +
        (4 * s + 2 * q * (m j - 1)) * μ j * ((1 - 2 * S j ^ 2) / (S j * C j)) +
        ∑ l ∈ Finset.univ.erase j, q * μ j * m l * (2 * S j * C j / (S j ^ 2 - S l ^ 2))) -
      thirdPartial F x j j i * thirdPartial F x j j i) +
    ∑ l ∈ (Finset.univ.erase i).erase j,
      thirdPartial F x i i l * thirdPartial F x j j l) = 0
  rw [hFiii_split, hFjjj_split]
  have hsplit_eq :
      ((r * μ i * (C i / S i) +
          (4 * s + 2 * q * (m i - 1)) * μ i * ((1 - 2 * S i ^ 2) / (S i * C i)) +
          (q * μ i * m j * (2 * S i * C i / (S i ^ 2 - S j ^ 2)) +
            ∑ l ∈ (Finset.univ.erase i).erase j,
              q * μ i * m l * (2 * S i * C i / (S i ^ 2 - S l ^ 2)))) *
        thirdPartial F x j j i - thirdPartial F x i i j * thirdPartial F x i i j) +
      ((thirdPartial F x i i j * (r * μ j * (C j / S j) +
          (4 * s + 2 * q * (m j - 1)) * μ j * ((1 - 2 * S j ^ 2) / (S j * C j)) +
          (q * μ j * m i * (2 * S j * C j / (S j ^ 2 - S i ^ 2)) +
            ∑ l ∈ (Finset.univ.erase i).erase j,
              q * μ j * m l * (2 * S j * C j / (S j ^ 2 - S l ^ 2)))) -
        thirdPartial F x j j i * thirdPartial F x j j i) +
      ∑ l ∈ (Finset.univ.erase i).erase j,
        thirdPartial F x i i l * thirdPartial F x j j l) =
      (((r * μ i * (C i / S i) +
          (4 * s + 2 * q * (m i - 1)) * μ i * ((1 - 2 * S i ^ 2) / (S i * C i)) +
          q * μ i * m j * (2 * S i * C i / (S i ^ 2 - S j ^ 2))) * thirdPartial F x j j i -
        thirdPartial F x i i j * thirdPartial F x i i j) +
      (thirdPartial F x i i j * (r * μ j * (C j / S j) +
          (4 * s + 2 * q * (m j - 1)) * μ j * ((1 - 2 * S j ^ 2) / (S j * C j)) +
          q * μ j * m i * (2 * S j * C j / (S j ^ 2 - S i ^ 2))) -
        thirdPartial F x j j i * thirdPartial F x j j i)) +
      ∑ l ∈ (Finset.univ.erase i).erase j,
        ((q * μ i * m l * (2 * S i * C i / (S i ^ 2 - S l ^ 2))) * thirdPartial F x j j i +
          thirdPartial F x i i j *
            (q * μ j * m l * (2 * S j * C j / (S j ^ 2 - S l ^ 2))) +
          thirdPartial F x i i l * thirdPartial F x j j l) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hsplit_eq, Finset.sum_congr rfl hl_const, hsum_m_erase, hpart_i, hpart_j, hr]
  rw [show S j ^ 2 - S i ^ 2 = -(S i ^ 2 - S j ^ 2) by ring]
  field_simp [hd_ij]
  ring

/-- **Commutativity for $BC_n(q,r,s;\underline{m})$** (`main.tex:1268-1274`): for any $n \ge 0$,
$q, r, s \in \mathbb{C}$, and $\underline{m}, \underline{\mu} \in (\mathbb{C}^\times)^n$ satisfying
$\mu_i^2 m_i = 1$ and $r = -8s - 2q(\sum_{i=1}^n m_i - 2)$, the trigonometric prepotential of
$BC_n(q,r,s;\underline{m})$ satisfies the commutativity equations $\widetilde{F}_i \widetilde{F}_j =
\widetilde{F}_j \widetilde{F}_i$ on `TrigAnalyticDomain`. -/
theorem satisfiesCommutativityOn_deformedBC {n : ℕ} {q r s : ℂ} {m μ : Fin n → ℂ}
    (hμm : ∀ i, μ i ^ 2 * m i = 1)
    (hr : r = -8 * s - 2 * q * ((∑ i : Fin n, m i) - 2)) :
    SatisfiesCommutativityOn
      (coordTrigPrepotential (deformedBCConfig μ) (deformedBCMultiplicity q r s m μ))
      (TrigAnalyticDomain (stdComplexBilin n) (deformedBCConfig μ)) := by
  let F := coordTrigPrepotential (deformedBCConfig μ) (deformedBCMultiplicity q r s m μ)
  refine (satisfiesCommutativityOn_iff _ _).mpr fun x hx ↦ ?_
  have hC3 : ContDiffAt ℂ 3 F x := contDiffAt_coordTrigPrepotential _ _ hx
  have hsym12 : ∀ a b k, thirdPartial F x a b k = thirdPartial F x b a k :=
    fun a b k ↦ thirdPartial_comm₁₂ hC3 a b k
  have hsym23 : ∀ a b k, thirdPartial F x a b k = thirdPartial F x a k b :=
    fun a b k ↦ thirdPartial_comm₂₃ hC3 a b k
  have h3_zero : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w → thirdPartial F x u v w = 0 :=
    fun u v w huv huw hvw ↦ thirdPartial_deformedBC_three_distinct q r s m μ hx huv huw hvw
  have hswap_ab : ∀ i j a b : Fin n,
      (∑ l : Fin n,
        (thirdPartial F x i b l * thirdPartial F x l j a -
          thirdPartial F x j b l * thirdPartial F x l i a)) =
      -(∑ l : Fin n,
        (thirdPartial F x i a l * thirdPartial F x l j b -
          thirdPartial F x j a l * thirdPartial F x l i b)) := fun i j a b ↦ by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hsym23 i b l, hsym12 i l b, hsym23 j b l, hsym12 j l b,
      hsym12 l j a, hsym23 j l a, hsym12 l i a, hsym23 i l a]
    ring
  rw [satisfiesCommutativityAt_iff]
  refine ⟨hC3, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · rw [hij]
  ext a b
  simp only [Matrix.mul_apply, thirdDerivMatrix_apply]
  suffices hdiff : (∑ l : Fin n,
      (thirdPartial F x i a l * thirdPartial F x l j b -
        thirdPartial F x j a l * thirdPartial F x l i b)) = 0 by
    have hrew : (∑ l : Fin n, thirdPartial F x i a l * thirdPartial F x j l b) -
        (∑ l : Fin n, thirdPartial F x j a l * thirdPartial F x i l b) =
        ∑ l : Fin n,
          (thirdPartial F x i a l * thirdPartial F x l j b -
            thirdPartial F x j a l * thirdPartial F x l i b) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hsym12 j l b, hsym12 i l b]
    exact sub_eq_zero.mp (hrew.trans hdiff)
  by_cases hab : a = b
  · rw [hab]
    have hself := hswap_ab i j b b
    linear_combination (1 / 2 : ℂ) * hself
  · by_cases hai : a = i
    · rw [hai]
      by_cases hbj : b = j
      · rw [hbj]; exact comm_entry_pair_deformedBC hμm hr hx hij
      · have hib : i ≠ b := fun h ↦ hab (hai.trans h)
        exact comm_entry_three_deformedBC hμm hx hij hib (Ne.symm hbj)
    · by_cases haj : a = j
      · rw [haj]
        by_cases hbi : b = i
        · rw [hbi]
          have hneg : (∑ l : Fin n,
              (thirdPartial F x i j l * thirdPartial F x l j i -
                thirdPartial F x j j l * thirdPartial F x l i i)) =
              -(∑ l : Fin n,
                (thirdPartial F x j j l * thirdPartial F x l i i -
                  thirdPartial F x i j l * thirdPartial F x l j i)) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hneg, comm_entry_pair_deformedBC hμm hr hx (Ne.symm hij), neg_zero]
        · have hjb : j ≠ b := fun h ↦ hab (haj.trans h)
          have hneg : (∑ l : Fin n,
              (thirdPartial F x i j l * thirdPartial F x l j b -
                thirdPartial F x j j l * thirdPartial F x l i b)) =
              -(∑ l : Fin n,
                (thirdPartial F x j j l * thirdPartial F x l i b -
                  thirdPartial F x i j l * thirdPartial F x l j b)) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hneg, comm_entry_three_deformedBC hμm hx (Ne.symm hij) hjb (Ne.symm hbi), neg_zero]
      · by_cases hbi : b = i
        · rw [hbi, hswap_ab i j i a]
          have hneg : (∑ l : Fin n,
              (thirdPartial F x i i l * thirdPartial F x l j a -
                thirdPartial F x j i l * thirdPartial F x l i a)) = 0 :=
            comm_entry_three_deformedBC hμm hx hij (Ne.symm hai) (Ne.symm haj)
          rw [hneg, neg_zero]
        · by_cases hbj : b = j
          · rw [hbj, hswap_ab i j j a]
            have hneg : (∑ l : Fin n,
                (thirdPartial F x i j l * thirdPartial F x l j a -
                  thirdPartial F x j j l * thirdPartial F x l i a)) =
                -(∑ l : Fin n,
                  (thirdPartial F x j j l * thirdPartial F x l i a -
                    thirdPartial F x i j l * thirdPartial F x l j a)) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hneg, comm_entry_three_deformedBC hμm hx (Ne.symm hij) (Ne.symm haj) (Ne.symm hai),
              neg_zero, neg_zero]
          · refine Finset.sum_eq_zero fun l _ ↦ ?_
            by_cases hli : l = i
            · rw [hli, h3_zero i j b hij (Ne.symm hbi) (Ne.symm hbj),
                h3_zero j a i (Ne.symm haj) (Ne.symm hij) hai]; ring
            · by_cases hla : l = a
              · rw [hla, h3_zero a j b haj hab (Ne.symm hbj),
                  h3_zero a i b hai hab (Ne.symm hbi)]; ring
              · by_cases hlj : l = j
                · rw [hlj, h3_zero i a j (Ne.symm hai) hij haj,
                    h3_zero j i b (Ne.symm hij) (Ne.symm hbj) (Ne.symm hbi)]; ring
                · rw [h3_zero i a l (Ne.symm hai) (Ne.symm hli) (Ne.symm hla),
                    h3_zero j a l (Ne.symm haj) (Ne.symm hlj) (Ne.symm hla)]; ring

end CommutativityProof

/-! ### Universal Identity Field Sum `\eqref{new identity for e}` for $BC_n(q,r,s;\underline{m})$ -/

section UniversalIdentityBC

/-- Expansion of sums weighted by `deformedBCBarMultiplicity r m μ`
(`\bar{c}_\alpha = c_\alpha|_{q=s=0}`): only the short roots $\mu_i e_i$ contribute, with weight
$r m_i$. -/
theorem sum_deformedBCBarMultiplicity_mul {n : ℕ} (r : ℂ) (m μ : Fin n → ℂ)
    (g : (Fin n → ℂ) → ℂ) :
    ∑ α ∈ deformedBCConfig μ, deformedBCBarMultiplicity r m μ α * g α =
      ∑ i : Fin n, r * m i * g (bcShortVec μ i) := by
  dsimp [deformedBCBarMultiplicity]
  rw [sum_deformedBCConfig_mul]
  simp

/-- **Identity `\eqref{new identity for e}` for $BC_n(q,r,s;\underline{m})$** (`main.tex:2668-2672,
2685`): under $\mu_i^2 m_i = 1$, $q \neq 0$, and $r = -8s - 2q(\sum_{i=1}^n m_i - 2)$, for all
$x \in \mathrm{TrigAnalyticDomain}$ and all $u, v \in \mathbb{C}^n$,
$$\sum_{\alpha,\beta \in BC_n} \bar{c}_\alpha c_\beta (\alpha,\beta)(\beta,u)(\beta,v)
  \sin(2(\alpha,x))\cot(\beta,x)
  = (-4q)\!\left(\frac{r(2s-q)}{q} + \sum_{\alpha \in BC_n} \bar{c}_\alpha \sin^2(\alpha,x)\right)
    (u,v).$$ -/
theorem deformedBC_universal_identity_sum {n : ℕ} {q r s : ℂ} {m μ : Fin n → ℂ}
    (hμm : ∀ i, μ i ^ 2 * m i = 1) (hq : q ≠ 0)
    (hr : r = -8 * s - 2 * q * ((∑ i : Fin n, m i) - 2))
    {x : Fin n → ℂ} (hx : x ∈ TrigAnalyticDomain (stdComplexBilin n) (deformedBCConfig μ))
    (u v : Fin n → ℂ) :
    (∑ α ∈ deformedBCConfig μ, ∑ β ∈ deformedBCConfig μ,
      deformedBCBarMultiplicity r m μ α * deformedBCMultiplicity q r s m μ β *
        stdComplexBilin n α β * stdComplexBilin n β u * stdComplexBilin n β v *
        Complex.sin (2 * stdComplexBilin n α x) * Complex.cot (stdComplexBilin n β x)) =
      (-4 * q * (r * (2 * s - q) / q +
        ∑ α ∈ deformedBCConfig μ,
          deformedBCBarMultiplicity r m μ α * Complex.sin (stdComplexBilin n α x) ^ 2)) *
        stdComplexBilin n u v := by
  let F := coordTrigPrepotential (deformedBCConfig μ) (deformedBCMultiplicity q r s m μ)
  have hx_reg := trigAnalyticDomain_subset_trigRegDomain _ _ hx
  obtain ⟨hsin, hcos, hpair_reg⟩ := reg_conditions_of_mem_trigRegDomain_deformedBC hx_reg
  have hC3 : ContDiffAt ℂ 3 F x := contDiffAt_coordTrigPrepotential _ _ hx
  have hsym12 : ∀ a b k, thirdPartial F x a b k = thirdPartial F x b a k :=
    fun a b k ↦ thirdPartial_comm₁₂ hC3 a b k
  have hsym23 : ∀ a b k, thirdPartial F x a b k = thirdPartial F x a k b :=
    fun a b k ↦ thirdPartial_comm₂₃ hC3 a b k
  -- Suffices to verify on basis pairs `(stdBasisVec a, stdBasisVec b)` and sum over `(a, b)`:
  let H_rhs : ℂ := -4 * r * (2 * s - q) -
    4 * q * ∑ i : Fin n, r * m i * Complex.sin (μ i * x i) ^ 2
  have hH_eq : -4 * q * (r * (2 * s - q) / q +
      ∑ α ∈ deformedBCConfig μ,
        deformedBCBarMultiplicity r m μ α * Complex.sin (stdComplexBilin n α x) ^ 2) = H_rhs := by
    rw [sum_deformedBCBarMultiplicity_mul]
    have hsum_eq : (∑ i : Fin n, r * m i * Complex.sin (stdComplexBilin n (bcShortVec μ i) x) ^ 2) =
        ∑ i : Fin n, r * m i * Complex.sin (μ i * x i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [stdComplexBilin_bcShort]
    rw [hsum_eq]
    dsimp only [H_rhs]
    field_simp [hq]
    ring
  rw [hH_eq]
  have hbasis_entry : ∀ a b : Fin n,
      (∑ i : Fin n, r * m i * μ i * Complex.sin (2 * (μ i * x i)) * thirdPartial F x a b i) =
        if a = b then H_rhs else 0 := by
    intro a b
    let S : Fin n → ℂ := fun k ↦ Complex.sin (μ k * x k)
    let C : Fin n → ℂ := fun k ↦ Complex.cos (μ k * x k)
    have hSC : ∀ k : Fin n, C k ^ 2 = 1 - S k ^ 2 := fun k ↦ by
      dsimp only [S, C]; linear_combination Complex.sin_sq_add_cos_sq (μ k * x k)
    have hsin2 : ∀ k : Fin n, Complex.sin (2 * (μ k * x k)) = 2 * S k * C k :=
      fun k ↦ Complex.sin_two_mul (μ k * x k)
    simp_rw [hsin2]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        thirdPartial_deformedBC_diag q r s hμm hx a]
      -- Simplify the `i = a` term:
      have hs_a : S a ≠ 0 := hsin a
      have hc_a : C a ≠ 0 := hcos a
      have hi_a : r * m a * μ a * (2 * S a * C a) *
          (r * μ a * (C a / S a) +
            (4 * s + 2 * q * (m a - 1)) * μ a * ((1 - 2 * S a ^ 2) / (S a * C a)) +
            ∑ l ∈ Finset.univ.erase a,
              q * μ a * m l * (2 * S a * C a / (S a ^ 2 - S l ^ 2))) =
          2 * r ^ 2 * (1 - S a ^ 2) +
            2 * r * (4 * s + 2 * q * (m a - 1)) * (1 - 2 * S a ^ 2) +
            ∑ l ∈ Finset.univ.erase a,
              4 * r * q * m l * S a ^ 2 * (1 - S a ^ 2) / (S a ^ 2 - S l ^ 2) := by
        rw [mul_add, mul_add, Finset.mul_sum]
        have hp1 : r * m a * μ a * (2 * S a * C a) * (r * μ a * (C a / S a)) =
            2 * r ^ 2 * (1 - S a ^ 2) := by
          trans 2 * r ^ 2 * C a ^ 2 * (μ a ^ 2 * m a)
          · field_simp [hs_a]
          · rw [hμm a, hSC a]; ring
        have hp2 : r * m a * μ a * (2 * S a * C a) *
            ((4 * s + 2 * q * (m a - 1)) * μ a * ((1 - 2 * S a ^ 2) / (S a * C a))) =
            2 * r * (4 * s + 2 * q * (m a - 1)) * (1 - 2 * S a ^ 2) := by
          trans 2 * r * (4 * s + 2 * q * (m a - 1)) * (1 - 2 * S a ^ 2) * (μ a ^ 2 * m a)
          · field_simp [hs_a, hc_a]
          · rw [hμm a]; ring
        have hp3 : (∑ l ∈ Finset.univ.erase a,
            r * m a * μ a * (2 * S a * C a) *
              (q * μ a * m l * (2 * S a * C a / (S a ^ 2 - S l ^ 2)))) =
            ∑ l ∈ Finset.univ.erase a,
              4 * r * q * m l * S a ^ 2 * (1 - S a ^ 2) / (S a ^ 2 - S l ^ 2) :=
          Finset.sum_congr rfl fun l hl ↦ by
            have hal : a ≠ l := (Finset.mem_erase.mp hl).1.symm
            have hd_al : S a ^ 2 - S l ^ 2 ≠ 0 := (hpair_reg a l hal).2.2
            trans (4 * r * q * m l * S a ^ 2 * C a ^ 2 * (μ a ^ 2 * m a)) / (S a ^ 2 - S l ^ 2)
            · field_simp [hd_al]; ring
            · rw [hμm a, hSC a]; ring
        rw [hp1, hp2, hp3]
      have hi_rest : (∑ i ∈ Finset.univ.erase a,
          r * m i * μ i * (2 * S i * C i) * thirdPartial F x a a i) =
          ∑ l ∈ Finset.univ.erase a,
            (-4 * r * q * m l * S l ^ 2 * (1 - S l ^ 2) / (S a ^ 2 - S l ^ 2)) :=
        Finset.sum_congr rfl fun l hl ↦ by
          have hal : a ≠ l := (Finset.mem_erase.mp hl).1.symm
          have hd_al : S a ^ 2 - S l ^ 2 ≠ 0 := (hpair_reg a l hal).2.2
          rw [thirdPartial_deformedBC_two_eq q r s hμm hx hal]
          change r * m l * μ l * (2 * S l * C l) *
              (-2 * q * m l * μ l * S l * C l / (S a ^ 2 - S l ^ 2)) =
            -4 * r * q * m l * S l ^ 2 * (1 - S l ^ 2) / (S a ^ 2 - S l ^ 2)
          trans (-4 * r * q * m l * S l ^ 2 * C l ^ 2 * (μ l ^ 2 * m l)) / (S a ^ 2 - S l ^ 2)
          · field_simp [hd_al]; ring
          · rw [hμm l, hSC l]; ring
      have hpair_comb : ∀ l ∈ Finset.univ.erase a,
          4 * r * q * m l * S a ^ 2 * (1 - S a ^ 2) / (S a ^ 2 - S l ^ 2) +
            (-4 * r * q * m l * S l ^ 2 * (1 - S l ^ 2) / (S a ^ 2 - S l ^ 2)) =
          4 * r * q * m l * (1 - S a ^ 2 - S l ^ 2) := fun l hl ↦ by
        have hal : a ≠ l := (Finset.mem_erase.mp hl).1.symm
        have hd_al : S a ^ 2 - S l ^ 2 ≠ 0 := (hpair_reg a l hal).2.2
        field_simp [hd_al]; ring
      change r * m a * μ a * (2 * S a * C a) *
          (r * μ a * (C a / S a) +
            (4 * s + 2 * q * (m a - 1)) * μ a * ((1 - 2 * S a ^ 2) / (S a * C a)) +
            ∑ l ∈ Finset.univ.erase a,
              q * μ a * m l * (2 * S a * C a / (S a ^ 2 - S l ^ 2))) +
        (∑ i ∈ Finset.univ.erase a,
          r * m i * μ i * (2 * S i * C i) * thirdPartial F x a a i) = H_rhs
      rw [hi_a, hi_rest, add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl hpair_comb]
      have hsum_split : (∑ l ∈ Finset.univ.erase a, 4 * r * q * m l * (1 - S a ^ 2 - S l ^ 2)) =
          4 * r * q * (1 - S a ^ 2) * ((∑ l : Fin n, m l) - m a) -
            4 * q * ((∑ l : Fin n, r * m l * S l ^ 2) - r * m a * S a ^ 2) := by
        have hm_tot : ∑ l : Fin n, m l = m a + ∑ l ∈ Finset.univ.erase a, m l :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
        have hs_tot : ∑ l : Fin n, r * m l * S l ^ 2 =
            r * m a * S a ^ 2 + ∑ l ∈ Finset.univ.erase a, r * m l * S l ^ 2 :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
        have heq_l : ∀ l : Fin n, 4 * r * q * m l * (1 - S a ^ 2 - S l ^ 2) =
            4 * r * q * (1 - S a ^ 2) * m l + (-4 * q) * (r * m l * S l ^ 2) := fun _ ↦ by ring
        simp_rw [heq_l, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hm_tot, hs_tot]
        ring
      rw [hsum_split]
      dsimp only [H_rhs, S]
      rw [hr]
      ring
    · -- Off-diagonal `a ≠ b`:
      have hite_ab : (if a = b then H_rhs else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (hab h)
      rw [hite_ab, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
      have hrest0 : (∑ i ∈ (Finset.univ.erase a).erase b,
          r * m i * μ i * (2 * S i * C i) * thirdPartial F x a b i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          rw [thirdPartial_deformedBC_three_distinct q r s m μ hx hab hia.symm hib.symm, mul_zero]
      rw [hrest0, add_zero, hsym23 a b a, thirdPartial_deformedBC_two_eq q r s hμm hx hab,
        hsym12 a b b, hsym23 b a b, thirdPartial_deformedBC_two_eq q r s hμm hx (Ne.symm hab)]
      dsimp only [S, C] at *
      have hd_ab : Complex.sin (μ a * x a) ^ 2 - Complex.sin (μ b * x b) ^ 2 ≠ 0 :=
        (hpair_reg a b hab).2.2
      rw [show Complex.sin (μ b * x b) ^ 2 - Complex.sin (μ a * x a) ^ 2 =
          -(Complex.sin (μ a * x a) ^ 2 - Complex.sin (μ b * x b) ^ 2) by ring]
      field_simp [hd_ab]
      ring
  -- Assemble the bilinear form in `(u, v)` from `hbasis_entry`:
  have hlhs : (∑ α ∈ deformedBCConfig μ, ∑ β ∈ deformedBCConfig μ,
      deformedBCBarMultiplicity r m μ α * deformedBCMultiplicity q r s m μ β *
        stdComplexBilin n α β * stdComplexBilin n β u * stdComplexBilin n β v *
        Complex.sin (2 * stdComplexBilin n α x) * Complex.cot (stdComplexBilin n β x)) =
      ∑ a : Fin n, ∑ b : Fin n, u a * v b *
        (∑ i : Fin n, r * m i * μ i * Complex.sin (2 * (μ i * x i)) * thirdPartial F x a b i) := by
    have hα_rew : (∑ α ∈ deformedBCConfig μ, ∑ β ∈ deformedBCConfig μ,
        deformedBCBarMultiplicity r m μ α * deformedBCMultiplicity q r s m μ β *
          stdComplexBilin n α β * stdComplexBilin n β u * stdComplexBilin n β v *
          Complex.sin (2 * stdComplexBilin n α x) * Complex.cot (stdComplexBilin n β x)) =
        ∑ α ∈ deformedBCConfig μ, deformedBCBarMultiplicity r m μ α *
          (Complex.sin (2 * stdComplexBilin n α x) *
            ∑ β ∈ deformedBCConfig μ,
              deformedBCMultiplicity q r s m μ β * stdComplexBilin n α β *
                stdComplexBilin n β u * stdComplexBilin n β v *
                Complex.cot (stdComplexBilin n β x)) := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hα_rew, sum_deformedBCBarMultiplicity_mul]
    have hi_eval : ∀ i : Fin n,
        r * m i * (Complex.sin (2 * stdComplexBilin n (bcShortVec μ i) x) *
          ∑ β ∈ deformedBCConfig μ,
            deformedBCMultiplicity q r s m μ β * stdComplexBilin n (bcShortVec μ i) β *
              stdComplexBilin n β u * stdComplexBilin n β v *
              Complex.cot (stdComplexBilin n β x)) =
        ∑ a : Fin n, ∑ b : Fin n, u a * v b *
          (r * m i * μ i * Complex.sin (2 * (μ i * x i)) * thirdPartial F x a b i) := by
      intro i
      rw [stdComplexBilin_bcShort]
      have hβ_bilin : ∀ β : Fin n → ℂ,
          deformedBCMultiplicity q r s m μ β * stdComplexBilin n (bcShortVec μ i) β *
            stdComplexBilin n β u * stdComplexBilin n β v *
            Complex.cot (stdComplexBilin n β x) =
          ∑ a : Fin n, ∑ b : Fin n, u a * v b *
            (μ i * (deformedBCMultiplicity q r s m μ β * β a * β b * β i *
              Complex.cot (∑ l : Fin n, β l * x l))) := fun β ↦ by
        have hshort : stdComplexBilin n (bcShortVec μ i) β = μ i * β i :=
          stdComplexBilin_bcShort μ i β
        have hu_sum : stdComplexBilin n β u = ∑ a : Fin n, β a * u a := by
          simp [stdComplexBilin_apply]
        have hv_sum : stdComplexBilin n β v = ∑ b : Fin n, β b * v b := by
          simp [stdComplexBilin_apply]
        have hx_sum : stdComplexBilin n β x = ∑ l : Fin n, β l * x l := by
          simp [stdComplexBilin_apply]
        rw [hshort, hu_sum, hv_sum, hx_sum]
        have hprod : deformedBCMultiplicity q r s m μ β * (μ i * β i) *
            (∑ a : Fin n, β a * u a) * (∑ b : Fin n, β b * v b) *
            Complex.cot (∑ l : Fin n, β l * x l) =
            (∑ a : Fin n, β a * u a) *
              ((∑ b : Fin n, β b * v b) *
                (μ i * (deformedBCMultiplicity q r s m μ β * β i *
                  Complex.cot (∑ l : Fin n, β l * x l)))) := by ring
        rw [hprod, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [hβ_bilin]; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [F]; rw [thirdPartial_coordTrigPrepotential _ _ hx]
      simp only [stdComplexBilin_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hi_eval]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hlhs]
  simp only [hbasis_entry, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.sum_mul, stdComplexBilin_apply]
  ring

end UniversalIdentityBC
end
end Papers.arxiv_2210_03111
