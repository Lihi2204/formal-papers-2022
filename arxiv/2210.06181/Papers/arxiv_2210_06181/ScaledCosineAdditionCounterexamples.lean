module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar and Elhoucien Elqorachi,
   "Five trigonometric addition laws on semigroups", arXiv:2210.06181 (v1),
   https://arxiv.org/abs/2210.06181. Original paper copyright (c) 2022 Youssef Aserrar and
   Elhoucien Elqorachi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2210_06181.Defs
import Papers.arxiv_2210_06181.CosineSineDifference
import Papers.arxiv_2210_06181.ScaledCosineAddition

/-!
# Counterexamples for the Scaled Cosine-Addition Law (`arXiv:2210.06181v1`)

Compiling counterexamples on `Multiplicative ℤ` and `Semigroup.TruncAddThree` witnessing the
three statement discrepancies in Section 7 of `arXiv:2210.06181v1`.

## Main declarations

- `multiplicative_int_isScaledCosineAddInv_case5_coeff`: Case (5) coefficient counterexample on
  `Multiplicative ℤ`.
- `multiplicative_int_isScaledCosineAddInv_case6_sign`: Case (6) sign counterexample on
  `Multiplicative ℤ`.
- `truncAddThree_isScaledCosineAddInv_not_nonzero_additive`: Case (7) `A ≠ 0` counterexample on
  `Semigroup.TruncAddThree`.
- `truncAddThree_isScaledCosineAddInv_case6_not_nonzero_additive`: Case (6) `A ≠ 0` counterexample
  on `Semigroup.TruncAddThree`.
- `isScaledCosineAddInv_const_neg_one_linear`: Non-degenerate witness on `Multiplicative ℤ` with
  `σ = MulEquiv.refl`, `α = 1`, `f ≡ -1`, and `g (ofAdd n) = 1 + n`.

## Source correspondence

Corresponds to Section 7 statement-discrepancy analysis of
`Levi_Civita_with_involutive.tex` (`arXiv:2210.06181v1`).

All declarations in this module live in `namespace Papers.arxiv_2210_06181`.

## Formalization notes

Witnesses the Case (5) coefficient (`-α / (2 * c₁)`), Case (6) sign (`f = -α * χ`), and Cases
(6)–(7) nonzero-additive (`A ≠ 0 ∨ ρ ≠ 0`) discrepancies in Section 7.
-/

@[expose] public section

namespace Papers.arxiv_2210_06181

open Semigroup MulHom

section Counterexamples

private lemma not_scaledCosineAddInv_cases_one_to_four_or_eight {S : Type*} [Semigroup S]
    {σ : S ≃* S} (hσ : σ = MulEquiv.refl S) (α : ℂ) {f g : S → ℂ} {z₀ : S}
    (hz_sq : z₀ ∈ sqSet (Set.univ : Set S)) (hfz : f z₀ ≠ 0)
    (hli : ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0)
    (hbad : (f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ g = 0) ∨
      (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∧ f = 0) ∨
      (∃ (χ : S →ₙ* ℂ) (β : ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧ β ≠ 0 ∧
        β ≠ 1 / 2 ∧ (∀ x, f x = α * β / (1 - 2 * β) * χ x) ∧ (∀ x, g x = β * χ x)) ∨
      (∃ χ : S →ₙ* ℂ, (χ : S → ℂ) ≠ 0 ∧ ¬IsEvenUnder σ (χ : S → ℂ) ∧
        (((∀ x, f x = -α * χ x) ∧ (∀ x, g x = χ (σ x))) ∨
         ((∀ x, f x = -α * χ (σ x)) ∧ (∀ x, g x = χ x))))) :
    False := by
  subst hσ
  rcases hbad with ⟨hf0, _⟩ | ⟨_, hsq, _⟩ | ⟨_, _, hf0⟩ |
      ⟨χ, β, _, _, _, hβh, hfeq, hgeq⟩ | ⟨χ, _, hχne, _⟩
  · exact hfz (by simp [hf0])
  · exact hfz (hsq _ hz_sq)
  · exact hfz (by simp [hf0])
  · have h12β : 1 - 2 * β ≠ 0 := sub_ne_zero.mpr fun h ↦ hβh (by linear_combination -h / 2)
    have h0 := hli (1 - 2 * β) (-α) (funext fun x ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hfeq x, hgeq x]
      field_simp [h12β]; ring)
    exact h12β h0.1
  · exact hχne ((isEvenUnder_iff _ (χ : S → ℂ)).mpr fun _ ↦ rfl)

private lemma not_scaledCosineAddInv_literal_disjunction {S : Type*} [Semigroup S]
    {σ : S ≃* S} (hσ : σ = MulEquiv.refl S) (α : ℂ) {f g : S → ℂ} {z₀ : S}
    (hz_sq : z₀ ∈ sqSet (Set.univ : Set S)) (hfz : f z₀ ≠ 0)
    (hli : ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0)
    {P5 P6 P7 : Prop} (h5 : ¬P5) (h6 : ¬P6) (h7 : ¬P7) :
    ¬((f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ g = 0) ∨
      (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∧ f = 0) ∨
      (∃ (χ : S →ₙ* ℂ) (β : ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧ β ≠ 0 ∧
        β ≠ 1 / 2 ∧ (∀ x, f x = α * β / (1 - 2 * β) * χ x) ∧ (∀ x, g x = β * χ x)) ∨
      P5 ∨ P6 ∨ P7 ∨
      (∃ χ : S →ₙ* ℂ, (χ : S → ℂ) ≠ 0 ∧ ¬IsEvenUnder σ (χ : S → ℂ) ∧
        (((∀ x, f x = -α * χ x) ∧ (∀ x, g x = χ (σ x))) ∨
         ((∀ x, f x = -α * χ (σ x)) ∧ (∀ x, g x = χ x))))) := by
  rintro (c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8)
  · exact not_scaledCosineAddInv_cases_one_to_four_or_eight hσ α hz_sq hfz hli (Or.inl c1)
  · exact not_scaledCosineAddInv_cases_one_to_four_or_eight hσ α hz_sq hfz hli (Or.inr (Or.inl c2))
  · exact not_scaledCosineAddInv_cases_one_to_four_or_eight hσ α hz_sq hfz hli
      (Or.inr (Or.inr (Or.inl c3)))
  · exact not_scaledCosineAddInv_cases_one_to_four_or_eight hσ α hz_sq hfz hli
      (Or.inr (Or.inr (Or.inr (Or.inl c4))))
  · exact h5 c5
  · exact h6 c6
  · exact h7 c7
  · exact not_scaledCosineAddInv_cases_one_to_four_or_eight hσ α hz_sq hfz hli
      (Or.inr (Or.inr (Or.inr (Or.inr c8))))

private lemma chars_pair_eq_of_linComb_eq {S : Type*} [Semigroup S]
    {χ₁ χ₂ ψ₁ ψ₂ : S →ₙ* ℂ} {a₁ a₂ b₁ b₂ : ℂ}
    (hχ₁ : (χ₁ : S → ℂ) ≠ 0) (hχ₂ : (χ₂ : S → ℂ) ≠ 0) (hneχ : χ₁ ≠ χ₂)
    (hψ₁ : (ψ₁ : S → ℂ) ≠ 0) (hψ₂ : (ψ₂ : S → ℂ) ≠ 0) (hneψ : ψ₁ ≠ ψ₂)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (heq : ∀ x, a₁ * χ₁ x + a₂ * χ₂ x = b₁ * ψ₁ x + b₂ * ψ₂ x) :
    (χ₁ = ψ₁ ∧ χ₂ = ψ₂ ∧ a₁ = b₁ ∧ a₂ = b₂) ∨
    (χ₁ = ψ₂ ∧ χ₂ = ψ₁ ∧ a₁ = b₂ ∧ a₂ = b₁) := by
  classical
  let u₁ : {ξ : S →ₙ* ℂ // (ξ : S → ℂ) ≠ 0} := ⟨χ₁, hχ₁⟩
  let u₂ : {ξ : S →ₙ* ℂ // (ξ : S → ℂ) ≠ 0} := ⟨χ₂, hχ₂⟩
  let v₁ : {ξ : S →ₙ* ℂ // (ξ : S → ℂ) ≠ 0} := ⟨ψ₁, hψ₁⟩
  let v₂ : {ξ : S →ₙ* ℂ // (ξ : S → ℂ) ≠ 0} := ⟨ψ₂, hψ₂⟩
  let U : Finset {ξ : S →ₙ* ℂ // (ξ : S → ℂ) ≠ 0} := {u₁, u₂, v₁, v₂}
  let c : {ξ : S →ₙ* ℂ // (ξ : S → ℂ) ≠ 0} → ℂ := fun w ↦
    (if w = u₁ then a₁ else 0) + (if w = u₂ then a₂ else 0) -
      (if w = v₁ then b₁ else 0) - (if w = v₂ then b₂ else 0)
  have hsingle : ∀ z ∈ U,
      ∑ w ∈ U, (if w = z then (1 : ℂ) else 0) • (w.1 : S → ℂ) = (z.1 : S → ℂ) := by
    intro z hz
    rw [Finset.sum_eq_single z]
    · simp
    · intro _ _ hnez; simp [hnez]
    · intro hnot; exact absurd hz hnot
  have hsum : ∑ w ∈ U, c w • (w.1 : S → ℂ) = 0 := by
    have hsplit : ∑ w ∈ U, c w • (w.1 : S → ℂ) =
        a₁ • (∑ w ∈ U, (if w = u₁ then (1 : ℂ) else 0) • (w.1 : S → ℂ)) +
          a₂ • (∑ w ∈ U, (if w = u₂ then (1 : ℂ) else 0) • (w.1 : S → ℂ)) -
          b₁ • (∑ w ∈ U, (if w = v₁ then (1 : ℂ) else 0) • (w.1 : S → ℂ)) -
          b₂ • (∑ w ∈ U, (if w = v₂ then (1 : ℂ) else 0) • (w.1 : S → ℂ)) := by
      simp only [c, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.smul_sum]
      refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
        refine Finset.sum_congr rfl fun w _ ↦ ?_ <;> split_ifs <;> simp
    rw [hsplit, hsingle u₁ (by simp [U]), hsingle u₂ (by simp [U]),
      hsingle v₁ (by simp [U]), hsingle v₂ (by simp [U])]
    ext x
    simp only [u₁, u₂, v₁, v₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    linear_combination heq x
  have hli := MulHom.linearIndependent_of_ne_zero (S := S) (R := ℂ)
    (ι := {ξ : S →ₙ* ℂ // (ξ : S → ℂ) ≠ 0}) Subtype.coe_injective fun u ↦ u.2
  have hc1 : c u₁ = 0 := linearIndependent_iff'.mp hli U c hsum u₁ (by simp [U])
  have hc2 : c u₂ = 0 := linearIndependent_iff'.mp hli U c hsum u₂ (by simp [U])
  have hu12 : u₁ ≠ u₂ := fun h ↦ hneχ (congrArg Subtype.val h)
  have hv12 : v₁ ≠ v₂ := fun h ↦ hneψ (congrArg Subtype.val h)
  by_cases h11 : u₁ = v₁
  · have hu1v2 : u₁ ≠ v₂ := h11 ▸ hv12
    have hu2v1 : u₂ ≠ v₁ := h11 ▸ hu12.symm
    by_cases h22 : u₂ = v₂
    · simp only [c, ↓reduceIte, h11, h22, hv12, hv12.symm] at hc1 hc2
      exact Or.inl ⟨congrArg Subtype.val h11, congrArg Subtype.val h22,
        by linear_combination hc1, by linear_combination hc2⟩
    · simp only [c, ↓reduceIte, hu12.symm, hu2v1, h22] at hc2
      exact absurd (by linear_combination hc2 : a₂ = 0) ha₂
  · by_cases h12 : u₁ = v₂
    · have hu2v2 : u₂ ≠ v₂ := h12 ▸ hu12.symm
      by_cases h21 : u₂ = v₁
      · simp only [c, ↓reduceIte, h12, h21, hv12, hv12.symm] at hc1 hc2
        exact Or.inr ⟨congrArg Subtype.val h12, congrArg Subtype.val h21,
          by linear_combination hc1, by linear_combination hc2⟩
      · simp only [c, ↓reduceIte, hu12.symm, h21, hu2v2] at hc2
        exact absurd (by linear_combination hc2 : a₂ = 0) ha₂
    · simp only [c, ↓reduceIte, hu12, h11, h12] at hc1
      exact absurd (by linear_combination hc1 : a₁ = 0) ha₁

private lemma mult_int_char_zero {χ : Multiplicative ℤ →ₙ* ℂ}
    (hχ : (χ : Multiplicative ℤ → ℂ) ≠ 0) : χ (Multiplicative.ofAdd 0) = 1 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Multiplicative ℤ, χ x₀ ≠ 0 := by by_contra! h0; exact hχ (funext h0)
  have hmul : χ x₀ * χ (Multiplicative.ofAdd 0) = χ x₀ * 1 := by
    rw [← map_mul]; change χ (x₀ * 1) = χ x₀ * 1; rw [mul_one, mul_one]
  exact mul_left_cancel₀ hx₀ hmul

private lemma truncAddThree_char_eq_one_or_indicatorChar {χ : TruncAddThree →ₙ* ℂ}
    (hχ : (χ : TruncAddThree → ℂ) ≠ 0) :
    (∀ x, χ x = 1) ∨ χ = TruncAddThree.indicatorChar := by
  have hzero : χ TruncAddThree.zero = 1 := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : TruncAddThree, χ x₀ ≠ 0 := by
      by_contra! h0; exact hχ (funext h0)
    exact mul_left_cancel₀ hx₀ (by rw [← map_mul, TruncAddThree.mul_zero, mul_one])
  have htwo : χ TruncAddThree.two = 0 ∨ χ TruncAddThree.two = 1 := by
    have h2 : χ TruncAddThree.two * χ TruncAddThree.two = χ TruncAddThree.two := by
      rw [← map_mul, TruncAddThree.two_mul_two]
    exact (mul_eq_zero.mp (by
      linear_combination h2 : χ TruncAddThree.two * (χ TruncAddThree.two - 1) = 0)).imp
      id sub_eq_zero.mp
  rcases htwo with h20 | h21
  · have h10 : χ TruncAddThree.one = 0 := by
      have hsq : χ TruncAddThree.one * χ TruncAddThree.one = 0 := by
        rw [← map_mul, TruncAddThree.one_mul_one, h20]
      exact mul_self_eq_zero.mp hsq
    refine Or.inr (MulHom.ext fun x ↦ ?_)
    rcases TruncAddThree.eq_zero_or_one_or_two x with rfl | rfl | rfl
    · rw [hzero, TruncAddThree.indicatorChar_zero]
    · rw [h10, TruncAddThree.indicatorChar_one]
    · rw [h20, TruncAddThree.indicatorChar_two]
  · have h11 : χ TruncAddThree.one = 1 := by
      have h12 : χ TruncAddThree.one * χ TruncAddThree.two = χ TruncAddThree.two := by
        rw [← map_mul, TruncAddThree.one_mul_two]
      rw [h21, mul_one] at h12; exact h12
    refine Or.inl fun x ↦ ?_
    rcases TruncAddThree.eq_zero_or_one_or_two x with rfl | rfl | rfl
    · exact hzero
    · exact h11
    · exact h21

private lemma truncAddThree_not_case5_of_two_eq_zero {g : TruncAddThree → ℂ}
    (hg2 : g TruncAddThree.two = 0)
    {χ₁ χ₂ : TruncAddThree →ₙ* ℂ} {c₁ : ℂ}
    (h₁ : (χ₁ : TruncAddThree → ℂ) ≠ 0) (h₂ : (χ₂ : TruncAddThree → ℂ) ≠ 0) (hne : χ₁ ≠ χ₂)
    (hc₁m1 : c₁ ≠ -1) (hc₁1 : c₁ ≠ 1)
    (hg : ∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2)) : False := by
  have h1c := truncAddThree_char_eq_one_or_indicatorChar h₁
  have h2c := truncAddThree_char_eq_one_or_indicatorChar h₂
  rcases h1c with h1_one | rfl <;> rcases h2c with h2_one | rfl
  · exact hne (MulHom.ext fun x ↦ (h1_one x).trans (h2_one x).symm)
  · have h0 := hg TruncAddThree.two
    rw [hg2, h1_one TruncAddThree.two, TruncAddThree.indicatorChar_two] at h0
    exact hc₁m1 (by linear_combination -2 * h0)
  · have h0 := hg TruncAddThree.two
    rw [hg2, TruncAddThree.indicatorChar_two, h2_one TruncAddThree.two] at h0
    exact hc₁1 (by linear_combination 2 * h0)
  · exact hne rfl

/-- Counterexample 1 (Case `(5)` coefficient discrepancy): on `Multiplicative ℤ` with
`σ = MulEquiv.refl`, `α = 1`, `c₁ = 2`, `χ₁ = 1`, and `χ₂ (ofAdd n) = 2 ^ n`, the true Case `(5)`
pair `(f, g)` satisfies `IsScaledCosineAddInv σ α f g`, yet fails all 8 literal cases of
`\label{Appli1}` (with the paper's coefficient `-α * (c₁ ^ 2 + 2) / (4 * c₁)` in Case `(5)`). -/
theorem multiplicative_int_isScaledCosineAddInv_case5_coeff :
    let σ : Multiplicative ℤ ≃* Multiplicative ℤ := MulEquiv.refl (Multiplicative ℤ)
    let α : ℂ := 1
    let χ₁ : Multiplicative ℤ →ₙ* ℂ :=
      { toFun := fun _ ↦ 1
        map_mul' := fun _ _ ↦ (one_mul 1).symm }
    let χ₂ : Multiplicative ℤ →ₙ* ℂ :=
      { toFun := fun x ↦ (2 : ℂ) ^ Multiplicative.toAdd x
        map_mul' := fun x y ↦ by simp [zpow_add₀ (two_ne_zero : (2 : ℂ) ≠ 0)] }
    let c₁ : ℂ := 2
    let f : Multiplicative ℤ → ℂ := fun x ↦
      (-α / 2) * (χ₁ x + χ₂ x) - (α / (2 * c₁)) * (χ₁ x - χ₂ x)
    let g : Multiplicative ℤ → ℂ := fun x ↦
      (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2)
    Function.Involutive σ ∧
    α ≠ 0 ∧
    IsScaledCosineAddInv σ α f g ∧
    ¬((f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set (Multiplicative ℤ)), f z = 0) ∧ g = 0) ∨
      (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set (Multiplicative ℤ)), g z = 0) ∧ f = 0) ∨
      (∃ (χ : Multiplicative ℤ →ₙ* ℂ) (β : ℂ), (χ : Multiplicative ℤ → ℂ) ≠ 0 ∧
        IsEvenUnder σ (χ : Multiplicative ℤ → ℂ) ∧ β ≠ 0 ∧ β ≠ 1 / 2 ∧
        (∀ x, f x = α * β / (1 - 2 * β) * χ x) ∧ (∀ x, g x = β * χ x)) ∨
      (∃ (ψ₁ ψ₂ : Multiplicative ℤ →ₙ* ℂ) (d₁ : ℂ),
        (ψ₁ : Multiplicative ℤ → ℂ) ≠ 0 ∧ (ψ₂ : Multiplicative ℤ → ℂ) ≠ 0 ∧ ψ₁ ≠ ψ₂ ∧
        IsEvenUnder σ (ψ₁ : Multiplicative ℤ → ℂ) ∧ IsEvenUnder σ (ψ₂ : Multiplicative ℤ → ℂ) ∧
        d₁ ≠ 0 ∧ d₁ ≠ -1 ∧ d₁ ≠ 1 ∧
        (∀ x, f x = (-α / 2) * (ψ₁ x + ψ₂ x) + (-α * (d₁ ^ 2 + 2) / (4 * d₁)) * (ψ₁ x - ψ₂ x)) ∧
        (∀ x, g x = (ψ₁ x + ψ₂ x) / 2 + d₁ * ((ψ₁ x - ψ₂ x) / 2))) ∨
      (∃ (χ : Multiplicative ℤ →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : Multiplicative ℤ → ℂ) ≠ 0 ∧ IsAdditive A ∧ A ≠ 0 ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        (∀ x, g x = χ.idealLayerExt A ρ x + χ x) ∧ (∀ x, f x = α * χ x)) ∨
      (∃ (χ : Multiplicative ℤ →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : Multiplicative ℤ → ℂ) ≠ 0 ∧ IsAdditive A ∧ A ≠ 0 ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        (∀ x, f x = -2 * α * χ.idealLayerExt A ρ x - α * χ x) ∧ (∀ x, g x = χ x)) ∨
      (∃ χ : Multiplicative ℤ →ₙ* ℂ, (χ : Multiplicative ℤ → ℂ) ≠ 0 ∧
        ¬IsEvenUnder σ (χ : Multiplicative ℤ → ℂ) ∧
        (((∀ x, f x = -α * χ x) ∧ (∀ x, g x = χ (σ x))) ∨
         ((∀ x, f x = -α * χ (σ x)) ∧ (∀ x, g x = χ x))))) := by
  intro σ α χ₁ χ₂ c₁ f g
  have hχ₁0 : (χ₁ : Multiplicative ℤ → ℂ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h (Multiplicative.ofAdd 0)
    simp [χ₁] at h0
  have hχ₂0 : (χ₂ : Multiplicative ℤ → ℂ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h (Multiplicative.ofAdd 0)
    simp [χ₂] at h0
  have hneχ : χ₁ ≠ χ₂ := fun h ↦ by
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    simp [χ₁, χ₂] at h1
  have hsol : IsScaledCosineAddInv σ α f g := by
    rw [isScaledCosineAddInv_iff_cases (fun _ ↦ rfl) one_ne_zero]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨χ₁, χ₂, c₁, hχ₁0, hχ₂0, hneχ,
        (isEvenUnder_iff σ _).mpr fun _ ↦ rfl,
        (isEvenUnder_iff σ _).mpr fun _ ↦ rfl,
        two_ne_zero, by norm_num, by norm_num, fun _ ↦ rfl, fun _ ↦ rfl⟩))))
  refine ⟨fun _ ↦ rfl, one_ne_zero, hsol, ?_⟩
  have hf0 : f (Multiplicative.ofAdd 0) = -1 := by simp [f, χ₁, χ₂, α, c₁]; norm_num
  have hf1 : f (Multiplicative.ofAdd 1) = -5 / 4 := by simp [f, χ₁, χ₂, α, c₁]; norm_num
  have hg0 : g (Multiplicative.ofAdd 0) = 1 := by simp [g, χ₁, χ₂, c₁]
  have hg1 : g (Multiplicative.ofAdd 1) = 1 / 2 := by simp [g, χ₁, χ₂, c₁]; norm_num
  have hg2 : g (Multiplicative.ofAdd 2) = -1 / 2 := by simp [g, χ₁, χ₂, c₁]; norm_num
  have hli : ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have e0 := congrFun hab (Multiplicative.ofAdd 0)
    have e1 := congrFun hab (Multiplicative.ofAdd 1)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hf0, hf1, hg0, hg1]
      at e0 e1
    exact ⟨by linear_combination (-2 * e0 + 4 * e1) / (-3),
      by linear_combination (5 * e0 - 4 * e1) / 3⟩
  have hz_sq : Multiplicative.ofAdd 0 ∈ sqSet (Set.univ : Set (Multiplicative ℤ)) :=
    ⟨Multiplicative.ofAdd 0, trivial, Multiplicative.ofAdd 0, trivial, rfl⟩
  refine not_scaledCosineAddInv_literal_disjunction rfl α hz_sq
    (by rw [hf0]; exact neg_ne_zero.mpr one_ne_zero) hli ?_ ?_ ?_
  · rintro ⟨ψ₁, ψ₂, d₁, hψ₁, hψ₂, hneψ, _, _, _, _, _, hfψ, hgψ⟩
    have hc_eq := chars_pair_eq_of_linComb_eq hχ₁0 hχ₂0 hneχ hψ₁ hψ₂ hneψ
      (a₁ := (3 / 2 : ℂ)) (a₂ := (-1 / 2 : ℂ)) (b₁ := (1 + d₁) / 2) (b₂ := (1 - d₁) / 2)
      (by norm_num) (by norm_num) fun x ↦ by
        have hx := hgψ x; dsimp only [g, c₁] at hx ⊢; linear_combination hx
    rcases hc_eq with ⟨rfl, rfl, ha1, _⟩ | ⟨rfl, rfl, ha1, _⟩
    · have hd1 : d₁ = 2 := by linear_combination -2 * ha1
      have h1 := hfψ (Multiplicative.ofAdd 1)
      rw [hd1, hf1] at h1; simp [χ₁, χ₂, α] at h1; norm_num at h1
    · have hd1 : d₁ = -2 := by linear_combination 2 * ha1
      have h1 := hfψ (Multiplicative.ofAdd 1)
      rw [hd1, hf1] at h1; simp [χ₁, χ₂, α] at h1; norm_num at h1
  · rintro ⟨χ, _, A, ρ, hχ, _, _, _, _, _, _, _, hfeq⟩
    have h0 := hfeq (Multiplicative.ofAdd 0)
    rw [hf0, mult_int_char_zero hχ] at h0; dsimp only [α] at h0; norm_num at h0
  · rintro ⟨χ, _, A, ρ, _, _, _, _, _, _, _, _, hgeq⟩
    have hmul : g (Multiplicative.ofAdd 2) =
        g (Multiplicative.ofAdd 1) * g (Multiplicative.ofAdd 1) := by
      calc g (Multiplicative.ofAdd 2) = χ (Multiplicative.ofAdd 2) := hgeq _
        _ = χ (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) := by
          rw [← ofAdd_add]; norm_num
        _ = χ (Multiplicative.ofAdd 1) * χ (Multiplicative.ofAdd 1) := map_mul χ _ _
        _ = g (Multiplicative.ofAdd 1) * g (Multiplicative.ofAdd 1) := by
          rw [← hgeq (Multiplicative.ofAdd 1)]
    rw [hg2, hg1] at hmul; norm_num at hmul

/-- Counterexample 2 (Case `(6)` sign discrepancy): on `Multiplicative ℤ` with `σ = MulEquiv.refl`
and `α = 1`, the pair `g (ofAdd n) = 1 + n`, `f x = -1` solves `IsScaledCosineAddInv σ α f g`,
yet fails all 8 literal cases of `\label{Appli1}` even when `(A ≠ 0 ∨ ρ ≠ 0)` is allowed in
Cases `(6)`–`(7)`. -/
theorem multiplicative_int_isScaledCosineAddInv_case6_sign :
    let σ : Multiplicative ℤ ≃* Multiplicative ℤ := MulEquiv.refl (Multiplicative ℤ)
    let α : ℂ := 1
    let f : Multiplicative ℤ → ℂ := fun _ ↦ -1
    let g : Multiplicative ℤ → ℂ := fun x ↦ 1 + ((Multiplicative.toAdd x : ℤ) : ℂ)
    Function.Involutive σ ∧
    α ≠ 0 ∧
    IsScaledCosineAddInv σ α f g ∧
    ¬((f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set (Multiplicative ℤ)), f z = 0) ∧ g = 0) ∨
      (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set (Multiplicative ℤ)), g z = 0) ∧ f = 0) ∨
      (∃ (χ : Multiplicative ℤ →ₙ* ℂ) (β : ℂ), (χ : Multiplicative ℤ → ℂ) ≠ 0 ∧
        IsEvenUnder σ (χ : Multiplicative ℤ → ℂ) ∧ β ≠ 0 ∧ β ≠ 1 / 2 ∧
        (∀ x, f x = α * β / (1 - 2 * β) * χ x) ∧ (∀ x, g x = β * χ x)) ∨
      (∃ (χ₁ χ₂ : Multiplicative ℤ →ₙ* ℂ) (c₁ : ℂ),
        (χ₁ : Multiplicative ℤ → ℂ) ≠ 0 ∧ (χ₂ : Multiplicative ℤ → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
        IsEvenUnder σ (χ₁ : Multiplicative ℤ → ℂ) ∧ IsEvenUnder σ (χ₂ : Multiplicative ℤ → ℂ) ∧
        c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
        (∀ x, f x = (-α / 2) * (χ₁ x + χ₂ x) + (-α * (c₁ ^ 2 + 2) / (4 * c₁)) * (χ₁ x - χ₂ x)) ∧
        (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2))) ∨
      (∃ (χ : Multiplicative ℤ →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : Multiplicative ℤ → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsEvenOnNonNull χ σ hχc A ∧
        χ.IsPrimeLayerMultiplier ρ ∧ IsEvenOnPrimeLayer χ σ hχc ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        (∀ x, g x = χ.idealLayerExt A ρ x + χ x) ∧ (∀ x, f x = α * χ x)) ∨
      (∃ (χ : Multiplicative ℤ →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : Multiplicative ℤ → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsEvenOnNonNull χ σ hχc A ∧
        χ.IsPrimeLayerMultiplier ρ ∧ IsEvenOnPrimeLayer χ σ hχc ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        (∀ x, f x = -2 * α * χ.idealLayerExt A ρ x - α * χ x) ∧ (∀ x, g x = χ x)) ∨
      (∃ χ : Multiplicative ℤ →ₙ* ℂ, (χ : Multiplicative ℤ → ℂ) ≠ 0 ∧
        ¬IsEvenUnder σ (χ : Multiplicative ℤ → ℂ) ∧
        (((∀ x, f x = -α * χ x) ∧ (∀ x, g x = χ (σ x))) ∨
         ((∀ x, f x = -α * χ (σ x)) ∧ (∀ x, g x = χ x))))) := by
  intro σ α f g
  have hsol : IsScaledCosineAddInv σ α f g := fun x y ↦ by
    change -(1 : ℂ) = (-1) * (1 + ((Multiplicative.toAdd y : ℤ) : ℂ)) +
      (-1) * (1 + ((Multiplicative.toAdd x : ℤ) : ℂ)) +
      1 * (1 + ((Multiplicative.toAdd (x * y) : ℤ) : ℂ))
    rw [toAdd_mul, Int.cast_add]; ring
  refine ⟨fun _ ↦ rfl, one_ne_zero, hsol, ?_⟩
  have hf0 : f (Multiplicative.ofAdd 0) = -1 := rfl
  have hf1 : f (Multiplicative.ofAdd 1) = -1 := rfl
  have hg0 : g (Multiplicative.ofAdd 0) = 1 := by simp [g]
  have hg1 : g (Multiplicative.ofAdd 1) = 2 := by simp [g]; norm_num
  have hg2 : g (Multiplicative.ofAdd 2) = 3 := by simp [g]; norm_num
  have hg3 : g (Multiplicative.ofAdd 3) = 4 := by simp [g]; norm_num
  have hli : ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have e0 := congrFun hab (Multiplicative.ofAdd 0)
    have e1 := congrFun hab (Multiplicative.ofAdd 1)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hf0, hf1, hg0, hg1]
      at e0 e1
    exact ⟨by linear_combination -2 * e0 + e1, by linear_combination e1 - e0⟩
  have hz_sq : Multiplicative.ofAdd 0 ∈ sqSet (Set.univ : Set (Multiplicative ℤ)) :=
    ⟨Multiplicative.ofAdd 0, trivial, Multiplicative.ofAdd 0, trivial, rfl⟩
  refine not_scaledCosineAddInv_literal_disjunction rfl α hz_sq
    (by rw [hf0]; exact neg_ne_zero.mpr one_ne_zero) hli ?_ ?_ ?_
  · rintro ⟨χ₁, χ₂, c₁, h₁, h₂, hne, _, _, _, _, _, _, hg⟩
    let r₁ : ℂ := χ₁ (Multiplicative.ofAdd 1)
    let r₂ : ℂ := χ₂ (Multiplicative.ofAdd 1)
    have hp2 : ∀ ξ : Multiplicative ℤ →ₙ* ℂ,
        ξ (Multiplicative.ofAdd 2) = ξ (Multiplicative.ofAdd 1) ^ 2 := fun ξ ↦ by
      rw [show (Multiplicative.ofAdd 2 : Multiplicative ℤ) =
          Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 by rw [← ofAdd_add]; norm_num,
        map_mul, sq]
    have hp3 : ∀ ξ : Multiplicative ℤ →ₙ* ℂ,
        ξ (Multiplicative.ofAdd 3) = ξ (Multiplicative.ofAdd 1) ^ 3 := fun ξ ↦ by
      rw [show (Multiplicative.ofAdd 3 : Multiplicative ℤ) =
          Multiplicative.ofAdd 2 * Multiplicative.ofAdd 1 by rw [← ofAdd_add]; norm_num,
        map_mul, hp2 ξ]; ring
    have e0 := hg (Multiplicative.ofAdd 0)
    have e1 := hg (Multiplicative.ofAdd 1)
    have e2 := hg (Multiplicative.ofAdd 2)
    have e3 := hg (Multiplicative.ofAdd 3)
    rw [hg0, mult_int_char_zero h₁, mult_int_char_zero h₂] at e0
    rw [hg1] at e1
    rw [hg2, hp2 χ₁, hp2 χ₂] at e2
    rw [hg3, hp3 χ₁, hp3 χ₂] at e3
    rw [show χ₁ (Multiplicative.ofAdd 1) = r₁ from rfl,
      show χ₂ (Multiplicative.ofAdd 1) = r₂ from rfl] at e1 e2 e3
    have eqA : 3 - 2 * (r₁ + r₂) + r₁ * r₂ = 0 := by
      linear_combination e2 - (r₁ + r₂) * e1 + r₁ * r₂ * e0
    have eqB : 4 - 3 * (r₁ + r₂) + 2 * (r₁ * r₂) = 0 := by
      linear_combination e3 - (r₁ + r₂) * e2 + r₁ * r₂ * e1
    have hsum : r₁ + r₂ = 2 := by linear_combination -2 * eqA + eqB
    have hprod : r₁ * r₂ = 1 := by linear_combination -3 * eqA + 2 * eqB
    have hr1 : r₁ = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linear_combination r₁ * hsum - hprod : (r₁ - 1) ^ 2 = 0))
    have hr2 : r₂ = 1 := by linear_combination hsum - hr1
    have hc_eq : χ₁ (Multiplicative.ofAdd 1) = χ₂ (Multiplicative.ofAdd 1) :=
      hr1.trans hr2.symm
    have h0_1 : χ₁ (Multiplicative.ofAdd 0) = 1 := mult_int_char_zero h₁
    have h0_2 : χ₂ (Multiplicative.ofAdd 0) = 1 := mult_int_char_zero h₂
    have hm1 : χ₁ (Multiplicative.ofAdd (-1)) = χ₂ (Multiplicative.ofAdd (-1)) := by
      have hne_r1 : χ₁ (Multiplicative.ofAdd 1) ≠ 0 := by change r₁ ≠ 0; rw [hr1]; exact one_ne_zero
      have hmul : χ₁ (Multiplicative.ofAdd 1) * χ₁ (Multiplicative.ofAdd (-1)) =
          χ₂ (Multiplicative.ofAdd 1) * χ₂ (Multiplicative.ofAdd (-1)) := by
        have h10 : (Multiplicative.ofAdd 1 : Multiplicative ℤ) * Multiplicative.ofAdd (-1) =
            Multiplicative.ofAdd 0 := by rw [← ofAdd_add, add_neg_cancel]
        rw [← map_mul χ₁, ← map_mul χ₂, h10, h0_1, h0_2]
      rw [hc_eq] at hmul
      exact mul_left_cancel₀ (hc_eq ▸ hne_r1) hmul
    apply hne; ext x
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, Multiplicative.ofAdd n = x := ⟨Multiplicative.toAdd x, rfl⟩
    induction n using Int.induction_on with
    | zero => exact h0_1.trans h0_2.symm
    | succ k ih =>
      have hk : (Multiplicative.ofAdd ((k : ℤ) + 1) : Multiplicative ℤ) =
          Multiplicative.ofAdd (k : ℤ) * Multiplicative.ofAdd 1 := ofAdd_add _ _
      rw [hk, map_mul, map_mul, ih, hc_eq]
    | pred k ih =>
      have hk : (Multiplicative.ofAdd (-(k : ℤ) - 1) : Multiplicative ℤ) =
          Multiplicative.ofAdd (-(k : ℤ)) * Multiplicative.ofAdd (-1) := by
        rw [sub_eq_add_neg, ofAdd_add]
      rw [hk, map_mul, map_mul, ih, hm1]
  · rintro ⟨χ, _, A, ρ, hχ, _, _, _, _, _, _, _, hfeq⟩
    have h0 := hfeq (Multiplicative.ofAdd 0)
    rw [hf0, mult_int_char_zero hχ] at h0; dsimp only [α] at h0; norm_num at h0
  · rintro ⟨χ, _, A, ρ, _, _, _, _, _, _, _, _, hgeq⟩
    have hmul : g (Multiplicative.ofAdd 2) =
        g (Multiplicative.ofAdd 1) * g (Multiplicative.ofAdd 1) := by
      calc g (Multiplicative.ofAdd 2) = χ (Multiplicative.ofAdd 2) := hgeq _
        _ = χ (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) := by
          rw [← ofAdd_add]; norm_num
        _ = χ (Multiplicative.ofAdd 1) * χ (Multiplicative.ofAdd 1) := map_mul χ _ _
        _ = g (Multiplicative.ofAdd 1) * g (Multiplicative.ofAdd 1) := by
          rw [← hgeq (Multiplicative.ofAdd 1)]
    rw [hg2, hg1] at hmul; norm_num at hmul

/-- Counterexample 3a (Case `(7)` nonzero-additive discrepancy): on `Semigroup.TruncAddThree` with
`σ = MulEquiv.refl` and `α = 1`, `g = indicatorChar`,
`f = -2 * indicatorChar.idealLayerExt 0 (fun _ ↦ 1) - indicatorChar` solves
`IsScaledCosineAddInv σ α f g`, yet fails all 8 literal cases of `\label{Appli1}` (with `A ≠ 0`
in Cases `(6)`–`(7)`). -/
theorem truncAddThree_isScaledCosineAddInv_not_nonzero_additive :
    let σ : TruncAddThree ≃* TruncAddThree := MulEquiv.refl TruncAddThree
    let α : ℂ := 1
    let f : TruncAddThree → ℂ := fun x ↦
      -2 * α * TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x -
        α * TruncAddThree.indicatorChar x
    let g : TruncAddThree → ℂ := TruncAddThree.indicatorChar
    Function.Involutive σ ∧
    α ≠ 0 ∧
    IsScaledCosineAddInv σ α f g ∧
    ¬((f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddThree), f z = 0) ∧ g = 0) ∨
      (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddThree), g z = 0) ∧ f = 0) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (β : ℂ), (χ : TruncAddThree → ℂ) ≠ 0 ∧
        IsEvenUnder σ (χ : TruncAddThree → ℂ) ∧ β ≠ 0 ∧ β ≠ 1 / 2 ∧
        (∀ x, f x = α * β / (1 - 2 * β) * χ x) ∧ (∀ x, g x = β * χ x)) ∨
      (∃ (χ₁ χ₂ : TruncAddThree →ₙ* ℂ) (c₁ : ℂ),
        (χ₁ : TruncAddThree → ℂ) ≠ 0 ∧ (χ₂ : TruncAddThree → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
        IsEvenUnder σ (χ₁ : TruncAddThree → ℂ) ∧ IsEvenUnder σ (χ₂ : TruncAddThree → ℂ) ∧
        c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
        (∀ x, f x = (-α / 2) * (χ₁ x + χ₂ x) + (-α * (c₁ ^ 2 + 2) / (4 * c₁)) * (χ₁ x - χ₂ x)) ∧
        (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2))) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : TruncAddThree → ℂ) ≠ 0 ∧ IsAdditive A ∧ A ≠ 0 ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        (∀ x, g x = χ.idealLayerExt A ρ x + χ x) ∧ (∀ x, f x = α * χ x)) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : TruncAddThree → ℂ) ≠ 0 ∧ IsAdditive A ∧ A ≠ 0 ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        (∀ x, f x = -2 * α * χ.idealLayerExt A ρ x - α * χ x) ∧ (∀ x, g x = χ x)) ∨
      (∃ χ : TruncAddThree →ₙ* ℂ, (χ : TruncAddThree → ℂ) ≠ 0 ∧
        ¬IsEvenUnder σ (χ : TruncAddThree → ℂ) ∧
        (((∀ x, f x = -α * χ x) ∧ (∀ x, g x = χ (σ x))) ∨
         ((∀ x, f x = -α * χ (σ x)) ∧ (∀ x, g x = χ x))))) := by
  intro σ α f g
  have hsol : IsScaledCosineAddInv σ α f g := by
    rw [isScaledCosineAddInv_iff_isCosineSineDiffInv one_ne_zero]
    have hF : (-2⁻¹ : ℂ) • (α⁻¹ • f - g) = fun x ↦
        TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x +
          TruncAddThree.indicatorChar x := by
      ext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, f, g, α]; ring
    rw [hF]
    exact truncAddThree_isCosineSineDiffInv_family_vii_not_nonzero_additive.2.1
  refine ⟨fun _ ↦ rfl, one_ne_zero, hsol, ?_⟩
  have hzero_nn : TruncAddThree.zero ∈ TruncAddThree.indicatorChar.nonNullSubsemigroup := by
    rw [MulHom.mem_nonNullSubsemigroup_iff, TruncAddThree.indicatorChar_zero]; exact one_ne_zero
  have hone_p : TruncAddThree.one ∈ TruncAddThree.indicatorChar.primeLayer := by
    rw [TruncAddThree.primeLayer_indicatorChar]; rfl
  have hf0 : f TruncAddThree.zero = -1 := by
    dsimp only [f, α]
    rw [MulHom.idealLayerExt_of_mem_nonNull _ _ _ hzero_nn, TruncAddThree.indicatorChar_zero]
    norm_num
  have hf1 : f TruncAddThree.one = -2 := by
    dsimp only [f, α]
    rw [MulHom.idealLayerExt_of_mem_primeLayer _ _ _ hone_p, TruncAddThree.indicatorChar_one]
    norm_num
  have hg0 : g TruncAddThree.zero = 1 := TruncAddThree.indicatorChar_zero
  have hg1 : g TruncAddThree.one = 0 := TruncAddThree.indicatorChar_one
  have hli : ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have e0 := congrFun hab TruncAddThree.zero
    have e1 := congrFun hab TruncAddThree.one
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hf0, hf1, hg0, hg1]
      at e0 e1
    exact ⟨by linear_combination -e1 / 2, by linear_combination e0 - e1 / 2⟩
  have hz_sq : TruncAddThree.zero ∈ sqSet (Set.univ : Set TruncAddThree) :=
    ⟨TruncAddThree.zero, trivial, TruncAddThree.zero, trivial, TruncAddThree.zero_mul _⟩
  refine not_scaledCosineAddInv_literal_disjunction rfl α hz_sq
    (by rw [hf0]; exact neg_ne_zero.mpr one_ne_zero) hli ?_ ?_ ?_
  · rintro ⟨χ₁, χ₂, c₁, h₁, h₂, hne, _, _, _, hc₁m1, hc₁1, _, hgeq⟩
    exact truncAddThree_not_case5_of_two_eq_zero TruncAddThree.indicatorChar_two
      h₁ h₂ hne hc₁m1 hc₁1 hgeq
  · rintro ⟨χ, _, A, ρ, hχ, _, _, _, _, _, _, _, hfeq⟩
    have h0 := hfeq TruncAddThree.zero
    rw [hf0] at h0; dsimp only [α] at h0
    rcases truncAddThree_char_eq_one_or_indicatorChar hχ with h1 | rfl
    · rw [h1 TruncAddThree.zero] at h0; norm_num at h0
    · rw [TruncAddThree.indicatorChar_zero] at h0; norm_num at h0
  · rintro ⟨χ, _, A, ρ, _, hA, hAne, _, _, _, _, _, hgeq⟩
    obtain rfl : χ = TruncAddThree.indicatorChar := MulHom.ext fun x ↦ (hgeq x).symm
    exact hAne (TruncAddThree.eq_zero_of_isAdditive_on_nonNull hA)

/-- Counterexample 3b (Case `(6)` nonzero-additive discrepancy): on `Semigroup.TruncAddThree` with
`σ = MulEquiv.refl` and `α = 1`, `g = indicatorChar.idealLayerExt 0 (fun _ ↦ 1) + indicatorChar`,
`f = -indicatorChar` solves `IsScaledCosineAddInv σ α f g`, yet fails all 8 literal cases (even
if Case `(6)` is given the repaired sign `f = -α * χ`) as long as `A ≠ 0` is required in
Cases `(6)`–`(7)`. -/
theorem truncAddThree_isScaledCosineAddInv_case6_not_nonzero_additive :
    let σ : TruncAddThree ≃* TruncAddThree := MulEquiv.refl TruncAddThree
    let α : ℂ := 1
    let f : TruncAddThree → ℂ := fun x ↦ -α * TruncAddThree.indicatorChar x
    let g : TruncAddThree → ℂ := fun x ↦
      TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x +
        TruncAddThree.indicatorChar x
    Function.Involutive σ ∧
    α ≠ 0 ∧
    IsScaledCosineAddInv σ α f g ∧
    ¬((f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddThree), f z = 0) ∧ g = 0) ∨
      (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddThree), g z = 0) ∧ f = 0) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (β : ℂ), (χ : TruncAddThree → ℂ) ≠ 0 ∧
        IsEvenUnder σ (χ : TruncAddThree → ℂ) ∧ β ≠ 0 ∧ β ≠ 1 / 2 ∧
        (∀ x, f x = α * β / (1 - 2 * β) * χ x) ∧ (∀ x, g x = β * χ x)) ∨
      (∃ (χ₁ χ₂ : TruncAddThree →ₙ* ℂ) (c₁ : ℂ),
        (χ₁ : TruncAddThree → ℂ) ≠ 0 ∧ (χ₂ : TruncAddThree → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
        IsEvenUnder σ (χ₁ : TruncAddThree → ℂ) ∧ IsEvenUnder σ (χ₂ : TruncAddThree → ℂ) ∧
        c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
        (∀ x, f x = (-α / 2) * (χ₁ x + χ₂ x) + (-α * (c₁ ^ 2 + 2) / (4 * c₁)) * (χ₁ x - χ₂ x)) ∧
        (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2))) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : TruncAddThree → ℂ) ≠ 0 ∧ IsAdditive A ∧ A ≠ 0 ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        (∀ x, g x = χ.idealLayerExt A ρ x + χ x) ∧
        ((∀ x, f x = α * χ x) ∨ (∀ x, f x = -α * χ x))) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : TruncAddThree → ℂ) ≠ 0 ∧ IsAdditive A ∧ A ≠ 0 ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        (∀ x, f x = -2 * α * χ.idealLayerExt A ρ x - α * χ x) ∧ (∀ x, g x = χ x)) ∨
      (∃ χ : TruncAddThree →ₙ* ℂ, (χ : TruncAddThree → ℂ) ≠ 0 ∧
        ¬IsEvenUnder σ (χ : TruncAddThree → ℂ) ∧
        (((∀ x, f x = -α * χ x) ∧ (∀ x, g x = χ (σ x))) ∨
         ((∀ x, f x = -α * χ (σ x)) ∧ (∀ x, g x = χ x))))) := by
  intro σ α f g
  have hsol : IsScaledCosineAddInv σ α f g := by
    rw [isScaledCosineAddInv_iff_isCosineSineDiffInv one_ne_zero]
    have hF : (-2⁻¹ : ℂ) • (α⁻¹ • f - g) = fun x ↦
        (1 / 2 : ℂ) * TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x +
          TruncAddThree.indicatorChar x := by
      ext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, f, g, α]; ring
    rw [hF]
    exact truncAddThree_isCosineSineDiffInv_family_vi_not_nonzero_additive.2.1
  refine ⟨fun _ ↦ rfl, one_ne_zero, hsol, ?_⟩
  have hzero_nn : TruncAddThree.zero ∈ TruncAddThree.indicatorChar.nonNullSubsemigroup := by
    rw [MulHom.mem_nonNullSubsemigroup_iff, TruncAddThree.indicatorChar_zero]; exact one_ne_zero
  have hone_p : TruncAddThree.one ∈ TruncAddThree.indicatorChar.primeLayer := by
    rw [TruncAddThree.primeLayer_indicatorChar]; rfl
  have htwo_sdiff : TruncAddThree.two ∈
      TruncAddThree.indicatorChar.nullIdeal \ TruncAddThree.indicatorChar.primeLayer := by
    rw [TruncAddThree.nullIdeal_indicatorChar, TruncAddThree.primeLayer_indicatorChar]
    refine ⟨by simp, ?_⟩
    simp only [Set.mem_singleton_iff]; decide
  have hf0 : f TruncAddThree.zero = -1 := by
    dsimp only [f, α]; rw [TruncAddThree.indicatorChar_zero]; norm_num
  have hf1 : f TruncAddThree.one = 0 := by
    dsimp only [f, α]; rw [TruncAddThree.indicatorChar_one]; norm_num
  have hg0 : g TruncAddThree.zero = 1 := by
    dsimp only [g]
    rw [MulHom.idealLayerExt_of_mem_nonNull _ _ _ hzero_nn, TruncAddThree.indicatorChar_zero]
    norm_num
  have hg1 : g TruncAddThree.one = 1 := by
    dsimp only [g]
    rw [MulHom.idealLayerExt_of_mem_primeLayer _ _ _ hone_p, TruncAddThree.indicatorChar_one]
    norm_num
  have hg2 : g TruncAddThree.two = 0 := by
    dsimp only [g]
    rw [MulHom.idealLayerExt_of_mem_nullIdeal_diff_primeLayer _ _ _ htwo_sdiff,
      TruncAddThree.indicatorChar_two]; norm_num
  have hli : ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have e0 := congrFun hab TruncAddThree.zero
    have e1 := congrFun hab TruncAddThree.one
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hf0, hf1, hg0, hg1]
      at e0 e1
    exact ⟨by linear_combination e1 - e0, by linear_combination e1⟩
  have hz_sq : TruncAddThree.zero ∈ sqSet (Set.univ : Set TruncAddThree) :=
    ⟨TruncAddThree.zero, trivial, TruncAddThree.zero, trivial, TruncAddThree.zero_mul _⟩
  refine not_scaledCosineAddInv_literal_disjunction rfl α hz_sq
    (by rw [hf0]; exact neg_ne_zero.mpr one_ne_zero) hli ?_ ?_ ?_
  · rintro ⟨χ₁, χ₂, c₁, h₁, h₂, hne, _, _, _, hc₁m1, hc₁1, _, hgeq⟩
    exact truncAddThree_not_case5_of_two_eq_zero hg2 h₁ h₂ hne hc₁m1 hc₁1 hgeq
  · rintro ⟨χ, _, A, ρ, hχ, hA, hAne, _, _, _, _, _, hfeq | hfeq⟩
    · have h0 := hfeq TruncAddThree.zero
      rw [hf0] at h0; dsimp only [α] at h0
      rcases truncAddThree_char_eq_one_or_indicatorChar hχ with h1 | rfl
      · rw [h1 TruncAddThree.zero] at h0; norm_num at h0
      · rw [TruncAddThree.indicatorChar_zero] at h0; norm_num at h0
    · obtain rfl : χ = TruncAddThree.indicatorChar := MulHom.ext fun x ↦ by
        have hx := hfeq x; dsimp only [f, α] at hx; linear_combination hx
      exact hAne (TruncAddThree.eq_zero_of_isAdditive_on_nonNull hA)
  · rintro ⟨χ, _, A, ρ, _, _, _, _, _, _, _, _, hgeq⟩
    have hmul : g TruncAddThree.two = g TruncAddThree.one * g TruncAddThree.one := by
      rw [hgeq TruncAddThree.two, hgeq TruncAddThree.one, ← map_mul χ,
        TruncAddThree.one_mul_one]
    rw [hg2, hg1] at hmul; norm_num at hmul

/-- Constant function `-1` on `Multiplicative ℤ` for `isScaledCosineAddInv_const_neg_one_linear`. -/
def constNegOne (_ : Multiplicative ℤ) : ℂ := -1

theorem constNegOne_def : constNegOne = fun (_ : Multiplicative ℤ) ↦ (-1 : ℂ) := rfl

@[simp, grind =] theorem constNegOne_apply (x : Multiplicative ℤ) : constNegOne x = -1 := rfl

/-- Affine function `ofAdd n ↦ 1 + n` on `Multiplicative ℤ` for
`isScaledCosineAddInv_const_neg_one_linear`. -/
def intAddOne (x : Multiplicative ℤ) : ℂ :=
  1 + ((Multiplicative.toAdd x : ℤ) : ℂ)

theorem intAddOne_def :
    intAddOne = fun x : Multiplicative ℤ ↦ (1 : ℂ) + ((Multiplicative.toAdd x : ℤ) : ℂ) :=
  rfl

@[simp, grind =] theorem intAddOne_apply (x : Multiplicative ℤ) :
    intAddOne x = 1 + ((Multiplicative.toAdd x : ℤ) : ℂ) :=
  rfl

/-- Non-degenerate witness on `Multiplicative ℤ` with identity involution and `α = 1`:
`f ≡ -1`, `g (ofAdd n) = 1 + n` satisfies `IsScaledCosineAddInv`. -/
theorem isScaledCosineAddInv_const_neg_one_linear :
    IsScaledCosineAddInv (MulEquiv.refl (Multiplicative ℤ)) 1 constNegOne intAddOne :=
  multiplicative_int_isScaledCosineAddInv_case6_sign.2.2.1

end Counterexamples

end Papers.arxiv_2210_06181

end
