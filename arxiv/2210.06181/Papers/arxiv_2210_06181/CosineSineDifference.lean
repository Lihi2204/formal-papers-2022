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

public import PaperLib.Analysis.FunctionalEquation.SemigroupDAlembert
public import Papers.arxiv_2210_06181.CosineSineDifferencePhi
public import Papers.arxiv_2210_06181.Defs

/-!
# Cosine–Sine Difference Law: Ideal-Layer Classification and Counterexamples (`arXiv:2210.06181v1`)

Ideal-layer eight-family algebraic and topological classification and
`Semigroup.TruncAddThree` sharpness counterexamples for the cosine–sine difference functional
equation `f (x * σ y) = f x * g y + f y * g x - g x * g y` with involutive automorphism `σ`.

## Main declarations

- **Ideal-layer classification and continuity**:
  `isCosineSineDiffInv_iff_cases`, `IsCosineSineDiffInv.continuous_cases`.
- **Nonzero-additive condition counterexamples and standalone witnesses**:
  `truncAddThree_isCosineSineDiffInv_family_vi_not_nonzero_additive`,
  `truncAddThree_isCosineSineDiffInv_family_vii_not_nonzero_additive`,
  `isCosineSineDiffInv_truncAddThree_case6`, `isCosineSineDiffInv_truncAddThree_case7`.

## Source correspondence

Corresponds to Section 6 of
`Levi_Civita_with_involutive.tex` (`arXiv:2210.06181v1`).

All declarations in this module live in `namespace Papers.arxiv_2210_06181`.

## Formalization notes

In `arXiv:2210.06181v1`, Corollary `\label{Cor1}` Cases (6)–(7) require the additive map
`A : S \ I_χ → ℂ` to be non-zero, omitting the case `A = 0` with `ρ ≠ 0` on `P_χ`. Here
`isCosineSineDiffInv_iff_cases` and `IsCosineSineDiffInv.continuous_cases` use `(A ≠ 0 ∨ ρ ≠ 0)`,
and `truncAddThree_isCosineSineDiffInv_family_vi_not_nonzero_additive` and
`truncAddThree_isCosineSineDiffInv_family_vii_not_nonzero_additive` construct solutions with
`A = 0, ρ = 1` on `Semigroup.TruncAddThree` (with `σ = MulEquiv.refl TruncAddThree`) where Cases
(1)–(5), (8), and literal (6)–(7) with `A ≠ 0` all fail.
-/

@[expose] public section

namespace Papers.arxiv_2210_06181

open Semigroup MulHom

section Classification

variable {S : Type*} [Semigroup S]

private lemma exists_even_character_sine_iff_idealLayerExt (σ : S ≃* S)
    (P : (S →ₙ* ℂ) → (S → ℂ) → Prop) :
    (∃ (χ : S →ₙ* ℂ) (ϕ : S → ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧
      ϕ ≠ 0 ∧ IsEvenUnder σ ϕ ∧ (∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) ∧ P χ ϕ) ↔
    (∃ (χ : S →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
      (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
      (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsEvenOnNonNull χ σ hχc A ∧
      χ.IsPrimeLayerMultiplier ρ ∧ IsEvenOnPrimeLayer χ σ hχc ρ ∧
      χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧ P χ (χ.idealLayerExt A ρ)) := by
  constructor
  · rintro ⟨χ, ϕ, hχ0, hχe, hϕ0, hϕe, hϕ, hP⟩
    have hχc : χ.comp σ.toMulHom = χ := (comp_toMulHom_eq_iff_isEvenUnder σ χ).mpr hχe
    obtain ⟨A, ρ, hA, hρ, hII, rfl⟩ := exists_idealLayerExt_of_mul_add_eq hϕ
    obtain ⟨hAe, hρe⟩ := (isEvenUnder_idealLayerExt_iff hχc).mp hϕe
    exact ⟨χ, hχc, A, ρ, hχ0, hA, hAe, hρ, hρe, hII,
      (MulHom.idealLayerExt_ne_zero_iff χ A ρ).mp hϕ0, hP⟩
  · rintro ⟨χ, hχc, A, ρ, hχ0, hA, hAe, hρ, hρe, hII, hne, hP⟩
    exact ⟨χ, χ.idealLayerExt A ρ, hχ0, (comp_toMulHom_eq_iff_isEvenUnder σ χ).mp hχc,
      (MulHom.idealLayerExt_ne_zero_iff χ A ρ).mpr hne,
      (isEvenUnder_idealLayerExt_iff hχc).mpr ⟨hAe, hρe⟩,
      MulHom.idealLayerExt_mul_eq_iff.mpr ⟨hA, hρ, hII⟩, hP⟩

/-- Eight-family ideal-layer classification of solutions `(f, g)` of the cosine–sine difference
functional equation `f (x * σ y) = f x * g y + f y * g x - g x * g y` on an arbitrary semigroup
`S` with an involutive automorphism `σ : S ≃* S` (with the repaired condition `(A ≠ 0 ∨ ρ ≠ 0)`
in families `(6)` and `(7)`). -/
theorem isCosineSineDiffInv_iff_cases {σ : S ≃* S} (hσ : Function.Involutive σ) {f g : S → ℂ} :
    IsCosineSineDiffInv σ f g ↔
      (f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ ∀ x, g x = 2 * f x) ∨
      (∃ (χ : S →ₙ* ℂ) (β : ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧ β ≠ 0 ∧
        β ≠ 1 / 2 ∧ (∀ x, f x = β ^ 2 / (2 * β - 1) * χ x) ∧ (∀ x, g x = β * χ x)) ∨
      (∃ (χ₁ χ₂ : S →ₙ* ℂ) (c₁ : ℂ),
        (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
        IsEvenUnder σ (χ₁ : S → ℂ) ∧ IsEvenUnder σ (χ₂ : S → ℂ) ∧
        c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
        (∀ x, f x = (χ₁ x + χ₂ x) / 2 + (c₁ ^ 2 + 1) / (2 * c₁) * ((χ₁ x - χ₂ x) / 2)) ∧
        (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2))) ∨
      (∃ (χ : S →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsEvenOnNonNull χ σ hχc A ∧
        χ.IsPrimeLayerMultiplier ρ ∧ IsEvenOnPrimeLayer χ σ hχc ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        (∀ x, f x = (1 / 2 : ℂ) * χ.idealLayerExt A ρ x + χ x) ∧
        (∀ x, g x = χ.idealLayerExt A ρ x + χ x)) ∨
      (∃ (χ : S →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsEvenOnNonNull χ σ hχc A ∧
        χ.IsPrimeLayerMultiplier ρ ∧ IsEvenOnPrimeLayer χ σ hχc ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        (∀ x, f x = χ.idealLayerExt A ρ x + χ x) ∧ (∀ x, g x = χ x)) ∨
      (∃ χ : S →ₙ* ℂ, (χ : S → ℂ) ≠ 0 ∧ ¬IsEvenUnder σ (χ : S → ℂ) ∧
        (∀ x, f x = (χ x + χ (σ x)) / 2) ∧ ((∀ x, g x = χ x) ∨ (∀ x, g x = χ (σ x)))) := by
  rw [isCosineSineDiffInv_iff_phi_cases hσ]
  refine or_congr_right (or_congr_right (or_congr_right (or_congr_right (or_congr_right ?_))))
  refine or_congr
    (exists_even_character_sine_iff_idealLayerExt σ
      (fun χ ϕ ↦ (∀ x, f x = (1 / 2 : ℂ) * ϕ x + χ x) ∧ (∀ x, g x = ϕ x + χ x))) ?_
  exact or_congr_left
    (exists_even_character_sine_iff_idealLayerExt σ
      (fun χ ϕ ↦ (∀ x, f x = ϕ x + χ x) ∧ (∀ x, g x = χ x)))

/-- Full topological ideal-layer classification for continuous solutions `f` of the cosine–sine
difference equation with an involutive automorphism `σ` on a topological semigroup `S`. -/
theorem IsCosineSineDiffInv.continuous_cases [TopologicalSpace S] [ContinuousMul S]
    {σ : S ≃* S} {f g : S → ℂ} (h : IsCosineSineDiffInv σ f g) (hσ : Function.Involutive σ)
    (hf : Continuous f) :
    Continuous g ∧
      ((f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ ∀ x, g x = 2 * f x) ∨
      (∃ (χ : S →ₙ* ℂ) (β : ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧ β ≠ 0 ∧
        β ≠ 1 / 2 ∧ (∀ x, f x = β ^ 2 / (2 * β - 1) * χ x) ∧ (∀ x, g x = β * χ x) ∧
        Continuous (χ : S → ℂ)) ∨
      (∃ (χ₁ χ₂ : S →ₙ* ℂ) (c₁ : ℂ),
        (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
        IsEvenUnder σ (χ₁ : S → ℂ) ∧ IsEvenUnder σ (χ₂ : S → ℂ) ∧
        c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
        (∀ x, f x = (χ₁ x + χ₂ x) / 2 + (c₁ ^ 2 + 1) / (2 * c₁) * ((χ₁ x - χ₂ x) / 2)) ∧
        (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2)) ∧
        Continuous (χ₁ : S → ℂ) ∧ Continuous (χ₂ : S → ℂ)) ∨
      (∃ (χ : S →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsEvenOnNonNull χ σ hχc A ∧
        χ.IsPrimeLayerMultiplier ρ ∧ IsEvenOnPrimeLayer χ σ hχc ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        (∀ x, f x = (1 / 2 : ℂ) * χ.idealLayerExt A ρ x + χ x) ∧
        (∀ x, g x = χ.idealLayerExt A ρ x + χ x) ∧
        Continuous (χ : S → ℂ) ∧ Continuous (χ.idealLayerExt A ρ) ∧
        Continuous A ∧ Continuous ρ) ∨
      (∃ (χ : S →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsEvenOnNonNull χ σ hχc A ∧
        χ.IsPrimeLayerMultiplier ρ ∧ IsEvenOnPrimeLayer χ σ hχc ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        (∀ x, f x = χ.idealLayerExt A ρ x + χ x) ∧ (∀ x, g x = χ x) ∧
        Continuous (χ : S → ℂ) ∧ Continuous (χ.idealLayerExt A ρ) ∧
        Continuous A ∧ Continuous ρ) ∨
      (∃ χ : S →ₙ* ℂ, (χ : S → ℂ) ≠ 0 ∧ ¬IsEvenUnder σ (χ : S → ℂ) ∧
        (∀ x, f x = (χ x + χ (σ x)) / 2) ∧ ((∀ x, g x = χ x) ∨ (∀ x, g x = χ (σ x))) ∧
        Continuous (χ : S → ℂ) ∧ Continuous (fun x ↦ χ (σ x)))) := by
  obtain ⟨hg, hcases⟩ := h.continuous_phi_cases hσ hf
  refine ⟨hg, ?_⟩
  rcases hcases with c1 | c2 | c3 | c4 | c5 |
      ⟨χ, ϕ, hχ, hχe, hϕ0, hϕe, hϕ, hfeq, hgeq, hχc_cont, hϕc_cont⟩ |
      ⟨χ, ϕ, hχ, hχe, hϕ0, hϕe, hϕ, hfeq, hgeq, hχc_cont, hϕc_cont⟩ |
      c8
  · exact Or.inl c1
  · exact Or.inr (Or.inl c2)
  · exact Or.inr (Or.inr (Or.inl c3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl c4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c5))))
  · have hχc : χ.comp σ.toMulHom = χ := (comp_toMulHom_eq_iff_isEvenUnder σ χ).mpr hχe
    obtain ⟨A, ρ, hA, hρ, hII, rfl⟩ := exists_idealLayerExt_of_mul_add_eq hϕ
    obtain ⟨hAe, hρe⟩ := (isEvenUnder_idealLayerExt_iff hχc).mp hϕe
    obtain ⟨hAc, hρc⟩ := MulHom.continuous_of_continuous_idealLayerExt hϕc_cont hχc_cont
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨χ, hχc, A, ρ, hχ, hA, hAe, hρ, hρe, hII, (MulHom.idealLayerExt_ne_zero_iff χ A ρ).mp hϕ0,
        hfeq, hgeq, hχc_cont, hϕc_cont, hAc, hρc⟩)))))
  · have hχc : χ.comp σ.toMulHom = χ := (comp_toMulHom_eq_iff_isEvenUnder σ χ).mpr hχe
    obtain ⟨A, ρ, hA, hρ, hII, rfl⟩ := exists_idealLayerExt_of_mul_add_eq hϕ
    obtain ⟨hAe, hρe⟩ := (isEvenUnder_idealLayerExt_iff hχc).mp hϕe
    obtain ⟨hAc, hρc⟩ := MulHom.continuous_of_continuous_idealLayerExt hϕc_cont hχc_cont
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨χ, hχc, A, ρ, hχ, hA, hAe, hρ, hρe, hII, (MulHom.idealLayerExt_ne_zero_iff χ A ρ).mp hϕ0,
        hfeq, hgeq, hχc_cont, hϕc_cont, hAc, hρc⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c8))))))

end Classification

section Counterexamples

private lemma truncAddThree_not_cases_one_to_five_or_eight
    {σ : TruncAddThree ≃* TruncAddThree} (hσ : σ = MulEquiv.refl TruncAddThree)
    {f g : TruncAddThree → ℂ} (hfz : f TruncAddThree.zero ≠ 0)
    (hli : ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0)
    (hmul_or : (∀ x y, g (x * y) = g x * g y) ∨
      (∀ x y, ((2 : ℂ) • f - g) (x * y) = ((2 : ℂ) • f - g) x * ((2 : ℂ) • f - g) y))
    (hbad : (f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddThree), f z = 0) ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddThree), f z = 0) ∧ ∀ x, g x = 2 * f x) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (β : ℂ), (χ : TruncAddThree → ℂ) ≠ 0 ∧
        IsEvenUnder σ (χ : TruncAddThree → ℂ) ∧ β ≠ 0 ∧ β ≠ 1 / 2 ∧
        (∀ x, f x = β ^ 2 / (2 * β - 1) * χ x) ∧ (∀ x, g x = β * χ x)) ∨
      (∃ (χ₁ χ₂ : TruncAddThree →ₙ* ℂ) (c₁ : ℂ),
        (χ₁ : TruncAddThree → ℂ) ≠ 0 ∧ (χ₂ : TruncAddThree → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
        IsEvenUnder σ (χ₁ : TruncAddThree → ℂ) ∧ IsEvenUnder σ (χ₂ : TruncAddThree → ℂ) ∧
        c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
        (∀ x, f x = (χ₁ x + χ₂ x) / 2 + (c₁ ^ 2 + 1) / (2 * c₁) * ((χ₁ x - χ₂ x) / 2)) ∧
        (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2))) ∨
      (∃ χ : TruncAddThree →ₙ* ℂ, (χ : TruncAddThree → ℂ) ≠ 0 ∧
        ¬IsEvenUnder σ (χ : TruncAddThree → ℂ) ∧
        (∀ x, f x = (χ x + χ (σ x)) / 2) ∧ ((∀ x, g x = χ x) ∨ (∀ x, g x = χ (σ x))))) :
    False := by
  subst hσ
  have hz_sq : TruncAddThree.zero ∈ sqSet (Set.univ : Set TruncAddThree) :=
    ⟨TruncAddThree.zero, trivial, TruncAddThree.zero, trivial, TruncAddThree.zero_mul _⟩
  rcases hbad with ⟨hf0, _⟩ | ⟨_, hsq, _⟩ | ⟨_, hsq, _⟩ |
      ⟨χ, β, _, _, hβ0, hβh, hfeq, hgeq⟩ |
      ⟨χ₁, χ₂, c₁, h₁, h₂, hne, _, _, hc₁0, hc₁m1, hc₁1, hfeq, hgeq⟩ |
      ⟨χ, _, hχne, _, _⟩
  · exact hfz (by simp [hf0])
  · exact hfz (hsq _ hz_sq)
  · exact hfz (hsq _ hz_sq)
  · have h2β : 2 * β - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hβh (by linear_combination h / 2)
    have h0 := hli (2 * β - 1) (-β) (funext fun x ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hfeq x, hgeq x]
      field_simp [h2β]; ring)
    exact hβ0 (neg_eq_zero.mp h0.2)
  · have hdisj := (isCosineSineDiff_cases_disjoint (f := f) (g := g)).2.2.1
      χ₁ χ₂ c₁ h₁ h₂ hne hc₁0 hc₁m1 hc₁1 hfeq hgeq
    exact hmul_or.elim hdisj.2.2.1 hdisj.2.2.2
  · exact hχne ((isEvenUnder_iff _ (χ : TruncAddThree → ℂ)).mpr fun _ ↦ rfl)

private lemma truncAddThree_indicatorChar_not_nonzero_additive
    {χ : TruncAddThree →ₙ* ℂ} {A : ↥χ.nonNullSubsemigroup → ℂ}
    (hA : IsAdditive A) (hAne : A ≠ 0) (heq : ∀ x, χ x = TruncAddThree.indicatorChar x) :
    False := by
  obtain rfl : χ = TruncAddThree.indicatorChar := MulHom.ext heq
  exact hAne (TruncAddThree.eq_zero_of_isAdditive_on_nonNull hA)

private lemma truncAddThree_not_literal_vi_of_eq_indicator
    {σ : TruncAddThree ≃* TruncAddThree} (hσ : σ = MulEquiv.refl TruncAddThree)
    {f g : TruncAddThree → ℂ} (hfz : f TruncAddThree.zero ≠ 0)
    (hli : ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0)
    (h2fg_eq : ∀ x, ((2 : ℂ) • f - g) x = TruncAddThree.indicatorChar x)
    (hbad : (f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddThree), f z = 0) ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddThree), f z = 0) ∧ ∀ x, g x = 2 * f x) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (β : ℂ), (χ : TruncAddThree → ℂ) ≠ 0 ∧
        IsEvenUnder σ (χ : TruncAddThree → ℂ) ∧ β ≠ 0 ∧ β ≠ 1 / 2 ∧
        (∀ x, f x = β ^ 2 / (2 * β - 1) * χ x) ∧ (∀ x, g x = β * χ x)) ∨
      (∃ (χ₁ χ₂ : TruncAddThree →ₙ* ℂ) (c₁ : ℂ),
        (χ₁ : TruncAddThree → ℂ) ≠ 0 ∧ (χ₂ : TruncAddThree → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
        IsEvenUnder σ (χ₁ : TruncAddThree → ℂ) ∧ IsEvenUnder σ (χ₂ : TruncAddThree → ℂ) ∧
        c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
        (∀ x, f x = (χ₁ x + χ₂ x) / 2 + (c₁ ^ 2 + 1) / (2 * c₁) * ((χ₁ x - χ₂ x) / 2)) ∧
        (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2))) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : TruncAddThree → ℂ) ≠ 0 ∧ IsAdditive A ∧ A ≠ 0 ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        (∀ x, f x = (1 / 2 : ℂ) * χ.idealLayerExt A ρ x + χ x) ∧
        (∀ x, g x = χ.idealLayerExt A ρ x + χ x)) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : TruncAddThree → ℂ) ≠ 0 ∧ IsAdditive A ∧ A ≠ 0 ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        (∀ x, f x = χ.idealLayerExt A ρ x + χ x) ∧ (∀ x, g x = χ x)) ∨
      (∃ χ : TruncAddThree →ₙ* ℂ, (χ : TruncAddThree → ℂ) ≠ 0 ∧
        ¬IsEvenUnder σ (χ : TruncAddThree → ℂ) ∧
        (∀ x, f x = (χ x + χ (σ x)) / 2) ∧ ((∀ x, g x = χ x) ∨ (∀ x, g x = χ (σ x))))) :
    False := by
  have h2fg_mul : ∀ x y,
      ((2 : ℂ) • f - g) (x * y) = ((2 : ℂ) • f - g) x * ((2 : ℂ) • f - g) y := fun x y ↦ by
    simp only [h2fg_eq, map_mul]
  rcases hbad with c1 | c2 | c3 | c4 | c5 |
      ⟨χ, _, A, ρ, _, hA, hAne, _, _, _, _, hfeq, hgeq⟩ |
      ⟨χ, _, A, ρ, hχ0, hA, _, _, hρ, _, hII, hfeq, hgeq⟩ | c8
  · exact truncAddThree_not_cases_one_to_five_or_eight hσ hfz hli (Or.inr h2fg_mul) (Or.inl c1)
  · exact truncAddThree_not_cases_one_to_five_or_eight hσ hfz hli (Or.inr h2fg_mul)
      (Or.inr (Or.inl c2))
  · exact truncAddThree_not_cases_one_to_five_or_eight hσ hfz hli (Or.inr h2fg_mul)
      (Or.inr (Or.inr (Or.inl c3)))
  · exact truncAddThree_not_cases_one_to_five_or_eight hσ hfz hli (Or.inr h2fg_mul)
      (Or.inr (Or.inr (Or.inr (Or.inl c4))))
  · exact truncAddThree_not_cases_one_to_five_or_eight hσ hfz hli (Or.inr h2fg_mul)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c5)))))
  · exact truncAddThree_indicatorChar_not_nonzero_additive hA hAne fun x ↦ by
      rw [← h2fg_eq x]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hfeq x, hgeq x]; ring
  · by_cases hne : A ≠ 0 ∨ ρ ≠ 0
    · exact ((isCosineSineDiff_cases_disjoint (f := f) (g := g)).2.2.2.2 χ (χ.idealLayerExt A ρ)
        hχ0 ((MulHom.idealLayerExt_ne_zero_iff χ A ρ).mpr hne)
        (MulHom.idealLayerExt_mul_eq_iff.mpr ⟨hA, hρ, hII⟩) hfeq hgeq).2.2.2 h2fg_mul
    · push Not at hne
      have hf_eq_g : f = g := funext fun x ↦ by
        rw [hfeq x, hgeq x, hne.1, hne.2, MulHom.idealLayerExt_zero_zero]; simp
      exact one_ne_zero (hli 1 (-1) (by simp [hf_eq_g])).1
  · exact truncAddThree_not_cases_one_to_five_or_eight hσ hfz hli (Or.inr h2fg_mul)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c8)))))

private lemma truncAddThree_not_literal_vii_of_eq_indicator
    {σ : TruncAddThree ≃* TruncAddThree} (hσ : σ = MulEquiv.refl TruncAddThree)
    {f g : TruncAddThree → ℂ} (hfz : f TruncAddThree.zero ≠ 0)
    (hli : ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0)
    (hg_eq : ∀ x, g x = TruncAddThree.indicatorChar x)
    (hbad : (f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddThree), f z = 0) ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddThree), f z = 0) ∧ ∀ x, g x = 2 * f x) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (β : ℂ), (χ : TruncAddThree → ℂ) ≠ 0 ∧
        IsEvenUnder σ (χ : TruncAddThree → ℂ) ∧ β ≠ 0 ∧ β ≠ 1 / 2 ∧
        (∀ x, f x = β ^ 2 / (2 * β - 1) * χ x) ∧ (∀ x, g x = β * χ x)) ∨
      (∃ (χ₁ χ₂ : TruncAddThree →ₙ* ℂ) (c₁ : ℂ),
        (χ₁ : TruncAddThree → ℂ) ≠ 0 ∧ (χ₂ : TruncAddThree → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
        IsEvenUnder σ (χ₁ : TruncAddThree → ℂ) ∧ IsEvenUnder σ (χ₂ : TruncAddThree → ℂ) ∧
        c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
        (∀ x, f x = (χ₁ x + χ₂ x) / 2 + (c₁ ^ 2 + 1) / (2 * c₁) * ((χ₁ x - χ₂ x) / 2)) ∧
        (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2))) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : TruncAddThree → ℂ) ≠ 0 ∧ IsAdditive A ∧ A ≠ 0 ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        (∀ x, f x = (1 / 2 : ℂ) * χ.idealLayerExt A ρ x + χ x) ∧
        (∀ x, g x = χ.idealLayerExt A ρ x + χ x)) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : TruncAddThree → ℂ) ≠ 0 ∧ IsAdditive A ∧ A ≠ 0 ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        (∀ x, f x = χ.idealLayerExt A ρ x + χ x) ∧ (∀ x, g x = χ x)) ∨
      (∃ χ : TruncAddThree →ₙ* ℂ, (χ : TruncAddThree → ℂ) ≠ 0 ∧
        ¬IsEvenUnder σ (χ : TruncAddThree → ℂ) ∧
        (∀ x, f x = (χ x + χ (σ x)) / 2) ∧ ((∀ x, g x = χ x) ∨ (∀ x, g x = χ (σ x))))) :
    False := by
  have hg_mul : ∀ x y, g (x * y) = g x * g y := fun x y ↦ by simp only [hg_eq, map_mul]
  rcases hbad with c1 | c2 | c3 | c4 | c5 |
      ⟨χ, _, A, ρ, hχ0, hA, _, _, hρ, _, hII, hfeq, hgeq⟩ |
      ⟨χ, _, A, ρ, _, hA, hAne, _, _, _, _, _, hgeq⟩ | c8
  · exact truncAddThree_not_cases_one_to_five_or_eight hσ hfz hli (Or.inl hg_mul) (Or.inl c1)
  · exact truncAddThree_not_cases_one_to_five_or_eight hσ hfz hli (Or.inl hg_mul)
      (Or.inr (Or.inl c2))
  · exact truncAddThree_not_cases_one_to_five_or_eight hσ hfz hli (Or.inl hg_mul)
      (Or.inr (Or.inr (Or.inl c3)))
  · exact truncAddThree_not_cases_one_to_five_or_eight hσ hfz hli (Or.inl hg_mul)
      (Or.inr (Or.inr (Or.inr (Or.inl c4))))
  · exact truncAddThree_not_cases_one_to_five_or_eight hσ hfz hli (Or.inl hg_mul)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c5)))))
  · by_cases hne : A ≠ 0 ∨ ρ ≠ 0
    · exact ((isCosineSineDiff_cases_disjoint (f := f) (g := g)).2.2.2.1 χ (χ.idealLayerExt A ρ)
        hχ0 ((MulHom.idealLayerExt_ne_zero_iff χ A ρ).mpr hne)
        (MulHom.idealLayerExt_mul_eq_iff.mpr ⟨hA, hρ, hII⟩) hfeq hgeq).2.2.1 hg_mul
    · push Not at hne
      have hf_eq_g : f = g := funext fun x ↦ by
        rw [hfeq x, hgeq x, hne.1, hne.2, MulHom.idealLayerExt_zero_zero]; simp
      exact one_ne_zero (hli 1 (-1) (by simp [hf_eq_g])).1
  · exact truncAddThree_indicatorChar_not_nonzero_additive hA hAne fun x ↦
      (hgeq x).symm.trans (hg_eq x)
  · exact truncAddThree_not_cases_one_to_five_or_eight hσ hfz hli (Or.inl hg_mul)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c8)))))

/-- Counterexample in family `(6)` on `Semigroup.TruncAddThree` with `σ = MulEquiv.refl`:
`(f, g)` solves `IsCosineSineDiffInv σ f g`, yet all cases `(1)`–`(5)`, `(8)`, and the literal
cases `(6)`–`(7)` requiring `A ≠ 0` fail (here `A = 0` and `ρ = 1`). -/
theorem truncAddThree_isCosineSineDiffInv_family_vi_not_nonzero_additive :
    let σ : TruncAddThree ≃* TruncAddThree := MulEquiv.refl TruncAddThree
    let f : TruncAddThree → ℂ := fun x ↦
      (1 / 2 : ℂ) * TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x +
        TruncAddThree.indicatorChar x
    let g : TruncAddThree → ℂ := fun x ↦
      TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x +
        TruncAddThree.indicatorChar x
    Function.Involutive σ ∧
    IsCosineSineDiffInv σ f g ∧
    ¬((f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddThree), f z = 0) ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddThree), f z = 0) ∧ ∀ x, g x = 2 * f x) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (β : ℂ), (χ : TruncAddThree → ℂ) ≠ 0 ∧
        IsEvenUnder σ (χ : TruncAddThree → ℂ) ∧ β ≠ 0 ∧ β ≠ 1 / 2 ∧
        (∀ x, f x = β ^ 2 / (2 * β - 1) * χ x) ∧ (∀ x, g x = β * χ x)) ∨
      (∃ (χ₁ χ₂ : TruncAddThree →ₙ* ℂ) (c₁ : ℂ),
        (χ₁ : TruncAddThree → ℂ) ≠ 0 ∧ (χ₂ : TruncAddThree → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
        IsEvenUnder σ (χ₁ : TruncAddThree → ℂ) ∧ IsEvenUnder σ (χ₂ : TruncAddThree → ℂ) ∧
        c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
        (∀ x, f x = (χ₁ x + χ₂ x) / 2 + (c₁ ^ 2 + 1) / (2 * c₁) * ((χ₁ x - χ₂ x) / 2)) ∧
        (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2))) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : TruncAddThree → ℂ) ≠ 0 ∧ IsAdditive A ∧ A ≠ 0 ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        (∀ x, f x = (1 / 2 : ℂ) * χ.idealLayerExt A ρ x + χ x) ∧
        (∀ x, g x = χ.idealLayerExt A ρ x + χ x)) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : TruncAddThree → ℂ) ≠ 0 ∧ IsAdditive A ∧ A ≠ 0 ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        (∀ x, f x = χ.idealLayerExt A ρ x + χ x) ∧ (∀ x, g x = χ x)) ∨
      (∃ χ : TruncAddThree →ₙ* ℂ, (χ : TruncAddThree → ℂ) ≠ 0 ∧
        ¬IsEvenUnder σ (χ : TruncAddThree → ℂ) ∧
        (∀ x, f x = (χ x + χ (σ x)) / 2) ∧ ((∀ x, g x = χ x) ∨ (∀ x, g x = χ (σ x))))) := by
  intro σ f g
  have hzero_nn : TruncAddThree.zero ∈ TruncAddThree.indicatorChar.nonNullSubsemigroup := by
    rw [MulHom.mem_nonNullSubsemigroup_iff, TruncAddThree.indicatorChar_zero]; exact one_ne_zero
  have hone_p : TruncAddThree.one ∈ TruncAddThree.indicatorChar.primeLayer := by
    rw [TruncAddThree.primeLayer_indicatorChar]; rfl
  have hf0 : f TruncAddThree.zero = 1 := by
    dsimp only [f]
    rw [MulHom.idealLayerExt_of_mem_nonNull _ _ _ hzero_nn, TruncAddThree.indicatorChar_zero]
    norm_num
  have hf1 : f TruncAddThree.one = 1 / 2 := by
    dsimp only [f]
    rw [MulHom.idealLayerExt_of_mem_primeLayer _ _ _ hone_p, TruncAddThree.indicatorChar_one]
    norm_num
  have hg0 : g TruncAddThree.zero = 1 := by
    dsimp only [g]
    rw [MulHom.idealLayerExt_of_mem_nonNull _ _ _ hzero_nn, TruncAddThree.indicatorChar_zero]
    norm_num
  have hg1 : g TruncAddThree.one = 1 := by
    dsimp only [g]
    rw [MulHom.idealLayerExt_of_mem_primeLayer _ _ _ hone_p, TruncAddThree.indicatorChar_one]
    norm_num
  have hli : ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have e0 := congrFun hab TruncAddThree.zero
    have e1 := congrFun hab TruncAddThree.one
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hf0, hf1, hg0, hg1]
      at e0 e1
    exact ⟨by linear_combination 2 * (e0 - e1), by linear_combination 2 * e1 - e0⟩
  exact ⟨fun _ ↦ rfl, truncAddThree_isCosineSineDiff_family_vi,
    truncAddThree_not_literal_vi_of_eq_indicator rfl (by rw [hf0]; exact one_ne_zero) hli fun x ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f, g]; ring⟩

/-- Counterexample in family `(7)` on `Semigroup.TruncAddThree` with `σ = MulEquiv.refl`:
`(f, g)` solves `IsCosineSineDiffInv σ f g`, yet all cases `(1)`–`(5)`, `(8)`, and the literal
cases `(6)`–`(7)` requiring `A ≠ 0` fail (here `A = 0` and `ρ = 1`). -/
theorem truncAddThree_isCosineSineDiffInv_family_vii_not_nonzero_additive :
    let σ : TruncAddThree ≃* TruncAddThree := MulEquiv.refl TruncAddThree
    let f : TruncAddThree → ℂ := fun x ↦
      TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x +
        TruncAddThree.indicatorChar x
    let g : TruncAddThree → ℂ := TruncAddThree.indicatorChar
    Function.Involutive σ ∧
    IsCosineSineDiffInv σ f g ∧
    ¬((f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddThree), f z = 0) ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddThree), f z = 0) ∧ ∀ x, g x = 2 * f x) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (β : ℂ), (χ : TruncAddThree → ℂ) ≠ 0 ∧
        IsEvenUnder σ (χ : TruncAddThree → ℂ) ∧ β ≠ 0 ∧ β ≠ 1 / 2 ∧
        (∀ x, f x = β ^ 2 / (2 * β - 1) * χ x) ∧ (∀ x, g x = β * χ x)) ∨
      (∃ (χ₁ χ₂ : TruncAddThree →ₙ* ℂ) (c₁ : ℂ),
        (χ₁ : TruncAddThree → ℂ) ≠ 0 ∧ (χ₂ : TruncAddThree → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
        IsEvenUnder σ (χ₁ : TruncAddThree → ℂ) ∧ IsEvenUnder σ (χ₂ : TruncAddThree → ℂ) ∧
        c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
        (∀ x, f x = (χ₁ x + χ₂ x) / 2 + (c₁ ^ 2 + 1) / (2 * c₁) * ((χ₁ x - χ₂ x) / 2)) ∧
        (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2))) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : TruncAddThree → ℂ) ≠ 0 ∧ IsAdditive A ∧ A ≠ 0 ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        (∀ x, f x = (1 / 2 : ℂ) * χ.idealLayerExt A ρ x + χ x) ∧
        (∀ x, g x = χ.idealLayerExt A ρ x + χ x)) ∨
      (∃ (χ : TruncAddThree →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : TruncAddThree → ℂ) ≠ 0 ∧ IsAdditive A ∧ A ≠ 0 ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        (∀ x, f x = χ.idealLayerExt A ρ x + χ x) ∧ (∀ x, g x = χ x)) ∨
      (∃ χ : TruncAddThree →ₙ* ℂ, (χ : TruncAddThree → ℂ) ≠ 0 ∧
        ¬IsEvenUnder σ (χ : TruncAddThree → ℂ) ∧
        (∀ x, f x = (χ x + χ (σ x)) / 2) ∧ ((∀ x, g x = χ x) ∨ (∀ x, g x = χ (σ x))))) := by
  intro σ f g
  have hzero_nn : TruncAddThree.zero ∈ TruncAddThree.indicatorChar.nonNullSubsemigroup := by
    rw [MulHom.mem_nonNullSubsemigroup_iff, TruncAddThree.indicatorChar_zero]; exact one_ne_zero
  have hone_p : TruncAddThree.one ∈ TruncAddThree.indicatorChar.primeLayer := by
    rw [TruncAddThree.primeLayer_indicatorChar]; rfl
  have hf0 : f TruncAddThree.zero = 1 := by
    dsimp only [f]
    rw [MulHom.idealLayerExt_of_mem_nonNull _ _ _ hzero_nn, TruncAddThree.indicatorChar_zero]
    norm_num
  have hf1 : f TruncAddThree.one = 1 := by
    dsimp only [f]
    rw [MulHom.idealLayerExt_of_mem_primeLayer _ _ _ hone_p, TruncAddThree.indicatorChar_one]
    norm_num
  have hg0 : g TruncAddThree.zero = 1 := TruncAddThree.indicatorChar_zero
  have hg1 : g TruncAddThree.one = 0 := TruncAddThree.indicatorChar_one
  have hli : ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have e0 := congrFun hab TruncAddThree.zero
    have e1 := congrFun hab TruncAddThree.one
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hf0, hf1, hg0, hg1]
      at e0 e1
    exact ⟨by linear_combination e1, by linear_combination e0 - e1⟩
  exact ⟨fun _ ↦ rfl, truncAddThree_isCosineSineDiff_family_vii,
    truncAddThree_not_literal_vii_of_eq_indicator rfl (by rw [hf0]; exact one_ne_zero) hli
      fun _ ↦ rfl⟩

/-- Case (6) witness first component `(1 / 2) * indicatorChar.idealLayerExt 0 1 + indicatorChar`
on `Semigroup.TruncAddThree`. -/
noncomputable def truncAddThreeCase6F : TruncAddThree → ℂ := fun x ↦
  (1 / 2 : ℂ) * TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x +
    TruncAddThree.indicatorChar x

theorem truncAddThreeCase6F_def :
    truncAddThreeCase6F = fun x ↦
      (1 / 2 : ℂ) * TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x +
        TruncAddThree.indicatorChar x :=
  rfl

@[simp, grind =] theorem truncAddThreeCase6F_apply (x : TruncAddThree) :
    truncAddThreeCase6F x =
      (1 / 2 : ℂ) * TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x +
        TruncAddThree.indicatorChar x :=
  rfl

/-- Case (6) witness second component / Case (7) witness first component
`indicatorChar.idealLayerExt 0 1 + indicatorChar` on `Semigroup.TruncAddThree`. -/
noncomputable def truncAddThreeCase6G : TruncAddThree → ℂ := fun x ↦
  TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x +
    TruncAddThree.indicatorChar x

theorem truncAddThreeCase6G_def :
    truncAddThreeCase6G = fun x ↦
      TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x +
        TruncAddThree.indicatorChar x :=
  rfl

@[simp, grind =] theorem truncAddThreeCase6G_apply (x : TruncAddThree) :
    truncAddThreeCase6G x =
      TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x +
        TruncAddThree.indicatorChar x :=
  rfl

/-- Non-degenerate Case (6) witness on `Semigroup.TruncAddThree` with identity involution:
`(truncAddThreeCase6F, truncAddThreeCase6G)` satisfies `IsCosineSineDiffInv`. -/
theorem isCosineSineDiffInv_truncAddThree_case6 :
    IsCosineSineDiffInv (MulEquiv.refl TruncAddThree) truncAddThreeCase6F
      truncAddThreeCase6G :=
  truncAddThree_isCosineSineDiffInv_family_vi_not_nonzero_additive.2.1

/-- Non-degenerate Case (7) witness on `Semigroup.TruncAddThree` with identity involution:
`(truncAddThreeCase6G, TruncAddThree.indicatorChar)` satisfies `IsCosineSineDiffInv`. -/
theorem isCosineSineDiffInv_truncAddThree_case7 :
    IsCosineSineDiffInv (MulEquiv.refl TruncAddThree) truncAddThreeCase6G
      TruncAddThree.indicatorChar :=
  truncAddThree_isCosineSineDiffInv_family_vii_not_nonzero_additive.2.1

end Counterexamples


end Papers.arxiv_2210_06181

end
