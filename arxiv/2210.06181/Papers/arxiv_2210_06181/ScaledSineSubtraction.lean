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

public import Papers.arxiv_2210_06181.SineSubtraction
public import Papers.arxiv_2210_06181.TruncAddFour

/-!
# Scaled Sine-Subtraction Law with an Involutive Automorphism (`arXiv:2210.06181v1`)

Complete algebraic classification, abelianness off the proportional family, topological continuity
refinement, and `TruncAddFour` counterexample for the scaled sine-subtraction equation
`f (x * σ y) = f x * g y - f y * g x + α * g (x * σ y)` (`α ≠ 0`) on an arbitrary semigroup `S`
equipped with an involutive automorphism `σ : S ≃* S`, proved under standard Lean axioms.

## Main declarations

- `isScaledSineSubInv_iff_cases`: complete six-family classification of `IsScaledSineSubInv σ α f g`
  for an involutive automorphism `σ` and `α ≠ 0`.
- `IsScaledSineSubInv.isAbelian`: abelianness of `f` and `g` off Case (1) (`f ≠ α • g`).
- `IsScaledSineSubInv.continuous_cases`: topological refinement establishing continuity of `χ`,
  `fun x ↦ χ (σ x)`, `A`, and `ρ` in Cases (5)–(6) when `f` and `g` are continuous.
- `truncAddFour_isScaledSineSubInv_not_nonzero_additive`: counterexample on `TruncAddFour` solving
  `IsScaledSineSubInv swapEquiv 1 f g` while failing all six literal families when Case (6)
  requires `A ≠ 0`, together with standalone Case (6) witness definitions `truncAddFourCase6F`
  and `isScaledSineSubInv_truncAddFour`.

## Source correspondence

Corresponds to Section 8 of
`Levi_Civita_with_involutive.tex` (`arXiv:2210.06181v1`).

All declarations in this module live in `namespace Papers.arxiv_2210_06181`.

## Formalization notes

In Section 8 of `arXiv:2210.06181v1`, Case (6) requires the additive map
`A : S \ I_χ → ℂ` to be non-zero, omitting `A = 0` with odd nonzero `ρ : P_χ → ℂ`
(witnessed by `truncAddFour_isScaledSineSubInv_not_nonzero_additive`). Accordingly,
`isScaledSineSubInv_iff_cases` and `IsScaledSineSubInv.continuous_cases` use `(A ≠ 0 ∨ ρ ≠ 0)`.
-/

@[expose] public section

namespace Papers.arxiv_2210_06181

open Semigroup MulHom

section Classification

variable {S : Type*} [Semigroup S]

private lemma ne_zero_of_comp_ne_self {σ : S ≃* S} {χ : S →ₙ* ℂ}
    (h : χ.comp σ.toMulHom ≠ χ) : (χ : S → ℂ) ≠ 0 := fun h0 ↦
  h (MulHom.ext fun x ↦ by
    simp only [MulHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMulHom,
      congrFun h0, Pi.zero_apply])

private lemma sqSet_zero_scaled_iff {α : ℂ} (hα : α ≠ 0) {f g : S → ℂ} :
    ((α⁻¹ • f - g) ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), (α⁻¹ • f - g) z = 0) ∧
        ∃ c : ℂ, ∀ x, g x = c * (α⁻¹ • f - g) x) ↔
      (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∧ f = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧
        ∃ c : ℂ, c ≠ 0 ∧ c ≠ -1 ∧ ∀ x, g x = (c / (α * (1 + c))) * f x) := by
  constructor
  · rintro ⟨hF, hsq, c, hc⟩
    have hf_eq : ∀ x, f x = α * (1 + c) * (α⁻¹ • f - g) x := fun x ↦ by
      have hgx := hc x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hgx ⊢
      calc f x = α * (α⁻¹ * f x - g x) + α * g x := by field_simp [hα]; ring
        _ = α * (α⁻¹ * f x - g x) + α * (c * (α⁻¹ * f x - g x)) :=
          congrArg (α * (α⁻¹ * f x - g x) + α * ·) hgx
        _ = α * (1 + c) * (α⁻¹ * f x - g x) := by ring
    by_cases hcm1 : c = -1
    · refine Or.inl ⟨fun h0 ↦ hF (funext fun x ↦ ?_), fun z hz ↦ ?_, funext fun x ↦ ?_⟩
      · have hgx := hc x
        rw [congrFun h0 x, Pi.zero_apply, hcm1] at hgx
        rw [Pi.zero_apply]; linear_combination hgx
      · rw [hc z, hsq z hz, mul_zero]
      · simp only [Pi.zero_apply, hf_eq x, hcm1]; ring
    · by_cases hc0 : c = 0
      · refine Or.inr (Or.inl ⟨fun h0 ↦ hF (funext fun x ↦ ?_), fun z hz ↦ ?_, funext fun x ↦ ?_⟩)
        · have hfx := hf_eq x
          rw [congrFun h0 x, Pi.zero_apply, hc0, add_zero, mul_one] at hfx
          rw [Pi.zero_apply]; exact (mul_eq_zero.mp hfx.symm).resolve_left hα
        · rw [hf_eq z, hsq z hz, mul_zero]
        · rw [hc x, hc0, zero_mul, Pi.zero_apply]
      · have h1c : 1 + c ≠ 0 := fun h ↦ hcm1 (by linear_combination h)
        have hα1c : α * (1 + c) ≠ 0 := mul_ne_zero hα h1c
        refine Or.inr (Or.inr ⟨fun h0 ↦ hF (funext fun x ↦ ?_), fun z hz ↦ ?_,
          c, hc0, hcm1, fun x ↦ ?_⟩)
        · have hfx := hf_eq x
          rw [congrFun h0 x, Pi.zero_apply] at hfx
          rw [Pi.zero_apply]; exact (mul_eq_zero.mp hfx.symm).resolve_left hα1c
        · rw [hf_eq z, hsq z hz, mul_zero]
        · rw [hf_eq x, hc x]; field_simp [hα, h1c]
  · rintro (⟨hg0, hsqg, rfl⟩ | ⟨hf0, hsqf, rfl⟩ | ⟨hf0, hsqf, c, _, hcm1, hg⟩)
    · refine ⟨fun h0 ↦ hg0 (funext fun x ↦ ?_), fun z hz ↦ ?_, -1, fun x ↦ ?_⟩
      · have hx := congrFun h0 x; simpa using hx
      · simp [hsqg z hz]
      · simp
    · refine ⟨fun h0 ↦ hf0 (funext fun x ↦ ?_), fun z hz ↦ ?_, 0, fun x ↦ ?_⟩
      · have hx := congrFun h0 x
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero] at hx
        exact (mul_eq_zero.mp hx).resolve_left (inv_ne_zero hα)
      · simp [hsqf z hz]
      · simp
    · have h1c : 1 + c ≠ 0 := fun h ↦ hcm1 (by linear_combination h)
      have hF_eq : ∀ x, (α⁻¹ • f - g) x = (1 / (α * (1 + c))) * f x := fun x ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hg x]
        field_simp [hα, h1c]; ring
      have hcoef : 1 / (α * (1 + c)) ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero hα h1c)
      refine ⟨fun h0 ↦ hf0 (funext fun x ↦ ?_), fun z hz ↦ ?_, c, fun x ↦ ?_⟩
      · have hx := congrFun h0 x
        rw [hF_eq x, Pi.zero_apply] at hx
        exact (mul_eq_zero.mp hx).resolve_left hcoef
      · rw [hF_eq z, hsqf z hz, mul_zero]
      · rw [hg x, hF_eq x]; ring

private lemma char_diff_scaled_eq {σ : S ≃* S} {α : ℂ} (hα : α ≠ 0) {f g : S → ℂ}
    {χ : S →ₙ* ℂ} {c₁ c₂ : ℂ}
    (hg : ∀ x, g x = (χ x + χ (σ x)) / 2 + c₂ * (χ x - χ (σ x)) / 2) :
    ((∀ x, (α⁻¹ • f - g) x = c₁ * (χ x - χ (σ x)) / 2) ↔
      (∀ x, f x = α * ((χ x + χ (σ x)) / 2) + α * (c₁ + c₂) * ((χ x - χ (σ x)) / 2))) ∧
    ((∀ x, g x = (χ x + χ (σ x)) / 2 + c₂ * ((χ x - χ (σ x)) / 2))) := by
  refine ⟨⟨fun hF x ↦ ?_, fun hf x ↦ ?_⟩, fun x ↦ by rw [hg x]; ring⟩
  · have hFx := hF x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hFx
    rw [show f x = α * ((α⁻¹ * f x - g x) + g x) by field_simp [hα]; ring, hFx, hg x]
    ring
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hf x, hg x]; field_simp [hα]; ring

private lemma idealLayerExt_scaled_eq {α : ℂ} (hα : α ≠ 0) {f g : S → ℂ}
    {χ : S →ₙ* ℂ} {A : ↥χ.nonNullSubsemigroup → ℂ} {ρ : ↥χ.primeLayer → ℂ} {c : ℂ}
    (hg : ∀ x, g x = χ x + c * χ.idealLayerExt A ρ x) :
    (α⁻¹ • f - g = χ.idealLayerExt A ρ) ↔
      (∀ x, f x = α * χ x + α * (1 + c) * χ.idealLayerExt A ρ x) := by
  refine ⟨fun hF x ↦ ?_, fun hf ↦ funext fun x ↦ ?_⟩
  · have hFx := congrFun hF x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hFx
    rw [show f x = α * ((α⁻¹ * f x - g x) + g x) by field_simp [hα]; ring, hFx, hg x]
    ring
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hf x, hg x]; field_simp [hα]; ring

/-- Complete six-family classification of solutions `(f, g)` of the scaled sine-subtraction
functional equation `f (x * σ y) = f x * g y - f y * g x + α * g (x * σ y)` on an arbitrary
semigroup `S` for an involutive automorphism `σ : S ≃* S` and `α ≠ 0`. -/
theorem isScaledSineSubInv_iff_cases {σ : S ≃* S} (hσ : Function.Involutive σ) {α : ℂ}
    (hα : α ≠ 0) {f g : S → ℂ} :
    IsScaledSineSubInv σ α f g ↔
      (∀ x, f x = α * g x) ∨
      (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∧ f = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧
        ∃ c : ℂ, c ≠ 0 ∧ c ≠ -1 ∧ ∀ x, g x = (c / (α * (1 + c))) * f x) ∨
      (∃ (χ : S →ₙ* ℂ) (c₁ c₂ : ℂ), χ.comp σ.toMulHom ≠ χ ∧ c₁ ≠ 0 ∧
        (∀ x, f x = α * ((χ x + χ (σ x)) / 2) + α * (c₁ + c₂) * ((χ x - χ (σ x)) / 2)) ∧
        (∀ x, g x = (χ x + χ (σ x)) / 2 + c₂ * ((χ x - χ (σ x)) / 2))) ∨
      (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ) (c : ℂ)
        (hχc : χ.comp σ.toMulHom = χ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsOddOnNonNull χ σ hχc A ∧
        χ.IsPrimeLayerMultiplier ρ ∧ IsOddOnPrimeLayer χ σ hχc ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        (∀ x, f x = α * χ x + α * (1 + c) * χ.idealLayerExt A ρ x) ∧
        (∀ x, g x = χ x + c * χ.idealLayerExt A ρ x)) := by
  rw [isScaledSineSubInv_iff_isSineSubInv hα, isSineSubInv_iff_cases hσ]
  constructor
  · rintro (hF0 | hsq | ⟨χ, c₁, c₂, _, hcomp, hc₁, hF, hg⟩ |
        ⟨χ, A, ρ, c, hχc, hχ0, hA, hOddA, hρ, hOddρ, hII, hne, hF, hg⟩)
    · refine Or.inl fun x ↦ ?_
      have hx := congrFun hF0 x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
      field_simp [hα] at hx; linear_combination hx
    · rcases (sqSet_zero_scaled_iff hα).mp hsq with h2 | h3 | h4
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · obtain ⟨hiff, hg'⟩ := char_diff_scaled_eq hα hg
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨χ, c₁, c₂, hcomp, hc₁, hiff.mp hF, hg'⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨χ, A, ρ, c, hχc, hχ0, hA, hOddA, hρ,
        hOddρ, hII, hne, (idealLayerExt_scaled_eq hα hg).mp hF, hg⟩))))
  · rintro (h1 | h2 | h3 | h4 | ⟨χ, c₁, c₂, hcomp, hc₁, hf, hg⟩ |
        ⟨χ, A, ρ, c, hχc, hχ0, hA, hOddA, hρ, hOddρ, hII, hne, hf, hg⟩)
    · refine Or.inl (funext fun x ↦ ?_)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h1 x]
      field_simp [hα]; ring
    · exact Or.inr (Or.inl ((sqSet_zero_scaled_iff hα).mpr (Or.inl h2)))
    · exact Or.inr (Or.inl ((sqSet_zero_scaled_iff hα).mpr (Or.inr (Or.inl h3))))
    · exact Or.inr (Or.inl ((sqSet_zero_scaled_iff hα).mpr (Or.inr (Or.inr h4))))
    · have hg' : ∀ x, g x = (χ x + χ (σ x)) / 2 + c₂ * (χ x - χ (σ x)) / 2 := fun x ↦ by
        rw [hg x]; ring
      obtain ⟨hiff, _⟩ := char_diff_scaled_eq hα hg'
      exact Or.inr (Or.inr (Or.inl ⟨χ, c₁, c₂, ne_zero_of_comp_ne_self hcomp, hcomp, hc₁,
        hiff.mpr hf, hg'⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨χ, A, ρ, c, hχc, hχ0, hA, hOddA, hρ, hOddρ, hII, hne,
        (idealLayerExt_scaled_eq hα hg).mpr hf, hg⟩))

/-- Every solution `(f, g)` of `IsScaledSineSubInv σ α f g` with an involutive automorphism `σ`,
`α ≠ 0`, and `f ≠ α • g` consists of abelian functions on `S`. -/
theorem IsScaledSineSubInv.isAbelian {σ : S ≃* S} {α : ℂ} {f g : S → ℂ}
    (h : IsScaledSineSubInv σ α f g) (hσ : Function.Involutive σ) (hα : α ≠ 0)
    (hfg : f ≠ α • g) : IsAbelian f ∧ IsAbelian g := by
  have hF : α⁻¹ • f - g ≠ 0 := fun h0 ↦ hfg (funext fun x ↦ by
    have hx := congrFun h0 x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    field_simp [hα] at hx; linear_combination hx)
  obtain ⟨hFab, hgab⟩ := ((isScaledSineSubInv_iff_isSineSubInv hα).mp h).isAbelian hσ hF
  have hfeq : f = α • ((α⁻¹ • f - g) + g) := funext fun x ↦ by
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hα]; ring
  exact ⟨hfeq ▸ (hFab.add hgab).smul α, hgab⟩

section Continuity

variable [TopologicalSpace S] [ContinuousMul S]

/-- Topological refinement of `Semigroup.isScaledSineSubInv_iff_cases`: on a topological semigroup,
when `(f, g)` satisfies `IsScaledSineSubInv σ α f g` with `σ` involutive, `α ≠ 0`, and both `f`
and `g` continuous, all characters `χ`, `fun x ↦ χ (σ x)`, and ideal-layer profiles `A`, `ρ` in
Cases (5)–(6) are continuous. -/
theorem IsScaledSineSubInv.continuous_cases {σ : S ≃* S} {α : ℂ} {f g : S → ℂ}
    (h : IsScaledSineSubInv σ α f g) (hσ : Function.Involutive σ) (hα : α ≠ 0)
    (hf : Continuous f) (hg : Continuous g) :
    (∀ x, f x = α * g x) ∨
    (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∧ f = 0) ∨
    (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ g = 0) ∨
    (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧
      ∃ c : ℂ, c ≠ 0 ∧ c ≠ -1 ∧ ∀ x, g x = (c / (α * (1 + c))) * f x) ∨
    (∃ (χ : S →ₙ* ℂ) (c₁ c₂ : ℂ), χ.comp σ.toMulHom ≠ χ ∧ c₁ ≠ 0 ∧
      (∀ x, f x = α * ((χ x + χ (σ x)) / 2) + α * (c₁ + c₂) * ((χ x - χ (σ x)) / 2)) ∧
      (∀ x, g x = (χ x + χ (σ x)) / 2 + c₂ * ((χ x - χ (σ x)) / 2)) ∧
      Continuous (χ : S → ℂ) ∧ Continuous (fun x ↦ χ (σ x))) ∨
    (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ) (c : ℂ)
      (hχc : χ.comp σ.toMulHom = χ),
      (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsOddOnNonNull χ σ hχc A ∧
      χ.IsPrimeLayerMultiplier ρ ∧ IsOddOnPrimeLayer χ σ hχc ρ ∧
      χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
      (∀ x, f x = α * χ x + α * (1 + c) * χ.idealLayerExt A ρ x) ∧
      (∀ x, g x = χ x + c * χ.idealLayerExt A ρ x) ∧
      Continuous (χ : S → ℂ) ∧ Continuous (fun x ↦ χ (σ x)) ∧ Continuous A ∧ Continuous ρ) := by
  by_cases hF : α⁻¹ • f - g = 0
  · refine Or.inl fun x ↦ ?_
    have hx := congrFun hF x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    field_simp [hα] at hx; linear_combination hx
  · have hFc : Continuous (α⁻¹ • f - g) := (continuous_const.mul hf).sub hg
    have hsin := (isScaledSineSubInv_iff_isSineSubInv hα).mp h
    rcases (hsin.continuous_cases hσ hF hFc).2 with
        hsq | ⟨χ, c₁, c₂, _, hcomp, hc₁, hFeq, hgeq, hχc, hχσc⟩ |
        ⟨χ, A, ρ, c, hχc, hχ0, hA, hOddA, hρ, hOddρ, hII, hne, hFeq, hgeq,
          hχcont, hχσcont, hAc, hρc⟩
    · rcases (sqSet_zero_scaled_iff hα).mp hsq with h2 | h3 | h4
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · obtain ⟨hiff, hg'⟩ := char_diff_scaled_eq hα hgeq
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨χ, c₁, c₂, hcomp, hc₁, hiff.mp hFeq, hg', hχc, hχσc⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨χ, A, ρ, c, hχc, hχ0, hA, hOddA, hρ, hOddρ, hII, hne,
          (idealLayerExt_scaled_eq hα hgeq).mp hFeq, hgeq, hχcont, hχσcont, hAc, hρc⟩))))

end Continuity

end Classification

section Counterexample


/-- Counterexample on `Semigroup.TruncAddFour` showing that Case (6) of `\label{Appli2}` in
`arXiv:2210.06181v1` cannot require `A ≠ 0`: with `σ = TruncAddFour.swapEquiv`, `α = 1`,
`f = indicatorChar + indicatorChar.idealLayerExt 0 oddPrimeProfile` (`1_e + 1_p - 1_q`), and
`g = indicatorChar`, `(f, g)` solves `IsScaledSineSubInv σ 1 f g` while failing all six literal
families when Case (6) requires `A ≠ 0`. -/
theorem truncAddFour_isScaledSineSubInv_not_nonzero_additive :
    let σ : TruncAddFour ≃* TruncAddFour := TruncAddFour.swapEquiv
    let f : TruncAddFour → ℂ :=
      (TruncAddFour.indicatorChar : TruncAddFour → ℂ) +
        TruncAddFour.indicatorChar.idealLayerExt 0 TruncAddFour.oddPrimeProfile
    let g : TruncAddFour → ℂ := TruncAddFour.indicatorChar
    Function.Involutive σ ∧
      IsScaledSineSubInv σ 1 f g ∧
      ¬ ((∀ x, f x = 1 * g x) ∨
        (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddFour), g z = 0) ∧ f = 0) ∨
        (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddFour), f z = 0) ∧ g = 0) ∨
        (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddFour), f z = 0) ∧
          ∃ c : ℂ, c ≠ 0 ∧ c ≠ -1 ∧ ∀ x, g x = (c / (1 * (1 + c))) * f x) ∨
        (∃ (χ : TruncAddFour →ₙ* ℂ) (c₁ c₂ : ℂ), χ.comp σ.toMulHom ≠ χ ∧ c₁ ≠ 0 ∧
          (∀ x, f x = 1 * ((χ x + χ (σ x)) / 2) + 1 * (c₁ + c₂) * ((χ x - χ (σ x)) / 2)) ∧
          (∀ x, g x = (χ x + χ (σ x)) / 2 + c₂ * ((χ x - χ (σ x)) / 2))) ∨
        (∃ (χ : TruncAddFour →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ)
            (ρ : ↥χ.primeLayer → ℂ) (c : ℂ) (hχc : χ.comp σ.toMulHom = χ),
          (χ : TruncAddFour → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsOddOnNonNull χ σ hχc A ∧
          χ.IsPrimeLayerMultiplier ρ ∧ IsOddOnPrimeLayer χ σ hχc ρ ∧
          χ.IsNonPrimeAnnihilated ρ ∧ A ≠ 0 ∧
          (∀ x, f x = 1 * χ x + 1 * (1 + c) * χ.idealLayerExt A ρ x) ∧
          (∀ x, g x = χ x + c * χ.idealLayerExt A ρ x))) := by
  intro σ f g
  have hsol : IsScaledSineSubInv σ 1 f g := by
    refine (isScaledSineSubInv_iff_cases TruncAddFour.swapEquiv_involutive one_ne_zero).mpr ?_
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨TruncAddFour.indicatorChar, 0, TruncAddFour.oddPrimeProfile, 0,
        TruncAddFour.indicatorChar_comp_swapEquiv, TruncAddFour.indicatorChar_ne_zero,
        isAdditive_zero, ?_, TruncAddFour.isPrimeLayerMultiplier_oddPrimeProfile,
        TruncAddFour.isOddOnPrimeLayer_oddPrimeProfile,
        TruncAddFour.isNonPrimeAnnihilated_oddPrimeProfile,
        Or.inr TruncAddFour.oddPrimeProfile_ne_zero, fun x ↦ ?_, fun x ↦ ?_⟩))))
    · rw [isOddOnNonNull_iff]; intro u; simp
    · simp only [f, Pi.add_apply, one_mul, add_zero, mul_one]
    · simp only [g, zero_mul, add_zero]
  have hfp : f TruncAddFour.p = 1 := by
    simp only [f, Pi.add_apply, TruncAddFour.indicatorChar_p, zero_add,
      MulHom.idealLayerExt_of_mem_primeLayer _ _ _ TruncAddFour.p_mem_primeLayer_indicatorChar,
      TruncAddFour.oddPrimeProfile_p]
  have hfe : f TruncAddFour.e = 1 := by
    have he_nn := TruncAddFour.e_mem_nonNullSubsemigroup_indicatorChar
    simp only [f, Pi.add_apply, TruncAddFour.indicatorChar_e,
      MulHom.idealLayerExt_of_mem_nonNull _ _ _ he_nn, Pi.zero_apply, mul_zero, add_zero]
  have hge : g TruncAddFour.e = 1 := TruncAddFour.indicatorChar_e
  have hgp : g TruncAddFour.p = 0 := TruncAddFour.indicatorChar_p
  refine ⟨TruncAddFour.swapEquiv_involutive, hsol, ?_⟩
  rintro (h1 | ⟨_, _, hf0⟩ | ⟨_, _, hg0⟩ | ⟨_, hsq, _⟩ |
      ⟨χ, _, _, hcomp, _⟩ | ⟨χ, A, _, _, _, _, hA, _, _, _, _, hAne, _⟩)
  · have hp := h1 TruncAddFour.p
    rw [hfp, hgp, mul_zero] at hp
    exact one_ne_zero hp
  · have he := congrFun hf0 TruncAddFour.e
    rw [hfe, Pi.zero_apply] at he
    exact one_ne_zero he
  · have he := congrFun hg0 TruncAddFour.e
    rw [hge, Pi.zero_apply] at he
    exact one_ne_zero he
  · have he_sq : TruncAddFour.e ∈ sqSet (Set.univ : Set TruncAddFour) :=
      ⟨TruncAddFour.e, trivial, TruncAddFour.e, trivial, TruncAddFour.e_mul _⟩
    have he := hsq _ he_sq
    rw [hfe] at he
    exact one_ne_zero he
  · exact hcomp (TruncAddFour.comp_swapEquiv χ)
  · exact hAne (TruncAddFour.eq_zero_of_isAdditive_on_nonNull χ hA)

/-- Case (6) witness first component
`indicatorChar + indicatorChar.idealLayerExt 0 oddPrimeProfile` on `TruncAddFour`. -/
noncomputable def truncAddFourCase6F : TruncAddFour → ℂ :=
  (TruncAddFour.indicatorChar : TruncAddFour → ℂ) +
    TruncAddFour.indicatorChar.idealLayerExt 0 TruncAddFour.oddPrimeProfile

theorem truncAddFourCase6F_def :
    truncAddFourCase6F =
      (TruncAddFour.indicatorChar : TruncAddFour → ℂ) +
        TruncAddFour.indicatorChar.idealLayerExt 0 TruncAddFour.oddPrimeProfile :=
  rfl

@[simp, grind =] theorem truncAddFourCase6F_apply (x : TruncAddFour) :
    truncAddFourCase6F x =
      TruncAddFour.indicatorChar x +
        TruncAddFour.indicatorChar.idealLayerExt 0 TruncAddFour.oddPrimeProfile x :=
  rfl

/-- Non-degenerate Case (6) witness on `TruncAddFour` with prime-swap involution and `α = 1`:
`(truncAddFourCase6F, TruncAddFour.indicatorChar)` satisfies `IsScaledSineSubInv`. -/
theorem isScaledSineSubInv_truncAddFour :
    IsScaledSineSubInv TruncAddFour.swapEquiv 1 truncAddFourCase6F
      TruncAddFour.indicatorChar :=
  truncAddFour_isScaledSineSubInv_not_nonzero_additive.2.1

end Counterexample


end Papers.arxiv_2210_06181

end
