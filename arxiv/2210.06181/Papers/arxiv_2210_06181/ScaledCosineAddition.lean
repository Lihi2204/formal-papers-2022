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

/-!
# Scaled Cosine-Addition Law with an Involutive Automorphism (`arXiv:2210.06181v1`)

Complete algebraic classification, abelianness, and automatic continuity under joint continuity of
`(f, g)` for the scaled cosine-addition functional equation
`f (x * σ y) = f x * g y + f y * g x + α * g (x * σ y)` (`α ≠ 0`) on an arbitrary semigroup `S`
with an involutive automorphism `σ : S ≃* S`, formalized under standard Lean axioms.

## Main declarations

- **Classification, abelianness, and topological refinement**: `isScaledCosineAddInv_iff_cases`,
  `IsScaledCosineAddInv.isAbelian`, `IsScaledCosineAddInv.continuous_cases`.

## Source correspondence

Corresponds to Section 7 of
`Levi_Civita_with_involutive.tex` (`arXiv:2210.06181v1`):
`isScaledCosineAddInv_iff_cases`, `IsScaledCosineAddInv.isAbelian`, and
`IsScaledCosineAddInv.continuous_cases`.

All declarations in this module live in `namespace Papers.arxiv_2210_06181`.

## Formalization notes

In Section 7 of `arXiv:2210.06181v1`, three statement discrepancies occur (see
counterexample witnesses in `Papers.arxiv_2210_06181.ScaledCosineAdditionCounterexamples`):
1. Case (5) coefficient: `-α / (2 * c₁)` rather than `-α * (c₁ ^ 2 + 2) / (4 * c₁)`.
2. Case (6) sign: `f = -α * χ` rather than `f = α * χ`.
3. Cases (6)–(7): sharp ideal-layer non-degeneracy `(A ≠ 0 ∨ ρ ≠ 0)` rather than `A ≠ 0`.
-/

@[expose] public section

namespace Papers.arxiv_2210_06181

open Semigroup MulHom

section Classification

private lemma scaled_shift_apply {S : Type*} {α : ℂ} (hα : α ≠ 0) (f g : S → ℂ) (x : S) :
    f x = α * (g x - 2 * ((-2⁻¹ : ℂ) • (α⁻¹ • f - g)) x) := by
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp [hα]; ring

private lemma scaled_case1_iff {S : Type*} {α : ℂ} (hα : α ≠ 0) {f g : S → ℂ} :
    ((-2⁻¹ : ℂ) • (α⁻¹ • f - g) = 0 ∧ g = 0) ↔ (f = 0 ∧ g = 0) := by
  refine ⟨fun ⟨hF, hg⟩ ↦ ⟨funext fun x ↦ ?_, hg⟩, fun ⟨hf, hg⟩ ↦ ⟨funext fun x ↦ ?_, hg⟩⟩
  · have hFx : ((-2⁻¹ : ℂ) • (α⁻¹ • f - g)) x = 0 := congrFun hF x
    rw [scaled_shift_apply hα f g x, hFx, hg, Pi.zero_apply, mul_zero, sub_zero, mul_zero]
  · simp [hf, hg]

private lemma scaled_case2_iff {S : Type*} [Semigroup S] {α : ℂ} (hα : α ≠ 0) {f g : S → ℂ} :
    ((-2⁻¹ : ℂ) • (α⁻¹ • f - g) ≠ 0 ∧
      (∀ z ∈ sqSet (Set.univ : Set S), ((-2⁻¹ : ℂ) • (α⁻¹ • f - g)) z = 0) ∧ g = 0) ↔
    (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ g = 0) := by
  constructor
  · rintro ⟨hF, hsq, rfl⟩
    refine ⟨fun hf0 ↦ hF (by simp [hf0]), fun z hz ↦ ?_, rfl⟩
    have hz' := hsq z hz
    simp only [Pi.smul_apply, smul_eq_mul, sub_zero] at hz'
    have hf0 : α⁻¹ * f z = 0 := (mul_eq_zero.mp hz').resolve_left (by norm_num)
    exact (mul_eq_zero.mp hf0).resolve_left (inv_ne_zero hα)
  · rintro ⟨hf, hsq, rfl⟩
    refine ⟨fun hF0 ↦ hf (funext fun x ↦ ?_), fun z hz ↦ ?_, rfl⟩
    · have hFx := congrFun hF0 x
      rw [scaled_shift_apply hα f 0 x, Pi.zero_apply, hFx]; norm_num
    · simp [hsq z hz]

private lemma scaled_case3_iff {S : Type*} [Semigroup S] {α : ℂ} (hα : α ≠ 0) {f g : S → ℂ} :
    ((-2⁻¹ : ℂ) • (α⁻¹ • f - g) ≠ 0 ∧
      (∀ z ∈ sqSet (Set.univ : Set S), ((-2⁻¹ : ℂ) • (α⁻¹ • f - g)) z = 0) ∧
      ∀ x, g x = 2 * ((-2⁻¹ : ℂ) • (α⁻¹ • f - g)) x) ↔
    (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∧ f = 0) := by
  constructor
  · rintro ⟨hF, hsq, hg⟩
    have hf0 : f = 0 := funext fun x ↦ by
      have hx := hg x; rw [scaled_shift_apply hα f g x, ← hx, sub_self, mul_zero]; rfl
    refine ⟨fun hg0 ↦ hF (funext fun x ↦ ?_), fun z hz ↦ ?_, hf0⟩
    · simp [hf0, hg0]
    · rw [hg z, hsq z hz, mul_zero]
  · rintro ⟨hg, hsq, rfl⟩
    have hF_eq : ∀ x, ((-2⁻¹ : ℂ) • (α⁻¹ • (0 : S → ℂ) - g)) x = (1 / 2 : ℂ) * g x := fun x ↦ by
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]; ring
    refine ⟨fun hF0 ↦ hg (funext fun x ↦ ?_), fun z hz ↦ ?_, fun x ↦ ?_⟩
    · have hx := congrFun hF0 x; rw [hF_eq x] at hx
      exact (mul_eq_zero.mp hx).resolve_left (by norm_num)
    · rw [hF_eq z, hsq z hz, mul_zero]
    · rw [hF_eq x]; ring

private lemma scaled_case4_eq_iff {S : Type*} {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 1 / 2)
    {f g χ : S → ℂ} :
    ((∀ x, ((-2⁻¹ : ℂ) • (α⁻¹ • f - g)) x = β ^ 2 / (2 * β - 1) * χ x) ∧
      (∀ x, g x = β * χ x)) ↔
    ((∀ x, f x = α * β / (1 - 2 * β) * χ x) ∧ (∀ x, g x = β * χ x)) := by
  have h12β : 1 - 2 * β ≠ 0 := sub_ne_zero.mpr fun h ↦ hβ (by linear_combination -h / 2)
  have h2β1 : 2 * β - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hβ (by linear_combination h / 2)
  refine ⟨fun ⟨hF, hg⟩ ↦ ⟨fun x ↦ ?_, hg⟩, fun ⟨hf, hg⟩ ↦ ⟨fun x ↦ ?_, hg⟩⟩
  · rw [scaled_shift_apply hα f g x, hF x, hg x]
    apply mul_right_cancel₀ h2β1
    apply mul_right_cancel₀ h12β
    calc α * (β * χ x - 2 * (β ^ 2 / (2 * β - 1) * χ x)) * (2 * β - 1) * (1 - 2 * β)
        = α * (β * χ x * (2 * β - 1) - 2 * (β ^ 2 / (2 * β - 1) * (2 * β - 1) * χ x)) *
            (1 - 2 * β) := by ring
      _ = α * (β * χ x * (2 * β - 1) - 2 * (β ^ 2 * χ x)) * (1 - 2 * β) := by
            rw [div_mul_cancel₀ _ h2β1]
      _ = (α * β / (1 - 2 * β) * (1 - 2 * β)) * χ x * (2 * β - 1) := by
            rw [div_mul_cancel₀ _ h12β]; ring
      _ = α * β / (1 - 2 * β) * χ x * (2 * β - 1) * (1 - 2 * β) := by ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hf x, hg x]
    apply mul_right_cancel₀ h2β1
    apply mul_right_cancel₀ h12β
    calc -2⁻¹ * (α⁻¹ * (α * β / (1 - 2 * β) * χ x) - β * χ x) * (2 * β - 1) * (1 - 2 * β)
        = -2⁻¹ * ((α⁻¹ * α) * (β / (1 - 2 * β) * (1 - 2 * β)) * χ x -
            β * χ x * (1 - 2 * β)) * (2 * β - 1) := by ring
      _ = -2⁻¹ * (β * χ x - β * χ x * (1 - 2 * β)) * (2 * β - 1) := by
            rw [inv_mul_cancel₀ hα, one_mul, div_mul_cancel₀ _ h12β]
      _ = β ^ 2 / (2 * β - 1) * (2 * β - 1) * χ x * (1 - 2 * β) := by
            rw [div_mul_cancel₀ _ h2β1]; ring
      _ = β ^ 2 / (2 * β - 1) * χ x * (2 * β - 1) * (1 - 2 * β) := by ring

private lemma scaled_case5_eq_iff {S : Type*} {α c₁ : ℂ} (hα : α ≠ 0) (hc₁ : c₁ ≠ 0)
    {f g χ₁ χ₂ : S → ℂ} :
    ((∀ x, ((-2⁻¹ : ℂ) • (α⁻¹ • f - g)) x =
        (χ₁ x + χ₂ x) / 2 + (c₁ ^ 2 + 1) / (2 * c₁) * ((χ₁ x - χ₂ x) / 2)) ∧
      (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2))) ↔
    ((∀ x, f x = (-α / 2) * (χ₁ x + χ₂ x) - (α / (2 * c₁)) * (χ₁ x - χ₂ x)) ∧
      (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2))) := by
  refine ⟨fun ⟨hF, hg⟩ ↦ ⟨fun x ↦ ?_, hg⟩, fun ⟨hf, hg⟩ ↦ ⟨fun x ↦ ?_, hg⟩⟩
  · rw [scaled_shift_apply hα f g x, hF x, hg x]; field_simp [hc₁]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hf x, hg x]
    field_simp [hα, hc₁]; ring

private lemma scaled_case6_eq_iff {S : Type*} {α : ℂ} (hα : α ≠ 0) {f g ϕ χ : S → ℂ} :
    ((∀ x, ((-2⁻¹ : ℂ) • (α⁻¹ • f - g)) x = (1 / 2 : ℂ) * ϕ x + χ x) ∧
      (∀ x, g x = ϕ x + χ x)) ↔
    ((∀ x, g x = ϕ x + χ x) ∧ (∀ x, f x = -α * χ x)) := by
  refine ⟨fun ⟨hF, hg⟩ ↦ ⟨hg, fun x ↦ ?_⟩, fun ⟨hg, hf⟩ ↦ ⟨fun x ↦ ?_, hg⟩⟩
  · rw [scaled_shift_apply hα f g x, hF x, hg x]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hf x, hg x]; field_simp [hα]; ring

private lemma scaled_case7_eq_iff {S : Type*} {α : ℂ} (hα : α ≠ 0) {f g ϕ χ : S → ℂ} :
    ((∀ x, ((-2⁻¹ : ℂ) • (α⁻¹ • f - g)) x = ϕ x + χ x) ∧ (∀ x, g x = χ x)) ↔
    ((∀ x, f x = -2 * α * ϕ x - α * χ x) ∧ (∀ x, g x = χ x)) := by
  refine ⟨fun ⟨hF, hg⟩ ↦ ⟨fun x ↦ ?_, hg⟩, fun ⟨hf, hg⟩ ↦ ⟨fun x ↦ ?_, hg⟩⟩
  · rw [scaled_shift_apply hα f g x, hF x, hg x]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hf x, hg x]; field_simp [hα]; ring

private lemma scaled_case8_eq_iff {S : Type*} {α : ℂ} (hα : α ≠ 0) {f g χ χσ : S → ℂ} :
    ((∀ x, ((-2⁻¹ : ℂ) • (α⁻¹ • f - g)) x = (χ x + χσ x) / 2) ∧
      ((∀ x, g x = χ x) ∨ (∀ x, g x = χσ x))) ↔
    (((∀ x, f x = -α * χ x) ∧ (∀ x, g x = χσ x)) ∨
      ((∀ x, f x = -α * χσ x) ∧ (∀ x, g x = χ x))) := by
  constructor
  · rintro ⟨hF, hg | hg⟩
    · exact Or.inr ⟨fun x ↦ by rw [scaled_shift_apply hα f g x, hF x, hg x]; ring, hg⟩
    · exact Or.inl ⟨fun x ↦ by rw [scaled_shift_apply hα f g x, hF x, hg x]; ring, hg⟩
  · rintro (⟨hf, hg⟩ | ⟨hf, hg⟩)
    · refine ⟨fun x ↦ ?_, Or.inr hg⟩
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hf x, hg x]; field_simp [hα]; ring
    · refine ⟨fun x ↦ ?_, Or.inl hg⟩
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hf x, hg x]; field_simp [hα]; ring

variable {S : Type*} [Semigroup S]

/-- Complete eight-family classification of solutions `(f, g)` of the scaled cosine-addition
functional equation `f (x * σ y) = f x * g y + f y * g x + α * g (x * σ y)` (`α ≠ 0`) on an
arbitrary semigroup `S` with an involutive automorphism `σ : S ≃* S`. -/
theorem isScaledCosineAddInv_iff_cases {σ : S ≃* S} (hσ : Function.Involutive σ)
    {α : ℂ} (hα : α ≠ 0) {f g : S → ℂ} :
    IsScaledCosineAddInv σ α f g ↔
      (f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ g = 0) ∨
      (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∧ f = 0) ∨
      (∃ (χ : S →ₙ* ℂ) (β : ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧ β ≠ 0 ∧
        β ≠ 1 / 2 ∧ (∀ x, f x = α * β / (1 - 2 * β) * χ x) ∧ (∀ x, g x = β * χ x)) ∨
      (∃ (χ₁ χ₂ : S →ₙ* ℂ) (c₁ : ℂ),
        (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
        IsEvenUnder σ (χ₁ : S → ℂ) ∧ IsEvenUnder σ (χ₂ : S → ℂ) ∧
        c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
        (∀ x, f x = (-α / 2) * (χ₁ x + χ₂ x) - (α / (2 * c₁)) * (χ₁ x - χ₂ x)) ∧
        (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2))) ∨
      (∃ (χ : S →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsEvenOnNonNull χ σ hχc A ∧
        χ.IsPrimeLayerMultiplier ρ ∧ IsEvenOnPrimeLayer χ σ hχc ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        (∀ x, g x = χ.idealLayerExt A ρ x + χ x) ∧ (∀ x, f x = -α * χ x)) ∨
      (∃ (χ : S →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
        (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsEvenOnNonNull χ σ hχc A ∧
        χ.IsPrimeLayerMultiplier ρ ∧ IsEvenOnPrimeLayer χ σ hχc ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        (∀ x, f x = -2 * α * χ.idealLayerExt A ρ x - α * χ x) ∧ (∀ x, g x = χ x)) ∨
      (∃ χ : S →ₙ* ℂ, (χ : S → ℂ) ≠ 0 ∧ ¬IsEvenUnder σ (χ : S → ℂ) ∧
        (((∀ x, f x = -α * χ x) ∧ (∀ x, g x = χ (σ x))) ∨
         ((∀ x, f x = -α * χ (σ x)) ∧ (∀ x, g x = χ x)))) := by
  rw [isScaledCosineAddInv_iff_isCosineSineDiffInv hα, isCosineSineDiffInv_iff_cases hσ]
  refine or_congr (scaled_case1_iff hα) (or_congr (scaled_case2_iff hα)
    (or_congr (scaled_case3_iff hα) ?_))
  refine or_congr
    (exists₂_congr fun χ β ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun hβ ↦ scaled_case4_eq_iff hα hβ) ?_
  refine or_congr
    (exists₃_congr fun χ₁ χ₂ c₁ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun hc₁ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      scaled_case5_eq_iff hα hc₁) ?_
  refine or_congr
    (exists₄_congr fun χ _ A ρ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ scaled_case6_eq_iff hα) ?_
  refine or_congr
    (exists₄_congr fun χ _ A ρ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ scaled_case7_eq_iff hα) ?_
  exact exists_congr fun χ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    scaled_case8_eq_iff hα

/-- Every solution `(f, g)` of the scaled cosine-addition equation (`α ≠ 0`) with an involutive
automorphism `σ` consists of abelian functions on `S`. -/
theorem IsScaledCosineAddInv.isAbelian {σ : S ≃* S} {α : ℂ} {f g : S → ℂ}
    (h : IsScaledCosineAddInv σ α f g) (hσ : Function.Involutive σ) (hα : α ≠ 0) :
    IsAbelian f ∧ IsAbelian g := by
  obtain ⟨hF, hg⟩ := ((isScaledCosineAddInv_iff_isCosineSineDiffInv hα).mp h).isAbelian hσ
  have hf_eq : f = α • (g - (2 : ℂ) • ((-2⁻¹ : ℂ) • (α⁻¹ • f - g))) :=
    funext fun x ↦ by
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hα]; ring
  exact ⟨hf_eq ▸ (hg.sub (hF.smul 2)).smul α, hg⟩

section Continuity

variable [TopologicalSpace S] [ContinuousMul S]

/-- Topological refinement of `Semigroup.isScaledCosineAddInv_iff_cases`: if both `f` and `g` are
continuous on a topological semigroup `S`, then all auxiliary characters and ideal-layer profiles
`χ`, `χ₁`, `χ₂`, `fun x ↦ χ (σ x)`, `A`, and `ρ` in Cases (4)–(8) are continuous. -/
theorem IsScaledCosineAddInv.continuous_cases {σ : S ≃* S} {α : ℂ} {f g : S → ℂ}
    (h : IsScaledCosineAddInv σ α f g) (hσ : Function.Involutive σ) (hα : α ≠ 0)
    (hf : Continuous f) (hg : Continuous g) :
    (f = 0 ∧ g = 0) ∨
    (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ g = 0) ∨
    (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∧ f = 0) ∨
    (∃ (χ : S →ₙ* ℂ) (β : ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧ β ≠ 0 ∧
      β ≠ 1 / 2 ∧ (∀ x, f x = α * β / (1 - 2 * β) * χ x) ∧ (∀ x, g x = β * χ x) ∧
      Continuous (χ : S → ℂ)) ∨
    (∃ (χ₁ χ₂ : S →ₙ* ℂ) (c₁ : ℂ),
      (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
      IsEvenUnder σ (χ₁ : S → ℂ) ∧ IsEvenUnder σ (χ₂ : S → ℂ) ∧
      c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
      (∀ x, f x = (-α / 2) * (χ₁ x + χ₂ x) - (α / (2 * c₁)) * (χ₁ x - χ₂ x)) ∧
      (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2)) ∧
      Continuous (χ₁ : S → ℂ) ∧ Continuous (χ₂ : S → ℂ)) ∨
    (∃ (χ : S →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
      (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
      (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsEvenOnNonNull χ σ hχc A ∧
      χ.IsPrimeLayerMultiplier ρ ∧ IsEvenOnPrimeLayer χ σ hχc ρ ∧
      χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
      (∀ x, g x = χ.idealLayerExt A ρ x + χ x) ∧ (∀ x, f x = -α * χ x) ∧
      Continuous (χ : S → ℂ) ∧ Continuous (χ.idealLayerExt A ρ) ∧
      Continuous A ∧ Continuous ρ) ∨
    (∃ (χ : S →ₙ* ℂ) (hχc : χ.comp σ.toMulHom = χ)
      (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
      (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsEvenOnNonNull χ σ hχc A ∧
      χ.IsPrimeLayerMultiplier ρ ∧ IsEvenOnPrimeLayer χ σ hχc ρ ∧
      χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
      (∀ x, f x = -2 * α * χ.idealLayerExt A ρ x - α * χ x) ∧ (∀ x, g x = χ x) ∧
      Continuous (χ : S → ℂ) ∧ Continuous (χ.idealLayerExt A ρ) ∧
      Continuous A ∧ Continuous ρ) ∨
    (∃ χ : S →ₙ* ℂ, (χ : S → ℂ) ≠ 0 ∧ ¬IsEvenUnder σ (χ : S → ℂ) ∧
      (((∀ x, f x = -α * χ x) ∧ (∀ x, g x = χ (σ x))) ∨
       ((∀ x, f x = -α * χ (σ x)) ∧ (∀ x, g x = χ x))) ∧
      Continuous (χ : S → ℂ) ∧ Continuous (fun x ↦ χ (σ x))) := by
  have hFc : Continuous ((-2⁻¹ : ℂ) • (α⁻¹ • f - g)) :=
    continuous_const.smul ((continuous_const.smul hf).sub hg)
  obtain ⟨_, hcases⟩ :=
    ((isScaledCosineAddInv_iff_isCosineSineDiffInv hα).mp h).continuous_cases hσ hFc
  rcases hcases with c1 | c2 | c3 |
      ⟨χ, β, hχ, hχe, hβ0, hβh, hFeq, hgeq, hχc⟩ |
      ⟨χ₁, χ₂, c₁, h₁, h₂, hne, h₁e, h₂e, hc₁0, hc₁m1, hc₁1, hFeq, hgeq, hc₁, hc₂⟩ |
      ⟨χ, hχc, A, ρ, hχ, hA, hAe, hρ, hρe, hII, hne, hFeq, hgeq, hχ_c, hext_c, hAc, hρc⟩ |
      ⟨χ, hχc, A, ρ, hχ, hA, hAe, hρ, hρe, hII, hne, hFeq, hgeq, hχ_c, hext_c, hAc, hρc⟩ |
      ⟨χ, hχ, hχne, hFeq, hgeq, hχ_c, hχσ_c⟩
  · exact Or.inl ((scaled_case1_iff hα).mp c1)
  · exact Or.inr (Or.inl ((scaled_case2_iff hα).mp c2))
  · exact Or.inr (Or.inr (Or.inl ((scaled_case3_iff hα).mp c3)))
  · obtain ⟨hfeq, hgeq'⟩ := (scaled_case4_eq_iff hα hβh).mp ⟨hFeq, hgeq⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨χ, β, hχ, hχe, hβ0, hβh, hfeq, hgeq', hχc⟩)))
  · obtain ⟨hfeq, hgeq'⟩ := (scaled_case5_eq_iff hα hc₁0).mp ⟨hFeq, hgeq⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨χ₁, χ₂, c₁, h₁, h₂, hne, h₁e, h₂e, hc₁0, hc₁m1, hc₁1, hfeq, hgeq', hc₁, hc₂⟩))))
  · obtain ⟨hgeq', hfeq⟩ := (scaled_case6_eq_iff hα).mp ⟨hFeq, hgeq⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨χ, hχc, A, ρ, hχ, hA, hAe, hρ, hρe, hII, hne, hgeq', hfeq, hχ_c, hext_c, hAc, hρc⟩)))))
  · obtain ⟨hfeq, hgeq'⟩ := (scaled_case7_eq_iff hα).mp ⟨hFeq, hgeq⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨χ, hχc, A, ρ, hχ, hA, hAe, hρ, hρe, hII, hne, hfeq, hgeq',
        hχ_c, hext_c, hAc, hρc⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨χ, hχ, hχne, (scaled_case8_eq_iff hα).mp ⟨hFeq, hgeq⟩, hχ_c, hχσ_c⟩))))))

end Continuity

end Classification

end Papers.arxiv_2210_06181

end
