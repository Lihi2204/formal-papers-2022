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

public import PaperLib.Analysis.FunctionalEquation.SemigroupAddition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2210_06181.Defs

/-!
# Solutions of the Cosine Subtraction Formula with Involutive Automorphism (`arXiv:2210.06181v1`)

Complete six-family classification, abelianity, automatic continuity, and counterexample analysis
for the cosine subtraction formula `g (x * σ y) = g x * g y + f x * f y` on an arbitrary semigroup
`S` equipped with an involutive automorphism `σ`.

## Main declarations

- `Papers.arxiv_2210_06181.isCosineSubInv_iff_cases`: complete six-family classification of
  solutions `(f, g)` of `IsCosineSubInv σ f g` when `σ` is involutive.
- `Papers.arxiv_2210_06181.IsCosineSubInv.isAbelian`: every solution pair `(f, g)` consists of
  abelian functions.
- `Papers.arxiv_2210_06181.IsCosineSubInv.continuous_right`: on a topological semigroup,
  continuity of `g` forces continuity of `f`.
- `Papers.arxiv_2210_06181.IsCosineSubInv.continuous_cases`: topological refinement of the
  six-family classification, establishing continuity of `f`, `χ`, `χ₁`, `χ₂`, `A`, `ρ`, and
  `fun x ↦ χ (σ x)` from continuity of `g` without assuming continuity of `σ`.
- `Papers.arxiv_2210_06181.cos_sin_isCosineSubInv_not_first_five_cases`: concrete counterexample
  showing that `(sin, cos)` on `Multiplicative ℝ` with inversion solves `IsCosineSubInv` while
  lying outside all five un-repaired cases of the original classification statement.
- `Papers.arxiv_2210_06181.trigSin`, `Papers.arxiv_2210_06181.trigCos`,
  `Papers.arxiv_2210_06181.isCosineSubInv_sin_cos`: non-degenerate trigonometric witness showing
  that `(sin, cos)` on `Multiplicative ℝ` with inversion satisfies `IsCosineSubInv`.

## Source correspondence

Corresponds to Section 4 of
`Levi_Civita_with_involutive.tex` (`arXiv:2210.06181v1`):

- `\label{TE3}` (repaired six-family classification): `isCosineSubInv_iff_cases`,
  `IsCosineSubInv.isAbelian`, `IsCosineSubInv.continuous_right`,
  `IsCosineSubInv.continuous_cases`.
- `\label{TE3}` (counterexample to the five-case statement and non-degenerate witness):
  `cos_sin_isCosineSubInv_not_first_five_cases`, `isCosineSubInv_sin_cos`.

All declarations in this module live in `namespace Papers.arxiv_2210_06181`.

## Formalization notes

In `arXiv:2210.06181v1`, Section 4, the characterization omits a sixth solution
family: in Subcase B.1(i), substituting `χ₁ = χ₂^*` into `\label{Par1}` gives
`(δ⁻¹ - δ)(χ₁ - χ₁^*) = 0`, which yields `δ = ±1` rather than `χ₁ = χ₂`. This produces a sixth
family `g x = (χ x + χ (σ x)) / 2`, `f x = ±(Complex.I / 2) * (χ x - χ (σ x))` with
`χ.comp σ.toMulHom ≠ χ` (witnessed by `(sin, cos)` on `(ℝ, +)` with `σ(x) = -x` in
`cos_sin_isCosineSubInv_not_first_five_cases`). Likewise, Subcase B.1(ii) omits a factor of
`Complex.I`, and its resulting pair forces `χ^* = χ` and `f = 0`. In the formalized equivalence
`isCosineSubInv_iff_cases`, `(χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0` in Case (4) and
`(A ≠ 0 ∨ ρ ≠ 0)` in Case (5) are also made explicit for clean disjointness from Case (3).
-/

@[expose] public section

namespace Papers.arxiv_2210_06181

open Semigroup MulHom

section Helpers

private lemma inv_add_self_ne_zero {δ : ℂ} (hδ₀ : δ ≠ 0) (hδ₁ : δ ≠ Complex.I)
    (hδ₂ : δ ≠ -Complex.I) : δ⁻¹ + δ ≠ 0 := by
  intro h
  have hmul := congrArg (· * δ) h
  simp only [add_mul, inv_mul_cancel₀ hδ₀, zero_mul] at hmul
  have hsq : (δ - Complex.I) * (δ + Complex.I) = 0 := by
    calc (δ - Complex.I) * (δ + Complex.I) = δ * δ - Complex.I ^ 2 := by ring
      _ = 1 + δ * δ := by rw [Complex.I_sq]; ring
      _ = 0 := hmul
  exact (mul_eq_zero.mp hsq).elim (fun h1 ↦ hδ₁ (sub_eq_zero.mp h1))
    (fun h2 ↦ hδ₂ (by linear_combination h2))

private lemma one_add_sq_ne_zero {α : ℂ} (h₁ : α ≠ Complex.I) (h₂ : α ≠ -Complex.I) :
    1 + α ^ 2 ≠ 0 := by
  have hfac : (α - Complex.I) * (α + Complex.I) = 1 + α ^ 2 := by
    calc (α - Complex.I) * (α + Complex.I) = α ^ 2 - Complex.I ^ 2 := by ring
      _ = 1 + α ^ 2 := by rw [Complex.I_sq]; ring
  rw [← hfac]
  exact mul_ne_zero (sub_ne_zero.mpr h₁) (fun h ↦ h₂ (by linear_combination h))

private lemma one_sub_sq_ne_zero {α : ℂ} (h₁ : α ≠ 1) (h₂ : α ≠ -1) : 1 - α ^ 2 ≠ 0 := by
  rw [show 1 - α ^ 2 = (1 - α) * (1 + α) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr h₁.symm) (fun h ↦ h₂ (by linear_combination h))

private lemma isCosineSubInv_linear_indep {S : Type*} {f g : S → ℂ} (hg : g ≠ 0)
    (hdep : ¬ ∃ α : ℂ, ∀ x, f x = α * g x) {a b : ℂ}
    (h : ∀ x, a * f x + b * g x = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra ha0
    exact hdep ⟨-b / a, fun x ↦ by
      have hx := h x; field_simp [ha0]; linear_combination hx⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, g x₀ ≠ 0 := by by_contra! h0; exact hg (funext h0)
  have hb : b = 0 := (mul_eq_zero.mp (by
    have hx := h x₀; rw [ha, zero_mul, zero_add] at hx; exact hx)).resolve_right hx₀
  exact ⟨ha, hb⟩

variable {S : Type*} [Semigroup S]

private lemma smul_idealLayerExt (χ : S →ₙ* ℂ) (c : ℂ)
    (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ) (x : S) :
    c * χ.idealLayerExt A ρ x = χ.idealLayerExt (c • A) (c • ρ) x := by
  by_cases hx : x ∈ χ.nonNullSubsemigroup
  · rw [χ.idealLayerExt_of_mem_nonNull A ρ hx, χ.idealLayerExt_of_mem_nonNull (c • A) (c • ρ) hx]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · have hx_null : x ∈ χ.nullIdeal := by
      rw [MulHom.mem_nullIdeal_iff]; by_contra hne
      exact hx (χ.mem_nonNullSubsemigroup_iff.mpr hne)
    by_cases hp : x ∈ χ.primeLayer
    · rw [χ.idealLayerExt_of_mem_primeLayer A ρ hp,
        χ.idealLayerExt_of_mem_primeLayer (c • A) (c • ρ) hp]; rfl
    · rw [χ.idealLayerExt_of_mem_nullIdeal_diff_primeLayer A ρ ⟨hx_null, hp⟩,
        χ.idealLayerExt_of_mem_nullIdeal_diff_primeLayer (c • A) (c • ρ) ⟨hx_null, hp⟩, mul_zero]

private lemma smul_idealLayerExt_conds {χ : S →ₙ* ℂ} {c : ℂ} (hc : c ≠ 0)
    {A : ↥χ.nonNullSubsemigroup → ℂ} {ρ : ↥χ.primeLayer → ℂ}
    (hA : IsAdditive A) (hρ : χ.IsPrimeLayerMultiplier ρ) (hII : χ.IsNonPrimeAnnihilated ρ)
    (hne : A ≠ 0 ∨ ρ ≠ 0) :
    IsAdditive (c • A) ∧ χ.IsPrimeLayerMultiplier (c • ρ) ∧
      χ.IsNonPrimeAnnihilated (c • ρ) ∧ (c • A ≠ 0 ∨ c • ρ ≠ 0) := by
  refine ⟨hA.smul c, ?_, ?_, ?_⟩
  · rw [χ.isPrimeLayerMultiplier_iff] at hρ ⊢
    intro p u v; obtain ⟨h1, h2, h3⟩ := hρ p u v
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
    · rw [h1]; ring
    · rw [h2]; ring
    · rw [h3]; ring
  · rw [χ.isNonPrimeAnnihilated_iff] at hII ⊢
    intro x hx y hy; obtain ⟨h1, h2⟩ := hII x hx y hy
    exact ⟨fun hxy ↦ by simp [h1 hxy], fun hyx ↦ by simp [h2 hyx]⟩
  · rcases hne with hA0 | hρ0
    · exact Or.inl fun h0 ↦ hA0 (funext fun u ↦ (mul_eq_zero.mp
        (by simpa using congrFun h0 u)).resolve_left hc)
    · exact Or.inr fun h0 ↦ hρ0 (funext fun p ↦ (mul_eq_zero.mp
        (by simpa using congrFun h0 p)).resolve_left hc)

private lemma isCosineSubInv_exists_reflection_coeffs {σ : S ≃* S} (hσ : Function.Involutive σ)
    {f g : S → ℂ} (h : IsCosineSubInv σ f g) (hg : g ≠ 0)
    (hdep : ¬ ∃ α : ℂ, ∀ x, f x = α * g x) :
    ∃ c₁ c₂ : ℂ, c₂ ^ 2 = 1 ∧ (∀ x, g (σ x) = g x + c₁ * f x) ∧ (∀ x, f (σ x) = c₂ * f x) ∧
      (∃ hfun : S → ℂ,
        (∀ x y, f (x * σ y) = f x * hfun y + g x * (c₁ * g y + c₂ * f y)) ∧
        (∀ y z, f (y * z) = f y * g z + f z * hfun y)) := by
  have hli := fun {a b : ℂ} ↦ isCosineSubInv_linear_indep hg hdep (a := a) (b := b)
  have hf : f ≠ 0 := fun h0 ↦ hdep ⟨0, fun x ↦ by rw [congrFun h0 x, Pi.zero_apply, zero_mul]⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, f z₀ ≠ 0 := by by_contra! h0; exact hf (funext h0)
  have hassoc : ∀ x y z : S,
      f x * (f (y * z) - f y * g z) + g x * (g (y * z) - g y * g z) =
        f z * f (x * σ y) := fun x y z ↦ by
    have h1 := h (x * σ y) z; rw [h x y, mul_assoc, ← map_mul σ y z] at h1
    have h2 := h x (y * z)
    linear_combination h2.symm.trans h1
  let hfun : S → ℂ := fun y ↦ (f (y * z₀) - f y * g z₀) / f z₀
  let kfun : S → ℂ := fun y ↦ (g (y * z₀) - g y * g z₀) / f z₀
  have h5 : ∀ x y : S, f (x * σ y) = f x * hfun y + g x * kfun y := fun x y ↦ by
    have h1 := hassoc x y z₀; dsimp only [hfun, kfun]; field_simp [hz₀]; linear_combination -h1
  let c₁ : ℂ := (g (σ z₀) - g z₀) / f z₀
  let c₂ : ℂ := f (σ z₀) / f z₀
  have h6 : ∀ y : S, kfun y = c₁ * g y + c₂ * f y := fun y ↦ by
    have hy := h y (σ z₀); rw [hσ z₀] at hy
    dsimp only [kfun, c₁, c₂]; rw [hy]; ring
  have h8 : ∀ y z : S, g (y * z) = g y * g z + f z * kfun y := fun y z ↦ by
    have h_zero : ∀ x : S,
        (f (y * z) - f y * g z - f z * hfun y) * f x +
        (g (y * z) - g y * g z - f z * kfun y) * g x = 0 := fun x ↦ by
      have h1 := hassoc x y z; rw [h5 x y] at h1; linear_combination h1
    linear_combination (hli h_zero).2
  have h9 : ∀ y z : S, f (y * z) = f y * g z + f z * hfun y := fun y z ↦ by
    have h_zero : ∀ x : S,
        (f (y * z) - f y * g z - f z * hfun y) * f x +
        (g (y * z) - g y * g z - f z * kfun y) * g x = 0 := fun x ↦ by
      have h1 := hassoc x y z; rw [h5 x y] at h1; linear_combination h1
    linear_combination (hli h_zero).1
  have h123 : ∀ z : S, g (σ z) = g z + c₁ * f z ∧ f (σ z) = c₂ * f z := fun z ↦ by
    have h_zero : ∀ y : S,
        (f (σ z) - c₂ * f z) * f y + (g (σ z) - (g z + c₁ * f z)) * g y = 0 := fun y ↦ by
      have h10 := h8 y z; rw [h6 y] at h10
      have h11 := h y (σ z); rw [hσ z] at h11
      linear_combination h11.symm.trans h10
    obtain ⟨hfz, hgz⟩ := hli h_zero
    exact ⟨by linear_combination hgz, by linear_combination hfz⟩
  have hc2_sq : c₂ ^ 2 = 1 := by
    have hfz := (h123 (σ z₀)).2; rw [hσ z₀, (h123 z₀).2] at hfz
    have hmul : (c₂ ^ 2 - 1) * f z₀ = 0 := by linear_combination -hfz
    have h0 := (mul_eq_zero.mp hmul).resolve_right hz₀
    linear_combination h0
  exact ⟨c₁, c₂, hc2_sq, fun z ↦ (h123 z).1, fun z ↦ (h123 z).2, hfun,
    fun x y ↦ by rw [h5 x y, h6 y], h9⟩

private lemma isCosineSubInv_subcase_A {σ : S ≃* S} (hσ : Function.Involutive σ)
    {f g : S → ℂ} (h : IsCosineSubInv σ f g) (hg : g ≠ 0)
    (hsq : ¬ ∀ z ∈ sqSet (Set.univ : Set S), g z = 0)
    (hdep : ¬ ∃ α : ℂ, ∀ x, f x = α * g x) {c₁ : ℂ}
    (hg_rel : ∀ x, g (σ x) = g x + c₁ * f x) (hf_even : ∀ x, f (σ x) = f x) :
    (∃ (χ₁ χ₂ : S →ₙ* ℂ) (δ : ℂ), (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
      IsEvenUnder σ (χ₁ : S → ℂ) ∧ IsEvenUnder σ (χ₂ : S → ℂ) ∧
      δ ≠ 0 ∧ δ ≠ Complex.I ∧ δ ≠ -Complex.I ∧
      (∀ x, g x = (δ⁻¹ * χ₁ x + δ * χ₂ x) / (δ⁻¹ + δ)) ∧
      (∀ x, f x = (χ₂ x - χ₁ x) / (δ⁻¹ + δ))) ∨
    (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ)
        (hχc : χ.comp σ.toMulHom = χ), (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧
      IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
      IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
      ((∀ x, g x = χ x + Complex.I * f x) ∨ (∀ x, g x = χ x - Complex.I * f x)) ∧
      (∀ x, f x = -Complex.I * χ.idealLayerExt A ρ x)) := by
  have hf : f ≠ 0 := fun h0 ↦ hdep ⟨0, fun x ↦ by rw [congrFun h0 x, Pi.zero_apply, zero_mul]⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, f z₀ ≠ 0 := by by_contra! h0; exact hf (funext h0)
  have hc₁ : c₁ = 0 := by
    have hz := hg_rel (σ z₀); rw [hσ z₀, hg_rel z₀, hf_even z₀] at hz
    have hmul : (2 * c₁) * f z₀ = 0 := by linear_combination -hz
    have h2c : 2 * c₁ = 0 := (mul_eq_zero.mp hmul).resolve_right hz₀
    linear_combination h2c / 2
  have hg_even : ∀ x, g (σ x) = g x := fun x ↦ by rw [hg_rel x, hc₁, zero_mul, add_zero]
  have hplus : IsCosinePlusAddition g f := fun x y ↦ by
    have hxy := h x (σ y); rwa [hσ y, hg_even y, hf_even y] at hxy
  rcases isCosinePlusAddition_iff_cases.mp hplus with
      ⟨hg0, -⟩ | ⟨-, hsq', -⟩ | ⟨χ, α, -, hα₁, hα₂, hg_eq, hf_eq⟩ |
      ⟨χ₁, χ₂, δ, h₁, h₂, hne12, hδ₀, hδ₁, hδ₂, hg_eq, hf_eq⟩ |
      ⟨χ, A₀, ρ₀, hχ, hA₀, hρ₀, hII₀, hne₀, hg_eq, hf_ext⟩
  · exact absurd hg0 hg
  · exact absurd hsq' hsq
  · exfalso; apply hdep; refine ⟨α, fun x ↦ ?_⟩
    rw [hf_eq x, hg_eq x]; field_simp [one_add_sq_ne_zero hα₁ hα₂]
  · have hδ_sum : δ⁻¹ + δ ≠ 0 := inv_add_self_ne_zero hδ₀ hδ₁ hδ₂
    have h1d : 1 + δ ^ 2 ≠ 0 := one_add_sq_ne_zero hδ₁ hδ₂
    have hχ₁_eq : ∀ x, χ₁ x = g x - δ * f x := fun x ↦ by
      rw [hg_eq x, hf_eq x]; field_simp [hδ₀, hδ_sum, h1d]; ring
    have hχ₂_eq : ∀ x, χ₂ x = g x + δ⁻¹ * f x := fun x ↦ by
      rw [hg_eq x, hf_eq x]; field_simp [hδ₀, hδ_sum, h1d]; ring
    refine Or.inl ⟨χ₁, χ₂, δ, h₁, h₂, hne12, ?_, ?_, hδ₀, hδ₁, hδ₂, hg_eq, hf_eq⟩
    · rw [isEvenUnder_iff]; intro x; rw [hχ₁_eq (σ x), hg_even x, hf_even x, hχ₁_eq x]
    · rw [isEvenUnder_iff]; intro x; rw [hχ₂_eq (σ x), hg_even x, hf_even x, hχ₂_eq x]
  · have hχ_even : IsEvenUnder σ (χ : S → ℂ) := by
      rw [isEvenUnder_iff]; intro x
      rcases hg_eq with hg_eq | hg_eq
      · have h1 := hg_eq (σ x); have h2 := hg_eq x
        rw [hg_even x, hf_even x] at h1; linear_combination h1.symm.trans h2
      · have h1 := hg_eq (σ x); have h2 := hg_eq x
        rw [hg_even x, hf_even x] at h1; linear_combination h1.symm.trans h2
    have hχc : χ.comp σ.toMulHom = χ := (comp_toMulHom_eq_iff_isEvenUnder σ χ).mpr hχ_even
    let A : ↥χ.nonNullSubsemigroup → ℂ := Complex.I • A₀
    let ρ : ↥χ.primeLayer → ℂ := Complex.I • ρ₀
    obtain ⟨hA, hρ, hII, hne⟩ :=
      smul_idealLayerExt_conds Complex.I_ne_zero hA₀ hρ₀ hII₀ hne₀
    have hf_ext' : ∀ x, f x = -Complex.I * χ.idealLayerExt A ρ x := fun x ↦ by
      have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, ← sq, Complex.I_sq, neg_neg]
      rw [← smul_idealLayerExt, ← hf_ext, ← mul_assoc, hI, one_mul]
    have hext_even : IsEvenUnder σ (χ.idealLayerExt A ρ) := by
      rw [isEvenUnder_iff]; intro x
      have h1 : χ.idealLayerExt A ρ x = Complex.I * f x := by
        rw [hf_ext' x, ← mul_assoc, mul_neg, ← sq, Complex.I_sq]; ring
      have h2 : χ.idealLayerExt A ρ (σ x) = Complex.I * f (σ x) := by
        rw [hf_ext' (σ x), ← mul_assoc, mul_neg, ← sq, Complex.I_sq]; ring
      rw [h2, hf_even x, h1]
    obtain ⟨hAe, hρe⟩ := (isEvenUnder_idealLayerExt_iff hχc).mp hext_even
    exact Or.inr ⟨χ, A, ρ, hχc, hχ, hA, hAe, hρ, hρe, hII, hne, hg_eq, hf_ext'⟩

private lemma isCosineSubInv_subcase_B {σ : S ≃* S} (hσ : Function.Involutive σ)
    {f g : S → ℂ} (h : IsCosineSubInv σ f g) (hg : g ≠ 0)
    (hsq : ¬ ∀ z ∈ sqSet (Set.univ : Set S), g z = 0)
    (hdep : ¬ ∃ α : ℂ, ∀ x, f x = α * g x) {c₁ : ℂ} {hfun : S → ℂ}
    (hg_rel : ∀ x, g (σ x) = g x + c₁ * f x) (hf_odd : ∀ x, f (σ x) = -f x)
    (h_f_sigma : ∀ x y, f (x * σ y) = f x * hfun y + g x * (c₁ * g y + (-1) * f y))
    (h_f_mul : ∀ y z, f (y * z) = f y * g z + f z * hfun y) :
    ∃ (χ : S →ₙ* ℂ) (c : ℂ), (χ : S → ℂ) ≠ 0 ∧ χ.comp σ.toMulHom ≠ χ ∧
      (c = Complex.I / 2 ∨ c = -Complex.I / 2) ∧
      (∀ x, g x = (χ x + χ (σ x)) / 2) ∧ (∀ x, f x = c * (χ x - χ (σ x))) := by
  have hli := fun {a b : ℂ} ↦ isCosineSubInv_linear_indep hg hdep (a := a) (b := b)
  have hf : f ≠ 0 := fun h0 ↦ hdep ⟨0, fun x ↦ by rw [congrFun h0 x, Pi.zero_apply, zero_mul]⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, f z₀ ≠ 0 := by by_contra! h0; exact hf (funext h0)
  have hc₁ : c₁ = 0 := by
    by_contra hc₁_ne
    have hhfun : ∀ x, hfun x = -g x := fun x ↦ by
      have heq1 := h (σ x) z₀
      rw [← map_mul, hg_rel (x * z₀), hg_rel x, hf_odd x] at heq1
      have heq2 := h x (σ z₀); rw [hσ z₀, hg_rel z₀, hf_odd z₀] at heq2
      rw [heq2, h_f_mul x z₀] at heq1
      have hmul : c₁ * f z₀ * (g x + hfun x) = 0 := by linear_combination heq1
      have hg_hfun := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hc₁_ne hz₀)
      linear_combination hg_hfun
    have hcontra : ∀ y, c₁ * f y + 2 * g y = 0 := fun y ↦
      (isCosineSubInv_linear_indep hg hdep (a := c₁ * f y + 2 * g y) (b := 2 * f y - c₁ * g y)
        fun x ↦ by
          have h1 := h_f_sigma x y; rw [hhfun y] at h1
          have h2 := h_f_mul x (σ y); rw [hhfun x, hg_rel y, hf_odd y] at h2
          linear_combination h2.symm.trans h1).1
    exact two_ne_zero (hli hcontra).2
  have hg_even : ∀ x, g (σ x) = g x := fun x ↦ by rw [hg_rel x, hc₁, zero_mul, add_zero]
  have hminus : IsCosineAddition g f := fun x y ↦ by
    have hxy := h x (σ y); rw [hσ y, hg_even y, hf_odd y] at hxy; linear_combination hxy
  rcases isCosineAddition_iff_cases.mp hminus with
      ⟨hg0, -⟩ | ⟨-, hsq', -⟩ | ⟨χ, α, -, hα₁, hα₂, hg_eq, hf_eq⟩ |
      ⟨χ₁, χ₂, δ, h₁, h₂, hne12, hδ₀, hδ₁, hδ₂, hg_eq, hf_eq⟩ |
      ⟨χ, A, ρ, -, -, -, -, hneAρ, hg_eq, hf_ext⟩
  · exact absurd hg0 hg
  · exact absurd hsq' hsq
  · exfalso; apply hdep; refine ⟨α, fun x ↦ ?_⟩
    rw [hf_eq x, hg_eq x]; field_simp [one_sub_sq_ne_zero hα₁ hα₂]
  · have hδ_sum : δ⁻¹ + δ ≠ 0 := inv_add_self_ne_zero hδ₀ hδ₁ hδ₂
    have h1d : 1 + δ ^ 2 ≠ 0 := one_add_sq_ne_zero hδ₁ hδ₂
    have hχ₁_eq : ∀ x, χ₁ x = g x + δ * Complex.I * f x := fun x ↦ by
      rw [hg_eq x, hf_eq x]; field_simp [hδ₀, hδ_sum, h1d, Complex.I_ne_zero]; ring
    have hχ₂_eq : ∀ x, χ₂ x = g x - δ⁻¹ * Complex.I * f x := fun x ↦ by
      rw [hg_eq x, hf_eq x]; field_simp [hδ₀, hδ_sum, h1d, Complex.I_ne_zero]; ring
    have hcomp : χ₁ = χ₂.comp σ.toMulHom :=
      MulHom.eq_comp_of_add_comp_eq_add_comp h₁ h₂ hne12 σ fun x ↦ by
        have h1 : χ₁ x + χ₁ (σ x) = 2 * g x := by
          rw [hχ₁_eq x, hχ₁_eq (σ x), hg_even x, hf_odd x]; ring
        have h2 : χ₂ x + χ₂ (σ x) = 2 * g x := by
          rw [hχ₂_eq x, hχ₂_eq (σ x), hg_even x, hf_odd x]; ring
        exact h1.trans h2.symm
    have hχ₂_apply : ∀ x, χ₂ x = χ₁ (σ x) := fun x ↦ by
      have h1 := DFunLike.congr_fun hcomp (σ x)
      simpa only [MulHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMulHom, hσ x] using h1.symm
    have hχ₁_ne_comp : χ₁.comp σ.toMulHom ≠ χ₁ := fun heq ↦
      hne12 (MulHom.ext fun x ↦ by rw [hχ₂_apply x]; exact (DFunLike.congr_fun heq x).symm)
    obtain ⟨w, hw⟩ : ∃ w : S, χ₁ (σ w) ≠ χ₁ w := by
      by_contra! hall; exact hχ₁_ne_comp (MulHom.ext hall)
    have hδ_diff : (δ⁻¹ - δ) * (χ₁ (σ w) - χ₁ w) = 0 := by
      have hw' := (hg_even w).symm.trans (hg_eq (σ w))
      rw [hg_eq w, hχ₂_apply w, hχ₂_apply (σ w), hσ w] at hw'
      have hmul := congrArg (· * (δ⁻¹ + δ)) hw'
      rw [div_mul_cancel₀ _ hδ_sum, div_mul_cancel₀ _ hδ_sum] at hmul
      linear_combination -hmul
    have hδ_inv : δ⁻¹ - δ = 0 := (mul_eq_zero.mp hδ_diff).resolve_right (sub_ne_zero.mpr hw)
    have hδ_sq : δ ^ 2 = 1 := by
      have hmul := congrArg (· * δ) hδ_inv
      rw [sub_mul, inv_mul_cancel₀ hδ₀, zero_mul] at hmul
      linear_combination -hmul
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    rcases mul_eq_zero.mp (show (δ - 1) * (δ + 1) = 0 by linear_combination hδ_sq) with h1 | h1
    · have hδ1 : δ = 1 := sub_eq_zero.mp h1
      refine ⟨χ₁, -Complex.I / 2, h₁, hχ₁_ne_comp, Or.inr rfl, fun x ↦ ?_, fun x ↦ ?_⟩
      · rw [hg_eq x, hχ₂_apply x, hδ1]; ring
      · rw [hf_eq x, hχ₂_apply x, hδ1]
        field_simp [Complex.I_ne_zero]; rw [hI2]; ring
    · have hδ1 : δ = -1 := by linear_combination h1
      refine ⟨χ₁, Complex.I / 2, h₁, hχ₁_ne_comp, Or.inl rfl, fun x ↦ ?_, fun x ↦ ?_⟩
      · rw [hg_eq x, hχ₂_apply x, hδ1]; ring
      · rw [hf_eq x, hχ₂_apply x, hδ1]
        field_simp [Complex.I_ne_zero]; rw [hI2]; ring
  · exfalso
    have hf_sq : ∀ x, (χ x - χ (σ x)) ^ 2 = 0 := fun x ↦ by
      have hgf : g x = (χ x + χ (σ x)) / 2 ∧
          (f x = (χ (σ x) - χ x) / 2 ∨ f x = (χ x - χ (σ x)) / 2) := by
        rcases hg_eq with hg_eq | hg_eq
        · have h1 := hg_eq x; have h2 := hg_eq (σ x)
          rw [hg_even x, hf_odd x] at h2
          exact ⟨by linear_combination (h1 + h2) / 2, Or.inl (by linear_combination (h2 - h1) / 2)⟩
        · have h1 := hg_eq x; have h2 := hg_eq (σ x)
          rw [hg_even x, hf_odd x] at h2
          exact ⟨by linear_combination (h1 + h2) / 2, Or.inr (by linear_combination (h1 - h2) / 2)⟩
      have hgf_xx : g (x * x) = (χ (x * x) + χ (σ (x * x))) / 2 := by
        rcases hg_eq with hg_eq | hg_eq
        · have h1 := hg_eq (x * x); have h2 := hg_eq (σ (x * x))
          rw [hg_even (x * x), hf_odd (x * x)] at h2
          linear_combination (h1 + h2) / 2
        · have h1 := hg_eq (x * x); have h2 := hg_eq (σ (x * x))
          rw [hg_even (x * x), hf_odd (x * x)] at h2
          linear_combination (h1 + h2) / 2
      have hxx := hminus x x
      rw [hgf_xx, map_mul, map_mul, map_mul, hgf.1] at hxx
      rcases hgf.2 with hfx | hfx <;>
        · rw [hfx] at hxx; linear_combination 2 * hxx
    have hχ_even : ∀ x, χ x = χ (σ x) := fun x ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hf_sq x))
    have hf0 : f = 0 := funext fun x ↦ by
      rw [Pi.zero_apply]
      rcases hg_eq with hg_eq | hg_eq
      · have h1 := hg_eq x; have h2 := hg_eq (σ x)
        rw [hg_even x, hf_odd x, ← hχ_even x] at h2
        linear_combination (h2 - h1) / 2
      · have h1 := hg_eq x; have h2 := hg_eq (σ x)
        rw [hg_even x, hf_odd x, ← hχ_even x] at h2
        linear_combination (h1 - h2) / 2
    exact (χ.idealLayerExt_ne_zero_iff A ρ).mpr hneAρ (hf_ext ▸ hf0)

end Helpers

section MainTheorems

variable {S : Type*} [Semigroup S]

/-- Complete six-family classification of solutions `(f, g)` of the cosine subtraction formula
`g (x * σ y) = g x * g y + f x * f y` on an arbitrary semigroup `S` with an involutive
automorphism `σ`. -/
theorem isCosineSubInv_iff_cases {σ : S ≃* S} (hσ : Function.Involutive σ) {f g : S → ℂ} :
    IsCosineSubInv σ f g ↔
      (g = 0 ∧ f = 0) ∨
      (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∧
        ((∀ x, f x = Complex.I * g x) ∨ (∀ x, f x = -Complex.I * g x))) ∨
      (∃ (χ : S →ₙ* ℂ) (α : ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧
        α ≠ Complex.I ∧ α ≠ -Complex.I ∧
        (∀ x, g x = (1 / (1 + α ^ 2)) * χ x) ∧ (∀ x, f x = (α / (1 + α ^ 2)) * χ x)) ∨
      (∃ (χ₁ χ₂ : S →ₙ* ℂ) (δ : ℂ), (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
        IsEvenUnder σ (χ₁ : S → ℂ) ∧ IsEvenUnder σ (χ₂ : S → ℂ) ∧
        δ ≠ 0 ∧ δ ≠ Complex.I ∧ δ ≠ -Complex.I ∧
        (∀ x, g x = (δ⁻¹ * χ₁ x + δ * χ₂ x) / (δ⁻¹ + δ)) ∧
        (∀ x, f x = (χ₂ x - χ₁ x) / (δ⁻¹ + δ))) ∨
      (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ)
          (hχc : χ.comp σ.toMulHom = χ), (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        ((∀ x, g x = χ x + Complex.I * f x) ∨ (∀ x, g x = χ x - Complex.I * f x)) ∧
        (∀ x, f x = -Complex.I * χ.idealLayerExt A ρ x)) ∨
      (∃ (χ : S →ₙ* ℂ) (c : ℂ), (χ : S → ℂ) ≠ 0 ∧ χ.comp σ.toMulHom ≠ χ ∧
        (c = Complex.I / 2 ∨ c = -Complex.I / 2) ∧
        (∀ x, g x = (χ x + χ (σ x)) / 2) ∧ (∀ x, f x = c * (χ x - χ (σ x)))) := by
  constructor
  · intro h
    by_cases hg : g = 0
    · refine Or.inl ⟨hg, funext fun x ↦ ?_⟩
      have hx := h x x; rw [hg, Pi.zero_apply, Pi.zero_apply, zero_mul, zero_add] at hx
      exact mul_self_eq_zero.mp (by linear_combination -hx)
    by_cases hsq : ∀ z ∈ sqSet (Set.univ : Set S), g z = 0
    · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, g x₀ ≠ 0 := by by_contra! h0; exact hg (funext h0)
      have hsqx₀ : (f x₀ - Complex.I * g x₀) * (f x₀ + Complex.I * g x₀) = 0 := by
        have h0 := h x₀ x₀; rw [hsq _ (mul_mem_sqSet trivial trivial)] at h0
        calc (f x₀ - Complex.I * g x₀) * (f x₀ + Complex.I * g x₀)
            = f x₀ * f x₀ - Complex.I ^ 2 * (g x₀ * g x₀) := by ring
          _ = f x₀ * f x₀ + g x₀ * g x₀ := by rw [Complex.I_sq]; ring
          _ = 0 := by linear_combination -h0
      rcases mul_eq_zero.mp hsqx₀ with hpos | hneg
      · refine Or.inr (Or.inl ⟨hg, hsq, Or.inl fun x ↦ ?_⟩)
        have hfx : f x₀ = Complex.I * g x₀ := sub_eq_zero.mp hpos
        have h0 := h x x₀; rw [hsq _ (mul_mem_sqSet trivial trivial), hfx] at h0
        have hmul : (g x + Complex.I * f x) * g x₀ = 0 := by linear_combination -h0
        have hzero := (mul_eq_zero.mp hmul).resolve_right hx₀
        calc f x = -(Complex.I ^ 2) * f x := by rw [Complex.I_sq]; ring
          _ = Complex.I * g x := by linear_combination -Complex.I * hzero
      · refine Or.inr (Or.inl ⟨hg, hsq, Or.inr fun x ↦ ?_⟩)
        have hfx : f x₀ = -Complex.I * g x₀ := by linear_combination hneg
        have h0 := h x x₀; rw [hsq _ (mul_mem_sqSet trivial trivial), hfx] at h0
        have hmul : (g x - Complex.I * f x) * g x₀ = 0 := by linear_combination -h0
        have hzero := (mul_eq_zero.mp hmul).resolve_right hx₀
        calc f x = -(Complex.I ^ 2) * f x := by rw [Complex.I_sq]; ring
          _ = -Complex.I * g x := by linear_combination Complex.I * hzero
    by_cases hdep : ∃ α : ℂ, ∀ x, f x = α * g x
    · obtain ⟨α, hα⟩ := hdep
      have h1α : 1 + α ^ 2 ≠ 0 := fun h0 ↦ hsq fun z ⟨x, _, y, _, hxy⟩ ↦ by
        have hnot : g (x * σ (σ y)) = 0 := by
          rw [h x (σ y), hα x, hα (σ y)]; linear_combination g x * g (σ y) * h0
        rwa [← hxy, ← hσ y]
      have hM : ∀ x y : S, g (x * σ y) = (1 + α ^ 2) * g x * g y := fun x y ↦ by
        rw [h x y, hα x, hα y]; ring
      obtain ⟨χ, hχ, hχg, hχe⟩ := exists_even_mulHom_of_apply_mul_inv hσ hg h1α hM
      refine Or.inr (Or.inr (Or.inl ⟨χ, α, hχ, hχe,
        fun hI ↦ h1α (by rw [hI, Complex.I_sq]; ring),
        fun hI ↦ h1α (by rw [hI, neg_sq, Complex.I_sq]; ring),
        fun x ↦ ?_, fun x ↦ ?_⟩))
      · rw [← hχg x]; field_simp [h1α]
      · rw [hα x, ← hχg x]; field_simp [h1α]
    · obtain ⟨c₁, c₂, hc₂_sq, hg_rel, hf_rel, hfun, h_f_sigma, h_f_mul⟩ :=
        isCosineSubInv_exists_reflection_coeffs hσ h hg hdep
      rcases mul_eq_zero.mp (show (c₂ - 1) * (c₂ + 1) = 0 by linear_combination hc₂_sq)
        with hpos | hneg
      · have hc₂ : c₂ = 1 := sub_eq_zero.mp hpos
        rcases isCosineSubInv_subcase_A hσ h hg hsq hdep hg_rel
            (fun x ↦ by rw [hf_rel x, hc₂, one_mul]) with h4 | h5
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      · have hc₂ : c₂ = -1 := by linear_combination hneg
        rw [hc₂] at h_f_sigma
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (isCosineSubInv_subcase_B hσ h hg hsq hdep
          hg_rel (fun x ↦ by rw [hf_rel x, hc₂, neg_one_mul]) h_f_sigma h_f_mul)))))
  · rintro (⟨rfl, rfl⟩ | ⟨-, hsq, hf | hf⟩ | ⟨χ, α, -, hχe, hα₁, hα₂, hg, hf⟩ |
        ⟨χ₁, χ₂, δ, -, -, -, h₁e, h₂e, hδ₀, hδ₁, hδ₂, hg, hf⟩ |
        ⟨χ, A, ρ, hχc, -, hA, hAe, hρ, hρe, hII, -, hg, hf⟩ |
        ⟨χ, c, -, -, hc, hg, hf⟩)
    · intro x y; simp
    · intro x y
      rw [hsq (x * σ y) (mul_mem_sqSet trivial trivial), hf x, hf y]
      calc (0 : ℂ) = (1 + Complex.I ^ 2) * (g x * g y) := by rw [Complex.I_sq]; ring
        _ = g x * g y + Complex.I * g x * (Complex.I * g y) := by ring
    · intro x y
      rw [hsq (x * σ y) (mul_mem_sqSet trivial trivial), hf x, hf y]
      calc (0 : ℂ) = (1 + Complex.I ^ 2) * (g x * g y) := by rw [Complex.I_sq]; ring
        _ = g x * g y + -Complex.I * g x * (-Complex.I * g y) := by ring
    · intro x y
      rw [hg (x * σ y), hg x, hg y, hf x, hf y, map_mul, hχe.apply_eq y]
      field_simp [one_add_sq_ne_zero hα₁ hα₂]
    · intro x y
      have hδ_sum : δ⁻¹ + δ ≠ 0 := inv_add_self_ne_zero hδ₀ hδ₁ hδ₂
      have h1d : 1 + δ ^ 2 ≠ 0 := one_add_sq_ne_zero hδ₁ hδ₂
      rw [hg (x * σ y), hg x, hg y, hf x, hf y, map_mul, map_mul, h₁e.apply_eq y, h₂e.apply_eq y]
      field_simp [hδ₀, hδ_sum, h1d]; ring
    · have hcs := χ.idealLayerExt_mul_eq_iff.mpr ⟨hA, hρ, hII⟩
      have hχe : ∀ x, χ (σ x) = χ x := DFunLike.congr_fun hχc
      have hext_e : ∀ x, χ.idealLayerExt A ρ (σ x) = χ.idealLayerExt A ρ x :=
        (isEvenUnder_iff σ _).mp ((isEvenUnder_idealLayerExt_iff hχc).mpr ⟨hAe, hρe⟩)
      have hIf : ∀ x, Complex.I * f x = χ.idealLayerExt A ρ x := fun x ↦ by
        rw [hf x, ← mul_assoc, mul_neg, ← sq, Complex.I_sq]; ring
      have hff : ∀ x y, f x * f y = -(χ.idealLayerExt A ρ x * χ.idealLayerExt A ρ y) :=
        fun x y ↦ by rw [hf x, hf y]; calc
          -Complex.I * χ.idealLayerExt A ρ x * (-Complex.I * χ.idealLayerExt A ρ y)
              = Complex.I ^ 2 * (χ.idealLayerExt A ρ x * χ.idealLayerExt A ρ y) := by ring
          _ = -(χ.idealLayerExt A ρ x * χ.idealLayerExt A ρ y) := by rw [Complex.I_sq]; ring
      rcases hg with hg | hg <;> intro x y
      · rw [hg (x * σ y), hg x, hg y, hIf (x * σ y), hIf x, hIf y, hff x y,
          map_mul, hχe y, hcs x (σ y), hχe y, hext_e y]; ring
      · rw [hg (x * σ y), hg x, hg y, hIf (x * σ y), hIf x, hIf y, hff x y,
          map_mul, hχe y, hcs x (σ y), hχe y, hext_e y]; ring
    · intro x y
      have hcsq : c ^ 2 = -1 / 4 := by
        rcases hc with rfl | rfl <;> simp only [div_pow, neg_sq, Complex.I_sq] <;> norm_num
      rw [hg (x * σ y), hg x, hg y, hf x, hf y, map_mul, map_mul, map_mul, hσ y]
      linear_combination -(χ x - χ (σ x)) * (χ y - χ (σ y)) * hcsq

/-- Every solution pair `(f, g)` of `IsCosineSubInv σ f g` with an involutive automorphism `σ`
consists of abelian functions. -/
theorem IsCosineSubInv.isAbelian {σ : S ≃* S} (hσ : Function.Involutive σ) {f g : S → ℂ}
    (h : IsCosineSubInv σ f g) : IsAbelian f ∧ IsAbelian g := by
  rcases (isCosineSubInv_iff_cases hσ).mp h with
      ⟨rfl, rfl⟩ | ⟨-, hsq, hf | hf⟩ | ⟨χ, α, -, -, -, -, hg, hf⟩ |
      ⟨χ₁, χ₂, δ, -, -, -, -, -, -, -, -, hg, hf⟩ |
      ⟨χ, A, ρ, -, -, hA, -, hρ, -, hII, -, hg, hf⟩ |
      ⟨χ, c, -, -, -, hg, hf⟩
  · exact ⟨isAbelian_zero, isAbelian_zero⟩
  · have hg_ab := IsAbelian.of_eq_zero_on_sqSet fun z hz ↦ hsq z hz
    exact ⟨(show f = Complex.I • g from funext hf) ▸ hg_ab.smul Complex.I, hg_ab⟩
  · have hg_ab := IsAbelian.of_eq_zero_on_sqSet fun z hz ↦ hsq z hz
    exact ⟨(show f = (-Complex.I) • g from funext hf) ▸ hg_ab.smul (-Complex.I), hg_ab⟩
  · rw [show f = (α / (1 + α ^ 2)) • (χ : S → ℂ) from funext hf,
      show g = (1 / (1 + α ^ 2)) • (χ : S → ℂ) from funext hg]
    exact ⟨χ.isAbelian.smul _, χ.isAbelian.smul _⟩
  · rw [show f = (1 / (δ⁻¹ + δ)) • (χ₂ : S → ℂ) - (1 / (δ⁻¹ + δ)) • (χ₁ : S → ℂ) from
        funext fun x ↦ by rw [hf x]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring,
      show g = (δ⁻¹ / (δ⁻¹ + δ)) • (χ₁ : S → ℂ) + (δ / (δ⁻¹ + δ)) • (χ₂ : S → ℂ) from
        funext fun x ↦ by rw [hg x]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
    exact ⟨(χ₂.isAbelian.smul _).sub (χ₁.isAbelian.smul _),
      (χ₁.isAbelian.smul _).add (χ₂.isAbelian.smul _)⟩
  · have hf_ab : IsAbelian f :=
      (show f = (-Complex.I) • χ.idealLayerExt A ρ from funext hf) ▸
        (χ.isAbelian_idealLayerExt hA hρ hII).smul (-Complex.I)
    rcases hg with hg | hg
    · rw [show g = (χ : S → ℂ) + Complex.I • f from funext hg]
      exact ⟨hf_ab, χ.isAbelian.add (hf_ab.smul Complex.I)⟩
    · rw [show g = (χ : S → ℂ) - Complex.I • f from funext hg]
      exact ⟨hf_ab, χ.isAbelian.sub (hf_ab.smul Complex.I)⟩
  · have hχσ : IsAbelian ((χ.comp σ.toMulHom : S →ₙ* ℂ) : S → ℂ) := (χ.comp σ.toMulHom).isAbelian
    rw [show f = c • (χ : S → ℂ) - c • ((χ.comp σ.toMulHom : S →ₙ* ℂ) : S → ℂ) from
        funext fun x ↦ by rw [hf x]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          MulHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMulHom]; ring,
      show g = (1 / 2 : ℂ) • (χ : S → ℂ) +
          (1 / 2 : ℂ) • ((χ.comp σ.toMulHom : S →ₙ* ℂ) : S → ℂ) from
        funext fun x ↦ by rw [hg x]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          MulHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMulHom]; ring]
    exact ⟨(χ.isAbelian.smul _).sub (hχσ.smul _), (χ.isAbelian.smul _).add (hχσ.smul _)⟩

section Continuity

variable [TopologicalSpace S] [ContinuousMul S]

/-- On a topological semigroup, if `(f, g)` satisfies `IsCosineSubInv σ f g` and `g` is
continuous, then `f` is continuous (without assuming continuity of `σ`). -/
theorem IsCosineSubInv.continuous_right {σ : S ≃* S} {f g : S → ℂ} (h : IsCosineSubInv σ f g)
    (hgc : Continuous g) : Continuous f := by
  by_cases hf : f = 0
  · rw [hf]; exact continuous_zero
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, f y₀ ≠ 0 := by by_contra! h0; exact hf (funext h0)
  rw [show f = fun x ↦ (g (x * σ y₀) - g y₀ * g x) / f y₀ from funext fun x ↦ by
    have hxy := h x y₀; field_simp [hy₀]; linear_combination -hxy]
  exact ((hgc.comp (continuous_mul_const (σ y₀))).sub (continuous_const.mul hgc)).div_const (f y₀)

/-- Topological refinement of `isCosineSubInv_iff_cases`: on a topological semigroup, continuity of
`g` forces continuity of `f` as well as continuity of `χ`, `χ₁`, `χ₂`, `A`, `ρ`, and
`fun x ↦ χ (σ x)` across the respective solution families (without assuming continuity of `σ`). -/
theorem IsCosineSubInv.continuous_cases {σ : S ≃* S} (hσ : Function.Involutive σ) {f g : S → ℂ}
    (h : IsCosineSubInv σ f g) (hgc : Continuous g) :
    Continuous f ∧
      ((g = 0 ∧ f = 0) ∨
      (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∧
        ((∀ x, f x = Complex.I * g x) ∨ (∀ x, f x = -Complex.I * g x))) ∨
      (∃ (χ : S →ₙ* ℂ) (α : ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧
        α ≠ Complex.I ∧ α ≠ -Complex.I ∧ Continuous (χ : S → ℂ) ∧
        (∀ x, g x = (1 / (1 + α ^ 2)) * χ x) ∧ (∀ x, f x = (α / (1 + α ^ 2)) * χ x)) ∨
      (∃ (χ₁ χ₂ : S →ₙ* ℂ) (δ : ℂ), (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
        IsEvenUnder σ (χ₁ : S → ℂ) ∧ IsEvenUnder σ (χ₂ : S → ℂ) ∧
        δ ≠ 0 ∧ δ ≠ Complex.I ∧ δ ≠ -Complex.I ∧
        Continuous (χ₁ : S → ℂ) ∧ Continuous (χ₂ : S → ℂ) ∧
        (∀ x, g x = (δ⁻¹ * χ₁ x + δ * χ₂ x) / (δ⁻¹ + δ)) ∧
        (∀ x, f x = (χ₂ x - χ₁ x) / (δ⁻¹ + δ))) ∨
      (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ)
          (hχc : χ.comp σ.toMulHom = χ), (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        Continuous (χ : S → ℂ) ∧ Continuous A ∧ Continuous ρ ∧
        ((∀ x, g x = χ x + Complex.I * f x) ∨ (∀ x, g x = χ x - Complex.I * f x)) ∧
        (∀ x, f x = -Complex.I * χ.idealLayerExt A ρ x)) ∨
      (∃ (χ : S →ₙ* ℂ) (c : ℂ), (χ : S → ℂ) ≠ 0 ∧ χ.comp σ.toMulHom ≠ χ ∧
        (c = Complex.I / 2 ∨ c = -Complex.I / 2) ∧
        Continuous (χ : S → ℂ) ∧ Continuous (fun x ↦ χ (σ x)) ∧
        (∀ x, g x = (χ x + χ (σ x)) / 2) ∧ (∀ x, f x = c * (χ x - χ (σ x))))) := by
  have hfc : Continuous f := h.continuous_right hgc
  refine ⟨hfc, ?_⟩
  rcases (isCosineSubInv_iff_cases hσ).mp h with
      ⟨rfl, rfl⟩ | ⟨hg0, hsq, hf⟩ | ⟨χ, α, hχ, hχe, hα₁, hα₂, hg, hf⟩ |
      ⟨χ₁, χ₂, δ, h₁, h₂, hne, h₁e, h₂e, hδ₀, hδ₁, hδ₂, hg, hf⟩ |
      ⟨χ, A, ρ, hχc, hχ, hA, hAe, hρ, hρe, hII, hne, hg, hf⟩ |
      ⟨χ, c, hχ, hneq, hc, hg, hf⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨hg0, hsq, hf⟩)
  · have hχc : Continuous (χ : S → ℂ) := continuous_char_of_eq_const_mul hgc
      (div_ne_zero one_ne_zero (one_add_sq_ne_zero hα₁ hα₂)) hg
    exact Or.inr (Or.inr (Or.inl ⟨χ, α, hχ, hχe, hα₁, hα₂, hχc, hg, hf⟩))
  · obtain ⟨hc₁, hc₂⟩ := continuous_chars_of_eq_div hgc h₁ h₂ hne hδ₀ hδ₁ hδ₂ hg
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨χ₁, χ₂, δ, h₁, h₂, hne, h₁e, h₂e, hδ₀, hδ₁, hδ₂, hc₁, hc₂, hg, hf⟩)))
  · have hχ_cont : Continuous (χ : S → ℂ) := by
      rcases hg with hg | hg
      · rw [show (χ : S → ℂ) = fun x ↦ g x - Complex.I * f x from
          funext fun x ↦ by rw [hg x]; ring]
        exact hgc.sub (continuous_const.mul hfc)
      · rw [show (χ : S → ℂ) = fun x ↦ g x + Complex.I * f x from
          funext fun x ↦ by rw [hg x]; ring]
        exact hgc.add (continuous_const.mul hfc)
    have hext_cont : Continuous (χ.idealLayerExt A ρ) := by
      rw [show χ.idealLayerExt A ρ = fun x ↦ Complex.I * f x from funext fun x ↦ by
        rw [hf x, ← mul_assoc, mul_neg, ← sq, Complex.I_sq]; ring]
      exact continuous_const.mul hfc
    obtain ⟨hAc, hρc⟩ := MulHom.continuous_of_continuous_idealLayerExt hext_cont hχ_cont
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨χ, A, ρ, hχc, hχ, hA, hAe, hρ, hρe, hII, hne, hχ_cont, hAc, hρc, hg, hf⟩))))
  · let χ' : S →ₙ* ℂ := χ.comp σ.toMulHom
    let ψ : Bool → (S →ₙ* ℂ) := fun t ↦ bif t then χ else χ'
    have hinj : Set.InjOn ψ (Finset.univ : Finset Bool) := fun t₁ _ t₂ _ ht ↦ by
      cases t₁ <;> cases t₂ <;> first | rfl | exact absurd ht hneq.symm | exact absurd ht hneq
    have hχ' : (χ' : S → ℂ) ≠ 0 := by
      rw [show χ' = charInvPullback σ χ from (charInvPullback_def σ χ).symm]
      exact (charInvPullback_ne_zero_iff σ χ).mpr hχ
    have hneψ : ∀ t ∈ (Finset.univ : Finset Bool), (ψ t : S → ℂ) ≠ 0 := fun t _ ↦ by
      cases t <;> simpa [ψ] using ‹_›
    have hcoeff : ∀ t ∈ (Finset.univ : Finset Bool), (1 / 2 : ℂ) ≠ 0 := fun _ _ ↦ by norm_num
    have hsum : (fun x ↦ ∑ t ∈ (Finset.univ : Finset Bool), (1 / 2 : ℂ) * ψ t x) = g :=
      funext fun x ↦ by
        simp only [Fintype.sum_bool, ψ, χ', Bool.cond_true, Bool.cond_false,
          MulHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMulHom, hg x]; ring
    have hcont := MulHom.continuous_of_continuous_sum Finset.univ hinj hneψ hcoeff (hsum ▸ hgc)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨χ, c, hχ, hneq, hc,
      hcont true (Finset.mem_univ true), hcont false (Finset.mem_univ false), hg, hf⟩))))

end Continuity

section Counterexample

/-- Sharpness counterexample for Section 4: on `Multiplicative ℝ` with inversion
`σ (ofAdd x) = ofAdd (-x)`, the pair `f (ofAdd x) = sin x`, `g (ofAdd x) = cos x` satisfies
`IsCosineSubInv σ f g`, while all five un-repaired solution families of `\label{TE3}` fail
(even when `χ₁, χ₂` are allowed to vanish in Case (4) and `A` is allowed to vanish in Case (5)). -/
theorem cos_sin_isCosineSubInv_not_first_five_cases :
    (let σ : Multiplicative ℝ ≃* Multiplicative ℝ := MulEquiv.inv (Multiplicative ℝ)
    let g : Multiplicative ℝ → ℂ := fun x ↦ (Real.cos (Multiplicative.toAdd x) : ℂ)
    let f : Multiplicative ℝ → ℂ := fun x ↦ (Real.sin (Multiplicative.toAdd x) : ℂ)
    Function.Involutive σ ∧
      (∀ x : ℝ, σ (Multiplicative.ofAdd x) = Multiplicative.ofAdd (-x)) ∧
      IsCosineSubInv σ f g ∧
      ¬ ((g = 0 ∧ f = 0) ∨
        (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set (Multiplicative ℝ)), g z = 0) ∧
          ((∀ x, f x = Complex.I * g x) ∨ (∀ x, f x = -Complex.I * g x))) ∨
        (∃ (χ : Multiplicative ℝ →ₙ* ℂ) (α : ℂ), (χ : Multiplicative ℝ → ℂ) ≠ 0 ∧
          IsEvenUnder σ (χ : Multiplicative ℝ → ℂ) ∧ α ≠ Complex.I ∧ α ≠ -Complex.I ∧
          (∀ x, g x = (1 / (1 + α ^ 2)) * χ x) ∧ (∀ x, f x = (α / (1 + α ^ 2)) * χ x)) ∨
        (∃ (χ₁ χ₂ : Multiplicative ℝ →ₙ* ℂ) (δ : ℂ), χ₁ ≠ χ₂ ∧
          IsEvenUnder σ (χ₁ : Multiplicative ℝ → ℂ) ∧
          IsEvenUnder σ (χ₂ : Multiplicative ℝ → ℂ) ∧
          δ ≠ 0 ∧ δ ≠ Complex.I ∧ δ ≠ -Complex.I ∧
          (∀ x, g x = (δ⁻¹ * χ₁ x + δ * χ₂ x) / (δ⁻¹ + δ)) ∧
          (∀ x, f x = (χ₂ x - χ₁ x) / (δ⁻¹ + δ))) ∨
        (∃ (χ : Multiplicative ℝ →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ)
            (ρ : ↥χ.primeLayer → ℂ) (hχc : χ.comp σ.toMulHom = χ),
          (χ : Multiplicative ℝ → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsEvenOnNonNull χ σ hχc A ∧
          χ.IsPrimeLayerMultiplier ρ ∧ IsEvenOnPrimeLayer χ σ hχc ρ ∧
          χ.IsNonPrimeAnnihilated ρ ∧
          ((∀ x, g x = χ x + Complex.I * f x) ∨ (∀ x, g x = χ x - Complex.I * f x)) ∧
          (∀ x, f x = -Complex.I * χ.idealLayerExt A ρ x)))) := by
  intro σ g f
  refine ⟨inv_inv, fun _ ↦ rfl, fun a b ↦ ?_, ?_⟩
  · have hsub : Multiplicative.toAdd (a * σ b) =
        Multiplicative.toAdd a - Multiplicative.toAdd b := by
      change Multiplicative.toAdd (a * b⁻¹) = Multiplicative.toAdd a - Multiplicative.toAdd b
      rw [toAdd_mul, toAdd_inv, sub_eq_add_neg]
    simp only [g, f, hsub, Real.cos_sub, Complex.ofReal_add, Complex.ofReal_mul]
  · let p : Multiplicative ℝ := Multiplicative.ofAdd (Real.pi / 2)
    have hfp : f p = 1 := by simp [f, p]
    have hfσp : f (σ p) = -1 := by
      change (Real.sin (Multiplicative.toAdd ((Multiplicative.ofAdd (Real.pi / 2))⁻¹)) : ℂ) = -1
      rw [toAdd_inv, toAdd_ofAdd, Real.sin_neg, Real.sin_pi_div_two]; norm_num
    have hne_f : f (σ p) ≠ f p := by rw [hfσp, hfp]; norm_num
    rintro (⟨-, hf0⟩ | ⟨-, hsq, -⟩ | ⟨χ, α, -, hχe, -, -, -, hf⟩ |
        ⟨χ₁, χ₂, δ, -, h₁e, h₂e, -, -, -, -, hf⟩ |
        ⟨χ, A, ρ, hχc, -, -, hAe, -, hρe, -, -, hf⟩)
    · have hp0 : f p = 0 := congrFun hf0 p
      rw [hfp] at hp0; exact one_ne_zero hp0
    · have hg1 : g (1 * 1) = 0 := hsq (1 * 1) (mul_mem_sqSet trivial trivial)
      simp [g] at hg1
    · apply hne_f; rw [hf (σ p), hf p, hχe.apply_eq p]
    · apply hne_f; rw [hf (σ p), hf p, h₁e.apply_eq p, h₂e.apply_eq p]
    · apply hne_f
      have hext_e : ∀ x, χ.idealLayerExt A ρ (σ x) = χ.idealLayerExt A ρ x :=
        (isEvenUnder_iff σ _).mp ((isEvenUnder_idealLayerExt_iff hχc).mpr ⟨hAe, hρe⟩)
      rw [hf (σ p), hf p, hext_e p]

/-- Complex-valued sine function on `Multiplicative ℝ`. -/
noncomputable def trigSin (x : Multiplicative ℝ) : ℂ :=
  Real.sin (Multiplicative.toAdd x)

theorem trigSin_def :
    trigSin = fun x ↦ Complex.ofReal (Real.sin (Multiplicative.toAdd x)) :=
  rfl

@[simp, grind =] theorem trigSin_apply (x : Multiplicative ℝ) :
    trigSin x = Real.sin (Multiplicative.toAdd x) :=
  rfl

/-- Complex-valued cosine function on `Multiplicative ℝ`. -/
noncomputable def trigCos (x : Multiplicative ℝ) : ℂ :=
  Real.cos (Multiplicative.toAdd x)

theorem trigCos_def :
    trigCos = fun x ↦ Complex.ofReal (Real.cos (Multiplicative.toAdd x)) :=
  rfl

@[simp, grind =] theorem trigCos_apply (x : Multiplicative ℝ) :
    trigCos x = Real.cos (Multiplicative.toAdd x) :=
  rfl

/-- Non-degenerate trigonometric witness on `Multiplicative ℝ` with inversion:
`f (ofAdd x) = sin x`, `g (ofAdd x) = cos x` satisfies `IsCosineSubInv`. -/
theorem isCosineSubInv_sin_cos :
    IsCosineSubInv (MulEquiv.inv (Multiplicative ℝ)) trigSin trigCos :=
  cos_sin_isCosineSubInv_not_first_five_cases.2.2.1

end Counterexample

end MainTheorems

end Papers.arxiv_2210_06181

end
