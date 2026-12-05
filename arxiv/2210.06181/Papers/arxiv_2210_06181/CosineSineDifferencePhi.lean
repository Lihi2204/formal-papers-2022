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
public import Papers.arxiv_2210_06181.Defs

/-!
# Cosine–Sine Difference Law: Lemmas and Character-Sine Classification (`arXiv:2210.06181v1`)

Symmetry, associativity, linear-independence structure, eight-family character-sine
classification, abelianness, and automatic continuity for complex-valued solutions `(f, g)` of
`f (x * σ y) = f x * g y + f y * g x - g x * g y` on an arbitrary semigroup `S` with an
involutive automorphism `σ : S ≃* S`.

## Main declarations

- **Symmetry and associativity lemmas**:
  `IsCosineSineDiffInv.apply_mul_eq_invPullback_mul_swap`,
  `IsCosineSineDiffInv.apply_mul_three_eq_invPullback`,
  `IsCosineSineDiffInv.assoc_identity`, `IsCosineSineDiffInv.assoc_identity_inv`,
  `IsCosineSineDiffInv.linIndep_structure`.
- **Eight-family character-sine classification**:
  `isCosineSineDiffInv_iff_phi_cases`, `IsCosineSineDiffInv.isAbelian`,
  `IsCosineSineDiffInv.continuous_right`, `IsCosineSineDiffInv.continuous_phi_cases`.

## Source correspondence

Corresponds to Section 6 of
`Levi_Civita_with_involutive.tex` (`arXiv:2210.06181v1`).

All declarations in this module live in `namespace Papers.arxiv_2210_06181`.

## Formalization notes

None (the ideal-layer nonzero-additive discrepancy occurs in Corollary `\label{Cor1}` in
`Papers.arxiv_2210_06181.CosineSineDifference`).
-/

@[expose] public section

namespace Papers.arxiv_2210_06181

open Semigroup MulHom

section Lemmas

variable {S : Type*} [Semigroup S]

/-- For a solution `(f, g)` of `f (x * σ y) = f x * g y + f y * g x - g x * g y` with
involutive automorphism `σ`, `f (x * y) = f (σ (y * x))` for all `x, y : S`. -/
theorem IsCosineSineDiffInv.apply_mul_eq_invPullback_mul_swap {σ : S ≃* S} {f g : S → ℂ}
    (h : IsCosineSineDiffInv σ f g) (hσ : Function.Involutive σ) (x y : S) :
    f (x * y) = f (σ (y * x)) := by
  have hsym : f (x * σ (σ y)) = f (σ y * σ x) := by
    rw [h x (σ y), h (σ y) x]; ring
  simpa only [hσ y, ← map_mul σ y x] using hsym

/-- For a solution `(f, g)` of `f (x * σ y) = f x * g y + f y * g x - g x * g y` with
involutive automorphism `σ`, three-factor products satisfy `f (x * y * z) = f (σ (x * y * z))`. -/
theorem IsCosineSineDiffInv.apply_mul_three_eq_invPullback {σ : S ≃* S} {f g : S → ℂ}
    (h : IsCosineSineDiffInv σ f g) (hσ : Function.Involutive σ) (x y z : S) :
    f (x * y * z) = f (σ (x * y * z)) := by
  calc
    f (x * y * z) = f (σ (z * (x * y))) := h.apply_mul_eq_invPullback_mul_swap hσ (x * y) z
    _ = f (σ ((z * x) * y)) := by rw [← mul_assoc]
    _ = f (y * (z * x)) := (h.apply_mul_eq_invPullback_mul_swap hσ y (z * x)).symm
    _ = f ((y * z) * x) := by rw [← mul_assoc]
    _ = f (σ (x * (y * z))) := h.apply_mul_eq_invPullback_mul_swap hσ (y * z) x
    _ = f (σ (x * y * z)) := by rw [← mul_assoc]

/-- Associativity identity for solutions `(f, g)` of the cosine–sine difference equation with
automorphism `σ`. -/
theorem IsCosineSineDiffInv.assoc_identity {σ : S ≃* S} {f g : S → ℂ}
    (h : IsCosineSineDiffInv σ f g) (x y z : S) :
    (f x - g x) * (g (y * z) - g y * g z) =
      (f z - g z) * g (x * σ y) + g x * (f y * g z - f (y * z)) := by
  have h1 := h (x * σ y) z
  have h2 := h x (y * z)
  rw [mul_assoc, ← map_mul σ y z, h x y] at h1
  linear_combination h1 - h2

/-- Involutive associativity identity for solutions `(f, g)` of the cosine–sine difference
equation with involutive automorphism `σ`. -/
theorem IsCosineSineDiffInv.assoc_identity_inv {σ : S ≃* S} {f g : S → ℂ}
    (h : IsCosineSineDiffInv σ f g) (hσ : Function.Involutive σ) (x y z : S) :
    (f x - g x) * (g (y * z) - g y * g z) =
      (f z - g z) * g (x * σ y) + g x * g y * (g (σ z) - f (σ z)) +
        g x * f y * (g z - g (σ z)) := by
  have hid := h.assoc_identity x y z
  have hyz : f (y * z) = f y * g (σ z) + f (σ z) * g y - g y * g (σ z) := by
    simpa only [hσ z] using h y (σ z)
  rw [hyz] at hid
  linear_combination hid

/-- Structural identities for linearly independent solutions `(f, g)` of the cosine–sine
difference functional equation with an involutive automorphism `σ`. -/
theorem IsCosineSineDiffInv.linIndep_structure {σ : S ≃* S} {f g : S → ℂ}
    (h : IsCosineSineDiffInv σ f g) (hσ : Function.Involutive σ)
    (hli : ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0) :
    ∃ (h₁ k₁ : S → ℂ) (α β : ℂ),
      (∀ x y, g (x * σ y) = f x * h₁ y + g x * k₁ y) ∧
      (∀ y, h₁ y + k₁ y = α * g y + β * f y) ∧
      (∀ x, g x = (1 - β) * g (σ x) + β * f (σ x)) ∧
      (∀ x, α * (f (σ x) - g (σ x)) = f x - g x) ∧
      (α = -1 ∨ α = 1) ∧
      (α = 1 → β = 0 ∧ (∀ x, g (σ x) = g x) ∧ (∀ x, f (σ x) = f x)) := by
  have hfg : f - g ≠ 0 := fun h0 ↦
    one_ne_zero (hli 1 (-1) (by simpa [one_smul, neg_smul, sub_eq_add_neg] using h0)).1
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, f z₀ - g z₀ ≠ 0 := by
    by_contra! hcon; exact hfg (funext hcon)
  let h₁ : S → ℂ := fun y ↦ (g (y * z₀) - g y * g z₀) / (f z₀ - g z₀)
  let k₁ : S → ℂ := fun y ↦
    (f (y * z₀) - f y * g z₀ - g (y * z₀) + g y * g z₀) / (f z₀ - g z₀)
  have hgσ : ∀ x y, g (x * σ y) = f x * h₁ y + g x * k₁ y := fun x y ↦ by
    apply mul_left_cancel₀ hz₀
    have ha := h.assoc_identity x y z₀
    have hh : (f z₀ - g z₀) * h₁ y = g (y * z₀) - g y * g z₀ := mul_div_cancel₀ _ hz₀
    have hk : (f z₀ - g z₀) * k₁ y =
        f (y * z₀) - f y * g z₀ - g (y * z₀) + g y * g z₀ := mul_div_cancel₀ _ hz₀
    rw [mul_add, mul_left_comm _ (f x), hh, mul_left_comm _ (g x), hk]
    linear_combination -ha
  have hcoeff_inv : ∀ y z,
      g (y * z) - g y * g z = (f z - g z) * h₁ y ∧
      -(g (y * z) - g y * g z) = (f z - g z) * k₁ y +
        g y * (g (σ z) - f (σ z)) + f y * (g z - g (σ z)) := fun y z ↦
    hli (g (y * z) - g y * g z - (f z - g z) * h₁ y)
      (-(g (y * z) - g y * g z) - ((f z - g z) * k₁ y +
        g y * (g (σ z) - f (σ z)) + f y * (g z - g (σ z)))) (funext fun x ↦ by
      have ha := h.assoc_identity_inv hσ x y z
      rw [hgσ x y] at ha
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination ha) |>.imp (fun h1 ↦ by linear_combination h1)
        (fun h2 ↦ by linear_combination h2)
  have hadd_hk : ∀ y z,
      (f z - g z) * (h₁ y + k₁ y) = g y * (f (σ z) - g (σ z)) + f y * (g (σ z) - g z) := by
    intro y z
    obtain ⟨e1, e2⟩ := hcoeff_inv y z
    linear_combination -e1 - e2
  let α : ℂ := (f (σ z₀) - g (σ z₀)) / (f z₀ - g z₀)
  let β : ℂ := (g (σ z₀) - g z₀) / (f z₀ - g z₀)
  have hsum : ∀ y, h₁ y + k₁ y = α * g y + β * f y := fun y ↦ by
    rw [← mul_div_cancel_left₀ (h₁ y + k₁ y) hz₀, hadd_hk y z₀]
    simp only [α, β]; ring
  have hf_mul : ∀ y z, f (y * z) = f y * g z + (f z - g z) * (α * g y + β * f y) := by
    intro y z
    have hc := (hli (g (y * z) - g y * g z - (f z - g z) * h₁ y)
      (-(g (y * z) - g y * g z) - ((f z - g z) * k₁ y + f y * g z - f (y * z)))
      (funext fun x ↦ by
        have ha := h.assoc_identity x y z
        rw [hgσ x y] at ha
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination ha)).2
    have e1 := (hcoeff_inv y z).1
    have hsumy := hsum y
    linear_combination hc + e1 + (f z - g z) * hsumy
  have hfg_pair : ∀ z, g z = (1 - β) * g (σ z) + β * f (σ z) ∧
      α * (f (σ z) - g (σ z)) = f z - g z := fun z ↦
    hli ((1 - β) * g (σ z) + β * f (σ z) - g z) (α * (f (σ z) - g (σ z)) - (f z - g z))
      (funext fun y ↦ by
        have hm := hf_mul y (σ z)
        have he := h y z
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination he - hm) |>.imp (fun h1 ↦ by linear_combination -h1)
          (fun h2 ↦ by linear_combination h2)
  have hα_sq : α ^ 2 = 1 := by
    have h1 := (hfg_pair z₀).2
    have h2 : α * (f z₀ - g z₀) = f (σ z₀) - g (σ z₀) := by
      simpa only [hσ z₀] using (hfg_pair (σ z₀)).2
    exact mul_right_cancel₀ hz₀ (by linear_combination α * h2 + h1)
  refine ⟨h₁, k₁, α, β, hgσ, hsum, fun z ↦ (hfg_pair z).1, fun z ↦ (hfg_pair z).2,
    sq_eq_one_iff.mp hα_sq |>.symm, fun hα1 ↦ ?_⟩
  have hdiff : ∀ z, f (σ z) - g (σ z) = f z - g z := fun z ↦ by
    have hz := (hfg_pair z).2; rw [hα1, one_mul] at hz; exact hz
  have hβ0 : β = 0 := by
    have hg1 := (hfg_pair z₀).1
    have hg2 : g (σ z₀) = (1 - β) * g z₀ + β * f z₀ := by
      simpa only [hσ z₀] using (hfg_pair (σ z₀)).1
    have h2β : 2 * β * (f z₀ - g z₀) = 0 := by
      linear_combination -hg1 - hg2 - β * hdiff z₀
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h2β).resolve_right hz₀)).resolve_left two_ne_zero
  refine ⟨hβ0, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hg1 := (hfg_pair z).1; rw [hβ0] at hg1; linear_combination -hg1
  · have hg1 := (hfg_pair z).1; rw [hβ0] at hg1
    have hd := hdiff z; linear_combination hd - hg1

end Lemmas

section Classification

variable {S : Type*} [Semigroup S]

private lemma isCosineSineDiffInv_eq_zero_or_two_smul_of_sqSet {σ : S ≃* S}
    {f g : S → ℂ} (h : IsCosineSineDiffInv σ f g)
    (hsq : ∀ z ∈ sqSet (Set.univ : Set S), f z = 0) (hf0 : f ≠ 0) :
    g = 0 ∨ ∀ x, g x = 2 * f x := by
  have hprod : ∀ x y, (g x - f x) * (g y - f y) = f x * f y := fun x y ↦ by
    have hxy := h x y
    rw [hsq _ (mul_mem_sqSet trivial trivial)] at hxy
    linear_combination hxy
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, f y₀ ≠ 0 := by by_contra! hcon; exact hf0 (funext hcon)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [sq] using hprod y₀ y₀) with hpos | hneg
  · exact Or.inr fun x ↦ by
      have hxy := hprod x y₀; rw [hpos] at hxy; linear_combination mul_right_cancel₀ hy₀ hxy
  · exact Or.inl (funext fun x ↦ by
      have hxy := hprod x y₀; rw [hneg] at hxy
      have hcancel : -(g x - f x) = f x := mul_right_cancel₀ hy₀ (by linear_combination hxy)
      simp only [Pi.zero_apply]; linear_combination -hcancel)

private lemma isCosineSineDiffInv_dep_case {σ : S ≃* S} (hσ : Function.Involutive σ)
    {f g : S → ℂ} (h : IsCosineSineDiffInv σ f g) (hf0 : f ≠ 0)
    (hsq_ne : ∃ z ∈ sqSet (Set.univ : Set S), f z ≠ 0)
    (hdep : ¬∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0) :
    ∃ (χ : S →ₙ* ℂ) (β : ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧ β ≠ 0 ∧
      β ≠ 1 / 2 ∧ (∀ x, f x = β ^ 2 / (2 * β - 1) * χ x) ∧ (∀ x, g x = β * χ x) := by
  push Not at hdep
  obtain ⟨a, b, hab0, hlin⟩ := hdep
  have hb0 : b ≠ 0 := fun hb ↦ by
    have ha0 : a ≠ 0 := fun ha ↦ hlin ha hb
    rw [hb, zero_smul, add_zero] at hab0
    exact hf0 (funext fun x ↦ (mul_eq_zero.mp (congrFun hab0 x)).resolve_left ha0)
  let δ : ℂ := -a / b
  have hg_eq : ∀ x, g x = δ * f x := fun x ↦ by
    have hx := congrFun hab0 x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    simp only [δ]; field_simp [hb0]; linear_combination hx
  have hmul : ∀ x y, f (x * σ y) = (2 * δ - δ ^ 2) * f x * f y := fun x y ↦ by
    rw [h x y, hg_eq x, hg_eq y]; ring
  have hlam0 : 2 * δ - δ ^ 2 ≠ 0 := fun h0 ↦ by
    obtain ⟨_, ⟨x, _, y, _, rfl⟩, hxy⟩ := hsq_ne
    have hfx := hmul x (σ y); rw [hσ y, h0, zero_mul, zero_mul] at hfx
    exact hxy hfx
  have hδ0 : δ ≠ 0 := fun h0 ↦ hlam0 (by rw [h0]; ring)
  have h2δ : 2 - δ ≠ 0 := fun h0 ↦ hlam0 (by linear_combination δ * h0)
  obtain ⟨χ, hχ0, hχ_eq, hχ_even⟩ :=
    exists_even_mulHom_of_apply_mul_inv hσ hf0 hlam0 hmul
  let β : ℂ := δ / (2 * δ - δ ^ 2)
  have h2β : 2 * β - 1 = δ ^ 2 / (2 * δ - δ ^ 2) := by
    simp only [β]; field_simp [hlam0, h2δ]; ring
  refine ⟨χ, β, hχ0, hχ_even, div_ne_zero hδ0 hlam0, fun hhalf ↦ hlam0 ?_,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · have h2β0 : 2 * β - 1 = 0 := by rw [hhalf]; ring
    rw [h2β0] at h2β
    have hδsq : δ ^ 2 = 0 := by
      have := congrArg (· * (2 * δ - δ ^ 2)) h2β
      simpa [div_mul_cancel₀ _ hlam0] using this.symm
    have hδz := sq_eq_zero_iff.mp hδsq; rw [hδz]; ring
  · rw [← hχ_eq x, h2β]; simp only [β]; field_simp [hlam0, hδ0, h2δ]
  · rw [← hχ_eq x, hg_eq x]; simp only [β]; field_simp [hlam0, h2δ]

private lemma isCosineSineDiffInv_subcase_alpha_one {σ : S ≃* S}
    {f g : S → ℂ} (hf0 : f ≠ 0) (hsq_ne : ∃ z ∈ sqSet (Set.univ : Set S), f z ≠ 0)
    (hli : ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0)
    (hcsd : IsCosineSineDiff f g) (heven_f : ∀ x, f (σ x) = f x)
    (heven_g : ∀ x, g (σ x) = g x) :
    (∃ (χ₁ χ₂ : S →ₙ* ℂ) (c₁ : ℂ),
      (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
      IsEvenUnder σ (χ₁ : S → ℂ) ∧ IsEvenUnder σ (χ₂ : S → ℂ) ∧
      c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
      (∀ x, f x = (χ₁ x + χ₂ x) / 2 + (c₁ ^ 2 + 1) / (2 * c₁) * ((χ₁ x - χ₂ x) / 2)) ∧
      (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2))) ∨
    (∃ (χ : S →ₙ* ℂ) (ϕ : S → ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧
      ϕ ≠ 0 ∧ IsEvenUnder σ ϕ ∧ (∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) ∧
      (∀ x, f x = (1 / 2 : ℂ) * ϕ x + χ x) ∧ (∀ x, g x = ϕ x + χ x)) ∨
    (∃ (χ : S →ₙ* ℂ) (ϕ : S → ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧
      ϕ ≠ 0 ∧ IsEvenUnder σ ϕ ∧ (∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) ∧
      (∀ x, f x = ϕ x + χ x) ∧ (∀ x, g x = χ x)) := by
  rcases isCosineSineDiff_iff_phi_cases.mp hcsd with
      ⟨rfl, rfl⟩ | ⟨_, hsq, rfl⟩ | ⟨_, hsq, _⟩ |
      ⟨χ, β, _, hβ0, hβh, hf_eq, hg_eq⟩ |
      ⟨χ₁, χ₂, c₁, h₁, h₂, hne, hc₁0, hc₁m1, hc₁1, hf_eq, hg_eq⟩ |
      ⟨χ, ϕ, hχ, hϕ0, hϕ, hf_eq, hg_eq⟩ |
      ⟨χ, ϕ, hχ, hϕ0, hϕ, hf_eq, hg_eq⟩
  · exact absurd rfl hf0
  · obtain ⟨z, hz, hfz⟩ := hsq_ne; exact absurd (hsq z hz) hfz
  · obtain ⟨z, hz, hfz⟩ := hsq_ne; exact absurd (hsq z hz) hfz
  · have h2β : 2 * β - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hβh (by linear_combination h / 2)
    have hzero := hli (2 * β - 1) (-β) (funext fun x ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hf_eq x, hg_eq x]
      field_simp [h2β]; ring)
    exact absurd hzero.2 (neg_ne_zero.mpr hβ0)
  · have hc_ne : c₁ ^ 2 - 1 ≠ 0 := fun h0 ↦
      (sq_eq_one_iff.mp (sub_eq_zero.mp h0)).elim hc₁1 hc₁m1
    have hdiff_even : ∀ x, χ₁ (σ x) - χ₂ (σ x) = χ₁ x - χ₂ x := fun x ↦ by
      have hx1 : (c₁ ^ 2 - 1) / (2 * c₁) * (χ₁ (σ x) - χ₂ (σ x)) =
          g (σ x) - (2 * f (σ x) - g (σ x)) := by
        rw [hf_eq (σ x), hg_eq (σ x)]; field_simp [hc₁0]; ring
      have hx2 : (c₁ ^ 2 - 1) / (2 * c₁) * (χ₁ x - χ₂ x) =
          g x - (2 * f x - g x) := by
        rw [hf_eq x, hg_eq x]; field_simp [hc₁0]; ring
      rw [heven_f x, heven_g x] at hx1
      exact mul_left_cancel₀ (div_ne_zero hc_ne (mul_ne_zero two_ne_zero hc₁0)) (hx1.trans hx2.symm)
    have hsum_even : ∀ x, χ₁ (σ x) + χ₂ (σ x) = χ₁ x + χ₂ x := fun x ↦ by
      have hgσ := hg_eq (σ x); have hgx := hg_eq x
      rw [heven_g x] at hgσ
      linear_combination -2 * (hgσ - hgx) - c₁ * hdiff_even x
    refine Or.inl ⟨χ₁, χ₂, c₁, h₁, h₂, hne,
      (isEvenUnder_iff σ (χ₁ : S → ℂ)).mpr fun x ↦ by
        linear_combination (hsum_even x + hdiff_even x) / 2,
      (isEvenUnder_iff σ (χ₂ : S → ℂ)).mpr fun x ↦ by
        linear_combination (hsum_even x - hdiff_even x) / 2,
      hc₁0, hc₁m1, hc₁1, hf_eq, hg_eq⟩
  · have hχ_even : IsEvenUnder σ (χ : S → ℂ) := (isEvenUnder_iff σ _).mpr fun x ↦ by
      have h1 : χ x = 2 * f x - g x := by rw [hf_eq x, hg_eq x]; ring
      have h2 : χ (σ x) = 2 * f (σ x) - g (σ x) := by rw [hf_eq (σ x), hg_eq (σ x)]; ring
      rw [h2, h1, heven_f x, heven_g x]
    have hϕ_even : IsEvenUnder σ ϕ := (isEvenUnder_iff σ _).mpr fun x ↦ by
      have h1 := hg_eq (σ x); have h2 := hg_eq x
      rw [heven_g x, hχ_even.apply_eq x] at h1; linear_combination h2 - h1
    exact Or.inr (Or.inl ⟨χ, ϕ, hχ, hχ_even, hϕ0, hϕ_even, hϕ, hf_eq, hg_eq⟩)
  · have hχ_even : IsEvenUnder σ (χ : S → ℂ) := (isEvenUnder_iff σ _).mpr fun x ↦ by
      rw [← hg_eq (σ x), ← hg_eq x, heven_g x]
    have hϕ_even : IsEvenUnder σ ϕ := (isEvenUnder_iff σ _).mpr fun x ↦ by
      have h1 := hf_eq (σ x); have h2 := hf_eq x
      rw [heven_f x, hχ_even.apply_eq x] at h1; linear_combination h2 - h1
    exact Or.inr (Or.inr ⟨χ, ϕ, hχ, hχ_even, hϕ0, hϕ_even, hϕ, hf_eq, hg_eq⟩)

private lemma isCosineSineDiffInv_subcase_alpha_neg_one {σ : S ≃* S}
    (hσ : Function.Involutive σ) {f g : S → ℂ} (h : IsCosineSineDiffInv σ f g) (hf0 : f ≠ 0)
    (hli : ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0)
    {β : ℂ} (hg_rel : ∀ x, g x = (1 - β) * g (σ x) + β * f (σ x))
    (hdiff : ∀ x, -(f (σ x) - g (σ x)) = f x - g x) :
    ∃ χ : S →ₙ* ℂ, (χ : S → ℂ) ≠ 0 ∧ ¬IsEvenUnder σ (χ : S → ℂ) ∧
      (∀ x, f x = (χ x + χ (σ x)) / 2) ∧ ((∀ x, g x = χ x) ∨ (∀ x, g x = χ (σ x))) := by
  have heven_eq : ∀ x, f x + f (σ x) = g x + g (σ x) := fun x ↦ by
    linear_combination -hdiff x
  have hS2 : ∀ x y, f (x * y) = f x * g (σ y) + g x * (g y - f y) := fun x y ↦ by
    have hxy := h x (σ y); rw [hσ y] at hxy; linear_combination hxy - g x * hdiff y
  have hS3 : ∀ x y, f (σ (x * y)) = f (σ x) * g y + g (σ x) * (f y - g y) := fun x y ↦ by
    have hxy := h (σ x) y; rw [map_mul σ x y]; linear_combination hxy
  have hqor1 : ∀ x y z, (g (y * z) - f (y * z)) * (g x + g (σ x)) =
      f (σ x) * g (y * z) - f x * g (σ (y * z)) := fun x y z ↦ by
    have h3 : f (x * (y * z)) = f (σ (x * (y * z))) := by
      simpa only [mul_assoc] using h.apply_mul_three_eq_invPullback hσ x y z
    rw [hS2 x (y * z), hS3 x (y * z)] at h3
    linear_combination h3
  have heven_f_eq : ∀ x, f (σ x) = f x := by
    by_cases hge0 : ∀ y z, g (y * z) + g (σ (y * z)) = 0
    · have hqor2 : ∀ x y, f (σ x) * g y + f x * g (σ y) = (g x - g (σ x)) * (f y - g y) :=
        fun x y ↦ by
          have hs := congrArg₂ (· + ·) (hS2 x y) (hS3 x y)
          have hfe0 : f (x * y) + f (σ (x * y)) = 0 := (heven_eq (x * y)).trans (hge0 x y)
          rw [hfe0] at hs; linear_combination -hs
      have heven_prod : ∀ x y, (f x + f (σ x)) * (g y + g (σ y)) = 0 := fun x y ↦ by
        have e1 := hqor2 x y
        have e2 : f x * g y + f (σ x) * g (σ y) = (g (σ x) - g x) * (f y - g y) := by
          simpa only [hσ x] using hqor2 (σ x) y
        linear_combination e1 + e2
      have hfe_zero : ∀ x, f x + f (σ x) = 0 := fun x ↦ by
        have hx := heven_prod x x
        rw [← heven_eq x] at hx
        exact sq_eq_zero_iff.mp (by simpa [sq] using hx)
      have hge_zero : ∀ x, g x + g (σ x) = 0 := fun x ↦ (heven_eq x).symm.trans (hfe_zero x)
      have hlin := hli β (2 - β) (funext fun x ↦ by
        have hr := hg_rel x
        have hfσ : f (σ x) = -f x := by linear_combination hfe_zero x
        have hgσ : g (σ x) = -g x := by linear_combination hge_zero x
        rw [hfσ, hgσ] at hr
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination hr)
      exact False.elim ((two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination hlin.1 + hlin.2))
    · push Not at hge0
      obtain ⟨y₀, z₀, hyz₀⟩ := hge0
      intro x
      have hq1 := hqor1 x y₀ z₀
      have hq2 : (g (y₀ * z₀) - f (y₀ * z₀)) * (g (σ x) + g x) =
          f x * g (y₀ * z₀) - f (σ x) * g (σ (y₀ * z₀)) := by
        simpa only [hσ x] using hqor1 (σ x) y₀ z₀
      have hmul0 : (f (σ x) - f x) * (g (y₀ * z₀) + g (σ (y₀ * z₀))) = 0 := by
        linear_combination hq2 - hq1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hyz₀)
  have heven_f : ∀ x, f x = evenPart σ g x := fun x ↦ by
    simp only [evenPart_apply]; linear_combination (heven_eq x - heven_f_eq x) / 2
  have hsd : IsStetkaerDAlembert σ f := fun x y ↦ by
    have h1 : f (x * y) = f x * g y + g (σ x) * (f y - g y) := by
      simpa only [heven_f_eq (x * y), heven_f_eq x] using hS3 x y
    have h2 : f (x * σ y) = f x * g (σ y) + g (σ x) * (g y - f y) := by
      have h1' : f (x * σ y) = f x * g (σ y) + g (σ x) * (f (σ y) - g (σ y)) := by
        simpa only [heven_f_eq (x * σ y), heven_f_eq x] using hS3 x (σ y)
      linear_combination h1' - g (σ x) * hdiff y
    have hc : f (σ y * x) = f (x * σ y) := by
      simpa only [hσ y, ← map_mul σ y x, heven_f_eq (x * σ y)] using
        h.apply_mul_eq_invPullback_mul_swap hσ (σ y) x
    have hy := heven_f y
    simp only [evenPart_apply] at hy
    rw [hc, h1, h2]; linear_combination -2 * f x * hy
  have hcent : IsCentral f := fun x y ↦ by
    rw [h.apply_mul_eq_invPullback_mul_swap hσ x y, heven_f_eq (y * x)]
  obtain ⟨χ, hχ0, hf_eq⟩ :=
    (isStetkaerDAlembert_iff_exists_mulHom hσ hf0 hcent heven_f_eq).mp hsd
  have hS7 : ∀ x y, f (x * y) = f x * f y + oddPart σ g x * oddPart σ g y := fun x y ↦ by
    have hs := hS2 x y
    have hg1 : g y = f y + oddPart σ g y := by
      rw [heven_f y]; exact (evenPart_add_oddPart σ g y).symm
    have hg2 : g (σ y) = f y - oddPart σ g y := by
      rw [heven_f y]; exact (evenPart_sub_oddPart σ g y).symm
    have hg3 : g x = f x + oddPart σ g x := by
      rw [heven_f x]; exact (evenPart_add_oddPart σ g x).symm
    rw [hg1, hg2, hg3] at hs
    linear_combination hs
  have hodd_prod : ∀ x y,
      oddPart σ g x * oddPart σ g y = ((χ x - χ (σ x)) / 2) * ((χ y - χ (σ y)) / 2) :=
    fun x y ↦ by
      have h1 := hS7 x y
      rw [hf_eq (x * y), hf_eq x, hf_eq y, map_mul, map_mul σ x y, map_mul χ (σ x) (σ y)] at h1
      linear_combination -h1
  have hχ_ne_even : ¬IsEvenUnder σ (χ : S → ℂ) := fun hev ↦ by
    have hodd0 : oddPart σ g = 0 := funext fun x ↦ by
      have hx := hodd_prod x x
      rw [hev.apply_eq x, sub_self, zero_div, mul_zero] at hx
      exact sq_eq_zero_iff.mp (by simpa [sq] using hx)
    have hge_eq : g = f := funext fun x ↦ by
      have hx := congrFun hodd0 x
      rw [heven_f x, ← evenPart_add_oddPart σ g x, hx, Pi.zero_apply, add_zero]
    exact one_ne_zero (hli 1 (-1) (by simp [one_smul, neg_smul, hge_eq])).1
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, (χ y₀ - χ (σ y₀)) / 2 ≠ 0 := by
    by_contra! hcon
    exact hχ_ne_even ((isEvenUnder_iff σ _).mpr fun x ↦ by
      have hx := hcon x; linear_combination -2 * hx)
  refine ⟨χ, hχ0, hχ_ne_even, hf_eq, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [sq] using hodd_prod y₀ y₀) with
      hpos | hneg
  · refine Or.inl fun x ↦ ?_
    have hx := hodd_prod x y₀
    rw [hpos] at hx
    have hodd_x : oddPart σ g x = (χ x - χ (σ x)) / 2 := mul_right_cancel₀ hy₀ hx
    rw [← evenPart_add_oddPart σ g x, ← heven_f x, hf_eq x, hodd_x]
    ring
  · refine Or.inr fun x ↦ ?_
    have hx := hodd_prod x y₀
    rw [hneg] at hx
    have hodd_x : oddPart σ g x = -((χ x - χ (σ x)) / 2) := by
      apply mul_right_cancel₀ hy₀
      linear_combination -hx
    rw [← evenPart_add_oddPart σ g x, ← heven_f x, hf_eq x, hodd_x]
    ring

/-- Eight-family classification of solutions `(f, g)` of the cosine–sine difference functional
equation `f (x * σ y) = f x * g y + f y * g x - g x * g y` in terms of character-sine maps `ϕ`
with an involutive semigroup automorphism `σ : S ≃* S`. -/
theorem isCosineSineDiffInv_iff_phi_cases {σ : S ≃* S} (hσ : Function.Involutive σ)
    {f g : S → ℂ} :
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
      (∃ (χ : S →ₙ* ℂ) (ϕ : S → ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧
        ϕ ≠ 0 ∧ IsEvenUnder σ ϕ ∧ (∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) ∧
        (∀ x, f x = (1 / 2 : ℂ) * ϕ x + χ x) ∧ (∀ x, g x = ϕ x + χ x)) ∨
      (∃ (χ : S →ₙ* ℂ) (ϕ : S → ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧
        ϕ ≠ 0 ∧ IsEvenUnder σ ϕ ∧ (∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) ∧
        (∀ x, f x = ϕ x + χ x) ∧ (∀ x, g x = χ x)) ∨
      (∃ χ : S →ₙ* ℂ, (χ : S → ℂ) ≠ 0 ∧ ¬IsEvenUnder σ (χ : S → ℂ) ∧
        (∀ x, f x = (χ x + χ (σ x)) / 2) ∧ ((∀ x, g x = χ x) ∨ (∀ x, g x = χ (σ x)))) := by
  constructor
  · intro h
    by_cases hf0 : f = 0
    · refine Or.inl ⟨hf0, funext fun x ↦ ?_⟩
      have hx := h x x; rw [hf0] at hx
      simp only [Pi.zero_apply, zero_mul, add_zero, zero_sub] at hx
      exact sq_eq_zero_iff.mp (by linear_combination hx)
    · by_cases hsq : ∀ z ∈ sqSet (Set.univ : Set S), f z = 0
      · rcases isCosineSineDiffInv_eq_zero_or_two_smul_of_sqSet h hsq hf0 with hg0 | hg2
        · exact Or.inr (Or.inl ⟨hf0, hsq, hg0⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hf0, hsq, hg2⟩))
      · push Not at hsq
        by_cases hli : ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0
        · obtain ⟨_, _, α, β, _, _, hg_rel, hdiff, hα_cases, hα1⟩ :=
            h.linIndep_structure hσ hli
          rcases hα_cases with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (isCosineSineDiffInv_subcase_alpha_neg_one hσ h hf0 hli hg_rel
                fun x ↦ by linear_combination hdiff x)))))))
          · obtain ⟨_, heven_g, heven_f⟩ := hα1 rfl
            have hcsd : IsCosineSineDiff f g := fun x y ↦ by
              simpa only [hσ y, heven_g y, heven_f y] using h x (σ y)
            rcases isCosineSineDiffInv_subcase_alpha_one hf0 hsq hli hcsd heven_f heven_g with
                c5 | c6 | c7
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c5))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c6)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c7))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            (isCosineSineDiffInv_dep_case hσ h hf0 hsq hli))))
  · rintro (⟨rfl, rfl⟩ | ⟨_, hsq, rfl⟩ | ⟨_, hsq, hg⟩ |
        ⟨χ, β, _, hχ_even, _, hβ_half, hf, hg⟩ |
        ⟨χ₁, χ₂, c₁, _, _, _, h₁_even, h₂_even, hc₁0, _, _, hf, hg⟩ |
        ⟨χ, ϕ, _, hχ_even, _, hϕ_even, hϕ, hf, hg⟩ |
        ⟨χ, ϕ, _, hχ_even, _, hϕ_even, hϕ, hf, hg⟩ |
        ⟨χ, _, _, hf, hg | hg⟩) x y
    · simp
    · simp [hsq _ (mul_mem_sqSet trivial trivial)]
    · rw [hsq _ (mul_mem_sqSet trivial trivial), hg x, hg y]; ring
    · have h2β : 2 * β - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hβ_half (by linear_combination h / 2)
      have hsc : 2 * (β ^ 2 / (2 * β - 1)) * β - β ^ 2 = β ^ 2 / (2 * β - 1) :=
        (eq_div_iff h2β).mpr (by
          rw [show (2 * (β ^ 2 / (2 * β - 1)) * β - β ^ 2) * (2 * β - 1) =
              2 * β * ((β ^ 2 / (2 * β - 1)) * (2 * β - 1)) - β ^ 2 * (2 * β - 1) by ring,
            div_mul_cancel₀ _ h2β]; ring)
      rw [hf (x * σ y), hf x, hf y, hg x, hg y, map_mul, hχ_even.apply_eq y,
        show β ^ 2 / (2 * β - 1) * (χ x * χ y) =
            (2 * (β ^ 2 / (2 * β - 1)) * β - β ^ 2) * (χ x * χ y) by rw [hsc]]
      ring
    · rw [hf (x * σ y), hf x, hf y, hg x, hg y, map_mul, map_mul, h₁_even.apply_eq y,
        h₂_even.apply_eq y]
      field_simp [hc₁0]; ring
    · rw [hf (x * σ y), hf x, hf y, hg x, hg y, hϕ x (σ y), map_mul, hχ_even.apply_eq y,
        hϕ_even.apply_eq y]
      ring
    · rw [hf (x * σ y), hf x, hf y, hg x, hg y, hϕ x (σ y), map_mul, hχ_even.apply_eq y,
        hϕ_even.apply_eq y]
      ring
    · rw [hf (x * σ y), hf x, hf y, hg x, hg y, map_mul, map_mul σ x (σ y), hσ y,
        map_mul χ (σ x) y]
      ring
    · rw [hf (x * σ y), hf x, hf y, hg x, hg y, map_mul, map_mul σ x (σ y), hσ y,
        map_mul χ (σ x) y]
      ring

private lemma isAbelian_of_mul_add_eq_inv {χ : S →ₙ* ℂ} {ϕ : S → ℂ}
    (hϕ : ∀ x y : S, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) : IsAbelian ϕ :=
  ⟨fun x y ↦ by rw [hϕ x y, hϕ y x, add_comm], fun x y z ↦ by
    rw [hϕ (x * y) z, hϕ x y, hϕ (x * z) y, hϕ x z, map_mul, map_mul]; ring⟩

/-- Every solution `(f, g)` of the cosine–sine difference functional equation with an involutive
automorphism `σ` consists of abelian functions on `S`. -/
theorem IsCosineSineDiffInv.isAbelian {σ : S ≃* S} {f g : S → ℂ}
    (h : IsCosineSineDiffInv σ f g) (hσ : Function.Involutive σ) :
    IsAbelian f ∧ IsAbelian g := by
  rcases (isCosineSineDiffInv_iff_phi_cases hσ).mp h with
      ⟨rfl, rfl⟩ | ⟨_, hsq, rfl⟩ | ⟨_, hsq, hg⟩ |
      ⟨χ, β, _, _, _, _, hf, hg⟩ | ⟨χ₁, χ₂, c₁, _, _, _, _, _, _, _, _, hf, hg⟩ |
      ⟨χ, ϕ, _, _, _, _, hϕ, hf, hg⟩ | ⟨χ, ϕ, _, _, _, _, hϕ, hf, hg⟩ |
      ⟨χ, _, _, hf, hg⟩
  · exact ⟨isAbelian_zero, isAbelian_zero⟩
  · exact ⟨IsAbelian.of_eq_zero_on_sqSet hsq, isAbelian_zero⟩
  · have hfab := IsAbelian.of_eq_zero_on_sqSet hsq
    exact ⟨hfab, (show g = (2 : ℂ) • f from funext hg) ▸ hfab.smul 2⟩
  · rw [show f = (β ^ 2 / (2 * β - 1)) • (χ : S → ℂ) from funext hf,
      show g = β • (χ : S → ℂ) from funext hg]
    exact ⟨χ.isAbelian.smul _, χ.isAbelian.smul _⟩
  · have hm : IsAbelian (fun x ↦ (χ₁ x + χ₂ x) / 2) :=
      (show (fun x ↦ (χ₁ x + χ₂ x) / 2) = (1 / 2 : ℂ) • ((χ₁ : S → ℂ) + (χ₂ : S → ℂ)) from
        funext fun x ↦ by simp; ring) ▸ (χ₁.isAbelian.add χ₂.isAbelian).smul _
    have hd : IsAbelian (fun x ↦ (χ₁ x - χ₂ x) / 2) :=
      (show (fun x ↦ (χ₁ x - χ₂ x) / 2) = (1 / 2 : ℂ) • ((χ₁ : S → ℂ) - (χ₂ : S → ℂ)) from
        funext fun x ↦ by simp; ring) ▸ (χ₁.isAbelian.sub χ₂.isAbelian).smul _
    rw [show f = (fun x ↦ (χ₁ x + χ₂ x) / 2) +
          ((c₁ ^ 2 + 1) / (2 * c₁)) • (fun x ↦ (χ₁ x - χ₂ x) / 2) from funext hf,
      show g = (fun x ↦ (χ₁ x + χ₂ x) / 2) + c₁ • (fun x ↦ (χ₁ x - χ₂ x) / 2) from funext hg]
    exact ⟨hm.add (hd.smul _), hm.add (hd.smul _)⟩
  · have habϕ := isAbelian_of_mul_add_eq_inv hϕ
    rw [show f = (1 / 2 : ℂ) • ϕ + (χ : S → ℂ) from funext hf,
      show g = ϕ + (χ : S → ℂ) from funext hg]
    exact ⟨(habϕ.smul _).add χ.isAbelian, habϕ.add χ.isAbelian⟩
  · have habϕ := isAbelian_of_mul_add_eq_inv hϕ
    rw [show f = ϕ + (χ : S → ℂ) from funext hf, show g = (χ : S → ℂ) from funext hg]
    exact ⟨habϕ.add χ.isAbelian, χ.isAbelian⟩
  · have hχ_inv_ab : IsAbelian (fun x ↦ χ (σ x)) := χ.isAbelian.comp_mulEquiv σ
    have hfab : IsAbelian f :=
      (show f = (1 / 2 : ℂ) • ((χ : S → ℂ) + (fun x ↦ χ (σ x))) from
        funext fun x ↦ by simp [hf x]; ring) ▸ (χ.isAbelian.add hχ_inv_ab).smul _
    refine ⟨hfab, ?_⟩
    rcases hg with hg | hg
    · exact (show g = (χ : S → ℂ) from funext hg) ▸ χ.isAbelian
    · exact (show g = fun x ↦ χ (σ x) from funext hg) ▸ hχ_inv_ab

section Continuity

variable [TopologicalSpace S] [ContinuousMul S]

/-- Automatic continuity of `g` from continuity of `f` for solutions `(f, g)` of the cosine–sine
difference equation with an automorphism `σ` on a topological semigroup `S`. -/
theorem IsCosineSineDiffInv.continuous_right {σ : S ≃* S} {f g : S → ℂ}
    (h : IsCosineSineDiffInv σ f g) (hf : Continuous f) : Continuous g := by
  by_cases hfg : f = g
  · rwa [← hfg]
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, f y₀ - g y₀ ≠ 0 := by
    by_contra! hcon; exact hfg (funext fun x ↦ sub_eq_zero.mp (hcon x))
  rw [show g = fun x ↦ (f (x * σ y₀) - g y₀ * f x) / (f y₀ - g y₀) from funext fun x ↦ by
    have hxy := h x y₀; field_simp [hy₀]; linear_combination -hxy]
  exact ((hf.comp (continuous_mul_const (σ y₀))).sub (continuous_const.mul hf)).div_const _

/-- Topological refinement of `Semigroup.isCosineSineDiffInv_iff_phi_cases`: if `f` is continuous
on a topological semigroup `S`, then `g` and all characters and character-sine maps `χ`, `ϕ`,
`χ₁`, `χ₂`, and `fun x ↦ χ (σ x)` are continuous. -/
theorem IsCosineSineDiffInv.continuous_phi_cases {σ : S ≃* S} {f g : S → ℂ}
    (h : IsCosineSineDiffInv σ f g) (hσ : Function.Involutive σ) (hf : Continuous f) :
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
      (∃ (χ : S →ₙ* ℂ) (ϕ : S → ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧
        ϕ ≠ 0 ∧ IsEvenUnder σ ϕ ∧ (∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) ∧
        (∀ x, f x = (1 / 2 : ℂ) * ϕ x + χ x) ∧ (∀ x, g x = ϕ x + χ x) ∧
        Continuous (χ : S → ℂ) ∧ Continuous ϕ) ∨
      (∃ (χ : S →ₙ* ℂ) (ϕ : S → ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧
        ϕ ≠ 0 ∧ IsEvenUnder σ ϕ ∧ (∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) ∧
        (∀ x, f x = ϕ x + χ x) ∧ (∀ x, g x = χ x) ∧
        Continuous (χ : S → ℂ) ∧ Continuous ϕ) ∨
      (∃ χ : S →ₙ* ℂ, (χ : S → ℂ) ≠ 0 ∧ ¬IsEvenUnder σ (χ : S → ℂ) ∧
        (∀ x, f x = (χ x + χ (σ x)) / 2) ∧ ((∀ x, g x = χ x) ∨ (∀ x, g x = χ (σ x))) ∧
        Continuous (χ : S → ℂ) ∧ Continuous (fun x ↦ χ (σ x)))) := by
  have hg := h.continuous_right hf
  refine ⟨hg, ?_⟩
  rcases (isCosineSineDiffInv_iff_phi_cases hσ).mp h with c1 | c2 | c3 |
      ⟨χ, β, hχ, hχe, hβ0, hβh, hfeq, hgeq⟩ |
      ⟨χ₁, χ₂, c₁, h₁, h₂, hne, h₁e, h₂e, hc₁0, hc₁m1, hc₁1, hfeq, hgeq⟩ |
      ⟨χ, ϕ, hχ, hχe, hϕ0, hϕe, hϕ, hfeq, hgeq⟩ |
      ⟨χ, ϕ, hχ, hχe, hϕ0, hϕe, hϕ, hfeq, hgeq⟩ |
      ⟨χ, hχ, hχne, hfeq, hgeq⟩
  · exact Or.inl c1
  · exact Or.inr (Or.inl c2)
  · exact Or.inr (Or.inr (Or.inl c3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨χ, β, hχ, hχe, hβ0, hβh, hfeq, hgeq,
      (show (χ : S → ℂ) = fun x ↦ β⁻¹ * g x from funext fun x ↦ by
        rw [hgeq x, inv_mul_cancel_left₀ hβ0]) ▸ continuous_const.mul hg⟩)))
  · obtain ⟨hc1, hc2⟩ := continuous_mulHom_pair_of_eq_linComb h₁ h₂ hne hc₁m1 hc₁1 hg hgeq
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨χ₁, χ₂, c₁, h₁, h₂, hne, h₁e, h₂e, hc₁0, hc₁m1, hc₁1, hfeq, hgeq, hc1, hc2⟩))))
  · obtain ⟨hχc, hϕc⟩ := continuous_character_sine_of_eq_half_add hf hg hfeq hgeq
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨χ, ϕ, hχ, hχe, hϕ0, hϕe, hϕ, hfeq, hgeq, hχc, hϕc⟩)))))
  · obtain ⟨hχc, hϕc⟩ := continuous_character_sine_of_eq_add hf hg hfeq hgeq
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨χ, ϕ, hχ, hχe, hϕ0, hϕe, hϕ, hfeq, hgeq, hχc, hϕc⟩))))))
  · obtain ⟨hχc, hχσc⟩ := continuous_mulHom_of_eq_half_add hχ hf hfeq
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨χ, hχ, hχne, hfeq, hgeq, hχc, hχσc⟩))))))

end Continuity

end Classification

end Papers.arxiv_2210_06181

end
