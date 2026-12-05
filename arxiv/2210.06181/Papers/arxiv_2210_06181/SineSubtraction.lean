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
public import Papers.arxiv_2210_06181.Defs

/-!
# Sine Subtraction Law with an Involutive Automorphism (`arXiv:2210.06181v1`)

Complete algebraic and topological classification of solutions `(F, g)` of the sine subtraction
functional equation `F (x * σ y) = F x * g y - F y * g x` on an arbitrary semigroup `S` equipped
with an involutive semigroup automorphism `σ : S ≃* S`, obtained by reducing non-degenerate
solutions on `S²` to Ebanks' sine addition law on `(F, evenPart σ g)`.

## Main declarations

- `Papers.arxiv_2210_06181.isSineSubInv_iff_cases`: complete four-family classification of
  solutions `(F, g)` of `IsSineSubInv σ F g` for an involutive automorphism `σ : S ≃* S`.
- `Papers.arxiv_2210_06181.IsSineSubInv.isAbelian`: abelianness of `F` and `g` for every
  nonzero solution of `IsSineSubInv σ F g`.
- `Papers.arxiv_2210_06181.IsSineSubInv.continuous_right`: automatic continuity of `g` from
  continuity of a nonzero solution `F` on a topological semigroup.
- `Papers.arxiv_2210_06181.IsSineSubInv.continuous_cases`: topological four-family
  classification establishing continuity of `g`, `χ`, `fun x ↦ χ (σ x)`, `A`, and `ρ`.
- `Papers.arxiv_2210_06181.isSineSubInv_multiplicative_int_case2` and
  `Papers.arxiv_2210_06181.isSineSubInv_multiplicative_int_case3`: concrete non-degenerate
  witnesses on `Multiplicative ℤ` for the non-even character family and the ideal-layer family.

## Source correspondence

Corresponds to `Levi_Civita_with_involutive.tex`
(`arXiv:2210.06181v1`):

- Section 1 and Section 8: complete classification, abelianness,
  and automatic continuity of the auxiliary sine subtraction formula
  `F (x * σ y) = F x * g y - F y * g x` used to solve the scaled sine-subtraction equation in
  Section 8 of `arXiv:2210.06181v1`.

All declarations in this module live in `namespace Papers.arxiv_2210_06181`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_06181

open Semigroup MulHom

section SineSubtraction

variable {S : Type*} [Semigroup S]

private lemma isSineSubInv_linear_indep_of_sqSet_ne_zero {σ : S ≃* S} {F g : S → ℂ}
    (h : IsSineSubInv σ F g) (hx₀y₀ : ∃ x₀ y₀ : S, F (x₀ * σ y₀) ≠ 0) :
    ∀ a b : ℂ, (∀ x : S, a * F x + b * g x = 0) → a = 0 ∧ b = 0 := by
  obtain ⟨x₀, y₀, hne⟩ := hx₀y₀
  have hdet : F x₀ * g y₀ - F y₀ * g x₀ ≠ 0 := by
    rw [← (isSineSubInv_iff σ F g).mp h x₀ y₀]; exact hne
  intro a b hab
  have hx₀ := hab x₀; have hy₀ := hab y₀
  refine ⟨(mul_eq_zero.mp (show a * (F x₀ * g y₀ - F y₀ * g x₀) = 0 by
      linear_combination g y₀ * hx₀ - g x₀ * hy₀)).resolve_right hdet,
    (mul_eq_zero.mp (show b * (F x₀ * g y₀ - F y₀ * g x₀) = 0 by
      linear_combination F x₀ * hy₀ - F y₀ * hx₀)).resolve_right hdet⟩

private lemma isSineSubInv_not_even_of_sqSet_ne_zero {σ : S ≃* S} (hσ : Function.Involutive σ)
    {F g : S → ℂ} (h : IsSineSubInv σ F g) (u v : S) (huv : F (u * v) ≠ 0)
    (hlin : ∀ a b : ℂ, (∀ x : S, a * F x + b * g x = 0) → a = 0 ∧ b = 0)
    {A₁ : S → ℂ} {α₁ α₂ : ℂ}
    (hA₁ : ∀ y z : S, F (σ z) * A₁ y = g (σ y) * g (σ z) - g (σ (y * z)))
    (hg_mul : ∀ x y : S, g (x * y) = F x * A₁ y + g x * (2 * (α₁ + α₂) * F y - g y))
    (hg_diff : ∀ z : S, g z - g (σ z) = α₁ * F (σ z) + α₂ * F z) :
    ¬ ∀ z : S, F z = F (σ z) := by
  intro heven
  let α : ℂ := α₁ + α₂
  have hFeven : ∀ z : S, F (σ z) = F z := fun z ↦ (heven z).symm
  have hFmul : ∀ y z : S, F (y * z) = F y * g (σ z) - F (σ z) * g y := fun y z ↦ by
    simpa only [hσ z] using (isSineSubInv_iff σ F g).mp h y (σ z)
  have hsum : ∀ y z : S, F z * A₁ y + F y * A₁ z = 2 * g y * g z - 4 * α * g y * F z := by
    intro y z
    have h1 := hA₁ y z; rw [hFeven z] at h1
    have hgz : g (σ z) = g z - α * F z := by
      have hz := hg_diff z; rw [hFeven z] at hz; dsimp only [α]; linear_combination -hz
    have hgy : g (σ y) = g y - α * F y := by
      have hy := hg_diff y; rw [hFeven y] at hy; dsimp only [α]; linear_combination -hy
    have hgyz : g (σ (y * z)) = g (y * z) - α * F (y * z) := by
      have hyz := hg_diff (y * z); rw [hFeven (y * z)] at hyz
      dsimp only [α]; linear_combination -hyz
    rw [hgyz, hg_mul y z, hFmul y z, hgz, hgy, hFeven z] at h1
    dsimp only [α] at h1 ⊢; linear_combination h1
  have hα0 : α = 0 := by
    have hdiff_yz : ∀ y z : S, 4 * α * (g y * F z - g z * F y) = 0 := fun y z ↦ by
      have hyz := hsum y z; have hzy := hsum z y; linear_combination hyz - hzy
    have hdet : g (σ v) * F u - g u * F (σ v) ≠ 0 := by
      have heq := (isSineSubInv_iff σ F g).mp h u (σ v)
      rw [hσ v] at heq; intro h0; apply huv; exact heq.trans (by linear_combination h0)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp (hdiff_yz (σ v) u)).resolve_right hdet)).resolve_left
      (by norm_num)
  have hsum0 : ∀ y z : S, F z * A₁ y + F y * A₁ z = 2 * g y * g z := fun y z ↦ by
    have h1 := hsum y z; rw [hα0] at h1; linear_combination h1
  have hcoeff := hlin (F (σ v) * A₁ u - F u * A₁ (σ v))
    (-2 * (F (σ v) * g u - F u * g (σ v))) fun w ↦ by
      have huw := hsum0 u w; have hvw := hsum0 (σ v) w
      linear_combination F (σ v) * huw - F u * hvw
  have hdet : F u * g (σ v) - F (σ v) * g u ≠ 0 := by
    have heq := (isSineSubInv_iff σ F g).mp h u (σ v); rw [hσ v] at heq; rw [← heq]; exact huv
  exact hdet (by linear_combination hcoeff.2 / 2)

private lemma isSineSubInv_exists_even_odd_params {σ : S ≃* S} (hσ : Function.Involutive σ)
    {F g : S → ℂ} (h : IsSineSubInv σ F g) (hF : F ≠ 0)
    (hsq : ¬ ∀ z ∈ sqSet (Set.univ : Set S), F z = 0) :
    IsOddUnder σ F ∧ ∃ α : ℂ, ∀ x : S, g (σ x) = g x + α * F x := by
  push Not at hsq
  obtain ⟨z_sq, ⟨u, -, v, -, rfl⟩, huv⟩ := hsq
  have hlin := isSineSubInv_linear_indep_of_sqSet_ne_zero h
    ⟨u, σ v, by simpa only [hσ v] using huv⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : S, F w₀ ≠ 0 := by by_contra! h0; exact hF (funext h0)
  let z₀ : S := σ w₀
  have hz₀ : F (σ z₀) ≠ 0 := by simpa only [z₀, hσ w₀] using hw₀
  have hFmul : ∀ x y : S, F (x * y) = F x * g (σ y) - F (σ y) * g x := fun x y ↦ by
    simpa only [hσ y] using (isSineSubInv_iff σ F g).mp h x (σ y)
  have hFσmul : ∀ y z : S, F (σ (y * z)) = F (σ y) * g z - F z * g (σ y) := fun y z ↦ by
    rw [map_mul σ y z]; exact (isSineSubInv_iff σ F g).mp h (σ y) z
  have hassoc : ∀ x y z : S, F (σ z) * g (x * y) =
      F x * (g (σ y) * g (σ z) - g (σ (y * z))) +
        g x * (F (σ y) * (g z - g (σ z)) - F z * g (σ y)) := fun x y z ↦ by
    have h1 := hFmul (x * y) z; rw [hFmul x y] at h1
    have h2 := hFmul x (y * z); rw [hFσmul y z, ← mul_assoc] at h2
    linear_combination h2.symm.trans h1
  obtain ⟨A₁, B₁, hg_mul⟩ : ∃ A₁ B₁ : S → ℂ, ∀ x y : S, g (x * y) = F x * A₁ y + g x * B₁ y := by
    refine ⟨fun y ↦ (g (σ y) * g (σ z₀) - g (σ (y * z₀))) / F (σ z₀),
      fun y ↦ (F (σ y) * (g z₀ - g (σ z₀)) - F z₀ * g (σ y)) / F (σ z₀), fun x y ↦ ?_⟩
    have h1 := hassoc x y z₀; field_simp [hz₀]; linear_combination h1
  have hAB : ∀ y z : S,
      (F (σ z) * A₁ y = g (σ y) * g (σ z) - g (σ (y * z))) ∧
      (F (σ z) * B₁ y = F (σ y) * (g z - g (σ z)) - F z * g (σ y)) := fun y z ↦ by
    have h0 := hlin (F (σ z) * A₁ y - (g (σ y) * g (σ z) - g (σ (y * z))))
      (F (σ z) * B₁ y - (F (σ y) * (g z - g (σ z)) - F z * g (σ y))) fun x ↦ by
        have h1 := hassoc x y z; rw [hg_mul x y] at h1; linear_combination h1
    exact ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2⟩
  obtain ⟨α₁, α₂, hg_diff⟩ : ∃ α₁ α₂ : ℂ, ∀ z : S, g z - g (σ z) = α₁ * F (σ z) + α₂ * F z := by
    refine ⟨B₁ z₀ / F (σ z₀), g (σ z₀) / F (σ z₀), fun z ↦ ?_⟩
    have h1 := (hAB z₀ z).2; field_simp [hz₀]; linear_combination -h1
  have hrel : ∀ y z : S,
      (B₁ y - α₁ * F (σ y)) * F (σ z) + (g (σ y) - α₂ * F (σ y)) * F z = 0 := fun y z ↦ by
    have h1 := (hAB y z).2; rw [hg_diff z] at h1; linear_combination h1
  have hex_y₁ : ∃ y₁ : S, g (σ y₁) - α₂ * F (σ y₁) ≠ 0 := by
    by_contra! h0
    have hdep := hlin (-α₂) 1 fun x ↦ by
      have hx := h0 (σ x); rw [hσ x] at hx; linear_combination hx
    exact one_ne_zero hdep.2
  obtain ⟨y₁, hy₁⟩ := hex_y₁
  obtain ⟨γ, hFeq⟩ : ∃ γ : ℂ, ∀ z : S, F z = γ * F (σ z) := by
    refine ⟨-(B₁ y₁ - α₁ * F (σ y₁)) / (g (σ y₁) - α₂ * F (σ y₁)), fun z ↦ ?_⟩
    calc F z = (g (σ y₁) - α₂ * F (σ y₁)) * F z / (g (σ y₁) - α₂ * F (σ y₁)) :=
          (mul_div_cancel_left₀ _ hy₁).symm
      _ = (-(B₁ y₁ - α₁ * F (σ y₁)) * F (σ z)) / (g (σ y₁) - α₂ * F (σ y₁)) := by
          rw [show (g (σ y₁) - α₂ * F (σ y₁)) * F z = -(B₁ y₁ - α₁ * F (σ y₁)) * F (σ z) by
            linear_combination hrel y₁ z]
      _ = -(B₁ y₁ - α₁ * F (σ y₁)) / (g (σ y₁) - α₂ * F (σ y₁)) * F (σ z) := by ring
  have hγsq : γ ^ 2 = 1 := by
    have h1 := hFeq w₀; have h2 := hFeq (σ w₀); rw [hσ w₀] at h2
    have h0 : 1 - γ ^ 2 = 0 := (mul_eq_zero.mp (show (1 - γ ^ 2) * F w₀ = 0 by
      linear_combination h1 + γ * h2)).resolve_right hw₀
    linear_combination -h0
  rcases mul_eq_zero.mp (show (γ - 1) * (γ + 1) = 0 by linear_combination hγsq) with h1 | h2
  · exfalso
    have hγ1 : γ = 1 := sub_eq_zero.mp h1
    have heven : ∀ z : S, F z = F (σ z) := fun z ↦ by
      have hz := hFeq z; rw [hγ1, one_mul] at hz; exact hz
    have hB₁_eq : ∀ y : S, B₁ y = 2 * (α₁ + α₂) * F y - g y := fun y ↦ by
      have hy := (hAB y w₀).2
      have hdy := hg_diff y
      rw [← heven w₀, ← heven y, hg_diff w₀, ← heven w₀] at hy
      rw [← heven y] at hdy
      have h0 : B₁ y - (2 * (α₁ + α₂) * F y - g y) = 0 :=
        (mul_eq_zero.mp (show F w₀ * (B₁ y - (2 * (α₁ + α₂) * F y - g y)) = 0 by
          linear_combination hy + F w₀ * hdy)).resolve_left hw₀
      linear_combination h0
    have hg_mul' : ∀ x y : S, g (x * y) = F x * A₁ y + g x * (2 * (α₁ + α₂) * F y - g y) :=
      fun x y ↦ by rw [← hB₁_eq y]; exact hg_mul x y
    exact isSineSubInv_not_even_of_sqSet_ne_zero hσ h u v huv hlin
      (fun y z ↦ (hAB y z).1) hg_mul' hg_diff heven
  · have hγm1 : γ = -1 := by linear_combination h2
    have hodd : IsOddUnder σ F := (isOddUnder_iff σ F).mpr fun z ↦ by
      have hz := hFeq z; rw [hγm1, neg_one_mul] at hz; linear_combination hz
    refine ⟨hodd, α₁ - α₂, fun x ↦ ?_⟩
    have hx := hg_diff x; rw [(isOddUnder_iff σ F).mp hodd x] at hx; linear_combination -hx

/-- Complete four-family classification of solutions `(F, g)` of the sine subtraction formula
`F (x * σ y) = F x * g y - F y * g x` on an arbitrary semigroup `S` for an involutive
semigroup automorphism `σ : S ≃* S`. -/
theorem isSineSubInv_iff_cases {σ : S ≃* S} (hσ : Function.Involutive σ) {F g : S → ℂ} :
    IsSineSubInv σ F g ↔
      (F = 0) ∨
      (F ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), F z = 0) ∧ ∃ c : ℂ, ∀ x, g x = c * F x) ∨
      (∃ (χ : S →ₙ* ℂ) (c₁ c₂ : ℂ), (χ : S → ℂ) ≠ 0 ∧ χ.comp σ.toMulHom ≠ χ ∧ c₁ ≠ 0 ∧
        (∀ x, F x = c₁ * (χ x - χ (σ x)) / 2) ∧
        (∀ x, g x = (χ x + χ (σ x)) / 2 + c₂ * (χ x - χ (σ x)) / 2)) ∨
      (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ) (c : ℂ)
        (hχc : χ.comp σ.toMulHom = χ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsOddOnNonNull χ σ hχc A ∧
        χ.IsPrimeLayerMultiplier ρ ∧ IsOddOnPrimeLayer χ σ hχc ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        F = χ.idealLayerExt A ρ ∧ ∀ x, g x = χ x + c * χ.idealLayerExt A ρ x) := by
  constructor
  · intro h
    by_cases hF : F = 0
    · exact Or.inl hF
    by_cases hsq : ∀ z ∈ sqSet (Set.univ : Set S), F z = 0
    · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, F x₀ ≠ 0 := by by_contra! h0; exact hF (funext h0)
      refine Or.inr (Or.inl ⟨hF, hsq, g x₀ / F x₀, fun x ↦ ?_⟩)
      have h0 : F (x₀ * σ x) = 0 := hsq _ (mul_mem_sqSet trivial trivial)
      rw [(isSineSubInv_iff σ F g).mp h x₀ x] at h0
      field_simp [hx₀]; linear_combination h0
    obtain ⟨hodd, α, hα⟩ := isSineSubInv_exists_even_odd_params hσ h hF hsq
    have hF_odd : ∀ y : S, F (σ y) = -F y := (isOddUnder_iff σ F).mp hodd
    have hsin : IsSineAddition F (evenPart σ g) := (isSineAddition_iff F (evenPart σ g)).mpr
      fun x y ↦ by
        have hxy := (isSineSubInv_iff σ F g).mp h x (σ y)
        rw [hσ y, hF_odd y, hα y] at hxy
        simp only [evenPart_apply, hα x, hα y]; linear_combination hxy
    have hg_eq : ∀ x : S, g x = evenPart σ g x - (α / 2) * F x := fun x ↦ by
      simp only [evenPart_apply, hα x]; ring
    rcases isSineAddition_iff_cases.mp hsin with
        rfl | ⟨-, hsq', -⟩ | ⟨χ, a, hχ, ha, hFχ, -⟩ |
        ⟨χ₁, χ₂, c, h₁, h₂, hne, hc, hF12, hG12⟩ |
        ⟨χ, A, ρ, hχ, hA, hρ, hII, hne, hFeq, hGeq⟩
    · exact absurd rfl hF
    · exact absurd hsq' hsq
    · exfalso
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, χ x₀ ≠ 0 := by by_contra! h0; exact hχ (funext h0)
      have hχodd : ∀ x : S, χ (σ x) = -χ x := fun x ↦ by
        have h1 := hF_odd x; rw [hFχ (σ x), hFχ x] at h1
        have hcoe : (1 / (2 * a)) ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero ha)
        have h0 : χ (σ x) + χ x = 0 := (mul_eq_zero.mp
          (show (1 / (2 * a)) * (χ (σ x) + χ x) = 0 by linear_combination h1)).resolve_left hcoe
        linear_combination h0
      have hsqx₀ : 2 * χ x₀ ^ 2 = 0 := by
        have h1 := hχodd (x₀ * x₀)
        rw [map_mul, map_mul, map_mul, hχodd x₀] at h1; linear_combination h1
      exact hx₀ (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsqx₀).resolve_left two_ne_zero))
    · have hcomp_eq : χ₁ = χ₂.comp σ.toMulHom :=
        MulHom.eq_comp_of_add_comp_eq_add_comp h₁ h₂ hne σ fun x ↦ by
          have hx := hF_odd x; rw [hF12 (σ x), hF12 x] at hx
          have h0 : χ₁ (σ x) + χ₁ x - (χ₂ (σ x) + χ₂ x) = 0 := (mul_eq_zero.mp
            (show c * (χ₁ (σ x) + χ₁ x - (χ₂ (σ x) + χ₂ x)) = 0 by
              linear_combination hx)).resolve_left hc
          linear_combination h0
      have hχ₂_eq : ∀ x : S, χ₂ x = χ₁ (σ x) := fun x ↦ by
        have hx := DFunLike.congr_fun hcomp_eq (σ x)
        simpa only [MulHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMulHom, hσ x]
          using hx.symm
      have hne_comp : χ₁.comp σ.toMulHom ≠ χ₁ := fun heq ↦ hne (MulHom.ext fun x ↦ by
        rw [hχ₂_eq x]; exact (DFunLike.congr_fun heq x).symm)
      refine Or.inr (Or.inr (Or.inl ⟨χ₁, 2 * c, -α * c, h₁, hne_comp,
        mul_ne_zero two_ne_zero hc, fun x ↦ ?_, fun x ↦ ?_⟩))
      · rw [hF12 x, hχ₂_eq x]; ring
      · rw [hg_eq x, hG12 x, hF12 x, hχ₂_eq x]; ring
    · have hχ_even : IsEvenUnder σ (χ : S → ℂ) := by
        rw [← hGeq]; exact isEvenUnder_evenPart hσ g
      have hχc : χ.comp σ.toMulHom = χ := (comp_toMulHom_eq_iff_isEvenUnder σ χ).mpr hχ_even
      have hodd_ext : IsOddUnder σ (χ.idealLayerExt A ρ) := hFeq ▸ hodd
      obtain ⟨hOddA, hOddρ⟩ := (isOddUnder_idealLayerExt_iff hχc).mp hodd_ext
      exact Or.inr (Or.inr (Or.inr ⟨χ, A, ρ, -(α / 2), hχc, hχ, hA, hOddA, hρ, hOddρ, hII, hne,
        hFeq, fun x ↦ by rw [hg_eq x, hGeq, hFeq]; ring⟩))
  · rintro (rfl | ⟨-, hsq, c, hc⟩ | ⟨χ, c₁, c₂, -, -, -, hFeq, hgeq⟩ |
        ⟨χ, A, ρ, c, hχc, -, hA, hOddA, hρ, hOddρ, hII, -, rfl, hgeq⟩)
    · intro x y; simp
    · intro x y
      rw [hsq (x * σ y) (mul_mem_sqSet trivial trivial), hc x, hc y]; ring
    · intro x y
      rw [hFeq (x * σ y), hFeq x, hFeq y, hgeq x, hgeq y, map_mul σ, hσ y, map_mul χ, map_mul χ]
      ring
    · have hodd : ∀ z : S, χ.idealLayerExt A ρ (σ z) = -χ.idealLayerExt A ρ z :=
        (isOddUnder_iff σ _).mp ((isOddUnder_idealLayerExt_iff hχc).mpr ⟨hOddA, hOddρ⟩)
      have hcs := χ.idealLayerExt_mul_eq_iff.mpr ⟨hA, hρ, hII⟩
      intro x y
      have hχy : χ (σ y) = χ y := DFunLike.congr_fun hχc y
      rw [hcs x (σ y), hχy, hodd y, hgeq x, hgeq y]; ring

/-- Every nonzero solution `(F, g)` of `IsSineSubInv σ F g` for an involutive automorphism
`σ : S ≃* S` consists of abelian functions on `S`. -/
theorem IsSineSubInv.isAbelian {σ : S ≃* S} {F g : S → ℂ} (h : IsSineSubInv σ F g)
    (hσ : Function.Involutive σ) (hF : F ≠ 0) : IsAbelian F ∧ IsAbelian g := by
  rcases (isSineSubInv_iff_cases hσ).mp h with
      rfl | ⟨-, hsq, c, hc⟩ | ⟨χ, c₁, c₂, -, -, -, hFeq, hgeq⟩ |
      ⟨χ, A, ρ, c, -, -, hA, -, hρ, _, hII, -, rfl, hgeq⟩
  · exact absurd rfl hF
  · have hFab := IsAbelian.of_eq_zero_on_sqSet hsq
    exact ⟨hFab, (show g = c • F from funext hc) ▸ hFab.smul c⟩
  · have hχab : IsAbelian (χ : S → ℂ) := χ.isAbelian
    have hχσab : IsAbelian (fun x ↦ χ (σ x)) := hχab.comp_mulEquiv σ
    have hdiff : IsAbelian ((χ : S → ℂ) - fun x ↦ χ (σ x)) := hχab.sub hχσab
    have hsum : IsAbelian ((χ : S → ℂ) + fun x ↦ χ (σ x)) := hχab.add hχσab
    rw [show F = (c₁ / 2 : ℂ) • ((χ : S → ℂ) - fun x ↦ χ (σ x)) from funext fun x ↦ by
        rw [hFeq x]; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring,
      show g = (1 / 2 : ℂ) • ((χ : S → ℂ) + fun x ↦ χ (σ x)) +
          (c₂ / 2 : ℂ) • ((χ : S → ℂ) - fun x ↦ χ (σ x)) from funext fun x ↦ by
        rw [hgeq x]; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring]
    exact ⟨hdiff.smul _, (hsum.smul _).add (hdiff.smul _)⟩
  · have hFab := χ.isAbelian_idealLayerExt hA hρ hII
    rw [show g = (χ : S → ℂ) + c • χ.idealLayerExt A ρ from funext fun x ↦ by
      rw [hgeq x]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]]
    exact ⟨hFab, χ.isAbelian.add (hFab.smul c)⟩

section Continuity

variable [TopologicalSpace S] [ContinuousMul S]

/-- On a topological semigroup, if `(F, g)` satisfies `IsSineSubInv σ F g` with `F ≠ 0` and
`Continuous F`, then `g` is continuous. -/
theorem IsSineSubInv.continuous_right {σ : S ≃* S} {F g : S → ℂ} (h : IsSineSubInv σ F g)
    (hF : F ≠ 0) (hFc : Continuous F) : Continuous g := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, F y₀ ≠ 0 := by by_contra! h0; exact hF (funext h0)
  rw [show g = fun x ↦ (F x * g y₀ - F (x * σ y₀)) / F y₀ from funext fun x ↦ by
    have hxy := (isSineSubInv_iff σ F g).mp h x y₀
    field_simp [hy₀]; linear_combination hxy]
  exact ((hFc.mul continuous_const).sub (hFc.comp (continuous_mul_const (σ y₀)))).div_const (F y₀)

/-- Full topological classification for continuous nonzero solutions `F` of
`IsSineSubInv σ F g` on a topological semigroup `S`: `g` is continuous, and in the character and
ideal-layer families all characters `χ`, `fun x ↦ χ (σ x)`, and ideal-layer components `A`, `ρ` are
continuous. -/
theorem IsSineSubInv.continuous_cases {σ : S ≃* S} {F g : S → ℂ} (h : IsSineSubInv σ F g)
    (hσ : Function.Involutive σ) (hF : F ≠ 0) (hFc : Continuous F) :
    Continuous g ∧
      ((F ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), F z = 0) ∧ ∃ c : ℂ, ∀ x, g x = c * F x) ∨
      (∃ (χ : S →ₙ* ℂ) (c₁ c₂ : ℂ), (χ : S → ℂ) ≠ 0 ∧ χ.comp σ.toMulHom ≠ χ ∧ c₁ ≠ 0 ∧
        (∀ x, F x = c₁ * (χ x - χ (σ x)) / 2) ∧
        (∀ x, g x = (χ x + χ (σ x)) / 2 + c₂ * (χ x - χ (σ x)) / 2) ∧
        Continuous (χ : S → ℂ) ∧ Continuous (fun x ↦ χ (σ x))) ∨
      (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ) (c : ℂ)
        (hχc : χ.comp σ.toMulHom = χ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsOddOnNonNull χ σ hχc A ∧
        χ.IsPrimeLayerMultiplier ρ ∧ IsOddOnPrimeLayer χ σ hχc ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        F = χ.idealLayerExt A ρ ∧ (∀ x, g x = χ x + c * χ.idealLayerExt A ρ x) ∧
        Continuous (χ : S → ℂ) ∧ Continuous (fun x ↦ χ (σ x)) ∧ Continuous A ∧ Continuous ρ)) := by
  have hgc : Continuous g := h.continuous_right hF hFc
  refine ⟨hgc, ?_⟩
  rcases (isSineSubInv_iff_cases hσ).mp h with
      rfl | c1 | ⟨χ, c₁, c₂, hχ0, hcomp, hc₁, hFeq, hgeq⟩ |
      ⟨χ, A, ρ, c, hχc, hχ0, hA, hOddA, hρ, hOddρ, hII, hne, rfl, hgeq⟩
  · exact absurd rfl hF
  · exact Or.inl c1
  · have hχ₂0 : (charInvPullback σ χ : S → ℂ) ≠ 0 := (charInvPullback_ne_zero_iff σ χ).mpr hχ0
    have hne12 : χ ≠ charInvPullback σ χ := fun heq ↦
      hcomp (by rw [← charInvPullback_def σ χ, ← heq])
    obtain ⟨hχc, hχσc⟩ := continuous_chars_of_eq_sub hFc hχ0 hχ₂0 hne12
      (div_ne_zero hc₁ two_ne_zero) fun x ↦ by
        rw [hFeq x, charInvPullback_apply]; ring
    have hχσ_cont : Continuous (fun x ↦ χ (σ x)) :=
      (show (fun x ↦ χ (σ x)) = (charInvPullback σ χ : S → ℂ) from
        funext fun x ↦ (charInvPullback_apply σ χ x).symm) ▸ hχσc
    exact Or.inr (Or.inl ⟨χ, c₁, c₂, hχ0, hcomp, hc₁, hFeq, hgeq, hχc, hχσ_cont⟩)
  · have hχcont : Continuous (χ : S → ℂ) :=
      (show (χ : S → ℂ) = fun x ↦ g x - c * χ.idealLayerExt A ρ x from
        funext fun x ↦ by rw [hgeq x]; ring) ▸ hgc.sub (continuous_const.mul hFc)
    have hχσ_cont : Continuous (fun x ↦ χ (σ x)) := by
      rw [show (fun x ↦ χ (σ x)) = (χ : S → ℂ) from funext fun x ↦ DFunLike.congr_fun hχc x]
      exact hχcont
    obtain ⟨hAc, hρc⟩ := MulHom.continuous_of_continuous_idealLayerExt hFc hχcont
    exact Or.inr (Or.inr ⟨χ, A, ρ, c, hχc, hχ0, hA, hOddA, hρ, hOddρ, hII, hne, rfl, hgeq,
      hχcont, hχσ_cont, hAc, hρc⟩)

end Continuity

end SineSubtraction

section Witnesses

/-- Concrete non-degenerate solution in the non-even character family of `IsSineSubInv` on
`Multiplicative ℤ` with negation involution `n ↦ -n` and `χ (ofAdd n) = 2 ^ n`. -/
theorem isSineSubInv_multiplicative_int_case2 :
    let σ : Multiplicative ℤ ≃* Multiplicative ℤ :=
      { toFun := fun x ↦ Multiplicative.ofAdd (-Multiplicative.toAdd x)
        invFun := fun x ↦ Multiplicative.ofAdd (-Multiplicative.toAdd x)
        left_inv := fun x ↦ by simp
        right_inv := fun x ↦ by simp
        map_mul' := fun x y ↦ by simp [mul_comm] }
    let χ : Multiplicative ℤ →ₙ* ℂ :=
      { toFun := fun x ↦ (2 : ℂ) ^ Multiplicative.toAdd x
        map_mul' := fun x y ↦ by simp [zpow_add₀ (two_ne_zero : (2 : ℂ) ≠ 0)] }
    IsSineSubInv σ (fun x ↦ (χ x - χ (σ x)) / 2) (fun x ↦ (χ x + χ (σ x)) / 2) ∧
      χ.comp σ.toMulHom ≠ χ := by
  intro σ χ
  refine ⟨fun x y ↦ ?_, fun heq ↦ ?_⟩
  · have hσ_mul : ∀ a b, σ (a * b) = σ a * σ b := map_mul σ
    have hσ_inv : ∀ a, σ (σ a) = a := fun a ↦ by simp [σ]
    simp only [map_mul, hσ_mul, hσ_inv]; ring
  · have h1 := DFunLike.congr_fun heq (Multiplicative.ofAdd 1)
    change χ (σ (Multiplicative.ofAdd 1)) = χ (Multiplicative.ofAdd 1) at h1
    simp only [χ, σ, MulHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd,
      zpow_neg, zpow_one] at h1
    norm_num at h1

/-- Concrete non-degenerate solution in the ideal-layer family of `IsSineSubInv` on
`Multiplicative ℤ` with negation involution `n ↦ -n`, trivial character `χ = 1`, and additive
profile `A (ofAdd n) = n`. -/
theorem isSineSubInv_multiplicative_int_case3 :
    let σ : Multiplicative ℤ ≃* Multiplicative ℤ :=
      { toFun := fun x ↦ Multiplicative.ofAdd (-Multiplicative.toAdd x)
        invFun := fun x ↦ Multiplicative.ofAdd (-Multiplicative.toAdd x)
        left_inv := fun x ↦ by simp
        right_inv := fun x ↦ by simp
        map_mul' := fun x y ↦ by simp [mul_comm] }
    IsSineSubInv σ (fun x ↦ ((Multiplicative.toAdd x : ℤ) : ℂ)) (fun _ ↦ 1) := fun x y ↦ by
  simp only [toAdd_mul, Int.cast_add, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd, Int.cast_neg]
  ring

end Witnesses

end Papers.arxiv_2210_06181

end
