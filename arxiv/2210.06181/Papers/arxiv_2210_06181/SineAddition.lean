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
# Sine Addition Law with an Involutive Automorphism (`arXiv:2210.06181v1`)

Complete algebraic classification, abelianness, and automatic continuity for the sine addition
formula `f (x * σ y) = f x * g y + f y * g x` on an arbitrary semigroup `S` equipped with an
involutive automorphism `σ`, together with a concrete counterexample clarifying Case (5).

## Main declarations

- `Papers.arxiv_2210_06181.isSineAddInv_iff_cases`: five-family algebraic classification of
  `IsSineAddInv σ f g` when `σ` is involutive.
- `Papers.arxiv_2210_06181.IsSineAddInv.isAbelian`: abelianness of `f` and `g` off the
  exceptional case `f = 0`.
- `Papers.arxiv_2210_06181.IsSineAddInv.continuous_right`: continuity of `g` from `f ≠ 0` and
  continuity of `f` on a topological semigroup.
- `Papers.arxiv_2210_06181.IsSineAddInv.continuous_cases`: continuity of all auxiliary
  characters and ideal-layer profiles across the non-exceptional solution families when `f ≠ 0`
  and `f` is continuous.
- `Papers.arxiv_2210_06181.truncAddThree_isSineAddInv_not_nonzero_additive`,
  `Papers.arxiv_2210_06181.truncAddThreeCase5F`,
  `Papers.arxiv_2210_06181.isSineAddInv_truncAddThree`: concrete 3-element commutative semigroup
  solution satisfying `IsSineAddInv` outside Cases (1)–(4) for which every Case (5)
  representation has `A = 0`.

## Source correspondence

Corresponds to `Levi_Civita_with_involutive.tex`
(`arXiv:2210.06181v1`), Section 5:

- Classification, abelianness, and continuity of `IsSineAddInv`:
  `isSineAddInv_iff_cases`, `IsSineAddInv.isAbelian`, `IsSineAddInv.continuous_right`,
  `IsSineAddInv.continuous_cases`.
- Case (5) sharpness witness: `truncAddThree_isSineAddInv_not_nonzero_additive`,
  `truncAddThreeCase5F`, `isSineAddInv_truncAddThree`.

All declarations in this module live in `namespace Papers.arxiv_2210_06181`.

## Formalization notes

In Section 5 of `arXiv:2210.06181v1`, Case (5) states that the additive function
`A : S \ I_χ → ℂ` must be non-zero. However, `Semigroup.TruncAddThree` with `σ = id`,
`g = χ₀` (the indicator character of `0`), and `f = χ₀.idealLayerExt 0 (fun _ ↦ 1)` solves
`IsSineAddInv σ f g` with `f ≠ 0`, lies outside Cases (1)–(4), and forces `A = 0` on
`S \ I_{χ₀} = {0}` while `ρ = 1 ≠ 0` on `P_{χ₀} = {1}`. Accordingly, `isSineAddInv_iff_cases`
uses the sharp condition `A ≠ 0 ∨ ρ ≠ 0`.
-/

@[expose] public section

namespace Papers.arxiv_2210_06181

open Semigroup MulHom

section Classification

variable {S : Type*} [Semigroup S]

private lemma isSineAddInv_linear_dep {σ : S ≃* S} (hσ : Function.Involutive σ)
    {f g : S → ℂ} (h : IsSineAddInv σ f g)
    (hsq_ne : ¬ ∀ z ∈ sqSet (Set.univ : Set S), f z = 0)
    (hdep : ∃ α : ℂ, ∀ x, g x = α * f x) :
    ∃ (χ : S →ₙ* ℂ) (α : ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧ α ≠ 0 ∧
      (∀ x, f x = (1 / (2 * α)) * χ x) ∧ (∀ x, g x = (1 / 2 : ℂ) * χ x) := by
  obtain ⟨α, hα⟩ := hdep
  have hα0 : α ≠ 0 := fun h0 ↦ hsq_ne (by
    rintro z ⟨x, -, y, -, rfl⟩
    have hxy := (isSineAddInv_iff σ f g).mp h x (σ y)
    simp only [hσ y, hα x, hα (σ y), h0, zero_mul, mul_zero, add_zero] at hxy
    exact hxy)
  have hf_ne : f ≠ 0 := fun h0 ↦ hsq_ne (by rintro z ⟨x, -, y, -, rfl⟩; exact congrFun h0 (x * y))
  have hM : ∀ x y : S, f (x * σ y) = (2 * α) * f x * f y := fun x y ↦ by
    rw [(isSineAddInv_iff σ f g).mp h x y, hα x, hα y]; ring
  obtain ⟨χ, hχ0, hχeq, hχeven⟩ :=
    exists_even_mulHom_of_apply_mul_inv hσ hf_ne (mul_ne_zero (by norm_num) hα0) hM
  refine ⟨χ, α, hχ0, hχeven, hα0, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← hχeq x]; field_simp [hα0]
  · rw [hα x, ← hχeq x]; field_simp [hα0]

private lemma isSineAddInv_linear_indep_parity {σ : S ≃* S} (hσ : Function.Involutive σ)
    {f g : S → ℂ} (h : IsSineAddInv σ f g) (hf : f ≠ 0)
    (hli : ∀ a b : ℂ, (∀ x, a * f x + b * g x = 0) → a = 0 ∧ b = 0) :
    IsEvenUnder σ f ∧ IsEvenUnder σ g := by
  have heq := (isSineAddInv_iff σ f g).mp h
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, f z₀ ≠ 0 := by by_contra! h0; exact hf (funext h0)
  let hfun : S → ℂ := fun y ↦ (g (y * z₀) - g y * g z₀) / f z₀
  let kfun : S → ℂ := fun y ↦ (f (y * z₀) - f y * g z₀) / f z₀
  have hassoc : ∀ x y z : S,
      f x * (g (y * z) - g y * g z) + g x * (f (y * z) - f y * g z) =
        f z * g (x * σ y) := fun x y z ↦ by
    have h1 := heq (x * σ y) z; rw [heq x y] at h1
    have h2 := heq x (y * z)
    rw [show x * σ (y * z) = (x * σ y) * σ z by rw [map_mul, mul_assoc]] at h2
    calc f x * (g (y * z) - g y * g z) + g x * (f (y * z) - f y * g z)
        = (f x * g (y * z) + f (y * z) * g x) - (f x * g y + f y * g x) * g z := by ring
      _ = f ((x * σ y) * σ z) - (f x * g y + f y * g x) * g z := by rw [← h2]
      _ = f z * g (x * σ y) := by rw [h1]; ring
  have hsplit : ∀ x y : S, f x * hfun y + g x * kfun y = g (x * σ y) := fun x y ↦ by
    have h1 := hassoc x y z₀; dsimp only [hfun, kfun]
    field_simp [hz₀]; linear_combination h1
  have hfg_split : ∀ y z : S,
      g (y * z) = g y * g z + f z * hfun y ∧
      f (y * z) = f y * g z + f z * kfun y := fun y z ↦ by
    have hcoef := hli (g (y * z) - g y * g z - f z * hfun y)
      (f (y * z) - f y * g z - f z * kfun y) fun x ↦ by
      have h1 := hassoc x y z; have h2 := hsplit x y
      linear_combination h1 - f z * h2
    exact ⟨by linear_combination hcoef.1, by linear_combination hcoef.2⟩
  let α : ℂ := (g (σ z₀) - g z₀) / f z₀
  let β : ℂ := f (σ z₀) / f z₀
  have hkfun : ∀ y : S, kfun y = α * f y + β * g y := fun y ↦ by
    have hy := heq y (σ z₀); rw [hσ z₀] at hy
    dsimp only [kfun, α, β]; rw [hy]; field_simp [hz₀]; ring
  have hcoef : ∀ z : S, g (σ z) = g z + α * f z ∧ f (σ z) = β * f z := fun z ↦ by
    have hc := hli (g z + α * f z - g (σ z)) (β * f z - f (σ z)) fun y ↦ by
      have h1 := (hfg_split y z).2; rw [hkfun y] at h1
      have h2 := heq y (σ z); rw [hσ z] at h2
      linear_combination h2 - h1
    exact ⟨by linear_combination -hc.1, by linear_combination -hc.2⟩
  have hβsq : β ^ 2 = 1 := by
    have h1 := (hcoef (σ z₀)).2; rw [hσ z₀, (hcoef z₀).2] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h1)).resolve_right hz₀)
  have hβ0 : β ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hβsq, h0]; norm_num)
  have hα0 : α = 0 := by
    have hLHS : β * f (z₀ * σ z₀) = f (σ z₀ * z₀) := by
      rw [← (hcoef (z₀ * σ z₀)).2, map_mul, hσ z₀]
    have hRHS : f (σ z₀ * z₀) = β * (f (z₀ * σ z₀) + 2 * α * (f z₀) ^ 2) := by
      have h1 := heq (σ z₀) (σ z₀); rw [hσ z₀] at h1
      rw [h1, (hcoef z₀).1, (hcoef z₀).2, heq z₀ z₀]; ring
    have hzero : (2 * α * β) * (f z₀) ^ 2 = 0 := by linear_combination -(hLHS.trans hRHS)
    have h2αβ := (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero 2 hz₀)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h2αβ).resolve_right hβ0)).resolve_left (by norm_num)
  have hg_even : IsEvenUnder σ g := (isEvenUnder_iff σ g).mpr fun z ↦ by
    have hz := (hcoef z).1; rw [hα0, zero_mul, add_zero] at hz; exact hz
  rcases mul_eq_zero.mp (show (β - 1) * (β + 1) = 0 by linear_combination hβsq) with h1 | hneg
  · have hβ1 : β = 1 := sub_eq_zero.mp h1
    exact ⟨(isEvenUnder_iff σ f).mpr fun x ↦ by rw [(hcoef x).2, hβ1, one_mul], hg_even⟩
  · exfalso
    have hβneg : β = -1 := by linear_combination hneg
    have hf_odd : ∀ x, f (σ x) = -f x := fun x ↦ by
      rw [(hcoef x).2, hβneg, neg_one_mul]
    have hfg_sub : ∀ x y : S, f (x * y) = f x * g y - f y * g x := fun x y ↦ by
      have h1 := heq x (σ y); rw [hσ y, hf_odd y, hg_even.apply_eq y] at h1; rw [h1]; ring
    have hsymm : ∀ x y : S, 2 * g x * g y + f x * hfun y + f y * hfun x = 0 := fun x y ↦ by
      have hxy1 : f ((x * y) * z₀) = f (x * (y * z₀)) := by rw [mul_assoc]
      rw [hfg_sub (x * y) z₀, hfg_sub x y, hfg_sub x (y * z₀), hfg_sub y z₀,
        (hfg_split y z₀).1, (hfg_split x y).1] at hxy1
      have hprod : f z₀ * (2 * g x * g y + f x * hfun y + f y * hfun x) = 0 := by
        linear_combination -hxy1
      exact (mul_eq_zero.mp hprod).resolve_left hz₀
    let a : ℂ := -hfun z₀ / f z₀
    let b : ℂ := -2 * g z₀ / f z₀
    have hhfun : ∀ x, hfun x = a * f x + b * g x := fun x ↦ by
      have h1 := hsymm x z₀
      have hfx : f z₀ * hfun x = -(2 * g x * g z₀ + f x * hfun z₀) := by linear_combination h1
      calc hfun x = (f z₀ * hfun x) / f z₀ := (mul_div_cancel_left₀ _ hz₀).symm
        _ = -(2 * g x * g z₀ + f x * hfun z₀) / f z₀ := by rw [hfx]
        _ = a * f x + b * g x := by dsimp only [a, b]; field_simp [hz₀]; ring
    have hcoef_y : ∀ y, 2 * g y + b * f y = 0 := fun y ↦ (hli (a * f y + hfun y)
      (2 * g y + b * f y) fun x ↦ by
      have h1 := hsymm x y; rw [hhfun x] at h1; linear_combination h1).2
    exact absurd (hli b 2 fun y ↦ by linear_combination hcoef_y y).2 (by norm_num)

/-- Complete five-family classification of solutions `(f, g)` of the sine addition law
`f (x * σ y) = f x * g y + f y * g x` on an arbitrary semigroup `S` equipped with an involutive
automorphism `σ : S ≃* S`. -/
theorem isSineAddInv_iff_cases {σ : S ≃* S} (hσ : Function.Involutive σ) {f g : S → ℂ} :
    IsSineAddInv σ f g ↔
      (f = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ g = 0) ∨
      (∃ (χ : S →ₙ* ℂ) (α : ℂ), (χ : S → ℂ) ≠ 0 ∧ IsEvenUnder σ (χ : S → ℂ) ∧ α ≠ 0 ∧
        (∀ x, f x = (1 / (2 * α)) * χ x) ∧ (∀ x, g x = (1 / 2 : ℂ) * χ x)) ∨
      (∃ (χ₁ χ₂ : S →ₙ* ℂ) (c : ℂ), (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
        IsEvenUnder σ (χ₁ : S → ℂ) ∧ IsEvenUnder σ (χ₂ : S → ℂ) ∧ c ≠ 0 ∧
        (∀ x, f x = c * (χ₁ x - χ₂ x)) ∧ (∀ x, g x = (χ₁ x + χ₂ x) / 2)) ∨
      (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ)
          (hχc : χ.comp σ.toMulHom = χ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsEvenOnNonNull χ σ hχc A ∧
        χ.IsPrimeLayerMultiplier ρ ∧ IsEvenOnPrimeLayer χ σ hχc ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        f = χ.idealLayerExt A ρ ∧ g = ⇑χ) := by
  constructor
  · intro h
    by_cases hf : f = 0
    · exact Or.inl hf
    by_cases hsq : ∀ z ∈ sqSet (Set.univ : Set S), f z = 0
    · refine Or.inr (Or.inl ⟨hf, hsq, funext fun y ↦ ?_⟩)
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, f x₀ ≠ 0 := by by_contra! h0; exact hf (funext h0)
      have heq0 : ∀ x y : S, f x * g y + f y * g x = 0 := fun x y ↦ by
        rw [← (isSineAddInv_iff σ f g).mp h x y]
        exact hsq (x * σ y) (mul_mem_sqSet trivial trivial)
      let c : ℂ := -g x₀ / f x₀
      have hgx : ∀ x, g x = c * f x := fun x ↦ by
        have h1 := heq0 x x₀; dsimp only [c]; field_simp [hx₀]; linear_combination h1
      have hc0 : c = 0 := by
        have h1 := heq0 x₀ x₀; rw [hgx x₀] at h1
        have hmul : (2 * c) * (f x₀) ^ 2 = 0 := by linear_combination h1
        have h2c := (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hx₀)
        exact (mul_eq_zero.mp h2c).resolve_left (by norm_num)
      rw [hgx y, hc0, zero_mul]; rfl
    by_cases hdep : ∃ α : ℂ, ∀ x, g x = α * f x
    · exact Or.inr (Or.inr (Or.inl (isSineAddInv_linear_dep hσ h hsq hdep)))
    · have hli : ∀ a b : ℂ, (∀ x, a * f x + b * g x = 0) → a = 0 ∧ b = 0 := fun a b hab ↦ by
        by_cases hb : b = 0
        · refine ⟨?_, hb⟩
          obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, f x₀ ≠ 0 := by by_contra! h0; exact hf (funext h0)
          have h1 := hab x₀; rw [hb, zero_mul, add_zero] at h1
          exact (mul_eq_zero.mp h1).resolve_right hx₀
        · exfalso; apply hdep; refine ⟨-a / b, fun x ↦ ?_⟩
          have h1 := hab x; field_simp [hb]; linear_combination h1
      obtain ⟨hf_even, hg_even⟩ := isSineAddInv_linear_indep_parity hσ h hf hli
      have hsine : IsSineAddition f g := (isSineAddition_iff f g).mpr fun x y ↦ by
        have h1 := (isSineAddInv_iff σ f g).mp h x (σ y)
        rw [hσ y, hf_even.apply_eq y, hg_even.apply_eq y] at h1; exact h1
      rcases isSineAddition_iff_cases.mp hsine with
          rfl | ⟨-, hsq', -⟩ | ⟨χ, a, hχ, ha, hFχ, hgχ⟩ |
          ⟨χ₁, χ₂, c, h₁, h₂, hne12, hc, hf12, hg12⟩ |
          ⟨χ, A, ρ, hχ, hA, hρ, hII, hneAρ, rfl, rfl⟩
      · exact absurd rfl hf
      · exact absurd hsq' hsq
      · exfalso; apply hdep; refine ⟨a, fun x ↦ ?_⟩
        rw [hFχ x, hgχ x]; field_simp [ha]
      · have hχ₁even : IsEvenUnder σ (χ₁ : S → ℂ) := (isEvenUnder_iff σ χ₁).mpr fun x ↦ by
          have hf_ev := hf_even.apply_eq x; have hg_ev := hg_even.apply_eq x
          rw [hf12 (σ x), hf12 x] at hf_ev; rw [hg12 (σ x), hg12 x] at hg_ev
          have hsub : χ₁ (σ x) - χ₂ (σ x) = χ₁ x - χ₂ x :=
            mul_left_cancel₀ hc (by linear_combination hf_ev)
          linear_combination hg_ev + hsub / 2
        have hχ₂even : IsEvenUnder σ (χ₂ : S → ℂ) := (isEvenUnder_iff σ χ₂).mpr fun x ↦ by
          have hg_ev := hg_even.apply_eq x; rw [hg12 (σ x), hg12 x] at hg_ev
          linear_combination 2 * hg_ev - hχ₁even.apply_eq x
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨χ₁, χ₂, c, h₁, h₂, hne12, hχ₁even, hχ₂even, hc,
          hf12, hg12⟩)))
      · have hχc : χ.comp σ.toMulHom = χ :=
          (comp_toMulHom_eq_iff_isEvenUnder σ χ).mpr hg_even
        obtain ⟨hAeven, hρeven⟩ := (isEvenUnder_idealLayerExt_iff hχc).mp hf_even
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨χ, A, ρ, hχc, hχ, hA, hAeven, hρ, hρeven, hII,
          hneAρ, rfl, rfl⟩)))
  · rintro (rfl | ⟨-, hsq, rfl⟩ | ⟨χ, α, -, hχeven, -, hf, hg⟩ |
        ⟨χ₁, χ₂, c, -, -, -, h₁even, h₂even, -, hf, hg⟩ |
        ⟨χ, A, ρ, hχc, -, hA, hAeven, hρ, hρeven, hII, -, rfl, rfl⟩)
    · intro x y; simp
    · intro x y; simp [hsq (x * σ y) (mul_mem_sqSet trivial trivial)]
    · intro x y; rw [hf (x * σ y), hf x, hf y, hg x, hg y, map_mul, hχeven.apply_eq y]; ring
    · intro x y
      rw [hf (x * σ y), hf x, hf y, hg x, hg y, map_mul, map_mul,
        h₁even.apply_eq y, h₂even.apply_eq y]
      ring
    · intro x y
      have heq := (χ.idealLayerExt_mul_eq_iff.mpr ⟨hA, hρ, hII⟩) x (σ y)
      have hχy : χ (σ y) = χ y := DFunLike.congr_fun hχc y
      have hfy : χ.idealLayerExt A ρ (σ y) = χ.idealLayerExt A ρ y :=
        ((isEvenUnder_idealLayerExt_iff hχc).mpr ⟨hAeven, hρeven⟩).apply_eq y
      rwa [hχy, hfy] at heq

/-- Every solution `(f, g)` of `IsSineAddInv σ f g` with `σ` involutive and `f ≠ 0` consists of
abelian functions. -/
theorem IsSineAddInv.isAbelian {σ : S ≃* S} {f g : S → ℂ} (h : IsSineAddInv σ f g)
    (hσ : Function.Involutive σ) (hf : f ≠ 0) : IsAbelian f ∧ IsAbelian g := by
  rcases (isSineAddInv_iff_cases hσ).mp h with
      rfl | ⟨-, hsq, rfl⟩ | ⟨χ, α, -, -, -, hf', hg'⟩ |
      ⟨χ₁, χ₂, c, -, -, -, _, _, -, hf', hg'⟩ |
      ⟨χ, A, ρ, _, -, hA, -, hρ, -, hII, -, rfl, rfl⟩
  · exact absurd rfl hf
  · exact ⟨IsAbelian.of_eq_zero_on_sqSet fun z hz ↦ hsq z hz, isAbelian_zero⟩
  · rw [show f = (1 / (2 * α)) • (χ : S → ℂ) from funext hf',
      show g = (1 / 2 : ℂ) • (χ : S → ℂ) from funext hg']
    exact ⟨χ.isAbelian.smul _, χ.isAbelian.smul _⟩
  · rw [show f = c • ((χ₁ : S → ℂ) - (χ₂ : S → ℂ)) from funext fun x ↦ by
        rw [hf' x]; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul],
      show g = (1 / 2 : ℂ) • ((χ₁ : S → ℂ) + (χ₂ : S → ℂ)) from funext fun x ↦ by
        rw [hg' x]; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring]
    exact ⟨(χ₁.isAbelian.sub χ₂.isAbelian).smul _, (χ₁.isAbelian.add χ₂.isAbelian).smul _⟩
  · exact ⟨χ.isAbelian_idealLayerExt hA hρ hII, χ.isAbelian⟩

end Classification

section Continuity

variable {S : Type*} [Semigroup S] [TopologicalSpace S] [ContinuousMul S]

/-- On a topological semigroup, if `(f, g)` satisfies `IsSineAddInv σ f g` with `f ≠ 0` and
`Continuous f`, then `g` is continuous. -/
theorem IsSineAddInv.continuous_right {σ : S ≃* S} {f g : S → ℂ} (h : IsSineAddInv σ f g)
    (hf : f ≠ 0) (hfc : Continuous f) : Continuous g := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, f y₀ ≠ 0 := by by_contra! h0; exact hf (funext h0)
  have hfun : g = fun x ↦ (f (x * σ y₀) - g y₀ * f x) / f y₀ := funext fun x ↦ by
    have hxy := (isSineAddInv_iff σ f g).mp h x y₀
    field_simp [hy₀]; linear_combination -hxy
  rw [hfun]
  exact ((hfc.comp (continuous_mul_const (σ y₀))).sub (continuous_const.mul hfc)).div_const (f y₀)

/-- On a topological semigroup, if `(f, g)` satisfies `IsSineAddInv σ f g` with `σ` involutive,
`f ≠ 0`, and `Continuous f`, then `g` is continuous and all auxiliary characters and ideal-layer
functions in Cases (2)–(5) are continuous. -/
theorem IsSineAddInv.continuous_cases {σ : S ≃* S} {f g : S → ℂ} (h : IsSineAddInv σ f g)
    (hσ : Function.Involutive σ) (hf : f ≠ 0) (hfc : Continuous f) :
    Continuous g ∧
      ((f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ g = 0) ∨
      (∃ (χ : S →ₙ* ℂ) (α : ℂ), (χ : S → ℂ) ≠ 0 ∧ Continuous (χ : S → ℂ) ∧
        IsEvenUnder σ (χ : S → ℂ) ∧ α ≠ 0 ∧
        (∀ x, f x = (1 / (2 * α)) * χ x) ∧ (∀ x, g x = (1 / 2 : ℂ) * χ x)) ∨
      (∃ (χ₁ χ₂ : S →ₙ* ℂ) (c : ℂ), (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧
        Continuous (χ₁ : S → ℂ) ∧ Continuous (χ₂ : S → ℂ) ∧ χ₁ ≠ χ₂ ∧
        IsEvenUnder σ (χ₁ : S → ℂ) ∧ IsEvenUnder σ (χ₂ : S → ℂ) ∧ c ≠ 0 ∧
        (∀ x, f x = c * (χ₁ x - χ₂ x)) ∧ (∀ x, g x = (χ₁ x + χ₂ x) / 2)) ∨
      (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ)
          (hχc : χ.comp σ.toMulHom = χ),
        (χ : S → ℂ) ≠ 0 ∧ Continuous (χ : S → ℂ) ∧ IsAdditive A ∧ Continuous A ∧
        IsEvenOnNonNull χ σ hχc A ∧ χ.IsPrimeLayerMultiplier ρ ∧ Continuous ρ ∧
        IsEvenOnPrimeLayer χ σ hχc ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        (A ≠ 0 ∨ ρ ≠ 0) ∧ f = χ.idealLayerExt A ρ ∧ g = ⇑χ)) := by
  have hgc : Continuous g := h.continuous_right hf hfc
  refine ⟨hgc, ?_⟩
  rcases (isSineAddInv_iff_cases hσ).mp h with
      rfl | h2 | ⟨χ, α, hχ, hχeven, hα, hf', hg'⟩ |
      ⟨χ₁, χ₂, c, h₁, h₂, hne12, h₁even, h₂even, hc, hf', hg'⟩ |
      ⟨χ, A, ρ, hχc, hχ, hA, hAeven, hρ, hρeven, hII, hneAρ, rfl, rfl⟩
  · exact absurd rfl hf
  · exact Or.inl h2
  · have hχ_cont : Continuous (χ : S → ℂ) :=
      continuous_char_of_eq_const_mul hfc (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hα))
        hf'
    exact Or.inr (Or.inl ⟨χ, α, hχ, hχ_cont, hχeven, hα, hf', hg'⟩)
  · have hχ_cont := continuous_chars_of_eq_sub hfc h₁ h₂ hne12 hc hf'
    exact Or.inr (Or.inr (Or.inl ⟨χ₁, χ₂, c, h₁, h₂, hχ_cont.1, hχ_cont.2, hne12, h₁even, h₂even,
      hc, hf', hg'⟩))
  · have hχ_cont : Continuous (χ : S → ℂ) := hgc
    have hAρ := MulHom.continuous_of_continuous_idealLayerExt hfc hχ_cont
    exact Or.inr (Or.inr (Or.inr ⟨χ, A, ρ, hχc, hχ, hχ_cont, hA, hAρ.1, hAeven, hρ, hAρ.2,
      hρeven, hII, hneAρ, rfl, rfl⟩))

end Continuity

section SharpnessWitness

/-- On `Semigroup.TruncAddThree` with `σ = MulEquiv.refl TruncAddThree`,
`f = TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1)`, and
`g = TruncAddThree.indicatorChar`, the pair `(f, g)` satisfies `IsSineAddInv σ f g` and lies
outside Cases (1)–(4), yet no Case (5) representation `(χ, A, ρ)` of `(f, g)` has `A ≠ 0`. -/
theorem truncAddThree_isSineAddInv_not_nonzero_additive :
    let σ : TruncAddThree ≃* TruncAddThree := MulEquiv.refl TruncAddThree
    let f : TruncAddThree → ℂ := TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1)
    let g : TruncAddThree → ℂ := TruncAddThree.indicatorChar
    IsSineAddInv σ f g ∧
      ¬ (f = 0) ∧
      ¬ (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set TruncAddThree), f z = 0) ∧ g = 0) ∧
      ¬ (∃ (χ : TruncAddThree →ₙ* ℂ) (α : ℂ), (χ : TruncAddThree → ℂ) ≠ 0 ∧
          IsEvenUnder σ (χ : TruncAddThree → ℂ) ∧ α ≠ 0 ∧
          (∀ x, f x = (1 / (2 * α)) * χ x) ∧ (∀ x, g x = (1 / 2 : ℂ) * χ x)) ∧
      ¬ (∃ (χ₁ χ₂ : TruncAddThree →ₙ* ℂ) (c : ℂ),
          χ₁ ≠ χ₂ ∧
          IsEvenUnder σ (χ₁ : TruncAddThree → ℂ) ∧
          IsEvenUnder σ (χ₂ : TruncAddThree → ℂ) ∧ c ≠ 0 ∧
          (∀ x, f x = c * (χ₁ x - χ₂ x)) ∧ (∀ x, g x = (χ₁ x + χ₂ x) / 2)) ∧
      ¬ (∃ (χ : TruncAddThree →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ)
          (ρ : ↥χ.primeLayer → ℂ),
          IsAdditive A ∧ A ≠ 0 ∧ f = χ.idealLayerExt A ρ ∧ g = ⇑χ) := by
  dsimp only
  have hg_ne : (TruncAddThree.indicatorChar : TruncAddThree → ℂ) ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 TruncAddThree.zero
    simp at h
  refine ⟨fun x y ↦ TruncAddThree.idealLayerExt_const_one_mul_eq x y,
    TruncAddThree.idealLayerExt_const_one_ne_zero, ?_, ?_, ?_, ?_⟩
  · rintro ⟨-, -, hg0⟩; exact hg_ne hg0
  · rintro ⟨χ, -, hχ, -, -, -, hg⟩
    exact half_mul_char_ne_char hχ hg_ne (fun x ↦ (hg x).symm)
  · rintro ⟨χ₁, χ₂, -, hne, -, -, -, -, hg⟩
    have h_idemp : ∀ χ : TruncAddThree →ₙ* ℂ,
        χ TruncAddThree.zero = 0 ∨ χ TruncAddThree.zero = 1 := fun χ ↦ by
      have hmul : χ TruncAddThree.zero * χ TruncAddThree.zero = χ TruncAddThree.zero := by
        rw [← map_mul, TruncAddThree.zero_mul]
      have hfac : χ TruncAddThree.zero * (χ TruncAddThree.zero - 1) = 0 := by
        linear_combination hmul
      exact (mul_eq_zero.mp hfac).imp id sub_eq_zero.mp
    have hg0 : (χ₁ TruncAddThree.zero + χ₂ TruncAddThree.zero) / 2 = 1 := by
      simpa [TruncAddThree.indicatorChar_zero] using (hg TruncAddThree.zero).symm
    have h₁₀ : χ₁ TruncAddThree.zero = 1 := by
      rcases h_idemp χ₁ with h0 | h1
      · rcases h_idemp χ₂ with h0' | h1'
        · norm_num [h0, h0'] at hg0
        · norm_num [h0, h1'] at hg0
      · exact h1
    have h₂₀ : χ₂ TruncAddThree.zero = 1 := by
      rcases h_idemp χ₂ with h0 | h1
      · norm_num [h₁₀, h0] at hg0
      · exact h1
    have h₁ : (χ₁ : TruncAddThree → ℂ) ≠ 0 := fun h0 ↦
      one_ne_zero (h₁₀.symm.trans (congrFun h0 TruncAddThree.zero))
    have h₂ : (χ₂ : TruncAddThree → ℂ) ≠ 0 := fun h0 ↦
      one_ne_zero (h₂₀.symm.trans (congrFun h0 TruncAddThree.zero))
    exact midpoint_char_ne_char h₁ h₂ hg_ne hne (fun x ↦ (hg x).symm)
  · rintro ⟨χ, A, _, hA, hAne, -, hg⟩
    have hχ_eq : χ = TruncAddThree.indicatorChar := MulHom.ext fun x ↦ (congrFun hg x).symm
    subst hχ_eq
    exact hAne (TruncAddThree.eq_zero_of_isAdditive_on_nonNull hA)

/-- Prime-layer indicator function `TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1)`
on `Semigroup.TruncAddThree`. -/
noncomputable def truncAddThreeCase5F : TruncAddThree → ℂ :=
  TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1)

theorem truncAddThreeCase5F_def :
    truncAddThreeCase5F = TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) :=
  rfl

@[simp, grind =] theorem truncAddThreeCase5F_apply (x : TruncAddThree) :
    truncAddThreeCase5F x = TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x :=
  rfl

/-- Non-degenerate Case (5) witness on `Semigroup.TruncAddThree` with identity involution:
`(truncAddThreeCase5F, TruncAddThree.indicatorChar)` satisfies `IsSineAddInv`. -/
theorem isSineAddInv_truncAddThree :
    IsSineAddInv (MulEquiv.refl TruncAddThree) truncAddThreeCase5F
      TruncAddThree.indicatorChar :=
  truncAddThree_isSineAddInv_not_nonzero_additive.1

end SharpnessWitness

end Papers.arxiv_2210_06181

end
