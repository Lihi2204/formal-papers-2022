module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar, Abdellatif Chahbi,
   Elhoucien Elqorachi, "A variant of Wilson's functional equation on semigroups",
   arXiv:2210.09939 (v1), https://arxiv.org/abs/2210.09939. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_09939.Basic

/-!
# Branch-Reduction Lemmas for Theorem 3.3 (`arXiv:2210.09939v1`)

Intermediate algebraic case-analysis lemmas for Theorem 3.3 of Aserrar, Chahbi,
and Elqorachi (*A variant of Wilson's functional equation on semigroups*, `arXiv:2210.09939v1`,
`youssef2.tex`, lines 254–405):

- Reduction of two-character linear combinations `f = α * χ₁ + β * χ₂`, `g = (χ₁ + χ₂) / 2` to
  `Papers.arxiv_2210_09939.IsWilsonCaseTwo`
  (`Papers.arxiv_2210_09939.isWilsonCaseTwo_of_linear_comb`), including the one-coefficient
  (`α = 0` or `β = 0`) cases on possibly non-involutive automorphisms `σ`.
- Reduction of scalar multiples `f = c * g` and piecewise `wilsonOdd` decompositions to
  `Papers.arxiv_2210_09939.IsWilsonCaseThree`
  (`Papers.arxiv_2210_09939.isWilsonCaseThree_of_mul_const`,
  `Papers.arxiv_2210_09939.isWilsonCaseThree_of_wilsonOdd_piecewise`).
- Elimination of the degenerate half-character case `g = χ / 2`
  (`Papers.arxiv_2210_09939.not_isWilsonVariant_of_half_isMultiplicative`) and the
  two-character case when `wilsonEven σ μ f` is not a scalar multiple of `g`
  (`Papers.arxiv_2210_09939.false_of_not_exists_const_mul_two_distinct`).

## Main declarations

- `Papers.arxiv_2210_09939.isWilsonCaseTwo_of_linear_comb`
- `Papers.arxiv_2210_09939.isWilsonCaseThree_of_mul_const`
- `Papers.arxiv_2210_09939.isWilsonCaseThree_of_wilsonOdd_piecewise`
- `Papers.arxiv_2210_09939.not_isWilsonVariant_of_half_isMultiplicative`
- `Papers.arxiv_2210_09939.false_of_not_exists_const_mul_two_distinct`

## Source correspondence

- `youssef2.tex` (`arXiv:2210.09939v1`, Section 3, proof of
  Theorem 3.3, lines 254–405).

## Formalization Notes

- **Proof of Theorem 3.3, Case (i) with `α = 0, β ≠ 0` (`youssef2.tex`, line 286)**: the proof
  claims `χ₁ = χ, χ₂ = χ^*` and `χ ∘ σ² = χ` from `χ₂^* = χ₁`; when `α = 0`, `χ₁^* = χ₂` does
  not follow if `σ` is not involutive, and instead
  `Papers.arxiv_2210_09939.isWilsonCaseTwo_of_linear_comb` establishes `IsWilsonCaseTwo` with
  `χ := χ₂` and coefficients `(β, 0)`.
- **Proof of Theorem 3.3, Subcase B.1.1 (`youssef2.tex`, line 350)**: the proof assumes `χ₂ ≠ 0`
  when `g = (χ₁ + χ₂)/2 ≠ 0`;
  `Papers.arxiv_2210_09939.false_of_not_exists_const_mul_two_distinct` splits on `χ₁ = 0` vs
  `χ₂ = 0` vs `χ₁ ≠ 0 ∧ χ₂ ≠ 0` and routes both degenerate branches into
  `Papers.arxiv_2210_09939.not_isWilsonVariant_of_half_isMultiplicative`.
-/

@[expose] public section

namespace Papers.arxiv_2210_09939

section CaseReductions

/-- Reduction of a two-character linear combination `f = α * χ₁ + β * χ₂`, `g = (χ₁ + χ₂) / 2`
solving `IsWilsonVariant σ μ f g` with `f ≠ 0` and `χ₁ ≠ χ₂` to `IsWilsonCaseTwo σ μ f g`. -/
theorem isWilsonCaseTwo_of_linear_comb {S : Type*} [Semigroup S] {σ : S ≃* S}
    {μ : S →ₙ* ℂ} (hμ : ∀ x : S, μ (x * σ x) = 1) {f g χ₁ χ₂ : S → ℂ}
    (hfg : IsWilsonVariant σ μ f g) (hf_ne : f ≠ 0)
    (hχ₁ : IsMultiplicative χ₁) (hχ₂ : IsMultiplicative χ₂) (hne : χ₁ ≠ χ₂) (α β : ℂ)
    (hf : ∀ x : S, f x = α * χ₁ x + β * χ₂ x)
    (hg : ∀ x : S, g x = (χ₁ x + χ₂ x) / 2) :
    IsWilsonCaseTwo σ μ f g := by
  have hkey : ∀ y x : S,
      (α * (wilsonStar σ μ χ₁ y - χ₂ y)) * χ₁ x +
        (β * (wilsonStar σ μ χ₂ y - χ₁ y)) * χ₂ x = 0 := by
    intro y x
    have h := hfg x y
    rw [hf (x * y), hf (σ y * x), hf x, hg y, hχ₁ x y, hχ₂ x y, hχ₁ (σ y) x, hχ₂ (σ y) x] at h
    simp only [wilsonStar_apply]
    linear_combination h
  have hsplit : ∀ y : S,
      (∀ x : S, (α * (wilsonStar σ μ χ₁ y - χ₂ y)) * χ₁ x = 0) ∧
      (∀ x : S, (β * (wilsonStar σ μ χ₂ y - χ₁ y)) * χ₂ x = 0) :=
    fun y ↦ hχ₁.eq_zero_of_add_mul_eq_zero hχ₂ hne (hkey y)
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra! h0
    apply hf_ne
    ext x
    simp [hf x, h0.1, h0.2]
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := hαβ.resolve_left (not_not.mpr hα)
    have hχ₂_ne : χ₂ ≠ 0 := by
      intro h0
      apply hf_ne
      ext x
      simp [hf x, hα, h0]
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hχ₂_ne
    have hstar : wilsonStar σ μ χ₂ = χ₁ := by
      ext y
      have hy := (hsplit y).2 x₀
      have hmul := (mul_eq_zero.mp hy).resolve_right hx₀
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hβ)
    refine (isWilsonCaseTwo_iff σ μ f g).mpr ⟨χ₂, β, 0, hχ₂, hχ₂_ne, Or.inl hβ, ?_, ?_, ?_, ?_⟩
    · rw [hstar]
      exact hne
    · intro h0
      exact absurd rfl h0
    · intro x
      simp [hf x, hα]
    · intro x
      rw [hg x, hstar, add_comm]
  · by_cases hβ : β = 0
    · have hχ₁_ne : χ₁ ≠ 0 := by
        intro h0
        apply hf_ne
        ext x
        simp [hf x, hβ, h0]
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hχ₁_ne
      have hstar : wilsonStar σ μ χ₁ = χ₂ := by
        ext y
        have hy := (hsplit y).1 x₀
        have hmul := (mul_eq_zero.mp hy).resolve_right hx₀
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα)
      refine (isWilsonCaseTwo_iff σ μ f g).mpr ⟨χ₁, α, 0, hχ₁, hχ₁_ne, Or.inl hα, ?_, ?_, ?_, ?_⟩
      · rw [hstar]
        exact hne.symm
      · intro h0
        exact absurd rfl h0
      · intro x
        simp [hf x, hβ]
      · intro x
        rw [hg x, hstar]
    · have hχ₁_ne : χ₁ ≠ 0 := by
        intro h0
        have hχ₂_ne : χ₂ ≠ 0 := fun h2 ↦ hne (h0.trans h2.symm)
        obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hχ₂_ne
        have hstar0 : wilsonStar σ μ χ₂ = 0 := by
          ext y
          have hy := (hsplit y).2 x₀
          have hmul := (mul_eq_zero.mp hy).resolve_right hx₀
          have hsub := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hβ)
          simpa [h0] using hsub
        exact wilsonStar_ne_zero hμ hχ₂_ne hstar0
      have hχ₂_ne : χ₂ ≠ 0 := by
        intro h0
        obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hχ₁_ne
        have hstar0 : wilsonStar σ μ χ₁ = 0 := by
          ext y
          have hy := (hsplit y).1 x₀
          have hmul := (mul_eq_zero.mp hy).resolve_right hx₀
          have hsub := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα)
          simpa [h0] using hsub
        exact wilsonStar_ne_zero hμ hχ₁_ne hstar0
      obtain ⟨x₁, hx₁⟩ := Function.ne_iff.mp hχ₁_ne
      obtain ⟨x₂, hx₂⟩ := Function.ne_iff.mp hχ₂_ne
      have hstar1 : wilsonStar σ μ χ₁ = χ₂ := by
        ext y
        have hy := (hsplit y).1 x₁
        have hmul := (mul_eq_zero.mp hy).resolve_right hx₁
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα)
      have hstar2 : wilsonStar σ μ χ₂ = χ₁ := by
        ext y
        have hy := (hsplit y).2 x₂
        have hmul := (mul_eq_zero.mp hy).resolve_right hx₂
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hβ)
      refine (isWilsonCaseTwo_iff σ μ f g).mpr
        ⟨χ₁, α, β, hχ₁, hχ₁_ne, Or.inl hα, ?_, ?_, ?_, ?_⟩
      · rw [hstar1]
        exact hne.symm
      · intro _ x
        rw [← wilsonStar_wilsonStar hμ χ₁ x, hstar1]
        exact congrFun hstar2 x
      · intro x
        rw [hf x, hstar1]
      · intro x
        rw [hg x, hstar1]

/-- Constructing a Case (3) witness when `g` is nonzero, multiplicative, and `wilsonStar`-invariant
and `f = c * g` with `c ≠ 0`. -/
theorem isWilsonCaseThree_of_mul_const {S : Type*} [Semigroup S] {σ : S → S} {μ : S → ℂ}
    {f g : S → ℂ} (hg_mul : IsMultiplicative g) (hg_ne : g ≠ 0)
    (hg_star : wilsonStar σ μ g = g) {c : ℂ} (hc : c ≠ 0) (hf : ∀ x : S, f x = c * g x) :
    IsWilsonCaseThree σ μ f g := by
  classical
  refine (isWilsonCaseThree_iff σ μ f g).mpr ⟨g, hg_mul, c, 0, 0, hg_ne, isMulAdditive_zero,
    hg_star, fun _ _ _ ↦ by simp, Or.inl hc, fun _ _ _ ↦ by simp, rfl, ?_,
    fun _ _ _ _ _ _ ↦ by simp, ?_⟩
  · intro x
    by_cases hx : x ∉ zeroIdeal g
    · simp only [dite_eq_left hx, Pi.zero_apply, add_zero, hf x]
      ring
    · have hxg : g x = 0 := not_not.mp hx
      simp only [dite_eq_right hx, hf x, hxg, mul_zero]
      split_ifs <;> rfl
  · intro _ _ y hy
    have hyg : g y = 0 := hy.1
    exact ⟨by simp [hf, hg_mul _ y, hyg], by simp [hf, hg_mul y _, hyg]⟩

/-- Upgrading `wilsonEven σ μ f = c * g` together with Ebanks' piecewise decomposition of
`wilsonOdd σ μ f` to `IsWilsonCaseThree σ μ f g`. -/
theorem isWilsonCaseThree_of_wilsonOdd_piecewise {S : Type*} [Semigroup S]
    {σ : S ≃* S} {μ : S →ₙ* ℂ} (hμ : ∀ x : S, μ (x * σ x) = 1) {f g : S → ℂ}
    (hfg : IsWilsonVariant σ μ f g) (hf_ne : f ≠ 0) (c : ℂ)
    (heven : ∀ y : S, wilsonEven σ μ f y = c * g y)
    (hodd_class : ∃ (χ : S → ℂ) (hχ : IsMultiplicative χ) (A : nonZeroSubsemigroup χ hχ → ℂ)
      (ρ : primeLayer χ → ℂ),
      χ ≠ 0 ∧ g = χ ∧ IsMulAdditive A ∧
      (∀ x, wilsonOdd σ μ f x = @dite _ (x ∉ zeroIdeal χ) (Classical.propDecidable _)
        (fun hx ↦ χ x * A ⟨x, hx⟩)
        (fun _ ↦ @dite _ (x ∈ primeLayer χ) (Classical.propDecidable _)
          (fun hp ↦ ρ ⟨x, hp⟩) (fun _ ↦ 0))) ∧
      (∀ (p : primeLayer χ) (u v : nonZeroSubsemigroup χ hχ),
        ρ ⟨u.1 * p.1, mul_mem_primeLayer_left u.2 p.2⟩ = ρ p * χ u.1 ∧
        ρ ⟨p.1 * v.1, mul_mem_primeLayer_right p.2 v.2⟩ = ρ p * χ v.1 ∧
        ρ ⟨u.1 * p.1 * v.1, mul_mem_primeLayer_both u.2 p.2 v.2⟩ = ρ p * χ (u.1 * v.1)) ∧
      (∀ x ∉ zeroIdeal χ, ∀ y ∈ zeroIdeal χ \ primeLayer χ,
        wilsonOdd σ μ f (x * y) = 0 ∧ wilsonOdd σ μ f (y * x) = 0)) :
    IsWilsonCaseThree σ μ f g := by
  classical
  rcases hodd_class with ⟨χ, hχ, A, ρ, hχ_ne, hgχ, hA, hodd, hρ_mul, hkill⟩
  have heven' : ∀ y : S, wilsonEven σ μ f y = c * χ y := fun y ↦ by rw [heven y, hgχ]
  have hf_piece : ∀ x : S, f x = @dite _ (x ∉ zeroIdeal χ) (Classical.propDecidable _)
      (fun hx ↦ χ x * (c + A ⟨x, hx⟩))
      (fun _ ↦ @dite _ (x ∈ primeLayer χ) (Classical.propDecidable _)
        (fun hp ↦ ρ ⟨x, hp⟩) (fun _ ↦ 0)) := by
    intro x
    rw [← wilsonEven_add_wilsonOdd σ μ f x, heven' x, hodd x]
    by_cases hx : x ∉ zeroIdeal χ
    · simp only [dite_eq_left hx]
      ring
    · have hx0 : χ x = 0 := not_not.mp hx
      simp only [dite_eq_right hx, hx0, mul_zero, zero_add]
  have h_even_eq (x y : S) :
      wilsonEven σ μ f (x * y) + μ y * wilsonEven σ μ f (σ y * x) =
        f x * χ y + wilsonStar σ μ f x * wilsonStar σ μ χ y := by
    have h1 := hfg x y
    have hodd1 := wilsonOdd_mul_eq hfg x y
    have hodd2 := wilsonOdd_mul_eq hfg (σ y) x
    have hs1 := wilsonEven_add_wilsonOdd σ μ f (x * y)
    have hs2 := wilsonEven_add_wilsonOdd σ μ f (σ y * x)
    rw [hgχ] at h1 hodd1 hodd2
    simp only [wilsonStar_apply] at hodd1 hodd2 ⊢
    linear_combination hs1 + μ y * hs2 + h1 - hodd1 - μ y * hodd2
  have hχ_star : wilsonStar σ μ χ = χ := by
    by_contra hne
    have hrel : ∀ x y : S,
        (c * χ x - f x) * χ y + (c * χ x - wilsonStar σ μ f x) * wilsonStar σ μ χ y = 0 := by
      intro x y
      have h := h_even_eq x y
      rw [heven' (x * y), heven' (σ y * x), hχ x y, hχ (σ y) x] at h
      simp only [wilsonStar_apply] at h ⊢
      linear_combination h
    have hstar_mul : IsMultiplicative (wilsonStar σ μ χ) := isMultiplicative_wilsonStar σ μ hχ
    have hstar_ne0 : wilsonStar σ μ χ ≠ 0 := wilsonStar_ne_zero hμ hχ_ne
    have hf_eq : ∀ x : S, f x = c * χ x := fun x ↦ by
      obtain ⟨hl, _⟩ :=
        hχ.eq_zero_and_eq_zero_of_add_mul_eq_zero hstar_mul hχ_ne hstar_ne0 (Ne.symm hne) (hrel x)
      linear_combination -hl
    have hstar_eq : ∀ x : S, wilsonStar σ μ f x = c * χ x := fun x ↦ by
      obtain ⟨_, hr⟩ :=
        hχ.eq_zero_and_eq_zero_of_add_mul_eq_zero hstar_mul hχ_ne hstar_ne0 (Ne.symm hne) (hrel x)
      linear_combination -hr
    have hc0 : c ≠ 0 := by
      intro hc
      apply hf_ne
      ext x
      simp [hf_eq x, hc]
    apply hne
    ext x
    have hfx := hstar_eq x
    simp only [wilsonStar_apply, hf_eq (σ x)] at hfx
    have hmul : c * wilsonStar σ μ χ x = c * χ x := by
      rw [wilsonStar_apply]
      linear_combination hfx
    exact mul_left_cancel₀ hc0 hmul
  have hA_σ : ∀ (u : S) (hu : u ∉ zeroIdeal χ) (hsu : σ u ∉ zeroIdeal χ),
      A ⟨σ u, hsu⟩ = -A ⟨u, hu⟩ := by
    intro u hu hsu
    have h := hfg u u
    have huu : u * u ∉ zeroIdeal χ := (nonZeroSubsemigroup χ hχ).mul_mem hu hu
    have hsuu : σ u * u ∉ zeroIdeal χ := (nonZeroSubsemigroup χ hχ).mul_mem hsu hu
    rw [hgχ, hf_piece (u * u), hf_piece (σ u * u), hf_piece u] at h
    simp only [dite_eq_left huu, dite_eq_left hsuu, dite_eq_left hu] at h
    have hAu : A ⟨u * u, huu⟩ = A ⟨u, hu⟩ + A ⟨u, hu⟩ := hA ⟨u, hu⟩ ⟨u, hu⟩
    have hAsu : A ⟨σ u * u, hsuu⟩ = A ⟨σ u, hsu⟩ + A ⟨u, hu⟩ := hA ⟨σ u, hsu⟩ ⟨u, hu⟩
    have hχsu : μ u * χ (σ u) = χ u := by
      have hx := congrFun hχ_star u
      simpa only [wilsonStar_apply] using hx
    rw [hAu, hAsu, hχ u u, hχ (σ u) u] at h
    have hprod : (χ u * χ u) * (A ⟨σ u, hsu⟩ + A ⟨u, hu⟩) = 0 := by
      linear_combination h - (c + A ⟨σ u, hsu⟩ + A ⟨u, hu⟩) * χ u * hχsu
    have hχu_ne : χ u ≠ 0 := hu
    have hadd0 : A ⟨σ u, hsu⟩ + A ⟨u, hu⟩ = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hχu_ne hχu_ne)
    linear_combination hadd0
  have hcAρ : c ≠ 0 ∨ A ≠ 0 ∨ ρ ≠ 0 := by
    by_contra! h0
    rcases h0 with ⟨hc0, hA0, hρ0⟩
    apply hf_ne
    ext x
    rw [hf_piece x]
    by_cases hx : x ∉ zeroIdeal χ
    · simp only [dite_eq_left hx, hc0, hA0, Pi.zero_apply, add_zero, mul_zero]
    · by_cases hp : x ∈ primeLayer χ
      · simp only [dite_eq_right hx, dite_eq_left hp, hρ0, Pi.zero_apply]
      · simp only [dite_eq_right hx, dite_eq_right hp, Pi.zero_apply]
  have hρ_σ : ∀ (p : S) (hp : p ∈ primeLayer χ) (hsp : σ p ∈ primeLayer χ),
      μ p * ρ ⟨σ p, hsp⟩ = -ρ ⟨p, hp⟩ := by
    intro p hp hsp
    obtain ⟨x⟩ := nonempty_nonZeroSubsemigroup_of_ne_zero hχ hχ_ne
    have hx_not : x.1 ∉ zeroIdeal χ := x.2
    have hxp : x.1 * p ∈ primeLayer χ := mul_mem_primeLayer_left x.2 hp
    have hspx : σ p * x.1 ∈ primeLayer χ := mul_mem_primeLayer_right hsp x.2
    have hxpI : x.1 * p ∈ zeroIdeal χ := primeLayer_subset_zeroIdeal χ hxp
    have hspxI : σ p * x.1 ∈ zeroIdeal χ := primeLayer_subset_zeroIdeal χ hspx
    have hp0 : χ p = 0 := primeLayer_subset_zeroIdeal χ hp
    have h := hfg x.1 p
    rw [hgχ, hf_piece (x.1 * p), hf_piece (σ p * x.1)] at h
    simp only [dite_eq_right (not_not.mpr hxpI), dite_eq_left hxp,
      dite_eq_right (not_not.mpr hspxI), dite_eq_left hspx, hp0, mul_zero] at h
    have h1 := (hρ_mul ⟨p, hp⟩ x x).1
    have h2 := (hρ_mul ⟨σ p, hsp⟩ x x).2.1
    change ρ ⟨x.1 * p, hxp⟩ = ρ ⟨p, hp⟩ * χ x.1 at h1
    change ρ ⟨σ p * x.1, hspx⟩ = ρ ⟨σ p, hsp⟩ * χ x.1 at h2
    rw [h1, h2] at h
    have hmul : (ρ ⟨p, hp⟩ + μ p * ρ ⟨σ p, hsp⟩) * χ x.1 = 0 := by
      linear_combination h
    have hadd0 : ρ ⟨p, hp⟩ + μ p * ρ ⟨σ p, hsp⟩ = 0 :=
      (mul_eq_zero.mp hmul).resolve_right hx_not
    linear_combination hadd0
  refine (isWilsonCaseThree_iff σ μ f g).mpr
    ⟨χ, hχ, c, A, ρ, hχ_ne, hA, hχ_star, hA_σ, hcAρ, hρ_σ, hgχ, hf_piece, ?_, ?_⟩
  · intro p hp u v hu hv
    exact hρ_mul ⟨p, hp⟩ ⟨u, hu⟩ ⟨v, hv⟩
  · intro x hx y hy
    have hxy0 : χ (x * y) = 0 := mul_mem_zeroIdeal_left hχ x hy.1
    have hyx0 : χ (y * x) = 0 := mul_mem_zeroIdeal_right hχ x hy.1
    have hk := hkill x hx y hy
    have hexy : wilsonEven σ μ f (x * y) = 0 := by rw [heven' (x * y), hxy0, mul_zero]
    have heyx : wilsonEven σ μ f (y * x) = 0 := by rw [heven' (y * x), hyx0, mul_zero]
    exact ⟨by rw [← wilsonEven_add_wilsonOdd σ μ f (x * y), hexy, hk.1, add_zero],
      by rw [← wilsonEven_add_wilsonOdd σ μ f (y * x), heyx, hk.2, add_zero]⟩

/-- Ruling out the degenerate half-character case `g = χ / 2` when `wilsonEven σ μ f` is not a
scalar multiple of `g`. -/
theorem not_isWilsonVariant_of_half_isMultiplicative {S : Type*} [Semigroup S]
    {σ : S ≃* S} {μ : S →ₙ* ℂ} (hμ : ∀ x : S, μ (x * σ x) = 1) {f g χ : S → ℂ}
    (hfg : IsWilsonVariant σ μ f g)
    (hne : ¬ ∃ c : ℂ, ∀ y : S, wilsonEven σ μ f y = c * g y)
    (hχ : IsMultiplicative χ) (hχ_ne : χ ≠ 0) (hg : ∀ x : S, g x = χ x / 2) :
    False := by
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hχ_ne
  dsimp only [Pi.zero_apply] at hz₀
  let β : ℂ := wilsonStar σ μ f z₀ / χ z₀
  let k : S → ℂ := fun y ↦ -wilsonStar σ μ f (y * z₀) / χ z₀
  have h_rej2 (x y : S) : f (x * y) = β * χ (x * y) + χ x * k y + χ y * f x := by
    have hassoc := wilsonOdd_assoc_eq hfg x y z₀
    rw [hg z₀, hg (x * y), hg (y * z₀), hg x, hχ x y, hχ y z₀] at hassoc
    have hmul : χ z₀ * (f (x * y) - χ y * f x) =
        χ x * (χ y * wilsonStar σ μ f z₀ - wilsonStar σ μ f (y * z₀)) := by
      linear_combination 2 * hassoc
    have hdiv : f (x * y) - χ y * f x =
        (wilsonStar σ μ f z₀ / χ z₀) * (χ x * χ y) +
          χ x * (-wilsonStar σ μ f (y * z₀) / χ z₀) := by
      calc f (x * y) - χ y * f x
          = (χ z₀)⁻¹ * (χ z₀ * (f (x * y) - χ y * f x)) := by field_simp [hz₀]
        _ = (χ z₀)⁻¹ * (χ x * (χ y * wilsonStar σ μ f z₀ - wilsonStar σ μ f (y * z₀))) := by
            rw [hmul]
        _ = (wilsonStar σ μ f z₀ / χ z₀) * (χ x * χ y) +
              χ x * (-wilsonStar σ μ f (y * z₀) / χ z₀) := by
            field_simp [hz₀]; ring
    dsimp only [β, k]
    rw [hχ x y]
    linear_combination hdiv
  have h_rej4 (x y : S) :
      χ x * (β * (χ y + wilsonStar σ μ χ y) + wilsonStar σ μ f y + k y) =
        -(wilsonStar σ μ χ y * k x) := by
    have h1 := h_rej2 x y
    have h2 := h_rej2 (σ y) x
    have hmain := hfg x y
    rw [hg y] at hmain
    rw [hχ x y] at h1
    rw [hχ (σ y) x] at h2
    simp only [wilsonStar_apply]
    linear_combination hmain - h1 - μ y * h2
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hχ_ne
  dsimp only [Pi.zero_apply] at hx₀
  let a₁ : ℂ := -β
  let a₂ : ℂ := -β - k x₀ / χ x₀
  have hfstar_add_k (y : S) :
      wilsonStar σ μ f y + k y = a₁ * χ y + a₂ * wilsonStar σ μ χ y := by
    have h := h_rej4 x₀ y
    have hdiv : β * (χ y + wilsonStar σ μ χ y) + wilsonStar σ μ f y + k y =
        -(k x₀ / χ x₀) * wilsonStar σ μ χ y := by
      calc β * (χ y + wilsonStar σ μ χ y) + wilsonStar σ μ f y + k y
          = (χ x₀)⁻¹ * (χ x₀ * (β * (χ y + wilsonStar σ μ χ y) +
              wilsonStar σ μ f y + k y)) := by field_simp [hx₀]
        _ = (χ x₀)⁻¹ * (-(wilsonStar σ μ χ y * k x₀)) := by rw [h]
        _ = -(k x₀ / χ x₀) * wilsonStar σ μ χ y := by field_simp [hx₀]
    dsimp only [a₁, a₂]
    linear_combination hdiv
  have hstar_ne : wilsonStar σ μ χ ≠ 0 := wilsonStar_ne_zero hμ hχ_ne
  obtain ⟨y₁, hy₁⟩ := Function.ne_iff.mp hstar_ne
  dsimp only [Pi.zero_apply] at hy₁
  let b₁ : ℂ := β + a₁
  let b₂ : ℂ := β + a₂
  let c₁ : ℂ := a₁ + (b₁ * χ y₁ + b₂ * wilsonStar σ μ χ y₁) / wilsonStar σ μ χ y₁
  let c₂ : ℂ := a₂
  have hfstar_eq (x : S) :
      wilsonStar σ μ f x = c₁ * χ x + c₂ * wilsonStar σ μ χ x := by
    have h := h_rej4 x y₁
    have hy1 := hfstar_add_k y₁
    have hk := hfstar_add_k x
    have hmul : wilsonStar σ μ χ y₁ * (wilsonStar σ μ f x - a₁ * χ x - a₂ * wilsonStar σ μ χ x) =
        (b₁ * χ y₁ + b₂ * wilsonStar σ μ χ y₁) * χ x := by
      dsimp only [b₁, b₂]
      linear_combination wilsonStar σ μ χ y₁ * hk - h + χ x * hy1
    have hdiv : wilsonStar σ μ f x - a₁ * χ x - a₂ * wilsonStar σ μ χ x =
        ((b₁ * χ y₁ + b₂ * wilsonStar σ μ χ y₁) / wilsonStar σ μ χ y₁) * χ x := by
      calc wilsonStar σ μ f x - a₁ * χ x - a₂ * wilsonStar σ μ χ x
          = (wilsonStar σ μ χ y₁)⁻¹ *
              (wilsonStar σ μ χ y₁ *
                (wilsonStar σ μ f x - a₁ * χ x - a₂ * wilsonStar σ μ χ x)) := by
            field_simp [hy₁]
        _ = (wilsonStar σ μ χ y₁)⁻¹ * ((b₁ * χ y₁ + b₂ * wilsonStar σ μ χ y₁) * χ x) := by
            rw [hmul]
        _ = ((b₁ * χ y₁ + b₂ * wilsonStar σ μ χ y₁) / wilsonStar σ μ χ y₁) * χ x := by
            field_simp [hy₁]
    dsimp only [c₁, c₂]
    linear_combination hdiv
  have hfstar_cent : IsCentral (wilsonStar σ μ f) := by
    have hcent1 := hχ.isAbelian.isCentral
    have hcent2 := (isMultiplicative_wilsonStar σ μ hχ).isAbelian.isCentral
    intro x y
    rw [hfstar_eq (x * y), hfstar_eq (y * x), hcent1 x y, hcent2 x y]
  have hf_cent : IsCentral f := (isCentral_wilsonStar_iff hμ f).mp hfstar_cent
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hχ_ne
    ext x
    have hx := congrFun hg0 x
    simp only [hg x, Pi.zero_apply, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at hx
    exact hx
  exact hne (exists_eq_const_mul_of_isCentral hfg hf_cent hg_ne)

/-- Ruling out the two-character sine-addition branch `g = (χ₁ + χ₂) / 2` together with a
multiplicative decomposition `g (x * y) = f x * h₁ y + g x * h₂ y` when `wilsonEven σ μ f` is not
a scalar multiple of `g`. -/
theorem false_of_not_exists_const_mul_two_distinct {S : Type*} [Semigroup S]
    {σ : S ≃* S} {μ : S →ₙ* ℂ} (hμ : ∀ x : S, μ (x * σ x) = 1) {f g χ₁ χ₂ : S → ℂ}
    (hfg : IsWilsonVariant σ μ f g) (hf_ne : f ≠ 0) (hg_ne : g ≠ 0)
    (hne : ¬ ∃ c : ℂ, ∀ y : S, wilsonEven σ μ f y = c * g y)
    (hχ₁ : IsMultiplicative χ₁) (hχ₂ : IsMultiplicative χ₂) (hne_χ : χ₁ ≠ χ₂)
    (hg_avg : ∀ x : S, g x = (χ₁ x + χ₂ x) / 2)
    {h₁ h₂ : S → ℂ} (hg_mul : ∀ x y : S, g (x * y) = f x * h₁ y + g x * h₂ y) :
    False := by
  have hg_ab : IsAbelian g := isAbelian_right_of_isWilsonVariant hfg hf_ne
  by_cases hh₁ : h₁ = 0
  · obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hg_ne
    dsimp only [Pi.zero_apply] at hx₀
    let b : ℂ := h₂ x₀ / g x₀
    have hg_sq (x y : S) : g (x * y) = b * g x * g y := by
      have h1 := hg_mul x y
      have h2 := hg_mul x₀ y
      have h3 := hg_mul y x₀
      simp only [hh₁, Pi.zero_apply, mul_zero, zero_add] at h1 h2 h3
      have hcent : g (x₀ * y) = g (y * x₀) := hg_ab.1 x₀ y
      have hh2_eq : h₂ y = b * g y := by
        have hmul : g x₀ * h₂ y = h₂ x₀ * g y := by
          linear_combination hcent - h2 + h3
        calc h₂ y = (g x₀)⁻¹ * (g x₀ * h₂ y) := by field_simp [hx₀]
          _ = (g x₀)⁻¹ * (h₂ x₀ * g y) := by rw [hmul]
          _ = b * g y := by dsimp only [b]; field_simp [hx₀]
      rw [h1, hh2_eq]
      ring
    have hpoly (y x : S) :
        ((2 - b) * χ₁ y - b * χ₂ y) * χ₁ x + ((2 - b) * χ₂ y - b * χ₁ y) * χ₂ x = 0 := by
      have h := hg_sq x y
      rw [hg_avg (x * y), hg_avg x, hg_avg y, hχ₁ x y, hχ₂ x y] at h
      linear_combination 4 * h
    have hsplit : ∀ y : S,
        (∀ x : S, ((2 - b) * χ₁ y - b * χ₂ y) * χ₁ x = 0) ∧
        (∀ x : S, ((2 - b) * χ₂ y - b * χ₁ y) * χ₂ x = 0) :=
      fun y ↦ hχ₁.eq_zero_of_add_mul_eq_zero hχ₂ hne_χ (hpoly y)
    by_cases h1_zero : χ₁ = 0
    · have h2_ne : χ₂ ≠ 0 := fun h2_zero ↦ hne_χ (h1_zero.trans h2_zero.symm)
      exact not_isWilsonVariant_of_half_isMultiplicative hμ hfg hne hχ₂ h2_ne
        (fun x ↦ by simp [hg_avg x, h1_zero])
    · by_cases h2_zero : χ₂ = 0
      · exact not_isWilsonVariant_of_half_isMultiplicative hμ hfg hne hχ₁ h1_zero
          (fun x ↦ by simp [hg_avg x, h2_zero])
      · obtain ⟨x₁, hx₁⟩ := Function.ne_iff.mp h1_zero
        have hcoef (y : S) : (2 - b) * χ₁ y + (-b) * χ₂ y = 0 := by
          have hy := (hsplit y).1 x₁
          have h0 := (mul_eq_zero.mp hy).resolve_right hx₁
          linear_combination h0
        obtain ⟨hb1, hb2⟩ :=
          hχ₁.eq_zero_and_eq_zero_of_add_mul_eq_zero hχ₂ h1_zero h2_zero hne_χ hcoef
        have h20 : (2 : ℂ) = 0 := by linear_combination hb1 - hb2
        exact two_ne_zero h20
  · obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hh₁
    dsimp only [Pi.zero_apply] at hy₀
    have hf_eq (x : S) :
        f x = ((χ₁ y₀ / 2 - h₂ y₀ / 2) / h₁ y₀) * χ₁ x +
          ((χ₂ y₀ / 2 - h₂ y₀ / 2) / h₁ y₀) * χ₂ x := by
      have h := hg_mul x y₀
      rw [hg_avg (x * y₀), hg_avg x, hχ₁ x y₀, hχ₂ x y₀] at h
      have hmul : h₁ y₀ * f x = (χ₁ y₀ / 2 - h₂ y₀ / 2) * χ₁ x +
          (χ₂ y₀ / 2 - h₂ y₀ / 2) * χ₂ x := by
        linear_combination -h
      calc f x = (h₁ y₀)⁻¹ * (h₁ y₀ * f x) := by field_simp [hy₀]
        _ = (h₁ y₀)⁻¹ * ((χ₁ y₀ / 2 - h₂ y₀ / 2) * χ₁ x +
              (χ₂ y₀ / 2 - h₂ y₀ / 2) * χ₂ x) := by rw [hmul]
        _ = ((χ₁ y₀ / 2 - h₂ y₀ / 2) / h₁ y₀) * χ₁ x +
              ((χ₂ y₀ / 2 - h₂ y₀ / 2) / h₁ y₀) * χ₂ x := by
            field_simp [hy₀]
    have hf_cent : IsCentral f := by
      have hc1 := hχ₁.isAbelian.isCentral
      have hc2 := hχ₂.isAbelian.isCentral
      intro x y
      rw [hf_eq (x * y), hf_eq (y * x), hc1 x y, hc2 x y]
    exact hne (exists_eq_const_mul_of_isCentral hfg hf_cent hg_ne)

end CaseReductions

end Papers.arxiv_2210_09939
