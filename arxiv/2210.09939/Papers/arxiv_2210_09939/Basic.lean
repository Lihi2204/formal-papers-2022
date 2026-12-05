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

public import Papers.arxiv_2210_09939.SineAddition
public import Papers.arxiv_2210_09939.Defs

/-!
# Structural Lemmas for a Variant of Wilson's Functional Equation on Semigroups

Proofs of Lemmas 3.1 and 3.2 in Aserrar, Chahbi, and Elqorachi (*A variant of Wilson's functional
equation on semigroups*, `arXiv:2210.09939v1`, `youssef2.tex`,
lines 132–235), linking solutions `(f, g)` of `Papers.arxiv_2210_09939.IsWilsonVariant σ μ f g`
on a semigroup `S` to the sine addition law, linear dependence/independence of `wilsonEven σ μ f`
and `g`, multiplicative decompositions, and automorphism invariance of prime layers.

## Main declarations

- **Lemma 3.1**:
  `Papers.arxiv_2210_09939.isSineAddition_wilsonShift`,
  `Papers.arxiv_2210_09939.isAbelian_wilsonShift`,
  `Papers.arxiv_2210_09939.isAbelian_right_of_isWilsonVariant`,
  `Papers.arxiv_2210_09939.wilsonOdd_mul_eq`,
  `Papers.arxiv_2210_09939.mul_eq_wilsonEven_add_wilsonStar`,
  `Papers.arxiv_2210_09939.exists_eq_const_mul_of_isCentral`,
  `Papers.arxiv_2210_09939.linearDependent_wilsonEven_of_isCentral`,
  `Papers.arxiv_2210_09939.wilsonOdd_assoc_eq`,
  `Papers.arxiv_2210_09939.exists_mul_eq_add_of_not_exists_const_mul`,
  `Papers.arxiv_2210_09939.exists_mul_eq_add_of_linearIndependent`,
  `Papers.arxiv_2210_09939.exists_mul_eq_add_of_isMultiplicative`.
- **Lemma 3.2**:
  `Papers.arxiv_2210_09939.aut_image_primeLayer_subset`,
  `Papers.arxiv_2210_09939.aut_image_zeroIdeal_sdiff_primeLayer_subset`.

## Source correspondence

- `youssef2.tex` (`arXiv:2210.09939v1`, lines 132–235):
  - Section 3, Lemma 3.1:
    - Part (1): `Papers.arxiv_2210_09939.isSineAddition_wilsonShift`,
      `Papers.arxiv_2210_09939.isAbelian_wilsonShift`,
      `Papers.arxiv_2210_09939.isAbelian_right_of_isWilsonVariant`.
    - Part (2): `Papers.arxiv_2210_09939.wilsonOdd_mul_eq`.
    - Part (3): `Papers.arxiv_2210_09939.mul_eq_wilsonEven_add_wilsonStar`.
    - Part (4): `Papers.arxiv_2210_09939.exists_eq_const_mul_of_isCentral`,
      `Papers.arxiv_2210_09939.linearDependent_wilsonEven_of_isCentral`.
    - Part (5): `Papers.arxiv_2210_09939.exists_mul_eq_add_of_not_exists_const_mul`,
      `Papers.arxiv_2210_09939.exists_mul_eq_add_of_linearIndependent`.
    - Part (6): `Papers.arxiv_2210_09939.exists_mul_eq_add_of_isMultiplicative`.
  - Section 3, Lemma 3.2:
    - Part (1): `Papers.arxiv_2210_09939.aut_image_primeLayer_subset`.
    - Part (2): `Papers.arxiv_2210_09939.aut_image_zeroIdeal_sdiff_primeLayer_subset`.

## Formalization Notes

- **Formalization note on Lemma 3.1(1) (`\label{Lemma}`, part (1))**: the paper states without a
  nonzero hypothesis on `f` that `g` is abelian and central; when `f = 0`, any function
  `g : S → ℂ` satisfies the functional equation identically, so on a non-commutative semigroup `g`
  need not be central or abelian. `Papers.arxiv_2210_09939.isAbelian_right_of_isWilsonVariant`
  supplies the explicit hypothesis `(hf : f ≠ 0)`, while
  `Papers.arxiv_2210_09939.isAbelian_wilsonShift` holds unconditionally for every `a : S`.
-/

@[expose] public section

namespace Papers.arxiv_2210_09939

section SolutionProperties

/-- For any solution `(f, g)` of `IsWilsonVariant σ μ f g` on a semigroup `S` and any `a : S`,
the pair `(wilsonShift f g a, g)` satisfies the sine addition law. -/
theorem isSineAddition_wilsonShift {S : Type*} [Semigroup S] {σ : S ≃* S} {μ : S →ₙ* ℂ}
    {f g : S → ℂ} (hfg : IsWilsonVariant σ μ f g) (a : S) :
    IsSineAddition (wilsonShift f g a) g := by
  intro x y
  simp only [wilsonShift_apply]
  have h1 := hfg (a * x) y
  have h2 := hfg (σ y * a) x
  have h3 := hfg a (x * y)
  have h4 := hfg a y
  rw [map_mul σ x y, map_mul μ x y] at h3
  rw [mul_assoc (σ y) a x] at h2
  rw [mul_assoc (σ x) (σ y) a] at h3
  rw [mul_assoc a x y] at h1
  linear_combination (h1 - μ y * h2 + h3 - 2 * g x * h4) / 2

/-- For any solution `(f, g)` of `IsWilsonVariant σ μ f g` on a semigroup `S` and any `a : S`,
the Wilson shift `wilsonShift f g a` is an abelian function. -/
theorem isAbelian_wilsonShift {S : Type*} [Semigroup S] {σ : S ≃* S} {μ : S →ₙ* ℂ}
    {f g : S → ℂ} (hfg : IsWilsonVariant σ μ f g) (a : S) :
    IsAbelian (wilsonShift f g a) := by
  by_cases ha : wilsonShift f g a = 0
  · rw [ha]
    exact isAbelian_zero
  · exact ((isSineAddition_wilsonShift hfg a).isAbelian ha).1

/-- If `(f, g)` satisfies `IsWilsonVariant σ μ f g` on a semigroup `S` with `f ≠ 0`, then `g` is
an abelian function on `S`. -/
theorem isAbelian_right_of_isWilsonVariant {S : Type*} [Semigroup S] {σ : S ≃* S}
    {μ : S →ₙ* ℂ} {f g : S → ℂ} (hfg : IsWilsonVariant σ μ f g) (hf : f ≠ 0) :
    IsAbelian g := by
  by_cases hshift : ∃ a : S, wilsonShift f g a ≠ 0
  · obtain ⟨a, ha⟩ := hshift
    exact ((isSineAddition_wilsonShift hfg a).isAbelian ha).2
  · push Not at hshift
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hf
    have hg_mul : IsMultiplicative g := by
      intro x y
      have hxy := congrFun (hshift a₀) (x * y)
      have hx := congrFun (hshift a₀) x
      have haxy := congrFun (hshift (a₀ * x)) y
      simp only [wilsonShift_apply, Pi.zero_apply, sub_eq_zero] at hxy hx haxy
      rw [mul_assoc] at haxy
      have heq : f a₀ * g (x * y) = f a₀ * (g x * g y) := by
        rw [← hxy, haxy, hx, mul_assoc]
      exact mul_left_cancel₀ ha₀ heq
    exact hg_mul.isAbelian

/-- Multiplicative identity for the `μ`-twisted odd part `wilsonOdd σ μ f`. -/
theorem wilsonOdd_mul_eq {S : Type*} [Mul S] {σ : S ≃* S} {μ : S →ₙ* ℂ}
    {f g : S → ℂ} (hfg : IsWilsonVariant σ μ f g) (x y : S) :
    wilsonOdd σ μ f (x * y) = f x * g y - wilsonStar σ μ f y * g x := by
  have h1 := hfg x y
  have h2 := hfg (σ y) x
  rw [← map_mul σ x y] at h2
  simp only [wilsonOdd_apply, wilsonStar_apply, map_mul μ]
  linear_combination (h1 - μ y * h2) / 2

/-- Expansion of `f (x * y)` in terms of `f`, `g`, `wilsonEven σ μ f`, and `wilsonStar σ μ f`. -/
theorem mul_eq_wilsonEven_add_wilsonStar {S : Type*} [Mul S] {σ : S ≃* S} {μ : S →ₙ* ℂ}
    {f g : S → ℂ} (hfg : IsWilsonVariant σ μ f g) (x y : S) :
    f (x * y) = 2 * f x * g y + 2 * f y * g x - 4 * wilsonEven σ μ f y * g x +
      wilsonStar σ μ f (x * y) := by
  have hodd := wilsonOdd_mul_eq hfg x y
  simp only [wilsonOdd_apply, wilsonEven_apply] at hodd ⊢
  linear_combination 2 * hodd

/-- If `(f, g)` satisfies `IsWilsonVariant σ μ f g` with `f` central and `g ≠ 0`, then
`wilsonEven σ μ f` is a scalar multiple of `g`. -/
theorem exists_eq_const_mul_of_isCentral {S : Type*} [Mul S] {σ : S ≃* S} {μ : S →ₙ* ℂ}
    {f g : S → ℂ} (hfg : IsWilsonVariant σ μ f g) (hf : IsCentral f) (hg : g ≠ 0) :
    ∃ c : ℂ, ∀ y : S, wilsonEven σ μ f y = c * g y := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hg
  dsimp only [Pi.zero_apply] at hx₀
  refine ⟨wilsonEven σ μ f x₀ / g x₀, fun y ↦ ?_⟩
  have h1 := mul_eq_wilsonEven_add_wilsonStar hfg x₀ y
  have h2 := mul_eq_wilsonEven_add_wilsonStar hfg y x₀
  have hcf : f (x₀ * y) = f (y * x₀) := hf x₀ y
  have hcstar : wilsonStar σ μ f (x₀ * y) = wilsonStar σ μ f (y * x₀) :=
    isCentral_wilsonStar σ μ hf x₀ y
  have heq : wilsonEven σ μ f y * g x₀ = wilsonEven σ μ f x₀ * g y := by
    linear_combination (h1 - h2 - hcf + hcstar) / 4
  rw [div_mul_eq_mul_div, eq_div_iff hx₀]
  exact heq

private theorem not_exists_const_mul_of_linearIndependent {S : Type*} {u g : S → ℂ}
    (hli : LinearIndependent ℂ ![u, g]) : ¬ ∃ c : ℂ, ∀ y : S, u y = c * g y := by
  rintro ⟨c, hc⟩
  have hsum : ∑ i : Fin 2, ![1, -c] i • ![u, g] i = 0 := by
    rw [Fin.sum_univ_two]
    ext y
    simp [hc y]
  have h0 := Fintype.linearIndependent_iff.mp hli ![1, -c] hsum 0
  simp at h0

/-- If `(f, g)` satisfies `IsWilsonVariant σ μ f g` with `f` central and `g ≠ 0`, then
`wilsonEven σ μ f` and `g` are `ℂ`-linearly dependent. -/
theorem linearDependent_wilsonEven_of_isCentral {S : Type*} [Mul S] {σ : S ≃* S} {μ : S →ₙ* ℂ}
    {f g : S → ℂ} (hfg : IsWilsonVariant σ μ f g) (hf : IsCentral f) (hg : g ≠ 0) :
    ¬ LinearIndependent ℂ ![wilsonEven σ μ f, g] :=
  fun hli ↦ not_exists_const_mul_of_linearIndependent hli
    (exists_eq_const_mul_of_isCentral hfg hf hg)

/-- Associativity identity equating two expansions of `wilsonOdd σ μ f (x * y * z)`. -/
theorem wilsonOdd_assoc_eq {S : Type*} [Semigroup S] {σ : S ≃* S} {μ : S →ₙ* ℂ}
    {f g : S → ℂ} (hfg : IsWilsonVariant σ μ f g) (x y z : S) :
    f (x * y) * g z - wilsonStar σ μ f z * g (x * y) =
      f x * g (y * z) - wilsonStar σ μ f (y * z) * g x := by
  have hL := wilsonOdd_mul_eq hfg (x * y) z
  have hR := wilsonOdd_mul_eq hfg x (y * z)
  rw [mul_assoc] at hL
  exact hL.symm.trans hR

/-- If `(f, g)` satisfies `IsWilsonVariant σ μ f g` on a semigroup `S` with `g ≠ 0` and
`wilsonEven σ μ f` is not a scalar multiple of `g`, then `g (x * y)` decomposes as
`f x * h₁ y + g x * h₂ y`. -/
theorem exists_mul_eq_add_of_not_exists_const_mul {S : Type*} [Semigroup S]
    {σ : S ≃* S} {μ : S →ₙ* ℂ} (hμ : ∀ x : S, μ (x * σ x) = 1)
    {f g : S → ℂ} (hfg : IsWilsonVariant σ μ f g)
    (hne : ¬ ∃ c : ℂ, ∀ y : S, wilsonEven σ μ f y = c * g y) (hg : g ≠ 0) :
    ∃ h₁ h₂ : S → ℂ, ∀ x y : S, g (x * y) = f x * h₁ y + g x * h₂ y := by
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hne
    refine ⟨0, fun y ↦ ?_⟩
    simp [hf0]
  have hg_ab : IsAbelian g := isAbelian_right_of_isWilsonVariant hfg hf_ne
  have hstar_indep : ∃ z₁ z₂ : S,
      g z₁ * wilsonStar σ μ f z₂ - g z₂ * wilsonStar σ μ f z₁ ≠ 0 := by
    by_contra! hdet
    obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hg
    dsimp only [Pi.zero_apply] at hz₀
    have hstar_prop : ∀ z : S, wilsonStar σ μ f z = (wilsonStar σ μ f z₀ / g z₀) * g z := by
      intro z
      have hz := hdet z₀ z
      have hmul : wilsonStar σ μ f z * g z₀ = wilsonStar σ μ f z₀ * g z := by
        linear_combination hz
      rw [div_mul_eq_mul_div, eq_div_iff hz₀]
      exact hmul
    have hstar_cent : IsCentral (wilsonStar σ μ f) := by
      intro x y
      rw [hstar_prop (x * y), hstar_prop (y * x), hg_ab.1 x y]
    have hf_cent : IsCentral f := (isCentral_wilsonStar_iff hμ f).mp hstar_cent
    exact hne (exists_eq_const_mul_of_isCentral hfg hf_cent hg)
  obtain ⟨z₁, z₂, hΔ⟩ := hstar_indep
  set Δ : ℂ := g z₁ * wilsonStar σ μ f z₂ - g z₂ * wilsonStar σ μ f z₁
  have key (x y z : S) :
      g z * (g x * wilsonEven σ μ f y - wilsonEven σ μ f (x * y)) +
        wilsonStar σ μ f z * (g (x * y) - g x * g y) =
      f x * (g y * g z - g (y * z)) +
        g x * (wilsonEven σ μ f (y * z) - wilsonEven σ μ f y * g z) := by
    have hb5 := wilsonOdd_assoc_eq hfg x y z
    have hxy := wilsonEven_add_wilsonOdd σ μ f (x * y)
    have hyz := wilsonEven_sub_wilsonOdd σ μ f (y * z)
    have hodd_xy := wilsonOdd_mul_eq hfg x y
    have hodd_yz := wilsonOdd_mul_eq hfg y z
    have hy2 := wilsonEven_apply σ μ f y
    linear_combination -hb5 - g z * (hxy - hodd_xy) - g x * (hyz + hodd_yz) +
      2 * g x * g z * hy2
  refine ⟨fun y ↦ (-Δ)⁻¹ * (g z₂ * (g y * g z₁ - g (y * z₁)) - g z₁ * (g y * g z₂ - g (y * z₂))),
    fun y ↦ g y + (-Δ)⁻¹ * (g z₂ * (wilsonEven σ μ f (y * z₁) - wilsonEven σ μ f y * g z₁) -
      g z₁ * (wilsonEven σ μ f (y * z₂) - wilsonEven σ μ f y * g z₂)), fun x y ↦ ?_⟩
  have hk1 := key x y z₁
  have hk2 := key x y z₂
  have hnegΔ : -Δ ≠ 0 := neg_ne_zero.mpr hΔ
  have hmul : (-Δ) * (g (x * y) - g x * g y) =
      f x * (g z₂ * (g y * g z₁ - g (y * z₁)) - g z₁ * (g y * g z₂ - g (y * z₂))) +
      g x * (g z₂ * (wilsonEven σ μ f (y * z₁) - wilsonEven σ μ f y * g z₁) -
        g z₁ * (wilsonEven σ μ f (y * z₂) - wilsonEven σ μ f y * g z₂)) := by
    have hΔ_eq : -Δ = g z₂ * wilsonStar σ μ f z₁ - g z₁ * wilsonStar σ μ f z₂ := by
      dsimp [Δ]; ring
    rw [hΔ_eq]
    linear_combination g z₂ * hk1 - g z₁ * hk2
  have hdiv : g (x * y) - g x * g y =
      f x * ((-Δ)⁻¹ * (g z₂ * (g y * g z₁ - g (y * z₁)) - g z₁ * (g y * g z₂ - g (y * z₂)))) +
      g x * ((-Δ)⁻¹ * (g z₂ * (wilsonEven σ μ f (y * z₁) - wilsonEven σ μ f y * g z₁) -
        g z₁ * (wilsonEven σ μ f (y * z₂) - wilsonEven σ μ f y * g z₂))) := by
    calc g (x * y) - g x * g y
        = (-Δ)⁻¹ * ((-Δ) * (g (x * y) - g x * g y)) := by field_simp [hnegΔ]
      _ = _ := by rw [hmul]; ring
  linear_combination hdiv

/-- If `(f, g)` satisfies `IsWilsonVariant σ μ f g` on a semigroup `S` and
`wilsonEven σ μ f, g` are `ℂ`-linearly independent, then `g (x * y)` decomposes as
`f x * h₁ y + g x * h₂ y`. -/
theorem exists_mul_eq_add_of_linearIndependent {S : Type*} [Semigroup S]
    {σ : S ≃* S} {μ : S →ₙ* ℂ} (hμ : ∀ x : S, μ (x * σ x) = 1)
    {f g : S → ℂ} (hfg : IsWilsonVariant σ μ f g)
    (hli : LinearIndependent ℂ ![wilsonEven σ μ f, g]) :
    ∃ h₁ h₂ : S → ℂ, ∀ x y : S, g (x * y) = f x * h₁ y + g x * h₂ y :=
  exists_mul_eq_add_of_not_exists_const_mul hμ hfg
    (not_exists_const_mul_of_linearIndependent hli) (hli.ne_zero 1)

/-- If `(f, g)` satisfies `IsWilsonVariant σ μ f g` on a semigroup `S` with `g` multiplicative and
nonzero, then there exists `h : S → ℂ` such that `f (x * y) = f x * g y + g x * h y` for all
`x, y : S`. -/
theorem exists_mul_eq_add_of_isMultiplicative {S : Type*} [Semigroup S] {σ : S ≃* S}
    {μ : S →ₙ* ℂ} {f g : S → ℂ} (hfg : IsWilsonVariant σ μ f g)
    (hg_mul : IsMultiplicative g) (hg_ne : g ≠ 0) :
    ∃ h : S → ℂ, ∀ x y : S, f (x * y) = f x * g y + g x * h y := by
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hg_ne
  dsimp only [Pi.zero_apply] at hz₀
  refine ⟨fun y ↦ (g z₀)⁻¹ * (wilsonStar σ μ f z₀ * g y - wilsonStar σ μ f (y * z₀)),
    fun x y ↦ ?_⟩
  have hb5 := wilsonOdd_assoc_eq hfg x y z₀
  rw [hg_mul x y, hg_mul y z₀] at hb5
  have hmul : g z₀ * (f (x * y) - f x * g y) =
      g x * (wilsonStar σ μ f z₀ * g y - wilsonStar σ μ f (y * z₀)) := by
    linear_combination hb5
  have hdiv : f (x * y) - f x * g y =
      g x * ((g z₀)⁻¹ * (wilsonStar σ μ f z₀ * g y - wilsonStar σ μ f (y * z₀))) := by
    calc f (x * y) - f x * g y
        = (g z₀)⁻¹ * (g z₀ * (f (x * y) - f x * g y)) := by field_simp [hz₀]
      _ = _ := by rw [hmul]; ring
  linear_combination hdiv

end SolutionProperties

section PrimeLayerInvariance

/-- A semigroup automorphism `σ : S ≃* S` preserving `χ : S → ℂ` (in the sense `χ ∘ σ = χ`)
maps `primeLayer χ` into itself. Multiplicativity and nonvanishing of `χ` are not required. -/
theorem aut_image_primeLayer_subset {S : Type*} [Semigroup S] (σ : S ≃* S) {χ : S → ℂ}
    (hσ : χ ∘ σ = χ) : σ '' primeLayer χ ⊆ primeLayer χ := by
  rintro _ ⟨p, hp, rfl⟩
  have hzero : ∀ x : S, χ (σ x) = 0 ↔ χ x = 0 := fun x ↦ by
    have hx := congrFun hσ x
    dsimp only [Function.comp_apply] at hx
    rw [hx]
  exact (mem_primeLayer_map_iff_of_mulEquiv σ hzero p).mpr hp

/-- A semigroup automorphism `σ : S ≃* S` preserving `χ : S → ℂ` (in the sense `χ ∘ σ = χ`)
maps `zeroIdeal χ \ primeLayer χ` into itself. Multiplicativity and nonvanishing of `χ` are not
required. -/
theorem aut_image_zeroIdeal_sdiff_primeLayer_subset {S : Type*} [Semigroup S] (σ : S ≃* S)
    {χ : S → ℂ} (hσ : χ ∘ σ = χ) :
    σ '' (zeroIdeal χ \ primeLayer χ) ⊆ zeroIdeal χ \ primeLayer χ := by
  rintro _ ⟨x, hx, rfl⟩
  have hzero : ∀ y : S, χ (σ y) = 0 ↔ χ y = 0 := fun y ↦ by
    have hy := congrFun hσ y
    dsimp only [Function.comp_apply] at hy
    rw [hy]
  exact (mem_zeroIdeal_sdiff_primeLayer_map_iff_of_mulEquiv σ hzero x).mpr hx

end PrimeLayerInvariance

end Papers.arxiv_2210_09939
