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

public import Papers.arxiv_2210_09939.SemigroupCharacters

/-!
# Definitions and Solution Predicates for `arXiv:2210.09939v1`

Core operators, functional equation predicates, involution lemmas, solution branch predicates,
and finite witness carrier for Aserrar, Chahbi, and Elqorachi (*A variant of Wilson's functional
equation on semigroups*, `arXiv:2210.09939v1`, `youssef2.tex`):

- The `μ`-twisted involution `Papers.arxiv_2210_09939.wilsonStar` (`f^*`), even part
  `Papers.arxiv_2210_09939.wilsonEven` (`f^e`), odd part `Papers.arxiv_2210_09939.wilsonOdd`
  (`f^\circ`), Wilson shift `Papers.arxiv_2210_09939.wilsonShift` (`f_a`), and functional
  equation `Papers.arxiv_2210_09939.IsWilsonVariant`.
- Elementary properties of weights `μ` satisfying `μ (x * σ x) = 1`, `wilsonStar`, centrality,
  multiplicativity, and automorphism invariance of prime layers.
- The Theorem 3.3 branch predicates `Papers.arxiv_2210_09939.IsWilsonCaseTwo` and
  `Papers.arxiv_2210_09939.IsWilsonCaseThree`, together with left-nonvanishing of their solutions.
- The two-element zero-multiplication semigroup `Papers.arxiv_2210_09939.ZeroMulTwo` used in
  Remark 3.4.

## Main declarations

- **Core operators and functional equation**:
  `Papers.arxiv_2210_09939.wilsonStar`, `Papers.arxiv_2210_09939.wilsonStar_def`,
  `Papers.arxiv_2210_09939.wilsonStar_apply`, `Papers.arxiv_2210_09939.wilsonEven`,
  `Papers.arxiv_2210_09939.wilsonEven_def`, `Papers.arxiv_2210_09939.wilsonEven_apply`,
  `Papers.arxiv_2210_09939.wilsonOdd`, `Papers.arxiv_2210_09939.wilsonOdd_def`,
  `Papers.arxiv_2210_09939.wilsonOdd_apply`, `Papers.arxiv_2210_09939.wilsonShift`,
  `Papers.arxiv_2210_09939.wilsonShift_def`, `Papers.arxiv_2210_09939.wilsonShift_apply`,
  `Papers.arxiv_2210_09939.IsWilsonVariant`, `Papers.arxiv_2210_09939.isWilsonVariant_def`,
  `Papers.arxiv_2210_09939.isWilsonVariant_iff`,
  `Papers.arxiv_2210_09939.wilsonEven_add_wilsonOdd`,
  `Papers.arxiv_2210_09939.wilsonEven_sub_wilsonOdd`,
  `Papers.arxiv_2210_09939.wilsonStar_eq_two_mul_even_sub`,
  `Papers.arxiv_2210_09939.wilsonStar_zero`, `Papers.arxiv_2210_09939.wilsonEven_zero`,
  `Papers.arxiv_2210_09939.wilsonOdd_zero`,
  `Papers.arxiv_2210_09939.isWilsonVariant_zero_left`.
- **Weight `μ`, twisted involution, and prime-layer preservation**:
  `Papers.arxiv_2210_09939.mu_ne_zero`, `Papers.arxiv_2210_09939.mu_apply_aut`,
  `Papers.arxiv_2210_09939.mu_apply_aut_sq`, `Papers.arxiv_2210_09939.wilsonStar_wilsonStar`,
  `Papers.arxiv_2210_09939.wilsonStar_ne_zero`,
  `Papers.arxiv_2210_09939.isMultiplicative_wilsonStar`,
  `Papers.arxiv_2210_09939.isCentral_wilsonStar`,
  `Papers.arxiv_2210_09939.isCentral_wilsonStar_iff`,
  `Papers.arxiv_2210_09939.mem_primeLayer_iff_of_wilsonStar_eq`,
  `Papers.arxiv_2210_09939.mem_zeroIdeal_sdiff_primeLayer_iff_of_wilsonStar_eq`.
- **Solution branch predicates and Remark 3.4 carrier**:
  `Papers.arxiv_2210_09939.IsWilsonCaseTwo`, `Papers.arxiv_2210_09939.isWilsonCaseTwo_def`,
  `Papers.arxiv_2210_09939.isWilsonCaseTwo_iff`,
  `Papers.arxiv_2210_09939.IsWilsonCaseThree`,
  `Papers.arxiv_2210_09939.isWilsonCaseThree_def`,
  `Papers.arxiv_2210_09939.isWilsonCaseThree_iff`,
  `Papers.arxiv_2210_09939.isWilsonCaseTwo_ne_zero_left`,
  `Papers.arxiv_2210_09939.isWilsonCaseThree_ne_zero_left`,
  `Papers.arxiv_2210_09939.ZeroMulTwo`, `Papers.arxiv_2210_09939.ZeroMulTwo.mul_eq`.

## Source correspondence

- `youssef2.tex` (`arXiv:2210.09939v1`):
  - Section 2 (lines 114–128): `Papers.arxiv_2210_09939.wilsonStar`,
    `Papers.arxiv_2210_09939.wilsonEven`, `Papers.arxiv_2210_09939.wilsonOdd`,
    `Papers.arxiv_2210_09939.wilsonShift`, `Papers.arxiv_2210_09939.IsWilsonVariant`.
  - Section 3, Theorem 3.3 (`\label{Th}`, lines 236–253):
    `Papers.arxiv_2210_09939.IsWilsonCaseTwo`, `Papers.arxiv_2210_09939.IsWilsonCaseThree`,
    `Papers.arxiv_2210_09939.isWilsonCaseTwo_ne_zero_left`,
    `Papers.arxiv_2210_09939.isWilsonCaseThree_ne_zero_left`.
  - Section 3, Remark 3.4 (`\label{W0}`, lines 423–435): `Papers.arxiv_2210_09939.ZeroMulTwo`,
    `Papers.arxiv_2210_09939.ZeroMulTwo.mul_eq`.

## Formalization Notes

None for the definitions in this module.
-/

@[expose] public section

namespace Papers.arxiv_2210_09939

section Definitions

/-- The `μ`-twisted automorphism involution `f^* (x) = μ x * f (σ x)` of a function `f : S → ℂ`
with respect to a map `σ : S → S` and weight `μ : S → ℂ`. -/
def wilsonStar {S : Type*} (σ : S → S) (μ f : S → ℂ) (x : S) : ℂ :=
  μ x * f (σ x)

/-- Definitional equality for `Papers.arxiv_2210_09939.wilsonStar`. -/
theorem wilsonStar_def {S : Type*} (σ : S → S) (μ f : S → ℂ) :
    wilsonStar σ μ f = fun x ↦ μ x * f (σ x) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_09939.wilsonStar`. -/
@[simp, grind =]
theorem wilsonStar_apply {S : Type*} (σ : S → S) (μ f : S → ℂ) (x : S) :
    wilsonStar σ μ f x = μ x * f (σ x) :=
  rfl

/-- The `μ`-twisted even part `f^e (x) = (f x + wilsonStar σ μ f x) / 2` of `f : S → ℂ`. -/
noncomputable def wilsonEven {S : Type*} (σ : S → S) (μ f : S → ℂ) (x : S) : ℂ :=
  (f x + wilsonStar σ μ f x) / 2

/-- Definitional equality for `Papers.arxiv_2210_09939.wilsonEven`. -/
theorem wilsonEven_def {S : Type*} (σ : S → S) (μ f : S → ℂ) :
    wilsonEven σ μ f = fun x ↦ (f x + wilsonStar σ μ f x) / 2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_09939.wilsonEven`. -/
@[simp, grind =]
theorem wilsonEven_apply {S : Type*} (σ : S → S) (μ f : S → ℂ) (x : S) :
    wilsonEven σ μ f x = (f x + wilsonStar σ μ f x) / 2 :=
  rfl

/-- The `μ`-twisted odd part `f^\circ (x) = (f x - wilsonStar σ μ f x) / 2` of `f : S → ℂ`. -/
noncomputable def wilsonOdd {S : Type*} (σ : S → S) (μ f : S → ℂ) (x : S) : ℂ :=
  (f x - wilsonStar σ μ f x) / 2

/-- Definitional equality for `Papers.arxiv_2210_09939.wilsonOdd`. -/
theorem wilsonOdd_def {S : Type*} (σ : S → S) (μ f : S → ℂ) :
    wilsonOdd σ μ f = fun x ↦ (f x - wilsonStar σ μ f x) / 2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_09939.wilsonOdd`. -/
@[simp, grind =]
theorem wilsonOdd_apply {S : Type*} (σ : S → S) (μ f : S → ℂ) (x : S) :
    wilsonOdd σ μ f x = (f x - wilsonStar σ μ f x) / 2 :=
  rfl

/-- The Wilson shift `f_a (x) = f (a * x) - f a * g x` associated with `f, g : S → ℂ` and base
point `a : S` on a magma `S`. -/
def wilsonShift {S : Type*} [Mul S] (f g : S → ℂ) (a x : S) : ℂ :=
  f (a * x) - f a * g x

/-- Definitional equality for `Papers.arxiv_2210_09939.wilsonShift`. -/
theorem wilsonShift_def {S : Type*} [Mul S] (f g : S → ℂ) (a : S) :
    wilsonShift f g a = fun x ↦ f (a * x) - f a * g x :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_09939.wilsonShift`. -/
@[simp, grind =]
theorem wilsonShift_apply {S : Type*} [Mul S] (f g : S → ℂ) (a x : S) :
    wilsonShift f g a x = f (a * x) - f a * g x :=
  rfl

/-- A pair `(f, g)` of complex-valued functions on a magma `S` satisfies the **variant of Wilson's
functional equation** with respect to `σ : S → S` and `μ : S → ℂ` if
`f (x * y) + μ y * f (σ y * x) = 2 * f x * g y` for all `x, y : S`. -/
def IsWilsonVariant {S : Type*} [Mul S] (σ : S → S) (μ f g : S → ℂ) : Prop :=
  ∀ x y : S, f (x * y) + μ y * f (σ y * x) = 2 * f x * g y

/-- Definitional equality for `Papers.arxiv_2210_09939.IsWilsonVariant`. -/
theorem isWilsonVariant_def {S : Type*} [Mul S] (σ : S → S) (μ f g : S → ℂ) :
    IsWilsonVariant σ μ f g = ∀ x y : S, f (x * y) + μ y * f (σ y * x) = 2 * f x * g y :=
  rfl

/-- Characterization of `Papers.arxiv_2210_09939.IsWilsonVariant`. -/
@[simp, grind =]
theorem isWilsonVariant_iff {S : Type*} [Mul S] (σ : S → S) (μ f g : S → ℂ) :
    IsWilsonVariant σ μ f g ↔ ∀ x y : S, f (x * y) + μ y * f (σ y * x) = 2 * f x * g y :=
  Iff.rfl

/-- Splitting `f` into the sum of its `μ`-twisted even and odd parts. -/
theorem wilsonEven_add_wilsonOdd {S : Type*} (σ : S → S) (μ f : S → ℂ) (x : S) :
    wilsonEven σ μ f x + wilsonOdd σ μ f x = f x := by
  simp only [wilsonEven_apply, wilsonOdd_apply]
  ring

/-- Recovering `wilsonStar σ μ f` as the difference of the even and odd parts. -/
theorem wilsonEven_sub_wilsonOdd {S : Type*} (σ : S → S) (μ f : S → ℂ) (x : S) :
    wilsonEven σ μ f x - wilsonOdd σ μ f x = wilsonStar σ μ f x := by
  simp only [wilsonEven_apply, wilsonOdd_apply]
  ring

/-- Expressing `wilsonStar σ μ f` in terms of `wilsonEven σ μ f` and `f`. -/
theorem wilsonStar_eq_two_mul_even_sub {S : Type*} (σ : S → S) (μ f : S → ℂ) (x : S) :
    wilsonStar σ μ f x = 2 * wilsonEven σ μ f x - f x := by
  simp only [wilsonEven_apply]
  ring

/-- `wilsonStar` vanishes on the zero function. -/
theorem wilsonStar_zero {S : Type*} (σ : S → S) (μ : S → ℂ) :
    wilsonStar σ μ 0 = 0 := by
  ext x
  simp

/-- `wilsonEven` vanishes on the zero function. -/
theorem wilsonEven_zero {S : Type*} (σ : S → S) (μ : S → ℂ) :
    wilsonEven σ μ 0 = 0 := by
  ext x
  simp

/-- `wilsonOdd` vanishes on the zero function. -/
theorem wilsonOdd_zero {S : Type*} (σ : S → S) (μ : S → ℂ) :
    wilsonOdd σ μ 0 = 0 := by
  ext x
  simp

/-- The zero function together with any `g : S → ℂ` satisfies the variant of Wilson's functional
equation. -/
theorem isWilsonVariant_zero_left {S : Type*} [Mul S] (σ : S → S) (μ g : S → ℂ) :
    IsWilsonVariant σ μ 0 g := by
  intro _ _
  simp

end Definitions

section WeightAndInvolution

/-- Under `μ (x * σ x) = 1` for a multiplicative weight `μ : S →ₙ* ℂ`, `μ` never vanishes. -/
theorem mu_ne_zero {S : Type*} [Mul S] {σ : S → S} {μ : S →ₙ* ℂ}
    (hμ : ∀ x : S, μ (x * σ x) = 1) (x : S) : μ x ≠ 0 := by
  have hx := hμ x
  rw [map_mul] at hx
  exact left_ne_zero_of_mul_eq_one hx

/-- Under `μ (x * σ x) = 1` for a multiplicative weight `μ : S →ₙ* ℂ`, `μ (σ x) = (μ x)⁻¹`. -/
theorem mu_apply_aut {S : Type*} [Mul S] {σ : S → S} {μ : S →ₙ* ℂ}
    (hμ : ∀ x : S, μ (x * σ x) = 1) (x : S) : μ (σ x) = (μ x)⁻¹ := by
  have hx := hμ x
  rw [map_mul] at hx
  exact eq_inv_of_mul_eq_one_right hx

/-- Under `μ (x * σ x) = 1` for a multiplicative weight `μ : S →ₙ* ℂ`, `μ (σ (σ x)) = μ x`. -/
theorem mu_apply_aut_sq {S : Type*} [Mul S] {σ : S → S} {μ : S →ₙ* ℂ}
    (hμ : ∀ x : S, μ (x * σ x) = 1) (x : S) : μ (σ (σ x)) = μ x := by
  rw [mu_apply_aut hμ (σ x), mu_apply_aut hμ x, inv_inv]

/-- Iterating `wilsonStar` twice cancels the weight `μ` via `μ (x * σ x) = 1`, yielding
`f (σ (σ x))`. -/
theorem wilsonStar_wilsonStar {S : Type*} [Mul S] {σ : S → S} {μ : S →ₙ* ℂ}
    (hμ : ∀ x : S, μ (x * σ x) = 1) (f : S → ℂ) (x : S) :
    wilsonStar σ μ (wilsonStar σ μ f) x = f (σ (σ x)) := by
  simp only [wilsonStar_apply, mu_apply_aut hμ x]
  rw [← mul_assoc, mul_inv_cancel₀ (mu_ne_zero hμ x), one_mul]

/-- When `σ : S ≃* S` and `μ (x * σ x) = 1`, `wilsonStar σ μ χ ≠ 0` whenever `χ ≠ 0`. -/
theorem wilsonStar_ne_zero {S : Type*} [Mul S] {σ : S ≃* S} {μ : S →ₙ* ℂ}
    (hμ : ∀ x : S, μ (x * σ x) = 1) {χ : S → ℂ} (hχ_ne : χ ≠ 0) :
    wilsonStar σ μ χ ≠ 0 := by
  intro h0
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hχ_ne
  have hy' := congrFun h0 (σ.symm y)
  simp only [wilsonStar_apply, σ.apply_symm_apply, Pi.zero_apply] at hy'
  exact hy ((mul_eq_zero.mp hy').resolve_left (mu_ne_zero hμ _))

/-- The `μ`-twisted involution `wilsonStar σ μ χ` of a multiplicative function `χ` is again
multiplicative whenever `σ : S ≃* S` and `μ : S →ₙ* ℂ`. -/
theorem isMultiplicative_wilsonStar {S : Type*} [Mul S] (σ : S ≃* S) (μ : S →ₙ* ℂ)
    {χ : S → ℂ} (hχ : IsMultiplicative χ) : IsMultiplicative (wilsonStar σ μ χ) := by
  intro x y
  simp only [wilsonStar_apply, map_mul, hχ (σ x) (σ y)]
  ring

/-- If `f` is central, then `wilsonStar σ μ f` is central whenever `σ : S ≃* S` and
`μ : S →ₙ* ℂ`. -/
theorem isCentral_wilsonStar {S : Type*} [Mul S] (σ : S ≃* S) (μ : S →ₙ* ℂ)
    {f : S → ℂ} (hf : IsCentral f) : IsCentral (wilsonStar σ μ f) := by
  intro x y
  simp only [wilsonStar_apply, map_mul]
  rw [mul_comm (μ x) (μ y), hf (σ x) (σ y)]

/-- When `σ : S ≃* S` is an automorphism and `μ : S →ₙ* ℂ` satisfies `μ (x * σ x) = 1`,
`wilsonStar σ μ f` is central if and only if `f` is central. -/
theorem isCentral_wilsonStar_iff {S : Type*} [Mul S] {σ : S ≃* S} {μ : S →ₙ* ℂ}
    (hμ : ∀ x : S, μ (x * σ x) = 1) (f : S → ℂ) :
    IsCentral (wilsonStar σ μ f) ↔ IsCentral f := by
  refine ⟨fun hstar x y ↦ ?_, fun hf ↦ isCentral_wilsonStar σ μ hf⟩
  have hxy := hstar (σ.symm x) (σ.symm y)
  simp only [wilsonStar_apply, map_mul, σ.apply_symm_apply] at hxy
  rw [mul_comm (μ (σ.symm y)) (μ (σ.symm x))] at hxy
  have hne : μ (σ.symm x) * μ (σ.symm y) ≠ 0 :=
    mul_ne_zero (mu_ne_zero hμ _) (mu_ne_zero hμ _)
  exact mul_left_cancel₀ hne hxy

private theorem apply_aut_eq_zero_iff_of_wilsonStar_eq {S : Type*} [Mul S]
    {σ : S → S} {μ : S →ₙ* ℂ} (hμ : ∀ x : S, μ (x * σ x) = 1)
    {χ : S → ℂ} (hχ : wilsonStar σ μ χ = χ) (x : S) :
    χ (σ x) = 0 ↔ χ x = 0 := by
  have hx := congrFun hχ x
  rw [wilsonStar_apply] at hx
  rw [← hx, mul_eq_zero, or_iff_right (mu_ne_zero hμ x)]

/-- When `wilsonStar σ μ χ = χ` under an automorphism `σ : S ≃* S` and `μ (x * σ x) = 1`, `σ`
preserves membership in `primeLayer χ`. -/
theorem mem_primeLayer_iff_of_wilsonStar_eq {S : Type*} [Semigroup S]
    {σ : S ≃* S} {μ : S →ₙ* ℂ} (hμ : ∀ x : S, μ (x * σ x) = 1)
    {χ : S → ℂ} (hχ : wilsonStar σ μ χ = χ) (p : S) :
    σ p ∈ primeLayer χ ↔ p ∈ primeLayer χ :=
  mem_primeLayer_map_iff_of_mulEquiv σ (apply_aut_eq_zero_iff_of_wilsonStar_eq hμ hχ) p

/-- When `wilsonStar σ μ χ = χ` under an automorphism `σ : S ≃* S` and `μ (x * σ x) = 1`, `σ`
preserves membership in `zeroIdeal χ \ primeLayer χ`. -/
theorem mem_zeroIdeal_sdiff_primeLayer_iff_of_wilsonStar_eq {S : Type*} [Semigroup S]
    {σ : S ≃* S} {μ : S →ₙ* ℂ} (hμ : ∀ x : S, μ (x * σ x) = 1)
    {χ : S → ℂ} (hχ : wilsonStar σ μ χ = χ) (x : S) :
    σ x ∈ zeroIdeal χ \ primeLayer χ ↔ x ∈ zeroIdeal χ \ primeLayer χ :=
  mem_zeroIdeal_sdiff_primeLayer_map_iff_of_mulEquiv σ
    (apply_aut_eq_zero_iff_of_wilsonStar_eq hμ hχ) x

end WeightAndInvolution

section SolutionPredicates

/-- Case (2) solution predicate for the variant of Wilson's functional equation: `f` is a nontrivial
linear combination `α * χ + β * wilsonStar σ μ χ` and `g = (χ + wilsonStar σ μ χ) / 2` for a
nonzero multiplicative function `χ` with `wilsonStar σ μ χ ≠ χ`, and `χ (σ (σ x)) = χ x` when
`β ≠ 0`. -/
def IsWilsonCaseTwo {S : Type*} [Mul S] (σ : S → S) (μ f g : S → ℂ) : Prop :=
  ∃ (χ : S → ℂ) (α β : ℂ),
    IsMultiplicative χ ∧ χ ≠ 0 ∧ (α ≠ 0 ∨ β ≠ 0) ∧ wilsonStar σ μ χ ≠ χ ∧
    (β ≠ 0 → ∀ x : S, χ (σ (σ x)) = χ x) ∧
    (∀ x : S, f x = α * χ x + β * wilsonStar σ μ χ x) ∧
    (∀ x : S, g x = (χ x + wilsonStar σ μ χ x) / 2)

/-- Definitional equality for `Papers.arxiv_2210_09939.IsWilsonCaseTwo`. -/
theorem isWilsonCaseTwo_def {S : Type*} [Mul S] (σ : S → S) (μ f g : S → ℂ) :
    IsWilsonCaseTwo σ μ f g =
      ∃ (χ : S → ℂ) (α β : ℂ),
        IsMultiplicative χ ∧ χ ≠ 0 ∧ (α ≠ 0 ∨ β ≠ 0) ∧ wilsonStar σ μ χ ≠ χ ∧
        (β ≠ 0 → ∀ x : S, χ (σ (σ x)) = χ x) ∧
        (∀ x : S, f x = α * χ x + β * wilsonStar σ μ χ x) ∧
        (∀ x : S, g x = (χ x + wilsonStar σ μ χ x) / 2) :=
  rfl

/-- Characterization of `Papers.arxiv_2210_09939.IsWilsonCaseTwo`. -/
@[grind =]
theorem isWilsonCaseTwo_iff {S : Type*} [Mul S] (σ : S → S) (μ f g : S → ℂ) :
    IsWilsonCaseTwo σ μ f g ↔
      ∃ (χ : S → ℂ) (α β : ℂ),
        IsMultiplicative χ ∧ χ ≠ 0 ∧ (α ≠ 0 ∨ β ≠ 0) ∧ wilsonStar σ μ χ ≠ χ ∧
        (β ≠ 0 → ∀ x : S, χ (σ (σ x)) = χ x) ∧
        (∀ x : S, f x = α * χ x + β * wilsonStar σ μ χ x) ∧
        (∀ x : S, g x = (χ x + wilsonStar σ μ χ x) / 2) :=
  Iff.rfl

/-- Case (3) solution predicate for the variant of Wilson's functional equation: `g = χ` is a
nonzero `wilsonStar`-invariant multiplicative function, `f` equals `χ * (c + A)` on
`nonZeroSubsemigroup χ hχ`, `ρ` on `primeLayer χ`, and `0` on `zeroIdeal χ \ primeLayer χ`, with
`A ∘ σ = -A`, `μ p * ρ (σ p) = -ρ p`, at least one of `c, A, ρ` nonzero, the `χ`-scaling
conditions on `primeLayer χ`, and vanishing of `f` on
`(S \ zeroIdeal χ) * (zeroIdeal χ \ primeLayer χ)` and its opposite products. -/
def IsWilsonCaseThree {S : Type*} [Semigroup S] (σ : S → S) (μ f g : S → ℂ) : Prop :=
  ∃ (χ : S → ℂ) (hχ : IsMultiplicative χ) (c : ℂ) (A : nonZeroSubsemigroup χ hχ → ℂ)
    (ρ : primeLayer χ → ℂ),
    χ ≠ 0 ∧ IsMulAdditive A ∧ wilsonStar σ μ χ = χ ∧
    (∀ (u : S) (hu : u ∉ zeroIdeal χ) (hsu : σ u ∉ zeroIdeal χ), A ⟨σ u, hsu⟩ = -A ⟨u, hu⟩) ∧
    (c ≠ 0 ∨ A ≠ 0 ∨ ρ ≠ 0) ∧
    (∀ (p : S) (hp : p ∈ primeLayer χ) (hsp : σ p ∈ primeLayer χ),
      μ p * ρ ⟨σ p, hsp⟩ = -ρ ⟨p, hp⟩) ∧
    g = χ ∧
    (∀ x : S, f x = @dite _ (x ∉ zeroIdeal χ) (Classical.propDecidable _)
      (fun hx ↦ χ x * (c + A ⟨x, hx⟩))
      (fun _ ↦ @dite _ (x ∈ primeLayer χ) (Classical.propDecidable _)
        (fun hp ↦ ρ ⟨x, hp⟩) (fun _ ↦ 0))) ∧
    (∀ (p : S) (hp : p ∈ primeLayer χ) (u v : S) (hu : u ∉ zeroIdeal χ) (hv : v ∉ zeroIdeal χ),
      ρ ⟨u * p, mul_mem_primeLayer_left (hχ := hχ) hu hp⟩ = ρ ⟨p, hp⟩ * χ u ∧
      ρ ⟨p * v, mul_mem_primeLayer_right (hχ := hχ) hp hv⟩ = ρ ⟨p, hp⟩ * χ v ∧
      ρ ⟨u * p * v, mul_mem_primeLayer_both (hχ := hχ) hu hp hv⟩ = ρ ⟨p, hp⟩ * χ (u * v)) ∧
    (∀ x ∉ zeroIdeal χ, ∀ y ∈ zeroIdeal χ \ primeLayer χ, f (x * y) = 0 ∧ f (y * x) = 0)

/-- Definitional equality for `Papers.arxiv_2210_09939.IsWilsonCaseThree`. -/
theorem isWilsonCaseThree_def {S : Type*} [Semigroup S] (σ : S → S) (μ f g : S → ℂ) :
    IsWilsonCaseThree σ μ f g =
      ∃ (χ : S → ℂ) (hχ : IsMultiplicative χ) (c : ℂ) (A : nonZeroSubsemigroup χ hχ → ℂ)
        (ρ : primeLayer χ → ℂ),
        χ ≠ 0 ∧ IsMulAdditive A ∧ wilsonStar σ μ χ = χ ∧
        (∀ (u : S) (hu : u ∉ zeroIdeal χ) (hsu : σ u ∉ zeroIdeal χ),
          A ⟨σ u, hsu⟩ = -A ⟨u, hu⟩) ∧
        (c ≠ 0 ∨ A ≠ 0 ∨ ρ ≠ 0) ∧
        (∀ (p : S) (hp : p ∈ primeLayer χ) (hsp : σ p ∈ primeLayer χ),
          μ p * ρ ⟨σ p, hsp⟩ = -ρ ⟨p, hp⟩) ∧
        g = χ ∧
        (∀ x : S, f x = @dite _ (x ∉ zeroIdeal χ) (Classical.propDecidable _)
          (fun hx ↦ χ x * (c + A ⟨x, hx⟩))
          (fun _ ↦ @dite _ (x ∈ primeLayer χ) (Classical.propDecidable _)
            (fun hp ↦ ρ ⟨x, hp⟩) (fun _ ↦ 0))) ∧
        (∀ (p : S) (hp : p ∈ primeLayer χ) (u v : S) (hu : u ∉ zeroIdeal χ)
          (hv : v ∉ zeroIdeal χ),
          ρ ⟨u * p, mul_mem_primeLayer_left (hχ := hχ) hu hp⟩ = ρ ⟨p, hp⟩ * χ u ∧
          ρ ⟨p * v, mul_mem_primeLayer_right (hχ := hχ) hp hv⟩ = ρ ⟨p, hp⟩ * χ v ∧
          ρ ⟨u * p * v, mul_mem_primeLayer_both (hχ := hχ) hu hp hv⟩ = ρ ⟨p, hp⟩ * χ (u * v)) ∧
        (∀ x ∉ zeroIdeal χ, ∀ y ∈ zeroIdeal χ \ primeLayer χ, f (x * y) = 0 ∧ f (y * x) = 0) :=
  rfl

/-- Characterization of `Papers.arxiv_2210_09939.IsWilsonCaseThree`. -/
@[grind =]
theorem isWilsonCaseThree_iff {S : Type*} [Semigroup S] (σ : S → S) (μ f g : S → ℂ) :
    IsWilsonCaseThree σ μ f g ↔
      ∃ (χ : S → ℂ) (hχ : IsMultiplicative χ) (c : ℂ) (A : nonZeroSubsemigroup χ hχ → ℂ)
        (ρ : primeLayer χ → ℂ),
        χ ≠ 0 ∧ IsMulAdditive A ∧ wilsonStar σ μ χ = χ ∧
        (∀ (u : S) (hu : u ∉ zeroIdeal χ) (hsu : σ u ∉ zeroIdeal χ),
          A ⟨σ u, hsu⟩ = -A ⟨u, hu⟩) ∧
        (c ≠ 0 ∨ A ≠ 0 ∨ ρ ≠ 0) ∧
        (∀ (p : S) (hp : p ∈ primeLayer χ) (hsp : σ p ∈ primeLayer χ),
          μ p * ρ ⟨σ p, hsp⟩ = -ρ ⟨p, hp⟩) ∧
        g = χ ∧
        (∀ x : S, f x = @dite _ (x ∉ zeroIdeal χ) (Classical.propDecidable _)
          (fun hx ↦ χ x * (c + A ⟨x, hx⟩))
          (fun _ ↦ @dite _ (x ∈ primeLayer χ) (Classical.propDecidable _)
            (fun hp ↦ ρ ⟨x, hp⟩) (fun _ ↦ 0))) ∧
        (∀ (p : S) (hp : p ∈ primeLayer χ) (u v : S) (hu : u ∉ zeroIdeal χ)
          (hv : v ∉ zeroIdeal χ),
          ρ ⟨u * p, mul_mem_primeLayer_left (hχ := hχ) hu hp⟩ = ρ ⟨p, hp⟩ * χ u ∧
          ρ ⟨p * v, mul_mem_primeLayer_right (hχ := hχ) hp hv⟩ = ρ ⟨p, hp⟩ * χ v ∧
          ρ ⟨u * p * v, mul_mem_primeLayer_both (hχ := hχ) hu hp hv⟩ = ρ ⟨p, hp⟩ * χ (u * v)) ∧
        (∀ x ∉ zeroIdeal χ, ∀ y ∈ zeroIdeal χ \ primeLayer χ, f (x * y) = 0 ∧ f (y * x) = 0) :=
  Iff.rfl

/-- Every pair `(f, g)` satisfying `Papers.arxiv_2210_09939.IsWilsonCaseTwo` on a semigroup
with an automorphism `σ : S ≃* S` and multiplicative weight `μ : S →ₙ* ℂ` satisfying
`μ (x * σ x) = 1` has `f ≠ 0`. -/
theorem isWilsonCaseTwo_ne_zero_left {S : Type*} [Semigroup S] {σ : S ≃* S} {μ : S →ₙ* ℂ}
    (hμ : ∀ x : S, μ (x * σ x) = 1) {f g : S → ℂ} (h2 : IsWilsonCaseTwo σ μ f g) :
    f ≠ 0 := by
  intro hf0
  rcases (isWilsonCaseTwo_iff σ μ f g).mp h2 with
    ⟨χ, α, β, hχ, hχ_ne, hαβ, hstar_ne, _, hf, _⟩
  have hstar_mul : IsMultiplicative (wilsonStar σ μ χ) := isMultiplicative_wilsonStar σ μ hχ
  have hstar_ne0 : wilsonStar σ μ χ ≠ 0 := wilsonStar_ne_zero hμ hχ_ne
  have hrel : ∀ x : S, α * χ x + β * wilsonStar σ μ χ x = 0 := fun x ↦ by
    have hx := congrFun hf0 x
    simp only [Pi.zero_apply] at hx
    rw [← hf x, hx]
  obtain ⟨hα0, hβ0⟩ :=
    hχ.eq_zero_and_eq_zero_of_add_mul_eq_zero hstar_mul hχ_ne hstar_ne0 hstar_ne.symm hrel
  exact hαβ.elim (fun h ↦ h hα0) (fun h ↦ h hβ0)

/-- Every pair `(f, g)` satisfying `Papers.arxiv_2210_09939.IsWilsonCaseThree` on a semigroup
has `f ≠ 0`. -/
theorem isWilsonCaseThree_ne_zero_left {S : Type*} [Semigroup S] {σ : S → S} {μ f g : S → ℂ}
    (h3 : IsWilsonCaseThree σ μ f g) : f ≠ 0 := by
  classical
  intro hf0
  rcases (isWilsonCaseThree_iff σ μ f g).mp h3 with
    ⟨χ, hχ, c, A, ρ, hχ_ne, hA, _, _, hcAρ, _, _, hf, _, _⟩
  have hA_eq : ∀ u : nonZeroSubsemigroup χ hχ, A u = -c := fun u ↦ by
    have hu : u.1 ∉ zeroIdeal χ := u.2
    have hfu := hf u.1
    rw [hf0, Pi.zero_apply, dite_eq_left hu] at hfu
    have hχu : χ u.1 ≠ 0 := hu
    have hca : c + A u = 0 := (mul_eq_zero.mp hfu.symm).resolve_left hχu
    linear_combination hca
  obtain ⟨u₀⟩ := nonempty_nonZeroSubsemigroup_of_ne_zero hχ hχ_ne
  have hc0 : c = 0 := by
    have hadd := hA u₀ u₀
    rw [hA_eq (u₀ * u₀), hA_eq u₀] at hadd
    linear_combination hadd
  have hA0 : A = 0 := by
    ext u
    simp [hA_eq u, hc0]
  have hρ0 : ρ = 0 := by
    ext p
    have hpI : p.1 ∈ zeroIdeal χ := primeLayer_subset_zeroIdeal χ p.2
    have hfp := hf p.1
    rw [hf0, Pi.zero_apply, dite_eq_right (not_not.mpr hpI), dite_eq_left p.2] at hfp
    exact hfp.symm
  rcases hcAρ with h | h | h
  · exact h hc0
  · exact h hA0
  · exact h hρ0

end SolutionPredicates

section ZeroMulTwoSemigroup

/-- Two-element zero-multiplication semigroup `{0, 1}` with `x * y = 0` for all `x, y`. -/
inductive ZeroMulTwo : Type
  /-- Absorbing zero element. -/
  | zero : ZeroMulTwo
  /-- Non-product element outside `S * S`. -/
  | one : ZeroMulTwo
  deriving DecidableEq

/-- Semigroup instance on `Papers.arxiv_2210_09939.ZeroMulTwo` with constant multiplication
`x * y = .zero`. -/
instance : Semigroup ZeroMulTwo where
  mul _ _ := .zero
  mul_assoc _ _ _ := rfl

/-- Every product in `Papers.arxiv_2210_09939.ZeroMulTwo` evaluates to `.zero`. -/
@[simp, grind =]
theorem ZeroMulTwo.mul_eq (x y : ZeroMulTwo) : x * y = .zero :=
  rfl

end ZeroMulTwoSemigroup

end Papers.arxiv_2210_09939
