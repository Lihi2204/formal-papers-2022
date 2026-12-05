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

public import PaperLib.Analysis.FunctionalEquation.SemigroupCharacter

/-!
# Semigroup Addition Laws, Parity, and Automorphism Invariance (`arXiv:2210.06181v1`)

Core definitions, functional-equation predicates, involution parity decompositions, tensor
products of semigroup functions and characters, ideal-layer parity bridges, and foundational
automorphism/multiplicativity lemmas from Aserrar and Elqorachi (`arXiv:2210.06181v1`, Sections 1,
3, and 4).

## Main declarations

- **Automorphism pullback and parity decomposition**: `invPullback`, `invPullback_def`,
  `invPullback_apply`, `invPullback_invPullback_of_involutive`, `evenPart`, `oddPart`,
  `IsEvenUnder`, `IsOddUnder`, `evenPart_add_oddPart`, `evenPart_sub_oddPart`,
  `isEvenUnder_evenPart`, `isOddUnder_oddPart`, `evenPart_eq_self_iff_isEvenUnder`,
  `evenPart_eq_zero_iff_isOddUnder`, `oddPart_eq_zero_iff_isEvenUnder`,
  `oddPart_eq_self_iff_isOddUnder`, `charInvPullback`, `coe_charInvPullback`,
  `charInvPullback_apply`, `charInvPullback_charInvPullback_of_involutive`.
- **Ideal-layer subtype parity**: `IsEvenOnNonNull`, `IsOddOnNonNull`, `IsEvenOnPrimeLayer`,
  `IsOddOnPrimeLayer`, `isEvenUnder_idealLayerExt_iff`, `isOddUnder_idealLayerExt_iff`.
- **Tensor products**: `tensorProd`, `tensorProd_def`, `tensorProd_apply`, `continuous_tensorProd`,
  `charTensorProd`, `coe_charTensorProd`, `continuous_charTensorProd`.
- **Trigonometric functional equations with an automorphism**: `IsCosineSineInv`,
  `IsCosineSubInv`, `IsSineAddInv`, `IsCosineSineDiffInv`, `IsScaledCosineAddInv`,
  `IsScaledSineSubInv`, `IsSineSubInv`, `isSineAddInv_iff_isCosineSineInv_zero`,
  `isCosineSineDiffInv_iff_isCosineSineInv_mul_I`, `isCosineSubInv_iff_isCosineSineInv`,
  `isScaledCosineAddInv_iff_isCosineSineDiffInv`, `isScaledSineSubInv_iff_isSineSubInv`.
- **Automorphism invariance and proportional multiplicativity**: `automorphism_invariance_sets`,
  `exists_even_mulHom_of_apply_mul_inv`.

## Source correspondence

Corresponds to `Levi_Civita_with_involutive.tex`
(`arXiv:2210.06181v1`):

- Section 1: `IsCosineSineInv`, `IsCosineSubInv`, `IsSineAddInv`, `IsCosineSineDiffInv`,
  `IsScaledCosineAddInv`, `IsScaledSineSubInv`, `IsSineSubInv`, and specialization equivalences.
- Section 3: `invPullback`, `evenPart`, `oddPart`, `IsEvenUnder`, `IsOddUnder`, `tensorProd`,
  `charTensorProd`, `IsEvenOnNonNull`, `IsOddOnNonNull`, `IsEvenOnPrimeLayer`,
  `IsOddOnPrimeLayer`, and `\label{invar}` (`automorphism_invariance_sets`).
- Section 4: `exists_even_mulHom_of_apply_mul_inv`.

All declarations in this module live in `namespace Papers.arxiv_2210_06181`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_06181

open Semigroup MulHom

section PullbackAndParity

variable {S α : Type*} [Semigroup S]

/-- Pullback `f ∘ σ` of `f : S → α` along a semigroup automorphism `σ : S ≃* S`. -/
def invPullback (σ : S ≃* S) (f : S → α) : S → α := fun x ↦ f (σ x)
theorem invPullback_def (σ : S ≃* S) (f : S → α) : invPullback σ f = fun x ↦ f (σ x) := rfl
@[simp, grind =] theorem invPullback_apply (σ : S ≃* S) (f : S → α) (x : S) :
    invPullback σ f x = f (σ x) := rfl

/-- Applying `invPullback σ` twice returns `f` whenever `σ` is involutive. -/
theorem invPullback_invPullback_of_involutive {σ : S ≃* S} (hσ : Function.Involutive σ)
    (f : S → α) : invPullback σ (invPullback σ f) = f := by
  ext x; simp [hσ x]

@[simp] theorem invPullback_zero [Zero α] (σ : S ≃* S) : invPullback σ (0 : S → α) = 0 := rfl
@[simp] theorem invPullback_eq_zero_iff [Zero α] (σ : S ≃* S) {f : S → α} :
    invPullback σ f = 0 ↔ f = 0 :=
  ⟨fun h ↦ funext fun x ↦ by simpa using congrFun h (σ.symm x), fun h ↦ by simp [h]⟩
@[simp] theorem invPullback_add [Add α] (σ : S ≃* S) (f g : S → α) :
    invPullback σ (f + g) = invPullback σ f + invPullback σ g := rfl
@[simp] theorem invPullback_sub [Sub α] (σ : S ≃* S) (f g : S → α) :
    invPullback σ (f - g) = invPullback σ f - invPullback σ g := rfl
@[simp] theorem invPullback_neg [Neg α] (σ : S ≃* S) (f : S → α) :
    invPullback σ (-f) = -invPullback σ f := rfl
@[simp] theorem invPullback_smul {R : Type*} [SMul R α] (σ : S ≃* S) (c : R) (f : S → α) :
    invPullback σ (c • f) = c • invPullback σ f := rfl
@[simp] theorem invPullback_mul [Mul α] (σ : S ≃* S) (f g : S → α) :
    invPullback σ (f * g) = invPullback σ f * invPullback σ g := rfl

/-- The `σ`-even part `(f x + f (σ x)) / 2` of `f : S → ℂ`. -/
noncomputable def evenPart (σ : S ≃* S) (f : S → ℂ) : S → ℂ := fun x ↦ (f x + f (σ x)) / 2
theorem evenPart_def (σ : S ≃* S) (f : S → ℂ) :
    evenPart σ f = fun x ↦ (f x + f (σ x)) / 2 := rfl
@[simp, grind =] theorem evenPart_apply (σ : S ≃* S) (f : S → ℂ) (x : S) :
    evenPart σ f x = (f x + f (σ x)) / 2 := rfl

/-- The `σ`-odd part `(f x - f (σ x)) / 2` of `f : S → ℂ`. -/
noncomputable def oddPart (σ : S ≃* S) (f : S → ℂ) : S → ℂ := fun x ↦ (f x - f (σ x)) / 2
theorem oddPart_def (σ : S ≃* S) (f : S → ℂ) :
    oddPart σ f = fun x ↦ (f x - f (σ x)) / 2 := rfl
@[simp, grind =] theorem oddPart_apply (σ : S ≃* S) (f : S → ℂ) (x : S) :
    oddPart σ f x = (f x - f (σ x)) / 2 := rfl

/-- A function `f : S → α` is **even** under `σ : S ≃* S` if `invPullback σ f = f`. -/
def IsEvenUnder (σ : S ≃* S) (f : S → α) : Prop := invPullback σ f = f
theorem isEvenUnder_def (σ : S ≃* S) (f : S → α) : IsEvenUnder σ f = (invPullback σ f = f) := rfl
@[simp, grind =] theorem isEvenUnder_iff (σ : S ≃* S) (f : S → α) :
    IsEvenUnder σ f ↔ ∀ x, f (σ x) = f x := funext_iff

/-- A function `f : S → α` is **odd** under `σ : S ≃* S` if `invPullback σ f = -f`. -/
def IsOddUnder (σ : S ≃* S) (f : S → α) [Neg α] : Prop := invPullback σ f = -f
theorem isOddUnder_def (σ : S ≃* S) (f : S → α) [Neg α] :
    IsOddUnder σ f = (invPullback σ f = -f) := rfl
@[simp, grind =] theorem isOddUnder_iff (σ : S ≃* S) (f : S → α) [Neg α] :
    IsOddUnder σ f ↔ ∀ x, f (σ x) = -f x := funext_iff

/-- Evaluation identity for a `σ`-even function. -/
theorem IsEvenUnder.apply_eq {σ : S ≃* S} {f : S → α} (hf : IsEvenUnder σ f) (x : S) :
    f (σ x) = f x := (isEvenUnder_iff σ f).mp hf x

/-- Evaluation identity for a `σ`-odd function. -/
theorem IsOddUnder.apply_eq [Neg α] {σ : S ≃* S} {f : S → α} (hf : IsOddUnder σ f) (x : S) :
    f (σ x) = -f x := (isOddUnder_iff σ f).mp hf x

/-- The zero function is `σ`-even. -/
theorem isEvenUnder_zero [Zero α] (σ : S ≃* S) : IsEvenUnder σ (0 : S → α) := rfl

/-- Constant functions are `σ`-even. -/
theorem isEvenUnder_const (σ : S ≃* S) (c : α) : IsEvenUnder σ (fun _ ↦ c) := rfl

/-- Pointwise sum of `σ`-even functions is `σ`-even. -/
theorem IsEvenUnder.add [Add α] {σ : S ≃* S} {f g : S → α}
    (hf : IsEvenUnder σ f) (hg : IsEvenUnder σ g) : IsEvenUnder σ (f + g) := by
  simp only [IsEvenUnder, invPullback_add]; rw [hf, hg]

/-- Pointwise difference of `σ`-even functions is `σ`-even. -/
theorem IsEvenUnder.sub [Sub α] {σ : S ≃* S} {f g : S → α}
    (hf : IsEvenUnder σ f) (hg : IsEvenUnder σ g) : IsEvenUnder σ (f - g) := by
  simp only [IsEvenUnder, invPullback_sub]; rw [hf, hg]

/-- Pointwise negation of a `σ`-even function is `σ`-even. -/
theorem IsEvenUnder.neg [Neg α] {σ : S ≃* S} {f : S → α} (hf : IsEvenUnder σ f) :
    IsEvenUnder σ (-f) := by simp only [IsEvenUnder, invPullback_neg]; rw [hf]

/-- Scalar multiple of a `σ`-even function is `σ`-even. -/
theorem IsEvenUnder.smul {R : Type*} [SMul R α] {σ : S ≃* S} (c : R) {f : S → α}
    (hf : IsEvenUnder σ f) : IsEvenUnder σ (c • f) := by
  simp only [IsEvenUnder, invPullback_smul]; rw [hf]

/-- Pointwise product of `σ`-even functions is `σ`-even. -/
theorem IsEvenUnder.mul [Mul α] {σ : S ≃* S} {f g : S → α}
    (hf : IsEvenUnder σ f) (hg : IsEvenUnder σ g) : IsEvenUnder σ (f * g) := by
  simp only [IsEvenUnder, invPullback_mul]; rw [hf, hg]

/-- Pointwise sum of `σ`-odd functions is `σ`-odd. -/
theorem IsOddUnder.add [AddCommGroup α] {σ : S ≃* S} {f g : S → α}
    (hf : IsOddUnder σ f) (hg : IsOddUnder σ g) : IsOddUnder σ (f + g) := by
  rw [isOddUnder_iff] at hf hg ⊢; intro x; simp only [Pi.add_apply, hf x, hg x, neg_add]

/-- Pointwise difference of `σ`-odd functions is `σ`-odd. -/
theorem IsOddUnder.sub [AddCommGroup α] {σ : S ≃* S} {f g : S → α}
    (hf : IsOddUnder σ f) (hg : IsOddUnder σ g) : IsOddUnder σ (f - g) := by
  rw [isOddUnder_iff] at hf hg ⊢; intro x; simp only [Pi.sub_apply, hf x, hg x]; abel

/-- Pointwise negation of a `σ`-odd function is `σ`-odd. -/
theorem IsOddUnder.neg [InvolutiveNeg α] {σ : S ≃* S} {f : S → α} (hf : IsOddUnder σ f) :
    IsOddUnder σ (-f) := by rw [isOddUnder_iff] at hf ⊢; intro x; simp only [Pi.neg_apply, hf x]

/-- Scalar multiple of a `σ`-odd complex-valued function is `σ`-odd. -/
theorem IsOddUnder.smul {σ : S ≃* S} (c : ℂ) {f : S → ℂ} (hf : IsOddUnder σ f) :
    IsOddUnder σ (c • f) := by
  rw [isOddUnder_iff] at hf ⊢; intro x; simp only [Pi.smul_apply, smul_eq_mul, hf x, mul_neg]

/-- Product of two `σ`-odd complex-valued functions is `σ`-even. -/
theorem IsOddUnder.mul_isOddUnder {σ : S ≃* S} {f g : S → ℂ}
    (hf : IsOddUnder σ f) (hg : IsOddUnder σ g) : IsEvenUnder σ (f * g) := by
  rw [isOddUnder_iff] at hf hg; rw [isEvenUnder_iff]
  intro x; simp only [Pi.mul_apply, hf x, hg x, neg_mul_neg]

/-- A function that is both `σ`-even and `σ`-odd into `ℂ` vanishes identically. -/
theorem IsEvenUnder.eq_zero_of_isOddUnder {σ : S ≃* S} {f : S → ℂ}
    (he : IsEvenUnder σ f) (ho : IsOddUnder σ f) : f = 0 := by
  ext x; have h1 := he.apply_eq x; have h2 := ho.apply_eq x
  rw [Pi.zero_apply]; linear_combination (h2 - h1) / 2

/-- Sum decomposition `evenPart σ f x + oddPart σ f x = f x`. -/
theorem evenPart_add_oddPart (σ : S ≃* S) (f : S → ℂ) (x : S) :
    evenPart σ f x + oddPart σ f x = f x := by
  simp only [evenPart_apply, oddPart_apply]; ring

/-- Function-level decomposition `evenPart σ f + oddPart σ f = f`. -/
theorem evenPart_add_oddPart_eq (σ : S ≃* S) (f : S → ℂ) :
    evenPart σ f + oddPart σ f = f := funext fun x ↦ evenPart_add_oddPart σ f x

/-- Pullback decomposition `evenPart σ f x - oddPart σ f x = f (σ x)`. -/
theorem evenPart_sub_oddPart (σ : S ≃* S) (f : S → ℂ) (x : S) :
    evenPart σ f x - oddPart σ f x = f (σ x) := by
  simp only [evenPart_apply, oddPart_apply]; ring

/-- Function-level pullback decomposition `evenPart σ f - oddPart σ f = invPullback σ f`. -/
theorem evenPart_sub_oddPart_eq (σ : S ≃* S) (f : S → ℂ) :
    evenPart σ f - oddPart σ f = invPullback σ f := funext fun x ↦ evenPart_sub_oddPart σ f x

/-- When `σ` is involutive, `evenPart σ f` is `σ`-even. -/
theorem isEvenUnder_evenPart {σ : S ≃* S} (hσ : Function.Involutive σ) (f : S → ℂ) :
    IsEvenUnder σ (evenPart σ f) := by
  rw [isEvenUnder_iff]; intro x; simp only [evenPart_apply, hσ x, add_comm]

/-- When `σ` is involutive, `oddPart σ f` is `σ`-odd. -/
theorem isOddUnder_oddPart {σ : S ≃* S} (hσ : Function.Involutive σ) (f : S → ℂ) :
    IsOddUnder σ (oddPart σ f) := by
  rw [isOddUnder_iff]; intro x; simp only [oddPart_apply, hσ x]; ring

/-- A function equals its `σ`-even part if and only if it is `σ`-even. -/
theorem evenPart_eq_self_iff_isEvenUnder {σ : S ≃* S} {f : S → ℂ} :
    evenPart σ f = f ↔ IsEvenUnder σ f := by
  rw [funext_iff, isEvenUnder_iff]; refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h x; simp only [evenPart_apply] at hx; linear_combination 2 * hx
  · simp only [evenPart_apply, h x]; ring

/-- A function has zero `σ`-even part if and only if it is `σ`-odd. -/
theorem evenPart_eq_zero_iff_isOddUnder {σ : S ≃* S} {f : S → ℂ} :
    evenPart σ f = 0 ↔ IsOddUnder σ f := by
  rw [funext_iff, isOddUnder_iff]; refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h x; simp only [evenPart_apply, Pi.zero_apply] at hx; linear_combination 2 * hx
  · simp only [evenPart_apply, Pi.zero_apply, h x]; ring

/-- A function has zero `σ`-odd part if and only if it is `σ`-even. -/
theorem oddPart_eq_zero_iff_isEvenUnder {σ : S ≃* S} {f : S → ℂ} :
    oddPart σ f = 0 ↔ IsEvenUnder σ f := by
  rw [funext_iff, isEvenUnder_iff]; refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h x; simp only [oddPart_apply, Pi.zero_apply] at hx; linear_combination -2 * hx
  · simp only [oddPart_apply, Pi.zero_apply, h x]; ring

/-- A function equals its `σ`-odd part if and only if it is `σ`-odd. -/
theorem oddPart_eq_self_iff_isOddUnder {σ : S ≃* S} {f : S → ℂ} :
    oddPart σ f = f ↔ IsOddUnder σ f := by
  rw [funext_iff, isOddUnder_iff]; refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h x; simp only [oddPart_apply] at hx; linear_combination -2 * hx
  · simp only [oddPart_apply, h x]; ring

end PullbackAndParity

section TensorProd

/-- Pointwise tensor product `(f ⊗ g)(x, y) = f x * g y` on a product type `S × T`. -/
def tensorProd {S T α : Type*} [Mul α] (f : S → α) (g : T → α) : S × T → α :=
  fun p ↦ f p.1 * g p.2
theorem tensorProd_def {S T α : Type*} [Mul α] (f : S → α) (g : T → α) :
    tensorProd f g = fun p ↦ f p.1 * g p.2 := rfl
@[simp, grind =] theorem tensorProd_apply {S T α : Type*} [Mul α] (f : S → α) (g : T → α)
    (p : S × T) : tensorProd f g p = f p.1 * g p.2 := rfl

/-- Continuity of `Semigroup.tensorProd f g` from continuity of `f` and `g`. -/
theorem continuous_tensorProd {S T α : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace α] [Mul α] [ContinuousMul α] {f : S → α} {g : T → α}
    (hf : Continuous f) (hg : Continuous g) : Continuous (tensorProd f g) :=
  (hf.comp continuous_fst).mul (hg.comp continuous_snd)

end TensorProd

section FunctionalEquations

variable {S : Type*} [Semigroup S]

/-- The **Cosine-Sine functional equation** with automorphism `σ`:
`f (x * σ y) = f x * g y + f y * g x + h x * h y` for all `x, y : S`. -/
def IsCosineSineInv (σ : S ≃* S) (f g h : S → ℂ) : Prop :=
  ∀ x y : S, f (x * σ y) = f x * g y + f y * g x + h x * h y
theorem isCosineSineInv_def (σ : S ≃* S) (f g h : S → ℂ) :
    IsCosineSineInv σ f g h = ∀ x y : S, f (x * σ y) = f x * g y + f y * g x + h x * h y := rfl
@[simp, grind =] theorem isCosineSineInv_iff (σ : S ≃* S) (f g h : S → ℂ) :
    IsCosineSineInv σ f g h ↔ ∀ x y : S, f (x * σ y) = f x * g y + f y * g x + h x * h y :=
  Iff.rfl

/-- The **cosine subtraction formula** with automorphism `σ`:
`g (x * σ y) = g x * g y + f x * f y` for all `x, y : S`. -/
def IsCosineSubInv (σ : S ≃* S) (f g : S → ℂ) : Prop :=
  ∀ x y : S, g (x * σ y) = g x * g y + f x * f y
theorem isCosineSubInv_def (σ : S ≃* S) (f g : S → ℂ) :
    IsCosineSubInv σ f g = ∀ x y : S, g (x * σ y) = g x * g y + f x * f y := rfl
@[simp, grind =] theorem isCosineSubInv_iff (σ : S ≃* S) (f g : S → ℂ) :
    IsCosineSubInv σ f g ↔ ∀ x y : S, g (x * σ y) = g x * g y + f x * f y := Iff.rfl

/-- The **sine addition formula** with automorphism `σ`:
`f (x * σ y) = f x * g y + f y * g x` for all `x, y : S`. -/
def IsSineAddInv (σ : S ≃* S) (f g : S → ℂ) : Prop :=
  ∀ x y : S, f (x * σ y) = f x * g y + f y * g x
theorem isSineAddInv_def (σ : S ≃* S) (f g : S → ℂ) :
    IsSineAddInv σ f g = ∀ x y : S, f (x * σ y) = f x * g y + f y * g x := rfl
@[simp, grind =] theorem isSineAddInv_iff (σ : S ≃* S) (f g : S → ℂ) :
    IsSineAddInv σ f g ↔ ∀ x y : S, f (x * σ y) = f x * g y + f y * g x := Iff.rfl

/-- The **cosine-sine difference equation** with automorphism `σ`:
`f (x * σ y) = f x * g y + f y * g x - g x * g y` for all `x, y : S`. -/
def IsCosineSineDiffInv (σ : S ≃* S) (f g : S → ℂ) : Prop :=
  ∀ x y : S, f (x * σ y) = f x * g y + f y * g x - g x * g y
theorem isCosineSineDiffInv_def (σ : S ≃* S) (f g : S → ℂ) :
    IsCosineSineDiffInv σ f g = ∀ x y : S, f (x * σ y) = f x * g y + f y * g x - g x * g y := rfl
@[simp, grind =] theorem isCosineSineDiffInv_iff (σ : S ≃* S) (f g : S → ℂ) :
    IsCosineSineDiffInv σ f g ↔ ∀ x y : S, f (x * σ y) = f x * g y + f y * g x - g x * g y :=
  Iff.rfl

/-- The **scaled cosine-addition equation** with parameter `α : ℂ` and automorphism `σ`:
`f (x * σ y) = f x * g y + f y * g x + α * g (x * σ y)` for all `x, y : S`. -/
def IsScaledCosineAddInv (σ : S ≃* S) (α : ℂ) (f g : S → ℂ) : Prop :=
  ∀ x y : S, f (x * σ y) = f x * g y + f y * g x + α * g (x * σ y)
theorem isScaledCosineAddInv_def (σ : S ≃* S) (α : ℂ) (f g : S → ℂ) :
    IsScaledCosineAddInv σ α f g =
      ∀ x y : S, f (x * σ y) = f x * g y + f y * g x + α * g (x * σ y) := rfl
@[simp, grind =] theorem isScaledCosineAddInv_iff (σ : S ≃* S) (α : ℂ) (f g : S → ℂ) :
    IsScaledCosineAddInv σ α f g ↔
      ∀ x y : S, f (x * σ y) = f x * g y + f y * g x + α * g (x * σ y) := Iff.rfl

/-- The **scaled sine-subtraction equation** with parameter `α : ℂ` and automorphism `σ`:
`f (x * σ y) = f x * g y - f y * g x + α * g (x * σ y)` for all `x, y : S`. -/
def IsScaledSineSubInv (σ : S ≃* S) (α : ℂ) (f g : S → ℂ) : Prop :=
  ∀ x y : S, f (x * σ y) = f x * g y - f y * g x + α * g (x * σ y)
theorem isScaledSineSubInv_def (σ : S ≃* S) (α : ℂ) (f g : S → ℂ) :
    IsScaledSineSubInv σ α f g =
      ∀ x y : S, f (x * σ y) = f x * g y - f y * g x + α * g (x * σ y) := rfl
@[simp, grind =] theorem isScaledSineSubInv_iff (σ : S ≃* S) (α : ℂ) (f g : S → ℂ) :
    IsScaledSineSubInv σ α f g ↔
      ∀ x y : S, f (x * σ y) = f x * g y - f y * g x + α * g (x * σ y) := Iff.rfl

/-- The **sine subtraction formula** with automorphism `σ`:
`F (x * σ y) = F x * g y - F y * g x` for all `x, y : S`. -/
def IsSineSubInv (σ : S ≃* S) (F g : S → ℂ) : Prop :=
  ∀ x y : S, F (x * σ y) = F x * g y - F y * g x
theorem isSineSubInv_def (σ : S ≃* S) (F g : S → ℂ) :
    IsSineSubInv σ F g = ∀ x y : S, F (x * σ y) = F x * g y - F y * g x := rfl
@[simp, grind =] theorem isSineSubInv_iff (σ : S ≃* S) (F g : S → ℂ) :
    IsSineSubInv σ F g ↔ ∀ x y : S, F (x * σ y) = F x * g y - F y * g x := Iff.rfl

/-- `IsSineAddInv σ f g` is the `h = 0` specialization of `IsCosineSineInv σ f g h`. -/
theorem isSineAddInv_iff_isCosineSineInv_zero {σ : S ≃* S} {f g : S → ℂ} :
    IsSineAddInv σ f g ↔ IsCosineSineInv σ f g 0 := by
  simp [IsSineAddInv, IsCosineSineInv]

/-- `IsCosineSineDiffInv σ f g` is the `h = Complex.I • g` specialization of
`IsCosineSineInv σ f g h`. -/
theorem isCosineSineDiffInv_iff_isCosineSineInv_mul_I {σ : S ≃* S} {f g : S → ℂ} :
    IsCosineSineDiffInv σ f g ↔ IsCosineSineInv σ f g (Complex.I • g) := by
  simp only [isCosineSineDiffInv_iff, isCosineSineInv_iff, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [h x y]; calc
      f x * g y + f y * g x - g x * g y
          = f x * g y + f y * g x + Complex.I ^ 2 * (g x * g y) := by rw [Complex.I_sq]; ring
      _ = f x * g y + f y * g x + Complex.I * g x * (Complex.I * g y) := by ring
  · calc
      f (x * σ y) = f x * g y + f y * g x + Complex.I ^ 2 * (g x * g y) := by rw [h x y]; ring
      _ = f x * g y + f y * g x - g x * g y := by rw [Complex.I_sq]; ring

/-- `IsCosineSubInv σ f g` is the `(g, (1 / 2 : ℂ) • g, f)` specialization of
`IsCosineSineInv σ f₁ g₁ h₁`. -/
theorem isCosineSubInv_iff_isCosineSineInv {σ : S ≃* S} {f g : S → ℂ} :
    IsCosineSubInv σ f g ↔ IsCosineSineInv σ g ((1 / 2 : ℂ) • g) f := by
  simp only [isCosineSubInv_iff, isCosineSineInv_iff, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [h x y]; ring
  · rw [h x y]; ring

/-- For `α ≠ 0`, `IsScaledCosineAddInv σ α f g` is equivalent to `IsCosineSineDiffInv` for
`(-2⁻¹ : ℂ) • (α⁻¹ • f - g)` and `g`. -/
theorem isScaledCosineAddInv_iff_isCosineSineDiffInv {σ : S ≃* S} {α : ℂ} (hα : α ≠ 0)
    {f g : S → ℂ} :
    IsScaledCosineAddInv σ α f g ↔ IsCosineSineDiffInv σ ((-2⁻¹ : ℂ) • (α⁻¹ • f - g)) g := by
  simp only [isScaledCosineAddInv_iff, isCosineSineDiffInv_iff, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  constructor <;> intro h x y <;> have hxy := h x y
  · rw [hxy]; field_simp; ring
  · have hscaled : -2 * α * ((-2⁻¹ : ℂ) * (α⁻¹ * f (x * σ y) - g (x * σ y))) =
        -2 * α * (((-2⁻¹ : ℂ) * (α⁻¹ * f x - g x)) * g y +
          ((-2⁻¹ : ℂ) * (α⁻¹ * f y - g y)) * g x - g x * g y) := congrArg (-2 * α * ·) hxy
    field_simp at hscaled; linear_combination hscaled

/-- For `α ≠ 0`, `IsScaledSineSubInv σ α f g` is equivalent to `IsSineSubInv σ (α⁻¹ • f - g) g`. -/
theorem isScaledSineSubInv_iff_isSineSubInv {σ : S ≃* S} {α : ℂ} (hα : α ≠ 0)
    {f g : S → ℂ} :
    IsScaledSineSubInv σ α f g ↔ IsSineSubInv σ (α⁻¹ • f - g) g := by
  simp only [isScaledSineSubInv_iff, isSineSubInv_iff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> intro h x y <;> have hxy := h x y
  · rw [hxy]; field_simp; ring
  · have hscaled : α * (α⁻¹ * f (x * σ y) - g (x * σ y)) =
        α * ((α⁻¹ * f x - g x) * g y - (α⁻¹ * f y - g y) * g x) := congrArg (α * ·) hxy
    field_simp at hscaled; linear_combination hscaled

end FunctionalEquations

section AutomorphismLemmas

variable {S : Type*} [Semigroup S]

/-- Any semigroup automorphism `σ` preserving a complex-valued character `χ` stabilizes
`χ.nullIdeal`, `Set.univ \ χ.nullIdeal`, `χ.nullIdeal \ sqSet χ.nullIdeal`, `χ.primeLayer`,
and `χ.nullIdeal \ χ.primeLayer`. -/
theorem automorphism_invariance_sets (σ : S ≃* S) (χ : S →ₙ* ℂ)
    (hχ : IsEvenUnder σ (χ : S → ℂ)) :
    σ '' χ.nullIdeal = χ.nullIdeal ∧
      σ '' (Set.univ \ χ.nullIdeal) = Set.univ \ χ.nullIdeal ∧
      σ '' (χ.nullIdeal \ sqSet χ.nullIdeal) = χ.nullIdeal \ sqSet χ.nullIdeal ∧
      σ '' χ.primeLayer = χ.primeLayer ∧
      σ '' (χ.nullIdeal \ χ.primeLayer) = χ.nullIdeal \ χ.primeLayer := by
  have hcomp : χ.comp σ.toMulHom = χ := MulHom.ext ((isEvenUnder_iff σ χ).mp hχ)
  exact ⟨χ.image_nullIdeal hcomp, χ.image_compl_nullIdeal hcomp,
    χ.image_nullIdeal_diff_sqSet hcomp, χ.image_primeLayer hcomp,
    χ.image_nullIdeal_diff_primeLayer hcomp⟩

/-- If `σ` is an involutive semigroup automorphism and `f : S → ℂ` is nonzero and satisfies
`f (x * σ y) = β * f x * f y` for all `x, y : S` with `β ≠ 0`, then `β * f` defines a nonzero
`σ`-even multiplicative character `χ : S →ₙ* ℂ`. -/
theorem exists_even_mulHom_of_apply_mul_inv {σ : S ≃* S} (hσ : Function.Involutive σ)
    {f : S → ℂ} (hf : f ≠ 0) {β : ℂ} (hβ : β ≠ 0)
    (hM : ∀ x y : S, f (x * σ y) = β * f x * f y) :
    ∃ χ : S →ₙ* ℂ, (χ : S → ℂ) ≠ 0 ∧ (∀ x, β * f x = χ x) ∧ IsEvenUnder σ (χ : S → ℂ) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, f x₀ ≠ 0 := by by_contra! hcon; exact hf (funext hcon)
  have hβfx₀ : β * f x₀ ≠ 0 := mul_ne_zero hβ hx₀
  have hmul : ∀ y z : S, f (y * z) = β * f y * f z := by
    intro y z
    have hassoc : f ((x₀ * σ y) * σ z) = f (x₀ * σ (y * z)) := by rw [mul_assoc, map_mul]
    rw [hM (x₀ * σ y) z, hM x₀ y, hM x₀ (y * z)] at hassoc
    have hbal : (β * f x₀) * (β * f y * f z) = (β * f x₀) * f (y * z) := by
      linear_combination hassoc
    exact (mul_left_cancel₀ hβfx₀ hbal).symm
  let χ : S →ₙ* ℂ := { toFun := fun x ↦ β * f x, map_mul' := fun y z ↦ by rw [hmul y z]; ring }
  refine ⟨χ, fun h0 ↦ hβfx₀ (congrFun h0 x₀), fun _ ↦ rfl, ?_⟩
  rw [isEvenUnder_iff]; intro z
  have hinv : f (x₀ * z) = β * f x₀ * f (σ z) := by simpa only [hσ z] using hM x₀ (σ z)
  rw [hmul x₀ z] at hinv
  have hfz : f (σ z) = f z := (mul_left_cancel₀ hβfx₀ hinv).symm
  change β * f (σ z) = β * f z; rw [hfz]

end AutomorphismLemmas

section InvPullback

variable {S R : Type*} [Semigroup S] [Mul R]

/-- Pullback of a semigroup homomorphism `χ : S →ₙ* R` along an automorphism `σ : S ≃* S`. -/
def charInvPullback (σ : S ≃* S) (χ : S →ₙ* R) : S →ₙ* R := χ.comp σ.toMulHom
theorem charInvPullback_def (σ : S ≃* S) (χ : S →ₙ* R) :
    charInvPullback σ χ = χ.comp σ.toMulHom := rfl
@[simp] theorem coe_charInvPullback (σ : S ≃* S) (χ : S →ₙ* R) :
    (charInvPullback σ χ : S → R) = invPullback σ χ := rfl
@[simp] theorem charInvPullback_apply (σ : S ≃* S) (χ : S →ₙ* R) (x : S) :
    charInvPullback σ χ x = χ (σ x) := rfl

/-- Applying `charInvPullback σ` twice returns `χ` when `σ` is involutive. -/
theorem charInvPullback_charInvPullback_of_involutive {σ : S ≃* S} (hσ : Function.Involutive σ)
    (χ : S →ₙ* R) : charInvPullback σ (charInvPullback σ χ) = χ := by ext x; simp [hσ x]

/-- Pullback along an automorphism preserves nonvanishing of a character. -/
theorem charInvPullback_ne_zero_iff [Zero R] (σ : S ≃* S) (χ : S →ₙ* R) :
    (charInvPullback σ χ : S → R) ≠ 0 ↔ (χ : S → R) ≠ 0 := by
  refine ⟨fun h h0 ↦ h (funext fun x ↦ by simp [congrFun h0 (σ x)]), fun h h0 ↦ ?_⟩
  exact h (funext fun x ↦ by
    simpa only [coe_charInvPullback, invPullback_apply, MulEquiv.apply_symm_apply,
      Pi.zero_apply] using congrFun h0 (σ.symm x))

/-- `charInvPullback σ χ = χ` if and only if `(χ : S → R)` is `σ`-even. -/
theorem charInvPullback_eq_self_iff_isEvenUnder (σ : S ≃* S) (χ : S →ₙ* R) :
    charInvPullback σ χ = χ ↔ IsEvenUnder σ (χ : S → R) :=
  ⟨fun h ↦ (isEvenUnder_iff σ χ).mpr (DFunLike.congr_fun h),
    fun h ↦ MulHom.ext ((isEvenUnder_iff σ χ).mp h)⟩

/-- `χ.comp σ.toMulHom = χ` if and only if `(χ : S → R)` is `σ`-even. -/
theorem comp_toMulHom_eq_iff_isEvenUnder (σ : S ≃* S) (χ : S →ₙ* R) :
    χ.comp σ.toMulHom = χ ↔ IsEvenUnder σ (χ : S → R) :=
  charInvPullback_eq_self_iff_isEvenUnder σ χ

end InvPullback

section SubtypeParity

variable {S R : Type*} [Semigroup S]

/-- `A : ↥χ.nonNullSubsemigroup → R` is **even** under a `χ`-preserving automorphism `σ` if
`A (χ.nonNullEquiv σ hχ u) = A u` for all `u`. -/
def IsEvenOnNonNull [MulZeroClass R] [NoZeroDivisors R] (χ : S →ₙ* R) (σ : S ≃* S)
    (hχ : χ.comp σ.toMulHom = χ) (A : ↥χ.nonNullSubsemigroup → R) : Prop :=
  ∀ u, A (χ.nonNullEquiv σ hχ u) = A u
theorem isEvenOnNonNull_def [MulZeroClass R] [NoZeroDivisors R] (χ : S →ₙ* R) (σ : S ≃* S)
    (hχ : χ.comp σ.toMulHom = χ) (A : ↥χ.nonNullSubsemigroup → R) :
    IsEvenOnNonNull χ σ hχ A = ∀ u, A (χ.nonNullEquiv σ hχ u) = A u := rfl
@[simp, grind =] theorem isEvenOnNonNull_iff [MulZeroClass R] [NoZeroDivisors R] (χ : S →ₙ* R)
    (σ : S ≃* S) (hχ : χ.comp σ.toMulHom = χ) (A : ↥χ.nonNullSubsemigroup → R) :
    IsEvenOnNonNull χ σ hχ A ↔ ∀ u, A (χ.nonNullEquiv σ hχ u) = A u := Iff.rfl

/-- `A : ↥χ.nonNullSubsemigroup → R` is **odd** under a `χ`-preserving automorphism `σ` if
`A (χ.nonNullEquiv σ hχ u) = -A u` for all `u`. -/
def IsOddOnNonNull [MulZeroClass R] [NoZeroDivisors R] [Neg R] (χ : S →ₙ* R) (σ : S ≃* S)
    (hχ : χ.comp σ.toMulHom = χ) (A : ↥χ.nonNullSubsemigroup → R) : Prop :=
  ∀ u, A (χ.nonNullEquiv σ hχ u) = -A u
theorem isOddOnNonNull_def [MulZeroClass R] [NoZeroDivisors R] [Neg R] (χ : S →ₙ* R) (σ : S ≃* S)
    (hχ : χ.comp σ.toMulHom = χ) (A : ↥χ.nonNullSubsemigroup → R) :
    IsOddOnNonNull χ σ hχ A = ∀ u, A (χ.nonNullEquiv σ hχ u) = -A u := rfl
@[simp, grind =] theorem isOddOnNonNull_iff [MulZeroClass R] [NoZeroDivisors R] [Neg R]
    (χ : S →ₙ* R) (σ : S ≃* S) (hχ : χ.comp σ.toMulHom = χ) (A : ↥χ.nonNullSubsemigroup → R) :
    IsOddOnNonNull χ σ hχ A ↔ ∀ u, A (χ.nonNullEquiv σ hχ u) = -A u := Iff.rfl

/-- `ρ : ↥χ.primeLayer → R` is **even** under a `χ`-preserving automorphism `σ` if
`ρ (χ.primeLayerEquiv σ hχ p) = ρ p` for all `p`. -/
def IsEvenOnPrimeLayer [Mul R] [Zero R] (χ : S →ₙ* R) (σ : S ≃* S)
    (hχ : χ.comp σ.toMulHom = χ) (ρ : ↥χ.primeLayer → R) : Prop :=
  ∀ p, ρ (χ.primeLayerEquiv σ hχ p) = ρ p
theorem isEvenOnPrimeLayer_def [Mul R] [Zero R] (χ : S →ₙ* R) (σ : S ≃* S)
    (hχ : χ.comp σ.toMulHom = χ) (ρ : ↥χ.primeLayer → R) :
    IsEvenOnPrimeLayer χ σ hχ ρ = ∀ p, ρ (χ.primeLayerEquiv σ hχ p) = ρ p := rfl
@[simp, grind =] theorem isEvenOnPrimeLayer_iff [Mul R] [Zero R] (χ : S →ₙ* R) (σ : S ≃* S)
    (hχ : χ.comp σ.toMulHom = χ) (ρ : ↥χ.primeLayer → R) :
    IsEvenOnPrimeLayer χ σ hχ ρ ↔ ∀ p, ρ (χ.primeLayerEquiv σ hχ p) = ρ p := Iff.rfl

/-- `ρ : ↥χ.primeLayer → R` is **odd** under a `χ`-preserving automorphism `σ` if
`ρ (χ.primeLayerEquiv σ hχ p) = -ρ p` for all `p`. -/
def IsOddOnPrimeLayer [Mul R] [Zero R] [Neg R] (χ : S →ₙ* R) (σ : S ≃* S)
    (hχ : χ.comp σ.toMulHom = χ) (ρ : ↥χ.primeLayer → R) : Prop :=
  ∀ p, ρ (χ.primeLayerEquiv σ hχ p) = -ρ p
theorem isOddOnPrimeLayer_def [Mul R] [Zero R] [Neg R] (χ : S →ₙ* R) (σ : S ≃* S)
    (hχ : χ.comp σ.toMulHom = χ) (ρ : ↥χ.primeLayer → R) :
    IsOddOnPrimeLayer χ σ hχ ρ = ∀ p, ρ (χ.primeLayerEquiv σ hχ p) = -ρ p := rfl
@[simp, grind =] theorem isOddOnPrimeLayer_iff [Mul R] [Zero R] [Neg R] (χ : S →ₙ* R)
    (σ : S ≃* S) (hχ : χ.comp σ.toMulHom = χ) (ρ : ↥χ.primeLayer → R) :
    IsOddOnPrimeLayer χ σ hχ ρ ↔ ∀ p, ρ (χ.primeLayerEquiv σ hχ p) = -ρ p := Iff.rfl

private lemma idealLayerExt_scale_iff [CommRing R] [IsDomain R] {χ : S →ₙ* R} {σ : S ≃* S}
    (hχ : χ.comp σ.toMulHom = χ) {A : ↥χ.nonNullSubsemigroup → R} {ρ : ↥χ.primeLayer → R}
    (c : R) :
    (∀ x, χ.idealLayerExt A ρ (σ x) = c * χ.idealLayerExt A ρ x) ↔
      (∀ u, A (χ.nonNullEquiv σ hχ u) = c * A u) ∧
        (∀ p, ρ (χ.primeLayerEquiv σ hχ p) = c * ρ p) := by
  constructor
  · intro heq; refine ⟨fun u ↦ ?_, fun p ↦ ?_⟩
    · have hu := heq u.1
      have hσu : σ u.1 ∈ χ.nonNullSubsemigroup := (χ.nonNullEquiv σ hχ u).2
      have hχu : χ (σ u.1) = χ u.1 := DFunLike.congr_fun hχ u.1
      rw [idealLayerExt_of_mem_nonNull _ _ _ hσu, idealLayerExt_of_mem_nonNull _ _ _ u.2,
        hχu] at hu
      have hsub : (⟨σ u.1, hσu⟩ : ↥χ.nonNullSubsemigroup) = χ.nonNullEquiv σ hχ u :=
        Subtype.ext rfl
      rw [← hsub]; exact mul_left_cancel₀ u.2 (by rw [hu]; ring)
    · have hp := heq p.1
      have hσp : σ p.1 ∈ χ.primeLayer := (χ.primeLayerEquiv σ hχ p).2
      rw [idealLayerExt_of_mem_primeLayer _ _ _ hσp,
        idealLayerExt_of_mem_primeLayer _ _ _ p.2] at hp
      have hsub : (⟨σ p.1, hσp⟩ : ↥χ.primeLayer) = χ.primeLayerEquiv σ hχ p := Subtype.ext rfl
      rwa [← hsub]
  · rintro ⟨hA, hρ⟩ x
    by_cases hx : x ∈ χ.nullIdeal
    · by_cases hxp : x ∈ χ.primeLayer
      · have hσp : σ x ∈ χ.primeLayer := (χ.mem_primeLayer_apply_iff hχ).mpr hxp
        rw [idealLayerExt_of_mem_primeLayer _ _ _ hσp,
          idealLayerExt_of_mem_primeLayer _ _ _ hxp]
        exact hρ ⟨x, hxp⟩
      · have hσx : σ x ∈ χ.nullIdeal \ χ.primeLayer :=
          ⟨(χ.mem_nullIdeal_apply_iff hχ).mpr hx,
            fun h ↦ hxp ((χ.mem_primeLayer_apply_iff hχ).mp h)⟩
        rw [idealLayerExt_of_mem_nullIdeal_diff_primeLayer _ _ _ hσx,
          idealLayerExt_of_mem_nullIdeal_diff_primeLayer _ _ _ ⟨hx, hxp⟩, mul_zero]
    · have hx_nn : x ∈ χ.nonNullSubsemigroup := hx
      have hσ_nn : σ x ∈ χ.nonNullSubsemigroup := (χ.nonNullEquiv σ hχ ⟨x, hx_nn⟩).2
      have hχx : χ (σ x) = χ x := DFunLike.congr_fun hχ x
      rw [idealLayerExt_of_mem_nonNull _ _ _ hσ_nn, idealLayerExt_of_mem_nonNull _ _ _ hx_nn,
        hχx, show A ⟨σ x, hσ_nn⟩ = c * A ⟨x, hx_nn⟩ from hA ⟨x, hx_nn⟩]
      ring

/-- An ideal-layer extension `χ.idealLayerExt A ρ` is `σ`-even if and only if `A` is even on
`↥χ.nonNullSubsemigroup` and `ρ` is even on `↥χ.primeLayer`. -/
theorem isEvenUnder_idealLayerExt_iff [CommRing R] [IsDomain R] {χ : S →ₙ* R} {σ : S ≃* S}
    (hχ : χ.comp σ.toMulHom = χ) {A : ↥χ.nonNullSubsemigroup → R} {ρ : ↥χ.primeLayer → R} :
    IsEvenUnder σ (χ.idealLayerExt A ρ) ↔
      IsEvenOnNonNull χ σ hχ A ∧ IsEvenOnPrimeLayer χ σ hχ ρ := by
  simpa only [isEvenUnder_iff, isEvenOnNonNull_iff, isEvenOnPrimeLayer_iff, one_mul]
    using idealLayerExt_scale_iff hχ (A := A) (ρ := ρ) 1

/-- An ideal-layer extension `χ.idealLayerExt A ρ` is `σ`-odd if and only if `A` is odd on
`↥χ.nonNullSubsemigroup` and `ρ` is odd on `↥χ.primeLayer`. -/
theorem isOddUnder_idealLayerExt_iff [CommRing R] [IsDomain R] {χ : S →ₙ* R} {σ : S ≃* S}
    (hχ : χ.comp σ.toMulHom = χ) {A : ↥χ.nonNullSubsemigroup → R} {ρ : ↥χ.primeLayer → R} :
    IsOddUnder σ (χ.idealLayerExt A ρ) ↔
      IsOddOnNonNull χ σ hχ A ∧ IsOddOnPrimeLayer χ σ hχ ρ := by
  simpa only [isOddUnder_iff, isOddOnNonNull_iff, isOddOnPrimeLayer_iff, neg_one_mul]
    using idealLayerExt_scale_iff hχ (A := A) (ρ := ρ) (-1)

end SubtypeParity

section CharTensorProd

variable {S T R : Type*} [Mul S] [Mul T] [CommSemigroup R]

/-- Tensor product `(χ₁ ⊗ χ₂)(x, y) = χ₁ x * χ₂ y` of two semigroup homomorphisms into a
commutative semigroup. -/
def charTensorProd (χ₁ : S →ₙ* R) (χ₂ : T →ₙ* R) : S × T →ₙ* R where
  toFun p := χ₁ p.1 * χ₂ p.2
  map_mul' p q := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; exact mul_mul_mul_comm _ _ _ _
theorem charTensorProd_def (χ₁ : S →ₙ* R) (χ₂ : T →ₙ* R) :
    (charTensorProd χ₁ χ₂ : S × T → R) = fun p ↦ χ₁ p.1 * χ₂ p.2 := rfl
@[simp] theorem coe_charTensorProd (χ₁ : S →ₙ* R) (χ₂ : T →ₙ* R) :
    (charTensorProd χ₁ χ₂ : S × T → R) = tensorProd χ₁ χ₂ := rfl
@[simp] theorem charTensorProd_apply (χ₁ : S →ₙ* R) (χ₂ : T →ₙ* R) (p : S × T) :
    charTensorProd χ₁ χ₂ p = χ₁ p.1 * χ₂ p.2 := rfl

/-- Tensor product of nonzero characters into a domain without zero divisors is nonzero. -/
theorem charTensorProd_ne_zero [Zero R] [NoZeroDivisors R] {χ₁ : S →ₙ* R} {χ₂ : T →ₙ* R}
    (h₁ : (χ₁ : S → R) ≠ 0) (h₂ : (χ₂ : T → R) ≠ 0) :
    (charTensorProd χ₁ χ₂ : S × T → R) ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x : S, χ₁ x ≠ 0 := by by_contra! hcon; exact h₁ (funext hcon)
  obtain ⟨y, hy⟩ : ∃ y : T, χ₂ y ≠ 0 := by by_contra! hcon; exact h₂ (funext hcon)
  intro h0; exact mul_ne_zero hx hy (congrFun h0 (x, y))

/-- Continuity of `charTensorProd χ₁ χ₂` from continuity of `χ₁` and `χ₂`. -/
theorem continuous_charTensorProd [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace R]
    [ContinuousMul R] {χ₁ : S →ₙ* R} {χ₂ : T →ₙ* R}
    (h₁ : Continuous (χ₁ : S → R)) (h₂ : Continuous (χ₂ : T → R)) :
    Continuous (charTensorProd χ₁ χ₂ : S × T → R) := by
  rw [coe_charTensorProd]; exact continuous_tensorProd h₁ h₂

end CharTensorProd

end Papers.arxiv_2210_06181

end
