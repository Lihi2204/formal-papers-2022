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

public import Mathlib.Analysis.Complex.Basic

/-!
# Semigroup Characters, Zero Ideals, and Prime Layers (`arXiv:2210.09939v1`)

Algebraic and topological prerequisites on semigroups used in Aserrar, Chahbi, and Elqorachi
(*A variant of Wilson's functional equation on semigroups*, `arXiv:2210.09939v1`,
`youssef2.tex`, Section 2, lines 118–127), together with
Dedekind's linear independence of characters, Stetkaer's continuity theorem for linear
combinations of two distinct multiplicative functions (Stetkaer 2013, Theorem 3.18), and
Ebanks' zero ideal and prime layer infrastructure.

## Main declarations

- `Papers.arxiv_2210_09939.IsCentral`, `Papers.arxiv_2210_09939.IsAbelian`,
  `Papers.arxiv_2210_09939.IsMulAdditive`, `Papers.arxiv_2210_09939.IsMultiplicative`
- `Papers.arxiv_2210_09939.linearIndependent_mulHom_ne_zero`,
  `Papers.arxiv_2210_09939.IsMultiplicative.eq_zero_and_eq_zero_of_add_mul_eq_zero`,
  `Papers.arxiv_2210_09939.IsMultiplicative.eq_zero_of_add_mul_eq_zero`,
  `Papers.arxiv_2210_09939.IsMultiplicative.continuous_of_continuous_add`
- `Papers.arxiv_2210_09939.zeroIdeal`, `Papers.arxiv_2210_09939.nonZeroSubsemigroup`,
  `Papers.arxiv_2210_09939.primeLayer`,
  `Papers.arxiv_2210_09939.mem_primeLayer_map_iff_of_mulEquiv`,
  `Papers.arxiv_2210_09939.mem_zeroIdeal_sdiff_primeLayer_map_iff_of_mulEquiv`

## Source correspondence

- `youssef2.tex` (`arXiv:2210.09939v1`, Section 2, lines 118–127)
  and cited prerequisites (`\cite[Theorem 3.18]{ST}`, `\cite{EB2}`).

## Formalization Notes

None for the definitions and background lemmas in this module.
-/

@[expose] public section

namespace Papers.arxiv_2210_09939

section CentralAndAbelian

/-- A function `f : S → α` on a magma `S` is **central** if `f (x * y) = f (y * x)` for all
`x, y : S`. -/
def IsCentral {S α : Type*} [Mul S] (f : S → α) : Prop :=
  ∀ x y : S, f (x * y) = f (y * x)

/-- Definitional equality for `Papers.arxiv_2210_09939.IsCentral`. -/
theorem isCentral_def {S α : Type*} [Mul S] (f : S → α) :
    IsCentral f = ∀ x y : S, f (x * y) = f (y * x) :=
  rfl

/-- Characterization of `Papers.arxiv_2210_09939.IsCentral`. -/
@[simp, grind =]
theorem isCentral_iff {S α : Type*} [Mul S] (f : S → α) :
    IsCentral f ↔ ∀ x y : S, f (x * y) = f (y * x) :=
  Iff.rfl

/-- The identically zero function is central. -/
theorem isCentral_zero {S α : Type*} [Mul S] [Zero α] : IsCentral (0 : S → α) :=
  fun _ _ ↦ rfl

/-- A function `f : S → α` on a magma `S` is **abelian** if it is central and satisfies
`f (x * y * z) = f (x * z * y)` for all `x, y, z : S`. -/
def IsAbelian {S α : Type*} [Mul S] (f : S → α) : Prop :=
  IsCentral f ∧ ∀ x y z : S, f (x * y * z) = f (x * z * y)

/-- Definitional equality for `Papers.arxiv_2210_09939.IsAbelian`. -/
theorem isAbelian_def {S α : Type*} [Mul S] (f : S → α) :
    IsAbelian f = (IsCentral f ∧ ∀ x y z : S, f (x * y * z) = f (x * z * y)) :=
  rfl

/-- Characterization of `Papers.arxiv_2210_09939.IsAbelian`. -/
@[simp, grind =]
theorem isAbelian_iff {S α : Type*} [Mul S] (f : S → α) :
    IsAbelian f ↔ (∀ x y : S, f (x * y) = f (y * x)) ∧ ∀ x y z : S, f (x * y * z) = f (x * z * y) :=
  Iff.rfl

/-- Every abelian function is central. -/
theorem IsAbelian.isCentral {S α : Type*} [Mul S] {f : S → α} (hf : IsAbelian f) :
    IsCentral f :=
  hf.1

/-- The identically zero function is abelian. -/
theorem isAbelian_zero {S α : Type*} [Mul S] [Zero α] : IsAbelian (0 : S → α) :=
  ⟨isCentral_zero, fun _ _ _ ↦ rfl⟩

/-- The pointwise sum of two abelian functions is abelian. -/
theorem IsAbelian.add {S α : Type*} [Mul S] [Add α] {f g : S → α}
    (hf : IsAbelian f) (hg : IsAbelian g) : IsAbelian (f + g) :=
  ⟨fun x y ↦ congrArg₂ (· + ·) (hf.1 x y) (hg.1 x y),
    fun x y z ↦ congrArg₂ (· + ·) (hf.2 x y z) (hg.2 x y z)⟩

/-- Scalar multiplication preserves the abelian property. -/
theorem IsAbelian.smul {S α R : Type*} [Mul S] [SMul R α] {f : S → α}
    (hf : IsAbelian f) (c : R) : IsAbelian (c • f) :=
  ⟨fun x y ↦ congrArg (c • ·) (hf.1 x y), fun x y z ↦ congrArg (c • ·) (hf.2 x y z)⟩

end CentralAndAbelian

section MulAdditiveAndMultiplicative

/-- A map `A : S → E` from a multiplicative magma `S` to an additive magma `E` is
**multiplicatively additive** (or **additive** on `S`) if `A (x * y) = A x + A y` for all
`x, y : S`. -/
def IsMulAdditive {S E : Type*} [Mul S] [Add E] (A : S → E) : Prop :=
  ∀ x y : S, A (x * y) = A x + A y

/-- Definitional equality for `Papers.arxiv_2210_09939.IsMulAdditive`. -/
theorem isMulAdditive_def {S E : Type*} [Mul S] [Add E] (A : S → E) :
    IsMulAdditive A = ∀ x y : S, A (x * y) = A x + A y :=
  rfl

/-- Characterization of `Papers.arxiv_2210_09939.IsMulAdditive`. -/
@[simp, grind =]
theorem isMulAdditive_iff {S E : Type*} [Mul S] [Add E] (A : S → E) :
    IsMulAdditive A ↔ ∀ x y : S, A (x * y) = A x + A y :=
  Iff.rfl

/-- The zero map is multiplicatively additive. -/
theorem isMulAdditive_zero {S E : Type*} [Mul S] [AddZeroClass E] :
    IsMulAdditive (0 : S → E) :=
  fun _ _ ↦ (zero_add 0).symm

/-- A multiplicatively additive map from a semigroup into an additive commutative semigroup is
abelian. -/
theorem IsMulAdditive.isAbelian {S E : Type*} [Semigroup S] [AddCommSemigroup E]
    {A : S → E} (hA : IsMulAdditive A) : IsAbelian A :=
  ⟨fun x y ↦ by rw [hA x y, hA y x, add_comm],
    fun x y z ↦ by rw [hA (x * y) z, hA x y, hA (x * z) y, hA x z, add_right_comm]⟩

/-- A map `χ : S → R` between magmas is **multiplicative** if `χ (x * y) = χ x * χ y` for all
`x, y : S`. -/
def IsMultiplicative {S R : Type*} [Mul S] [Mul R] (χ : S → R) : Prop :=
  ∀ x y : S, χ (x * y) = χ x * χ y

/-- Definitional equality for `Papers.arxiv_2210_09939.IsMultiplicative`. -/
theorem isMultiplicative_def {S R : Type*} [Mul S] [Mul R] (χ : S → R) :
    IsMultiplicative χ = ∀ x y : S, χ (x * y) = χ x * χ y :=
  rfl

/-- Characterization of `Papers.arxiv_2210_09939.IsMultiplicative`. -/
@[simp, grind =]
theorem isMultiplicative_iff {S R : Type*} [Mul S] [Mul R] (χ : S → R) :
    IsMultiplicative χ ↔ ∀ x y : S, χ (x * y) = χ x * χ y :=
  Iff.rfl

/-- Package a multiplicative function `χ : S → R` as a bundled magma homomorphism `S →ₙ* R`. -/
def IsMultiplicative.toMulHom {S R : Type*} [Mul S] [Mul R] {χ : S → R}
    (hχ : IsMultiplicative χ) : S →ₙ* R :=
  ⟨χ, hχ⟩

/-- Coercion of `IsMultiplicative.toMulHom` to a function equals `χ`. -/
@[simp, grind =]
theorem IsMultiplicative.coe_toMulHom {S R : Type*} [Mul S] [Mul R] {χ : S → R}
    (hχ : IsMultiplicative χ) : (hχ.toMulHom : S → R) = χ :=
  rfl

/-- A multiplicative map from a semigroup into a commutative semigroup is abelian. -/
theorem IsMultiplicative.isAbelian {S R : Type*} [Semigroup S] [CommSemigroup R]
    {χ : S → R} (hχ : IsMultiplicative χ) : IsAbelian χ :=
  ⟨fun x y ↦ by rw [hχ x y, hχ y x, mul_comm],
    fun x y z ↦ by rw [hχ (x * y) z, hχ x y, hχ (x * z) y, hχ x z, mul_right_comm]⟩

end MulAdditiveAndMultiplicative

section DedekindAndContinuity

/-- **Dedekind's linear independence of nonzero semigroup homomorphisms**: the nonzero semigroup
homomorphisms from a semigroup `S` into an integral domain `L` are `L`-linearly independent in
`S → L`. -/
theorem linearIndependent_mulHom_ne_zero (S L : Type*) [Semigroup S] [CommRing L] [IsDomain L] :
    LinearIndependent L (fun χ : { f : S →ₙ* L // (f : S → L) ≠ 0 } ↦ (χ.1 : S → L)) := by
  classical
  let : MulAction L L := DistribMulAction.toMulAction
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    intro g hg
    have h1 (i) (his : i ∈ s) : (g i • (i.1 : S → L)) = g i • (a.1 : S → L) := by
      ext x
      rw [← sub_eq_zero]
      apply ih (fun j ↦ g j * j.1 x - g j * a.1 x) _ i his
      ext y
      calc
        (∑ i ∈ s, (g i * i.1 x - g i * a.1 x) • (i.1 : S → L)) y
          = (∑ i ∈ s, g i * i.1 x * i.1 y) - ∑ i ∈ s, g i * a.1 x * i.1 y := by
            simp [sub_mul]
        _ = (∑ i ∈ insert a s, g i * i.1 x * i.1 y) -
              ∑ i ∈ insert a s, g i * a.1 x * i.1 y := by
            simp [Finset.sum_insert has]
        _ = (∑ i ∈ insert a s, g i * (i.1 x * i.1 y)) -
              ∑ i ∈ insert a s, a.1 x * (g i * i.1 y) := by
            congrm (∑ i ∈ insert a s, ?_) - (∑ i ∈ insert a s, ?_)
            · rw [mul_assoc]
            · rw [mul_assoc, mul_left_comm]
        _ = (∑ i ∈ insert a s, g i • (i.1 : S → L)) (x * y) -
              a.1 x * (∑ i ∈ insert a s, g i • (i.1 : S → L)) y := by
            simp [Finset.mul_sum, map_mul]
        _ = 0 := by rw [hg]; simp
    have h2 (i) (his : i ∈ s) : ∃ y, i.1 y ≠ a.1 y := by
      by_contra! hia; exact has (Subtype.ext (MulHom.ext hia) ▸ his)
    have h3 (i) (his : i ∈ s) : g i = 0 := by
      obtain ⟨y, hy⟩ := h2 i his
      have h : g i • i.1 y = g i • a.1 y := congrFun (h1 i his) y
      rw [← sub_eq_zero, ← smul_sub, smul_eq_zero] at h
      exact h.resolve_right (sub_ne_zero_of_ne hy)
    have h4 : g a = 0 := by
      have ha_ne : ∃ x₀ : S, a.1 x₀ ≠ 0 := by
        by_contra! hzero; apply a.2; ext x; exact hzero x
      obtain ⟨x₀, hx₀⟩ := ha_ne
      have hsum : (∑ i ∈ insert a s, g i • (i.1 : S → L)) x₀ = 0 := by rw [hg]; rfl
      rw [Finset.sum_insert has, Finset.sum_eq_zero, add_zero] at hsum
      · change g a * a.1 x₀ = 0 at hsum
        exact (mul_eq_zero.mp hsum).resolve_right hx₀
      · intro i his; simp [h3 i his]
    exact (Finset.forall_mem_insert ..).2 ⟨h4, h3⟩

/-- Two distinct nonzero multiplicative functions `χ₁ ≠ χ₂` from a semigroup `S` into an integral
domain `L` cannot satisfy a nontrivial linear relation `a * χ₁ x + b * χ₂ x = 0`. -/
theorem IsMultiplicative.eq_zero_and_eq_zero_of_add_mul_eq_zero
    {S L : Type*} [Semigroup S] [CommRing L] [IsDomain L]
    {χ₁ χ₂ : S → L} (hχ₁ : IsMultiplicative χ₁) (hχ₂ : IsMultiplicative χ₂)
    (hχ₁_ne : χ₁ ≠ 0) (hχ₂_ne : χ₂ ≠ 0) (hne : χ₁ ≠ χ₂) {a b : L}
    (h : ∀ x, a * χ₁ x + b * χ₂ x = 0) : a = 0 ∧ b = 0 := by
  classical
  let μ₁ : { f : S →ₙ* L // (f : S → L) ≠ 0 } := ⟨hχ₁.toMulHom, hχ₁_ne⟩
  let μ₂ : { f : S →ₙ* L // (f : S → L) ≠ 0 } := ⟨hχ₂.toMulHom, hχ₂_ne⟩
  have hμ : μ₁ ≠ μ₂ := fun heq ↦ hne <| by
    simpa [μ₁, μ₂] using
      congrArg (fun f : { f : S →ₙ* L // (f : S → L) ≠ 0 } ↦ (f.1 : S → L)) heq
  let g : { f : S →ₙ* L // (f : S → L) ≠ 0 } → L := fun μ ↦ if μ = μ₁ then a else b
  have hsum :
      ∑ μ ∈ ({μ₁, μ₂} : Finset { f : S →ₙ* L // (f : S → L) ≠ 0 }), g μ • (μ.1 : S → L) = 0 := by
    rw [Finset.sum_pair hμ]; ext x; simp [g, hμ.symm, μ₁, μ₂, h x]
  have hg := (linearIndependent_iff'.mp (linearIndependent_mulHom_ne_zero S L)) {μ₁, μ₂} g hsum
  exact ⟨by simpa [g] using hg μ₁ (Finset.mem_insert_self μ₁ {μ₂}),
    by simpa [g, hμ.symm] using hg μ₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self μ₂))⟩

/-- If `χ₁ ≠ χ₂` are distinct multiplicative functions from a semigroup `S` into an integral domain
`L` and `a * χ₁ x + b * χ₂ x = 0` for all `x : S`, then both `a * χ₁ x = 0` and `b * χ₂ x = 0`
identically (covering the case where one of `χ₁, χ₂` is zero). -/
theorem IsMultiplicative.eq_zero_of_add_mul_eq_zero
    {S L : Type*} [Semigroup S] [CommRing L] [IsDomain L]
    {χ₁ χ₂ : S → L} (hχ₁ : IsMultiplicative χ₁) (hχ₂ : IsMultiplicative χ₂)
    (hne : χ₁ ≠ χ₂) {a b : L} (h : ∀ x, a * χ₁ x + b * χ₂ x = 0) :
    (∀ x, a * χ₁ x = 0) ∧ (∀ x, b * χ₂ x = 0) := by
  by_cases h1 : χ₁ = 0
  · exact ⟨fun x ↦ by simp [h1], fun x ↦ by simpa [h1] using h x⟩
  · by_cases h2 : χ₂ = 0
    · exact ⟨fun x ↦ by simpa [h2] using h x, fun x ↦ by simp [h2]⟩
    · obtain ⟨ha, hb⟩ := hχ₁.eq_zero_and_eq_zero_of_add_mul_eq_zero hχ₂ h1 h2 hne h
      exact ⟨fun x ↦ by simp [ha], fun x ↦ by simp [hb]⟩

/-- **Stetkaer's continuity theorem** for linear combinations of two distinct multiplicative
functions: if `χ₁ ≠ χ₂` are multiplicative functions on a topological semigroup `S` with values in
`ℂ`, and `x ↦ a * χ₁ x + b * χ₂ x` is continuous with `a ≠ 0` and `b ≠ 0`, then both `χ₁` and `χ₂`
are continuous. -/
theorem IsMultiplicative.continuous_of_continuous_add
    {S : Type*} [Semigroup S] [TopologicalSpace S] [ContinuousMul S]
    {χ₁ χ₂ : S → ℂ} (hχ₁ : IsMultiplicative χ₁) (hχ₂ : IsMultiplicative χ₂)
    (hne : χ₁ ≠ χ₂) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : Continuous (fun x ↦ a * χ₁ x + b * χ₂ x)) :
    Continuous χ₁ ∧ Continuous χ₂ := by
  have hne_pt : ∃ y₀ : S, χ₁ y₀ ≠ χ₂ y₀ := by by_contra! heq; exact hne (funext heq)
  obtain ⟨y₀, hy₀⟩ := hne_pt
  let f : S → ℂ := fun x ↦ a * χ₁ x + b * χ₂ x
  have hf_shift : Continuous (fun x ↦ f (x * y₀)) :=
    hc.comp (continuous_id.mul continuous_const)
  have hc₁ : Continuous χ₁ := by
    have hc1 : a * (χ₁ y₀ - χ₂ y₀) ≠ 0 := mul_ne_zero ha (sub_ne_zero.mpr hy₀)
    have hformula : χ₁ = fun x ↦ (a * (χ₁ y₀ - χ₂ y₀))⁻¹ * (f (x * y₀) - χ₂ y₀ * f x) := by
      ext x; simp only [f, hχ₁ x y₀, hχ₂ x y₀]; field_simp [hc1]; ring
    rw [hformula]
    exact continuous_const.mul (hf_shift.sub (continuous_const.mul hc))
  have hc₂ : Continuous χ₂ := by
    have hc2 : b * (χ₂ y₀ - χ₁ y₀) ≠ 0 := mul_ne_zero hb (sub_ne_zero.mpr hy₀.symm)
    have hformula : χ₂ = fun x ↦ (b * (χ₂ y₀ - χ₁ y₀))⁻¹ * (f (x * y₀) - χ₁ y₀ * f x) := by
      ext x; simp only [f, hχ₁ x y₀, hχ₂ x y₀]; field_simp [hc2]; ring
    rw [hformula]
    exact continuous_const.mul (hf_shift.sub (continuous_const.mul hc))
  exact ⟨hc₁, hc₂⟩

end DedekindAndContinuity

section ZeroIdealAndPrimeLayer

open scoped Pointwise

/-- The **zero ideal** `I_χ` of a function `χ : S → R` is `{ x : S | χ x = 0 }`. -/
def zeroIdeal {S R : Type*} [Zero R] (χ : S → R) : Set S :=
  { x : S | χ x = 0 }

/-- Definitional equality for `Papers.arxiv_2210_09939.zeroIdeal`. -/
theorem zeroIdeal_def {S R : Type*} [Zero R] (χ : S → R) :
    zeroIdeal χ = { x : S | χ x = 0 } :=
  rfl

/-- Membership characterization for `Papers.arxiv_2210_09939.zeroIdeal`. -/
@[simp, grind =]
theorem mem_zeroIdeal_iff {S R : Type*} [Zero R] {χ : S → R} {x : S} :
    x ∈ zeroIdeal χ ↔ χ x = 0 :=
  Iff.rfl

/-- Left multiplication preserves `zeroIdeal χ` when `χ` is multiplicative. -/
theorem mul_mem_zeroIdeal_left {S R : Type*} [Mul S] [MulZeroClass R]
    {χ : S → R} (hχ : IsMultiplicative χ) (x : S) {y : S} (hy : y ∈ zeroIdeal χ) :
    x * y ∈ zeroIdeal χ := by
  simp only [mem_zeroIdeal_iff, hχ x y] at hy ⊢; rw [hy, mul_zero]

/-- Right multiplication preserves `zeroIdeal χ` when `χ` is multiplicative. -/
theorem mul_mem_zeroIdeal_right {S R : Type*} [Mul S] [MulZeroClass R]
    {χ : S → R} (hχ : IsMultiplicative χ) {x : S} (y : S) (hx : x ∈ zeroIdeal χ) :
    x * y ∈ zeroIdeal χ := by
  simp only [mem_zeroIdeal_iff, hχ x y] at hx ⊢; rw [hx, zero_mul]

/-- The product of two elements of `zeroIdeal χ` lies in `zeroIdeal χ * zeroIdeal χ`. -/
theorem mul_mem_zeroIdeal_sq {S R : Type*} [Mul S] [Zero R] {χ : S → R} {x y : S}
    (hx : x ∈ zeroIdeal χ) (hy : y ∈ zeroIdeal χ) : x * y ∈ zeroIdeal χ * zeroIdeal χ :=
  Set.mul_mem_mul hx hy

/-- The subsemigroup `{ x : S | χ x ≠ 0 }` where a multiplicative function `χ` does not vanish. -/
def nonZeroSubsemigroup {S R : Type*} [Semigroup S] [MulZeroClass R] [NoZeroDivisors R]
    (χ : S → R) (hχ : IsMultiplicative χ) : Subsemigroup S where
  carrier := { x : S | χ x ≠ 0 }
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [hχ a b]; exact mul_ne_zero ha hb

/-- Membership characterization for `Papers.arxiv_2210_09939.nonZeroSubsemigroup`. -/
@[simp, grind =]
theorem mem_nonZeroSubsemigroup_iff {S R : Type*} [Semigroup S] [MulZeroClass R]
    [NoZeroDivisors R] {χ : S → R} {hχ : IsMultiplicative χ} {x : S} :
    x ∈ nonZeroSubsemigroup χ hχ ↔ ¬ χ x = 0 :=
  Iff.rfl

/-- When `χ ≠ 0`, `Papers.arxiv_2210_09939.nonZeroSubsemigroup χ hχ` is nonempty. -/
theorem nonempty_nonZeroSubsemigroup_of_ne_zero {S R : Type*} [Semigroup S] [MulZeroClass R]
    [NoZeroDivisors R] {χ : S → R} (hχ : IsMultiplicative χ) (hne : χ ≠ 0) :
    Nonempty (nonZeroSubsemigroup χ hχ) := by
  by_contra! h; apply hne; ext x; by_contra hx; exact h.false ⟨x, hx⟩

/-- The **prime layer** `P_χ` of a function `χ : S → R` on a semigroup `S`: elements of
`zeroIdeal χ \ (zeroIdeal χ * zeroIdeal χ)` remaining in
`zeroIdeal χ \ (zeroIdeal χ * zeroIdeal χ)` under left, right, and two-sided multiplication by
elements outside `zeroIdeal χ`. -/
def primeLayer {S R : Type*} [Semigroup S] [Zero R] (χ : S → R) : Set S :=
  { p ∈ zeroIdeal χ \ (zeroIdeal χ * zeroIdeal χ) |
    ∀ u v : S, u ∉ zeroIdeal χ → v ∉ zeroIdeal χ →
      u * p ∈ zeroIdeal χ \ (zeroIdeal χ * zeroIdeal χ) ∧
      p * v ∈ zeroIdeal χ \ (zeroIdeal χ * zeroIdeal χ) ∧
      u * p * v ∈ zeroIdeal χ \ (zeroIdeal χ * zeroIdeal χ) }

/-- Definitional equality for `Papers.arxiv_2210_09939.primeLayer`. -/
theorem primeLayer_def {S R : Type*} [Semigroup S] [Zero R] (χ : S → R) :
    primeLayer χ =
      { p ∈ zeroIdeal χ \ (zeroIdeal χ * zeroIdeal χ) |
        ∀ u v : S, u ∉ zeroIdeal χ → v ∉ zeroIdeal χ →
          u * p ∈ zeroIdeal χ \ (zeroIdeal χ * zeroIdeal χ) ∧
          p * v ∈ zeroIdeal χ \ (zeroIdeal χ * zeroIdeal χ) ∧
          u * p * v ∈ zeroIdeal χ \ (zeroIdeal χ * zeroIdeal χ) } :=
  rfl

/-- Membership characterization for `Papers.arxiv_2210_09939.primeLayer`. -/
@[simp, grind =]
theorem mem_primeLayer_iff {S R : Type*} [Semigroup S] [Zero R] {χ : S → R} {p : S} :
    p ∈ primeLayer χ ↔
      (χ p = 0 ∧ p ∉ zeroIdeal χ * zeroIdeal χ) ∧
      ∀ u v : S, ¬ χ u = 0 → ¬ χ v = 0 →
        (χ (u * p) = 0 ∧ u * p ∉ zeroIdeal χ * zeroIdeal χ) ∧
        (χ (p * v) = 0 ∧ p * v ∉ zeroIdeal χ * zeroIdeal χ) ∧
        (χ (u * p * v) = 0 ∧ u * p * v ∉ zeroIdeal χ * zeroIdeal χ) :=
  Iff.rfl

/-- The prime layer `primeLayer χ` is contained in `zeroIdeal χ`. -/
theorem primeLayer_subset_zeroIdeal {S R : Type*} [Semigroup S] [Zero R] (χ : S → R) :
    primeLayer χ ⊆ zeroIdeal χ :=
  fun _ hp ↦ hp.1.1

/-- Elements of `primeLayer χ` do not belong to `zeroIdeal χ * zeroIdeal χ`. -/
theorem not_mem_zeroIdeal_sq_of_mem_primeLayer {S R : Type*} [Semigroup S] [Zero R]
    {χ : S → R} {p : S} (hp : p ∈ primeLayer χ) : p ∉ zeroIdeal χ * zeroIdeal χ :=
  hp.1.2

/-- Left multiplication by an element of `nonZeroSubsemigroup χ hχ` preserves `primeLayer χ`. -/
theorem mul_mem_primeLayer_left {S R : Type*} [Semigroup S] [MulZeroClass R] [NoZeroDivisors R]
    {χ : S → R} {hχ : IsMultiplicative χ} {u p : S}
    (hu : u ∈ nonZeroSubsemigroup χ hχ) (hp : p ∈ primeLayer χ) :
    u * p ∈ primeLayer χ := by
  have hu₀ : u ∉ zeroIdeal χ := hu
  refine ⟨(hp.2 u u hu₀ hu₀).1, fun u' v' hu' hv' ↦ ?_⟩
  have h1 := hp.2 (u' * u) v' ((nonZeroSubsemigroup χ hχ).mul_mem hu' hu) hv'
  have h2 := hp.2 u v' hu₀ hv'
  exact ⟨by simpa only [mul_assoc] using h1.1, h2.2.2, by simpa only [mul_assoc] using h1.2.2⟩

/-- Right multiplication by an element of `nonZeroSubsemigroup χ hχ` preserves `primeLayer χ`. -/
theorem mul_mem_primeLayer_right {S R : Type*} [Semigroup S] [MulZeroClass R] [NoZeroDivisors R]
    {χ : S → R} {hχ : IsMultiplicative χ} {p v : S}
    (hp : p ∈ primeLayer χ) (hv : v ∈ nonZeroSubsemigroup χ hχ) :
    p * v ∈ primeLayer χ := by
  have hv' : v ∉ zeroIdeal χ := hv
  refine ⟨(hp.2 v v hv' hv').2.1, fun u' v' hu' hv'' ↦ ?_⟩
  have h1 := hp.2 u' v hu' hv'
  have h2 := hp.2 u' (v * v') hu' ((nonZeroSubsemigroup χ hχ).mul_mem hv hv'')
  exact ⟨by simpa only [mul_assoc] using h1.2.2, by simpa only [mul_assoc] using h2.2.1,
    by simpa only [mul_assoc] using h2.2.2⟩

/-- Two-sided multiplication by elements of `nonZeroSubsemigroup χ hχ` preserves `primeLayer χ`. -/
theorem mul_mem_primeLayer_both {S R : Type*} [Semigroup S] [MulZeroClass R] [NoZeroDivisors R]
    {χ : S → R} {hχ : IsMultiplicative χ} {u p v : S}
    (hu : u ∈ nonZeroSubsemigroup χ hχ) (hp : p ∈ primeLayer χ)
    (hv : v ∈ nonZeroSubsemigroup χ hχ) :
    u * p * v ∈ primeLayer χ :=
  mul_mem_primeLayer_right (mul_mem_primeLayer_left hu hp) hv

private theorem mem_zeroIdeal_sq_map_iff_of_mulEquiv {S R : Type*} [Semigroup S] [Zero R]
    {χ : S → R} (σ : S ≃* S) (hσ : ∀ x, χ (σ x) = 0 ↔ χ x = 0) (y : S) :
    σ y ∈ zeroIdeal χ * zeroIdeal χ ↔ y ∈ zeroIdeal χ * zeroIdeal χ := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    dsimp only at hab
    refine ⟨σ.symm a, ?_, σ.symm b, ?_, σ.injective ?_⟩
    · rw [mem_zeroIdeal_iff, ← hσ (σ.symm a), σ.apply_symm_apply]; exact ha
    · rw [mem_zeroIdeal_iff, ← hσ (σ.symm b), σ.apply_symm_apply]; exact hb
    · rw [map_mul, σ.apply_symm_apply, σ.apply_symm_apply, hab]
  · rintro ⟨a, ha, b, hb, hab⟩
    dsimp only at hab
    refine ⟨σ a, (hσ a).mpr ha, σ b, (hσ b).mpr hb, ?_⟩
    change σ a * σ b = σ y
    rw [← map_mul, hab]

private theorem mem_zeroIdeal_sdiff_sq_map_iff_of_mulEquiv {S R : Type*} [Semigroup S] [Zero R]
    {χ : S → R} (σ : S ≃* S) (hσ : ∀ x, χ (σ x) = 0 ↔ χ x = 0) (y : S) :
    σ y ∈ zeroIdeal χ \ (zeroIdeal χ * zeroIdeal χ) ↔
      y ∈ zeroIdeal χ \ (zeroIdeal χ * zeroIdeal χ) := by
  simp only [Set.mem_sdiff, mem_zeroIdeal_iff, hσ y,
    mem_zeroIdeal_sq_map_iff_of_mulEquiv σ hσ y]

/-- Any semigroup automorphism `σ : S ≃* S` preserving the zero set of `χ` preserves
`primeLayer χ`. -/
theorem mem_primeLayer_map_iff_of_mulEquiv {S R : Type*} [Semigroup S] [Zero R]
    {χ : S → R} (σ : S ≃* S) (hσ : ∀ x, χ (σ x) = 0 ↔ χ x = 0) (p : S) :
    σ p ∈ primeLayer χ ↔ p ∈ primeLayer χ := by
  have hiff := mem_zeroIdeal_sdiff_sq_map_iff_of_mulEquiv σ hσ
  constructor
  · refine fun hp ↦ ⟨(hiff p).mp hp.1, fun u v hu hv ↦ ?_⟩
    have hσu : σ u ∉ zeroIdeal χ := by simpa [mem_zeroIdeal_iff, hσ u] using hu
    have hσv : σ v ∉ zeroIdeal χ := by simpa [mem_zeroIdeal_iff, hσ v] using hv
    have h := hp.2 (σ u) (σ v) hσu hσv
    exact ⟨(hiff _).mp (by simpa only [map_mul] using h.1),
      (hiff _).mp (by simpa only [map_mul] using h.2.1),
      (hiff _).mp (by simpa only [map_mul] using h.2.2)⟩
  · refine fun hp ↦ ⟨(hiff p).mpr hp.1, fun u v hu hv ↦ ?_⟩
    have hsu : σ.symm u ∉ zeroIdeal χ := by
      simpa [mem_zeroIdeal_iff, ← hσ (σ.symm u), σ.apply_symm_apply] using hu
    have hsv : σ.symm v ∉ zeroIdeal χ := by
      simpa [mem_zeroIdeal_iff, ← hσ (σ.symm v), σ.apply_symm_apply] using hv
    have h := hp.2 (σ.symm u) (σ.symm v) hsu hsv
    exact ⟨by simpa only [map_mul, σ.apply_symm_apply] using (hiff _).mpr h.1,
      by simpa only [map_mul, σ.apply_symm_apply] using (hiff _).mpr h.2.1,
      by simpa only [map_mul, σ.apply_symm_apply] using (hiff _).mpr h.2.2⟩

/-- Any semigroup automorphism `σ : S ≃* S` preserving the zero set of `χ` preserves
`zeroIdeal χ \ primeLayer χ`. -/
theorem mem_zeroIdeal_sdiff_primeLayer_map_iff_of_mulEquiv {S R : Type*} [Semigroup S] [Zero R]
    {χ : S → R} (σ : S ≃* S) (hσ : ∀ x, χ (σ x) = 0 ↔ χ x = 0) (x : S) :
    σ x ∈ zeroIdeal χ \ primeLayer χ ↔ x ∈ zeroIdeal χ \ primeLayer χ := by
  simp only [Set.mem_sdiff, mem_zeroIdeal_iff, hσ x,
    mem_primeLayer_map_iff_of_mulEquiv σ hσ x]

end ZeroIdealAndPrimeLayer

end Papers.arxiv_2210_09939
