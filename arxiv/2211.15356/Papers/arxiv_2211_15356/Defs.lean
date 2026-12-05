module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Jothishwaran, Abhishek Chakraborty,
   Vishvendra Singh Poonia, Pantelimon Stanica, Sugata Gangopadhyay, "A quantum algorithm to
   estimate the closeness to the Strict Avalanche criterion in Boolean functions",
   arXiv:2211.15356, https://arxiv.org/abs/2211.15356. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Support.Equiv
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import Mathlib.Tactic.NormNum

/-!
# Core Definitions for `arXiv:2211.15356`

Core definitions for the Lean 4 formalization of *A quantum algorithm to estimate the closeness to
the Strict Avalanche criterion in Boolean functions* (`arXiv:2211.15356`), built on canonical
`Cslib` and `CslibFrontier` Boolean-analysis carriers (`Cslib.BitString`, `Cslib.BooleanFunction`,
`Cslib.BitString.signVal`, `Cslib.BitString.fourierCoeff`, `Cslib.BitString.weight`,
`Cslib.BitString.supportEquiv`).

## Main definitions

* `Papers.arxiv_2211_15356.charForm`: character form `f(x) = (-1)^{F(x)}` (Section 1).
* `Papers.arxiv_2211_15356.funcWeight`: Hamming weight of a Boolean function (Section 1).
* `Papers.arxiv_2211_15356.unitVec`: weight-1 basis vector `e_i ∈ 𝔽₂ⁿ`.
* `Papers.arxiv_2211_15356.fourierF`: Fourier coefficient `f̂(u)` indexed by `u ∈ 𝔽₂ⁿ` (Sec. 1).
* `Papers.arxiv_2211_15356.derivBool`, `Papers.arxiv_2211_15356.derivChar`: Boolean derivative
  `Δ_c F(x) = F(x + c) + F(x)` and its character form `f(x) f(x + c)` (Section 1).
* `Papers.arxiv_2211_15356.IsBalanced`, `Papers.arxiv_2211_15356.SatisfiesSAC`: balancedness
  and the Strict Avalanche Criterion (Section 2).
* `Papers.arxiv_2211_15356.autocorr`: autocorrelation coefficient `f̆(a)` (Eq. (3)).
* `Papers.arxiv_2211_15356.bias`: bias `B[g]` of a Boolean function (Eq. (6)).
* `Papers.arxiv_2211_15356.literalEpsilon`: the signed sum `ε = (1/2) ∑_{wt(a)=1} ε_a` from
  Theorem 1.
* `Papers.arxiv_2211_15356.TimeComplexity`, `Papers.arxiv_2211_15356.IsSampleComplexity`:
  Definitions 1 and 2 (`\label{time}`, Section 6).
-/

public section

namespace Papers.arxiv_2211_15356

open Cslib Cslib.BitString Finset

/-! ### Boolean functions, character forms, weights, and derivatives (Section 1) -/

/-- The character form `f(x) = (-1)^{F(x)}` of an `n`-variable Boolean function `F : 𝔽₂ⁿ → 𝔽₂`
(Section 1, `main.tex:210-211`), using `Cslib.BitString.signVal` (`false ↦ 1`, `true ↦ -1`). -/
def charForm {n : ℕ} (F : BooleanFunction n) (x : BitString n) : ℝ :=
  signVal (F x)

/-- Character form evaluates to `signVal (F x)`. -/
theorem charForm_eq {n : ℕ} (F : BooleanFunction n) (x : BitString n) :
    charForm F x = signVal (F x) := by
  rfl

/-- Character form equals `(-1) ^ (F x).toNat`. -/
theorem charForm_eq_neg_one_pow {n : ℕ} (F : BooleanFunction n) (x : BitString n) :
    charForm F x = (-1 : ℝ) ^ (F x).toNat := by
  exact signVal_eq_neg_one_pow (F x)

/-- Squaring a character-form value gives `1`. -/
@[simp] theorem charForm_mul_self {n : ℕ} (F : BooleanFunction n) (x : BitString n) :
    charForm F x * charForm F x = 1 := by
  exact signVal_mul_self (F x)

/-- The absolute value of a character-form value is `1`. -/
@[simp] theorem abs_charForm {n : ℕ} (F : BooleanFunction n) (x : BitString n) :
    |charForm F x| = 1 := by
  exact abs_signVal (F x)

/-- Negating a Boolean function negates its character form. -/
@[simp] theorem charForm_not {n : ℕ} (F : BooleanFunction n) (x : BitString n) :
    charForm (fun y ↦ !F y) x = -charForm F x := by
  exact signVal_not (F x)

/-- The Hamming weight `wt(F) = |{x ∈ 𝔽₂ⁿ : F(x) ≠ 0}|` of a Boolean function `F`
(Section 1, `main.tex:218-220`). -/
def funcWeight {n : ℕ} (F : BooleanFunction n) : ℕ :=
  #{x : BitString n | F x = true}

/-- Cardinality characterization of `funcWeight`. -/
theorem funcWeight_eq {n : ℕ} (F : BooleanFunction n) :
    funcWeight F = #{x : BitString n | F x = true} := by
  rfl

/-- `funcWeight F` counts inputs where the character form is not `1`. -/
theorem funcWeight_eq_card_charForm_ne_one {n : ℕ} (F : BooleanFunction n) :
    funcWeight F = #{x : BitString n | charForm F x ≠ 1} := by
  refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
  cases h : F x <;> simp [charForm, h]
  norm_num

/-- The `i`-th standard basis vector `e_i ∈ 𝔽₂ⁿ` of Hamming weight `1`. -/
def unitVec {n : ℕ} (i : Fin n) : BitString n :=
  fun j ↦ decide (j = i)

/-- Coordinate evaluation of `unitVec i` at `i`. -/
@[simp] theorem unitVec_self {n : ℕ} (i : Fin n) : unitVec i i = true := by
  simp [unitVec]

/-- Coordinate evaluation of `unitVec i` at `j ≠ i`. -/
@[simp] theorem unitVec_of_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) : unitVec i j = false := by
  simp [unitVec, h]

/-- Every standard basis vector has Hamming weight `1`. -/
@[simp] theorem weight_unitVec {n : ℕ} (i : Fin n) : weight (unitVec i) = 1 := by
  rw [weight_eq_sum_toNat]
  have hterm : ∀ j : Fin n, (unitVec i j).toNat = if j = i then 1 else 0 := by
    intro j
    by_cases hij : j = i <;> simp [unitVec, hij]
  simp [hterm]

/-- `unitVec` is injective. -/
theorem unitVec_injective (n : ℕ) : Function.Injective (unitVec (n := n)) := by
  intro i j hij
  have h := congrFun hij i
  by_contra hne
  simp [unitVec, hne] at h

/-- A bit string has Hamming weight `1` if and only if it is `unitVec i` for some `i : Fin n`. -/
theorem weight_eq_one_iff {n : ℕ} (a : BitString n) :
    weight a = 1 ↔ ∃ i : Fin n, a = unitVec i := by
  constructor
  · intro ha
    have hcard : #{i : Fin n | a i = true} = 1 := by
      simpa [weight_eq_card_subtype, Fintype.card_subtype] using ha
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    refine ⟨i, funext fun j ↦ ?_⟩
    have hj : j ∈ ({x : Fin n | a x = true} : Finset (Fin n)) ↔ j = i := by
      rw [hi, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ Finset.univ.filter (fun x : Fin n ↦ a x = true) := hj.mpr rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      simp [hmem]
    · have hnot : j ∉ Finset.univ.filter (fun x : Fin n ↦ a x = true) := by
        intro hm
        exact hji (hj.mp hm)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hnot
      simp [hnot, hji]
  · rintro ⟨i, rfl⟩
    exact weight_unitVec i

/-- The weight-1 layer `weightLayer n 1` is the image of `Finset.univ` under `unitVec`. -/
theorem weightLayer_one_eq_image_unitVec (n : ℕ) :
    weightLayer n 1 = Finset.univ.image (unitVec (n := n)) := by
  ext a
  simp only [mem_weightLayer, Finset.mem_image, Finset.mem_univ, true_and, weight_eq_one_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- Summing any function over `{a ∈ 𝔽₂ⁿ : wt(a) = 1}` equals summing over `i : Fin n` at
`unitVec i`. -/
theorem sum_weightLayer_one {n : ℕ} {M : Type*} [AddCommMonoid M] (g : BitString n → M) :
    ∑ a ∈ weightLayer n 1, g a = ∑ i : Fin n, g (unitVec i) := by
  rw [weightLayer_one_eq_image_unitVec, Finset.sum_image]
  intro i _ j _ hij
  exact unitVec_injective n hij

/-- Adding `unitVec i` flips coordinate `i` and preserves all other coordinates. -/
theorem add_unitVec_apply {n : ℕ} (x : BitString n) (i j : Fin n) :
    (x + unitVec i) j = if j = i then !x i else x j := by
  rw [Pi.add_apply, Bool.add_eq_xor]
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

/-- Adding `unitVec i` equals `Function.update x i (!x i)`. -/
theorem add_unitVec_eq_update {n : ℕ} (x : BitString n) (i : Fin n) :
    x + unitVec i = Function.update x i (!x i) := by
  funext j
  rw [add_unitVec_apply, Function.update_apply]

/-- The support of `unitVec i` is `{i}`. -/
theorem supportEquiv_unitVec {n : ℕ} (i : Fin n) :
    supportEquiv (unitVec i) = {i} := by
  ext j
  simp [unitVec]

/-- The dot product `w ⬝ᵥ unitVec i` is the `i`-th bit `w i`. -/
@[simp] theorem dotProduct_unitVec {n : ℕ} (w : BitString n) (i : Fin n) :
    w ⬝ᵥ unitVec i = w i := by
  rw [dotProduct_eq_parityOn]
  have hset : ({j : Fin n | unitVec i j = true} : Finset (Fin n)) = {i} := by
    ext j
    simp [unitVec]
  rw [hset, parityOn_singleton]

/-- The real character `chi ℝ (supportEquiv u) x` equals `(-1) ^ (u ⬝ᵥ x).toNat`. -/
theorem chi_supportEquiv_eq_neg_one_pow_dotProduct {n : ℕ} (u x : BitString n) :
    chi ℝ (supportEquiv u) x = (-1 : ℝ) ^ (u ⬝ᵥ x).toNat := by
  rw [chi_eq_neg_one_pow_parityOn, supportEquiv_apply]
  have hcomm : u ⬝ᵥ x = x ⬝ᵥ u := dotProduct_comm u x
  rw [hcomm, dotProduct_eq_parityOn]

/-- The real character `chi ℝ (supportEquiv u) x` equals `signVal (u ⬝ᵥ x)`. -/
theorem chi_supportEquiv_eq_signVal_dotProduct {n : ℕ} (u x : BitString n) :
    chi ℝ (supportEquiv u) x = signVal (u ⬝ᵥ x) := by
  rw [chi_supportEquiv_eq_neg_one_pow_dotProduct, signVal_eq_neg_one_pow]

/-- The Fourier coefficient `f̂(u) = 2⁻ⁿ ∑_{x ∈ 𝔽₂ⁿ} f(x) (-1)^{u · x}` of a Boolean function
`F ∈ 𝔅_n` at `u ∈ 𝔽₂ⁿ` (Section 1, `main.tex:221-222`), defined directly via
`Cslib.BitString.fourierCoeff` and `Cslib.BitString.supportEquiv`. -/
noncomputable def fourierF {n : ℕ} (F : BooleanFunction n) (u : BitString n) : ℝ :=
  fourierCoeff (charForm F) (supportEquiv u)

/-- `fourierF F u` equals `Cslib.BitString.fourierCoeff (charForm F) (supportEquiv u)`. -/
theorem fourierF_eq_fourierCoeff {n : ℕ} (F : BooleanFunction n) (u : BitString n) :
    fourierF F u = fourierCoeff (charForm F) (supportEquiv u) := by
  rfl

/-- Explicit normalized-sum formula for `fourierF F u` matching `main.tex:222`. -/
theorem fourierF_eq_sum {n : ℕ} (F : BooleanFunction n) (u : BitString n) :
    fourierF F u =
      (2 : ℝ)⁻¹ ^ n * ∑ x : BitString n, charForm F x * (-1 : ℝ) ^ (u ⬝ᵥ x).toNat := by
  rw [fourierF, fourierCoeff_eq_sum, Fintype.card_fin, div_eq_inv_mul, inv_pow]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [chi_supportEquiv_eq_neg_one_pow_dotProduct]

/-- The Boolean derivative `Δ_c F(x) = F(x + c) ⊕ F(x)` of `F` in direction `c ∈ 𝔽₂ⁿ`
(Section 1, `main.tex:224-225`). -/
def derivBool {n : ℕ} (F : BooleanFunction n) (c : BitString n) : BooleanFunction n :=
  fun x ↦ F (x + c) ^^ F x

/-- Pointwise evaluation of `derivBool`. -/
theorem derivBool_eq {n : ℕ} (F : BooleanFunction n) (c x : BitString n) :
    derivBool F c x = (F (x + c) ^^ F x) := by
  rfl

/-- The character form of the derivative `Δ_c f(x) = f(x) f(x + c)` (Section 1,
`main.tex:224-225`). -/
def derivChar {n : ℕ} (F : BooleanFunction n) (c : BitString n) (x : BitString n) : ℝ :=
  charForm F x * charForm F (x + c)

/-- Pointwise evaluation of `derivChar`. -/
theorem derivChar_eq {n : ℕ} (F : BooleanFunction n) (c x : BitString n) :
    derivChar F c x = charForm F x * charForm F (x + c) := by
  rfl

/-- The character form of `derivBool F c` coincides with `derivChar F c`. -/
theorem charForm_derivBool {n : ℕ} (F : BooleanFunction n) (c x : BitString n) :
    charForm (derivBool F c) x = derivChar F c x := by
  simp only [charForm, derivBool, derivChar, signVal_xor, mul_comm]

/-! ### Balancedness, Strict Avalanche Criterion, autocorrelation, and bias (Sections 2–3) -/

/-- A Boolean function `F ∈ 𝔅_n` is balanced if its character form sums to zero, i.e., `F` takes
the values `false` and `true` equally often (Section 2, `main.tex:229`). -/
def IsBalanced {n : ℕ} (F : BooleanFunction n) : Prop :=
  ∑ x : BitString n, charForm F x = 0

/-- Characterization of `IsBalanced`. -/
theorem isBalanced_iff {n : ℕ} (F : BooleanFunction n) :
    IsBalanced F ↔ ∑ x : BitString n, charForm F x = 0 := by
  rfl

/-- A Boolean function `F ∈ 𝔅_n` satisfies the Strict Avalanche Criterion (SAC) if every
weight-1 derivative `Δ_c F` is balanced (Section 2, `main.tex:229`). -/
def SatisfiesSAC {n : ℕ} (F : BooleanFunction n) : Prop :=
  ∀ c : BitString n, weight c = 1 → IsBalanced (derivBool F c)

/-- Characterization of `SatisfiesSAC`. -/
theorem satisfiesSAC_iff {n : ℕ} (F : BooleanFunction n) :
    SatisfiesSAC F ↔ ∀ c : BitString n, weight c = 1 → IsBalanced (derivBool F c) := by
  rfl

/-- The autocorrelation coefficient `f̆(a) = ∑_{x ∈ 𝔽₂ⁿ} f(x) f(x + a)` at `a ∈ 𝔽₂ⁿ`
(Section 2, Eq. (3), `main.tex:246-248`). -/
def autocorr {n : ℕ} (F : BooleanFunction n) (a : BitString n) : ℝ :=
  ∑ x : BitString n, charForm F x * charForm F (x + a)

/-- Sum expansion of `autocorr`. -/
theorem autocorr_eq_sum {n : ℕ} (F : BooleanFunction n) (a : BitString n) :
    autocorr F a = ∑ x : BitString n, charForm F x * charForm F (x + a) := by
  rfl

/-- Complementing a Boolean function leaves its autocorrelation invariant. -/
@[simp] theorem autocorr_not {n : ℕ} (F : BooleanFunction n) (a : BitString n) :
    autocorr (fun x ↦ !F x) a = autocorr F a := by
  simp only [autocorr, charForm_not, neg_mul_neg]

/-- The bias `B[g] = ∑_{x ∈ 𝔽₂ⁿ} g(x) = 2ⁿ E[g]` of a Boolean function `G ∈ 𝔅_n`
(Section 3, Eq. (6), `main.tex:267-272`). -/
def bias {n : ℕ} (G : BooleanFunction n) : ℝ :=
  ∑ x : BitString n, charForm G x

/-- Sum expansion of `bias`. -/
theorem bias_eq_sum {n : ℕ} (G : BooleanFunction n) :
    bias G = ∑ x : BitString n, charForm G x := by
  rfl

/-- The signed closeness expression `ε = (1/2) ∑_{wt(a) = 1} ε_a` from Theorem 1
(Section 3, Eq. `\label{closeness}`, `main.tex:302-305`), where `ε_a = B[Δ_a f] = f̆(a)`. -/
noncomputable def literalEpsilon {n : ℕ} (F : BooleanFunction n) : ℝ :=
  (1 / 2 : ℝ) * ∑ a ∈ weightLayer n 1, autocorr F a

/-- Rewriting `literalEpsilon` as a sum over `i : Fin n`. -/
theorem literalEpsilon_eq_sum_fin {n : ℕ} (F : BooleanFunction n) :
    literalEpsilon F = (1 / 2 : ℝ) * ∑ i : Fin n, autocorr F (unitVec i) := by
  rw [literalEpsilon, sum_weightLayer_one]

/-! ### Complexity definitions (Section 6, Definitions 1 and 2) -/

/-- Definition 1 (Time Complexity, `main.tex:526-528`): the pair `(m, k)` recording
the number `m` of calls to pre-defined oracles and the number `k` of non-oracle gate operations in
a quantum circuit. -/
@[ext] structure TimeComplexity where
  /-- Number of oracle calls in the circuit. -/
  oracleCalls : ℕ
  /-- Number of primitive (non-oracle) gate operations outside the oracles. -/
  gateCount : ℕ
  deriving DecidableEq, Repr

/-- Definition 2 (Sampling Complexity, `main.tex:530-532`): `q` is the sampling
complexity for a family of tail-failure bounds `failProb : ℕ → ℝ` at uncertainty level `δ` if `q`
is the minimum number of circuit executions achieving failure probability at most `δ`. -/
def IsSampleComplexity (failProb : ℕ → ℝ) (δ : ℝ) (q : ℕ) : Prop :=
  failProb q ≤ δ ∧ ∀ m : ℕ, failProb m ≤ δ → q ≤ m

/-- Characterization of `IsSampleComplexity`. -/
theorem isSampleComplexity_iff (failProb : ℕ → ℝ) (δ : ℝ) (q : ℕ) :
    IsSampleComplexity failProb δ q ↔ failProb q ≤ δ ∧ ∀ m : ℕ, failProb m ≤ δ → q ≤ m := by
  rfl

end Papers.arxiv_2211_15356
