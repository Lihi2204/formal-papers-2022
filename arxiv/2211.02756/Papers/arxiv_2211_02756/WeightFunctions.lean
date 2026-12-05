module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02756.Defs

/-!
# General Weight Functions and Master Quantum MacWilliams Identity

Formalizes Definition 6.1, concrete weight-function bridges, and Theorem 6.2 (Master Quantum
MacWilliams Identity, `\label{equation:condition}`) from Section 6 (`\label{section:macwilliams}`,
lines 691–775) of ChunJun Cao and Brad Lackey, *Quantum weight enumerators and tensor networks*
(`arXiv:2211.02756`, `enumerators_journal.tex`) under standard Lean
axioms:

* **General weight functions and unified enumerators** (Definition 6.1): `WeightFunction`,
  `IsScalarWeightFunction`, `optAdd`, `tupleWeight`, `weightMonomial`, `genEnumA`, `genEnumB`,
  `genWigner`.
* **Concrete weight-function bridges**: `shorLaflammeWeight`, `completeWeight`,
  `pauliDoubleWeight`, `refinedDoubleWeight`, `refinedDoubleEnumA`, `refinedDoubleEnumB`, and
  identification lemmas recovering `homScalarEnumA/B`, `completeEnumE/F`, and `homDoubleEnumC/D`.
* **Master Quantum MacWilliams Identity** (Theorem 6.2, `\label{equation:condition}`):
  `multiOp_four_trace`, `prod_genWigner_eq_weightMonomial_tupleWeight`, `genEnumB_eq_genEnumA`,
  `aeval_genEnumB_eq_aeval_genEnumA`, `genEnumB_eq_aeval_genEnumA`.

## Main declarations

* `Papers.«arxiv-2211.02756».WeightFunction`, `Papers.«arxiv-2211.02756».IsScalarWeightFunction`,
  `Papers.«arxiv-2211.02756».optAdd`, `Papers.«arxiv-2211.02756».tupleWeight`,
  `Papers.«arxiv-2211.02756».weightMonomial`, `Papers.«arxiv-2211.02756».genEnumA`,
  `Papers.«arxiv-2211.02756».genEnumB`, `Papers.«arxiv-2211.02756».genWigner`.
* `Papers.«arxiv-2211.02756».shorLaflammeWeight`, `Papers.«arxiv-2211.02756».completeWeight`,
  `Papers.«arxiv-2211.02756».pauliDoubleWeight`,
  `Papers.«arxiv-2211.02756».refinedDoubleWeight`,
  `Papers.«arxiv-2211.02756».refinedDoubleEnumA`,
  `Papers.«arxiv-2211.02756».refinedDoubleEnumB`.
* `Papers.«arxiv-2211.02756».genEnumB_eq_genEnumA`,
  `Papers.«arxiv-2211.02756».aeval_genEnumB_eq_aeval_genEnumA`,
  `Papers.«arxiv-2211.02756».genEnumB_eq_aeval_genEnumA`.

## Source correspondence

* `enumerators_journal.tex`: Section 6
  (`\label{section:macwilliams}`, lines 691–775, Definition 6.1 and Theorem 6.2).
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation

/-! ### 1. General weight functions, monomial evaluation, and unified enumerators -/

section WeightFunctions

/-- Weight function `ι × ι → Option (κ → ℕ)` assigning either a `κ`-indexed multiplicity tuple or
`none` (`⊥`). -/
abbrev WeightFunction (ι κ : Type*) : Type _ :=
  ι × ι → Option (κ → ℕ)

/-- A weight function is scalar if it vanishes (`none`) off the diagonal `e = e'`. -/
def IsScalarWeightFunction {ι κ : Type*} (wt : WeightFunction ι κ) : Prop :=
  ∀ e e', e ≠ e' → wt (e, e') = none

@[simp, grind =]
theorem isScalarWeightFunction_iff {ι κ : Type*} (wt : WeightFunction ι κ) :
    IsScalarWeightFunction wt ↔ ∀ e e', e ≠ e' → wt (e, e') = none :=
  Iff.rfl

/-- Off-diagonal evaluation of a scalar weight function returns `none`. -/
theorem IsScalarWeightFunction.eq_none_of_ne {ι κ : Type*} {wt : WeightFunction ι κ}
    (hwt : IsScalarWeightFunction wt) {e e' : ι} (hne : e ≠ e') : wt (e, e') = none :=
  hwt e e' hne

/-- Addition on `Option (κ → ℕ)` with `none` (`⊥`) acting as absorbing element. -/
def optAdd {κ : Type*} : Option (κ → ℕ) → Option (κ → ℕ) → Option (κ → ℕ)
  | some a, some b => some (a + b)
  | _, _ => none

@[simp]
theorem optAdd_some_some {κ : Type*} (a b : κ → ℕ) :
    optAdd (some a) (some b) = some (a + b) := by rfl

@[simp]
theorem optAdd_none_left {κ : Type*} (x : Option (κ → ℕ)) : optAdd none x = none := by
  cases x <;> rfl

@[simp]
theorem optAdd_none_right {κ : Type*} (x : Option (κ → ℕ)) : optAdd x none = none := by
  cases x <;> rfl

/-- Multi-site tuple weight summing sitewise `wt s (e s, e' s)` (`none` if any site returns
`none`). -/
def tupleWeight {σ ι κ : Type*} [Fintype σ] (wt : σ → WeightFunction ι κ) (e e' : σ → ι) :
    Option (κ → ℕ) :=
  if h : ∀ s, (wt s (e s, e' s)).isSome then
    some (fun k ↦ ∑ s : σ, (wt s (e s, e' s)).get (h s) k)
  else
    none

/-- Definitional expansion of `tupleWeight`. -/
theorem tupleWeight_def {σ ι κ : Type*} [Fintype σ]
    (wt : σ → WeightFunction ι κ) (e e' : σ → ι) :
    tupleWeight wt e e' =
      if h : ∀ s, (wt s (e s, e' s)).isSome then
        some (fun k ↦ ∑ s : σ, (wt s (e s, e' s)).get (h s) k)
      else
        none := by rfl

@[simp]
theorem tupleWeight_eq_none_iff {σ ι κ : Type*} [Fintype σ]
    (wt : σ → WeightFunction ι κ) (e e' : σ → ι) :
    tupleWeight wt e e' = none ↔ ∃ s, wt s (e s, e' s) = none := by
  rw [tupleWeight_def]
  split_ifs with h
  · simp only [false_iff, not_exists]
    intro s hs; have h1 := h s; simp [hs] at h1
  · push Not at h; rcases h with ⟨s, hs⟩
    exact ⟨fun _ ↦ ⟨s, Option.not_isSome_iff_eq_none.mp hs⟩, fun _ ↦ rfl⟩

@[simp]
theorem tupleWeight_isSome_iff {σ ι κ : Type*} [Fintype σ]
    (wt : σ → WeightFunction ι κ) (e e' : σ → ι) :
    (tupleWeight wt e e').isSome ↔ ∀ s, (wt s (e s, e' s)).isSome := by
  rw [Option.isSome_iff_ne_none, ne_eq, tupleWeight_eq_none_iff]
  simp [Option.ne_none_iff_isSome]

/-- Multi-site tuple weight of scalar weight functions vanishes off the diagonal `e = e'`. -/
theorem tupleWeight_eq_none_of_isScalar {σ ι κ : Type*} [Fintype σ]
    {wt : σ → WeightFunction ι κ} (hwt : ∀ s, IsScalarWeightFunction (wt s))
    {e e' : σ → ι} (hne : e ≠ e') :
    tupleWeight wt e e' = none := by
  rw [tupleWeight_eq_none_iff]
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
  exact ⟨s, (hwt s).eq_none_of_ne hs⟩

/-- Evaluation of a weight vector `Option (κ → ℕ)` at indeterminates `u : κ → R`:
`some a ↦ ∏ k, u k ^ a k` and `none ↦ 0`. -/
def weightMonomial {κ R : Type*} [Fintype κ] [CommSemiring R] (u : κ → R) :
    Option (κ → ℕ) → R
  | some a => ∏ k, u k ^ a k
  | none => 0

@[simp]
theorem weightMonomial_some {κ R : Type*} [Fintype κ] [CommSemiring R] (u : κ → R) (a : κ → ℕ) :
    weightMonomial u (some a) = ∏ k, u k ^ a k := by rfl

@[simp]
theorem weightMonomial_none {κ R : Type*} [Fintype κ] [CommSemiring R] (u : κ → R) :
    weightMonomial u none = 0 := by rfl

@[simp]
theorem weightMonomial_optAdd {κ R : Type*} [Fintype κ] [CommSemiring R] (u : κ → R)
    (x y : Option (κ → ℕ)) :
    weightMonomial u (optAdd x y) = weightMonomial u x * weightMonomial u y := by
  cases x <;> cases y <;> simp [Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Multiplicativity of `weightMonomial` over `tupleWeight`. -/
theorem weightMonomial_tupleWeight {σ ι κ R : Type*} [Fintype σ] [Fintype κ] [CommSemiring R]
    (u : κ → R) (wt : σ → WeightFunction ι κ) (e e' : σ → ι) :
    weightMonomial u (tupleWeight wt e e') = ∏ s : σ, weightMonomial u (wt s (e s, e' s)) := by
  rw [tupleWeight_def]
  split_ifs with h
  · rw [weightMonomial_some]
    calc ∏ k : κ, u k ^ (∑ s : σ, (wt s (e s, e' s)).get (h s) k)
        = ∏ k : κ, ∏ s : σ, u k ^ ((wt s (e s, e' s)).get (h s) k) :=
            Finset.prod_congr rfl fun k _ ↦ (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ = ∏ s : σ, ∏ k : κ, u k ^ ((wt s (e s, e' s)).get (h s) k) := Finset.prod_comm
      _ = ∏ s : σ, weightMonomial u (wt s (e s, e' s)) :=
            Finset.prod_congr rfl fun s _ ↦ by
              conv_rhs => rw [← Option.some_get (h s), weightMonomial_some]
  · rw [weightMonomial_none]; push Not at h; rcases h with ⟨s₀, hs₀⟩; symm
    exact Finset.prod_eq_zero (Finset.mem_univ s₀)
      (by rw [Option.not_isSome_iff_eq_none.mp hs₀, weightMonomial_none])

/-- Ring homomorphisms commute with `weightMonomial`. -/
theorem map_weightMonomial {F κ R S : Type*} [Fintype κ] [CommSemiring R] [CommSemiring S]
    [FunLike F R S] [RingHomClass F R S] (φ : F) (u : κ → R) (w : Option (κ → ℕ)) :
    φ (weightMonomial u w) = weightMonomial (φ ∘ u) w := by
  cases w <;> simp [map_prod, map_pow]

@[simp]
theorem aeval_weightMonomial_X {κ R : Type*} [Fintype κ] [CommSemiring R] [Algebra ℂ R]
    (Φ : κ → R) (w : Option (κ → ℕ)) :
    MvPolynomial.aeval Φ (weightMonomial (MvPolynomial.X (R := ℂ)) w) = weightMonomial Φ w := by
  rw [map_weightMonomial]; congr 1; ext k; simp

/-- Off-diagonal scalar `weightMonomial` over `tupleWeight` vanishes. -/
theorem weightMonomial_tupleWeight_eq_zero_of_ne {σ ι κ R : Type*} [Fintype σ] [Fintype κ]
    [CommSemiring R] (u : κ → R) {wt : σ → WeightFunction ι κ}
    (hwt : ∀ s, IsScalarWeightFunction (wt s)) {e e' : σ → ι} (hne : e ≠ e') :
    weightMonomial u (tupleWeight wt e e') = 0 := by
  rw [tupleWeight_eq_none_of_isScalar hwt hne, weightMonomial_none]

/-- Unified general `A`-enumerator `A(u; M₁, M₂)` associated to a tuple of weight functions
`wt`. -/
def genEnumA {σ α ι κ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype ι]
    [Fintype κ] [CommSemiring R] [Algebra ℂ R]
    (op : ι → Matrix α α ℂ) (wt : σ → WeightFunction ι κ) (u : κ → R)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : R :=
  ∑ e : σ → ι, ∑ e' : σ → ι,
    (((multiOp op e)ᴴ * M₁).trace * (multiOp op e' * M₂).trace) •
      weightMonomial u (tupleWeight wt e e')

/-- Definitional expansion of `genEnumA`. -/
theorem genEnumA_def {σ α ι κ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype ι]
    [Fintype κ] [CommSemiring R] [Algebra ℂ R]
    (op : ι → Matrix α α ℂ) (wt : σ → WeightFunction ι κ) (u : κ → R)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genEnumA op wt u M₁ M₂ =
      ∑ e : σ → ι, ∑ e' : σ → ι,
        (((multiOp op e)ᴴ * M₁).trace * (multiOp op e' * M₂).trace) •
          weightMonomial u (tupleWeight wt e e') := by rfl

/-- Unified general `B`-enumerator `B(u; M₁, M₂)` associated to a tuple of weight functions
`wt`. -/
def genEnumB {σ α ι κ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype ι]
    [Fintype κ] [CommSemiring R] [Algebra ℂ R]
    (op : ι → Matrix α α ℂ) (wt : σ → WeightFunction ι κ) (u : κ → R)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : R :=
  ∑ e : σ → ι, ∑ e' : σ → ι,
    ((multiOp op e)ᴴ * M₁ * multiOp op e' * M₂).trace •
      weightMonomial u (tupleWeight wt e e')

/-- Definitional expansion of `genEnumB`. -/
theorem genEnumB_def {σ α ι κ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype ι]
    [Fintype κ] [CommSemiring R] [Algebra ℂ R]
    (op : ι → Matrix α α ℂ) (wt : σ → WeightFunction ι κ) (u : κ → R)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genEnumB op wt u M₁ M₂ =
      ∑ e : σ → ι, ∑ e' : σ → ι,
        ((multiOp op e)ᴴ * M₁ * multiOp op e' * M₂).trace •
          weightMonomial u (tupleWeight wt e e') := by rfl

@[simp]
theorem aeval_genEnumA_X {σ α ι κ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype ι]
    [Fintype κ] [CommSemiring R] [Algebra ℂ R]
    (op : ι → Matrix α α ℂ) (wt : σ → WeightFunction ι κ) (Φ : κ → R)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    MvPolynomial.aeval Φ (genEnumA op wt (MvPolynomial.X (R := ℂ)) M₁ M₂) =
      genEnumA op wt Φ M₁ M₂ := by
  simp only [genEnumA_def, map_sum, AlgHom.map_smul_of_tower, aeval_weightMonomial_X]

@[simp]
theorem aeval_genEnumB_X {σ α ι κ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype ι]
    [Fintype κ] [CommSemiring R] [Algebra ℂ R]
    (op : ι → Matrix α α ℂ) (wt : σ → WeightFunction ι κ) (Φ : κ → R)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    MvPolynomial.aeval Φ (genEnumB op wt (MvPolynomial.X (R := ℂ)) M₁ M₂) =
      genEnumB op wt Φ M₁ M₂ := by
  simp only [genEnumB_def, map_sum, AlgHom.map_smul_of_tower, aeval_weightMonomial_X]

/-- Generalized discrete Wigner transform `f̂(d, d') = |α|⁻² ∑_{e,e'} Tr(Eᴴ D E' (D')ᴴ) f(e, e')`
from Section 6 (lines 735–736). -/
def genWigner {α ι R : Type*} [Fintype α] [Fintype ι] [CommSemiring R] [Algebra ℂ R]
    (op : ι → Matrix α α ℂ) (f : ι → ι → R) (d d' : ι) : R :=
  ∑ e : ι, ∑ e' : ι,
    (((Fintype.card α : ℂ) ^ 2)⁻¹ * ((op e)ᴴ * op d * op e' * (op d')ᴴ).trace) • f e e'

/-- Definitional expansion of `genWigner`. -/
theorem genWigner_def {α ι R : Type*} [Fintype α] [Fintype ι] [CommSemiring R] [Algebra ℂ R]
    (op : ι → Matrix α α ℂ) (f : ι → ι → R) :
    genWigner op f = fun d d' ↦
      ∑ e : ι, ∑ e' : ι,
        (((Fintype.card α : ℂ) ^ 2)⁻¹ * ((op e)ᴴ * op d * op e' * (op d')ᴴ).trace) • f e e' := by
  rfl

/-- Pointwise evaluation of `genWigner`. -/
theorem genWigner_apply {α ι R : Type*} [Fintype α] [Fintype ι] [CommSemiring R] [Algebra ℂ R]
    (op : ι → Matrix α α ℂ) (f : ι → ι → R) (d d' : ι) :
    genWigner op f d d' =
      ∑ e : ι, ∑ e' : ι,
        (((Fintype.card α : ℂ) ^ 2)⁻¹ * ((op e)ᴴ * op d * op e' * (op d')ᴴ).trace) • f e e' := by
  rfl

end WeightFunctions

/-! ### 2. Concrete weight functions and enumerator bridges -/

section ConcreteWeightFunctions

private lemma genEnumA_of_isScalar {σ α ι κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [Fintype κ] (op : ι → Matrix α α ℂ) {wt : σ → WeightFunction ι κ}
    (hwt : ∀ s, IsScalarWeightFunction (wt s)) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genEnumA op wt (MvPolynomial.X (R := ℂ)) M₁ M₂ =
      ∑ v : σ → ι, MvPolynomial.C (((multiOp op v)ᴴ * M₁).trace * (multiOp op v * M₂).trace) *
        weightMonomial (MvPolynomial.X (R := ℂ)) (tupleWeight wt v v) := by
  rw [genEnumA_def]
  refine Finset.sum_congr rfl fun v _ ↦ (Finset.sum_eq_single v
    (fun v' _ hvv' ↦ by rw [weightMonomial_tupleWeight_eq_zero_of_ne _ hwt hvv'.symm, smul_zero])
    (fun hv ↦ absurd (Finset.mem_univ v) hv)).trans ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]

private lemma genEnumB_of_isScalar {σ α ι κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [Fintype κ] (op : ι → Matrix α α ℂ) {wt : σ → WeightFunction ι κ}
    (hwt : ∀ s, IsScalarWeightFunction (wt s)) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genEnumB op wt (MvPolynomial.X (R := ℂ)) M₁ M₂ =
      ∑ v : σ → ι, MvPolynomial.C (((multiOp op v)ᴴ * M₁ * multiOp op v * M₂).trace) *
        weightMonomial (MvPolynomial.X (R := ℂ)) (tupleWeight wt v v) := by
  rw [genEnumB_def]
  refine Finset.sum_congr rfl fun v _ ↦ (Finset.sum_eq_single v
    (fun v' _ hvv' ↦ by rw [weightMonomial_tupleWeight_eq_zero_of_ne _ hwt hvv'.symm, smul_zero])
    (fun hv ↦ absurd (Finset.mem_univ v) hv)).trans ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Shor–Laflamme homogeneous weight function (`X 0 = w`, `X 1 = z`) sending `(idIdx, idIdx)` to
`(1, 0)`, `(e, e)` for `e ≠ idIdx` to `(0, 1)`, and off-diagonal pairs to `none`. -/
def shorLaflammeWeight {ι : Type*} [DecidableEq ι] (idIdx : ι) : WeightFunction ι (Fin 2)
  | (e, e') =>
    if e = e' then
      if e = idIdx then some (Pi.single 0 1) else some (Pi.single 1 1)
    else none

/-- Definitional expansion of `shorLaflammeWeight`. -/
theorem shorLaflammeWeight_def {ι : Type*} [DecidableEq ι] (idIdx : ι) (p : ι × ι) :
    shorLaflammeWeight idIdx p =
      if p.1 = p.2 then
        if p.1 = idIdx then some (Pi.single 0 1) else some (Pi.single 1 1)
      else none := by
  rcases p with ⟨e, e'⟩; rfl

/-- `shorLaflammeWeight` is a scalar weight function. -/
theorem isScalarWeightFunction_shorLaflammeWeight {ι : Type*} [DecidableEq ι] (idIdx : ι) :
    IsScalarWeightFunction (shorLaflammeWeight idIdx) := fun e e' hne ↦ by
  simp [shorLaflammeWeight_def, hne]

/-- Single-site `weightMonomial` for `shorLaflammeWeight`. -/
@[simp]
theorem weightMonomial_shorLaflammeWeight {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (idIdx : ι) (u : Fin 2 → R) (e e' : ι) :
    weightMonomial u (shorLaflammeWeight idIdx (e, e')) =
      if e = e' then (if e = idIdx then u 0 else u 1) else 0 := by
  by_cases h : e = e'
  · subst h; by_cases hid : e = idIdx <;> simp [shorLaflammeWeight_def, hid, Fin.prod_univ_two]
  · simp [shorLaflammeWeight_def, h]

/-- Multi-site diagonal `weightMonomial` for `shorLaflammeWeight` recovers
`w^{|σ| - wt(e)} z^{wt(e)}`. -/
theorem weightMonomial_tupleWeight_shorLaflammeWeight {σ ι R : Type*} [Fintype σ]
    [DecidableEq ι] [CommSemiring R] (idIdx : ι) (u : Fin 2 → R) (e : σ → ι) :
    weightMonomial u (tupleWeight (fun _ : σ ↦ shorLaflammeWeight idIdx) e e) =
      u 0 ^ (Fintype.card σ - opWeight idIdx e) * u 1 ^ opWeight idIdx e := by
  classical
  rw [weightMonomial_tupleWeight]
  simp only [weightMonomial_shorLaflammeWeight, ↓reduceIte, Finset.prod_ite, Finset.prod_const]
  have hcard : (Finset.univ.filter fun s : σ ↦ e s = idIdx).card + opWeight idIdx e =
      Fintype.card σ := by
    rw [opWeight_def, opSupport_def]
    exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun s ↦ e s = idIdx)
  rw [Nat.eq_sub_of_add_eq hcard, opWeight_def, opSupport_def]

/-- `genEnumA` over `shorLaflammeWeight` recovers `homScalarEnumA`. -/
theorem genEnumA_shorLaflammeWeight {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genEnumA op (fun _ ↦ shorLaflammeWeight idIdx) (MvPolynomial.X (R := ℂ)) M₁ M₂ =
      homScalarEnumA op idIdx M₁ M₂ := by
  rw [genEnumA_of_isScalar op (fun _ ↦ isScalarWeightFunction_shorLaflammeWeight idIdx),
    homScalarEnumA_def]
  simp_rw [weightMonomial_tupleWeight_shorLaflammeWeight, mul_assoc]

/-- `genEnumB` over `shorLaflammeWeight` recovers `homScalarEnumB`. -/
theorem genEnumB_shorLaflammeWeight {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genEnumB op (fun _ ↦ shorLaflammeWeight idIdx) (MvPolynomial.X (R := ℂ)) M₁ M₂ =
      homScalarEnumB op idIdx M₁ M₂ := by
  rw [genEnumB_of_isScalar op (fun _ ↦ isScalarWeightFunction_shorLaflammeWeight idIdx),
    homScalarEnumB_def]
  simp_rw [weightMonomial_tupleWeight_shorLaflammeWeight, mul_assoc]

/-- Complete weight function assigning `Pi.single e 1` on `(e, e)` and `none` off-diagonal. -/
def completeWeight {ι : Type*} [DecidableEq ι] : WeightFunction ι ι
  | (e, e') => if e = e' then some (Pi.single e 1) else none

/-- Definitional expansion of `completeWeight`. -/
theorem completeWeight_def {ι : Type*} [DecidableEq ι] (p : ι × ι) :
    completeWeight p = if p.1 = p.2 then some (Pi.single p.1 1) else none := by
  rcases p with ⟨e, e'⟩; rfl

/-- `completeWeight` is a scalar weight function. -/
theorem isScalarWeightFunction_completeWeight {ι : Type*} [DecidableEq ι] :
    IsScalarWeightFunction (completeWeight (ι := ι)) := fun e e' hne ↦ by
  simp [completeWeight_def, hne]

/-- Single-site `weightMonomial` for `completeWeight`. -/
@[simp]
theorem weightMonomial_completeWeight {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (u : ι → R) (e e' : ι) :
    weightMonomial u (completeWeight (e, e')) = if e = e' then u e else 0 := by
  by_cases h : e = e'
  · subst h; simp [completeWeight_def, Pi.single_apply]
  · simp [completeWeight_def, h]

/-- Multi-site diagonal `weightMonomial` for `completeWeight` recovers `∏ r, u r ^ occCount r e`.
-/
theorem weightMonomial_tupleWeight_completeWeight {σ ι R : Type*} [Fintype σ] [Fintype ι]
    [DecidableEq ι] [CommSemiring R] (u : ι → R) (e : σ → ι) :
    weightMonomial u (tupleWeight (fun _ : σ ↦ completeWeight) e e) =
      ∏ r : ι, u r ^ occCount r e := by
  rw [weightMonomial_tupleWeight]
  simp only [weightMonomial_completeWeight, ↓reduceIte]
  have h1 (s : σ) : (∏ r : ι, u r ^ (if e s = r then 1 else 0)) = u (e s) := by
    rw [Finset.prod_eq_single (e s) (fun r _ hre ↦ by simp [hre.symm])
      (fun hm ↦ absurd (Finset.mem_univ (e s)) hm)]
    simp
  calc ∏ s : σ, u (e s)
      = ∏ s : σ, ∏ r : ι, u r ^ (if e s = r then 1 else 0) :=
          Finset.prod_congr rfl fun s _ ↦ (h1 s).symm
    _ = ∏ r : ι, ∏ s : σ, u r ^ (if e s = r then 1 else 0) := Finset.prod_comm
    _ = ∏ r : ι, u r ^ occCount r e := Finset.prod_congr rfl fun r _ ↦ by
          rw [Finset.prod_pow_eq_pow_sum, occCount_def, Finset.card_filter]

/-- `genEnumA` over `completeWeight` recovers `completeEnumE`. -/
theorem genEnumA_completeWeight {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genEnumA op (fun _ ↦ completeWeight) (MvPolynomial.X (R := ℂ)) M₁ M₂ =
      completeEnumE op M₁ M₂ := by
  rw [genEnumA_of_isScalar op (fun _ ↦ isScalarWeightFunction_completeWeight), completeEnumE_def]
  simp_rw [weightMonomial_tupleWeight_completeWeight]

/-- `genEnumB` over `completeWeight` recovers `completeEnumF`. -/
theorem genEnumB_completeWeight {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genEnumB op (fun _ ↦ completeWeight) (MvPolynomial.X (R := ℂ)) M₁ M₂ =
      completeEnumF op M₁ M₂ := by
  rw [genEnumB_of_isScalar op (fun _ ↦ isScalarWeightFunction_completeWeight), completeEnumF_def]
  simp_rw [weightMonomial_tupleWeight_completeWeight]

/-- Homogeneous double Pauli weight function (`X 0 = w`, `X 1 = x`, `X 2 = y`, `X 3 = z`) for
product index `κ₁ × κ₂` relative to `(z₁, z₂)`. -/
def pauliDoubleWeight {κ₁ κ₂ : Type*} [DecidableEq κ₁] [DecidableEq κ₂] (z₁ : κ₁) (z₂ : κ₂) :
    WeightFunction (κ₁ × κ₂) (Fin 4)
  | (p, p') =>
    if p = p' then
      some fun k : Fin 4 ↦
        match k with
        | 0 => if p.2 = z₂ then 1 else 0
        | 1 => if p.1 ≠ z₁ then 1 else 0
        | 2 => if p.1 = z₁ then 1 else 0
        | 3 => if p.2 ≠ z₂ then 1 else 0
    else none

/-- Definitional expansion of `pauliDoubleWeight`. -/
theorem pauliDoubleWeight_def {κ₁ κ₂ : Type*} [DecidableEq κ₁] [DecidableEq κ₂]
    (z₁ : κ₁) (z₂ : κ₂) (q : (κ₁ × κ₂) × (κ₁ × κ₂)) :
    pauliDoubleWeight z₁ z₂ q =
      if q.1 = q.2 then
        some fun k : Fin 4 ↦
          match k with
          | 0 => if q.1.2 = z₂ then 1 else 0
          | 1 => if q.1.1 ≠ z₁ then 1 else 0
          | 2 => if q.1.1 = z₁ then 1 else 0
          | 3 => if q.1.2 ≠ z₂ then 1 else 0
      else none := by
  rcases q with ⟨p, p'⟩; rfl

/-- `pauliDoubleWeight` is a scalar weight function. -/
theorem isScalarWeightFunction_pauliDoubleWeight {κ₁ κ₂ : Type*} [DecidableEq κ₁] [DecidableEq κ₂]
    (z₁ : κ₁) (z₂ : κ₂) :
    IsScalarWeightFunction (pauliDoubleWeight z₁ z₂) := fun p p' hne ↦ by
  simp [pauliDoubleWeight_def, hne]

/-- Single-site `weightMonomial` for `pauliDoubleWeight`. -/
@[simp]
theorem weightMonomial_pauliDoubleWeight {κ₁ κ₂ R : Type*} [DecidableEq κ₁] [DecidableEq κ₂]
    [CommSemiring R] (z₁ : κ₁) (z₂ : κ₂) (u : Fin 4 → R) (p p' : κ₁ × κ₂) :
    weightMonomial u (pauliDoubleWeight z₁ z₂ (p, p')) =
      if p = p' then (if p.2 = z₂ then u 0 else u 3) * (if p.1 = z₁ then u 2 else u 1)
      else 0 := by
  by_cases h : p = p'
  · subst h
    rw [pauliDoubleWeight_def, ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0),
      weightMonomial_some, Fin.prod_univ_four]
    by_cases h1 : p.1 = z₁ <;> by_cases h2 : p.2 = z₂ <;> simp [h1, h2] <;> ring
  · simp [pauliDoubleWeight_def, h]

/-- Multi-site diagonal `weightMonomial` for `pauliDoubleWeight` recovers the bidegree-`(n, n)`
monomial `w^{n - wt_Z} x^{wt_X} y^{n - wt_X} z^{wt_Z}`. -/
theorem weightMonomial_tupleWeight_pauliDoubleWeight {σ κ₁ κ₂ R : Type*} [Fintype σ]
    [DecidableEq κ₁] [DecidableEq κ₂] [CommSemiring R]
    (z₁ : κ₁) (z₂ : κ₂) (u : Fin 4 → R) (v : σ → κ₁ × κ₂) :
    weightMonomial u (tupleWeight (fun _ : σ ↦ pauliDoubleWeight z₁ z₂) v v) =
      u 0 ^ (Fintype.card σ - pauliWeightZ z₂ v) * u 1 ^ pauliWeightX z₁ v *
        u 2 ^ (Fintype.card σ - pauliWeightX z₁ v) * u 3 ^ pauliWeightZ z₂ v := by
  classical
  rw [weightMonomial_tupleWeight]
  simp only [weightMonomial_pauliDoubleWeight, ↓reduceIte, Finset.prod_mul_distrib,
    Finset.prod_ite, Finset.prod_const]
  have hZ : (Finset.univ.filter fun s : σ ↦ (v s).2 = z₂).card + pauliWeightZ z₂ v =
      Fintype.card σ := by
    rw [pauliWeightZ_def]
    exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun s ↦ (v s).2 = z₂)
  have hX : (Finset.univ.filter fun s : σ ↦ (v s).1 = z₁).card + pauliWeightX z₁ v =
      Fintype.card σ := by
    rw [pauliWeightX_def]
    exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun s ↦ (v s).1 = z₁)
  rw [Nat.eq_sub_of_add_eq hZ, Nat.eq_sub_of_add_eq hX, pauliWeightZ_def, pauliWeightX_def]
  ring

/-- `genEnumA` over `pauliDoubleWeight` recovers `homDoubleEnumC`. -/
theorem genEnumA_pauliDoubleWeight {σ α κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (op : κ₁ × κ₂ → Matrix α α ℂ) (z₁ : κ₁) (z₂ : κ₂)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genEnumA op (fun _ ↦ pauliDoubleWeight z₁ z₂) (MvPolynomial.X (R := ℂ)) M₁ M₂ =
      homDoubleEnumC op z₁ z₂ M₁ M₂ := by
  rw [genEnumA_of_isScalar op (fun _ ↦ isScalarWeightFunction_pauliDoubleWeight z₁ z₂),
    homDoubleEnumC_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [weightMonomial_tupleWeight_pauliDoubleWeight]; ring

/-- `genEnumB` over `pauliDoubleWeight` recovers `homDoubleEnumD`. -/
theorem genEnumB_pauliDoubleWeight {σ α κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (op : κ₁ × κ₂ → Matrix α α ℂ) (z₁ : κ₁) (z₂ : κ₂)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genEnumB op (fun _ ↦ pauliDoubleWeight z₁ z₂) (MvPolynomial.X (R := ℂ)) M₁ M₂ =
      homDoubleEnumD op z₁ z₂ M₁ M₂ := by
  rw [genEnumB_of_isScalar op (fun _ ↦ isScalarWeightFunction_pauliDoubleWeight z₁ z₂),
    homDoubleEnumD_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [weightMonomial_tupleWeight_pauliDoubleWeight]; ring

/-- Refined double weight function (`Sum.inl a = x_a`, `Sum.inr b = z_b`) assigning `x_a z_b` on
diagonal `((a, b), (a, b))` and `none` otherwise (Section 6, lines 810–812). -/
def refinedDoubleWeight (κ₁ κ₂ : Type*) [DecidableEq κ₁] [DecidableEq κ₂] :
    WeightFunction (κ₁ × κ₂) (κ₁ ⊕ κ₂)
  | (p, p') =>
    if p = p' then
      some fun k : κ₁ ⊕ κ₂ ↦
        match k with
        | Sum.inl a => if p.1 = a then 1 else 0
        | Sum.inr b => if p.2 = b then 1 else 0
    else none

/-- Definitional expansion of `refinedDoubleWeight`. -/
theorem refinedDoubleWeight_def (κ₁ κ₂ : Type*) [DecidableEq κ₁] [DecidableEq κ₂]
    (q : (κ₁ × κ₂) × (κ₁ × κ₂)) :
    refinedDoubleWeight κ₁ κ₂ q =
      if q.1 = q.2 then
        some fun k : κ₁ ⊕ κ₂ ↦
          match k with
          | Sum.inl a => if q.1.1 = a then 1 else 0
          | Sum.inr b => if q.1.2 = b then 1 else 0
      else none := by
  rcases q with ⟨p, p'⟩; rfl

/-- `refinedDoubleWeight` is a scalar weight function. -/
theorem isScalarWeightFunction_refinedDoubleWeight (κ₁ κ₂ : Type*)
    [DecidableEq κ₁] [DecidableEq κ₂] :
    IsScalarWeightFunction (refinedDoubleWeight κ₁ κ₂) := fun p p' hne ↦ by
  simp [refinedDoubleWeight_def, hne]

/-- Single-site `weightMonomial` for `refinedDoubleWeight`. -/
@[simp]
theorem weightMonomial_refinedDoubleWeight {κ₁ κ₂ R : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [DecidableEq κ₂] [CommSemiring R] (u : κ₁ ⊕ κ₂ → R) (p p' : κ₁ × κ₂) :
    weightMonomial u (refinedDoubleWeight κ₁ κ₂ (p, p')) =
      if p = p' then u (Sum.inl p.1) * u (Sum.inr p.2) else 0 := by
  by_cases h : p = p'
  · subst h; simp [refinedDoubleWeight_def, Fintype.prod_sum_type]
  · simp [refinedDoubleWeight_def, h]

/-- Refined double `A`-enumerator over `κ₁ ⊕ κ₂` (`Sum.inl a = x_a`, `Sum.inr b = z_b`). -/
def refinedDoubleEnumA {σ α κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype κ₁] [Fintype κ₂]
    (op : κ₁ × κ₂ → Matrix α α ℂ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    MvPolynomial (κ₁ ⊕ κ₂) ℂ :=
  ∑ v : σ → κ₁ × κ₂,
    MvPolynomial.C (((multiOp op v)ᴴ * M₁).trace * (multiOp op v * M₂).trace) *
      ∏ s : σ, MvPolynomial.X (Sum.inl (v s).1) * MvPolynomial.X (Sum.inr (v s).2)

/-- Definitional expansion of `refinedDoubleEnumA`. -/
theorem refinedDoubleEnumA_def {σ α κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype κ₁] [Fintype κ₂]
    (op : κ₁ × κ₂ → Matrix α α ℂ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    refinedDoubleEnumA op M₁ M₂ =
      ∑ v : σ → κ₁ × κ₂,
        MvPolynomial.C (((multiOp op v)ᴴ * M₁).trace * (multiOp op v * M₂).trace) *
          ∏ s : σ, MvPolynomial.X (Sum.inl (v s).1) * MvPolynomial.X (Sum.inr (v s).2) := by rfl

/-- Refined double `B`-enumerator over `κ₁ ⊕ κ₂` (`Sum.inl a = x_a`, `Sum.inr b = z_b`). -/
def refinedDoubleEnumB {σ α κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype κ₁] [Fintype κ₂]
    (op : κ₁ × κ₂ → Matrix α α ℂ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    MvPolynomial (κ₁ ⊕ κ₂) ℂ :=
  ∑ v : σ → κ₁ × κ₂,
    MvPolynomial.C (((multiOp op v)ᴴ * M₁ * multiOp op v * M₂).trace) *
      ∏ s : σ, MvPolynomial.X (Sum.inl (v s).1) * MvPolynomial.X (Sum.inr (v s).2)

/-- Definitional expansion of `refinedDoubleEnumB`. -/
theorem refinedDoubleEnumB_def {σ α κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype κ₁] [Fintype κ₂]
    (op : κ₁ × κ₂ → Matrix α α ℂ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    refinedDoubleEnumB op M₁ M₂ =
      ∑ v : σ → κ₁ × κ₂,
        MvPolynomial.C (((multiOp op v)ᴴ * M₁ * multiOp op v * M₂).trace) *
          ∏ s : σ, MvPolynomial.X (Sum.inl (v s).1) * MvPolynomial.X (Sum.inr (v s).2) := by rfl

/-- `genEnumA` over `refinedDoubleWeight` recovers `refinedDoubleEnumA`. -/
theorem genEnumA_refinedDoubleWeight {σ α κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (op : κ₁ × κ₂ → Matrix α α ℂ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genEnumA op (fun _ ↦ refinedDoubleWeight κ₁ κ₂) (MvPolynomial.X (R := ℂ)) M₁ M₂ =
      refinedDoubleEnumA op M₁ M₂ := by
  rw [genEnumA_of_isScalar op (fun _ ↦ isScalarWeightFunction_refinedDoubleWeight κ₁ κ₂),
    refinedDoubleEnumA_def]
  simp only [weightMonomial_tupleWeight, weightMonomial_refinedDoubleWeight, ↓reduceIte]

/-- `genEnumB` over `refinedDoubleWeight` recovers `refinedDoubleEnumB`. -/
theorem genEnumB_refinedDoubleWeight {σ α κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (op : κ₁ × κ₂ → Matrix α α ℂ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genEnumB op (fun _ ↦ refinedDoubleWeight κ₁ κ₂) (MvPolynomial.X (R := ℂ)) M₁ M₂ =
      refinedDoubleEnumB op M₁ M₂ := by
  rw [genEnumB_of_isScalar op (fun _ ↦ isScalarWeightFunction_refinedDoubleWeight κ₁ κ₂),
    refinedDoubleEnumB_def]
  simp only [weightMonomial_tupleWeight, weightMonomial_refinedDoubleWeight, ↓reduceIte]

end ConcreteWeightFunctions

/-! ### 3. Theorem 6.2: Master Quantum MacWilliams Identity -/

section MasterMacWilliams

private lemma prod_smul_prod {σ R : Type*} [Fintype σ] [CommSemiring R] [Algebra ℂ R]
    (a : σ → ℂ) (b : σ → R) :
    (∏ s : σ, a s) • (∏ s : σ, b s) = ∏ s : σ, a s • b s := by
  simp_rw [Algebra.smul_def, map_prod, Finset.prod_mul_distrib]

private lemma inv_sq_card_fun {τ α : Type*} [Fintype τ] [DecidableEq τ] [Fintype α] :
    (((Fintype.card (τ → α) : ℂ) ^ 2)⁻¹) = ∏ _ : τ, ((Fintype.card α : ℂ) ^ 2)⁻¹ := by
  rw [Fintype.card_fun, Nat.cast_pow, ← pow_mul, mul_comm, pow_mul, ← inv_pow,
    Finset.prod_const, Finset.card_univ]

/-- Trace of a four-fold product of `multiOp` tensors factorizes sitewise over `τ`. -/
theorem multiOp_four_trace {τ α ι : Type*} [Fintype τ] [DecidableEq τ] [Fintype α]
    (op : ι → Matrix α α ℂ) (e d e' d' : τ → ι) :
    ((multiOp op e)ᴴ * multiOp op d * multiOp op e' * (multiOp op d')ᴴ).trace =
      ∏ s : τ, ((op (e s))ᴴ * op (d s) * op (e' s) * (op (d' s))ᴴ).trace := by
  rw [multiOp_conjTranspose, multiOp_conjTranspose, multiOp_def, multiOp_def,
    Matrix.piKronecker_mul, Matrix.piKronecker_mul, Matrix.piKronecker_mul,
    Matrix.trace_piKronecker]

private def pairFunEquiv {τ ι : Type*} : (τ → ι) × (τ → ι) ≃ (τ → ι × ι) where
  toFun p s := (p.1 s, p.2 s)
  invFun f := (fun s ↦ (f s).1, fun s ↦ (f s).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Multi-site Wigner transform of `tupleWeight` factorizes into the product of single-site
generalized Wigner transforms, yielding `weightMonomial Φ (tupleWeight wt d d')` under
`\label{equation:condition}`. -/
theorem prod_genWigner_eq_weightMonomial_tupleWeight
    {τ α ι κ R : Type*} [Fintype τ] [DecidableEq τ] [Fintype α] [Fintype ι] [Fintype κ]
    [CommSemiring R] [Algebra ℂ R]
    (op : ι → Matrix α α ℂ) (wt : τ → WeightFunction ι κ) (u Φ : κ → R)
    (hcond : ∀ s : τ, ∀ d d' : ι,
      weightMonomial Φ (wt s (d, d')) =
        genWigner op (fun e e' ↦ weightMonomial u (wt s (e, e'))) d d')
    (d d' : τ → ι) :
    ∑ e : τ → ι, ∑ e' : τ → ι,
      (((Fintype.card (τ → α) : ℂ) ^ 2)⁻¹ *
        ((multiOp op e)ᴴ * multiOp op d * multiOp op e' * (multiOp op d')ᴴ).trace) •
        weightMonomial u (tupleWeight wt e e') =
      weightMonomial Φ (tupleWeight wt d d') := by
  have hswap :
      (∑ e : τ → ι, ∑ e' : τ → ι,
        (((Fintype.card (τ → α) : ℂ) ^ 2)⁻¹ *
          ((multiOp op e)ᴴ * multiOp op d * multiOp op e' * (multiOp op d')ᴴ).trace) •
          weightMonomial u (tupleWeight wt e e')) =
        ∑ p : τ → ι × ι, ∏ s : τ,
          (((Fintype.card α : ℂ) ^ 2)⁻¹ *
            ((op (p s).1)ᴴ * op (d s) * op (p s).2 * (op (d' s))ᴴ).trace) •
            weightMonomial u (wt s ((p s).1, (p s).2)) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv pairFunEquiv _ _ fun p ↦ ?_
    rw [inv_sq_card_fun, multiOp_four_trace, ← Finset.prod_mul_distrib,
      weightMonomial_tupleWeight, prod_smul_prod]
    rfl
  rw [hswap, ← Fintype.prod_sum (fun s (x : ι × ι) ↦
    (((Fintype.card α : ℂ) ^ 2)⁻¹ *
      ((op x.1)ᴴ * op (d s) * op x.2 * (op (d' s))ᴴ).trace) •
      weightMonomial u (wt s (x.1, x.2))), weightMonomial_tupleWeight]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type]; exact (hcond s (d s) (d' s)).symm

/-- **Theorem 6.2 (Master Quantum MacWilliams Identity)**: for any unitary basis `op` and weight
functions `wt` whose generalized Wigner transform satisfies `\label{equation:condition}` via `Φ`,
`genEnumB op wt u M₁ M₂ = genEnumA op wt Φ M₁ M₂`. -/
theorem genEnumB_eq_genEnumA {σ α ι κ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [DecidableEq α] [Fintype ι] [Fintype κ] [CommSemiring R] [Algebra ℂ R]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (wt : σ → WeightFunction ι κ) (u Φ : κ → R)
    (hcond : ∀ s : σ, ∀ d d' : ι,
      weightMonomial Φ (wt s (d, d')) =
        genWigner op (fun e e' ↦ weightMonomial u (wt s (e, e'))) d d')
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genEnumB op wt u M₁ M₂ = genEnumA op wt Φ M₁ M₂ := by
  have hBm : IsUnitaryBasis (multiOp (σ := σ) op) (fun _ ↦ idIdx) := isUnitaryBasis_multiOp hB
  have hM₁ := hBm.matrix_eq_inv_card_smul_sum_trace M₁
  have hM₂ := hBm.matrix_eq_inv_card_smul_sum_trace_conjTranspose M₂
  have htrace (e e' : σ → ι) :
      ((multiOp op e)ᴴ * M₁ * multiOp op e' * M₂).trace =
        ∑ d : σ → ι, ∑ d' : σ → ι,
          (((multiOp op d)ᴴ * M₁).trace * (multiOp op d' * M₂).trace) *
            (((Fintype.card (σ → α) : ℂ) ^ 2)⁻¹ *
              ((multiOp op e)ᴴ * multiOp op d * multiOp op e' * (multiOp op d')ᴴ).trace) := by
    conv_lhs => rw [hM₁, hM₂]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [sq, mul_inv]; ring
  rw [genEnumB_def, genEnumA_def]
  simp_rw [htrace, Finset.sum_smul]
  have hsplit : ∀ (c k : ℂ) (x : R), (c * k) • x = c • (k • x) := mul_smul
  conv_lhs => arg 2; ext e; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  conv_lhs => arg 2; ext e; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d' _ ↦ ?_
  simp_rw [hsplit (((multiOp op d)ᴴ * M₁).trace * (multiOp op d' * M₂).trace), ← Finset.smul_sum]
  rw [prod_genWigner_eq_weightMonomial_tupleWeight op wt u Φ hcond d d']

/-- `MvPolynomial.aeval` formulation of Theorem 6.2 mapping `genEnumB` and `genEnumA` into an
arbitrary `ℂ`-algebra `R`. -/
theorem aeval_genEnumB_eq_aeval_genEnumA {σ α ι κ R : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [Fintype κ] [CommSemiring R] [Algebra ℂ R]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (wt : σ → WeightFunction ι κ) (u Φ : κ → R)
    (hcond : ∀ s : σ, ∀ d d' : ι,
      weightMonomial Φ (wt s (d, d')) =
        genWigner op (fun e e' ↦ weightMonomial u (wt s (e, e'))) d d')
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    MvPolynomial.aeval u (genEnumB op wt (MvPolynomial.X (R := ℂ)) M₁ M₂) =
      MvPolynomial.aeval Φ (genEnumA op wt (MvPolynomial.X (R := ℂ)) M₁ M₂) := by
  rw [aeval_genEnumB_X, aeval_genEnumA_X]
  exact genEnumB_eq_genEnumA hB wt u Φ hcond M₁ M₂

/-- Polynomial substitution form of Theorem 6.2 (`B(u; M₁, M₂) = A(Φ(u); M₁, M₂)`). -/
theorem genEnumB_eq_aeval_genEnumA {σ α ι κ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [Fintype κ]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (wt : σ → WeightFunction ι κ) (Φ : κ → MvPolynomial κ ℂ)
    (hcond : ∀ s : σ, ∀ d d' : ι,
      weightMonomial Φ (wt s (d, d')) =
        genWigner op (fun e e' ↦ weightMonomial (MvPolynomial.X (R := ℂ)) (wt s (e, e'))) d d')
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genEnumB op wt (MvPolynomial.X (R := ℂ)) M₁ M₂ =
      MvPolynomial.aeval Φ (genEnumA op wt (MvPolynomial.X (R := ℂ)) M₁ M₂) := by
  rw [aeval_genEnumA_X]
  exact genEnumB_eq_genEnumA hB wt MvPolynomial.X Φ hcond M₁ M₂

end MasterMacWilliams

end Papers.arxiv_2211_02756
