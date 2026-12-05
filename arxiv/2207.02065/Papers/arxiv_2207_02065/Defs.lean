module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ameer Jaber, "On $\phi$-$\delta$-S-primary
   ideals of commutative rings", arXiv:2207.02065, https://arxiv.org/abs/2207.02065. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.Ideal.Operations

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions and Examples of $\phi$-$\delta$-$S$-Primary Ideals

This module formalizes the foundational definitions, order relations, standard constructions, and
finite ring examples from Section 2 of Ameer Jaber, *On $\phi$-$\delta$-$S$-primary ideals of
Commutative rings* (`arXiv:2207.02065`).

## Main declarations

* `IdealExpansion`, `IdealReduction`, `IdealReductionWithEmpty`: expansion and reduction
  functions on `Ideal R` (Definition 2.1).
* `IsDeltaSPrimary`, `IsDeltaSPrimaryAny`, `IsPhiDeltaSPrimary`, `IsPhiDeltaSPrimaryAny`,
  `IsPhiDeltaSPrimaryWithEmpty`: $\delta$-$S$-primary and $\phi$-$\delta$-$S$-primary ideals
  associated to $s \in S$ (Definition 2.2), together with their classical specializations
  (`IsPhiDeltaPrimary`, `IsDeltaPrimary`, `IsPhiSPrime`, `IsSPrime`, `IsWeaklySPrime`,
  `IsWeaklyPrime`, `IsPhiSPrimary`, `IsSPrimary`, `IsWeaklySPrimary`, `IsAlmostSPrimary`,
  `IsNAlmostPrimary`, `IsWeaklyPrimary`).
* `idExpansion`, `radicalExpansion`, `addIdealExpansion`, `colonIdealExpansion`, `supExpansion`,
  `infExpansion`, `iInfExpansion`, `compExpansion`: the eight expansion constructions of
  Example 2.3.
* `emptyReduction`, `botReduction`, `twoReduction`, `powReduction`, `omegaReduction`,
  `idReduction`: the six reduction constructions and ordering chain of Example 2.4.
* `IsPhiDeltaSPrimary.mono_expansion`, `IsPhiSPrime.isPhiDeltaSPrimary`,
  `IsPhiDeltaSPrimary.mono_reduction`, `IsDeltaSPrimary.isPhiDeltaSPrimary`: monotonicity
  implications of Remark 2.5.
* `example_2_6_1`, `example_2_6_2`, `example_2_9`: separating examples in $\mathbb{Z}/12\mathbb{Z}$
  and $\mathbb{Z}/80\mathbb{Z}$ (Examples 2.6 and 2.9).

## Source correspondence

* `main.tex` (lines 38–94): Definition 2.1, Definition 2.2,
  Example 2.3, Example 2.4, Remark 2.5, Example 2.6 (`\label{2amr-21}`), and Example 2.9
  (`\label{2amr-22}`).
-/

namespace Papers.arxiv_2207_02065

@[expose] public section

/-! ### Expansion and Reduction Functions (Definition 2.1) -/

/-- Definition 2.1(1): An expansion function of ideals of a commutative semiring `R` is a
monotone map `δ : Ideal R → Ideal R` satisfying `I ≤ δ I` for every ideal `I` of `R`. -/
@[ext]
structure IdealExpansion (R : Type*) [CommSemiring R] where
  /-- The underlying map on ideals of `R`. -/
  toFun : Ideal R → Ideal R
  /-- Every ideal `I` is contained in `δ I`. -/
  le_apply : ∀ I : Ideal R, I ≤ toFun I
  /-- `δ` preserves inclusion of ideals. -/
  monotone : Monotone toFun

/-- Definition 2.1(2): A reduction function of ideals of a commutative semiring `R` is a
monotone map `φ : Ideal R → Ideal R` satisfying `φ I ≤ I` for every ideal `I` of `R`. -/
@[ext]
structure IdealReduction (R : Type*) [CommSemiring R] where
  /-- The underlying map on ideals of `R`. -/
  toFun : Ideal R → Ideal R
  /-- Every ideal `I` contains `φ I`. -/
  apply_le : ∀ I : Ideal R, toFun I ≤ I
  /-- `φ` preserves inclusion of ideals. -/
  monotone : Monotone toFun

/-- Generalized reduction function `φ : Ideal R → Ideal R ∪ {⊥}` allowing `φ I = ⊥` (representing
the empty set `∅`) as in Example 2.4(1) and Example 2.6(1). -/
@[ext]
structure IdealReductionWithEmpty (R : Type*) [CommSemiring R] where
  /-- The underlying map sending an ideal to an ideal or `⊥` (representing `∅`). -/
  toFun : Ideal R → WithBot (Ideal R)
  /-- Every ideal `I` contains `φ I` (with `⊥ ≤ ↑I`). -/
  apply_le : ∀ I : Ideal R, toFun I ≤ (I : WithBot (Ideal R))
  /-- `φ` preserves inclusion of ideals. -/
  monotone : Monotone toFun

section BasicAPI

variable {R : Type*} [CommSemiring R]

instance : CoeFun (IdealExpansion R) (fun _ ↦ Ideal R → Ideal R) where
  coe := IdealExpansion.toFun

instance : CoeFun (IdealReduction R) (fun _ ↦ Ideal R → Ideal R) where
  coe := IdealReduction.toFun

instance : CoeFun (IdealReductionWithEmpty R) (fun _ ↦ Ideal R → WithBot (Ideal R)) where
  coe := IdealReductionWithEmpty.toFun

@[simp]
lemma IdealExpansion.coe_mk (f : Ideal R → Ideal R) (hle : ∀ I, I ≤ f I) (hmono : Monotone f) :
    ((⟨f, hle, hmono⟩ : IdealExpansion R) : Ideal R → Ideal R) = f :=
  rfl

@[simp]
lemma IdealReduction.coe_mk (f : Ideal R → Ideal R) (hle : ∀ I, f I ≤ I) (hmono : Monotone f) :
    ((⟨f, hle, hmono⟩ : IdealReduction R) : Ideal R → Ideal R) = f :=
  rfl

@[simp]
lemma IdealReductionWithEmpty.coe_mk (f : Ideal R → WithBot (Ideal R))
    (hle : ∀ I, f I ≤ (I : WithBot (Ideal R))) (hmono : Monotone f) :
    ((⟨f, hle, hmono⟩ : IdealReductionWithEmpty R) : Ideal R → WithBot (Ideal R)) = f :=
  rfl

instance : PartialOrder (IdealExpansion R) :=
  PartialOrder.lift IdealExpansion.toFun fun _ _ h ↦ IdealExpansion.ext h

instance : PartialOrder (IdealReduction R) :=
  PartialOrder.lift IdealReduction.toFun fun _ _ h ↦ IdealReduction.ext h

instance : PartialOrder (IdealReductionWithEmpty R) :=
  PartialOrder.lift IdealReductionWithEmpty.toFun fun _ _ h ↦ IdealReductionWithEmpty.ext h

lemma IdealExpansion.le_def {δ₁ δ₂ : IdealExpansion R} :
    δ₁ ≤ δ₂ ↔ ∀ I : Ideal R, δ₁ I ≤ δ₂ I :=
  Iff.rfl

lemma IdealReduction.le_def {φ₁ φ₂ : IdealReduction R} :
    φ₁ ≤ φ₂ ↔ ∀ I : Ideal R, φ₁ I ≤ φ₂ I :=
  Iff.rfl

lemma IdealReductionWithEmpty.le_def {φ₁ φ₂ : IdealReductionWithEmpty R} :
    φ₁ ≤ φ₂ ↔ ∀ I : Ideal R, φ₁ I ≤ φ₂ I :=
  Iff.rfl

/-- Embed an ideal-valued reduction `φ : IdealReduction R` into `IdealReductionWithEmpty R`. -/
def IdealReduction.toWithBot (φ : IdealReduction R) : IdealReductionWithEmpty R where
  toFun I := (φ I : WithBot (Ideal R))
  apply_le I := WithBot.coe_le_coe.mpr (φ.apply_le I)
  monotone _ _ hIJ := WithBot.coe_le_coe.mpr (φ.monotone hIJ)

@[simp]
lemma IdealReduction.toWithBot_apply (φ : IdealReduction R) (I : Ideal R) :
    φ.toWithBot I = (φ I : WithBot (Ideal R)) :=
  rfl

end BasicAPI

/-! ### $\delta$-$S$-Primary and $\phi$-$\delta$-$S$-Primary Ideals (Definition 2.2) -/

section PrimaryDefs

variable {R : Type*} [CommRing R]

/-- Definition 2.2(1): A proper ideal `I` of `R` satisfying `Disjoint I S` is a
`δ`-`S`-primary ideal of `R` associated to `s ∈ S` if whenever `a * b ∈ I`, then `s * a ∈ I` or
`s * b ∈ δ I` for all `a, b ∈ R`. -/
def IsDeltaSPrimary (δ : IdealExpansion R) (S : Submonoid R) (s : R) (I : Ideal R) : Prop :=
  s ∈ S ∧ I ≠ ⊤ ∧ Disjoint (I : Set R) (S : Set R) ∧
    ∀ {a b : R}, a * b ∈ I → s * a ∈ I ∨ s * b ∈ δ I

/-- Existential form of Definition 2.2(1): `I` is a `δ`-`S`-primary ideal of `R` if it is
`δ`-`S`-primary associated to some `s ∈ S`. -/
def IsDeltaSPrimaryAny (δ : IdealExpansion R) (S : Submonoid R) (I : Ideal R) : Prop :=
  ∃ s : R, IsDeltaSPrimary δ S s I

/-- Definition 2.2(2): A proper ideal `I` of `R` satisfying `Disjoint I S` is a
`φ`-`δ`-`S`-primary ideal of `R` associated to `s ∈ S` if whenever `a * b ∈ I` and `a * b ∉ φ I`,
then `s * a ∈ I` or `s * b ∈ δ I` for all `a, b ∈ R`. -/
def IsPhiDeltaSPrimary (φ : IdealReduction R) (δ : IdealExpansion R) (S : Submonoid R)
    (s : R) (I : Ideal R) : Prop :=
  s ∈ S ∧ I ≠ ⊤ ∧ Disjoint (I : Set R) (S : Set R) ∧
    ∀ {a b : R}, a * b ∈ I → a * b ∉ φ I → s * a ∈ I ∨ s * b ∈ δ I

/-- Existential form of Definition 2.2(2): `I` is a `φ`-`δ`-`S`-primary ideal of `R` if it is
`φ`-`δ`-`S`-primary associated to some `s ∈ S`. -/
def IsPhiDeltaSPrimaryAny (φ : IdealReduction R) (δ : IdealExpansion R) (S : Submonoid R)
    (I : Ideal R) : Prop :=
  ∃ s : R, IsPhiDeltaSPrimary φ δ S s I

/-- Variant of Definition 2.2(2) for `φ : IdealReductionWithEmpty R`, where `φ I = ⊥` represents
`φ(I) = ∅`. -/
def IsPhiDeltaSPrimaryWithEmpty (φ : IdealReductionWithEmpty R) (δ : IdealExpansion R)
    (S : Submonoid R) (s : R) (I : Ideal R) : Prop :=
  s ∈ S ∧ I ≠ ⊤ ∧ Disjoint (I : Set R) (S : Set R) ∧
    ∀ {a b : R}, a * b ∈ I → (∀ K : Ideal R, φ I = (K : WithBot (Ideal R)) → a * b ∉ K) →
      s * a ∈ I ∨ s * b ∈ δ I

lemma isPhiDeltaSPrimaryWithEmpty_toWithBot_iff (φ : IdealReduction R) (δ : IdealExpansion R)
    (S : Submonoid R) (s : R) (I : Ideal R) :
    IsPhiDeltaSPrimaryWithEmpty φ.toWithBot δ S s I ↔ IsPhiDeltaSPrimary φ δ S s I := by
  simp [IsPhiDeltaSPrimaryWithEmpty, IsPhiDeltaSPrimary]

/-- `I` is a `φ`-`δ`-primary ideal of `R` (the specialization `S = {1}`, i.e. `S = ⊥`). -/
def IsPhiDeltaPrimary (φ : IdealReduction R) (δ : IdealExpansion R) (I : Ideal R) : Prop :=
  IsPhiDeltaSPrimary φ δ ⊥ 1 I

/-- `I` is a `δ`-primary ideal of `R` (the specialization `S = {1}` of Definition 2.2(1)). -/
def IsDeltaPrimary (δ : IdealExpansion R) (I : Ideal R) : Prop :=
  IsDeltaSPrimary δ ⊥ 1 I

end PrimaryDefs

/-! ### Standard Expansion and Reduction Constructions (Examples 2.3 and 2.4) -/

section StandardExamples

variable {R : Type*} [CommRing R]

/-- Example 2.3(1): The identity expansion function `δ₀(I) = I`. -/
def idExpansion : IdealExpansion R where
  toFun I := I
  le_apply _ := le_rfl
  monotone _ _ h := h

@[simp]
lemma idExpansion_apply (I : Ideal R) : (idExpansion : IdealExpansion R) I = I :=
  rfl

/-- Example 2.3(2): The radical expansion function `δ₁(I) = √I`. -/
def radicalExpansion : IdealExpansion R where
  toFun I := I.radical
  le_apply _ := Ideal.le_radical
  monotone _ _ h := Ideal.radical_mono h

@[simp]
lemma radicalExpansion_apply (I : Ideal R) : (radicalExpansion : IdealExpansion R) I = I.radical :=
  rfl

/-- Example 2.3(3): The sum expansion function `δ(I) = I ⊔ J` for a fixed ideal `J`. -/
def addIdealExpansion (J : Ideal R) : IdealExpansion R where
  toFun I := I ⊔ J
  le_apply _ := le_sup_left
  monotone _ _ h := sup_le_sup_right h J

@[simp]
lemma addIdealExpansion_apply (J I : Ideal R) : addIdealExpansion J I = I ⊔ J :=
  rfl

/-- Example 2.3(4): The colon expansion function `δ(I) = (I : J)` for a fixed ideal `J`. -/
def colonIdealExpansion (J : Ideal R) : IdealExpansion R where
  toFun I := I.colon (J : Set R)
  le_apply I x hx := Submodule.mem_colon.mpr fun j _ ↦ I.mul_mem_right j hx
  monotone I₁ I₂ h x hx := by
    rw [Submodule.mem_colon] at hx ⊢
    intro j hj
    exact h (hx j hj)

@[simp]
lemma colonIdealExpansion_apply (J I : Ideal R) :
    colonIdealExpansion J I = I.colon (J : Set R) :=
  rfl

/-- Example 2.3(5): Sum of two expansion functions `(δ₁ ⊔ δ₂)(I) = δ₁(I) ⊔ δ₂(I)`. -/
def supExpansion (δ₁ δ₂ : IdealExpansion R) : IdealExpansion R where
  toFun I := δ₁ I ⊔ δ₂ I
  le_apply I := le_sup_of_le_left (δ₁.le_apply I)
  monotone _ _ h := sup_le_sup (δ₁.monotone h) (δ₂.monotone h)

@[simp]
lemma supExpansion_apply (δ₁ δ₂ : IdealExpansion R) (I : Ideal R) :
    supExpansion δ₁ δ₂ I = δ₁ I ⊔ δ₂ I :=
  rfl

/-- Example 2.3(6): Intersection of two expansion functions `(δ₁ ⊓ δ₂)(I) = δ₁(I) ⊓ δ₂(I)`. -/
def infExpansion (δ₁ δ₂ : IdealExpansion R) : IdealExpansion R where
  toFun I := δ₁ I ⊓ δ₂ I
  le_apply I := le_inf (δ₁.le_apply I) (δ₂.le_apply I)
  monotone _ _ h := inf_le_inf (δ₁.monotone h) (δ₂.monotone h)

@[simp]
lemma infExpansion_apply (δ₁ δ₂ : IdealExpansion R) (I : Ideal R) :
    infExpansion δ₁ δ₂ I = δ₁ I ⊓ δ₂ I :=
  rfl

/-- Example 2.3(7): Indexed intersection of expansion functions `I ↦ ⨅ i, δᵢ(I)`. -/
def iInfExpansion {ι : Type*} (δ : ι → IdealExpansion R) : IdealExpansion R where
  toFun I := ⨅ i, δ i I
  le_apply I := le_iInf fun i ↦ (δ i).le_apply I
  monotone _ _ h := iInf_mono fun i ↦ (δ i).monotone h

@[simp]
lemma iInfExpansion_apply {ι : Type*} (δ : ι → IdealExpansion R) (I : Ideal R) :
    iInfExpansion δ I = ⨅ i, δ i I :=
  rfl

/-- Example 2.3(8): Composition of two expansion functions `(δ₁ ∘ δ₂)(I) = δ₁(δ₂(I))`. -/
def compExpansion (δ₁ δ₂ : IdealExpansion R) : IdealExpansion R where
  toFun I := δ₁ (δ₂ I)
  le_apply I := (δ₂.le_apply I).trans (δ₁.le_apply (δ₂ I))
  monotone _ _ h := δ₁.monotone (δ₂.monotone h)

@[simp]
lemma compExpansion_apply (δ₁ δ₂ : IdealExpansion R) (I : Ideal R) :
    compExpansion δ₁ δ₂ I = δ₁ (δ₂ I) :=
  rfl

/-- Example 2.4(1): The empty reduction function `φ_∅(I) = ∅`
(represented by `⊥ : WithBot (Ideal R)`). -/
def emptyReduction : IdealReductionWithEmpty R where
  toFun _ := ⊥
  apply_le _ := bot_le
  monotone _ _ _ := le_rfl

@[simp]
lemma emptyReduction_apply (I : Ideal R) : (emptyReduction : IdealReductionWithEmpty R) I = ⊥ :=
  rfl

lemma isPhiDeltaSPrimaryWithEmpty_emptyReduction_iff (δ : IdealExpansion R) (S : Submonoid R)
    (s : R) (I : Ideal R) :
    IsPhiDeltaSPrimaryWithEmpty emptyReduction δ S s I ↔ IsDeltaSPrimary δ S s I := by
  simp [IsPhiDeltaSPrimaryWithEmpty, IsDeltaSPrimary]

/-- Example 2.4(2): The zero reduction function `φ₀(I) = {0} = ⊥`. -/
def botReduction : IdealReduction R where
  toFun _ := ⊥
  apply_le _ := bot_le
  monotone _ _ _ := le_rfl

@[simp]
lemma botReduction_apply (I : Ideal R) : (botReduction : IdealReduction R) I = ⊥ :=
  rfl

/-- Example 2.4(3): The square reduction function `φ₂(I) = I²`. -/
def twoReduction : IdealReduction R where
  toFun I := I ^ 2
  apply_le _ := Ideal.pow_le_self (by norm_num)
  monotone _ _ h := Ideal.pow_right_mono h 2

@[simp]
lemma twoReduction_apply (I : Ideal R) : (twoReduction : IdealReduction R) I = I ^ 2 :=
  rfl

/-- Example 2.4(4): The `n`-th power reduction function `φₙ(I) = Iⁿ` for `1 ≤ n`. -/
def powReduction (n : ℕ) (hn : 1 ≤ n) : IdealReduction R where
  toFun I := I ^ n
  apply_le _ := Ideal.pow_le_self (Nat.ne_of_gt hn)
  monotone _ _ h := Ideal.pow_right_mono h n

@[simp]
lemma powReduction_apply (n : ℕ) (hn : 1 ≤ n) (I : Ideal R) :
    powReduction n hn I = I ^ n :=
  rfl

/-- Example 2.4(5): The `ω`-reduction function `φ_ω(I) = ⋂_{n ≥ 1} Iⁿ`. -/
def omegaReduction : IdealReduction R where
  toFun I := ⨅ n : ℕ, I ^ (n + 1)
  apply_le I := iInf_le_of_le 0 (by simp)
  monotone _ _ h := iInf_mono fun n ↦ Ideal.pow_right_mono h (n + 1)

@[simp]
lemma omegaReduction_apply (I : Ideal R) :
    (omegaReduction : IdealReduction R) I = ⨅ n : ℕ, I ^ (n + 1) :=
  rfl

/-- Example 2.4(6): The identity reduction function `φ₁(I) = I`. -/
def idReduction : IdealReduction R where
  toFun I := I
  apply_le _ := le_rfl
  monotone _ _ h := h

@[simp]
lemma idReduction_apply (I : Ideal R) : (idReduction : IdealReduction R) I = I :=
  rfl

/-- Ordering chain in Example 2.4: `φ_∅ ≤ φ₀`. -/
lemma emptyReduction_le_toWithBot_bot :
    (emptyReduction : IdealReductionWithEmpty R) ≤ (botReduction : IdealReduction R).toWithBot :=
  fun _ ↦ bot_le

/-- Ordering chain in Example 2.4: `φ₀ ≤ φ_ω`. -/
lemma botReduction_le_omegaReduction :
    (botReduction : IdealReduction R) ≤ omegaReduction :=
  fun _ ↦ bot_le

/-- Ordering chain in Example 2.4: `φ_ω ≤ φₙ` for every `1 ≤ n`. -/
lemma omegaReduction_le_powReduction (n : ℕ) (hn : 1 ≤ n) :
    (omegaReduction : IdealReduction R) ≤ powReduction n hn := by
  intro I
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact iInf_le (fun m : ℕ ↦ I ^ (m + 1)) k

/-- Ordering chain in Example 2.4: `φ_{n+1} ≤ φₙ` for every `1 ≤ n`. -/
lemma powReduction_succ_le (n : ℕ) (hn : 1 ≤ n) :
    powReduction (R := R) (n + 1) (Nat.le_add_right_of_le hn) ≤ powReduction n hn :=
  fun _ ↦ Ideal.pow_le_pow_right (Nat.le_succ n)

/-- Ordering chain in Example 2.4: `φ₂ ≤ φ₁`. -/
lemma twoReduction_le_idReduction :
    (twoReduction : IdealReduction R) ≤ idReduction :=
  fun _ ↦ Ideal.pow_le_self (by norm_num)

/-- `I` is a `φ`-`S`-prime ideal of `R` associated to `s ∈ S` (`δ = id`). -/
def IsPhiSPrime (φ : IdealReduction R) (S : Submonoid R) (s : R) (I : Ideal R) : Prop :=
  IsPhiDeltaSPrimary φ idExpansion S s I

/-- `I` is an `S`-prime ideal of `R` associated to `s ∈ S` (`δ = id`, `φ = φ_∅`). -/
def IsSPrime (S : Submonoid R) (s : R) (I : Ideal R) : Prop :=
  IsDeltaSPrimary idExpansion S s I

/-- `I` is a weakly `S`-prime ideal of `R` associated to `s ∈ S` (`δ = id`, `φ = φ₀`). -/
def IsWeaklySPrime (S : Submonoid R) (s : R) (I : Ideal R) : Prop :=
  IsPhiDeltaSPrimary botReduction idExpansion S s I

/-- `I` is a weakly prime ideal of `R` (`δ = id`, `φ = φ₀`, `S = {1}`). -/
def IsWeaklyPrime (I : Ideal R) : Prop :=
  IsPhiDeltaPrimary botReduction idExpansion I

/-- `I` is a `φ`-`S`-primary ideal of `R` associated to `s ∈ S` (`δ = √·`). -/
def IsPhiSPrimary (φ : IdealReduction R) (S : Submonoid R) (s : R) (I : Ideal R) : Prop :=
  IsPhiDeltaSPrimary φ radicalExpansion S s I

/-- `I` is an `S`-primary ideal of `R` associated to `s ∈ S` (`δ = √·`, `φ = φ_∅`). -/
def IsSPrimary (S : Submonoid R) (s : R) (I : Ideal R) : Prop :=
  IsDeltaSPrimary radicalExpansion S s I

/-- `I` is a weakly `S`-primary ideal of `R` associated to `s ∈ S` (`δ = √·`, `φ = φ₀`). -/
def IsWeaklySPrimary (S : Submonoid R) (s : R) (I : Ideal R) : Prop :=
  IsPhiDeltaSPrimary botReduction radicalExpansion S s I

/-- `I` is an almost `S`-primary ideal of `R` associated to `s ∈ S` (`δ = √·`, `φ = φ₂`). -/
def IsAlmostSPrimary (S : Submonoid R) (s : R) (I : Ideal R) : Prop :=
  IsPhiDeltaSPrimary twoReduction radicalExpansion S s I

/-- `I` is an `n`-almost primary ideal of `R` (`δ = √·`, `φ = φₙ`, `S = {1}`). -/
def IsNAlmostPrimary (n : ℕ) (hn : 1 ≤ n) (I : Ideal R) : Prop :=
  IsPhiDeltaPrimary (powReduction n hn) radicalExpansion I

/-- `I` is a weakly primary ideal of `R` (`δ = √·`, `φ = φ₀`, `S = {1}`). -/
def IsWeaklyPrimary (I : Ideal R) : Prop :=
  IsPhiDeltaPrimary botReduction radicalExpansion I

/-! ### Monotonicity in $\delta$ and $\phi$ (Remark 2.5) -/

/-- Remark 2.5(1): If `δ ≤ γ`, every `φ`-`δ`-`S`-primary ideal of `R` associated to `s` is
`φ`-`γ`-`S`-primary associated to `s`. -/
lemma IsPhiDeltaSPrimary.mono_expansion {φ : IdealReduction R} {δ γ : IdealExpansion R}
    (hδγ : δ ≤ γ) {S : Submonoid R} {s : R} {I : Ideal R}
    (hI : IsPhiDeltaSPrimary φ δ S s I) :
    IsPhiDeltaSPrimary φ γ S s I := by
  rcases hI with ⟨hs, htop, hdisj, hprim⟩
  refine ⟨hs, htop, hdisj, fun hab hnot ↦ ?_⟩
  exact (hprim hab hnot).imp id fun hb ↦ hδγ I hb

/-- Remark 2.5(1), special case: Every `φ`-`S`-prime ideal of `R` associated to `s` is
`φ`-`δ`-`S`-primary associated to `s`. -/
lemma IsPhiSPrime.isPhiDeltaSPrimary {φ : IdealReduction R} (δ : IdealExpansion R)
    {S : Submonoid R} {s : R} {I : Ideal R} (hI : IsPhiSPrime φ S s I) :
    IsPhiDeltaSPrimary φ δ S s I :=
  hI.mono_expansion fun J ↦ δ.le_apply J

/-- Remark 2.5(2): If `φ ≤ ψ`, every `φ`-`δ`-`S`-primary ideal of `R` associated to `s` is
`ψ`-`δ`-`S`-primary associated to `s`. -/
lemma IsPhiDeltaSPrimary.mono_reduction {φ ψ : IdealReduction R} (hφψ : φ ≤ ψ)
    {δ : IdealExpansion R} {S : Submonoid R} {s : R} {I : Ideal R}
    (hI : IsPhiDeltaSPrimary φ δ S s I) :
    IsPhiDeltaSPrimary ψ δ S s I := by
  rcases hI with ⟨hs, htop, hdisj, hprim⟩
  refine ⟨hs, htop, hdisj, fun hab hnot ↦ ?_⟩
  exact hprim hab fun hmem ↦ hnot (hφψ I hmem)

/-- Remark 2.5(2), special case: Every `δ`-`S`-primary ideal of `R` associated to `s` is
`φ`-`δ`-`S`-primary associated to `s`. -/
lemma IsDeltaSPrimary.isPhiDeltaSPrimary (φ : IdealReduction R) {δ : IdealExpansion R}
    {S : Submonoid R} {s : R} {I : Ideal R} (hI : IsDeltaSPrimary δ S s I) :
    IsPhiDeltaSPrimary φ δ S s I := by
  rcases hI with ⟨hs, htop, hdisj, hprim⟩
  exact ⟨hs, htop, hdisj, fun hab _ ↦ hprim hab⟩

end StandardExamples

/-! ### Finite Ring Separating Examples (Examples 2.6 and 2.9) -/

section FiniteExamples

/-- Example 2.6(1): In `R = ZMod 12` with `S = {1}` (`⊥`), `I = ⟨4⟩` is `δ₁`-`S`-primary
(`S`-primary) associated to `1`, and not `S`-prime. -/
theorem example_2_6_1 :
    let I : Ideal (ZMod 12) := Ideal.span {(4 : ZMod 12)}
    IsSPrimary ⊥ 1 I ∧ ¬ IsSPrime ⊥ 1 I := by
  intro I
  have hmemI : ∀ x : ZMod 12, x ∈ I ↔ x.val % 4 = 0 := by
    intro x
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨k, hk⟩
      rw [hk, ZMod.val_mul]
      have h4 : (4 : ZMod 12).val = 4 := rfl
      rw [h4]
      omega
    · intro hx
      refine ⟨(x.val / 4 : ℕ), ?_⟩
      apply ZMod.val_injective
      rw [ZMod.val_mul, ZMod.val_natCast]
      have h4 : (4 : ZMod 12).val = 4 := rfl
      have hlt : x.val < 12 := ZMod.val_lt x
      rw [h4, Nat.mod_eq_of_lt (by omega)]
      omega
  have hstep2 : ∀ y z : ZMod 12, (y * z).val % 2 = 0 → y.val % 2 = 0 ∨ z.val % 2 = 0 := by
    decide
  have hmemRad : ∀ x : ZMod 12, x ∈ I.radical ↔ x.val % 2 = 0 := by
    intro x
    have hpow2 : ∀ n : ℕ, (x ^ n).val % 2 = 0 → x.val % 2 = 0 := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero]
        have h1 : (1 : ZMod 12).val = 1 := rfl
        rw [h1]
        omega
      | succ n ih =>
        rw [pow_succ]
        intro h
        rcases hstep2 (x ^ n) x h with hy | hz
        · exact ih hy
        · exact hz
    constructor
    · rintro ⟨n, hn⟩
      rw [hmemI] at hn
      exact hpow2 n (by omega)
    · intro hx
      refine ⟨2, ?_⟩
      rw [hmemI, sq, ZMod.val_mul]
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hx
      rw [hm]
      have : 2 * m * (2 * m) = 4 * (m * m) := by ring
      rw [this]
      omega
  refine ⟨⟨Submonoid.one_mem ⊥, ?_, ?_, ?_⟩, ?_⟩
  · intro htop
    have : (1 : ZMod 12) ∈ I := htop ▸ Submodule.mem_top
    rw [hmemI] at this
    have h1 : (1 : ZMod 12).val = 1 := rfl
    rw [h1] at this
    omega
  · rw [Set.disjoint_left]
    intro x hxI hxS
    rw [Submonoid.coe_bot, Set.mem_singleton_iff] at hxS
    subst hxS
    rw [SetLike.mem_coe, hmemI] at hxI
    have h1 : (1 : ZMod 12).val = 1 := rfl
    rw [h1] at hxI
    omega
  · intro a b hab
    rw [hmemI] at hab
    rw [hmemI, radicalExpansion_apply, hmemRad]
    revert a b hab
    decide
  · rintro ⟨_, _, _, hprime⟩
    have h4 : (2 : ZMod 12) * 2 ∈ I := by
      rw [hmemI]; decide
    rcases hprime h4 with h2 | h2
    · rw [hmemI] at h2
      revert h2; decide
    · rw [idExpansion_apply, hmemI] at h2
      revert h2; decide

/-- Example 2.6(2): In `R = ZMod 12` with `S = {1, 5}` (`Submonoid.closure {5}`), `I = ⊥` is
almost `δ₁`-`S`-primary associated to `5`, and not `δ₁`-`S`-primary associated to `5`. -/
theorem example_2_6_2 :
    let S : Submonoid (ZMod 12) := Submonoid.closure {(5 : ZMod 12)}
    IsAlmostSPrimary S 5 (⊥ : Ideal (ZMod 12)) ∧
      ¬ IsSPrimary S 5 (⊥ : Ideal (ZMod 12)) := by
  intro S
  have h5 : (5 : ZMod 12) ∈ S := Submonoid.subset_closure (Set.mem_singleton 5)
  have hS_subset : ∀ x : ZMod 12, x ∈ S → x = 1 ∨ x = 5 := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      simp only [Set.mem_singleton_iff] at hy
      exact Or.inr hy
    | one => exact Or.inl rfl
    | mul a b _ _ ha hb =>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  refine ⟨⟨h5, (Ideal.ne_top_iff_one _).mpr (by rw [Submodule.mem_bot]; decide), ?_, ?_⟩, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx0 hxS
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx0
    rcases hS_subset x hxS with h1 | h1 <;> rw [hx0] at h1 <;> revert h1 <;> decide
  · intro a b hab hnot
    exfalso
    rw [Submodule.mem_bot] at hab
    rw [twoReduction_apply, ← Ideal.zero_eq_bot, zero_pow (by norm_num)] at hnot
    exact hnot hab
  · rintro ⟨_, _, _, hprim⟩
    have h34 : (3 : ZMod 12) * 4 ∈ (⊥ : Ideal (ZMod 12)) := by
      rw [Submodule.mem_bot]; decide
    rcases hprim h34 with h3 | h4
    · rw [Submodule.mem_bot] at h3
      revert h3; decide
    · rw [radicalExpansion_apply] at h4
      obtain ⟨n, hn⟩ := h4
      rw [Submodule.mem_bot] at hn
      have : ((5 : ZMod 12) * 4) ^ n ≠ 0 := by
        cases n with
        | zero => decide
        | succ n =>
          have hpow : ∀ k : ℕ, ((5 : ZMod 12) * 4) ^ (k + 1) = 8 ∨
              ((5 : ZMod 12) * 4) ^ (k + 1) = 4 := by
            intro k
            induction k with
            | zero => left; decide
            | succ k ih =>
              rw [pow_succ]
              rcases ih with h | h <;> rw [h] <;> decide
          rcases hpow n with h | h <;> rw [h] <;> decide
      exact this hn

/-- Example 2.9: In `R = ZMod 80` with `S = {1, 5, 25, 45, 65}` (`Submonoid.closure {5}`),
`I = ⟨20⟩` is weakly `δ₁`-`S`-primary associated to `5`, and not weakly `δ₁`-primary. -/
theorem example_2_9 :
    let S : Submonoid (ZMod 80) := Submonoid.closure {(5 : ZMod 80)}
    let I : Ideal (ZMod 80) := Ideal.span {(20 : ZMod 80)}
    IsWeaklySPrimary S 5 I ∧ ¬ IsWeaklyPrimary I := by
  intro S I
  have h5 : (5 : ZMod 80) ∈ S := Submonoid.subset_closure (Set.mem_singleton 5)
  have hS_subset : ∀ x : ZMod 80, x ∈ S → x ∈ ({1, 5, 25, 45, 65} : Finset (ZMod 80)) := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      simp only [Set.mem_singleton_iff] at hy
      subst hy; decide
    | one => decide
    | mul a b _ _ ha_in hb_in =>
      rcases Finset.mem_insert.mp ha_in with rfl | ha_in
      · simpa only [one_mul] using hb_in
      · rcases Finset.mem_insert.mp hb_in with rfl | hb_in
        · simpa only [mul_one, Finset.mem_insert] using Or.inr ha_in
        · simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
          rcases ha_in with rfl | rfl | rfl | rfl <;>
            rcases hb_in with rfl | rfl | rfl | rfl <;>
            decide
  have hmemI : ∀ x : ZMod 80, x ∈ I ↔ x.val % 20 = 0 := by
    intro x
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨k, hk⟩
      rw [hk, ZMod.val_mul]
      have h20 : (20 : ZMod 80).val = 20 := rfl
      rw [h20]
      omega
    · intro hx
      refine ⟨(x.val / 20 : ℕ), ?_⟩
      apply ZMod.val_injective
      rw [ZMod.val_mul, ZMod.val_natCast]
      have h20 : (20 : ZMod 80).val = 20 := rfl
      have hlt : x.val < 80 := ZMod.val_lt x
      rw [h20, Nat.mod_eq_of_lt (by omega)]
      omega
  have hstep2 : ∀ y z : ZMod 80, (y * z).val % 2 = 0 → y.val % 2 = 0 ∨ z.val % 2 = 0 := by
    intro y z h
    rw [ZMod.val_mul] at h
    have : 2 ∣ y.val * z.val := by omega
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp this with hy | hz <;> omega
  have hstep5 : ∀ y z : ZMod 80, (y * z).val % 5 = 0 → y.val % 5 = 0 ∨ z.val % 5 = 0 := by
    intro y z h
    rw [ZMod.val_mul] at h
    have : 5 ∣ y.val * z.val := by omega
    have hp5 : Nat.Prime 5 := by decide
    rcases (Nat.Prime.dvd_mul hp5).mp this with hy | hz <;> omega
  have hmemRad : ∀ x : ZMod 80, x ∈ I.radical ↔ x.val % 10 = 0 := by
    intro x
    have hpow2 : ∀ n : ℕ, (x ^ n).val % 2 = 0 → x.val % 2 = 0 := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero]
        have h1 : (1 : ZMod 80).val = 1 := rfl
        rw [h1]
        omega
      | succ n ih =>
        rw [pow_succ]
        intro h
        rcases hstep2 (x ^ n) x h with hy | hz
        · exact ih hy
        · exact hz
    have hpow5 : ∀ n : ℕ, (x ^ n).val % 5 = 0 → x.val % 5 = 0 := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero]
        have h1 : (1 : ZMod 80).val = 1 := rfl
        rw [h1]
        omega
      | succ n ih =>
        rw [pow_succ]
        intro h
        rcases hstep5 (x ^ n) x h with hy | hz
        · exact ih hy
        · exact hz
    constructor
    · rintro ⟨n, hn⟩
      rw [hmemI] at hn
      have h2 := hpow2 n (by omega)
      have h5' := hpow5 n (by omega)
      omega
    · intro hx
      refine ⟨2, ?_⟩
      rw [hmemI, sq, ZMod.val_mul]
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hx
      rw [hm]
      have : 10 * m * (10 * m) = 20 * (5 * m * m) := by ring
      rw [this]
      omega
  refine ⟨⟨h5, ?_, ?_, ?_⟩, ?_⟩
  · intro htop
    have : (1 : ZMod 80) ∈ I := htop ▸ Submodule.mem_top
    rw [hmemI] at this
    have h1 : (1 : ZMod 80).val = 1 := rfl
    rw [h1] at this
    omega
  · rw [Set.disjoint_left]
    intro x hxI hxS
    rw [SetLike.mem_coe, hmemI] at hxI
    have hxfin := hS_subset x hxS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxfin
    rcases hxfin with rfl | rfl | rfl | rfl | rfl <;> revert hxI <;> decide
  · intro a b hab _
    rw [hmemI, ZMod.val_mul] at hab
    have hdvd4 : 4 ∣ a.val * b.val := by omega
    by_cases ha4 : 4 ∣ a.val
    · left
      rw [hmemI, ZMod.val_mul]
      have h5' : (5 : ZMod 80).val = 5 := rfl
      rw [h5']
      omega
    · right
      rw [radicalExpansion_apply, hmemRad, ZMod.val_mul]
      have h5' : (5 : ZMod 80).val = 5 := rfl
      rw [h5']
      have hb2 : 2 ∣ b.val := by
        rcases Nat.even_or_odd b.val with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k, by omega⟩
        · exfalso
          obtain ⟨q, hq⟩ := hdvd4
          have hmod : a.val % 4 = 1 ∨ a.val % 4 = 2 ∨ a.val % 4 = 3 := by omega
          rcases hmod with h1 | h2 | h3
          · have := congrArg (· % 4) hq; rw [hk, Nat.mul_mod, h1] at this; omega
          · have := congrArg (· % 4) hq; rw [hk, Nat.mul_mod, h2] at this; omega
          · have := congrArg (· % 4) hq; rw [hk, Nat.mul_mod, h3] at this; omega
      omega
  · rintro ⟨_, _, _, hprim⟩
    have h45 : (4 : ZMod 80) * 5 ∈ I := by
      rw [hmemI]; decide
    have h45_ne : (4 : ZMod 80) * 5 ∉ (botReduction : IdealReduction (ZMod 80)) I := by
      rw [botReduction_apply, Submodule.mem_bot]; decide
    rcases hprim h45 h45_ne with h4 | h5'
    · rw [one_mul, hmemI] at h4
      revert h4; decide
    · rw [one_mul, radicalExpansion_apply, hmemRad] at h5'
      revert h5'; decide

end FiniteExamples

end

end Papers.arxiv_2207_02065
