module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Jansma, "Higher-Order Interactions and
   Their Duals Reveal Synergy and Logical Dependence beyond Shannon-Information",
   arXiv:2205.04440 (v2), https://arxiv.org/abs/2205.04440, DOI:
   https://doi.org/10.3390/e25040648. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.MobiusInversion.Inversion
public import PaperLib.Order.MobiusInversion.ZetaPolynomial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Model-Free Interactions and Categorical Product-Lattice Möbius Inversion

This module formalizes Section 2 and Section 3.2 of Abel Jansma, *"Higher-Order Interactions
and Their Duals Reveal Synergy and Logical Dependence beyond Shannon-Information"*
(`arXiv:2205.04440v1`):

- **Boolean restriction and discrete partial derivatives**:
  `Papers.«arxiv-2205.04440».boolRestrict`, `Papers.«arxiv-2205.04440».boolDeriv`, and
  `Papers.«arxiv-2205.04440».iterBoolDeriv`, with linearity, commutativity, subset-alternating
  expansion `iterBoolDeriv_eq_sum`, and binary-string expansion `iterBoolDeriv_eq_sum_strings`.
- **$n$-point and model-free interactions (MFIs)**: `Papers.«arxiv-2205.04440».outcomeInteraction`,
  `Papers.«arxiv-2205.04440».mfi`, `Papers.«arxiv-2205.04440».stateLogProb`, and the Boolean
  Möbius-inversion interaction `Papers.«arxiv-2205.04440».mfiMobius`, together with the equivalence
  theorem `Papers.«arxiv-2205.04440».mfiMobius_eq_mfi` and string sum `mfiMobius_eq_sum_strings`.
- **Low-order formulas, recursion, inversion, and Ising identification**: explicit joint and
  conditional log-ratio formulas for 1-, 2-, and 3-point interactions (`mfi_empty`, `mfi_singleton`,
  `mfi_singleton_cond`, `mfi_pair`, `mfi_pair_cond`, `mfi_triple`, `mfi_triple_cond`), the
  coordinate-insertion recurrence `mfi_insert_eq_sub` and `mfi_triple_eq_sub`, vanishing under
  conditional independence `mfi_pair_eq_zero_of_condIndep`, Möbius inversion recovery
  `stateLogProb_eq_sum_mfi`, and exact recovery of Ising couplings `ising_mfi_eq`.
- **Categorical interactions on product lattices**: closed product-chain Möbius formula
  `mu_pi_linearOrder_apply`, explicit evaluations on `Fin 2 → Fin 3` (`mu_fin3_pair_top`,
  `mu_fin3_pair_diag`, `mu_fin3_pair_off`, `mu_fin3_pair_eq_zero_of_not_mem`), pairwise categorical
  interaction `catInteraction2`, its transitivity identity `catInteraction2_trans`, and the
  `Fin 2 → Fin 3` Möbius bridge `catInteraction2_fin3_eq_mobius`.

## Main declarations

- `Papers.«arxiv-2205.04440».boolRestrict`, `Papers.«arxiv-2205.04440».boolDeriv`,
  `Papers.«arxiv-2205.04440».iterBoolDeriv`: Boolean coordinate restriction and iterated discrete
  partial derivatives.
- `Papers.«arxiv-2205.04440».iterBoolDeriv_eq_sum`,
  `Papers.«arxiv-2205.04440».iterBoolDeriv_eq_sum_strings`: subset and Boolean-string expansions of
  iterated Boolean derivatives.
- `Papers.«arxiv-2205.04440».outcomeInteraction`, `Papers.«arxiv-2205.04440».mfi`,
  `Papers.«arxiv-2205.04440».stateLogProb`, `Papers.«arxiv-2205.04440».mfiMobius`:
  derivative-based and Möbius-inversion definitions of model-free interactions.
- `Papers.«arxiv-2205.04440».mfiMobius_eq_mfi`,
  `Papers.«arxiv-2205.04440».mfiMobius_eq_sum_strings`: equivalence between Möbius-inversion and
  Boolean-derivative model-free interactions.
- `Papers.«arxiv-2205.04440».mfi_singleton`, `Papers.«arxiv-2205.04440».mfi_pair`,
  `Papers.«arxiv-2205.04440».mfi_triple`, `Papers.«arxiv-2205.04440».mfi_insert_eq_sub`,
  `Papers.«arxiv-2205.04440».mfi_pair_eq_zero_of_condIndep`,
  `Papers.«arxiv-2205.04440».stateLogProb_eq_sum_mfi`, `Papers.«arxiv-2205.04440».ising_mfi_eq`:
  explicit low-order log-ratios, recursive differences, conditional independence vanishing, inverse
  log-probability expansion, and Ising coupling identification.
- `Papers.«arxiv-2205.04440».mu_pi_linearOrder_apply`, `Papers.«arxiv-2205.04440».catInteraction2`,
  `Papers.«arxiv-2205.04440».catInteraction2_trans`: categorical interactions on product lattices.

## Source correspondence

Source files: `modelFreeInteractions.tex` (Section 2) and
`MFIsAsMIs.tex` (Section 3.2):

- Boolean restriction and partial derivatives (`MFIsAsMIs.tex`, Eqs. (22)–(24)):
  `boolRestrict`, `boolRestrict_def`, `boolRestrict_apply`, `boolDeriv`, `boolDeriv_def`,
  `boolDeriv_apply`, `boolDeriv_add`, `boolDeriv_sub`, `boolDeriv_smul`, `boolDeriv_const`,
  `boolDeriv_comm`, `iterBoolDeriv`, `iterBoolDeriv_def`, `iterBoolDeriv_empty`,
  `iterBoolDeriv_singleton`, `iterBoolDeriv_insert`, `iterBoolDeriv_add`, `iterBoolDeriv_sub`,
  `iterBoolDeriv_smul`, `iterBoolDeriv_eq_sum`, `iterBoolDeriv_eq_sum_strings`.
- $n$-point interactions and model-free interactions (`modelFreeInteractions.tex`, Definitions 1–2):
  `outcomeInteraction`, `outcomeInteraction_def`, `mfi`, `mfi_def`.
- Interactions as Möbius inversions (`MFIsAsMIs.tex`, Definition 3, Theorem 1, Eq. (21)):
  `stateLogProb`, `stateLogProb_def`, `stateLogProb_apply`, `mfiMobius`, `mfiMobius_def`,
  `mfiMobius_eq_mfi`, `mfiMobius_eq_sum_strings`.
- Explicit 1-, 2-, 3-point formulas (`modelFreeInteractions.tex`, Eqs. `eq:1-point`–`eq:3-point`):
  `mfi_empty`, `condRestFalse`, `condRestFalse_def`, `mfi_singleton`, `mfi_singleton_cond`,
  `mfi_pair`, `mfi_pair_cond`, `mfi_triple`, `mfi_triple_cond`.
- Recursive difference, conditional independence, inverse expansion, and Ising couplings
  (`MFIsAsMIs.tex`, Eqs. (25)–(26); `modelFreeInteractions.tex`, Section 2 properties):
  `mfi_insert_eq_sub`, `mfi_triple_eq_sub`, `mfi_triple_eq_sub_log`,
  `mfi_pair_eq_zero_of_condIndep`, `mfi_pair_eq_zero_of_condProbIndep`, `stateLogProb_eq_sum_mfi`,
  `ising_mfi_empty`, `ising_mfi_nonempty`, `ising_mfi_eq`.
- Categorical interactions on product lattices (`MFIsAsMIs.tex`, Section 3.2):
  `mu_pi_linearOrder_apply`, `mu_fin3_pair_top`, `mu_fin3_pair_diag`, `mu_fin3_pair_off`,
  `mu_fin3_pair_eq_zero_of_not_mem`, `catInteraction2`, `catInteraction2_def`,
  `catInteraction2_trans`, `catInteraction2_fin3_eq_mobius`,
  `mfi_and_catInteraction2_witness`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_04440

open Finset

/-! ### 1. Boolean restriction and discrete partial derivatives -/

section BooleanDerivatives

/-- Restriction of a Boolean-indexed function `f : (ι → Bool) → ℝ` at coordinate `i` to the
Boolean value `b`. -/
def boolRestrict {ι : Type*} [DecidableEq ι] (i : ι) (b : Bool) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) : ℝ :=
  f (Function.update x i b)

/-- Definitional unfolding of `boolRestrict`. -/
theorem boolRestrict_def {ι : Type*} [DecidableEq ι] (i : ι) (b : Bool) (f : (ι → Bool) → ℝ) :
    boolRestrict i b f = fun x ↦ f (Function.update x i b) := rfl

/-- Pointwise evaluation of `boolRestrict`. -/
@[simp, grind =]
theorem boolRestrict_apply {ι : Type*} [DecidableEq ι] (i : ι) (b : Bool)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    boolRestrict i b f x = f (Function.update x i b) := rfl

/-- Discrete Boolean partial derivative
`boolDeriv i f x = f (Function.update x i true) - f (Function.update x i false)`. -/
def boolDeriv {ι : Type*} [DecidableEq ι] (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  f (Function.update x i true) - f (Function.update x i false)

/-- Definitional unfolding of `boolDeriv`. -/
theorem boolDeriv_def {ι : Type*} [DecidableEq ι] (i : ι) (f : (ι → Bool) → ℝ) :
    boolDeriv i f = fun x ↦ f (Function.update x i true) - f (Function.update x i false) := rfl

/-- Pointwise evaluation of `boolDeriv`. -/
@[simp, grind =]
theorem boolDeriv_apply {ι : Type*} [DecidableEq ι] (i : ι) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) :
    boolDeriv i f x = f (Function.update x i true) - f (Function.update x i false) := rfl

/-- Additivity of `boolDeriv`. -/
@[simp]
theorem boolDeriv_add {ι : Type*} [DecidableEq ι] (i : ι) (f g : (ι → Bool) → ℝ) :
    boolDeriv i (f + g) = boolDeriv i f + boolDeriv i g := by
  ext x; simp only [boolDeriv_apply, Pi.add_apply]; ring

/-- Subtraction compatibility of `boolDeriv`. -/
@[simp]
theorem boolDeriv_sub {ι : Type*} [DecidableEq ι] (i : ι) (f g : (ι → Bool) → ℝ) :
    boolDeriv i (f - g) = boolDeriv i f - boolDeriv i g := by
  ext x; simp only [boolDeriv_apply, Pi.sub_apply]; ring

/-- Scalar multiplication compatibility of `boolDeriv`. -/
@[simp]
theorem boolDeriv_smul {ι : Type*} [DecidableEq ι] (i : ι) (c : ℝ) (f : (ι → Bool) → ℝ) :
    boolDeriv i (c • f) = c • boolDeriv i f := by
  ext x; simp only [boolDeriv_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Vanishing of `boolDeriv` on constant functions. -/
@[simp]
theorem boolDeriv_const {ι : Type*} [DecidableEq ι] (i : ι) (c : ℝ) :
    boolDeriv i (fun _ ↦ c) = 0 := by
  ext x; simp [boolDeriv_apply]

/-- Commutativity of discrete Boolean partial derivatives across coordinates. -/
theorem boolDeriv_comm {ι : Type*} [DecidableEq ι] (i j : ι) (f : (ι → Bool) → ℝ) :
    boolDeriv i (boolDeriv j f) = boolDeriv j (boolDeriv i f) := by
  ext x
  simp only [boolDeriv_apply]
  obtain rfl | hij := eq_or_ne i j
  · rfl
  · have hupd : ∀ b₁ b₂ : Bool,
        Function.update (Function.update x i b₁) j b₂ =
          Function.update (Function.update x j b₂) i b₁ := by
      intro b₁ b₂
      ext k
      simp only [Function.update_apply]
      rcases eq_or_ne k j with rfl | hkj <;> rcases eq_or_ne k i with rfl | hki <;>
        first | exact absurd rfl hij | simp [*]
    rw [hupd true true, hupd true false, hupd false true, hupd false false]
    ring

/-- Iterated discrete Boolean partial derivative with respect to a finite coordinate set `τ`,
defined as the commuting operator product of `boolDeriv i` over `i ∈ τ`. -/
def iterBoolDeriv {ι : Type*} [DecidableEq ι] (τ : Finset ι) (f : (ι → Bool) → ℝ) :
    (ι → Bool) → ℝ :=
  @Finset.noncommProd ι (Function.End ((ι → Bool) → ℝ)) _ τ boolDeriv
    (fun i _ j _ _ ↦ funext fun g ↦ boolDeriv_comm i j g) f

/-- Definitional unfolding of `iterBoolDeriv`. -/
theorem iterBoolDeriv_def {ι : Type*} [DecidableEq ι] (τ : Finset ι) (f : (ι → Bool) → ℝ) :
    iterBoolDeriv τ f =
      @Finset.noncommProd ι (Function.End ((ι → Bool) → ℝ)) _ τ boolDeriv
        (fun i _ j _ _ ↦ funext fun g ↦ boolDeriv_comm i j g) f := rfl

/-- Zero-order iterated Boolean derivative is the identity operator. -/
@[simp]
theorem iterBoolDeriv_empty {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    iterBoolDeriv ∅ f = f :=
  congr_fun (@Finset.noncommProd_empty ι (Function.End ((ι → Bool) → ℝ)) _ boolDeriv _) f

/-- Inserting a fresh coordinate `i ∉ τ` composes `boolDeriv i` with `iterBoolDeriv τ`. -/
theorem iterBoolDeriv_insert {ι : Type*} [DecidableEq ι] {i : ι} {τ : Finset ι} (hi : i ∉ τ)
    (f : (ι → Bool) → ℝ) :
    iterBoolDeriv (insert i τ) f = boolDeriv i (iterBoolDeriv τ f) :=
  congr_fun
    (@Finset.noncommProd_insert_of_notMem ι (Function.End ((ι → Bool) → ℝ)) _ _ τ i boolDeriv _ hi)
    f

/-- First-order iterated Boolean derivative on a singleton `{i}` equals `boolDeriv i`. -/
@[simp]
theorem iterBoolDeriv_singleton {ι : Type*} [DecidableEq ι] (i : ι) (f : (ι → Bool) → ℝ) :
    iterBoolDeriv {i} f = boolDeriv i f := by
  rw [show ({i} : Finset ι) = insert i ∅ from rfl, iterBoolDeriv_insert (Finset.notMem_empty i),
    iterBoolDeriv_empty]

/-- Additivity of `iterBoolDeriv`. -/
@[simp]
theorem iterBoolDeriv_add {ι : Type*} [DecidableEq ι] (τ : Finset ι) (f g : (ι → Bool) → ℝ) :
    iterBoolDeriv τ (f + g) = iterBoolDeriv τ f + iterBoolDeriv τ g := by
  induction τ using Finset.induction_on with
  | empty => simp
  | insert i τ hi ih => rw [iterBoolDeriv_insert hi, iterBoolDeriv_insert hi,
      iterBoolDeriv_insert hi, ih, boolDeriv_add]

/-- Subtraction compatibility of `iterBoolDeriv`. -/
@[simp]
theorem iterBoolDeriv_sub {ι : Type*} [DecidableEq ι] (τ : Finset ι) (f g : (ι → Bool) → ℝ) :
    iterBoolDeriv τ (f - g) = iterBoolDeriv τ f - iterBoolDeriv τ g := by
  induction τ using Finset.induction_on with
  | empty => simp
  | insert i τ hi ih => rw [iterBoolDeriv_insert hi, iterBoolDeriv_insert hi,
      iterBoolDeriv_insert hi, ih, boolDeriv_sub]

/-- Scalar multiplication compatibility of `iterBoolDeriv`. -/
@[simp]
theorem iterBoolDeriv_smul {ι : Type*} [DecidableEq ι] (τ : Finset ι) (c : ℝ)
    (f : (ι → Bool) → ℝ) :
    iterBoolDeriv τ (c • f) = c • iterBoolDeriv τ f := by
  induction τ using Finset.induction_on with
  | empty => simp
  | insert i τ hi ih => rw [iterBoolDeriv_insert hi, iterBoolDeriv_insert hi, ih, boolDeriv_smul]

/-- Alternating subset sum expansion of `iterBoolDeriv τ f x`. -/
theorem iterBoolDeriv_eq_sum {ι : Type*} [DecidableEq ι] (τ : Finset ι)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    iterBoolDeriv τ f x =
      ∑ η ∈ τ.powerset, (-1 : ℝ) ^ (#τ - #η) *
        f (fun i ↦ if i ∈ η then true else if i ∈ τ then false else x i) := by
  induction τ using Finset.induction_on generalizing x with
  | empty => simp
  | insert k τ hk ih =>
    rw [iterBoolDeriv_insert hk, boolDeriv_apply, ih (Function.update x k true),
      ih (Function.update x k false), Finset.powerset_insert]
    have hdisj : Disjoint τ.powerset (τ.powerset.image (insert k)) := by
      rw [Finset.disjoint_left]
      intro s hs hsi
      rcases Finset.mem_image.1 hsi with ⟨t, _, rfl⟩
      exact hk (Finset.mem_powerset.1 hs (Finset.mem_insert_self k t))
    have hinj : Set.InjOn (insert k) (τ.powerset : Set (Finset ι)) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      have hk1 : k ∉ t₁ := fun h ↦ hk (Finset.mem_powerset.1 ht₁ h)
      have hk2 : k ∉ t₂ := fun h ↦ hk (Finset.mem_powerset.1 ht₂ h)
      ext a
      have ha := Finset.ext_iff.1 hEq a
      simp only [Finset.mem_insert] at ha
      rcases eq_or_ne a k with rfl | hak
      · exact ⟨fun h ↦ absurd h hk1, fun h ↦ absurd h hk2⟩
      · simpa [hak] using ha
    rw [Finset.sum_union hdisj, Finset.sum_image hinj, add_comm]
    have hsum1 :
        ∑ η ∈ τ.powerset, (-1 : ℝ) ^ (#τ - #η) *
          f (fun i ↦ if i ∈ η then true else if i ∈ τ then false else Function.update x k true i) =
        ∑ η ∈ τ.powerset, (-1 : ℝ) ^ (#(insert k τ) - #(insert k η)) *
          f (fun i ↦ if i ∈ insert k η then true else if i ∈ insert k τ then false else x i) := by
      refine Finset.sum_congr rfl fun η hη ↦ ?_
      have hkη : k ∉ η := fun h ↦ hk (Finset.mem_powerset.1 hη h)
      rw [Finset.card_insert_of_notMem hk, Finset.card_insert_of_notMem hkη, Nat.add_sub_add_right]
      have hcfg :
          (fun i ↦
              if i ∈ η then true else if i ∈ τ then false else Function.update x k true i) =
            (fun i ↦
              if i ∈ insert k η then true else if i ∈ insert k τ then false else x i) := by
        ext i
        by_cases hik : i = k
        · subst hik; simp [hk, Function.update_self]
        · rw [Function.update_of_ne hik]; simp [hik]
      rw [hcfg]
    have hsum0 :
        ∑ η ∈ τ.powerset, (-1 : ℝ) ^ (#(insert k τ) - #η) *
          f (fun i ↦ if i ∈ η then true else if i ∈ insert k τ then false else x i) =
        - ∑ η ∈ τ.powerset, (-1 : ℝ) ^ (#τ - #η) *
          f (fun i ↦
            if i ∈ η then true else if i ∈ τ then false else Function.update x k false i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun η hη ↦ ?_
      have hsub : η ⊆ τ := Finset.mem_powerset.1 hη
      have hkη : k ∉ η := fun h ↦ hk (hsub h)
      rw [Finset.card_insert_of_notMem hk, Nat.sub_add_comm (Finset.card_le_card hsub), pow_succ,
        mul_neg_one, neg_mul]
      have hcfg :
          (fun i ↦ if i ∈ η then true else if i ∈ insert k τ then false else x i) =
            (fun i ↦ if i ∈ η then true else if i ∈ τ then false else
              Function.update x k false i) := by
        ext i
        by_cases hik : i = k
        · subst hik; simp [hk, hkη, Function.update_self]
        · rw [Function.update_of_ne hik]; simp [hik]
      rw [hcfg]
    rw [hsum1, hsum0, sub_eq_add_neg]

private def powersetEquivBool {ι : Type*} [DecidableEq ι] (τ : Finset ι) :
    {η : Finset ι // η ∈ τ.powerset} ≃ (τ → Bool) where
  toFun η := fun i : τ ↦ decide (i.1 ∈ η.1)
  invFun s :=
    ⟨(Finset.univ.filter fun i : τ ↦ s i).map (Function.Embedding.subtype _),
      Finset.mem_powerset.2 fun x hx ↦ by
        rcases Finset.mem_map.1 hx with ⟨i, _, rfl⟩
        exact i.2⟩
  left_inv η := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists, decide_eq_true_eq]
    exact ⟨fun ⟨y, _, hyη, hyx⟩ ↦ hyx ▸ hyη,
      fun hxη ↦ ⟨x, Finset.mem_powerset.1 η.2 hxη, hxη, rfl⟩⟩
  right_inv s := by
    ext i
    simp

/-- Expansion of `iterBoolDeriv τ f x` as a signed sum over local Boolean configurations
`s : τ → Bool`. -/
theorem iterBoolDeriv_eq_sum_strings {ι : Type*} [DecidableEq ι] (τ : Finset ι)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    iterBoolDeriv τ f x =
      ∑ s : τ → Bool, (-1 : ℝ) ^ (Finset.univ.filter fun i : τ ↦ !s i).card *
        f (fun i ↦ if h : i ∈ τ then s ⟨i, h⟩ else x i) := by
  rw [iterBoolDeriv_eq_sum, ← Finset.sum_attach τ.powerset]
  refine Fintype.sum_equiv (powersetEquivBool τ) _ _ fun η ↦ ?_
  have hsub : η.1 ⊆ τ := Finset.mem_powerset.1 η.2
  have hcard :
      (Finset.univ.filter fun i : τ ↦ !(powersetEquivBool τ η i)).card = #τ - #η.1 := by
    have hmap :
        (Finset.univ.filter fun i : τ ↦ !(powersetEquivBool τ η i)).map
          (Function.Embedding.subtype _) = τ \ η.1 := by
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype, powersetEquivBool, Equiv.coe_fn_mk, Bool.not_eq_true',
        decide_eq_false_iff_not, Subtype.exists, Finset.mem_sdiff]
      exact ⟨fun ⟨z, hzτ, hzη, hzy⟩ ↦ hzy ▸ ⟨hzτ, hzη⟩,
        fun ⟨hyτ, hyη⟩ ↦ ⟨y, hyτ, hyη, rfl⟩⟩
    rw [← Finset.card_map (Function.Embedding.subtype _), hmap,
      Finset.card_sdiff_of_subset hsub]
  have hcfg :
      (fun i ↦ if h : i ∈ τ then powersetEquivBool τ η ⟨i, h⟩ else x i) =
        (fun i ↦ if i ∈ η.1 then true else if i ∈ τ then false else x i) := by
    ext i
    by_cases hiτ : i ∈ τ
    · rw [dite_eq_left hiτ]
      simp only [powersetEquivBool, Equiv.coe_fn_mk]
      by_cases hiη : i ∈ η.1 <;> simp [hiτ, hiη]
    · rw [dite_eq_right hiτ]
      have hiη : i ∉ η.1 := fun h ↦ hiτ (hsub h)
      simp [hiτ, hiη]
  rw [hcard, hcfg]

end BooleanDerivatives

/-! ### 2. $n$-Point interactions, MFIs, and Möbius inversion equivalence -/

section InteractionsAndMobius

/-- The $n$-point interaction of a variable subset `τ` with respect to an outcome function
`Y : (ι → Bool) → ℝ`, defined by evaluating `iterBoolDeriv τ Y` at the all-false state. -/
def outcomeInteraction {ι : Type*} [DecidableEq ι] (τ : Finset ι) (Y : (ι → Bool) → ℝ) : ℝ :=
  iterBoolDeriv τ Y (fun _ ↦ false)

/-- Definitional unfolding of `outcomeInteraction`. -/
theorem outcomeInteraction_def {ι : Type*} [DecidableEq ι] (τ : Finset ι)
    (Y : (ι → Bool) → ℝ) :
    outcomeInteraction τ Y = iterBoolDeriv τ Y (fun _ ↦ false) := rfl

/-- Model-free $n$-point interaction (MFI) of a variable subset `τ` under a joint probability
distribution `p : PMF (ι → Bool)`. -/
def mfi {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (τ : Finset ι) : ℝ :=
  outcomeInteraction τ (fun x ↦ Real.log (p x).toReal)

/-- Definitional unfolding of `mfi`. -/
theorem mfi_def {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (τ : Finset ι) :
    mfi p τ = outcomeInteraction τ (fun x ↦ Real.log (p x).toReal) := rfl

/-- Log-probability of the Boolean state assigning `true` to variables in `η` and `false` to all
remaining variables. -/
def stateLogProb {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (η : Finset ι) : ℝ :=
  Real.log (p (fun i ↦ decide (i ∈ η))).toReal

/-- Definitional unfolding of `stateLogProb`. -/
theorem stateLogProb_def {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (η : Finset ι) :
    stateLogProb p η = Real.log (p (fun i ↦ decide (i ∈ η))).toReal := rfl

/-- Pointwise evaluation of `stateLogProb`. -/
@[simp, grind =]
theorem stateLogProb_apply {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (η : Finset ι) :
    stateLogProb p η = Real.log (p (fun i ↦ decide (i ∈ η))).toReal := rfl

/-- Möbius-inversion definition of the model-free interaction on the Boolean subset lattice. -/
def mfiMobius {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (τ : Finset ι) : ℝ :=
  ∑ η ∈ τ.powerset, IncidenceAlgebra.mu ℝ η τ * stateLogProb p η

/-- Definitional unfolding of `mfiMobius`. -/
theorem mfiMobius_def {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (τ : Finset ι) :
    mfiMobius p τ = ∑ η ∈ τ.powerset, IncidenceAlgebra.mu ℝ η τ * stateLogProb p η := rfl

/-- **Equivalence of interactions**: the Boolean-lattice Möbius-inversion interaction
`mfiMobius p τ` coincides with the iterated Boolean-derivative interaction `mfi p τ`. -/
theorem mfiMobius_eq_mfi {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (τ : Finset ι) :
    mfiMobius p τ = mfi p τ := by
  rw [mfiMobius_def, mfi_def, outcomeInteraction_def, iterBoolDeriv_eq_sum]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  have hsub : η ⊆ τ := Finset.mem_powerset.1 hη
  have hcfg :
      (fun i ↦ decide (i ∈ η)) =
        (fun i ↦ if i ∈ η then true else if i ∈ τ then false else false) := by
    ext i
    by_cases hiη : i ∈ η
    · simp [hiη]
    · by_cases hiτ : i ∈ τ <;> simp [hiη, hiτ]
  rw [IncidenceAlgebra.mu_finset_of_subset hsub, stateLogProb_apply, hcfg]

/-- Expansion of `mfiMobius p τ` as a signed sum over local Boolean strings `s : τ → Bool`. -/
theorem mfiMobius_eq_sum_strings {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    (τ : Finset ι) :
    mfiMobius p τ =
      ∑ s : τ → Bool, (-1 : ℝ) ^ (Finset.univ.filter fun i : τ ↦ !s i).card *
        Real.log (p (fun i ↦ if h : i ∈ τ then s ⟨i, h⟩ else false)).toReal := by
  rw [mfiMobius_eq_mfi, mfi_def, outcomeInteraction_def, iterBoolDeriv_eq_sum_strings]

end InteractionsAndMobius

/-! ### 3. Explicit 1-, 2-, 3-point formulas and structural properties -/

section LowOrderAndProperties

/-- The empty-set model-free interaction equals the log-probability of the all-false configuration.
-/
@[simp]
theorem mfi_empty {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) :
    mfi p ∅ = Real.log (p (fun _ ↦ false)).toReal := by
  rw [mfi_def, outcomeInteraction_def, iterBoolDeriv_empty]

/-- Conditional distribution obtained by conditioning `p : PMF (ι → Bool)` on setting all
coordinates outside `τ` to `false`, given positivity at the all-false state. -/
def condRestFalse {ι : Type*} (p : PMF (ι → Bool)) (τ : Finset ι)
    (h0 : 0 < (p (fun _ ↦ false)).toReal) : PMF (ι → Bool) :=
  p.filter {x : ι → Bool | ∀ m ∉ τ, x m = false}
    ⟨fun _ ↦ false, fun _ _ ↦ rfl,
      (PMF.mem_support_iff p _).2 (ENNReal.toReal_pos_iff.1 h0).1.ne'⟩

/-- Definitional unfolding of `condRestFalse`. -/
theorem condRestFalse_def {ι : Type*} (p : PMF (ι → Bool)) (τ : Finset ι)
    (h0 : 0 < (p (fun _ ↦ false)).toReal) :
    condRestFalse p τ h0 =
      p.filter {x : ι → Bool | ∀ m ∉ τ, x m = false}
        ⟨fun _ ↦ false, fun _ _ ↦ rfl,
          (PMF.mem_support_iff p _).2 (ENNReal.toReal_pos_iff.1 h0).1.ne'⟩ :=
  rfl

private lemma condRestFalse_toReal_mul {ι : Type*} (p : PMF (ι → Bool)) (τ : Finset ι)
    (h0 : 0 < (p (fun _ ↦ false)).toReal) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x : ι → Bool, (∀ m ∉ τ, x m = false) →
        (condRestFalse p τ h0 x).toReal = (p x).toReal * c := by
  classical
  let s : Set (ι → Bool) := {y | ∀ m ∉ τ, y m = false}
  let Z : ENNReal := ∑' y, s.indicator p y
  have hZ0 : Z ≠ 0 := by
    intro hZ
    have hfalse : s.indicator p (fun _ ↦ false) = 0 := tsum_eq_zero_iff.1 hZ _
    have hmem : (fun _ : ι ↦ false) ∈ s := fun _ _ ↦ rfl
    rw [Set.indicator_of_mem hmem] at hfalse
    exact (ENNReal.toReal_pos_iff.1 h0).1.ne' hfalse
  have hZtop : Z ≠ ⊤ := p.tsum_coe_indicator_ne_top s
  have hinv0 : Z⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hZtop
  have hinvtop : Z⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hZ0
  refine ⟨(Z⁻¹).toReal, ENNReal.toReal_pos hinv0 hinvtop, fun x hx ↦ ?_⟩
  rw [condRestFalse_def, PMF.filter_apply]
  change (s.indicator p x * Z⁻¹).toReal = (p x).toReal * (Z⁻¹).toReal
  rw [Set.indicator_of_mem hx, ENNReal.toReal_mul]

/-- Explicit joint probability log-ratio formula for the 1-point model-free interaction `mfi p {i}`.
-/
theorem mfi_singleton {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (i : ι)
    (h1 : 0 < (p (fun k ↦ decide (k = i))).toReal)
    (h0 : 0 < (p (fun _ ↦ false)).toReal) :
    mfi p {i} =
      Real.log ((p (fun k ↦ decide (k = i))).toReal / (p (fun _ ↦ false)).toReal) := by
  rw [mfi_def, outcomeInteraction_def, iterBoolDeriv_singleton, boolDeriv_apply,
    Function.update_eq_self]
  have hx1 : Function.update (fun _ : ι ↦ false) i true = fun k ↦ decide (k = i) := by
    ext k; by_cases hk : k = i <;> simp [hk]
  rw [hx1, Real.log_div h1.ne' h0.ne']

/-- Conditional probability log-ratio formula for the 1-point model-free interaction `mfi p {i}`.
-/
theorem mfi_singleton_cond {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (i : ι)
    (h1 : 0 < (p (fun k ↦ decide (k = i))).toReal)
    (h0 : 0 < (p (fun _ ↦ false)).toReal) :
    mfi p {i} =
      Real.log
        ((condRestFalse p {i} h0 (fun k ↦ decide (k = i))).toReal /
          (condRestFalse p {i} h0 (fun _ ↦ false)).toReal) := by
  obtain ⟨c, hc, hq⟩ := condRestFalse_toReal_mul p {i} h0
  have hx1 : ∀ m ∉ ({i} : Finset ι), decide (m = i) = false := fun m hm ↦
    decide_eq_false fun h ↦ hm (h ▸ Finset.mem_singleton_self m)
  have hx0 : ∀ m ∉ ({i} : Finset ι), (false : Bool) = false := fun _ _ ↦ rfl
  rw [mfi_singleton p i h1 h0, hq _ hx1, hq _ hx0, mul_div_mul_right _ _ hc.ne']

/-- Explicit joint probability log-odds-ratio formula for the 2-point model-free interaction
`mfi p {i, j}`. -/
theorem mfi_pair {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) {i j : ι} (hij : i ≠ j)
    (h11 : 0 < (p (fun m ↦ decide (m = i ∨ m = j))).toReal)
    (h00 : 0 < (p (fun _ ↦ false)).toReal)
    (h10 : 0 < (p (fun m ↦ decide (m = i))).toReal)
    (h01 : 0 < (p (fun m ↦ decide (m = j))).toReal) :
    mfi p {i, j} =
      Real.log
        (((p (fun m ↦ decide (m = i ∨ m = j))).toReal * (p (fun _ ↦ false)).toReal) /
          ((p (fun m ↦ decide (m = i))).toReal * (p (fun m ↦ decide (m = j))).toReal)) := by
  have hi : i ∉ ({j} : Finset ι) := Finset.notMem_singleton.2 hij
  rw [mfi_def, outcomeInteraction_def, iterBoolDeriv_insert hi, iterBoolDeriv_singleton]
  simp only [boolDeriv_apply]
  have hx11 :
      Function.update (Function.update (fun _ : ι ↦ false) i true) j true =
        fun m ↦ decide (m = i ∨ m = j) := by
    ext m
    simp only [Function.update_apply]
    rcases eq_or_ne m j with rfl | hmj <;> rcases eq_or_ne m i with rfl | hmi <;>
      first | exact absurd rfl hij | simp [*]
  have hx10 :
      Function.update (Function.update (fun _ : ι ↦ false) i true) j false =
        fun m ↦ decide (m = i) := by
    ext m
    simp only [Function.update_apply]
    rcases eq_or_ne m j with rfl | hmj <;> rcases eq_or_ne m i with rfl | hmi <;>
      first | exact absurd rfl hij | simp [*]
  have hx01 :
      Function.update (Function.update (fun _ : ι ↦ false) i false) j true =
        fun m ↦ decide (m = j) := by
    ext m
    simp only [Function.update_apply]
    rcases eq_or_ne m j with rfl | hmj <;> rcases eq_or_ne m i with rfl | hmi <;>
      first | exact absurd rfl hij | simp [*]
  have hx00 :
      Function.update (Function.update (fun _ : ι ↦ false) i false) j false =
        fun _ ↦ false := by
    simp [Function.update_eq_self]
  rw [hx11, hx10, hx01, hx00, Real.log_div (mul_pos h11 h00).ne' (mul_pos h10 h01).ne',
    Real.log_mul h11.ne' h00.ne', Real.log_mul h10.ne' h01.ne']
  ring

/-- Conditional probability log-odds-ratio formula for the 2-point model-free interaction
`mfi p {i, j}`. -/
theorem mfi_pair_cond {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) {i j : ι} (hij : i ≠ j)
    (h11 : 0 < (p (fun m ↦ decide (m = i ∨ m = j))).toReal)
    (h00 : 0 < (p (fun _ ↦ false)).toReal)
    (h10 : 0 < (p (fun m ↦ decide (m = i))).toReal)
    (h01 : 0 < (p (fun m ↦ decide (m = j))).toReal) :
    mfi p {i, j} =
      Real.log
        (((condRestFalse p {i, j} h00 (fun m ↦ decide (m = i ∨ m = j))).toReal /
            (condRestFalse p {i, j} h00 (fun m ↦ decide (m = j))).toReal) *
          ((condRestFalse p {i, j} h00 (fun _ ↦ false)).toReal /
            (condRestFalse p {i, j} h00 (fun m ↦ decide (m = i))).toReal)) := by
  obtain ⟨c, hc, hq⟩ := condRestFalse_toReal_mul p {i, j} h00
  have hx11 : ∀ m ∉ ({i, j} : Finset ι), decide (m = i ∨ m = j) = false := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.1, hm.2]
  have hx00 : ∀ m ∉ ({i, j} : Finset ι), (false : Bool) = false := fun _ _ ↦ rfl
  have hx10 : ∀ m ∉ ({i, j} : Finset ι), decide (m = i) = false := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.1]
  have hx01 : ∀ m ∉ ({i, j} : Finset ι), decide (m = j) = false := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.2]
  rw [mfi_pair p hij h11 h00 h10 h01, hq _ hx11, hq _ hx01, hq _ hx00, hq _ hx10,
    mul_div_mul_right _ _ hc.ne', mul_div_mul_right _ _ hc.ne', div_mul_div_comm,
    mul_comm ((p (fun m ↦ decide (m = j))).toReal)]

private lemma update3_apply {ι : Type*} [DecidableEq ι]
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (bi bj bk : Bool) (m : ι) :
    Function.update (Function.update (Function.update (fun _ : ι ↦ false) i bi) j bj) k bk m =
      if m = i then bi else if m = j then bj else if m = k then bk else false := by
  simp only [Function.update_apply]
  by_cases hmk : m = k
  · subst hmk; simp [hik.symm, hjk.symm]
  · by_cases hmj : m = j
    · subst hmj; simp [hmk, hij.symm]
    · by_cases hmi : m = i
      · subst hmi; simp [hmk, hmj]
      · simp [hmk, hmj, hmi]

/-- Explicit 8-term joint probability log-ratio formula for the 3-point model-free interaction
`mfi p {i, j, k}`. -/
theorem mfi_triple {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h111 : 0 < (p (fun m ↦ decide (m = i ∨ m = j ∨ m = k))).toReal)
    (h100 : 0 < (p (fun m ↦ decide (m = i))).toReal)
    (h010 : 0 < (p (fun m ↦ decide (m = j))).toReal)
    (h001 : 0 < (p (fun m ↦ decide (m = k))).toReal)
    (h000 : 0 < (p (fun _ ↦ false)).toReal)
    (h011 : 0 < (p (fun m ↦ decide (m = j ∨ m = k))).toReal)
    (h101 : 0 < (p (fun m ↦ decide (m = i ∨ m = k))).toReal)
    (h110 : 0 < (p (fun m ↦ decide (m = i ∨ m = j))).toReal) :
    mfi p {i, j, k} =
      Real.log
        (((p (fun m ↦ decide (m = i ∨ m = j ∨ m = k))).toReal *
            (p (fun m ↦ decide (m = i))).toReal *
            (p (fun m ↦ decide (m = j))).toReal *
            (p (fun m ↦ decide (m = k))).toReal) /
          ((p (fun _ ↦ false)).toReal *
            (p (fun m ↦ decide (m = j ∨ m = k))).toReal *
            (p (fun m ↦ decide (m = i ∨ m = k))).toReal *
            (p (fun m ↦ decide (m = i ∨ m = j))).toReal)) := by
  have hi : i ∉ ({j, k} : Finset ι) := by simp [hij, hik]
  have hj : j ∉ ({k} : Finset ι) := Finset.notMem_singleton.2 hjk
  rw [mfi_def, outcomeInteraction_def, iterBoolDeriv_insert hi, iterBoolDeriv_insert hj,
    iterBoolDeriv_singleton]
  simp only [boolDeriv_apply]
  have hx111 :
      Function.update (Function.update (Function.update (fun _ : ι ↦ false) i true) j true)
        k true = fun m ↦ decide (m = i ∨ m = j ∨ m = k) := by
    ext m; rw [update3_apply hij hik hjk]
    rcases eq_or_ne m i with rfl | _ <;> rcases eq_or_ne m j with rfl | _ <;>
      rcases eq_or_ne m k with rfl | _ <;>
      first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | simp [*]
  have hx110 :
      Function.update (Function.update (Function.update (fun _ : ι ↦ false) i true) j true)
        k false = fun m ↦ decide (m = i ∨ m = j) := by
    ext m; rw [update3_apply hij hik hjk]
    rcases eq_or_ne m i with rfl | _ <;> rcases eq_or_ne m j with rfl | _ <;>
      rcases eq_or_ne m k with rfl | _ <;>
      first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | simp [*]
  have hx101 :
      Function.update (Function.update (Function.update (fun _ : ι ↦ false) i true) j false)
        k true = fun m ↦ decide (m = i ∨ m = k) := by
    ext m; rw [update3_apply hij hik hjk]
    rcases eq_or_ne m i with rfl | _ <;> rcases eq_or_ne m j with rfl | _ <;>
      rcases eq_or_ne m k with rfl | _ <;>
      first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | simp [*]
  have hx100 :
      Function.update (Function.update (Function.update (fun _ : ι ↦ false) i true) j false)
        k false = fun m ↦ decide (m = i) := by
    ext m; rw [update3_apply hij hik hjk]
    rcases eq_or_ne m i with rfl | _ <;> rcases eq_or_ne m j with rfl | _ <;>
      rcases eq_or_ne m k with rfl | _ <;>
      first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | simp [*]
  have hx011 :
      Function.update (Function.update (Function.update (fun _ : ι ↦ false) i false) j true)
        k true = fun m ↦ decide (m = j ∨ m = k) := by
    ext m; rw [update3_apply hij hik hjk]
    rcases eq_or_ne m i with rfl | _ <;> rcases eq_or_ne m j with rfl | _ <;>
      rcases eq_or_ne m k with rfl | _ <;>
      first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | simp [*]
  have hx010 :
      Function.update (Function.update (Function.update (fun _ : ι ↦ false) i false) j true)
        k false = fun m ↦ decide (m = j) := by
    ext m; rw [update3_apply hij hik hjk]
    rcases eq_or_ne m i with rfl | _ <;> rcases eq_or_ne m j with rfl | _ <;>
      rcases eq_or_ne m k with rfl | _ <;>
      first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | simp [*]
  have hx001 :
      Function.update (Function.update (Function.update (fun _ : ι ↦ false) i false) j false)
        k true = fun m ↦ decide (m = k) := by
    ext m; rw [update3_apply hij hik hjk]
    rcases eq_or_ne m i with rfl | _ <;> rcases eq_or_ne m j with rfl | _ <;>
      rcases eq_or_ne m k with rfl | _ <;>
      first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | simp [*]
  have hx000 :
      Function.update (Function.update (Function.update (fun _ : ι ↦ false) i false) j false)
        k false = fun _ ↦ false := by
    simp [Function.update_eq_self]
  rw [hx111, hx110, hx101, hx100, hx011, hx010, hx001, hx000]
  have hnum : 0 <
      (p (fun m ↦ decide (m = i ∨ m = j ∨ m = k))).toReal *
        (p (fun m ↦ decide (m = i))).toReal *
        (p (fun m ↦ decide (m = j))).toReal *
        (p (fun m ↦ decide (m = k))).toReal :=
    mul_pos (mul_pos (mul_pos h111 h100) h010) h001
  have hden : 0 <
      (p (fun _ ↦ false)).toReal *
        (p (fun m ↦ decide (m = j ∨ m = k))).toReal *
        (p (fun m ↦ decide (m = i ∨ m = k))).toReal *
        (p (fun m ↦ decide (m = i ∨ m = j))).toReal :=
    mul_pos (mul_pos (mul_pos h000 h011) h101) h110
  rw [Real.log_div hnum.ne' hden.ne', Real.log_mul (mul_pos (mul_pos h111 h100) h010).ne' h001.ne',
    Real.log_mul (mul_pos h111 h100).ne' h010.ne', Real.log_mul h111.ne' h100.ne',
    Real.log_mul (mul_pos (mul_pos h000 h011) h101).ne' h110.ne',
    Real.log_mul (mul_pos h000 h011).ne' h101.ne', Real.log_mul h000.ne' h011.ne']
  ring

/-- Conditional probability 8-term log-ratio formula for the 3-point model-free interaction
`mfi p {i, j, k}`. -/
theorem mfi_triple_cond {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h111 : 0 < (p (fun m ↦ decide (m = i ∨ m = j ∨ m = k))).toReal)
    (h100 : 0 < (p (fun m ↦ decide (m = i))).toReal)
    (h010 : 0 < (p (fun m ↦ decide (m = j))).toReal)
    (h001 : 0 < (p (fun m ↦ decide (m = k))).toReal)
    (h000 : 0 < (p (fun _ ↦ false)).toReal)
    (h011 : 0 < (p (fun m ↦ decide (m = j ∨ m = k))).toReal)
    (h101 : 0 < (p (fun m ↦ decide (m = i ∨ m = k))).toReal)
    (h110 : 0 < (p (fun m ↦ decide (m = i ∨ m = j))).toReal) :
    let q := condRestFalse p {i, j, k} h000
    mfi p {i, j, k} =
      Real.log
        (((q (fun m ↦ decide (m = i ∨ m = j ∨ m = k))).toReal /
            (q (fun _ ↦ false)).toReal) *
          ((q (fun m ↦ decide (m = i))).toReal /
            (q (fun m ↦ decide (m = j ∨ m = k))).toReal) *
          ((q (fun m ↦ decide (m = j))).toReal /
            (q (fun m ↦ decide (m = i ∨ m = k))).toReal) *
          ((q (fun m ↦ decide (m = k))).toReal /
            (q (fun m ↦ decide (m = i ∨ m = j))).toReal)) := by
  intro q
  obtain ⟨c, hc, hq⟩ := condRestFalse_toReal_mul p {i, j, k} h000
  have hx111 : ∀ m ∉ ({i, j, k} : Finset ι), decide (m = i ∨ m = j ∨ m = k) = false :=
    fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [hm.1, hm.2.1, hm.2.2]
  have hx000 : ∀ m ∉ ({i, j, k} : Finset ι), (false : Bool) = false := fun _ _ ↦ rfl
  have hx100 : ∀ m ∉ ({i, j, k} : Finset ι), decide (m = i) = false := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.1]
  have hx010 : ∀ m ∉ ({i, j, k} : Finset ι), decide (m = j) = false := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.2.1]
  have hx001 : ∀ m ∉ ({i, j, k} : Finset ι), decide (m = k) = false := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.2.2]
  have hx011 : ∀ m ∉ ({i, j, k} : Finset ι), decide (m = j ∨ m = k) = false := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.2.1, hm.2.2]
  have hx101 : ∀ m ∉ ({i, j, k} : Finset ι), decide (m = i ∨ m = k) = false := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.1, hm.2.2]
  have hx110 : ∀ m ∉ ({i, j, k} : Finset ι), decide (m = i ∨ m = j) = false := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.1, hm.2.1]
  rw [mfi_triple p hij hik hjk h111 h100 h010 h001 h000 h011 h101 h110]
  change _ = Real.log
    (((q _).toReal / (q _).toReal) * ((q _).toReal / (q _).toReal) *
      ((q _).toReal / (q _).toReal) * ((q _).toReal / (q _).toReal))
  rw [hq _ hx111, hq _ hx000, hq _ hx100, hq _ hx011, hq _ hx010, hq _ hx101, hq _ hx001,
    hq _ hx110, mul_div_mul_right _ _ hc.ne', mul_div_mul_right _ _ hc.ne',
    mul_div_mul_right _ _ hc.ne', mul_div_mul_right _ _ hc.ne']
  congr 1
  ring

/-- Recursive coordinate-insertion difference identity `I_{k ∪ τ} = I_τ|_{X_k = 1} - I_τ` for
`k ∉ τ`. -/
theorem mfi_insert_eq_sub {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    {k : ι} {τ : Finset ι} (hk : k ∉ τ) :
    mfi p (insert k τ) =
      iterBoolDeriv τ (fun x ↦ Real.log (p x).toReal)
        (Function.update (fun _ ↦ false) k true) - mfi p τ := by
  rw [mfi_def, outcomeInteraction_def, iterBoolDeriv_insert hk, boolDeriv_apply,
    Function.update_eq_self]
  rfl

/-- Three-variable specialization `I_{ijk} = I_{ij}|_{X_k = 1} - I_{ij}` of the recursive
difference identity. -/
theorem mfi_triple_eq_sub {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    {i j k : ι} (hik : i ≠ k) (hjk : j ≠ k) :
    mfi p {i, j, k} =
      iterBoolDeriv {i, j} (fun x ↦ Real.log (p x).toReal)
        (Function.update (fun _ ↦ false) k true) - mfi p {i, j} := by
  have hset : ({i, j, k} : Finset ι) = insert k {i, j} := by
    ext m; simp [or_comm, or_left_comm]
  have hk : k ∉ ({i, j} : Finset ι) := by
    simp [hik.symm, hjk.symm]
  rw [hset, mfi_insert_eq_sub p hk]

/-- Explicit log-odds-ratio difference identity `I_{ijk} = I_{ij}|_{X_k = 1} - I_{ij}` for three
distinct variables under positivity. -/
theorem mfi_triple_eq_sub_log {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h111 : 0 < (p (fun m ↦ decide (m = i ∨ m = j ∨ m = k))).toReal)
    (h100 : 0 < (p (fun m ↦ decide (m = i))).toReal)
    (h010 : 0 < (p (fun m ↦ decide (m = j))).toReal)
    (h001 : 0 < (p (fun m ↦ decide (m = k))).toReal)
    (h000 : 0 < (p (fun _ ↦ false)).toReal)
    (h011 : 0 < (p (fun m ↦ decide (m = j ∨ m = k))).toReal)
    (h101 : 0 < (p (fun m ↦ decide (m = i ∨ m = k))).toReal)
    (h110 : 0 < (p (fun m ↦ decide (m = i ∨ m = j))).toReal) :
    mfi p {i, j, k} =
      Real.log
        (((p (fun m ↦ decide (m = i ∨ m = j ∨ m = k))).toReal *
            (p (fun m ↦ decide (m = k))).toReal) /
          ((p (fun m ↦ decide (m = i ∨ m = k))).toReal *
            (p (fun m ↦ decide (m = j ∨ m = k))).toReal)) -
        mfi p {i, j} := by
  rw [mfi_triple p hij hik hjk h111 h100 h010 h001 h000 h011 h101 h110,
    mfi_pair p hij h110 h000 h100 h010]
  have hr1 : 0 <
      ((p (fun m ↦ decide (m = i ∨ m = j ∨ m = k))).toReal *
          (p (fun m ↦ decide (m = k))).toReal) /
        ((p (fun m ↦ decide (m = i ∨ m = k))).toReal *
          (p (fun m ↦ decide (m = j ∨ m = k))).toReal) :=
    div_pos (mul_pos h111 h001) (mul_pos h101 h011)
  have hr2 : 0 <
      ((p (fun m ↦ decide (m = i ∨ m = j))).toReal * (p (fun _ ↦ false)).toReal) /
        ((p (fun m ↦ decide (m = i))).toReal * (p (fun m ↦ decide (m = j))).toReal) :=
    div_pos (mul_pos h110 h000) (mul_pos h100 h010)
  rw [← Real.log_div hr1.ne' hr2.ne']
  congr 1
  field_simp

/-- Vanishing of the 2-point interaction `mfi p {i, j}` under conditional independence
`p(1, 1 | X_rest = 0) * p(0, 0 | X_rest = 0) = p(1, 0 | X_rest = 0) * p(0, 1 | X_rest = 0)`. -/
theorem mfi_pair_eq_zero_of_condIndep {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    {i j : ι} (hij : i ≠ j)
    (h11 : 0 < (p (fun m ↦ decide (m = i ∨ m = j))).toReal)
    (h00 : 0 < (p (fun _ ↦ false)).toReal)
    (h10 : 0 < (p (fun m ↦ decide (m = i))).toReal)
    (h01 : 0 < (p (fun m ↦ decide (m = j))).toReal)
    (hind : (p (fun m ↦ decide (m = i ∨ m = j))).toReal * (p (fun _ ↦ false)).toReal =
      (p (fun m ↦ decide (m = i))).toReal * (p (fun m ↦ decide (m = j))).toReal) :
    mfi p {i, j} = 0 := by
  rw [mfi_pair p hij h11 h00 h10 h01, hind, div_self (mul_pos h10 h01).ne', Real.log_one]

/-- Vanishing of the 2-point interaction `mfi p {i, j}` when conditional probabilities satisfy
`q(1, 1) * q(0, 0) = q(1, 0) * q(0, 1)` for `q = condRestFalse p {i, j} h00`. -/
theorem mfi_pair_eq_zero_of_condProbIndep {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    {i j : ι} (hij : i ≠ j)
    (h11 : 0 < (p (fun m ↦ decide (m = i ∨ m = j))).toReal)
    (h00 : 0 < (p (fun _ ↦ false)).toReal)
    (h10 : 0 < (p (fun m ↦ decide (m = i))).toReal)
    (h01 : 0 < (p (fun m ↦ decide (m = j))).toReal)
    (hind :
      (condRestFalse p {i, j} h00 (fun m ↦ decide (m = i ∨ m = j))).toReal *
          (condRestFalse p {i, j} h00 (fun _ ↦ false)).toReal =
        (condRestFalse p {i, j} h00 (fun m ↦ decide (m = i))).toReal *
          (condRestFalse p {i, j} h00 (fun m ↦ decide (m = j))).toReal) :
    mfi p {i, j} = 0 := by
  obtain ⟨c, hc, hq⟩ := condRestFalse_toReal_mul p {i, j} h00
  have hx11 : ∀ m ∉ ({i, j} : Finset ι), decide (m = i ∨ m = j) = false := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.1, hm.2]
  have hx00 : ∀ m ∉ ({i, j} : Finset ι), (false : Bool) = false := fun _ _ ↦ rfl
  have hx10 : ∀ m ∉ ({i, j} : Finset ι), decide (m = i) = false := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.1]
  have hx01 : ∀ m ∉ ({i, j} : Finset ι), decide (m = j) = false := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.2]
  rw [hq _ hx11, hq _ hx00, hq _ hx10, hq _ hx01] at hind
  have hc2 : c * c ≠ 0 := mul_ne_zero hc.ne' hc.ne'
  have hind' :
      (p (fun m ↦ decide (m = i ∨ m = j))).toReal * (p (fun _ ↦ false)).toReal =
        (p (fun m ↦ decide (m = i))).toReal * (p (fun m ↦ decide (m = j))).toReal := by
    apply mul_right_cancel₀ hc2
    calc
      (p (fun m ↦ decide (m = i ∨ m = j))).toReal * (p (fun _ ↦ false)).toReal * (c * c)
        = (p (fun m ↦ decide (m = i ∨ m = j))).toReal * c * ((p (fun _ ↦ false)).toReal * c) := by
          ring
      _ = (p (fun m ↦ decide (m = i))).toReal * c *
            ((p (fun m ↦ decide (m = j))).toReal * c) := hind
      _ = (p (fun m ↦ decide (m = i))).toReal * (p (fun m ↦ decide (m = j))).toReal * (c * c) := by
          ring
  exact mfi_pair_eq_zero_of_condIndep p hij h11 h00 h10 h01 hind'

/-- **Möbius inversion recovery of state log-probabilities**: `stateLogProb p τ` equals the sum of
all subset interactions `mfi p η` over `η ∈ τ.powerset`. -/
theorem stateLogProb_eq_sum_mfi {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    (τ : Finset ι) :
    stateLogProb p τ = ∑ η ∈ τ.powerset, mfi p η := by
  refine (Finset.subset_moebius_inversion_iff (mfi p) (stateLogProb p)).mpr (fun σ ↦ ?_) τ
  rw [← mfiMobius_eq_mfi, mfiMobius_def]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  rw [IncidenceAlgebra.mu_finset_of_subset (Finset.mem_powerset.1 hη), zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one]

private lemma ising_mfi_all {ι : Type*} [Fintype ι] [DecidableEq ι] (p : PMF (ι → Bool))
    (Z : ℝ) (hZ : 0 < Z) (J : Finset ι → ℝ)
    (hp : ∀ x : ι → Bool,
      (p x).toReal =
        Z⁻¹ * Real.exp (∑ η ∈ Finset.univ.erase ∅, J η * ∏ i ∈ η, if x i then (1 : ℝ) else 0))
    (τ : Finset ι) :
    mfi p τ = if τ = ∅ then -Real.log Z else J τ := by
  let J₀ : Finset ι → ℝ := fun η ↦ if η = ∅ then -Real.log Z else J η
  have hstate : ∀ ζ : Finset ι, stateLogProb p ζ = ∑ η ∈ ζ.powerset, J₀ η := by
    intro ζ
    rw [stateLogProb_apply, hp,
      Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    have hfull :
        ∑ η : Finset ι, J₀ η * ∏ i ∈ η, (if decide (i ∈ ζ) then (1 : ℝ) else 0) =
          -Real.log Z +
            ∑ η ∈ Finset.univ.erase ∅,
              J η * ∏ i ∈ η, (if decide (i ∈ ζ) then (1 : ℝ) else 0) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset ι))]
      simp only [J₀, ↓reduceIte, Finset.prod_empty, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun η hη ↦ ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hη)]
    rw [← hfull]
    have hprod :
        ∀ η : Finset ι,
          J₀ η * (∏ i ∈ η, if decide (i ∈ ζ) then (1 : ℝ) else 0) =
            if η ∈ ζ.powerset then J₀ η else 0 := by
      intro η
      by_cases hsub : η ⊆ ζ
      · have h1 : (∏ i ∈ η, if decide (i ∈ ζ) then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [hsub hi]
        rw [h1, mul_one, ite_eq_left (Finset.mem_powerset.2 hsub)]
      · obtain ⟨i, hiη, hiζ⟩ := Finset.not_subset.1 hsub
        have h0 : (∏ i ∈ η, if decide (i ∈ ζ) then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero hiη (by simp [hiζ])
        rw [h0, mul_zero, ite_eq_right (fun h ↦ hsub (Finset.mem_powerset.1 h))]
    simp_rw [hprod, ← Finset.sum_filter]
    congr 1
    ext η
    simp
  have h1 := (Finset.subset_moebius_inversion_iff (mfi p) (stateLogProb p)).1
    (stateLogProb_eq_sum_mfi p) τ
  have h2 := (Finset.subset_moebius_inversion_iff J₀ (stateLogProb p)).1 hstate τ
  exact h1.trans h2.symm

/-- Empty-set interaction of a Boltzmann/Ising distribution equals `-Real.log Z`. -/
theorem ising_mfi_empty {ι : Type*} [Fintype ι] [DecidableEq ι] (p : PMF (ι → Bool))
    (Z : ℝ) (hZ : 0 < Z) (J : Finset ι → ℝ)
    (hp : ∀ x : ι → Bool,
      (p x).toReal =
        Z⁻¹ * Real.exp (∑ η ∈ Finset.univ.erase ∅, J η * ∏ i ∈ η, if x i then (1 : ℝ) else 0)) :
    mfi p ∅ = -Real.log Z := by
  simpa using ising_mfi_all p Z hZ J hp ∅

/-- Nonempty subset interaction `mfi p τ` of a Boltzmann/Ising distribution recovers `J τ`. -/
theorem ising_mfi_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] (p : PMF (ι → Bool))
    (Z : ℝ) (hZ : 0 < Z) (J : Finset ι → ℝ)
    (hp : ∀ x : ι → Bool,
      (p x).toReal =
        Z⁻¹ * Real.exp (∑ η ∈ Finset.univ.erase ∅, J η * ∏ i ∈ η, if x i then (1 : ℝ) else 0))
    {τ : Finset ι} (hτ : τ.Nonempty) :
    mfi p τ = J τ := by
  rw [ising_mfi_all p Z hZ J hp τ, ite_eq_right hτ.ne_empty]

/-- **Ising-coupling identification**: in an exponential-family Boolean model
`p(x) = Z⁻¹ exp(∑_{η ≠ ∅} J_η ∏_{i ∈ η} x_i)` with `Z > 0`, `mfi p ∅ = -Real.log Z` and
`mfi p τ = J τ` for every nonempty subset `τ`. -/
theorem ising_mfi_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (p : PMF (ι → Bool))
    (Z : ℝ) (hZ : 0 < Z) (J : Finset ι → ℝ)
    (hp : ∀ x : ι → Bool,
      (p x).toReal =
        Z⁻¹ * Real.exp (∑ η ∈ Finset.univ.erase ∅, J η * ∏ i ∈ η, if x i then (1 : ℝ) else 0)) :
    mfi p ∅ = -Real.log Z ∧ ∀ τ : Finset ι, τ.Nonempty → mfi p τ = J τ :=
  ⟨ising_mfi_empty p Z hZ J hp, fun _ hτ ↦ ising_mfi_nonempty p Z hZ J hp hτ⟩

end LowOrderAndProperties

/-! ### 4. Categorical interactions on product lattices -/

section CategoricalInteractions

/-- Closed Möbius formula on a finite product of locally finite linear orders:
`μ(a, b) = ∏ i, if a i = b i then 1 else if a i ⋖ b i then -1 else 0`. -/
theorem mu_pi_linearOrder_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, LinearOrder (α i)] [∀ i, LocallyFiniteOrder (α i)]
    [∀ i, DecidableRel (α := α i) (· ⋖ ·)] (a b : ∀ i, α i) :
    IncidenceAlgebra.mu ℝ a b =
      ∏ i : ι, if a i = b i then (1 : ℝ) else if a i ⋖ b i then -1 else 0 := by
  rw [IncidenceAlgebra.mu_pi_apply]
  exact Finset.prod_congr rfl fun i _ ↦ IncidenceAlgebra.mu_linearOrder_apply (a i) (b i)

private lemma fin3_factor_two (x : Fin 3) :
    (if x = 2 then (1 : ℝ) else if x ⋖ 2 then -1 else 0) =
      if x = 2 then (1 : ℝ) else if x = 1 then -1 else 0 := by
  fin_cases x
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)]
  · simp

private lemma mu_fin3_pair_eval (s : Fin 2 → Fin 3) :
    IncidenceAlgebra.mu ℝ s ![(2 : Fin 3), 2] =
      (if s 0 = 2 then (1 : ℝ) else if s 0 = 1 then -1 else 0) *
      (if s 1 = 2 then (1 : ℝ) else if s 1 = 1 then -1 else 0) := by
  rw [mu_pi_linearOrder_apply, Fin.prod_univ_two]
  have h0 : (![(2 : Fin 3), 2] : Fin 2 → Fin 3) 0 = 2 := rfl
  have h1 : (![(2 : Fin 3), 2] : Fin 2 → Fin 3) 1 = 2 := rfl
  rw [h0, h1, fin3_factor_two (s 0), fin3_factor_two (s 1)]

/-- Top diagonal Möbius value `μ((2, 2), (2, 2)) = 1` on `Fin 2 → Fin 3`. -/
theorem mu_fin3_pair_top :
    IncidenceAlgebra.mu ℝ ![(2 : Fin 3), 2] ![(2 : Fin 3), 2] = 1 := by
  simp

/-- Sub-diagonal Möbius value `μ((1, 1), (2, 2)) = 1` on `Fin 2 → Fin 3`. -/
theorem mu_fin3_pair_diag :
    IncidenceAlgebra.mu ℝ ![(1 : Fin 3), 1] ![(2 : Fin 3), 2] = 1 := by
  rw [mu_fin3_pair_eval]
  norm_num

/-- Off-diagonal Möbius values `μ((2, 1), (2, 2)) = -1` and `μ((1, 2), (2, 2)) = -1` on
`Fin 2 → Fin 3`. -/
theorem mu_fin3_pair_off :
    IncidenceAlgebra.mu ℝ ![(2 : Fin 3), 1] ![(2 : Fin 3), 2] = -1 ∧
      IncidenceAlgebra.mu ℝ ![(1 : Fin 3), 2] ![(2 : Fin 3), 2] = -1 := by
  rw [mu_fin3_pair_eval, mu_fin3_pair_eval]
  norm_num

/-- Vanishing of `μ(s, (2, 2))` on `Fin 2 → Fin 3` for every state `s` outside
`{(2, 2), (1, 1), (2, 1), (1, 2)}`. -/
theorem mu_fin3_pair_eq_zero_of_not_mem {s : Fin 2 → Fin 3}
    (hs : s ∉ ({![2, 2], ![1, 1], ![2, 1], ![1, 2]} : Finset (Fin 2 → Fin 3))) :
    IncidenceAlgebra.mu ℝ s ![(2 : Fin 3), 2] = 0 := by
  rw [mu_fin3_pair_eval]
  have hs0 : s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 := by omega
  have hs1 : s 1 = 0 ∨ s 1 = 1 ∨ s 1 = 2 := by omega
  rcases hs0 with h0 | h0 | h0 <;> rcases hs1 with h1 | h1 | h1
  · simp [h0]
  · simp [h0]
  · simp [h0]
  · simp [h1]
  · exfalso; apply hs
    have heq : s = ![1, 1] := funext fun i ↦ by fin_cases i <;> assumption
    simp [heq]
  · exfalso; apply hs
    have heq : s = ![1, 2] := funext fun i ↦ by fin_cases i <;> assumption
    simp [heq]
  · simp [h1]
  · exfalso; apply hs
    have heq : s = ![2, 1] := funext fun i ↦ by fin_cases i <;> assumption
    simp [heq]
  · exfalso; apply hs
    have heq : s = ![2, 2] := funext fun i ↦ by fin_cases i <;> assumption
    simp [heq]

/-- Pairwise categorical interaction `I(X_i : a₀ → a₁, X_j : b₀ → b₁ | X_rest = 0)` on a
product state space `ι → α` with baseline value `0 : α`. -/
def catInteraction2 {ι α : Type*} [DecidableEq ι] [Zero α] (p : PMF (ι → α))
    (i j : ι) (a₀ a₁ b₀ b₁ : α) : ℝ :=
  let x₁₁ := Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₁) i a₁
  let x₀₀ := Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₀) i a₀
  let x₁₀ := Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₀) i a₁
  let x₀₁ := Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₁) i a₀
  Real.log (((p x₁₁).toReal * (p x₀₀).toReal) / ((p x₁₀).toReal * (p x₀₁).toReal))

/-- Definitional unfolding of `catInteraction2`. -/
theorem catInteraction2_def {ι α : Type*} [DecidableEq ι] [Zero α] (p : PMF (ι → α))
    (i j : ι) (a₀ a₁ b₀ b₁ : α) :
    catInteraction2 p i j a₀ a₁ b₀ b₁ =
      Real.log
        (((p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₁) i a₁)).toReal *
            (p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₀) i a₀)).toReal) /
          ((p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₀) i a₁)).toReal *
            (p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₁) i a₀)).toReal)) :=
  rfl

/-- **Transitivity (additivity) of categorical 2-point interactions** along intermediate values
`a₀ → a₁ → a₂`:
`catInteraction2 p i j a₀ a₁ b₀ b₁ + catInteraction2 p i j a₁ a₂ b₀ b₁ =
catInteraction2 p i j a₀ a₂ b₀ b₁` under positivity. -/
theorem catInteraction2_trans {ι α : Type*} [DecidableEq ι] [Zero α] (p : PMF (ι → α))
    (i j : ι) (a₀ a₁ a₂ b₀ b₁ : α)
    (h00 : 0 < (p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₀) i a₀)).toReal)
    (h01 : 0 < (p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₁) i a₀)).toReal)
    (h10 : 0 < (p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₀) i a₁)).toReal)
    (h11 : 0 < (p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₁) i a₁)).toReal)
    (h20 : 0 < (p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₀) i a₂)).toReal)
    (h21 : 0 < (p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₁) i a₂)).toReal) :
    catInteraction2 p i j a₀ a₁ b₀ b₁ + catInteraction2 p i j a₁ a₂ b₀ b₁ =
      catInteraction2 p i j a₀ a₂ b₀ b₁ := by
  rw [catInteraction2_def, catInteraction2_def, catInteraction2_def]
  have hr1 : 0 <
      ((p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₁) i a₁)).toReal *
          (p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₀) i a₀)).toReal) /
        ((p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₀) i a₁)).toReal *
          (p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₁) i a₀)).toReal) :=
    div_pos (mul_pos h11 h00) (mul_pos h10 h01)
  have hr2 : 0 <
      ((p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₁) i a₂)).toReal *
          (p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₀) i a₁)).toReal) /
        ((p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₀) i a₂)).toReal *
          (p (Function.update (Function.update (fun _ : ι ↦ (0 : α)) j b₁) i a₁)).toReal) :=
    div_pos (mul_pos h21 h10) (mul_pos h20 h11)
  rw [← Real.log_mul hr1.ne' hr2.ne']
  congr 1
  field_simp

/-- Identification of the Möbius inversion at `(2, 2)` on `Fin 2 → Fin 3` with
`catInteraction2 p 0 1 1 2 1 2`. -/
theorem catInteraction2_fin3_eq_mobius (p : PMF (Fin 2 → Fin 3))
    (h22 : 0 < (p ![2, 2]).toReal)
    (h11 : 0 < (p ![1, 1]).toReal)
    (h21 : 0 < (p ![2, 1]).toReal)
    (h12 : 0 < (p ![1, 2]).toReal) :
    ∑ s : Fin 2 → Fin 3, IncidenceAlgebra.mu ℝ s ![(2 : Fin 3), 2] * Real.log (p s).toReal =
      catInteraction2 p 0 1 1 2 1 2 := by
  let S : Finset (Fin 2 → Fin 3) := {![2, 2], ![1, 1], ![2, 1], ![1, 2]}
  have hsub :
      ∑ s : Fin 2 → Fin 3,
          IncidenceAlgebra.mu ℝ s ![(2 : Fin 3), 2] * Real.log (p s).toReal =
        ∑ s ∈ S, IncidenceAlgebra.mu ℝ s ![(2 : Fin 3), 2] * Real.log (p s).toReal := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun s _ hs ↦ ?_
    rw [mu_fin3_pair_eq_zero_of_not_mem hs, zero_mul]
  have hne1 : (![(2 : Fin 3), 2] : Fin 2 → Fin 3) ∉ ({![1, 1], ![2, 1], ![1, 2]} : Finset _) := by
    decide
  have hne2 : (![(1 : Fin 3), 1] : Fin 2 → Fin 3) ∉ ({![2, 1], ![1, 2]} : Finset _) := by
    decide
  have hne3 : (![(2 : Fin 3), 1] : Fin 2 → Fin 3) ≠ ![1, 2] := by
    decide
  rw [hsub, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3,
    mu_fin3_pair_top, mu_fin3_pair_diag, mu_fin3_pair_off.1, mu_fin3_pair_off.2,
    catInteraction2_def]
  have hx22 :
      Function.update (Function.update (fun _ : Fin 2 ↦ (0 : Fin 3)) 1 2) 0 2 = ![2, 2] := by
    ext i; fin_cases i <;> rfl
  have hx11 :
      Function.update (Function.update (fun _ : Fin 2 ↦ (0 : Fin 3)) 1 1) 0 1 = ![1, 1] := by
    ext i; fin_cases i <;> rfl
  have hx21 :
      Function.update (Function.update (fun _ : Fin 2 ↦ (0 : Fin 3)) 1 1) 0 2 = ![2, 1] := by
    ext i; fin_cases i <;> rfl
  have hx12 :
      Function.update (Function.update (fun _ : Fin 2 ↦ (0 : Fin 3)) 1 2) 0 1 = ![1, 2] := by
    ext i; fin_cases i <;> rfl
  rw [hx22, hx11, hx21, hx12,
    Real.log_div (mul_pos h22 h11).ne' (mul_pos h21 h12).ne',
    Real.log_mul h22.ne' h11.ne', Real.log_mul h21.ne' h12.ne']
  ring

end CategoricalInteractions

/-! ### 5. Domain-authentic non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on a non-product two-spin Ising distribution over `Fin 2 → Bool`
(coupling `J {0, 1} = Real.log 2`, partition function `Z = 5`) and a non-uniform categorical
distribution over `Fin 2 → Fin 3`. -/
theorem mfi_and_catInteraction2_witness :
    (∃ p : PMF (Fin 2 → Bool),
      mfi p ∅ = -Real.log 5 ∧
      mfi p {0} = 0 ∧
      mfi p {0, 1} = Real.log 2 ∧
      mfiMobius p {0, 1} = mfi p {0, 1}) ∧
    (∃ q : PMF (Fin 2 → Fin 3),
      catInteraction2 q 0 1 0 1 0 1 + catInteraction2 q 0 1 1 2 0 1 =
        catInteraction2 q 0 1 0 2 0 1 ∧
      catInteraction2 q 0 1 0 2 0 1 ≠ 0) := by
  refine ⟨?_, ?_⟩
  · let w : (Fin 2 → Bool) → ENNReal := fun x ↦
      if x 0 && x 1 then ENNReal.ofReal (2 / 5) else ENNReal.ofReal (1 / 5)
    have hw_sum : ∑ x : Fin 2 → Bool, w x = 1 := by
      have hcard : (Finset.univ : Finset (Fin 2 → Bool)).card = 4 := by decide
      have hsum_real : ∑ x : Fin 2 → Bool,
          (if x 0 && x 1 then (2 / 5 : ℝ) else 1 / 5) = 1 := by
        have h1 :
            ∑ x : Fin 2 → Bool, (if x 0 && x 1 then (2 / 5 : ℝ) else 1 / 5) =
              ∑ x : Fin 2 → Bool, ((1 / 5 : ℝ) + if x = ![true, true] then 1 / 5 else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have h0 : x 0 = false ∨ x 0 = true := Bool.dichotomy (x 0)
          have h1 : x 1 = false ∨ x 1 = true := Bool.dichotomy (x 1)
          rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
          · have hne : x ≠ ![true, true] := fun h ↦ by
              have := congr_fun h 0; simp [h0] at this
            simp [h0, hne]
          · have hne : x ≠ ![true, true] := fun h ↦ by
              have := congr_fun h 0; simp [h0] at this
            simp [h0, hne]
          · have hne : x ≠ ![true, true] := fun h ↦ by
              have := congr_fun h 1; simp [h1] at this
            simp [h0, h1, hne]
          · have heq : x = ![true, true] := funext fun i ↦ by fin_cases i <;> assumption
            simp [heq]; norm_num
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, hcard, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true, nsmul_eq_mul]
        norm_num
      have hnonneg : ∀ x : Fin 2 → Bool,
          0 ≤ (if x 0 && x 1 then (2 / 5 : ℝ) else 1 / 5) := fun x ↦ by
        split_ifs <;> norm_num
      have hw_eq : w = fun x ↦ ENNReal.ofReal (if x 0 && x 1 then (2 / 5 : ℝ) else 1 / 5) := by
        ext x; simp only [w]; split_ifs <;> rfl
      rw [hw_eq, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnonneg x), hsum_real,
        ENNReal.ofReal_one]
    let p : PMF (Fin 2 → Bool) := PMF.ofFintype w hw_sum
    let J : Finset (Fin 2) → ℝ := fun η ↦ if η = {0, 1} then Real.log 2 else 0
    have hp_ising : ∀ x : Fin 2 → Bool,
        (p x).toReal =
          (5 : ℝ)⁻¹ *
            Real.exp (∑ η ∈ Finset.univ.erase ∅, J η * ∏ i ∈ η, if x i then (1 : ℝ) else 0) := by
      intro x
      have hne_empty : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
      have hmem : ({0, 1} : Finset (Fin 2)) ∈ Finset.univ.erase ∅ :=
        Finset.mem_erase.2 ⟨hne_empty, Finset.mem_univ _⟩
      have hsum_J :
          ∑ η ∈ Finset.univ.erase ∅, J η * (∏ i ∈ η, if x i then (1 : ℝ) else 0) =
            Real.log 2 * (∏ i ∈ ({0, 1} : Finset (Fin 2)), if x i then (1 : ℝ) else 0) := by
        rw [← Finset.add_sum_erase _ _ hmem]
        have hzero :
            ∑ η ∈ (Finset.univ.erase ∅).erase ({0, 1} : Finset (Fin 2)),
              J η * (∏ i ∈ η, if x i then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun η hη ↦ by
            simp [J, (Finset.mem_erase.1 hη).1]
        rw [hzero, add_zero]
        simp [J]
      have hprod_x :
          (∏ i ∈ ({0, 1} : Finset (Fin 2)), if x i then (1 : ℝ) else 0) =
            if x 0 && x 1 then (1 : ℝ) else 0 := by
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        rw [Finset.prod_pair h01]
        cases x 0 <;> cases x 1 <;> simp
      rw [hsum_J, hprod_x]
      change (w x).toReal = _
      cases h0 : x 0 <;> cases h1 : x 1
      · simp [w, h0, h1]
      · simp [w, h0, h1]
      · simp [w, h0, h1]
      · simp only [w, h0, h1, Bool.and_self, ite_true]
        rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 5), mul_one,
          Real.exp_log (by norm_num)]
        ring
    have hising := ising_mfi_eq p 5 (by norm_num) J hp_ising
    refine ⟨p, hising.1, ?_, ?_, mfiMobius_eq_mfi p {0, 1}⟩
    · have h0ne : ({0} : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
      rw [hising.2 {0} h0ne]
      have hne01 : ({0} : Finset (Fin 2)) ≠ {0, 1} := by decide
      simp [J, hne01]
    · have h01ne : ({0, 1} : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_insert_self 0 {1}⟩
      rw [hising.2 {0, 1} h01ne]
      simp [J]
  · let u : (Fin 2 → Fin 3) → ENNReal := fun x ↦
      if x = ![2, 1] then ENNReal.ofReal (2 / 9)
      else if x = ![0, 2] then 0
      else ENNReal.ofReal (1 / 9)
    have hu_sum : ∑ x : Fin 2 → Fin 3, u x = 1 := by
      have hne21_02 : (![(2 : Fin 3), 1] : Fin 2 → Fin 3) ≠ ![0, 2] := by decide
      have hu_eq : u = fun x : Fin 2 → Fin 3 ↦
          ENNReal.ofReal ((1 / 9 : ℝ) +
            (if x = ![2, 1] then 1 / 9 else 0) -
            (if x = ![0, 2] then 1 / 9 else 0)) := by
        ext x
        simp only [u]
        by_cases h1 : x = ![2, 1]
        · subst h1; simp [hne21_02]; norm_num
        · by_cases h2 : x = ![0, 2]
          · subst h2; simp [hne21_02.symm]
          · simp [h1, h2]
      have hnonneg : ∀ x : Fin 2 → Fin 3,
          0 ≤ ((1 / 9 : ℝ) + (if x = ![2, 1] then 1 / 9 else 0) -
            (if x = ![0, 2] then 1 / 9 else 0)) := fun x ↦ by
        split_ifs <;> norm_num
      have hsum_real :
          ∑ x : Fin 2 → Fin 3,
            ((1 / 9 : ℝ) + (if x = ![2, 1] then 1 / 9 else 0) -
              (if x = ![0, 2] then 1 / 9 else 0)) = 1 := by
        let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
          { toFun := fun x ↦ (x 0, x 1)
            invFun := fun p ↦ ![p.1, p.2]
            left_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl
            right_inv := fun p ↦ by ext <;> rfl }
        have hpi :
            (∑ x : Fin 2 → Fin 3,
              ((1 / 9 : ℝ) + (if x = ![2, 1] then 1 / 9 else 0) -
                (if x = ![0, 2] then 1 / 9 else 0))) =
              ∑ a : Fin 3, ∑ b : Fin 3,
                ((1 / 9 : ℝ) + (if a = 2 ∧ b = 1 then 1 / 9 else 0) -
                  (if a = 0 ∧ b = 2 then 1 / 9 else 0)) := by
          rw [← Fintype.sum_prod_type']
          refine Fintype.sum_equiv e _ _ fun x ↦ ?_
          have h21 : (x = (![(2 : Fin 3), 1] : Fin 2 → Fin 3)) ↔ x 0 = 2 ∧ x 1 = 1 :=
            ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1⟩,
              fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩
          have h02 : (x = (![(0 : Fin 3), 2] : Fin 2 → Fin 3)) ↔ x 0 = 0 ∧ x 1 = 2 :=
            ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1⟩,
              fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩
          simp only [e, Equiv.coe_fn_mk, h21, h02]
        rw [hpi, Fin.sum_univ_three]
        simp only [Fin.sum_univ_three]
        norm_num
      rw [hu_eq, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnonneg x), hsum_real,
        ENNReal.ofReal_one]
    let q : PMF (Fin 2 → Fin 3) := PMF.ofFintype u hu_sum
    have hq_val : ∀ (a b : Fin 3), b ≠ 2 →
        (q (Function.update (Function.update (fun _ : Fin 2 ↦ (0 : Fin 3)) 1 b) 0 a)).toReal =
          if a = 2 ∧ b = 1 then (2 / 9 : ℝ) else 1 / 9 := by
      intro a b hb2
      have hcfg :
          Function.update (Function.update (fun _ : Fin 2 ↦ (0 : Fin 3)) 1 b) 0 a = ![a, b] :=
        funext fun i ↦ by fin_cases i <;> rfl
      rw [hcfg]
      change (u ![a, b]).toReal = _
      have heq21 : (![a, b] = (![(2 : Fin 3), 1] : Fin 2 → Fin 3)) ↔ a = 2 ∧ b = 1 := by
        constructor
        · intro h; exact ⟨congr_fun h 0, congr_fun h 1⟩
        · rintro ⟨rfl, rfl⟩; rfl
      have hne02 : (![a, b] : Fin 2 → Fin 3) ≠ ![0, 2] := fun h ↦ hb2 (congr_fun h 1)
      by_cases h1 : a = 2 ∧ b = 1
      · simp [u, h1]; norm_num
      · simp [u, mt heq21.1 h1, hne02, h1]
    refine ⟨q, ?_, ?_⟩
    · refine catInteraction2_trans q 0 1 0 1 2 0 1 ?_ ?_ ?_ ?_ ?_ ?_ <;>
        · rw [hq_val _ _ (by decide)]; norm_num
    · rw [catInteraction2_def, hq_val 2 1 (by decide), hq_val 0 0 (by decide),
        hq_val 2 0 (by decide), hq_val 0 1 (by decide)]
      norm_num [Real.log_eq_zero]

end Witnesses

end Papers.arxiv_2205_04440
