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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2205_04440.MobiusEntropy
public import Papers.arxiv_2205_04440.ModelFreeInteractions

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Logic Gates, Higher-Order Synergy, and Outeractions

This module formalizes Section 4.1 (Tables 1–3 and 2- and 3-input logic gates) of
`infoPaper_for_arxiv.tex` (Abel Jansma, *"Higher-Order Interactions and Their Duals Reveal Synergy
and Logical Dependence beyond Shannon-Information"*, `arXiv:2205.04440v2`, *Entropy* 2023):

- **Two-input logic gates & noisy PMFs**: `LogicGate2` (`xnor`, `xor`, `and`, `or`, `nand`, `nor`),
  `LogicGate2.eval`, `LogicGate2.neg`, `noisyGatePMF`, and `noiselessGatePMF`.
- **Three-point interactions & negation symmetry**: `flipCoord`, `mfi_flip_coord`,
  `mfi_noisyGate_neg`, explicit 3-point interactions (`mfi_noisyGate_xnor`, `mfi_noisyGate_xor`,
  `mfi_noisyGate_and`, `mfi_noisyGate_or`, `mfi_noisyGate_nand`, `mfi_noisyGate_nor`), and Table 1
  (`noisyGate_mfi_table`).
- **Three-input logic gates & pure synergy**: `LogicGate3` (`xor3`, `and3`, `or3`),
  `LogicGate3.eval`, `noisyGate3PMF`, `noiselessGate3PMF`, 4-point interactions
  (`mfi_noisyGate3_xor3`, `mfi_noisyGate3_and3`, `mfi_noisyGate3_or3`), and vanishing pairwise
  mutual information for `xor`/`xnor` and `xor3`.
- **Marginal entropies & 3-variable mutual information**: subset entropies
  `InformationTheory.subsetEntropyReal` for all nonempty subsets of `{0, 1, 2}` and all six
  gates, `higherMutualInfo`, and Table 2 (`noiselessGate_entropy_table`).
- **In- and outeractions**: `gateOuteraction3`, `signedOuteraction3`, `symSignedOuteraction3`,
  Table 3 (`noisyGate_inOuteraction_table`), `signedOuteraction3_injective`,
  `symSignedOuteraction3_injective`, and `noisyGate_signedOuteraction3_hierarchy`.
- **Non-vacuity witness**: `logicGates_witness`.

## Source correspondence (`infoPaper_for_arxiv.tex`, `arXiv:2205.04440v2`)

- 2-input gates & noisy PMFs: `LogicGate2`, `LogicGate2.eval`, `LogicGate2.neg`, `noisyGatePMF`,
  `noiselessGatePMF`.
- Section 4.1 & Table 1: `mfi_flip_coord`, `mfi_noisyGate_neg`,
  `mfi_noisyGate_xnor`..`mfi_noisyGate_nor`, `noisyGate_mfi_table`.
- 3-input gates & pure synergy: `LogicGate3`, `noisyGate3PMF`, `noiselessGate3PMF`,
  `mfi_noisyGate3_xor3`, `mfi_noisyGate3_and3`, `mfi_noisyGate3_or3`,
  `higherMutualInfo_noiselessGate_xor_02`, `higherMutualInfo_noiselessGate_xor_12`,
  `higherMutualInfo_noiselessGate_xnor_02`, `higherMutualInfo_noiselessGate_xnor_12`,
  `higherMutualInfo_noiselessGate3_xor3_01`, `mutualInfoRV_noiselessGate3_xor3_pair_output`.
- Section 4.1 & Table 2: `subsetEntropyReal_noiselessGate_0`, `subsetEntropyReal_noiselessGate_1`,
  `subsetEntropyReal_noiselessGate_01`, `subsetEntropyReal_noiselessGate_012`,
  `subsetEntropyReal_noiselessGate_xnor_2`, `subsetEntropyReal_noiselessGate_xor_2`,
  `subsetEntropyReal_noiselessGate_2_of_imbalanced`, `higherMutualInfo_noiselessGate_xnor_012`,
  `higherMutualInfo_noiselessGate_xor_012`, `higherMutualInfo_noiselessGate_012_of_imbalanced`,
  `noiselessGate_entropy_table`.
- Table 3, separation & hierarchy: `gateOuteraction3`, `signedOuteraction3`,
  `symSignedOuteraction3`, `noisyGate_inOuteraction_table`, `signedOuteraction3_injective`,
  `symSignedOuteraction3_injective`, `noisyGate_signedOuteraction3_hierarchy`.

## Formalization notes

1. **Missing minus sign on output marginal entropy $H(C)$ in Table 2 (`infoPaper_for_arxiv.tex`,
   Section 4.1, Table 2, `arXiv:2205.04440v2`)**: For noiseless `AND`, `OR`, `NAND`, and `NOR`,
   Table 2 prints $H(C) = \log \frac{3^{3/4}}{4} < 0$ (since $27 < 256$), whereas Shannon entropy
   is nonnegative: $H(C) = -\frac{3}{4} \log \frac{3}{4} - \frac{1}{4} \log \frac{1}{4} =
   -\log \left(\frac{3^{3/4}}{4}\right) = 2 \log 2 - \frac{3}{4} \log 3 > 0$
   (`subsetEntropyReal_noiselessGate_2_of_imbalanced`), matching the text immediately above Table 2.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2205_04440

/-! ### 1. Six 2-input logic gates and noisy gate PMFs -/

section TwoInputGates

/-- The six non-trivial symmetric 2-input Boolean logic gates. -/
inductive LogicGate2 : Type
  | xnor | xor | and | or | nand | nor
  deriving DecidableEq, Repr

instance : Fintype LogicGate2 where
  elems := {.xnor, .xor, .and, .or, .nand, .nor}
  complete g := by cases g <;> simp

/-- Boolean truth-table evaluator for a 2-input logic gate `g : LogicGate2`. -/
def LogicGate2.eval : LogicGate2 → Bool → Bool → Bool
  | .xnor, a, b => a == b
  | .xor, a, b => Bool.xor a b
  | .and, a, b => a && b
  | .or, a, b => a || b
  | .nand, a, b => !(a && b)
  | .nor, a, b => !(a || b)

/-- Definitional unfolding of `LogicGate2.eval`. -/
theorem LogicGate2.eval_def (g : LogicGate2) (a b : Bool) :
    g.eval a b = match g with
      | .xnor => a == b | .xor => Bool.xor a b | .and => a && b
      | .or => a || b | .nand => !(a && b) | .nor => !(a || b) := by
  cases g <;> rfl

@[simp, grind =] theorem LogicGate2.eval_xnor (a b : Bool) :
    LogicGate2.eval .xnor a b = (a == b) := rfl
@[simp, grind =] theorem LogicGate2.eval_xor (a b : Bool) :
    LogicGate2.eval .xor a b = Bool.xor a b := rfl
@[simp, grind =] theorem LogicGate2.eval_and (a b : Bool) :
    LogicGate2.eval .and a b = (a && b) := rfl
@[simp, grind =] theorem LogicGate2.eval_or (a b : Bool) :
    LogicGate2.eval .or a b = (a || b) := rfl
@[simp, grind =] theorem LogicGate2.eval_nand (a b : Bool) :
    LogicGate2.eval .nand a b = !(a && b) := rfl
@[simp, grind =] theorem LogicGate2.eval_nor (a b : Bool) :
    LogicGate2.eval .nor a b = !(a || b) := rfl

/-- Logical complement (output negation) on `LogicGate2`. -/
def LogicGate2.neg : LogicGate2 → LogicGate2
  | .xnor => .xor
  | .xor => .xnor
  | .and => .nand
  | .or => .nor
  | .nand => .and
  | .nor => .or

/-- Definitional unfolding of `LogicGate2.neg`. -/
theorem LogicGate2.neg_def (g : LogicGate2) :
    g.neg = match g with
      | .xnor => .xor | .xor => .xnor | .and => .nand
      | .or => .nor | .nand => .and | .nor => .or := rfl

@[simp, grind =] theorem LogicGate2.neg_xnor : LogicGate2.neg .xnor = .xor := rfl
@[simp, grind =] theorem LogicGate2.neg_xor : LogicGate2.neg .xor = .xnor := rfl
@[simp, grind =] theorem LogicGate2.neg_and : LogicGate2.neg .and = .nand := rfl
@[simp, grind =] theorem LogicGate2.neg_or : LogicGate2.neg .or = .nor := rfl
@[simp, grind =] theorem LogicGate2.neg_nand : LogicGate2.neg .nand = .and := rfl
@[simp, grind =] theorem LogicGate2.neg_nor : LogicGate2.neg .nor = .or := rfl

/-- Double logical complement is the identity on `LogicGate2`. -/
@[simp, grind =]
theorem LogicGate2.neg_neg (g : LogicGate2) : g.neg.neg = g := by cases g <;> rfl

/-- Evaluating `g.neg` negates the Boolean output of `g.eval`. -/
@[simp, grind =]
theorem LogicGate2.eval_neg (g : LogicGate2) (a b : Bool) :
    g.neg.eval a b = !(g.eval a b) := by cases g <;> cases a <;> cases b <;> rfl

private def fin3BoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv x := funext fun i ↦ by fin_cases i <;> rfl
  right_inv t := by ext <;> rfl

private lemma sum_fin3_bool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    ∑ x : Fin 3 → Bool, f x = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv fin3BoolEquiv f (fun t ↦ f ![t.1, t.2.1, t.2.2])
    fun x ↦ congrArg f (fin3BoolEquiv.left_inv x).symm

/-- Joint probability mass function on `Fin 3 → Bool` for a noisy 2-input logic gate `g`, assigning
`p` to states `(a, b, c)` with `c = g.eval a b` and `ε` to the remaining four states. -/
def noisyGatePMF (g : LogicGate2) (p ε : ℝ) (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (hsum : 4 * p + 4 * ε = 1) : PMF (Fin 3 → Bool) :=
  PMF.ofFintype
    (fun x : Fin 3 → Bool ↦
      if x 2 == g.eval (x 0) (x 1) then ENNReal.ofReal p else ENNReal.ofReal ε)
    (by
      rw [sum_fin3_bool]
      have hinner : ∀ a b : Bool,
          (∑ c : Bool,
            if (![a, b, c] : Fin 3 → Bool) 2 == g.eval (![a, b, c] 0) (![a, b, c] 1)
            then ENNReal.ofReal p else ENNReal.ofReal ε) =
            ENNReal.ofReal p + ENNReal.ofReal ε := fun a b ↦ by
        rw [Fintype.sum_bool]
        change (if true == g.eval a b then ENNReal.ofReal p else ENNReal.ofReal ε) +
          (if false == g.eval a b then ENNReal.ofReal p else ENNReal.ofReal ε) = _
        cases g.eval a b <;> simp [add_comm]
      simp_rw [hinner, Fintype.sum_bool]
      have hpe : 0 ≤ p + ε := add_nonneg hp hε
      have h2 : 0 ≤ (p + ε) + (p + ε) := add_nonneg hpe hpe
      rw [← ENNReal.ofReal_add hp hε, ← ENNReal.ofReal_add hpe hpe, ← ENNReal.ofReal_add h2 h2,
        show ((p + ε) + (p + ε)) + ((p + ε) + (p + ε)) = 4 * p + 4 * ε by ring, hsum,
        ENNReal.ofReal_one])

/-- Pointwise evaluation of `noisyGatePMF`. -/
@[simp, grind =]
theorem noisyGatePMF_apply (g : LogicGate2) (p ε : ℝ) (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (hsum : 4 * p + 4 * ε = 1) (x : Fin 3 → Bool) :
    noisyGatePMF g p ε hp hε hsum x =
      if x 2 == g.eval (x 0) (x 1) then ENNReal.ofReal p else ENNReal.ofReal ε :=
  PMF.ofFintype_apply _ _

/-- Definitional unfolding of `noisyGatePMF` as a function `Fin 3 → Bool → ℝ≥0∞`. -/
theorem noisyGatePMF_def (g : LogicGate2) (p ε : ℝ) (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (hsum : 4 * p + 4 * ε = 1) :
    (noisyGatePMF g p ε hp hε hsum : (Fin 3 → Bool) → ℝ≥0∞) =
      fun x ↦ if x 2 == g.eval (x 0) (x 1) then ENNReal.ofReal p else ENNReal.ofReal ε :=
  funext (noisyGatePMF_apply g p ε hp hε hsum)

/-- Real-valued probability evaluation of `noisyGatePMF`. -/
@[grind =]
theorem noisyGatePMF_apply_toReal (g : LogicGate2) (p ε : ℝ) (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (hsum : 4 * p + 4 * ε = 1) (x : Fin 3 → Bool) :
    (noisyGatePMF g p ε hp hε hsum x).toReal =
      if x 2 = g.eval (x 0) (x 1) then p else ε := by
  rw [noisyGatePMF_apply]
  by_cases hx : x 2 = g.eval (x 0) (x 1) <;>
    simp [hx, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hε]

private lemma noisyGatePMF_vec_toReal (g : LogicGate2) (p ε : ℝ) (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (hsum : 4 * p + 4 * ε = 1) (a b c : Bool) :
    (noisyGatePMF g p ε hp hε hsum ![a, b, c]).toReal =
      Bool.rec ε p (c == g.eval a b) := by
  rw [noisyGatePMF_apply_toReal]
  cases c <;> cases hg : g.eval a b <;> simp [hg]

/-- Strict positivity of `noisyGatePMF` at every configuration when `0 < p` and `0 < ε`. -/
theorem noisyGatePMF_pos (g : LogicGate2) {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) (x : Fin 3 → Bool) :
    0 < (noisyGatePMF g p ε hp.le hε.le hsum x).toReal := by
  rw [noisyGatePMF_apply_toReal]; split_ifs <;> assumption

/-- Uniform truth-table distribution on `Fin 3 → Bool` for a noiseless 2-input logic gate `g`. -/
def noiselessGatePMF (g : LogicGate2) : PMF (Fin 3 → Bool) :=
  noisyGatePMF g (1 / 4) 0 (by norm_num) (by norm_num) (by norm_num)

/-- Definitional unfolding of `noiselessGatePMF`. -/
theorem noiselessGatePMF_def (g : LogicGate2) :
    noiselessGatePMF g =
      noisyGatePMF g (1 / 4) 0 (by norm_num) (by norm_num) (by norm_num) := rfl

/-- Real-valued probability evaluation of `noiselessGatePMF`. -/
@[simp, grind =]
theorem noiselessGatePMF_apply_toReal (g : LogicGate2) (x : Fin 3 → Bool) :
    (noiselessGatePMF g x).toReal =
      if x 2 = g.eval (x 0) (x 1) then (1 / 4 : ℝ) else 0 := by
  rw [noiselessGatePMF_def, noisyGatePMF_apply_toReal]

end TwoInputGates

/-! ### 2. Three-point interactions and logical negation symmetry -/

section NegationAndThreePoint

/-- Involution on Boolean configurations `ι → Bool` flipping coordinate `k`. -/
def flipCoord {ι : Type*} [DecidableEq ι] (k : ι) (x : ι → Bool) : ι → Bool :=
  Function.update x k (!(x k))

/-- Definitional unfolding of `flipCoord`. -/
theorem flipCoord_def {ι : Type*} [DecidableEq ι] (k : ι) (x : ι → Bool) :
    flipCoord k x = Function.update x k (!(x k)) := rfl

/-- Pointwise evaluation of `flipCoord`. -/
@[simp, grind =]
theorem flipCoord_apply {ι : Type*} [DecidableEq ι] (k : ι) (x : ι → Bool) (i : ι) :
    flipCoord k x i = if i = k then !(x k) else x i :=
  Function.update_apply x k (!(x k)) i

/-- `flipCoord k` is an involution on `ι → Bool`. -/
@[simp, grind =]
theorem flipCoord_involutive {ι : Type*} [DecidableEq ι] (k : ι) :
    Function.Involutive (flipCoord k (ι := ι)) := fun x ↦ by
  ext i; by_cases hik : i = k <;> simp [hik]

private lemma boolDeriv_comp_flipCoord_self {ι : Type*} [DecidableEq ι] (k : ι)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    boolDeriv k (fun y ↦ f (flipCoord k y)) x = -boolDeriv k f x := by
  simp only [boolDeriv_apply]
  have ht : flipCoord k (Function.update x k true) = Function.update x k false :=
    funext fun i ↦ by by_cases hik : i = k <;> simp [hik]
  have hf : flipCoord k (Function.update x k false) = Function.update x k true :=
    funext fun i ↦ by by_cases hik : i = k <;> simp [hik]
  rw [ht, hf]; ring

private lemma boolDeriv_comp_flipCoord_ne {ι : Type*} [DecidableEq ι] {i k : ι} (hik : i ≠ k)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    boolDeriv i (fun y ↦ f (flipCoord k y)) x = boolDeriv i f (flipCoord k x) := by
  simp only [boolDeriv_apply]
  have hupd : ∀ b : Bool,
      flipCoord k (Function.update x i b) = Function.update (flipCoord k x) i b := fun b ↦
    funext fun m ↦ by by_cases hmi : m = i <;> [simp [hmi, hik];
      (by_cases hmk : m = k <;> simp [hmi, hmk, Ne.symm hik])]
  rw [hupd true, hupd false]

private lemma iterBoolDeriv_comp_flipCoord_notMem {ι : Type*} [DecidableEq ι] (k : ι)
    {τ : Finset ι} (hk : k ∉ τ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    iterBoolDeriv τ (fun y ↦ f (flipCoord k y)) x = iterBoolDeriv τ f (flipCoord k x) := by
  induction τ using Finset.induction_on generalizing x with
  | empty => simp
  | insert i τ hi ih =>
    have hik : i ≠ k := fun h ↦ hk (h ▸ Finset.mem_insert_self i τ)
    have hkτ : k ∉ τ := fun h ↦ hk (Finset.mem_insert_of_mem h)
    rw [iterBoolDeriv_insert hi, iterBoolDeriv_insert hi,
      show iterBoolDeriv τ (fun y ↦ f (flipCoord k y)) =
        fun y ↦ iterBoolDeriv τ f (flipCoord k y) from funext fun y ↦ ih hkτ y,
      boolDeriv_comp_flipCoord_ne hik]

private lemma iterBoolDeriv_comp_flipCoord_mem {ι : Type*} [DecidableEq ι] {k : ι}
    {τ : Finset ι} (hk : k ∈ τ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    iterBoolDeriv τ (fun y ↦ f (flipCoord k y)) x = -iterBoolDeriv τ f x := by
  have hnot : k ∉ τ.erase k := Finset.notMem_erase k τ
  rw [← Finset.insert_erase hk, iterBoolDeriv_insert hnot, iterBoolDeriv_insert hnot,
    show iterBoolDeriv (τ.erase k) (fun y ↦ f (flipCoord k y)) =
      fun y ↦ iterBoolDeriv (τ.erase k) f (flipCoord k y)
      from funext fun y ↦ iterBoolDeriv_comp_flipCoord_notMem k hnot f y,
    boolDeriv_comp_flipCoord_self]

/-- Evaluating the pushforward PMF `p.map (flipCoord k)` at `x` equals `p (flipCoord k x)`. -/
@[grind =]
theorem pmf_map_flipCoord_apply {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    (k : ι) (x : ι → Bool) :
    p.map (flipCoord k) x = p (flipCoord k x) := by
  classical
  rw [PMF.map_apply]
  have heq : (fun a ↦ if x = flipCoord k a then p a else (0 : ℝ≥0∞)) =
      fun a ↦ if a = flipCoord k x then p a else 0 := funext fun a ↦ by
    by_cases h : x = flipCoord k a
    · subst h; rw [flipCoord_involutive]; simp
    · have h' : a ≠ flipCoord k x := fun ha ↦ h (by rw [ha, flipCoord_involutive])
      simp [h, h']
  rw [heq, tsum_ite_eq]

/-- Flipping coordinate `k` in `p : PMF (ι → Bool)` negates `mfi p τ` whenever `k ∈ τ`. -/
theorem mfi_flip_coord {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    {k : ι} {τ : Finset ι} (hk : k ∈ τ) :
    mfi (p.map (flipCoord k)) τ = -mfi p τ := by
  rw [mfi_def, outcomeInteraction_def, mfi_def, outcomeInteraction_def]
  simp_rw [pmf_map_flipCoord_apply]
  exact iterBoolDeriv_comp_flipCoord_mem hk (fun x ↦ Real.log (p x).toReal) (fun _ ↦ false)

private lemma mfi_eq_neg_of_flipCoord {ι : Type*} [DecidableEq ι] (p q : PMF (ι → Bool))
    {k : ι} {τ : Finset ι} (hk : k ∈ τ)
    (hq : ∀ x, (q x).toReal = (p (flipCoord k x)).toReal) :
    mfi q τ = -mfi p τ := by
  have hmfi : mfi q τ = mfi (p.map (flipCoord k)) τ := by
    simp only [mfi_def, outcomeInteraction_def, pmf_map_flipCoord_apply, hq]
  exact hmfi.trans (mfi_flip_coord p hk)

private lemma noisyGatePMF_neg_toReal (g : LogicGate2) (p ε : ℝ) (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (hsum : 4 * p + 4 * ε = 1) (x : Fin 3 → Bool) :
    (noisyGatePMF g.neg p ε hp hε hsum x).toReal =
      (noisyGatePMF g p ε hp hε hsum (flipCoord 2 x)).toReal := by
  rw [noisyGatePMF_apply_toReal, noisyGatePMF_apply_toReal]
  simp only [flipCoord_apply, Fin.reduceEq, ↓reduceIte, LogicGate2.eval_neg]
  cases x 2 <;> cases g.eval (x 0) (x 1) <;> rfl

/-- Logical complement `g ↦ g.neg` negates the 3-point model-free interaction of `noisyGatePMF`. -/
theorem mfi_noisyGate_neg (g : LogicGate2) (p ε : ℝ) (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (hsum : 4 * p + 4 * ε = 1) :
    mfi (noisyGatePMF g.neg p ε hp hε hsum) {0, 1, 2} =
      -mfi (noisyGatePMF g p ε hp hε hsum) {0, 1, 2} :=
  mfi_eq_neg_of_flipCoord (noisyGatePMF g p ε hp hε hsum) (noisyGatePMF g.neg p ε hp hε hsum)
    (by decide) (noisyGatePMF_neg_toReal g p ε hp hε hsum)

private lemma mfi_fin3_triple (q : PMF (Fin 3 → Bool)) (hq : ∀ x, 0 < (q x).toReal) :
    mfi q {0, 1, 2} =
      Real.log
        (((q ![true, true, true]).toReal * (q ![true, false, false]).toReal *
            (q ![false, true, false]).toReal * (q ![false, false, true]).toReal) /
          ((q ![false, false, false]).toReal * (q ![false, true, true]).toReal *
            (q ![true, false, true]).toReal * (q ![true, true, false]).toReal)) := by
  have h1 : (fun m : Fin 3 ↦ decide (m = 0 ∨ m = 1 ∨ m = 2)) = ![true, true, true] := by decide
  have h2 : (fun m : Fin 3 ↦ decide (m = 0)) = ![true, false, false] := by decide
  have h3 : (fun m : Fin 3 ↦ decide (m = 1)) = ![false, true, false] := by decide
  have h4 : (fun m : Fin 3 ↦ decide (m = 2)) = ![false, false, true] := by decide
  have h5 : (fun _ : Fin 3 ↦ false) = ![false, false, false] := by decide
  have h6 : (fun m : Fin 3 ↦ decide (m = 1 ∨ m = 2)) = ![false, true, true] := by decide
  have h7 : (fun m : Fin 3 ↦ decide (m = 0 ∨ m = 2)) = ![true, false, true] := by decide
  have h8 : (fun m : Fin 3 ↦ decide (m = 0 ∨ m = 1)) = ![true, true, false] := by decide
  rw [mfi_triple q (by decide) (by decide) (by decide) (hq _) (hq _) (hq _) (hq _)
    (hq _) (hq _) (hq _) (hq _), h1, h2, h3, h4, h5, h6, h7, h8]

/-- Explicit 3-point model-free interaction of the noisy `XNOR` gate. -/
theorem mfi_noisyGate_xnor (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    mfi (noisyGatePMF .xnor p ε hp.le hε.le hsum) {0, 1, 2} = Real.log (p ^ 4 / ε ^ 4) := by
  rw [mfi_fin3_triple _ (noisyGatePMF_pos .xnor hp hε hsum)]
  simp only [noisyGatePMF_vec_toReal]
  change Real.log ((p * p * p * p) / (ε * ε * ε * ε)) = Real.log (p ^ 4 / ε ^ 4)
  congr 1; ring

/-- Simplified log-ratio form `4 * Real.log (p / ε)` for the 3-point interaction of noisy `XNOR`.
-/
theorem mfi_noisyGate_xnor_eq (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    mfi (noisyGatePMF .xnor p ε hp.le hε.le hsum) {0, 1, 2} = 4 * Real.log (p / ε) := by
  rw [mfi_noisyGate_xnor p ε hp hε hsum, ← div_pow, Real.log_pow]; norm_num

/-- Explicit 3-point model-free interaction of the noisy `XOR` gate. -/
theorem mfi_noisyGate_xor (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    mfi (noisyGatePMF .xor p ε hp.le hε.le hsum) {0, 1, 2} = -(4 * Real.log (p / ε)) := by
  rw [← LogicGate2.neg_xnor, mfi_noisyGate_neg, mfi_noisyGate_xnor_eq p ε hp hε hsum]

/-- Explicit 3-point model-free interaction of the noisy `AND` gate. -/
theorem mfi_noisyGate_and (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    mfi (noisyGatePMF .and p ε hp.le hε.le hsum) {0, 1, 2} =
      Real.log ((ε * p ^ 3) / (ε ^ 3 * p)) := by
  rw [mfi_fin3_triple _ (noisyGatePMF_pos .and hp hε hsum)]
  simp only [noisyGatePMF_vec_toReal]
  change Real.log ((p * p * p * ε) / (p * ε * ε * ε)) = Real.log ((ε * p ^ 3) / (ε ^ 3 * p))
  congr 1; ring

/-- Simplified log-ratio form `(1 / 2) * (4 * Real.log (p / ε))` for noisy `AND`. -/
theorem mfi_noisyGate_and_eq (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    mfi (noisyGatePMF .and p ε hp.le hε.le hsum) {0, 1, 2} = (1 / 2) * (4 * Real.log (p / ε)) := by
  rw [mfi_noisyGate_and p ε hp hε hsum]
  have hp0 : p ≠ 0 := hp.ne'
  have hε0 : ε ≠ 0 := hε.ne'
  rw [show (ε * p ^ 3) / (ε ^ 3 * p) = (p / ε) ^ 2 by field_simp, Real.log_pow]; norm_num; ring

/-- Explicit 3-point model-free interaction of the noisy `OR` gate. -/
theorem mfi_noisyGate_or (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    mfi (noisyGatePMF .or p ε hp.le hε.le hsum) {0, 1, 2} =
      Real.log ((ε ^ 3 * p) / (ε * p ^ 3)) := by
  rw [mfi_fin3_triple _ (noisyGatePMF_pos .or hp hε hsum)]
  simp only [noisyGatePMF_vec_toReal]
  change Real.log ((p * ε * ε * ε) / (p * p * p * ε)) = Real.log ((ε ^ 3 * p) / (ε * p ^ 3))
  congr 1; ring

/-- Simplified log-ratio form `-(1 / 2) * (4 * Real.log (p / ε))` for noisy `OR`. -/
theorem mfi_noisyGate_or_eq (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    mfi (noisyGatePMF .or p ε hp.le hε.le hsum) {0, 1, 2} =
      -(1 / 2) * (4 * Real.log (p / ε)) := by
  rw [mfi_noisyGate_or p ε hp hε hsum]
  have hp0 : p ≠ 0 := hp.ne'
  have hε0 : ε ≠ 0 := hε.ne'
  rw [show (ε ^ 3 * p) / (ε * p ^ 3) = ((p / ε) ^ 2)⁻¹ by field_simp, Real.log_inv, Real.log_pow]
  norm_num; ring

/-- Explicit 3-point model-free interaction of the noisy `NAND` gate. -/
theorem mfi_noisyGate_nand (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    mfi (noisyGatePMF .nand p ε hp.le hε.le hsum) {0, 1, 2} =
      -(1 / 2) * (4 * Real.log (p / ε)) := by
  rw [← LogicGate2.neg_and, mfi_noisyGate_neg, mfi_noisyGate_and_eq p ε hp hε hsum]; ring

/-- Explicit 3-point model-free interaction of the noisy `NOR` gate. -/
theorem mfi_noisyGate_nor (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    mfi (noisyGatePMF .nor p ε hp.le hε.le hsum) {0, 1, 2} =
      (1 / 2) * (4 * Real.log (p / ε)) := by
  rw [← LogicGate2.neg_or, mfi_noisyGate_neg, mfi_noisyGate_or_eq p ε hp hε hsum]; ring

/-- Complete 3-point model-free interaction table for all six 2-input noisy logic gates at equal
noise level `(p, ε)` in terms of `I = 4 * Real.log (p / ε)`. -/
theorem noisyGate_mfi_table (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    let I := 4 * Real.log (p / ε)
    mfi (noisyGatePMF .xnor p ε hp.le hε.le hsum) {0, 1, 2} = I ∧
      mfi (noisyGatePMF .xor p ε hp.le hε.le hsum) {0, 1, 2} = -I ∧
      mfi (noisyGatePMF .and p ε hp.le hε.le hsum) {0, 1, 2} = (1 / 2) * I ∧
      mfi (noisyGatePMF .or p ε hp.le hε.le hsum) {0, 1, 2} = -(1 / 2) * I ∧
      mfi (noisyGatePMF .nand p ε hp.le hε.le hsum) {0, 1, 2} = -(1 / 2) * I ∧
      mfi (noisyGatePMF .nor p ε hp.le hε.le hsum) {0, 1, 2} = (1 / 2) * I :=
  ⟨mfi_noisyGate_xnor_eq p ε hp hε hsum, mfi_noisyGate_xor p ε hp hε hsum,
   mfi_noisyGate_and_eq p ε hp hε hsum, mfi_noisyGate_or_eq p ε hp hε hsum,
   mfi_noisyGate_nand p ε hp hε hsum, mfi_noisyGate_nor p ε hp hε hsum⟩

end NegationAndThreePoint

/-! ### 3. Three-input logic gates: 4-point interactions and synergy -/

section ThreeInputGates

/-- Symmetric 3-input Boolean logic gates: `xor3`, `and3`, and `or3`. -/
inductive LogicGate3 : Type
  | xor3 | and3 | or3
  deriving DecidableEq, Repr

instance : Fintype LogicGate3 where
  elems := {.xor3, .and3, .or3}
  complete g := by cases g <;> simp

/-- Boolean truth-table evaluator for a 3-input logic gate `g : LogicGate3`. -/
def LogicGate3.eval : LogicGate3 → Bool → Bool → Bool → Bool
  | .xor3, a, b, c => Bool.xor (Bool.xor a b) c
  | .and3, a, b, c => a && b && c
  | .or3, a, b, c => a || b || c

/-- Definitional unfolding of `LogicGate3.eval`. -/
theorem LogicGate3.eval_def (g : LogicGate3) (a b c : Bool) :
    g.eval a b c = match g with
      | .xor3 => Bool.xor (Bool.xor a b) c | .and3 => a && b && c | .or3 => a || b || c := by
  cases g <;> rfl

@[simp, grind =] theorem LogicGate3.eval_xor3 (a b c : Bool) :
    LogicGate3.eval .xor3 a b c = Bool.xor (Bool.xor a b) c := rfl
@[simp, grind =] theorem LogicGate3.eval_and3 (a b c : Bool) :
    LogicGate3.eval .and3 a b c = (a && b && c) := rfl
@[simp, grind =] theorem LogicGate3.eval_or3 (a b c : Bool) :
    LogicGate3.eval .or3 a b c = (a || b || c) := rfl

private def fin4BoolEquiv : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2, x 3)
  invFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  left_inv x := funext fun i ↦ by fin_cases i <;> rfl
  right_inv t := by ext <;> rfl

private lemma sum_fin4_bool {M : Type*} [AddCommMonoid M] (f : (Fin 4 → Bool) → M) :
    ∑ x : Fin 4 → Bool, f x =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, f ![a, b, c, d] := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv fin4BoolEquiv f (fun t ↦ f ![t.1, t.2.1, t.2.2.1, t.2.2.2])
    fun x ↦ congrArg f (fin4BoolEquiv.left_inv x).symm

/-- Joint probability mass function on `Fin 4 → Bool` for a noisy 3-input logic gate `g`, assigning
`p` to states `(a, b, c, d)` with `d = g.eval a b c` and `ε` to the remaining eight states. -/
def noisyGate3PMF (g : LogicGate3) (p ε : ℝ) (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (hsum : 8 * p + 8 * ε = 1) : PMF (Fin 4 → Bool) :=
  PMF.ofFintype
    (fun x : Fin 4 → Bool ↦
      if x 3 == g.eval (x 0) (x 1) (x 2) then ENNReal.ofReal p else ENNReal.ofReal ε)
    (by
      rw [sum_fin4_bool]
      have hinner : ∀ a b c : Bool,
          (∑ d : Bool, if (![a, b, c, d] : Fin 4 → Bool) 3 ==
              g.eval (![a, b, c, d] 0) (![a, b, c, d] 1) (![a, b, c, d] 2)
            then ENNReal.ofReal p else ENNReal.ofReal ε) =
            ENNReal.ofReal p + ENNReal.ofReal ε := fun a b c ↦ by
        rw [Fintype.sum_bool]
        change (if true == g.eval a b c then ENNReal.ofReal p else ENNReal.ofReal ε) +
          (if false == g.eval a b c then ENNReal.ofReal p else ENNReal.ofReal ε) = _
        cases g.eval a b c <;> simp [add_comm]
      simp_rw [hinner, Fintype.sum_bool]
      have hpe : 0 ≤ p + ε := add_nonneg hp hε
      have h2 : 0 ≤ (p + ε) + (p + ε) := add_nonneg hpe hpe
      have h4 : 0 ≤ ((p + ε) + (p + ε)) + ((p + ε) + (p + ε)) := add_nonneg h2 h2
      rw [← ENNReal.ofReal_add hp hε, ← ENNReal.ofReal_add hpe hpe, ← ENNReal.ofReal_add h2 h2,
        ← ENNReal.ofReal_add h4 h4, show (((p + ε) + (p + ε)) + ((p + ε) + (p + ε))) +
          (((p + ε) + (p + ε)) + ((p + ε) + (p + ε))) = 8 * p + 8 * ε by ring,
        hsum, ENNReal.ofReal_one])

/-- Pointwise evaluation of `noisyGate3PMF`. -/
@[simp, grind =]
theorem noisyGate3PMF_apply (g : LogicGate3) (p ε : ℝ) (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (hsum : 8 * p + 8 * ε = 1) (x : Fin 4 → Bool) :
    noisyGate3PMF g p ε hp hε hsum x =
      if x 3 == g.eval (x 0) (x 1) (x 2) then ENNReal.ofReal p else ENNReal.ofReal ε :=
  PMF.ofFintype_apply _ _

/-- Definitional unfolding of `noisyGate3PMF` as a function `Fin 4 → Bool → ℝ≥0∞`. -/
theorem noisyGate3PMF_def (g : LogicGate3) (p ε : ℝ) (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (hsum : 8 * p + 8 * ε = 1) :
    (noisyGate3PMF g p ε hp hε hsum : (Fin 4 → Bool) → ℝ≥0∞) =
      fun x ↦ if x 3 == g.eval (x 0) (x 1) (x 2) then ENNReal.ofReal p else ENNReal.ofReal ε :=
  funext (noisyGate3PMF_apply g p ε hp hε hsum)

/-- Real-valued probability evaluation of `noisyGate3PMF`. -/
@[grind =]
theorem noisyGate3PMF_apply_toReal (g : LogicGate3) (p ε : ℝ) (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (hsum : 8 * p + 8 * ε = 1) (x : Fin 4 → Bool) :
    (noisyGate3PMF g p ε hp hε hsum x).toReal =
      if x 3 = g.eval (x 0) (x 1) (x 2) then p else ε := by
  rw [noisyGate3PMF_apply]
  by_cases hx : x 3 = g.eval (x 0) (x 1) (x 2) <;>
    simp [hx, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hε]

/-- Uniform truth-table distribution on `Fin 4 → Bool` for a noiseless 3-input logic gate `g`. -/
def noiselessGate3PMF (g : LogicGate3) : PMF (Fin 4 → Bool) :=
  noisyGate3PMF g (1 / 8) 0 (by norm_num) (by norm_num) (by norm_num)

/-- Definitional unfolding of `noiselessGate3PMF`. -/
theorem noiselessGate3PMF_def (g : LogicGate3) :
    noiselessGate3PMF g =
      noisyGate3PMF g (1 / 8) 0 (by norm_num) (by norm_num) (by norm_num) := rfl

/-- Real-valued probability evaluation of `noiselessGate3PMF`. -/
@[simp, grind =]
theorem noiselessGate3PMF_apply_toReal (g : LogicGate3) (x : Fin 4 → Bool) :
    (noiselessGate3PMF g x).toReal =
      if x 3 = g.eval (x 0) (x 1) (x 2) then (1 / 8 : ℝ) else 0 := by
  rw [noiselessGate3PMF_def, noisyGate3PMF_apply_toReal]

private lemma iterBoolDeriv_fin4 (f : (Fin 4 → Bool) → ℝ) :
    iterBoolDeriv {0, 1, 2, 3} f (fun _ ↦ false) =
      ((f ![true, true, true, true] - f ![true, true, true, false]) -
        (f ![true, true, false, true] - f ![true, true, false, false])) -
      ((f ![true, false, true, true] - f ![true, false, true, false]) -
        (f ![true, false, false, true] - f ![true, false, false, false])) -
      (((f ![false, true, true, true] - f ![false, true, true, false]) -
        (f ![false, true, false, true] - f ![false, true, false, false])) -
      ((f ![false, false, true, true] - f ![false, false, true, false]) -
        (f ![false, false, false, true] - f ![false, false, false, false]))) := by
  rw [iterBoolDeriv_insert (by decide), iterBoolDeriv_insert (by decide),
    iterBoolDeriv_insert (by decide), iterBoolDeriv_singleton]
  simp only [boolDeriv_apply]
  have hcfg : ∀ a b c d : Bool, Function.update (Function.update (Function.update
      (Function.update (fun _ : Fin 4 ↦ false) 0 a) 1 b) 2 c) 3 d = ![a, b, c, d] :=
    fun a b c d ↦ funext fun i ↦ by fin_cases i <;> rfl
  simp_rw [hcfg]

private lemma mfi_noisyGate3_cases (g : LogicGate3) (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 8 * p + 8 * ε = 1) :
    mfi (noisyGate3PMF g p ε hp.le hε.le hsum) {0, 1, 2, 3} =
      (match g with | .xor3 => 8 | .and3 => 2 | .or3 => 2) * Real.log (p / ε) := by
  rw [mfi_def, outcomeInteraction_def, iterBoolDeriv_fin4]
  simp only [noisyGate3PMF_apply_toReal]
  rw [Real.log_div hp.ne' hε.ne']
  cases g <;> simp <;> ring

/-- Explicit 4-point model-free interaction of the noisy 3-input `XOR` gate. -/
theorem mfi_noisyGate3_xor3 (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 8 * p + 8 * ε = 1) :
    mfi (noisyGate3PMF .xor3 p ε hp.le hε.le hsum) {0, 1, 2, 3} = 8 * Real.log (p / ε) :=
  mfi_noisyGate3_cases .xor3 p ε hp hε hsum

/-- Explicit 4-point model-free interaction of the noisy 3-input `AND` gate. -/
theorem mfi_noisyGate3_and3 (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 8 * p + 8 * ε = 1) :
    mfi (noisyGate3PMF .and3 p ε hp.le hε.le hsum) {0, 1, 2, 3} = 2 * Real.log (p / ε) :=
  mfi_noisyGate3_cases .and3 p ε hp hε hsum

/-- The 4-point interaction of noisy 3-input `AND` is one quarter of that of noisy 3-input `XOR`.
-/
theorem mfi_noisyGate3_and3_eq (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 8 * p + 8 * ε = 1) :
    mfi (noisyGate3PMF .and3 p ε hp.le hε.le hsum) {0, 1, 2, 3} =
      (1 / 4) * mfi (noisyGate3PMF .xor3 p ε hp.le hε.le hsum) {0, 1, 2, 3} := by
  rw [mfi_noisyGate3_and3 p ε hp hε hsum, mfi_noisyGate3_xor3 p ε hp hε hsum]; ring

/-- Explicit 4-point model-free interaction of the noisy 3-input `OR` gate. -/
theorem mfi_noisyGate3_or3 (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 8 * p + 8 * ε = 1) :
    mfi (noisyGate3PMF .or3 p ε hp.le hε.le hsum) {0, 1, 2, 3} = 2 * Real.log (p / ε) :=
  mfi_noisyGate3_cases .or3 p ε hp hε hsum

/-- The 4-point interaction of noisy 3-input `OR` is one quarter of that of noisy 3-input `XOR`.
-/
theorem mfi_noisyGate3_or3_eq (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 8 * p + 8 * ε = 1) :
    mfi (noisyGate3PMF .or3 p ε hp.le hε.le hsum) {0, 1, 2, 3} =
      (1 / 4) * mfi (noisyGate3PMF .xor3 p ε hp.le hε.le hsum) {0, 1, 2, 3} := by
  rw [mfi_noisyGate3_or3 p ε hp hε hsum, mfi_noisyGate3_xor3 p ε hp hε hsum]; ring

end ThreeInputGates

/-! ### 4. Marginal entropies, mutual information, and synergy of noiseless gates -/

section NoiselessEntropiesAndSynergy

private lemma negMulLog_half : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
  rw [Real.negMulLog_def]; dsimp only; rw [one_div, Real.log_inv]; ring

private lemma negMulLog_quarter : Real.negMulLog (1 / 4 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
  rw [Real.negMulLog_def]; dsimp only
  rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring

private lemma negMulLog_three_quarters :
    Real.negMulLog (3 / 4 : ℝ) = (3 / 2 : ℝ) * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
  rw [Real.negMulLog_def]; dsimp only
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  ring

private lemma neg_log_three_rpow_div_four_eq :
    -Real.log ((3 : ℝ) ^ (3 / 4 : ℝ) / 4) = 2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
  have hpos : 0 < (3 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.log_div hpos.ne' (by norm_num), Real.log_rpow (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring

private lemma neg_log_three_rpow_div_four_pos :
    0 < -Real.log ((3 : ℝ) ^ (3 / 4 : ℝ) / 4) := by
  have hpos : 0 < (3 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow : ((3 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) < (4 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have hlt4 : (3 : ℝ) ^ (3 / 4 : ℝ) < 4 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow
  exact neg_pos.2 (Real.log_neg (div_pos hpos (by norm_num)) ((div_lt_one (by norm_num)).2 hlt4))

private lemma subsetEntropyReal_pmf_bool {n : ℕ} (p : PMF (Fin n → Bool))
    (S : Finset (Fin n)) :
    InformationTheory.subsetEntropyReal p.toMeasure S =
      ∑ z : S → Bool,
        Real.negMulLog
          (∑ x : Fin n → Bool, if (∀ i : S, x i.1 = z i) then (p x).toReal else 0) := by
  classical
  rw [InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
    PMF.toMeasure_map S.restrict p (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1),
    InformationTheory.shannonEntropyReal_toMeasure, InformationTheory.pmfShannonEntropyReal_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 1
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
    split_ifs <;> [exact p.apply_ne_top x; simp]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : S.restrict x = z
  · have hx' : ∀ i : S, x i.1 = z i := fun i ↦ congr_fun hx i
    rw [ite_eq_left hx.symm, ite_eq_left hx']
  · have hx' : ¬ ∀ i : S, x i.1 = z i := fun h ↦ hx (funext h)
    rw [ite_eq_right (Ne.symm hx), ite_eq_right hx', ENNReal.toReal_zero]

private lemma subsetEntropyReal_pmf_singleton {n : ℕ} (p : PMF (Fin n → Bool)) (i : Fin n) :
    InformationTheory.subsetEntropyReal p.toMeasure {i} =
      ∑ b : Bool, Real.negMulLog (∑ x : Fin n → Bool, if x i = b then (p x).toReal else 0) := by
  rw [subsetEntropyReal_pmf_bool]
  let e : (({i} : Finset (Fin n)) → Bool) ≃ Bool :=
    { toFun := fun z ↦ z ⟨i, Finset.mem_singleton_self i⟩, invFun := fun b _ ↦ b
      left_inv := fun z ↦ funext fun ⟨k, hk⟩ ↦ by obtain rfl := Finset.mem_singleton.1 hk; rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv e _ _ fun z ↦ ?_
  have hz : e z = z ⟨i, Finset.mem_singleton_self i⟩ := rfl
  congr 1; rw [hz]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hiff : (∀ m : ({i} : Finset (Fin n)), x m.1 = z m) ↔
      x i = z ⟨i, Finset.mem_singleton_self i⟩ :=
    ⟨fun h ↦ h ⟨i, Finset.mem_singleton_self i⟩, fun h ⟨m, hm⟩ ↦ by
      obtain rfl := Finset.mem_singleton.1 hm; exact h⟩
  by_cases hx : ∀ m : ({i} : Finset (Fin n)), x m.1 = z m
  · rw [ite_eq_left hx, ite_eq_left (hiff.1 hx)]
  · rw [ite_eq_right hx, ite_eq_right (mt hiff.2 hx)]

private lemma subsetEntropyReal_pmf_pair {n : ℕ} (p : PMF (Fin n → Bool)) {i j : Fin n}
    (hij : i ≠ j) :
    InformationTheory.subsetEntropyReal p.toMeasure {i, j} =
      ∑ a : Bool, ∑ b : Bool,
        Real.negMulLog (∑ x : Fin n → Bool, if x i = a ∧ x j = b then (p x).toReal else 0) := by
  rw [subsetEntropyReal_pmf_bool, ← Fintype.sum_prod_type']
  let e : (({i, j} : Finset (Fin n)) → Bool) ≃ Bool × Bool :=
    { toFun := fun z ↦ (z ⟨i, Finset.mem_insert_self i _⟩,
        z ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)
      invFun := fun ab m ↦ if m.1 = i then ab.1 else ab.2
      left_inv := fun z ↦ funext fun ⟨m, hm⟩ ↦ by
        rcases Finset.mem_insert.1 hm with rfl | hm
        · simp
        · obtain rfl := Finset.mem_singleton.1 hm; simp [hij.symm]
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp [hij.symm] }
  refine Fintype.sum_equiv e _ _ fun z ↦ ?_
  have hz1 : (e z).1 = z ⟨i, Finset.mem_insert_self i _⟩ := rfl
  have hz2 : (e z).2 = z ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ := rfl
  congr 1; rw [hz1, hz2]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hiff : (∀ m : ({i, j} : Finset (Fin n)), x m.1 = z m) ↔
      x i = z ⟨i, Finset.mem_insert_self i _⟩ ∧
        x j = z ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ :=
    ⟨fun h ↦ ⟨h ⟨i, Finset.mem_insert_self i _⟩,
        h ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩⟩,
      fun ⟨hi, hj⟩ ⟨m, hm⟩ ↦ by
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact hi
        · obtain rfl := Finset.mem_singleton.1 hm; exact hj⟩
  by_cases hx : ∀ m : ({i, j} : Finset (Fin n)), x m.1 = z m
  · rw [ite_eq_left hx, ite_eq_left (hiff.1 hx)]
  · rw [ite_eq_right hx, ite_eq_right (mt hiff.2 hx)]

private lemma subsetEntropyReal_noiselessGate_input (g : LogicGate2) (k : Fin 3)
    (hk : k = 0 ∨ k = 1) :
    InformationTheory.subsetEntropyReal (noiselessGatePMF g).toMeasure {k} = Real.log 2 := by
  rcases hk with rfl | rfl <;>
  · rw [subsetEntropyReal_pmf_singleton]
    simp_rw [sum_fin3_bool, noiselessGatePMF_apply_toReal, Fintype.sum_bool]
    cases g <;> norm_num <;> rw [negMulLog_half] <;> ring

/-- Marginal entropy of input `0` (`A`) is `Real.log 2` for every noiseless 2-input gate `g`. -/
theorem subsetEntropyReal_noiselessGate_0 (g : LogicGate2) :
    InformationTheory.subsetEntropyReal (noiselessGatePMF g).toMeasure {0} = Real.log 2 :=
  subsetEntropyReal_noiselessGate_input g 0 (Or.inl rfl)

/-- Marginal entropy of input `1` (`B`) is `Real.log 2` for every noiseless 2-input gate `g`. -/
theorem subsetEntropyReal_noiselessGate_1 (g : LogicGate2) :
    InformationTheory.subsetEntropyReal (noiselessGatePMF g).toMeasure {1} = Real.log 2 :=
  subsetEntropyReal_noiselessGate_input g 1 (Or.inr rfl)

/-- Joint marginal entropy of inputs `{0, 1}` (`(A, B)`) is `2 * Real.log 2` for every noiseless
2-input gate `g`. -/
theorem subsetEntropyReal_noiselessGate_01 (g : LogicGate2) :
    InformationTheory.subsetEntropyReal (noiselessGatePMF g).toMeasure {0, 1} = 2 * Real.log 2 := by
  rw [subsetEntropyReal_pmf_pair _ (by decide)]
  simp_rw [sum_fin3_bool, noiselessGatePMF_apply_toReal, Fintype.sum_bool]
  cases g <;> norm_num <;> rw [negMulLog_quarter] <;> ring

/-- Total joint entropy of `{0, 1, 2}` (`(A, B, C)`) is `2 * Real.log 2` for every noiseless
2-input gate `g`. -/
theorem subsetEntropyReal_noiselessGate_012 (g : LogicGate2) :
    InformationTheory.subsetEntropyReal (noiselessGatePMF g).toMeasure {0, 1, 2} =
      2 * Real.log 2 := by
  have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  rw [huniv, InformationTheory.subsetEntropyReal_univ,
    InformationTheory.shannonEntropyReal_toMeasure, InformationTheory.pmfShannonEntropyReal_def]
  simp_rw [sum_fin3_bool, noiselessGatePMF_apply_toReal, Fintype.sum_bool]
  cases g <;> norm_num <;> rw [negMulLog_quarter] <;> ring

private lemma subsetEntropyReal_noiselessGate_2_cases (g : LogicGate2) :
    InformationTheory.subsetEntropyReal (noiselessGatePMF g).toMeasure {2} =
      match g with
      | .xnor | .xor => Real.log 2
      | .and | .or | .nand | .nor => 2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
  rw [subsetEntropyReal_pmf_singleton]
  simp_rw [sum_fin3_bool, noiselessGatePMF_apply_toReal, Fintype.sum_bool]
  cases g <;> norm_num <;>
    simp only [negMulLog_half, negMulLog_quarter, negMulLog_three_quarters] <;> ring

private lemma subsetEntropyReal_noiselessGate_io_cases (g : LogicGate2) (k : Fin 3)
    (hk : k = 0 ∨ k = 1) :
    InformationTheory.subsetEntropyReal (noiselessGatePMF g).toMeasure {k, 2} =
      match g with
      | .xnor | .xor => 2 * Real.log 2
      | .and | .or | .nand | .nor => (3 / 2 : ℝ) * Real.log 2 := by
  rcases hk with rfl | rfl <;>
  · rw [subsetEntropyReal_pmf_pair _ (by decide)]
    simp_rw [sum_fin3_bool, noiselessGatePMF_apply_toReal, Fintype.sum_bool]
    cases g <;> norm_num <;> simp only [negMulLog_half, negMulLog_quarter] <;> ring

/-- Output marginal entropy `H({2})` for noiseless `XNOR` equals `Real.log 2`. -/
theorem subsetEntropyReal_noiselessGate_xnor_2 :
    InformationTheory.subsetEntropyReal (noiselessGatePMF .xnor).toMeasure {2} = Real.log 2 :=
  subsetEntropyReal_noiselessGate_2_cases .xnor

/-- Output marginal entropy `H({2})` for noiseless `XOR` equals `Real.log 2`. -/
theorem subsetEntropyReal_noiselessGate_xor_2 :
    InformationTheory.subsetEntropyReal (noiselessGatePMF .xor).toMeasure {2} = Real.log 2 :=
  subsetEntropyReal_noiselessGate_2_cases .xor

/-- Pairwise entropy `H({0, 2})` for noiseless `XNOR` equals `2 * Real.log 2`. -/
theorem subsetEntropyReal_noiselessGate_xnor_02 :
    InformationTheory.subsetEntropyReal (noiselessGatePMF .xnor).toMeasure {0, 2} =
      2 * Real.log 2 := subsetEntropyReal_noiselessGate_io_cases .xnor 0 (Or.inl rfl)

/-- Pairwise entropy `H({1, 2})` for noiseless `XNOR` equals `2 * Real.log 2`. -/
theorem subsetEntropyReal_noiselessGate_xnor_12 :
    InformationTheory.subsetEntropyReal (noiselessGatePMF .xnor).toMeasure {1, 2} =
      2 * Real.log 2 := subsetEntropyReal_noiselessGate_io_cases .xnor 1 (Or.inr rfl)

/-- Pairwise entropy `H({0, 2})` for noiseless `XOR` equals `2 * Real.log 2`. -/
theorem subsetEntropyReal_noiselessGate_xor_02 :
    InformationTheory.subsetEntropyReal (noiselessGatePMF .xor).toMeasure {0, 2} = 2 * Real.log 2 :=
  subsetEntropyReal_noiselessGate_io_cases .xor 0 (Or.inl rfl)

/-- Pairwise entropy `H({1, 2})` for noiseless `XOR` equals `2 * Real.log 2`. -/
theorem subsetEntropyReal_noiselessGate_xor_12 :
    InformationTheory.subsetEntropyReal (noiselessGatePMF .xor).toMeasure {1, 2} = 2 * Real.log 2 :=
  subsetEntropyReal_noiselessGate_io_cases .xor 1 (Or.inr rfl)

/-- Three-variable mutual information of noiseless `XNOR` equals `-Real.log 2`. -/
theorem higherMutualInfo_noiselessGate_xnor_012 :
    higherMutualInfo (noiselessGatePMF .xnor).toMeasure {0, 1, 2} = -Real.log 2 := by
  rw [higherMutualInfo_triple _ (by decide) (by decide) (by decide),
    subsetEntropyReal_noiselessGate_0, subsetEntropyReal_noiselessGate_1,
    subsetEntropyReal_noiselessGate_xnor_2, subsetEntropyReal_noiselessGate_01,
    subsetEntropyReal_noiselessGate_xnor_02, subsetEntropyReal_noiselessGate_xnor_12,
    subsetEntropyReal_noiselessGate_012]; ring

/-- Three-variable mutual information of noiseless `XOR` equals `-Real.log 2`. -/
theorem higherMutualInfo_noiselessGate_xor_012 :
    higherMutualInfo (noiselessGatePMF .xor).toMeasure {0, 1, 2} = -Real.log 2 := by
  rw [higherMutualInfo_triple _ (by decide) (by decide) (by decide),
    subsetEntropyReal_noiselessGate_0, subsetEntropyReal_noiselessGate_1,
    subsetEntropyReal_noiselessGate_xor_2, subsetEntropyReal_noiselessGate_01,
    subsetEntropyReal_noiselessGate_xor_02, subsetEntropyReal_noiselessGate_xor_12,
    subsetEntropyReal_noiselessGate_012]; ring

private lemma imbalanced_cases {P : LogicGate2 → Prop}
    (h1 : P .and) (h2 : P .or) (h3 : P .nand) (h4 : P .nor)
    {g : LogicGate2} (hg : g ∈ ({.and, .or, .nand, .nor} : Finset LogicGate2)) : P g := by
  rcases Finset.mem_insert.1 hg with rfl | hg
  · exact h1
  · rcases Finset.mem_insert.1 hg with rfl | hg
    · exact h2
    · rcases Finset.mem_insert.1 hg with rfl | hg
      · exact h3
      · obtain rfl := Finset.mem_singleton.1 hg; exact h4

/-- Output marginal entropy `H({2})` for noiseless `AND`, `OR`, `NAND`, and `NOR` equals
`-Real.log (3 ^ (3 / 4 : ℝ) / 4) = 2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 > 0`. -/
theorem subsetEntropyReal_noiselessGate_2_of_imbalanced {g : LogicGate2}
    (hg : g ∈ ({.and, .or, .nand, .nor} : Finset LogicGate2)) :
    InformationTheory.subsetEntropyReal (noiselessGatePMF g).toMeasure {2} =
        -Real.log (3 ^ (3 / 4 : ℝ) / 4) ∧
      InformationTheory.subsetEntropyReal (noiselessGatePMF g).toMeasure {2} =
        2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 ∧
      0 < InformationTheory.subsetEntropyReal (noiselessGatePMF g).toMeasure {2} := by
  have h2 : InformationTheory.subsetEntropyReal (noiselessGatePMF g).toMeasure {2} =
      2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 :=
    imbalanced_cases (P := fun x ↦
        InformationTheory.subsetEntropyReal (noiselessGatePMF x).toMeasure {2} =
          2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3)
      (subsetEntropyReal_noiselessGate_2_cases .and) (subsetEntropyReal_noiselessGate_2_cases .or)
      (subsetEntropyReal_noiselessGate_2_cases .nand)
      (subsetEntropyReal_noiselessGate_2_cases .nor) hg
  refine ⟨h2.trans neg_log_three_rpow_div_four_eq.symm, h2, ?_⟩
  rw [h2, ← neg_log_three_rpow_div_four_eq]; exact neg_log_three_rpow_div_four_pos

/-- Pairwise entropies `H({0, 2})` and `H({1, 2})` for noiseless `AND`, `OR`, `NAND`, and `NOR`
both equal `(3 / 2 : ℝ) * Real.log 2`. -/
theorem subsetEntropyReal_noiselessGate_pair_output_of_imbalanced {g : LogicGate2}
    (hg : g ∈ ({.and, .or, .nand, .nor} : Finset LogicGate2)) :
    InformationTheory.subsetEntropyReal (noiselessGatePMF g).toMeasure {0, 2} =
        (3 / 2 : ℝ) * Real.log 2 ∧
      InformationTheory.subsetEntropyReal (noiselessGatePMF g).toMeasure {1, 2} =
        (3 / 2 : ℝ) * Real.log 2 :=
  imbalanced_cases (P := fun x ↦
      InformationTheory.subsetEntropyReal (noiselessGatePMF x).toMeasure {0, 2} =
          (3 / 2 : ℝ) * Real.log 2 ∧
        InformationTheory.subsetEntropyReal (noiselessGatePMF x).toMeasure {1, 2} =
          (3 / 2 : ℝ) * Real.log 2)
    ⟨subsetEntropyReal_noiselessGate_io_cases .and 0 (Or.inl rfl),
      subsetEntropyReal_noiselessGate_io_cases .and 1 (Or.inr rfl)⟩
    ⟨subsetEntropyReal_noiselessGate_io_cases .or 0 (Or.inl rfl),
      subsetEntropyReal_noiselessGate_io_cases .or 1 (Or.inr rfl)⟩
    ⟨subsetEntropyReal_noiselessGate_io_cases .nand 0 (Or.inl rfl),
      subsetEntropyReal_noiselessGate_io_cases .nand 1 (Or.inr rfl)⟩
    ⟨subsetEntropyReal_noiselessGate_io_cases .nor 0 (Or.inl rfl),
      subsetEntropyReal_noiselessGate_io_cases .nor 1 (Or.inr rfl)⟩ hg

/-- Three-variable mutual information of noiseless `AND`, `OR`, `NAND`, and `NOR` equals
`-Real.log (3 ^ (3 / 4 : ℝ) / 4) - Real.log 2`. -/
theorem higherMutualInfo_noiselessGate_012_of_imbalanced {g : LogicGate2}
    (hg : g ∈ ({.and, .or, .nand, .nor} : Finset LogicGate2)) :
    higherMutualInfo (noiselessGatePMF g).toMeasure {0, 1, 2} =
      -Real.log (3 ^ (3 / 4 : ℝ) / 4) - Real.log 2 := by
  obtain ⟨h2, _, _⟩ := subsetEntropyReal_noiselessGate_2_of_imbalanced hg
  obtain ⟨h02, h12⟩ := subsetEntropyReal_noiselessGate_pair_output_of_imbalanced hg
  rw [higherMutualInfo_triple _ (by decide) (by decide) (by decide),
    subsetEntropyReal_noiselessGate_0, subsetEntropyReal_noiselessGate_1, h2,
    subsetEntropyReal_noiselessGate_01, h02, h12, subsetEntropyReal_noiselessGate_012]; ring

private lemma noiselessGate_entropy_table_imbalanced {g : LogicGate2}
    (hg : g ∈ ({.and, .or, .nand, .nor} : Finset LogicGate2)) :
    let μ := (noiselessGatePMF g).toMeasure
    InformationTheory.subsetEntropyReal μ {2} = -Real.log (3 ^ (3 / 4 : ℝ) / 4) ∧
      InformationTheory.subsetEntropyReal μ {0, 2} = (3 / 2 : ℝ) * Real.log 2 ∧
      InformationTheory.subsetEntropyReal μ {1, 2} = (3 / 2 : ℝ) * Real.log 2 ∧
      higherMutualInfo μ {0, 1, 2} = -Real.log (3 ^ (3 / 4 : ℝ) / 4) - Real.log 2 :=
  ⟨(subsetEntropyReal_noiselessGate_2_of_imbalanced hg).1,
   (subsetEntropyReal_noiselessGate_pair_output_of_imbalanced hg).1,
   (subsetEntropyReal_noiselessGate_pair_output_of_imbalanced hg).2,
   higherMutualInfo_noiselessGate_012_of_imbalanced hg⟩

/-- Complete marginal entropy and 3-variable mutual information table for all six noiseless 2-input
logic gates across all nonempty subsets of `{0, 1, 2}`. -/
theorem noiselessGate_entropy_table (g : LogicGate2) :
    let μ := (noiselessGatePMF g).toMeasure
    InformationTheory.subsetEntropyReal μ {0} = Real.log 2 ∧
      InformationTheory.subsetEntropyReal μ {1} = Real.log 2 ∧
      InformationTheory.subsetEntropyReal μ {0, 1} = 2 * Real.log 2 ∧
      InformationTheory.subsetEntropyReal μ {0, 1, 2} = 2 * Real.log 2 ∧
      (match g with
      | .xnor | .xor =>
          InformationTheory.subsetEntropyReal μ {2} = Real.log 2 ∧
          InformationTheory.subsetEntropyReal μ {0, 2} = 2 * Real.log 2 ∧
          InformationTheory.subsetEntropyReal μ {1, 2} = 2 * Real.log 2 ∧
          higherMutualInfo μ {0, 1, 2} = -Real.log 2
      | .and | .or | .nand | .nor =>
          InformationTheory.subsetEntropyReal μ {2} = -Real.log (3 ^ (3 / 4 : ℝ) / 4) ∧
          InformationTheory.subsetEntropyReal μ {0, 2} = (3 / 2 : ℝ) * Real.log 2 ∧
          InformationTheory.subsetEntropyReal μ {1, 2} = (3 / 2 : ℝ) * Real.log 2 ∧
          higherMutualInfo μ {0, 1, 2} = -Real.log (3 ^ (3 / 4 : ℝ) / 4) - Real.log 2) := by
  refine ⟨subsetEntropyReal_noiselessGate_0 g, subsetEntropyReal_noiselessGate_1 g,
    subsetEntropyReal_noiselessGate_01 g, subsetEntropyReal_noiselessGate_012 g, ?_⟩
  cases g
  · exact ⟨subsetEntropyReal_noiselessGate_xnor_2, subsetEntropyReal_noiselessGate_xnor_02,
      subsetEntropyReal_noiselessGate_xnor_12, higherMutualInfo_noiselessGate_xnor_012⟩
  · exact ⟨subsetEntropyReal_noiselessGate_xor_2, subsetEntropyReal_noiselessGate_xor_02,
      subsetEntropyReal_noiselessGate_xor_12, higherMutualInfo_noiselessGate_xor_012⟩
  · exact noiselessGate_entropy_table_imbalanced (by decide)
  · exact noiselessGate_entropy_table_imbalanced (by decide)
  · exact noiselessGate_entropy_table_imbalanced (by decide)
  · exact noiselessGate_entropy_table_imbalanced (by decide)

/-- Pure synergy for noiseless `XOR`: observing input `0` gives zero mutual information about `2`.
-/
theorem higherMutualInfo_noiselessGate_xor_02 :
    higherMutualInfo (noiselessGatePMF .xor).toMeasure {0, 2} = 0 := by
  rw [higherMutualInfo_pair _ (by decide), subsetEntropyReal_noiselessGate_0,
    subsetEntropyReal_noiselessGate_xor_2, subsetEntropyReal_noiselessGate_xor_02]; ring

/-- Pure synergy for noiseless `XOR`: observing input `1` gives zero mutual information about `2`.
-/
theorem higherMutualInfo_noiselessGate_xor_12 :
    higherMutualInfo (noiselessGatePMF .xor).toMeasure {1, 2} = 0 := by
  rw [higherMutualInfo_pair _ (by decide), subsetEntropyReal_noiselessGate_1,
    subsetEntropyReal_noiselessGate_xor_2, subsetEntropyReal_noiselessGate_xor_12]; ring

/-- Pure synergy for noiseless `XNOR`: observing input `0` gives zero mutual information about `2`.
-/
theorem higherMutualInfo_noiselessGate_xnor_02 :
    higherMutualInfo (noiselessGatePMF .xnor).toMeasure {0, 2} = 0 := by
  rw [higherMutualInfo_pair _ (by decide), subsetEntropyReal_noiselessGate_0,
    subsetEntropyReal_noiselessGate_xnor_2, subsetEntropyReal_noiselessGate_xnor_02]; ring

/-- Pure synergy for noiseless `XNOR`: observing input `1` gives zero mutual information about `2`.
-/
theorem higherMutualInfo_noiselessGate_xnor_12 :
    higherMutualInfo (noiselessGatePMF .xnor).toMeasure {1, 2} = 0 := by
  rw [higherMutualInfo_pair _ (by decide), subsetEntropyReal_noiselessGate_1,
    subsetEntropyReal_noiselessGate_xnor_2, subsetEntropyReal_noiselessGate_xnor_12]; ring

private lemma subsetEntropyReal_noiselessGate3_xor3_singleton (i : Fin 4) :
    InformationTheory.subsetEntropyReal (noiselessGate3PMF .xor3).toMeasure {i} = Real.log 2 := by
  rw [subsetEntropyReal_pmf_singleton]
  have hmarg : ∀ b₀ : Bool,
      (∑ x : Fin 4 → Bool, if x i = b₀ then (noiselessGate3PMF .xor3 x).toReal else 0) =
        (1 / 2 : ℝ) := fun b₀ ↦ by
    rw [sum_fin4_bool]
    simp_rw [noiselessGate3PMF_apply_toReal, LogicGate3.eval_xor3, Fintype.sum_bool]
    fin_cases i <;> cases b₀ <;> norm_num
  simp_rw [hmarg, Fintype.sum_bool, negMulLog_half]; ring

private lemma subsetEntropyReal_noiselessGate3_xor3_pair {i j : Fin 4} (hij : i ≠ j) :
    InformationTheory.subsetEntropyReal (noiselessGate3PMF .xor3).toMeasure {i, j} =
      2 * Real.log 2 := by
  rw [subsetEntropyReal_pmf_pair _ hij]
  have hmarg : ∀ a₀ b₀ : Bool,
      (∑ x : Fin 4 → Bool, if x i = a₀ ∧ x j = b₀ then (noiselessGate3PMF .xor3 x).toReal else 0) =
        (1 / 4 : ℝ) := fun a₀ b₀ ↦ by
    rw [sum_fin4_bool]
    simp_rw [noiselessGate3PMF_apply_toReal, LogicGate3.eval_xor3, Fintype.sum_bool]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | (cases a₀ <;> cases b₀ <;> norm_num)
  simp_rw [hmarg, Fintype.sum_bool, negMulLog_quarter]; ring

/-- Pairwise mutual information vanishes between any two distinct coordinates `{i, j}` in the
noiseless 3-input `XOR` distribution. -/
theorem higherMutualInfo_noiselessGate3_xor3_pair {i j : Fin 4} (hij : i ≠ j) :
    higherMutualInfo (noiselessGate3PMF .xor3).toMeasure {i, j} = 0 := by
  rw [higherMutualInfo_pair _ hij, subsetEntropyReal_noiselessGate3_xor3_singleton i,
    subsetEntropyReal_noiselessGate3_xor3_singleton j,
    subsetEntropyReal_noiselessGate3_xor3_pair hij]; ring

/-- Pairwise mutual information between inputs `0` and `1` vanishes in noiseless 3-input `XOR`. -/
theorem higherMutualInfo_noiselessGate3_xor3_01 :
    higherMutualInfo (noiselessGate3PMF .xor3).toMeasure {0, 1} = 0 :=
  higherMutualInfo_noiselessGate3_xor3_pair (by decide)

private lemma ofReal_sum_cond_pmf {α : Type*} [Fintype α] (p : PMF α) (P : α → Bool) :
    (∑ x : α, if P x then p x else 0) =
      ENNReal.ofReal (∑ x : α, if P x then (p x).toReal else 0) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ by
    cases P x <;> [exact le_rfl; exact ENNReal.toReal_nonneg]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases h : P x <;> simp [ENNReal.ofReal_toReal (p.apply_ne_top x)]

private lemma inv_natCast_eq_ofReal {n : ℕ} (hn : 0 < n) :
    (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (n : ℝ)) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hn), ENNReal.ofReal_natCast]

private lemma xor3_triple_map_uniform {i j : Fin 4}
    (hi : i ∈ ({0, 1, 2} : Finset (Fin 4))) (hj : j ∈ ({0, 1, 2} : Finset (Fin 4)))
    (hij : i ≠ j) :
    (noiselessGate3PMF .xor3).map (fun x : Fin 4 → Bool ↦ ((x i, x j), x 3)) =
      PMF.uniformFintype ((Bool × Bool) × Bool) := by
  ext ⟨⟨a₀, b₀⟩, d₀⟩
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply,
    show (Fintype.card ((Bool × Bool) × Bool) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 8 : ℝ) from by
      simp only [Fintype.card_prod, Fintype.card_bool]
      exact inv_natCast_eq_ofReal (n := 8) (by norm_num)]
  have hcond : ∀ x : Fin 4 → Bool, (((a₀, b₀), d₀) = ((x i, x j), x 3)) ↔
      ((a₀ == x i) && (b₀ == x j) && (d₀ == x 3)) = true := fun x ↦ by
    cases a₀ <;> cases b₀ <;> cases d₀ <;> cases x i <;> cases x j <;> cases x 3 <;> simp
  simp_rw [hcond, ofReal_sum_cond_pmf]; congr 1; rw [sum_fin4_bool]
  simp_rw [noiselessGate3PMF_apply_toReal, LogicGate3.eval_xor3, Fintype.sum_bool]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (exfalso; revert hi; decide)
    | (exfalso; revert hj; decide)
    | (cases a₀ <;> cases b₀ <;> cases d₀ <;> norm_num)

private lemma xor3_pair_map_uniform {i j : Fin 4} (hij : i ≠ j) :
    (noiselessGate3PMF .xor3).map (fun x : Fin 4 → Bool ↦ (x i, x j)) =
      PMF.uniformFintype (Bool × Bool) := by
  ext ⟨a₀, b₀⟩
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply,
    show (Fintype.card (Bool × Bool) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4 : ℝ) from by
      simp only [Fintype.card_prod, Fintype.card_bool]
      exact inv_natCast_eq_ofReal (n := 4) (by norm_num)]
  have hcond : ∀ x : Fin 4 → Bool, ((a₀, b₀) = (x i, x j)) ↔
      ((a₀ == x i) && (b₀ == x j)) = true := fun x ↦ by
    cases a₀ <;> cases b₀ <;> cases x i <;> cases x j <;> simp
  simp_rw [hcond, ofReal_sum_cond_pmf]; congr 1; rw [sum_fin4_bool]
  simp_rw [noiselessGate3PMF_apply_toReal, LogicGate3.eval_xor3, Fintype.sum_bool]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (cases a₀ <;> cases b₀ <;> norm_num)

private lemma xor3_output_map_uniform :
    (noiselessGate3PMF .xor3).map (fun x : Fin 4 → Bool ↦ x 3) = PMF.uniformFintype Bool := by
  ext d₀
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply,
    show (Fintype.card Bool : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) from by
      simp only [Fintype.card_bool]; exact inv_natCast_eq_ofReal (n := 2) (by norm_num)]
  have hcond : ∀ x : Fin 4 → Bool, (d₀ = x 3) ↔ (d₀ == x 3) = true := fun x ↦ by
    cases d₀ <;> cases x 3 <;> simp
  simp_rw [hcond, ofReal_sum_cond_pmf]; congr 1; rw [sum_fin4_bool]
  simp_rw [noiselessGate3PMF_apply_toReal, LogicGate3.eval_xor3, Fintype.sum_bool]
  cases d₀ <;> norm_num

/-- Real-valued mutual information between any two inputs `(x i, x j)` (`i, j ∈ {0, 1, 2}`,
`i ≠ j`) and the output `x 3` vanishes for noiseless 3-input `XOR`. -/
theorem toReal_mutualInfoRV_noiselessGate3_xor3_pair_output {i j : Fin 4}
    (hi : i ∈ ({0, 1, 2} : Finset (Fin 4))) (hj : j ∈ ({0, 1, 2} : Finset (Fin 4)))
    (hij : i ≠ j) :
    (InformationTheory.mutualInfoRV (fun x : Fin 4 → Bool ↦ (x i, x j)) (fun x ↦ x 3)
      (noiselessGate3PMF .xor3).toMeasure).toReal = 0 := by
  rw [InformationTheory.toReal_mutualInfoRV_eq_add_sub_joint
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyRVReal_def,
    InformationTheory.shannonEntropyRVReal_def, PMF.toMeasure_map _ _ Measurable.of_discrete,
    PMF.toMeasure_map _ _ Measurable.of_discrete, PMF.toMeasure_map _ _ Measurable.of_discrete,
    xor3_pair_map_uniform hij, xor3_output_map_uniform, xor3_triple_map_uniform hi hj hij,
    InformationTheory.shannonEntropyReal_toMeasure, InformationTheory.shannonEntropyReal_toMeasure,
    InformationTheory.shannonEntropyReal_toMeasure,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).2 rfl]
  simp only [Fintype.card_prod, Fintype.card_bool]
  rw [show ((2 * 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow,
    show ((2 * 2 * 2 : ℕ) : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  norm_num; ring

/-- Vanishing mutual information `mutualInfoRV (x i, x j) (x 3) = 0` between any two distinct
inputs `i, j ∈ {0, 1, 2}` and output `3` in noiseless 3-input `XOR`. -/
theorem mutualInfoRV_noiselessGate3_xor3_pair_output {i j : Fin 4}
    (hi : i ∈ ({0, 1, 2} : Finset (Fin 4))) (hj : j ∈ ({0, 1, 2} : Finset (Fin 4)))
    (hij : i ≠ j) :
    InformationTheory.mutualInfoRV (fun x : Fin 4 → Bool ↦ (x i, x j)) (fun x ↦ x 3)
      (noiselessGate3PMF .xor3).toMeasure = 0 := by
  have hne : InformationTheory.mutualInfoRV (fun x : Fin 4 → Bool ↦ (x i, x j)) (fun x ↦ x 3)
      (noiselessGate3PMF .xor3).toMeasure ≠ ⊤ :=
    InformationTheory.mutualInfoRV_ne_top_of_fintype _ _ _
  exact (ENNReal.toReal_eq_zero_iff _).1
    (toReal_mutualInfoRV_noiselessGate3_xor3_pair_output hi hj hij) |>.resolve_right hne

end NoiselessEntropiesAndSynergy

/-! ### 5. In- and outeractions, gate separation, and synergy hierarchy -/

section InAndOuteractions

/-- Unsigned 3-variable outeraction `I*_k = I_{012} + I_{{0,1,2} \ {k}}` of `k : Fin 3`. -/
def gateOuteraction3 (p : PMF (Fin 3 → Bool)) (k : Fin 3) : ℝ :=
  mfi p {0, 1, 2} + mfi p (({0, 1, 2} : Finset (Fin 3)).erase k)

/-- Definitional unfolding of `gateOuteraction3`. -/
theorem gateOuteraction3_def (p : PMF (Fin 3 → Bool)) (k : Fin 3) :
    gateOuteraction3 p k = mfi p {0, 1, 2} + mfi p (({0, 1, 2} : Finset (Fin 3)).erase k) := rfl

/-- Pointwise evaluation of `gateOuteraction3`. -/
@[simp, grind =]
theorem gateOuteraction3_apply (p : PMF (Fin 3 → Bool)) (k : Fin 3) :
    gateOuteraction3 p k = mfi p {0, 1, 2} + mfi p (({0, 1, 2} : Finset (Fin 3)).erase k) := rfl

/-- Signed 3-variable outeraction `J*_k = I_{012} - I_{{0,1,2} \ {k}}` of `k : Fin 3`. -/
def signedOuteraction3 (p : PMF (Fin 3 → Bool)) (k : Fin 3) : ℝ :=
  mfi p {0, 1, 2} - mfi p (({0, 1, 2} : Finset (Fin 3)).erase k)

/-- Definitional unfolding of `signedOuteraction3`. -/
theorem signedOuteraction3_def (p : PMF (Fin 3 → Bool)) (k : Fin 3) :
    signedOuteraction3 p k = mfi p {0, 1, 2} - mfi p (({0, 1, 2} : Finset (Fin 3)).erase k) := rfl

/-- Pointwise evaluation of `signedOuteraction3`. -/
@[simp, grind =]
theorem signedOuteraction3_apply (p : PMF (Fin 3 → Bool)) (k : Fin 3) :
    signedOuteraction3 p k = mfi p {0, 1, 2} - mfi p (({0, 1, 2} : Finset (Fin 3)).erase k) := rfl

/-- Symmetric product of signed 3-variable outeractions `J̄* = J*_0 * J*_1 * J*_2`. -/
def symSignedOuteraction3 (p : PMF (Fin 3 → Bool)) : ℝ :=
  signedOuteraction3 p 0 * signedOuteraction3 p 1 * signedOuteraction3 p 2

/-- Definitional unfolding of `symSignedOuteraction3`. -/
theorem symSignedOuteraction3_def (p : PMF (Fin 3 → Bool)) :
    symSignedOuteraction3 p =
      signedOuteraction3 p 0 * signedOuteraction3 p 1 * signedOuteraction3 p 2 := rfl

/-- Pointwise evaluation of `symSignedOuteraction3`. -/
@[simp, grind =]
theorem symSignedOuteraction3_apply (p : PMF (Fin 3 → Bool)) :
    symSignedOuteraction3 p =
      signedOuteraction3 p 0 * signedOuteraction3 p 1 * signedOuteraction3 p 2 := rfl

private lemma log_sq_div {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    Real.log ((p * p) / (ε * ε)) = (1 / 2) * (4 * Real.log (p / ε)) := by
  have hp0 : p ≠ 0 := hp.ne'; have hε0 : ε ≠ 0 := hε.ne'
  rw [show (p * p) / (ε * ε) = (p / ε) ^ 2 by field_simp, Real.log_pow]; norm_num; ring

private lemma log_inv_sq_div {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    Real.log ((ε * ε) / (p * p)) = -(1 / 2) * (4 * Real.log (p / ε)) := by
  have hp0 : p ≠ 0 := hp.ne'; have hε0 : ε ≠ 0 := hε.ne'
  rw [show (ε * ε) / (p * p) = ((p / ε) ^ 2)⁻¹ by field_simp, Real.log_inv, Real.log_pow]
  norm_num; ring

private lemma log_single_div {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    Real.log ((p * ε) / (ε * ε)) = (1 / 4) * (4 * Real.log (p / ε)) := by
  have hε0 : ε ≠ 0 := hε.ne'; rw [show (p * ε) / (ε * ε) = p / ε by field_simp]; ring

private lemma log_inv_single_div {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    Real.log ((ε * p) / (p * p)) = -(1 / 4) * (4 * Real.log (p / ε)) := by
  have hp0 : p ≠ 0 := hp.ne'
  rw [show (ε * p) / (p * p) = (p / ε)⁻¹ by field_simp, Real.log_inv]; ring

private lemma log_cancel_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (x : ℝ) :
    Real.log ((a * b) / (b * a)) = 0 * x := by
  rw [mul_comm a b, div_self (mul_ne_zero hb ha), Real.log_one, zero_mul]

private lemma mfi_fin3_pair_12 (q : PMF (Fin 3 → Bool)) (hq : ∀ x, 0 < (q x).toReal) :
    mfi q {1, 2} = Real.log (((q ![false, true, true]).toReal * (q ![false, false, false]).toReal) /
      ((q ![false, true, false]).toReal * (q ![false, false, true]).toReal)) := by
  have h1 : (fun m : Fin 3 ↦ decide (m = 1 ∨ m = 2)) = ![false, true, true] := by decide
  have h2 : (fun _ : Fin 3 ↦ false) = ![false, false, false] := by decide
  have h3 : (fun m : Fin 3 ↦ decide (m = 1)) = ![false, true, false] := by decide
  have h4 : (fun m : Fin 3 ↦ decide (m = 2)) = ![false, false, true] := by decide
  rw [mfi_pair q (by decide) (hq _) (hq _) (hq _) (hq _), h1, h2, h3, h4]

private lemma mfi_fin3_pair_02 (q : PMF (Fin 3 → Bool)) (hq : ∀ x, 0 < (q x).toReal) :
    mfi q {0, 2} = Real.log (((q ![true, false, true]).toReal * (q ![false, false, false]).toReal) /
      ((q ![true, false, false]).toReal * (q ![false, false, true]).toReal)) := by
  have h1 : (fun m : Fin 3 ↦ decide (m = 0 ∨ m = 2)) = ![true, false, true] := by decide
  have h2 : (fun _ : Fin 3 ↦ false) = ![false, false, false] := by decide
  have h3 : (fun m : Fin 3 ↦ decide (m = 0)) = ![true, false, false] := by decide
  have h4 : (fun m : Fin 3 ↦ decide (m = 2)) = ![false, false, true] := by decide
  rw [mfi_pair q (by decide) (hq _) (hq _) (hq _) (hq _), h1, h2, h3, h4]

private lemma mfi_fin3_pair_01 (q : PMF (Fin 3 → Bool)) (hq : ∀ x, 0 < (q x).toReal) :
    mfi q {0, 1} = Real.log (((q ![true, true, false]).toReal * (q ![false, false, false]).toReal) /
      ((q ![true, false, false]).toReal * (q ![false, true, false]).toReal)) := by
  have h1 : (fun m : Fin 3 ↦ decide (m = 0 ∨ m = 1)) = ![true, true, false] := by decide
  have h2 : (fun _ : Fin 3 ↦ false) = ![false, false, false] := by decide
  have h3 : (fun m : Fin 3 ↦ decide (m = 0)) = ![true, false, false] := by decide
  have h4 : (fun m : Fin 3 ↦ decide (m = 1)) = ![false, true, false] := by decide
  rw [mfi_pair q (by decide) (hq _) (hq _) (hq _) (hq _), h1, h2, h3, h4]

private lemma mfi_noisyGate_012 (g : LogicGate2) (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    mfi (noisyGatePMF g p ε hp.le hε.le hsum) {0, 1, 2} =
      (match g with
      | .xnor => 1 | .xor => -1 | .and => 1 / 2
      | .or => -(1 / 2) | .nand => -(1 / 2) | .nor => 1 / 2) * (4 * Real.log (p / ε)) := by
  cases g
  · rw [mfi_noisyGate_xnor_eq p ε hp hε hsum, one_mul]
  · rw [mfi_noisyGate_xor p ε hp hε hsum]; ring
  · rw [mfi_noisyGate_and_eq p ε hp hε hsum]
  · rw [mfi_noisyGate_or_eq p ε hp hε hsum]
  · rw [mfi_noisyGate_nand p ε hp hε hsum]
  · rw [mfi_noisyGate_nor p ε hp hε hsum]

private lemma mfi_noisyGate_io (g : LogicGate2) (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) (k : Fin 3) (hk : k = 0 ∨ k = 1) :
    mfi (noisyGatePMF g p ε hp.le hε.le hsum) {k, 2} =
      (match g with
      | .xnor => -(1 / 2) | .xor => 1 / 2 | .and => 0
      | .or => 1 / 2 | .nand => 0 | .nor => -(1 / 2)) * (4 * Real.log (p / ε)) := by
  rcases hk with rfl | rfl <;>
  · first
    | rw [mfi_fin3_pair_02 _ (noisyGatePMF_pos g hp hε hsum)]
    | rw [mfi_fin3_pair_12 _ (noisyGatePMF_pos g hp hε hsum)]
    simp only [noisyGatePMF_vec_toReal]
    cases g
    · change Real.log ((ε * ε) / (p * p)) = _; exact log_inv_sq_div hp hε
    · change Real.log ((p * p) / (ε * ε)) = _; exact log_sq_div hp hε
    · change Real.log ((ε * p) / (p * ε)) = _; exact log_cancel_zero hε.ne' hp.ne' _
    · change Real.log ((p * p) / (ε * ε)) = _; exact log_sq_div hp hε
    · change Real.log ((p * ε) / (ε * p)) = _; exact log_cancel_zero hp.ne' hε.ne' _
    · change Real.log ((ε * ε) / (p * p)) = _; exact log_inv_sq_div hp hε

private lemma mfi_noisyGate_01 (g : LogicGate2) (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    mfi (noisyGatePMF g p ε hp.le hε.le hsum) {0, 1} =
      (match g with
      | .xnor => -(1 / 2) | .xor => 1 / 2 | .and => -(1 / 4)
      | .or => 1 / 4 | .nand => 1 / 4 | .nor => -(1 / 4)) * (4 * Real.log (p / ε)) := by
  rw [mfi_fin3_pair_01 _ (noisyGatePMF_pos g hp hε hsum)]
  simp only [noisyGatePMF_vec_toReal]
  cases g
  · change Real.log ((ε * ε) / (p * p)) = _; exact log_inv_sq_div hp hε
  · change Real.log ((p * p) / (ε * ε)) = _; exact log_sq_div hp hε
  · change Real.log ((ε * p) / (p * p)) = _; exact log_inv_single_div hp hε
  · change Real.log ((ε * p) / (ε * ε)) = _; rw [mul_comm ε p]; exact log_single_div hp hε
  · change Real.log ((p * ε) / (ε * ε)) = _; exact log_single_div hp hε
  · change Real.log ((p * ε) / (p * p)) = _; rw [mul_comm p ε]; exact log_inv_single_div hp hε

/-- Closed-form evaluation of `gateOuteraction3 (noisyGatePMF g p ε ...) 0` ($I^*_A$). -/
theorem noisyGate_gateOuteraction3_0 (g : LogicGate2) (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    gateOuteraction3 (noisyGatePMF g p ε hp.le hε.le hsum) 0 =
      (match g with
      | .xnor => 1 / 2 | .xor => -(1 / 2) | .and => 1 / 2
      | .or => 0 | .nand => -(1 / 2) | .nor => 0) * (4 * Real.log (p / ε)) := by
  have he : ({0, 1, 2} : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  rw [gateOuteraction3_def, he, mfi_noisyGate_012 g p ε hp hε hsum,
    mfi_noisyGate_io g p ε hp hε hsum 1 (Or.inr rfl)]; cases g <;> ring

/-- Closed-form evaluation of `signedOuteraction3 (noisyGatePMF g p ε ...) 0` ($J^*_A$). -/
theorem noisyGate_signedOuteraction3_0 (g : LogicGate2) (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    signedOuteraction3 (noisyGatePMF g p ε hp.le hε.le hsum) 0 =
      (match g with
      | .xnor => 3 / 2 | .xor => -(3 / 2) | .and => 1 / 2
      | .or => -1 | .nand => -(1 / 2) | .nor => 1) * (4 * Real.log (p / ε)) := by
  have he : ({0, 1, 2} : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  rw [signedOuteraction3_def, he, mfi_noisyGate_012 g p ε hp hε hsum,
    mfi_noisyGate_io g p ε hp hε hsum 1 (Or.inr rfl)]; cases g <;> ring

/-- Symmetry `J*_B = J*_A` between the two input coordinates `1` and `0` of `noisyGatePMF`. -/
theorem noisyGate_signedOuteraction3_1_eq_0 (g : LogicGate2) (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    signedOuteraction3 (noisyGatePMF g p ε hp.le hε.le hsum) 1 =
      signedOuteraction3 (noisyGatePMF g p ε hp.le hε.le hsum) 0 := by
  have he0 : ({0, 1, 2} : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : ({0, 1, 2} : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  rw [signedOuteraction3_def, signedOuteraction3_def, he0, he1,
    mfi_noisyGate_io g p ε hp hε hsum 0 (Or.inl rfl),
    mfi_noisyGate_io g p ε hp hε hsum 1 (Or.inr rfl)]

/-- Closed-form evaluation of `signedOuteraction3 (noisyGatePMF g p ε ...) 2` ($J^*_C$). -/
theorem noisyGate_signedOuteraction3_2 (g : LogicGate2) (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    signedOuteraction3 (noisyGatePMF g p ε hp.le hε.le hsum) 2 =
      (match g with
      | .xnor => 3 / 2 | .xor => -(3 / 2) | .and => 3 / 4
      | .or => -(3 / 4) | .nand => -(3 / 4) | .nor => 3 / 4) * (4 * Real.log (p / ε)) := by
  have he : ({0, 1, 2} : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [signedOuteraction3_def, he, mfi_noisyGate_012 g p ε hp hε hsum,
    mfi_noisyGate_01 g p ε hp hε hsum]; cases g <;> ring

/-- Closed-form evaluation of `symSignedOuteraction3 (noisyGatePMF g p ε ...)` ($\overline{J}^*$).
-/
theorem noisyGate_symSignedOuteraction3 (g : LogicGate2) (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    symSignedOuteraction3 (noisyGatePMF g p ε hp.le hε.le hsum) =
      (match g with
      | .xnor => 27 / 8 | .xor => -(27 / 8) | .and => 3 / 16
      | .or => -(3 / 4) | .nand => -(3 / 16) | .nor => 3 / 4) * (4 * Real.log (p / ε)) ^ 3 := by
  rw [symSignedOuteraction3_def, noisyGate_signedOuteraction3_1_eq_0 g p ε hp hε hsum,
    noisyGate_signedOuteraction3_0 g p ε hp hε hsum,
    noisyGate_signedOuteraction3_2 g p ε hp hε hsum]; cases g <;> ring

/-- Complete outeraction table (`I*_A`, `J*_A`, `J*_C`, and `J̄*`) for all six noisy 2-input logic
gates at equal noise level `(p, ε)` in terms of `I = 4 * Real.log (p / ε)`. -/
theorem noisyGate_inOuteraction_table (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) :
    let q := fun g : LogicGate2 ↦ noisyGatePMF g p ε hp.le hε.le hsum
    let I := 4 * Real.log (p / ε)
    (gateOuteraction3 (q .xnor) 0 = (1 / 2) * I ∧ signedOuteraction3 (q .xnor) 0 = (3 / 2) * I ∧
      signedOuteraction3 (q .xnor) 2 = (3 / 2) * I ∧
      symSignedOuteraction3 (q .xnor) = (27 / 8) * I ^ 3) ∧
    (gateOuteraction3 (q .xor) 0 = -(1 / 2) * I ∧ signedOuteraction3 (q .xor) 0 = -(3 / 2) * I ∧
      signedOuteraction3 (q .xor) 2 = -(3 / 2) * I ∧
      symSignedOuteraction3 (q .xor) = -(27 / 8) * I ^ 3) ∧
    (gateOuteraction3 (q .and) 0 = (1 / 2) * I ∧ signedOuteraction3 (q .and) 0 = (1 / 2) * I ∧
      signedOuteraction3 (q .and) 2 = (3 / 4) * I ∧
      symSignedOuteraction3 (q .and) = (3 / 16) * I ^ 3) ∧
    (gateOuteraction3 (q .or) 0 = 0 ∧ signedOuteraction3 (q .or) 0 = -I ∧
      signedOuteraction3 (q .or) 2 = -(3 / 4) * I ∧
      symSignedOuteraction3 (q .or) = -(3 / 4) * I ^ 3) ∧
    (gateOuteraction3 (q .nand) 0 = -(1 / 2) * I ∧ signedOuteraction3 (q .nand) 0 = -(1 / 2) * I ∧
      signedOuteraction3 (q .nand) 2 = -(3 / 4) * I ∧
      symSignedOuteraction3 (q .nand) = -(3 / 16) * I ^ 3) ∧
    (gateOuteraction3 (q .nor) 0 = 0 ∧ signedOuteraction3 (q .nor) 0 = I ∧
      signedOuteraction3 (q .nor) 2 = (3 / 4) * I ∧
      symSignedOuteraction3 (q .nor) = (3 / 4) * I ^ 3) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [noisyGate_gateOuteraction3_0 _ p ε hp hε hsum,
      noisyGate_signedOuteraction3_0 _ p ε hp hε hsum,
      noisyGate_signedOuteraction3_2 _ p ε hp hε hsum,
      noisyGate_symSignedOuteraction3 _ p ε hp hε hsum] <;> ring

private lemma four_mul_log_div_ne_zero {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) (hne : p ≠ ε) :
    4 * Real.log (p / ε) ≠ 0 := by
  have hlog_ne : Real.log (p / ε) ≠ 0 := by
    rw [ne_eq, Real.log_eq_zero]; push Not
    exact ⟨(div_pos hp hε).ne', fun h ↦ hne ((div_eq_one_iff_eq hε.ne').1 h),
      by linarith [div_pos hp hε]⟩
  exact mul_ne_zero (by norm_num) hlog_ne

/-- Complete gate separation by `signedOuteraction3`: whenever `p ≠ ε` (`p, ε > 0`), the map
`g ↦ signedOuteraction3 (noisyGatePMF g p ε ...) 0` is injective across all six gates. -/
theorem signedOuteraction3_injective {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) (hne : p ≠ ε) :
    Function.Injective
      (fun g : LogicGate2 ↦ signedOuteraction3 (noisyGatePMF g p ε hp.le hε.le hsum) 0) := by
  intro g₁ g₂ hEq; dsimp only at hEq
  rw [noisyGate_signedOuteraction3_0 g₁ p ε hp hε hsum,
    noisyGate_signedOuteraction3_0 g₂ p ε hp hε hsum] at hEq
  have hc := mul_right_cancel₀ (four_mul_log_div_ne_zero hp hε hne) hEq
  cases g₁ <;> cases g₂ <;> first | rfl | (exfalso; revert hc; norm_num)

/-- Complete gate separation by `symSignedOuteraction3`: whenever `p ≠ ε` (`p, ε > 0`),
`g ↦ symSignedOuteraction3 (noisyGatePMF g p ε ...)` is injective across all six gates. -/
theorem symSignedOuteraction3_injective {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hsum : 4 * p + 4 * ε = 1) (hne : p ≠ ε) :
    Function.Injective
      (fun g : LogicGate2 ↦ symSignedOuteraction3 (noisyGatePMF g p ε hp.le hε.le hsum)) := by
  intro g₁ g₂ hEq; dsimp only at hEq
  rw [noisyGate_symSignedOuteraction3 g₁ p ε hp hε hsum,
    noisyGate_symSignedOuteraction3 g₂ p ε hp hε hsum] at hEq
  have hc := mul_right_cancel₀ (pow_ne_zero 3 (four_mul_log_div_ne_zero hp hε hne)) hEq
  cases g₁ <;> cases g₂ <;> first | rfl | (exfalso; revert hc; norm_num)

/-- Strict synergy hierarchy of signed outeractions `J*_A` whenever `p > ε > 0`. -/
theorem noisyGate_signedOuteraction3_hierarchy {p ε : ℝ} (hε : 0 < ε) (hεp : ε < p)
    (hsum : 4 * p + 4 * ε = 1) :
    let hp : 0 < p := hε.trans hεp
    let J := fun g : LogicGate2 ↦ signedOuteraction3 (noisyGatePMF g p ε hp.le hε.le hsum) 0
    J .xnor > J .nor ∧ J .nor > J .and ∧ J .and > 0 ∧
      0 > J .nand ∧ J .nand > J .or ∧ J .or > J .xor := by
  intro hp J
  have hI : 0 < 4 * Real.log (p / ε) :=
    mul_pos (by norm_num) (Real.log_pos ((one_lt_div hε).2 hεp))
  dsimp only [J]
  simp only [noisyGate_signedOuteraction3_0 _ p ε hp hε hsum]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end InAndOuteractions

/-! ### 6. Domain-authentic non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness instantiating noisy 2-input gates at `(p, ε) = (1 / 6, 1 / 12)`,
noisy 3-input gates at `(p, ε) = (1 / 12, 1 / 24)`, and noiseless 2- and 3-input gates. -/
theorem logicGates_witness :
    let hp2 : (0 : ℝ) < 1 / 6 := by norm_num
    let hε2 : (0 : ℝ) < 1 / 12 := by norm_num
    let hsum2 : 4 * (1 / 6 : ℝ) + 4 * (1 / 12 : ℝ) = 1 := by norm_num
    let hp3 : (0 : ℝ) < 1 / 12 := by norm_num
    let hε3 : (0 : ℝ) < 1 / 24 := by norm_num
    let hsum3 : 8 * (1 / 12 : ℝ) + 8 * (1 / 24 : ℝ) = 1 := by norm_num
    let J := fun g : LogicGate2 ↦
      signedOuteraction3 (noisyGatePMF g (1 / 6) (1 / 12) hp2.le hε2.le hsum2) 0
    mfi (noisyGatePMF .xnor (1 / 6) (1 / 12) hp2.le hε2.le hsum2) {0, 1, 2} = 4 * Real.log 2 ∧
      mfi (noisyGatePMF .and (1 / 6) (1 / 12) hp2.le hε2.le hsum2) {0, 1, 2} = 2 * Real.log 2 ∧
      J .xnor > J .nor ∧ J .nor > J .and ∧ J .and > 0 ∧
      0 > J .nand ∧ J .nand > J .or ∧ J .or > J .xor ∧
      mfi (noisyGate3PMF .xor3 (1 / 12) (1 / 24) hp3.le hε3.le hsum3) {0, 1, 2, 3} =
        8 * Real.log 2 ∧
      mfi (noisyGate3PMF .and3 (1 / 12) (1 / 24) hp3.le hε3.le hsum3) {0, 1, 2, 3} =
        2 * Real.log 2 ∧
      higherMutualInfo (noiselessGatePMF .xor).toMeasure {0, 1, 2} = -Real.log 2 ∧
      higherMutualInfo (noiselessGatePMF .xor).toMeasure {0, 2} = 0 ∧
      higherMutualInfo (noiselessGatePMF .and).toMeasure {0, 1, 2} =
        -Real.log (3 ^ (3 / 4 : ℝ) / 4) - Real.log 2 ∧
      0 < InformationTheory.subsetEntropyReal (noiselessGatePMF .and).toMeasure {2} ∧
      higherMutualInfo (noiselessGate3PMF .xor3).toMeasure {0, 1} = 0 ∧
      InformationTheory.mutualInfoRV (fun x : Fin 4 → Bool ↦ (x 0, x 1)) (fun x ↦ x 3)
        (noiselessGate3PMF .xor3).toMeasure = 0 := by
  intro hp2 hε2 hsum2 hp3 hε3 hsum3 J
  have h2 : (1 / 6 : ℝ) / (1 / 12 : ℝ) = 2 := by norm_num
  have h3 : (1 / 12 : ℝ) / (1 / 24 : ℝ) = 2 := by norm_num
  have hxnor := (mfi_noisyGate_xnor_eq (1 / 6) (1 / 12) hp2 hε2 hsum2).trans (by rw [h2])
  have hand := (mfi_noisyGate_and_eq (1 / 6) (1 / 12) hp2 hε2 hsum2).trans (by rw [h2])
  have hhier := noisyGate_signedOuteraction3_hierarchy hε2 (by norm_num) hsum2
  have hxor3 := (mfi_noisyGate3_xor3 (1 / 12) (1 / 24) hp3 hε3 hsum3).trans (by rw [h3])
  have hand3 := (mfi_noisyGate3_and3 (1 / 12) (1 / 24) hp3 hε3 hsum3).trans (by rw [h3])
  have hm : LogicGate2.and ∈ ({.and, .or, .nand, .nor} : Finset LogicGate2) := by decide
  exact ⟨hxnor, by linarith, hhier.1, hhier.2.1, hhier.2.2.1, hhier.2.2.2.1, hhier.2.2.2.2.1,
    hhier.2.2.2.2.2, hxor3, hand3, higherMutualInfo_noiselessGate_xor_012,
    higherMutualInfo_noiselessGate_xor_02, higherMutualInfo_noiselessGate_012_of_imbalanced hm,
    (subsetEntropyReal_noiselessGate_2_of_imbalanced hm).2.2,
    higherMutualInfo_noiselessGate3_xor3_01,
    mutualInfoRV_noiselessGate3_xor3_pair_output (by decide) (by decide) (by decide)⟩

end Witness

end Papers.arxiv_2205_04440

end
