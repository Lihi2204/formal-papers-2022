module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriaan de Clercq, "The Daniell Integral:
   Integration without measure", arXiv:2211.14964v1, https://arxiv.org/abs/2211.14964. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Data.EReal.Operations

/-!
# Extended-Real Function Arithmetic and Extended Vector Lattices

This module formalizes the foundational extended-real function operations and extended vector
lattice structure from Section 3.1 and Remark 3.13 of Adriaan de Clercq, *The Daniell Integral:
Integration without measure* (`arXiv:2211.14964v1`), under standard Lean axioms:

* Extended-real addition and subtraction on `EReal` with the symmetric `0`-on-`∞ - ∞` convention
  (`erealAdd`, `erealSub`) and pointwise operations on `X → EReal` (`ambigSet`, `ambigFill`,
  `fnAdd`, `fnSub`, `fnSMul`, `fnAbs`, `finPart`, and real-valued embedding `realToERealFn`).
* The extended vector lattice join and meet identities `x ⊔ y = (1/2) (x + y + |x - y|)` and
  `x ⊓ y = (1/2) (x + y - |x - y|)` together with sharp counterexamples at `(⊥, 1)` and `(⊤, 1)`.
* Pointwise monotone limit predicates (`TendstoInc`, `TendstoDec`) and extended vector lattices
  (`IsExtendedVectorLattice`).

## Main declarations

* `Papers.arxiv_2211_14964.erealAdd`, `Papers.arxiv_2211_14964.fnAdd`,
  `Papers.arxiv_2211_14964.finPart`
* `Papers.arxiv_2211_14964.sup_eq_half_fnAdd_fnAbs_fnSub`,
  `Papers.arxiv_2211_14964.inf_eq_half_fnSub_fnAbs_fnSub`,
  `Papers.arxiv_2211_14964.exists_counterexample_rem_absolute_val`
* `Papers.arxiv_2211_14964.TendstoInc`, `Papers.arxiv_2211_14964.TendstoDec`
* `Papers.arxiv_2211_14964.IsExtendedVectorLattice`

## Source correspondence

* `Amalgamation.tex` (`arXiv:2211.14964v1`, lines 835–934,
  1201–1223): `\label{remark:ambig}`, `\label{rem:absolute_val}`, `\label{eqn:lattice_1}`,
  `\label{eqn:lattice_2}`.

## Formalization notes

* In `\label{rem:absolute_val}` (Equations `(3.4)`–`(3.5)`), the pointwise identities
  `x ⊔ y = (1/2) (x + y + |x - y|)` and `x ⊓ y = (1/2) (x + y - |x - y|)` under `∞ - ∞ = 0`
  require excluding `(⊥, r)` and `(⊤, r)` with nonzero real `r` (`sup_eq_half_fnAdd_fnAbs_fnSub`,
  `inf_eq_half_fnSub_fnAbs_fnSub`, `exists_counterexample_rem_absolute_val`); see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_14964

open Filter Set
open scoped Topology

/-! ### Extended-real arithmetic with symmetric `0` convention on `∞ - ∞` -/

/-- Extended-real addition setting the ambiguous `⊤ + ⊥` and `⊥ + ⊤` cases to `0`, matching
Royden's convention in the source paper. -/
def erealAdd (a b : EReal) : EReal :=
  if (a = ⊤ ∧ b = ⊥) ∨ (a = ⊥ ∧ b = ⊤) then 0 else a + b

theorem erealAdd_def (a b : EReal) :
    erealAdd a b = if (a = ⊤ ∧ b = ⊥) ∨ (a = ⊥ ∧ b = ⊤) then 0 else a + b := by rfl

/-- Extended-real subtraction `erealAdd a (-b)` with `⊤ - ⊤ = 0` and `⊥ - ⊥ = 0`. -/
def erealSub (a b : EReal) : EReal :=
  erealAdd a (-b)

theorem erealSub_def (a b : EReal) : erealSub a b = erealAdd a (-b) := by rfl

@[simp] theorem erealAdd_top_bot : erealAdd ⊤ ⊥ = 0 := by simp [erealAdd]
@[simp] theorem erealAdd_bot_top : erealAdd ⊥ ⊤ = 0 := by simp [erealAdd]
@[simp] theorem erealAdd_top_top : erealAdd ⊤ ⊤ = ⊤ := by simp [erealAdd]
@[simp] theorem erealAdd_bot_bot : erealAdd ⊥ ⊥ = ⊥ := by simp [erealAdd]
@[simp] theorem erealAdd_zero (a : EReal) : erealAdd a 0 = a := by
  induction a <;> simp [erealAdd]
@[simp] theorem zero_erealAdd (a : EReal) : erealAdd 0 a = a := by
  induction a <;> simp [erealAdd]

@[simp] theorem erealAdd_coe_left (r : ℝ) (a : EReal) :
    erealAdd (r : EReal) a = (r : EReal) + a := by
  simp [erealAdd, EReal.coe_ne_top, EReal.coe_ne_bot]

@[simp] theorem erealAdd_coe_right (a : EReal) (r : ℝ) :
    erealAdd a (r : EReal) = a + (r : EReal) := by
  simp [erealAdd, EReal.coe_ne_top, EReal.coe_ne_bot]

theorem erealAdd_coe_coe (r s : ℝ) :
    erealAdd (r : EReal) (s : EReal) = ((r + s : ℝ) : EReal) := by
  simp [← EReal.coe_add]

theorem erealAdd_comm (a b : EReal) : erealAdd a b = erealAdd b a := by
  induction a <;> induction b <;> simp [erealAdd, add_comm]

@[simp] theorem neg_erealAdd (a b : EReal) : -(erealAdd a b) = erealAdd (-a) (-b) := by
  induction a <;> induction b <;> simp [erealAdd, ← EReal.coe_add, ← EReal.coe_neg, add_comm]

@[simp] theorem erealAdd_neg_self (a : EReal) : erealAdd a (-a) = 0 := by
  induction a <;> simp [erealAdd, ← EReal.coe_neg, ← EReal.coe_add]

@[simp] theorem erealSub_self (a : EReal) : erealSub a a = 0 := erealAdd_neg_self a
@[simp] theorem erealSub_zero (a : EReal) : erealSub a 0 = a := by simp [erealSub]
@[simp] theorem zero_erealSub (a : EReal) : erealSub 0 a = -a := by simp [erealSub]
@[simp] theorem neg_erealSub (a b : EReal) : -(erealSub a b) = erealSub b a := by
  rw [erealSub, neg_erealAdd, neg_neg, erealAdd_comm, erealSub]
@[simp] theorem erealSub_coe_coe (r s : ℝ) :
    erealSub (r : EReal) (s : EReal) = ((r - s : ℝ) : EReal) := by
  simp [erealSub, ← EReal.coe_neg, ← EReal.coe_add, sub_eq_add_neg]

theorem erealAdd_coe_erealSub (r : ℝ) (b : EReal) :
    erealAdd (r : EReal) (erealSub b (r : EReal)) = b := by
  induction b with
  | bot => simp [erealSub, erealAdd, EReal.coe_ne_top, EReal.coe_ne_bot]
  | coe s =>
    rw [erealSub_coe_coe, erealAdd_coe_coe]
    congr 1; ring
  | top => simp [erealSub, erealAdd, EReal.coe_ne_top, EReal.coe_ne_bot]

theorem ereal_coe_max (r s : ℝ) :
    ((max r s : ℝ) : EReal) = max (r : EReal) (s : EReal) := by
  rcases le_total r s with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

theorem ereal_coe_min (r s : ℝ) :
    ((min r s : ℝ) : EReal) = min (r : EReal) (s : EReal) := by
  rcases le_total r s with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]

theorem tendsto_ereal_add {α : Type*} {l : Filter α} {f g : α → EReal} {a b : EReal}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (h₁ : a ≠ ⊤ ∨ b ≠ ⊥) (h₂ : a ≠ ⊥ ∨ b ≠ ⊤) :
    Tendsto (fun x ↦ f x + g x) l (𝓝 (a + b)) :=
  (EReal.continuousAt_add h₁ h₂).tendsto.comp (hf.prodMk_nhds hg)

theorem erealAdd_eq_add_of_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    erealAdd a b = a + b := by
  simp [erealAdd, ha, hb]

theorem erealAdd_eq_add_of_not_ambig {a b : EReal}
    (h : ¬((a = ⊤ ∧ b = ⊥) ∨ (a = ⊥ ∧ b = ⊤))) :
    erealAdd a b = a + b := by
  simp [erealAdd, h]

/-- `erealAdd` is monotone in both arguments on all of `EReal`. -/
theorem erealAdd_le_erealAdd {a₁ a₂ b₁ b₂ : EReal} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    erealAdd a₁ b₁ ≤ erealAdd a₂ b₂ := by
  have h1 : ∀ x y z : EReal, x ≤ y → erealAdd x z ≤ erealAdd y z := by
    intro x y z hxy
    induction z with
    | bot =>
      induction x <;> induction y <;> simp_all [erealAdd]
    | coe r =>
      simp only [erealAdd_coe_right]
      gcongr
    | top =>
      induction x <;> induction y <;> simp_all [erealAdd]
  exact (h1 a₁ a₂ b₁ ha).trans
    (by rw [erealAdd_comm a₂ b₁, erealAdd_comm a₂ b₂]; exact h1 _ _ _ hb)

theorem erealSub_nonneg_of_le {a b : EReal} (h : a ≤ b) : 0 ≤ erealSub b a := by
  rw [← erealSub_self a]
  exact erealAdd_le_erealAdd h le_rfl

theorem erealSub_le_erealSub {a₁ a₂ b₁ b₂ : EReal} (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    erealSub a₁ b₁ ≤ erealSub a₂ b₂ :=
  erealAdd_le_erealAdd ha (EReal.neg_le_neg_iff.mpr hb)

/-- Nonnegative real scalar multiplication distributes over `erealAdd`. -/
theorem erealMul_erealAdd_nonneg {c : ℝ} (hc : 0 ≤ c) (a b : EReal) :
    (c : EReal) * erealAdd a b = erealAdd ((c : EReal) * a) ((c : EReal) * b) := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp
  · induction a <;> induction b
    · simp [erealAdd, EReal.coe_mul_bot_of_pos hpos]
    · simp [erealAdd, ← EReal.coe_mul, EReal.coe_mul_bot_of_pos hpos, EReal.coe_ne_top]
    · simp [erealAdd, EReal.coe_mul_bot_of_pos hpos, EReal.coe_mul_top_of_pos hpos]
    · simp [erealAdd, ← EReal.coe_mul, EReal.coe_mul_bot_of_pos hpos, EReal.coe_ne_top]
    · simp only [erealAdd_coe_coe, ← EReal.coe_mul]
      norm_cast; ring
    · simp [erealAdd, ← EReal.coe_mul, EReal.coe_mul_top_of_pos hpos, EReal.coe_ne_bot]
    · simp [erealAdd, EReal.coe_mul_top_of_pos hpos, EReal.coe_mul_bot_of_pos hpos]
    · simp [erealAdd, ← EReal.coe_mul, EReal.coe_mul_top_of_pos hpos, EReal.coe_ne_bot]
    · simp [erealAdd, EReal.coe_mul_top_of_pos hpos]

/-- Lattice modularity identity `(a ⊔ b) + (a ⊓ b) = a + b` for `erealAdd`. -/
theorem erealAdd_sup_inf (a b : EReal) :
    erealAdd (a ⊔ b) (a ⊓ b) = erealAdd a b := by
  rcases le_total a b with h | h
  · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, erealAdd_comm]
  · rw [sup_eq_left.mpr h, inf_eq_right.mpr h]

/-! ### Pointwise extended-real function operations -/

section FunctionOps

variable {X : Type*}

/-- The locus `P_{x+y}` where `x t + y t` is of the ambiguous form `∞ - ∞`. -/
def ambigSet (x y : X → EReal) : Set X :=
  {t | (x t = ⊤ ∧ y t = ⊥) ∨ (x t = ⊥ ∧ y t = ⊤)}

theorem ambigSet_def (x y : X → EReal) :
    ambigSet x y = {t | (x t = ⊤ ∧ y t = ⊥) ∨ (x t = ⊥ ∧ y t = ⊤)} := by rfl

@[simp, grind =] theorem mem_ambigSet_iff {x y : X → EReal} {t : X} :
    t ∈ ambigSet x y ↔ (x t = ⊤ ∧ y t = ⊥) ∨ (x t = ⊥ ∧ y t = ⊤) := by rfl

/-- Pointwise sum `x + y` with the ambiguous locus `P_{x+y}` filled with a constant `c : EReal`. -/
def ambigFill (x y : X → EReal) (c : EReal) (t : X) : EReal :=
  if (x t = ⊤ ∧ y t = ⊥) ∨ (x t = ⊥ ∧ y t = ⊤) then c else x t + y t

theorem ambigFill_def (x y : X → EReal) (c : EReal) :
    ambigFill x y c =
      fun t ↦ if (x t = ⊤ ∧ y t = ⊥) ∨ (x t = ⊥ ∧ y t = ⊤) then c else x t + y t := by rfl

@[simp, grind =] theorem ambigFill_apply (x y : X → EReal) (c : EReal) (t : X) :
    ambigFill x y c t =
      if (x t = ⊤ ∧ y t = ⊥) ∨ (x t = ⊥ ∧ y t = ⊤) then c else x t + y t := by rfl

theorem ambigFill_of_mem_ambigSet {x y : X → EReal} {c : EReal} {t : X}
    (ht : t ∈ ambigSet x y) : ambigFill x y c t = c :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem ambigFill_of_not_mem_ambigSet {x y : X → EReal} {c : EReal} {t : X}
    (ht : t ∉ ambigSet x y) : ambigFill x y c t = x t + y t :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Pointwise extended-real addition setting `∞ - ∞` to `0`. -/
def fnAdd (x y : X → EReal) (t : X) : EReal :=
  erealAdd (x t) (y t)

theorem fnAdd_def (x y : X → EReal) : fnAdd x y = fun t ↦ erealAdd (x t) (y t) := by rfl

@[simp, grind =] theorem fnAdd_apply (x y : X → EReal) (t : X) :
    fnAdd x y t = erealAdd (x t) (y t) := by rfl

theorem fnAdd_eq_ambigFill_zero (x y : X → EReal) : fnAdd x y = ambigFill x y 0 := by
  ext t; simp [fnAdd, ambigFill, erealAdd]

/-- Pointwise extended-real subtraction `fnAdd x (-y)`. -/
def fnSub (x y : X → EReal) (t : X) : EReal :=
  erealSub (x t) (y t)

theorem fnSub_def (x y : X → EReal) : fnSub x y = fun t ↦ erealSub (x t) (y t) := by rfl

@[simp, grind =] theorem fnSub_apply (x y : X → EReal) (t : X) :
    fnSub x y t = erealSub (x t) (y t) := by rfl

theorem fnSub_eq_fnAdd_neg (x y : X → EReal) : fnSub x y = fnAdd x (-y) := by rfl

/-- Pointwise real scalar multiplication `(c : EReal) * x t`. -/
def fnSMul (c : ℝ) (x : X → EReal) (t : X) : EReal :=
  (c : EReal) * x t

theorem fnSMul_def (c : ℝ) (x : X → EReal) : fnSMul c x = fun t ↦ (c : EReal) * x t := by rfl

@[simp, grind =] theorem fnSMul_apply (c : ℝ) (x : X → EReal) (t : X) :
    fnSMul c x t = (c : EReal) * x t := by rfl

/-- Pointwise extended-real absolute value `x ⊔ (-x)`. -/
def fnAbs (x : X → EReal) (t : X) : EReal :=
  x t ⊔ -(x t)

theorem fnAbs_def (x : X → EReal) : fnAbs x = fun t ↦ x t ⊔ -(x t) := by rfl

@[simp, grind =] theorem fnAbs_apply (x : X → EReal) (t : X) :
    fnAbs x t = x t ⊔ -(x t) := by rfl

theorem fnAbs_eq_sup_neg (x : X → EReal) : fnAbs x = x ⊔ (-x) := by rfl

theorem neg_fnAbs_eq_inf_neg (x : X → EReal) : -fnAbs x = x ⊓ (-x) := by
  ext t
  simp only [Pi.neg_apply, fnAbs_apply, Pi.inf_apply]
  rcases le_total (x t) (-(x t)) with h | h
  · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, neg_neg]
  · rw [sup_eq_left.mpr h, inf_eq_right.mpr h]

@[simp] theorem fnAbs_nonneg (x : X → EReal) : 0 ≤ fnAbs x := by
  intro t
  simp only [Pi.zero_apply, fnAbs_apply]
  rcases le_total 0 (x t) with h | h
  · exact h.trans le_sup_left
  · exact (EReal.neg_nonneg.mpr h).trans le_sup_right

@[simp] theorem fnAbs_neg (x : X → EReal) : fnAbs (-x) = fnAbs x := by
  ext t; simp [fnAbs, sup_comm]

theorem le_fnAbs_self (x : X → EReal) : x ≤ fnAbs x := fun _ ↦ le_sup_left

theorem neg_le_fnAbs_self (x : X → EReal) : -x ≤ fnAbs x := fun _ ↦ le_sup_right

theorem fnAbs_of_nonneg {x : X → EReal} (hx : 0 ≤ x) : fnAbs x = x := by
  ext t
  have hneg : -(x t) ≤ 0 := by simpa using EReal.neg_le_neg_iff.mpr (hx t)
  exact sup_eq_left.mpr (hneg.trans (hx t))

/-- Finite part `2x - x` of an extended-real function `x`, replacing `⊤` and `⊥` by `0` while
preserving all finite real values. -/
def finPart (x : X → EReal) : X → EReal :=
  fnSub (fnSMul 2 x) x

theorem finPart_def (x : X → EReal) : finPart x = fnSub (fnSMul 2 x) x := by rfl

@[simp] theorem finPart_apply_eq_coe (x : X → EReal) (t : X) :
    finPart x t = ((x t).toReal : EReal) := by
  simp only [finPart, fnSub_apply, fnSMul_apply]
  induction x t with
  | bot => simp [EReal.coe_mul_bot_of_pos two_pos]
  | coe r =>
    rw [← EReal.coe_mul, erealSub_coe_coe, EReal.toReal_coe]
    congr 1; ring
  | top => simp [EReal.coe_mul_top_of_pos two_pos]

theorem finPart_ne_top (x : X → EReal) (t : X) : finPart x t ≠ ⊤ := by
  rw [finPart_apply_eq_coe]; exact EReal.coe_ne_top _

theorem finPart_ne_bot (x : X → EReal) (t : X) : finPart x t ≠ ⊥ := by
  rw [finPart_apply_eq_coe]; exact EReal.coe_ne_bot _

@[simp] theorem fnAdd_finPart_fnSub (x y : X → EReal) :
    fnAdd (finPart x) (fnSub y (finPart x)) = y := by
  ext t
  rw [fnAdd_apply, fnSub_apply, finPart_apply_eq_coe, erealAdd_coe_erealSub]

theorem fnAdd_comm (x y : X → EReal) : fnAdd x y = fnAdd y x := by
  ext t; exact erealAdd_comm _ _

@[simp] theorem fnAdd_zero (x : X → EReal) : fnAdd x 0 = x := by ext t; simp
@[simp] theorem zero_fnAdd (x : X → EReal) : fnAdd 0 x = x := by ext t; simp
@[simp] theorem neg_fnAdd (x y : X → EReal) : -(fnAdd x y) = fnAdd (-x) (-y) := by
  ext t; simp
@[simp] theorem neg_fnSub (x y : X → EReal) : -(fnSub x y) = fnSub y x := by
  ext t; simp
@[simp] theorem fnSub_self (x : X → EReal) : fnSub x x = 0 := by ext t; simp
@[simp] theorem fnSub_zero (x : X → EReal) : fnSub x 0 = x := by ext t; simp
@[simp] theorem zero_fnSub (x : X → EReal) : fnSub 0 x = -x := by ext t; simp

theorem fnAdd_mono {x₁ x₂ y₁ y₂ : X → EReal} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    fnAdd x₁ y₁ ≤ fnAdd x₂ y₂ :=
  fun t ↦ erealAdd_le_erealAdd (hx t) (hy t)

theorem fnSub_mono {x₁ x₂ y₁ y₂ : X → EReal} (hx : x₁ ≤ x₂) (hy : y₂ ≤ y₁) :
    fnSub x₁ y₁ ≤ fnSub x₂ y₂ :=
  fun t ↦ erealSub_le_erealSub (hx t) (hy t)

theorem fnSub_nonneg_of_le {x y : X → EReal} (h : x ≤ y) : 0 ≤ fnSub y x :=
  fun t ↦ erealSub_nonneg_of_le (h t)

theorem fnAdd_sup_inf (x y : X → EReal) :
    fnAdd (x ⊔ y) (x ⊓ y) = fnAdd x y := by
  ext t; exact erealAdd_sup_inf (x t) (y t)

@[simp] theorem zero_fnSMul (x : X → EReal) : fnSMul 0 x = 0 := by ext t; simp
@[simp] theorem one_fnSMul (x : X → EReal) : fnSMul 1 x = x := by ext t; simp
@[simp] theorem neg_one_fnSMul (x : X → EReal) : fnSMul (-1) x = -x := by
  ext t
  have h : ((-1 : ℝ) : EReal) = -1 := rfl
  rw [fnSMul_apply, h, neg_one_mul, Pi.neg_apply]

@[simp] theorem fnSMul_zero (c : ℝ) : fnSMul c (0 : X → EReal) = 0 := by ext t; simp

theorem fnSMul_smul (a b : ℝ) (x : X → EReal) :
    fnSMul a (fnSMul b x) = fnSMul (a * b) x := by
  ext t; simp [fnSMul, mul_assoc]

theorem neg_fnSMul (c : ℝ) (x : X → EReal) : -(fnSMul c x) = fnSMul (-c) x := by
  ext t
  simp [fnSMul, EReal.coe_neg]

theorem fnSMul_neg (c : ℝ) (x : X → EReal) : fnSMul c (-x) = fnSMul (-c) x := by
  ext t
  rw [← neg_fnSMul]
  simp [fnSMul]

theorem fnSMul_mono_of_nonneg {c : ℝ} (hc : 0 ≤ c) {x y : X → EReal} (hxy : x ≤ y) :
    fnSMul c x ≤ fnSMul c y :=
  fun t ↦ mul_le_mul_of_nonneg_left (hxy t) (EReal.coe_nonneg.mpr hc)

theorem fnSMul_nonneg_of_nonneg {c : ℝ} (hc : 0 ≤ c) {x : X → EReal} (hx : 0 ≤ x) :
    0 ≤ fnSMul c x := by
  simpa using fnSMul_mono_of_nonneg hc hx

theorem fnSMul_fnAdd_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x y : X → EReal) :
    fnSMul c (fnAdd x y) = fnAdd (fnSMul c x) (fnSMul c y) := by
  ext t; exact erealMul_erealAdd_nonneg hc (x t) (y t)

/-- Extended vector lattice join identity `x ⊔ y = (1/2) (x + y + |x - y|)`, valid whenever
neither `(x t, y t)` nor `(y t, x t)` has the form `(⊥, r)` with nonzero real `r` (for example
whenever `x` and `y` never take `⊥`, or are real-valued). -/
theorem sup_eq_half_fnAdd_fnAbs_fnSub {x y : X → EReal}
    (hx : ∀ t, x t = ⊥ → y t = ⊥ ∨ y t = ⊤ ∨ y t = 0)
    (hy : ∀ t, y t = ⊥ → x t = ⊥ ∨ x t = ⊤ ∨ x t = 0) :
    x ⊔ y = fnSMul (1 / 2) (fnAdd (fnAdd x y) (fnAbs (fnSub x y))) := by
  ext t
  simp only [Pi.sup_apply, fnSMul_apply, fnAdd_apply, fnAbs_apply, fnSub_apply]
  have hhalf : (0 : ℝ) < 2⁻¹ := by norm_num
  induction hxt : x t <;> induction hyt : y t
  · simp [erealSub, erealAdd, EReal.coe_mul_bot_of_pos hhalf]
  · rename_i s
    rcases hx t hxt with h | h | h
    · simp [hyt] at h
    · simp [hyt, EReal.coe_ne_top] at h
    · rw [hyt] at h
      have hs0 : s = 0 := EReal.coe_eq_zero.mp h
      subst hs0
      simp [erealSub, erealAdd]
  · simp [erealSub, erealAdd, EReal.coe_mul_top_of_pos hhalf]
  · rename_i r
    rcases hy t hyt with h | h | h
    · simp [hxt] at h
    · simp [hxt, EReal.coe_ne_top] at h
    · rw [hxt] at h
      have hr0 : r = 0 := EReal.coe_eq_zero.mp h
      subst hr0
      simp [erealSub, erealAdd]
  · rename_i r s
    have h1 : erealAdd (r : EReal) (s : EReal) = ((r + s : ℝ) : EReal) := erealAdd_coe_coe r s
    have h2 : max ((r - s : ℝ) : EReal) (-((r - s : ℝ) : EReal)) =
        ((max (r - s) (-(r - s)) : ℝ) : EReal) := by
      rw [← EReal.coe_neg, ← ereal_coe_max]
    rw [h1, erealSub_coe_coe, h2, erealAdd_coe_coe, ← ereal_coe_max]
    simp only [one_div, ← EReal.coe_mul]
    congr 1
    rcases le_total r s with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  · simp [erealSub, erealAdd, EReal.coe_ne_top, EReal.coe_ne_bot, EReal.coe_mul_top_of_pos hhalf]
  · simp [erealSub, erealAdd, EReal.coe_mul_top_of_pos hhalf]
  · simp [erealSub, erealAdd, ← EReal.coe_neg, EReal.coe_ne_top, EReal.coe_ne_bot,
      EReal.coe_mul_top_of_pos hhalf]
  · simp [erealSub, erealAdd, EReal.coe_mul_top_of_pos hhalf]

/-- Extended vector lattice meet identity `x ⊓ y = (1/2) (x + y - |x - y|)`, valid whenever
neither `(x t, y t)` nor `(y t, x t)` has the form `(⊤, r)` with nonzero real `r` (for example
whenever `x` and `y` never take `⊤`, or are real-valued). -/
theorem inf_eq_half_fnSub_fnAbs_fnSub {x y : X → EReal}
    (hx : ∀ t, x t = ⊤ → y t = ⊥ ∨ y t = ⊤ ∨ y t = 0)
    (hy : ∀ t, y t = ⊤ → x t = ⊥ ∨ x t = ⊤ ∨ x t = 0) :
    x ⊓ y = fnSMul (1 / 2) (fnSub (fnAdd x y) (fnAbs (fnSub x y))) := by
  ext t
  simp only [Pi.inf_apply, fnSMul_apply, fnSub_apply, fnAdd_apply, fnAbs_apply]
  have hhalf : (0 : ℝ) < 2⁻¹ := by norm_num
  induction hxt : x t <;> induction hyt : y t
  · simp [erealSub, erealAdd, EReal.coe_mul_bot_of_pos hhalf]
  · simp [erealSub, erealAdd, ← EReal.coe_neg, EReal.coe_ne_top, EReal.coe_ne_bot,
      EReal.coe_mul_bot_of_pos hhalf]
  · simp [erealSub, erealAdd, EReal.coe_mul_bot_of_pos hhalf]
  · simp [erealSub, erealAdd, EReal.coe_ne_top, EReal.coe_ne_bot, EReal.coe_mul_bot_of_pos hhalf]
  · rename_i r s
    have h1 : erealAdd (r : EReal) (s : EReal) = ((r + s : ℝ) : EReal) := erealAdd_coe_coe r s
    have h2 : max ((r - s : ℝ) : EReal) (-((r - s : ℝ) : EReal)) =
        ((max (r - s) (-(r - s)) : ℝ) : EReal) := by
      rw [← EReal.coe_neg, ← ereal_coe_max]
    rw [h1, erealSub_coe_coe, h2, erealSub_coe_coe, ← ereal_coe_min]
    simp only [one_div, ← EReal.coe_mul]
    congr 1
    rcases le_total r s with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  · rename_i r
    rcases hy t hyt with h | h | h
    · simp [hxt, EReal.coe_ne_bot] at h
    · simp [hxt, EReal.coe_ne_top] at h
    · rw [hxt] at h
      have hr0 : r = 0 := EReal.coe_eq_zero.mp h
      subst hr0
      simp [erealSub, erealAdd]
  · simp [erealSub, erealAdd, EReal.coe_mul_bot_of_pos hhalf]
  · rename_i s
    rcases hx t hxt with h | h | h
    · simp [hyt, EReal.coe_ne_bot] at h
    · simp [hyt, EReal.coe_ne_top] at h
    · rw [hyt] at h
      have hs0 : s = 0 := EReal.coe_eq_zero.mp h
      subst hs0
      simp [erealSub, erealAdd]
  · simp [erealSub, erealAdd, EReal.coe_mul_top_of_pos hhalf]

/-- Embedding of real-valued functions `X → ℝ` into extended-real-valued functions `X → EReal`. -/
def realToERealFn (f : X → ℝ) (t : X) : EReal :=
  (f t : EReal)

theorem realToERealFn_def (f : X → ℝ) : realToERealFn f = fun t ↦ (f t : EReal) := by rfl

@[simp, grind =] theorem realToERealFn_apply (f : X → ℝ) (t : X) :
    realToERealFn f t = (f t : EReal) := by rfl

theorem realToERealFn_injective : Function.Injective (realToERealFn (X := X)) := by
  intro f g h
  ext t
  exact EReal.coe_injective (congrFun h t)

@[simp] theorem realToERealFn_zero : realToERealFn (0 : X → ℝ) = 0 := by rfl

@[simp] theorem realToERealFn_add (f g : X → ℝ) :
    fnAdd (realToERealFn f) (realToERealFn g) = realToERealFn (f + g) := by
  ext t; simp [← EReal.coe_add]

@[simp] theorem realToERealFn_sub (f g : X → ℝ) :
    fnSub (realToERealFn f) (realToERealFn g) = realToERealFn (f - g) := by
  ext t; simp

@[simp] theorem realToERealFn_neg (f : X → ℝ) :
    -realToERealFn f = realToERealFn (-f) := by
  ext t; simp [← EReal.coe_neg]

@[simp] theorem realToERealFn_smul (c : ℝ) (f : X → ℝ) :
    fnSMul c (realToERealFn f) = realToERealFn (c • f) := by
  ext t; simp [← EReal.coe_mul]

@[simp] theorem realToERealFn_sup (f g : X → ℝ) :
    realToERealFn f ⊔ realToERealFn g = realToERealFn (f ⊔ g) := by
  ext t; exact (ereal_coe_max (f t) (g t)).symm

@[simp] theorem realToERealFn_inf (f g : X → ℝ) :
    realToERealFn f ⊓ realToERealFn g = realToERealFn (f ⊓ g) := by
  ext t; exact (ereal_coe_min (f t) (g t)).symm

@[simp] theorem realToERealFn_abs (f : X → ℝ) :
    fnAbs (realToERealFn f) = realToERealFn |f| := by
  ext t; simp [fnAbs, ← EReal.coe_neg, ← ereal_coe_max, abs_eq_max_neg]

@[simp] theorem realToERealFn_le_iff {f g : X → ℝ} :
    realToERealFn f ≤ realToERealFn g ↔ f ≤ g :=
  ⟨fun h t ↦ EReal.coe_le_coe_iff.mp (h t), fun h t ↦ EReal.coe_le_coe_iff.mpr (h t)⟩

@[simp] theorem ambigSet_realToERealFn (f g : X → ℝ) :
    ambigSet (realToERealFn f) (realToERealFn g) = ∅ := by
  ext t; simp [EReal.coe_ne_top, EReal.coe_ne_bot]

@[simp] theorem ambigFill_realToERealFn (f g : X → ℝ) (c : EReal) :
    ambigFill (realToERealFn f) (realToERealFn g) c = realToERealFn (f + g) := by
  ext t; simp

end FunctionOps

/-! ### Monotone pointwise convergence and extended vector lattices -/

/-- Pointwise increasing convergence `(u_n) ↗ x` in `X → EReal`. -/
@[expose] def TendstoInc {X : Type*} (u : ℕ → X → EReal) (x : X → EReal) : Prop :=
  Monotone u ∧ ∀ t : X, Tendsto (fun n ↦ u n t) atTop (𝓝 (x t))

theorem tendstoInc_def {X : Type*} (u : ℕ → X → EReal) (x : X → EReal) :
    TendstoInc u x = (Monotone u ∧ ∀ t : X, Tendsto (fun n ↦ u n t) atTop (𝓝 (x t))) := by rfl

@[simp, grind =] theorem tendstoInc_iff {X : Type*} {u : ℕ → X → EReal} {x : X → EReal} :
    TendstoInc u x ↔ Monotone u ∧ ∀ t : X, Tendsto (fun n ↦ u n t) atTop (𝓝 (x t)) := by rfl

/-- Pointwise decreasing convergence `(u_n) ↘ x` in `X → EReal`. -/
@[expose] def TendstoDec {X : Type*} (u : ℕ → X → EReal) (x : X → EReal) : Prop :=
  Antitone u ∧ ∀ t : X, Tendsto (fun n ↦ u n t) atTop (𝓝 (x t))

theorem tendstoDec_def {X : Type*} (u : ℕ → X → EReal) (x : X → EReal) :
    TendstoDec u x = (Antitone u ∧ ∀ t : X, Tendsto (fun n ↦ u n t) atTop (𝓝 (x t))) := by rfl

@[simp, grind =] theorem tendstoDec_iff {X : Type*} {u : ℕ → X → EReal} {x : X → EReal} :
    TendstoDec u x ↔ Antitone u ∧ ∀ t : X, Tendsto (fun n ↦ u n t) atTop (𝓝 (x t)) := by rfl

theorem tendstoInc_iff_iSup_eq {X : Type*} {u : ℕ → X → EReal} {x : X → EReal} :
    TendstoInc u x ↔ Monotone u ∧ (⨆ n, u n) = x := by
  constructor
  · rintro ⟨hmono, hlim⟩
    refine ⟨hmono, funext fun t ↦ ?_⟩
    rw [iSup_apply]
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hmono hmn t) (hlim t)
  · rintro ⟨hmono, rfl⟩
    refine ⟨hmono, fun t ↦ ?_⟩
    rw [iSup_apply]
    exact tendsto_atTop_iSup fun m n hmn ↦ hmono hmn t

theorem tendstoDec_iff_iInf_eq {X : Type*} {u : ℕ → X → EReal} {x : X → EReal} :
    TendstoDec u x ↔ Antitone u ∧ (⨅ n, u n) = x := by
  constructor
  · rintro ⟨hanti, hlim⟩
    refine ⟨hanti, funext fun t ↦ ?_⟩
    rw [iInf_apply]
    exact tendsto_nhds_unique (tendsto_atTop_iInf fun m n hmn ↦ hanti hmn t) (hlim t)
  · rintro ⟨hanti, rfl⟩
    refine ⟨hanti, fun t ↦ ?_⟩
    rw [iInf_apply]
    exact tendsto_atTop_iInf fun m n hmn ↦ hanti hmn t

theorem TendstoInc.le_limit {X : Type*} {u : ℕ → X → EReal} {x : X → EReal}
    (hu : TendstoInc u x) (n : ℕ) : u n ≤ x := by
  obtain ⟨_, rfl⟩ := tendstoInc_iff_iSup_eq.mp hu
  exact le_iSup u n

theorem TendstoDec.limit_le {X : Type*} {u : ℕ → X → EReal} {x : X → EReal}
    (hu : TendstoDec u x) (n : ℕ) : x ≤ u n := by
  obtain ⟨_, rfl⟩ := tendstoDec_iff_iInf_eq.mp hu
  exact iInf_le u n

theorem tendstoInc_const {X : Type*} (x : X → EReal) : TendstoInc (fun _ ↦ x) x :=
  ⟨monotone_const, fun _ ↦ tendsto_const_nhds⟩

theorem tendstoDec_const {X : Type*} (x : X → EReal) : TendstoDec (fun _ ↦ x) x :=
  ⟨antitone_const, fun _ ↦ tendsto_const_nhds⟩

theorem TendstoDec.neg {X : Type*} {u : ℕ → X → EReal} {x : X → EReal}
    (hu : TendstoDec u x) : TendstoInc (fun n ↦ -u n) (-x) :=
  ⟨fun _ _ hmn t ↦ EReal.neg_le_neg_iff.mpr (hu.1 hmn t),
    fun t ↦ (continuous_neg.tendsto (x t)).comp (hu.2 t)⟩

theorem TendstoInc.neg {X : Type*} {u : ℕ → X → EReal} {x : X → EReal}
    (hu : TendstoInc u x) : TendstoDec (fun n ↦ -u n) (-x) :=
  ⟨fun _ _ hmn t ↦ EReal.neg_le_neg_iff.mpr (hu.1 hmn t),
    fun t ↦ (continuous_neg.tendsto (x t)).comp (hu.2 t)⟩

theorem TendstoInc.sup {X : Type*} {u v : ℕ → X → EReal} {x y : X → EReal}
    (hu : TendstoInc u x) (hv : TendstoInc v y) :
    TendstoInc (fun n ↦ u n ⊔ v n) (x ⊔ y) :=
  ⟨hu.1.sup hv.1, fun t ↦ (hu.2 t).max (hv.2 t)⟩

theorem TendstoInc.inf {X : Type*} {u v : ℕ → X → EReal} {x y : X → EReal}
    (hu : TendstoInc u x) (hv : TendstoInc v y) :
    TendstoInc (fun n ↦ u n ⊓ v n) (x ⊓ y) :=
  ⟨hu.1.inf hv.1, fun t ↦ (hu.2 t).min (hv.2 t)⟩

theorem TendstoDec.sup {X : Type*} {u v : ℕ → X → EReal} {x y : X → EReal}
    (hu : TendstoDec u x) (hv : TendstoDec v y) :
    TendstoDec (fun n ↦ u n ⊔ v n) (x ⊔ y) :=
  ⟨hu.1.sup hv.1, fun t ↦ (hu.2 t).max (hv.2 t)⟩

theorem TendstoDec.inf {X : Type*} {u v : ℕ → X → EReal} {x y : X → EReal}
    (hu : TendstoDec u x) (hv : TendstoDec v y) :
    TendstoDec (fun n ↦ u n ⊓ v n) (x ⊓ y) :=
  ⟨hu.1.inf hv.1, fun t ↦ (hu.2 t).min (hv.2 t)⟩

theorem TendstoInc.fnSMul_of_nonneg {X : Type*} {c : ℝ} (hc : 0 ≤ c)
    {u : ℕ → X → EReal} {x : X → EReal} (hu : TendstoInc u x) :
    TendstoInc (fun n ↦ fnSMul c (u n)) (fnSMul c x) := by
  rcases hc.eq_or_lt with rfl | hpos
  · simpa using tendstoInc_const (0 : X → EReal)
  · refine tendstoInc_iff_iSup_eq.mpr
      ⟨fun m n hmn ↦ fnSMul_mono_of_nonneg hc (hu.1 hmn), funext fun t ↦ ?_⟩
    obtain ⟨_, rfl⟩ := tendstoInc_iff_iSup_eq.mp hu
    simp only [iSup_apply, fnSMul_apply]
    refine le_antisymm
      (iSup_le fun n ↦ mul_le_mul_of_nonneg_left (le_iSup (fun k ↦ u k t) n) (by positivity)) ?_
    have hinv : (0 : ℝ) < c⁻¹ := inv_pos.mpr hpos
    suffices (⨆ k, u k t) ≤ ((c⁻¹ : ℝ) : EReal) * ⨆ n, (c : EReal) * u n t by
      have hmul := mul_le_mul_of_nonneg_left this (EReal.coe_nonneg.mpr hc)
      rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hpos.ne', EReal.coe_one, one_mul]
        at hmul
    refine iSup_le fun k ↦ ?_
    have hk := mul_le_mul_of_nonneg_left (le_iSup (fun n ↦ (c : EReal) * u n t) k)
      (EReal.coe_nonneg.mpr hinv.le)
    rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hpos.ne', EReal.coe_one, one_mul] at hk

/-- On sequences bounded away from `⊥`, `TendstoInc` is preserved by `fnAdd`. -/
theorem TendstoInc.fnAdd_of_ne_bot {X : Type*} {u v : ℕ → X → EReal} {x y : X → EReal}
    (hu : TendstoInc u x) (hv : TendstoInc v y)
    (hub : ∀ t, u 0 t ≠ ⊥) (hvb : ∀ t, v 0 t ≠ ⊥) :
    TendstoInc (fun n ↦ fnAdd (u n) (v n)) (fnAdd x y) := by
  have hun : ∀ n t, u n t ≠ ⊥ := fun n t h ↦
    hub t (le_bot_iff.mp (h ▸ hu.1 (Nat.zero_le n) t))
  have hvn : ∀ n t, v n t ≠ ⊥ := fun n t h ↦
    hvb t (le_bot_iff.mp (h ▸ hv.1 (Nat.zero_le n) t))
  have hxb : ∀ t, x t ≠ ⊥ := fun t h ↦
    hub t (le_bot_iff.mp (h ▸ hu.le_limit 0 t))
  have hyb : ∀ t, y t ≠ ⊥ := fun t h ↦
    hvb t (le_bot_iff.mp (h ▸ hv.le_limit 0 t))
  refine ⟨fun m n hmn ↦ fnAdd_mono (hu.1 hmn) (hv.1 hmn), fun t ↦ ?_⟩
  simp_rw [fnAdd_apply, erealAdd_eq_add_of_ne_bot (hun _ t) (hvn _ t),
    erealAdd_eq_add_of_ne_bot (hxb t) (hyb t)]
  exact tendsto_ereal_add (hu.2 t) (hv.2 t) (.inr (hyb t)) (.inl (hxb t))

/-- An *extended vector lattice* of functions `T₀ ⊆ (X → EReal)`, closed under `⊔`, `⊓`, real
scalar multiplication, and constant fillings `ambigFill` of the `∞ - ∞` ambiguity set `P_{x+y}`. -/
structure IsExtendedVectorLattice {X : Type*} (T₀ : Set (X → EReal)) : Prop where
  /-- The zero function belongs to `T₀`. -/
  zero_mem : (0 : X → EReal) ∈ T₀
  /-- `T₀` is closed under pointwise join `⊔`. -/
  sup_mem : ∀ ⦃x y⦄, x ∈ T₀ → y ∈ T₀ → x ⊔ y ∈ T₀
  /-- `T₀` is closed under pointwise meet `⊓`. -/
  inf_mem : ∀ ⦃x y⦄, x ∈ T₀ → y ∈ T₀ → x ⊓ y ∈ T₀
  /-- `T₀` is closed under real scalar multiplication. -/
  smul_mem : ∀ (c : ℝ) ⦃x⦄, x ∈ T₀ → fnSMul c x ∈ T₀
  /-- `T₀` contains every constant replacement on `ambigSet x y`. -/
  ambigFill_mem : ∀ ⦃x y⦄, x ∈ T₀ → y ∈ T₀ → ∀ c : EReal, ambigFill x y c ∈ T₀

namespace IsExtendedVectorLattice

variable {X : Type*} {T₀ : Set (X → EReal)}

theorem add_mem (hT₀ : IsExtendedVectorLattice T₀) {x y : X → EReal}
    (hx : x ∈ T₀) (hy : y ∈ T₀) : fnAdd x y ∈ T₀ := by
  rw [fnAdd_eq_ambigFill_zero]
  exact hT₀.ambigFill_mem hx hy 0

theorem neg_mem (hT₀ : IsExtendedVectorLattice T₀) {x : X → EReal} (hx : x ∈ T₀) :
    -x ∈ T₀ := by
  rw [← neg_one_fnSMul]
  exact hT₀.smul_mem (-1) hx

theorem sub_mem (hT₀ : IsExtendedVectorLattice T₀) {x y : X → EReal}
    (hx : x ∈ T₀) (hy : y ∈ T₀) : fnSub x y ∈ T₀ :=
  hT₀.add_mem hx (hT₀.neg_mem hy)

theorem abs_mem (hT₀ : IsExtendedVectorLattice T₀) {x : X → EReal} (hx : x ∈ T₀) :
    fnAbs x ∈ T₀ :=
  hT₀.sup_mem hx (hT₀.neg_mem hx)

theorem finPart_mem (hT₀ : IsExtendedVectorLattice T₀) {x : X → EReal} (hx : x ∈ T₀) :
    finPart x ∈ T₀ :=
  hT₀.sub_mem (hT₀.smul_mem 2 hx) hx

theorem linComb_mem (hT₀ : IsExtendedVectorLattice T₀) (α β : ℝ) {x y : X → EReal}
    (hx : x ∈ T₀) (hy : y ∈ T₀) :
    fnAdd (fnSMul α x) (fnSMul β y) ∈ T₀ :=
  hT₀.add_mem (hT₀.smul_mem α hx) (hT₀.smul_mem β hy)

theorem finsetSup'_mem {ι : Type*} (hT₀ : IsExtendedVectorLattice T₀)
    {s : Finset ι} (hs : s.Nonempty) {f : ι → X → EReal} (hf : ∀ i ∈ s, f i ∈ T₀) :
    s.sup' hs f ∈ T₀ := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp [hf a (Finset.mem_singleton_self a)]
  | cons a t hat hne ih =>
    rw [Finset.sup'_cons hne]
    exact hT₀.sup_mem (hf a (Finset.mem_cons_self a t))
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

theorem finsetInf'_mem {ι : Type*} (hT₀ : IsExtendedVectorLattice T₀)
    {s : Finset ι} (hs : s.Nonempty) {f : ι → X → EReal} (hf : ∀ i ∈ s, f i ∈ T₀) :
    s.inf' hs f ∈ T₀ := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp [hf a (Finset.mem_singleton_self a)]
  | cons a t hat hne ih =>
    rw [Finset.inf'_cons hne]
    exact hT₀.inf_mem (hf a (Finset.mem_cons_self a t))
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

end IsExtendedVectorLattice

/-- Any real vector sublattice `S ⊆ (X → ℝ)` embeds via `realToERealFn` as an extended vector
lattice in `X → EReal`. -/
theorem isExtendedVectorLattice_image_realToERealFn {X : Type*} {S : Set (X → ℝ)}
    (h0 : (0 : X → ℝ) ∈ S)
    (hadd : ∀ ⦃f g⦄, f ∈ S → g ∈ S → f + g ∈ S)
    (hsmul : ∀ (c : ℝ) ⦃f⦄, f ∈ S → c • f ∈ S)
    (hsup : ∀ ⦃f g⦄, f ∈ S → g ∈ S → f ⊔ g ∈ S)
    (hinf : ∀ ⦃f g⦄, f ∈ S → g ∈ S → f ⊓ g ∈ S) :
    IsExtendedVectorLattice (realToERealFn '' S) where
  zero_mem := ⟨0, h0, realToERealFn_zero⟩
  sup_mem := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f ⊔ g, hsup hf hg, (realToERealFn_sup f g).symm⟩
  inf_mem := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f ⊓ g, hinf hf hg, (realToERealFn_inf f g).symm⟩
  smul_mem := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨c • f, hsmul c hf, (realToERealFn_smul c f).symm⟩
  ambigFill_mem := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ c
    exact ⟨f + g, hadd hf hg, (ambigFill_realToERealFn f g c).symm⟩

/-- Counterexample on the extended vector lattice `univ : Set (ℝ → EReal)` showing that
Equations `(3.2)` and `(3.3)` fail at `(⊥, 1)` and `(⊤, 1)` under `∞ - ∞ = 0`:
`(⊥ ⊔ 1) = 1 ≠ 0 = (1/2)((⊥ + 1) + |⊥ - 1|)` and
`(⊤ ⊓ 1) = 1 ≠ 0 = (1/2)((⊤ + 1) - |⊤ - 1|)`. -/
theorem exists_counterexample_rem_absolute_val :
    IsExtendedVectorLattice (univ : Set (ℝ → EReal)) ∧
      (∃ x y : ℝ → EReal,
        x ⊔ y ≠ fnSMul (1 / 2) (fnAdd (fnAdd x y) (fnAbs (fnSub x y)))) ∧
      (∃ x y : ℝ → EReal,
        x ⊓ y ≠ fnSMul (1 / 2) (fnSub (fnAdd x y) (fnAbs (fnSub x y)))) := by
  have h1t : (1 : EReal) ≠ ⊤ := by decide
  have h1b : (1 : EReal) ≠ ⊥ := by decide
  have hm1t : (-1 : EReal) ≠ ⊤ := by decide
  have hm1b : (-1 : EReal) ≠ ⊥ := by decide
  refine ⟨⟨trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial,
    fun _ _ _ _ _ ↦ trivial⟩,
    ⟨fun _ ↦ ⊥, fun _ ↦ 1, fun h ↦ ?_⟩,
    ⟨fun _ ↦ ⊤, fun _ ↦ 1, fun h ↦ ?_⟩⟩
  · have h0 := congrFun h 0
    simp [fnSMul, fnAdd, fnAbs, fnSub, erealSub, erealAdd, h1t, h1b, hm1t, hm1b] at h0
  · have h0 := congrFun h 0
    simp [fnSMul, fnAdd, fnAbs, fnSub, erealSub, erealAdd, h1t, h1b, hm1t, hm1b] at h0

end Papers.arxiv_2211_14964
