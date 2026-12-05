module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Siddhartha Jain, "Communication
   Complexity of Collision", arXiv:2208.00029, https://arxiv.org/abs/2208.00029. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Communication Complexity of Collision

Core definitions for Mika Göös and Siddhartha Jain, *Communication Complexity of Collision*
(`arXiv:2208.00029`, `collision.tex`).

## Main definitions

* `Papers.arxiv_2208_00029.IsOneToOne`, `Papers.arxiv_2208_00029.IsTwoToOne`:
  1-to-1 and 2-to-1 input predicates for the Collision problem (`collision.tex:149-153`).
* `Papers.arxiv_2208_00029.colFn`, `Papers.arxiv_2208_00029.biColFn`,
  `Papers.arxiv_2208_00029.biColRel`: the Collision promise problem `Col_N` and its bipartite
  communication version `BiCol_N` (`collision.tex:149-161`).
* `Papers.arxiv_2208_00029.phpRel`, `Papers.arxiv_2208_00029.biPHPRel`: the pigeonhole
  search problem `PHP^M_N` and its bipartite version `BiPHP^M_N` (`collision.tex:178-183`).
* `Papers.arxiv_2208_00029.RectangularReduces`: rectangular reduction `f ≤ g`
  (`collision.tex:209-211`).
* `Papers.arxiv_2208_00029.IsRegular`: regular bipartite Boolean functions
  (`collision.tex:217-219`).
* `Papers.arxiv_2208_00029.ver`, `Papers.arxiv_2208_00029.verBits`: the versatile gadget
  `Ver : ℤ/4ℤ × ℤ/4ℤ → {0, 1}` (`collision.tex:222-224`).
* `Papers.arxiv_2208_00029.colCompose`, `Papers.arxiv_2208_00029.colBoolFn`:
  composed problem `Col_N ∘ g` (`collision.tex:196-199, 264, 273-289`).
* `Papers.arxiv_2208_00029.IsPartialApprox`, `Papers.arxiv_2208_00029.partialApproxDegree`:
  bounded approximate degree `deg_ε(f)` for partial Boolean functions (`collision.tex:269`).
* `Papers.arxiv_2208_00029.QuantumProtocol`: two-party quantum communication protocols with
  arbitrary prior entanglement on finite-dimensional complex Hilbert spaces.
-/

public section

namespace Papers.arxiv_2208_00029

open Cslib Cslib.Communication Finset
open scoped NNReal ComplexOrder

/-! ### Collision and bipartite collision -/

/-- A list `z : ι → κ` is *1-to-1* when every value appearing in `z` appears exactly once
(`collision.tex:151`). -/
@[expose] def IsOneToOne {ι κ : Type*} [Fintype ι] [DecidableEq κ] (z : ι → κ) : Prop :=
  ∀ i : ι, (Finset.univ.filter fun j => z j = z i).card = 1

/-- A list `z : ι → κ` is *2-to-1* when every value appearing in `z` appears exactly twice
(`collision.tex:152`). -/
@[expose] def IsTwoToOne {ι κ : Type*} [Fintype ι] [DecidableEq κ] (z : ι → κ) : Prop :=
  ∀ i : ι, (Finset.univ.filter fun j => z j = z i).card = 2

instance instDecidableIsOneToOne {ι κ : Type*} [Fintype ι] [DecidableEq κ] (z : ι → κ) :
    Decidable (IsOneToOne z) :=
  inferInstanceAs (Decidable (∀ i : ι, (Finset.univ.filter fun j => z j = z i).card = 1))

instance instDecidableIsTwoToOne {ι κ : Type*} [Fintype ι] [DecidableEq κ] (z : ι → κ) :
    Decidable (IsTwoToOne z) :=
  inferInstanceAs (Decidable (∀ i : ι, (Finset.univ.filter fun j => z j = z i).card = 2))

/-- A list `z` is 1-to-1 if and only if it is injective. -/
theorem isOneToOne_iff_injective {ι κ : Type*} [Fintype ι] [DecidableEq κ] {z : ι → κ} :
    IsOneToOne z ↔ Function.Injective z := by
  constructor
  · intro h i j hij
    have hcard := h j
    rw [Finset.card_eq_one] at hcard
    obtain ⟨k, hk⟩ := hcard
    have hi : i ∈ ({k} : Finset ι) := hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩
    have hj : j ∈ ({k} : Finset ι) := hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
    rw [Finset.mem_singleton] at hi hj
    exact hi.trans hj.symm
  · intro hinj i
    have hfilt : (Finset.univ.filter fun j => z j = z i) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hinj h, fun h => h ▸ rfl⟩
    rw [hfilt, Finset.card_singleton]

/-- On a nonempty domain, no list is simultaneously 1-to-1 and 2-to-1. -/
theorem not_isTwoToOne_of_isOneToOne {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq κ]
    {z : ι → κ} (h1 : IsOneToOne z) : ¬IsTwoToOne z := by
  intro h2
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := (h1 i).symm.trans (h2 i)
  omega

/-- Preimage fibers of a 1-to-1 list all have cardinality at most `1`, and exactly `1` when
`|ι| = |κ|`. -/
theorem card_fiber_eq_one_of_isOneToOne {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {z : ι → κ} (hcard : Fintype.card ι = Fintype.card κ) (h1 : IsOneToOne z) (v : κ) :
    (Finset.univ.filter fun i => z i = v).card = 1 := by
  have hbij : Function.Bijective z :=
    (Fintype.bijective_iff_injective_and_card z).mpr ⟨isOneToOne_iff_injective.mp h1, hcard⟩
  obtain ⟨i, rfl⟩ := hbij.2 v
  exact h1 i

/-- The partial Collision function `Col`: `some false` (`0`) on 1-to-1 inputs, `some true` (`1`)
on 2-to-1 inputs, and `none` (`*`) off the promise (`collision.tex:149-153`). -/
@[expose] def colFn {ι κ : Type*} [Fintype ι] [DecidableEq κ] (z : ι → κ) : Option Bool :=
  if IsOneToOne z then some false else if IsTwoToOne z then some true else none

/-- Characterization of `colFn z = some false` on a nonempty domain. -/
theorem colFn_eq_some_false_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ] {z : ι → κ} :
    colFn z = some false ↔ IsOneToOne z := by
  unfold colFn
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

/-- Characterization of `colFn z = some true` on a nonempty domain. -/
theorem colFn_eq_some_true_iff {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq κ]
    {z : ι → κ} :
    colFn z = some true ↔ IsTwoToOne z := by
  unfold colFn
  split_ifs with h1 h2
  · exact ⟨fun h => (by cases h), fun h => absurd h (not_isTwoToOne_of_isOneToOne h1)⟩
  · simp [h2]
  · simp [h2]

/-- Fiber-cardinality characterization of `IsOneToOne`. -/
theorem isOneToOne_iff_card_fiber {ι κ : Type*} [Fintype ι] [DecidableEq κ] {z : ι → κ} :
    IsOneToOne z ↔ ∀ i : ι, (Finset.univ.filter fun j => z j = z i).card = 1 :=
  Iff.rfl

/-- Fiber-cardinality characterization of `IsTwoToOne`. -/
theorem isTwoToOne_iff_card_fiber {ι κ : Type*} [Fintype ι] [DecidableEq κ] {z : ι → κ} :
    IsTwoToOne z ↔ ∀ i : ι, (Finset.univ.filter fun j => z j = z i).card = 2 :=
  Iff.rfl

/-- `colFn` takes value `none` exactly when the input is neither 1-to-1 nor 2-to-1. -/
theorem colFn_eq_none_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ] {z : ι → κ} :
    colFn z = none ↔ ¬IsOneToOne z ∧ ¬IsTwoToOne z := by
  unfold colFn
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

/-- Two lists with equivalent 1-to-1 and 2-to-1 predicates have identical `colFn` values. -/
theorem colFn_eq_of_iff {ι₁ κ₁ ι₂ κ₂ : Type*} [Fintype ι₁] [DecidableEq κ₁]
    [Fintype ι₂] [DecidableEq κ₂] {z₁ : ι₁ → κ₁} {z₂ : ι₂ → κ₂}
    (h1 : IsOneToOne z₁ ↔ IsOneToOne z₂) (h2 : IsTwoToOne z₁ ↔ IsTwoToOne z₂) :
    colFn z₁ = colFn z₂ := by
  unfold colFn
  by_cases hc1 : IsOneToOne z₁
  · simp only [eq_true hc1, eq_true (h1.mp hc1), ↓reduceIte]
  · simp only [eq_false hc1, eq_false (mt h1.mpr hc1), ↓reduceIte]
    by_cases hc2 : IsTwoToOne z₁
    · simp only [eq_true hc2, eq_true (h2.mp hc2), ↓reduceIte]
    · simp only [eq_false hc2, eq_false (mt h2.mpr hc2), ↓reduceIte]

/-- The relation induced by an `Option Bool`-valued partial function: on inputs where
`f x y = some v` the output must equal `v`, and on `*` (`none`) inputs any Boolean output is
valid. -/
@[expose] def partialRel {X Y : Type*} (f : X → Y → Option Bool) : X → Y → Bool → Prop :=
  fun x y b => ∀ v, f x y = some v → b = v

/-- Pointwise characterization of `partialRel f`. -/
theorem partialRel_iff {X Y : Type*} {f : X → Y → Option Bool} {x : X} {y : Y} {b : Bool} :
    partialRel f x y b ↔ ∀ v, f x y = some v → b = v :=
  Iff.rfl

/-- Off the promise (`f x y = none`), every Boolean output satisfies `partialRel f`. -/
theorem partialRel_of_eq_none {X Y : Type*} {f : X → Y → Option Bool} {x : X} {y : Y}
    (h : f x y = none) (b : Bool) : partialRel f x y b := by
  intro v hv; rw [h] at hv; cases hv

/-- On a promise input `f x y = some b₀`, `partialRel f` holds iff the output equals `b₀`. -/
theorem partialRel_of_eq_some_iff {X Y : Type*} {f : X → Y → Option Bool} {x : X} {y : Y}
    {b₀ : Bool} (h : f x y = some b₀) (b : Bool) : partialRel f x y b ↔ b = b₀ := by
  constructor
  · intro hp; exact hp b₀ h
  · rintro rfl v hv; rw [h] at hv; cases hv; rfl

/-- Concatenation of Alice's and Bob's lists of `m`-bit half-numbers into `2m`-bit numbers
(`collision.tex:161`). -/
@[expose] def concatHalf {ι : Type*} {m : ℕ} (x y : ι → BitString m) : ι → BitString (m + m) :=
  fun i => Fin.append (x i) (y i)

/-- Entrywise evaluation of `concatHalf`. -/
theorem concatHalf_apply {ι : Type*} {m : ℕ} (x y : ι → BitString m) (i : ι) :
    concatHalf x y i = Fin.append (x i) (y i) :=
  rfl

/-- Two concatenated half-numbers are equal iff both halves agree. -/
theorem concatHalf_eq_iff {ι : Type*} {m : ℕ} (x y : ι → BitString m) (i j : ι) :
    concatHalf x y i = concatHalf x y j ↔ x i = x j ∧ y i = y j := by
  constructor
  · intro h
    have hf := congrArg BitString.fstBits h
    have hs := congrArg BitString.sndBits h
    simp only [concatHalf, BitString.fstBits_append, BitString.sndBits_append] at hf hs
    exact ⟨hf, hs⟩
  · rintro ⟨hx, hy⟩
    simp [concatHalf, hx, hy]

/-- The bipartite Collision problem `BiCol_N` for `N = 2 ^ (2 * m)` (`n = 2 * m` even): Alice and
Bob each hold `N` half-numbers of `m` bits, and `BiCol_N(x, y) = Col_N(x · y)`
(`collision.tex:157-161`). -/
@[expose] def biColFn (m : ℕ) (x y : Fin (2 ^ (2 * m)) → BitString m) : Option Bool :=
  colFn (concatHalf x y)

/-- Evaluation of `biColFn` via `colFn` on concatenated half-numbers. -/
theorem biColFn_apply (m : ℕ) (x y : Fin (2 ^ (2 * m)) → BitString m) :
    biColFn m x y = colFn (concatHalf x y) :=
  rfl

/-- The promise relation corresponding to `BiCol_N` (`N = 2 ^ (2 * m)`), compatible with
`Cslib.Communication.Protocol` and `Cslib.Communication.PublicCoin`. -/
@[expose] def biColRel (m : ℕ) :
    (Fin (2 ^ (2 * m)) → BitString m) → (Fin (2 ^ (2 * m)) → BitString m) → Bool → Prop :=
  partialRel (biColFn m)

/-- Pointwise characterization of `biColRel m`. -/
theorem biColRel_iff (m : ℕ) (x y : Fin (2 ^ (2 * m)) → BitString m) (b : Bool) :
    biColRel m x y b ↔ partialRel (biColFn m) x y b :=
  Iff.rfl

/-- Off the `BiCol` promise (`biColFn m x y = none`), every Boolean output is valid. -/
theorem biColRel_of_eq_none {m : ℕ} {x y : Fin (2 ^ (2 * m)) → BitString m}
    (h : biColFn m x y = none) (b : Bool) : biColRel m x y b :=
  partialRel_of_eq_none h b

/-- On a `BiCol` promise input `biColFn m x y = some b₀`, `biColRel` holds iff the output is
`b₀`. -/
theorem biColRel_of_eq_some_iff {m : ℕ} {x y : Fin (2 ^ (2 * m)) → BitString m} {b₀ : Bool}
    (h : biColFn m x y = some b₀) (b : Bool) : biColRel m x y b ↔ b = b₀ :=
  partialRel_of_eq_some_iff h b

/-! ### Pigeonhole and bipartite pigeonhole search problems -/

/-- The total pigeonhole search problem `PHP^M_N`: find distinct indices `i ≠ j` with `z i = z j`
(`collision.tex:178`). -/
@[expose] def phpRel {ι κ : Type*} (z : ι → κ) (p : ι × ι) : Prop :=
  p.1 ≠ p.2 ∧ z p.1 = z p.2

/-- Characterization of `phpRel z`. -/
theorem phpRel_iff {ι κ : Type*} {z : ι → κ} {p : ι × ι} :
    phpRel z p ↔ p.1 ≠ p.2 ∧ z p.1 = z p.2 :=
  Iff.rfl

/-- The bipartite pigeonhole search problem `BiPHP^M_N` for `N = 2 ^ (2 * m)`: Alice and Bob each
hold `M` half-numbers of `m` bits, and must output distinct indices `i ≠ j` such that
`x i · y i = x j · y j` (`collision.tex:178-183`). -/
@[expose] def biPHPRel (M m : ℕ) (x y : Fin M → BitString m) (p : Fin M × Fin M) : Prop :=
  phpRel (concatHalf x y) p

/-- Characterization of `biPHPRel M m`. -/
theorem biPHPRel_iff {M m : ℕ} {x y : Fin M → BitString m} {p : Fin M × Fin M} :
    biPHPRel M m x y p ↔ p.1 ≠ p.2 ∧ concatHalf x y p.1 = concatHalf x y p.2 :=
  Iff.rfl

/-- Whenever `M > 2 ^ (2 * m)`, every input to `BiPHP^M_N` has at least one collision. -/
theorem biPHPRel_total {M m : ℕ} (hM : 2 ^ (2 * m) < M) (x y : Fin M → BitString m) :
    ∃ p : Fin M × Fin M, biPHPRel M m x y p := by
  have hlt : Fintype.card (BitString (m + m)) < Fintype.card (Fin M) := by
    rw [BitString.card, Fintype.card_fin, ← two_mul]
    exact hM
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (concatHalf x y) hlt
  exact ⟨(i, j), hij_ne, hij_eq⟩

/-! ### Rectangular reductions, regular functions, and the `Ver` gadget -/

/-- Rectangular reduction `f ≤ g` between bipartite (total or partial) functions: there exist local
maps `a : X → X'` and `b : Y → Y'` such that `f x y = g (a x) (b y)` for all `x, y`
(`collision.tex:209-211`). -/
@[expose] def RectangularReduces {X Y X' Y' Z : Type*} (f : X → Y → Z) (g : X' → Y' → Z) : Prop :=
  ∃ (a : X → X') (b : Y → Y'), ∀ x y, f x y = g (a x) (b y)

/-- Rectangular reduction transfers deterministic communication upper bounds. -/
theorem protocol_ecomplexity_le_of_rectangularReduces {X Y X' Y' : Type*}
    {f : X → Y → Option Bool} {g : X' → Y' → Option Bool} (hred : RectangularReduces f g) :
    Protocol.ecomplexity (partialRel f) Set.univ Set.univ ≤
      Protocol.ecomplexity (partialRel g) Set.univ Set.univ := by
  obtain ⟨a, b, hab⟩ := hred
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
  have hcomap : (p.comap a b).Solves (partialRel f) Set.univ Set.univ := by
    intro x _ y _ v hv
    rw [Protocol.run_comap]
    exact hp (a x) trivial (b y) trivial v (hab x y ▸ hv)
  exact (Protocol.ecomplexity_le_depth hcomap).trans_eq (by rw [Protocol.depth_comap])

/-- Rectangular reduction transfers public-coin randomized communication upper bounds. -/
theorem publicCoin_ecomplexity_le_of_rectangularReduces {X Y X' Y' : Type*} {ε : ℝ}
    {f : X → Y → Option Bool} {g : X' → Y' → Option Bool} (hred : RectangularReduces f g) :
    PublicCoin.ecomplexity ε (partialRel f) Set.univ Set.univ ≤
      PublicCoin.ecomplexity ε (partialRel g) Set.univ Set.univ := by
  obtain ⟨a, b, hab⟩ := hred
  refine PublicCoin.le_ecomplexity_iff.mpr fun μ hμ => ?_
  let ν : PublicCoin X Y Bool := μ.map (Protocol.comap a b)
  have hdepth : ν.depth ≤ μ.depth := by
    rw [PublicCoin.depth_le_iff]
    intro q hq
    rw [PMF.mem_support_map_iff] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    simpa only [Protocol.depth_comap] using PublicCoin.depth_le_depth hp
  have hsolves : ν.Solves ε (partialRel f) Set.univ Set.univ := by
    intro x _ y _
    have herr : ν.errorProb (partialRel f) x y = μ.errorProb (partialRel g) (a x) (b y) := by
      simp only [ν, PublicCoin.errorProb, Probability.PMF.errorProb, PMF.toOuterMeasure_map_apply]
      congr 2
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred, Protocol.run_comap, partialRel, hab x y]
    rw [herr]
    exact hμ (a x) trivial (b y) trivial
  exact (PublicCoin.ecomplexity_le_depth hsolves).trans hdepth

/-- A bipartite Boolean function `f : α → β → Bool` is *regular* if both fibers `f⁻¹(false)` and
`f⁻¹(true)` are nonempty and there is a subgroup `S ≤ Perm α × Perm β` acting on `α × β` by
`(s.1, s.2) · (x, y) = (s.1 x, s.2 y)` that preserves `f` and acts simply transitively (regularly)
on each fiber `f⁻¹(b)` (`collision.tex:217-219`, with the intended regular-action equation
`s · (x₁, y₁) = (x₂, y₂)`). -/
@[expose] def IsRegular {α β : Type*} (f : α → β → Bool) : Prop :=
  (∀ b : Bool, ∃ x y, f x y = b) ∧
  ∃ S : Subgroup (Equiv.Perm α × Equiv.Perm β),
    (∀ s ∈ S, ∀ x y, f (s.1 x) (s.2 y) = f x y) ∧
    (∀ b : Bool, ∀ x₁ y₁ x₂ y₂, f x₁ y₁ = b → f x₂ y₂ = b →
      ∃! s : S, s.1.1 x₁ = x₂ ∧ s.1.2 y₁ = y₂)

/-- The versatile gadget `Ver : ℤ/4ℤ × ℤ/4ℤ → {0, 1}`, defined by `Ver(x, y) = 1` iff
`x + y (mod 4) ∈ {2, 3}` (`collision.tex:222-224`). -/
@[expose] def ver (x y : ZMod 4) : Bool :=
  decide ((x + y).val = 2 ∨ (x + y).val = 3)

/-- Explicit formula for `ver x y`. -/
theorem ver_eq_decide (x y : ZMod 4) : ver x y = decide ((x + y).val = 2 ∨ (x + y).val = 3) :=
  rfl

/-- Equivalence between `BitString 2` and `ZMod 4` via `BitString.equivFin 2`. -/
@[expose] def bitString2EquivZMod4 : BitString 2 ≃ ZMod 4 :=
  BitString.equivFin 2

/-- The versatile gadget `Ver` expressed on 2-bit strings `{0, 1}² × {0, 1}² → {0, 1}`. -/
@[expose] def verBits (x y : BitString 2) : Bool :=
  ver (bitString2EquivZMod4 x) (bitString2EquivZMod4 y)

/-- Evaluation of `verBits` via `ver` and `bitString2EquivZMod4`. -/
theorem verBits_apply (x y : BitString 2) :
    verBits x y = ver (bitString2EquivZMod4 x) (bitString2EquivZMod4 y) :=
  rfl

/-! ### Composed collision `Col_N ∘ g` -/

/-- Apply a gadget `g : α → α → Bool` coordinatewise to Alice's and Bob's `N × n` arrays to produce
`N` strings of `n` bits (`collision.tex:283-289`). -/
@[expose] def gadgetVec {α : Type*} (g : α → α → Bool) {N n : ℕ}
    (a b : Fin N → Fin n → α) : Fin N → BitString n :=
  fun j i => g (a j i) (b j i)

/-- Coordinatewise evaluation of `gadgetVec`. -/
theorem gadgetVec_apply {α : Type*} (g : α → α → Bool) {N n : ℕ}
    (a b : Fin N → Fin n → α) (j : Fin N) (i : Fin n) :
    gadgetVec g a b j i = g (a j i) (b j i) :=
  rfl

/-- The composed Collision problem `Col_N ∘ g` for `N = 2 ^ n`
(`collision.tex:196-199, 275-278`). -/
@[expose] def colCompose {α : Type*} (g : α → α → Bool) (n : ℕ)
    (a b : Fin (2 ^ n) → Fin n → α) : Option Bool :=
  colFn (gadgetVec g a b)

/-- Evaluation of `colCompose` via `colFn` and `gadgetVec`. -/
theorem colCompose_apply {α : Type*} (g : α → α → Bool) (n : ℕ)
    (a b : Fin (2 ^ n) → Fin n → α) : colCompose g n a b = colFn (gadgetVec g a b) :=
  rfl

/-- `Col_N` viewed as a partial Boolean function on `2 ^ n * n` bits (`collision.tex:264`). -/
@[expose] def colBoolFn (n : ℕ) (z : (Fin (2 ^ n) × Fin n) → Bool) : Option Bool :=
  colFn (fun (j : Fin (2 ^ n)) (i : Fin n) => z (j, i))

/-- Evaluation of `colBoolFn` via `colFn`. -/
theorem colBoolFn_apply (n : ℕ) (z : (Fin (2 ^ n) × Fin n) → Bool) :
    colBoolFn n z = colFn (fun (j : Fin (2 ^ n)) (i : Fin n) => z (j, i)) :=
  rfl

/-- Composing a general partial Boolean function `f : (ι → Bool) → Option Bool` with a gadget
`g : α → α → Bool` (`collision.tex:196-199`). -/
@[expose] def partialCompose {ι α : Type*} (f : (ι → Bool) → Option Bool) (g : α → α → Bool)
    (a b : ι → α) : Option Bool :=
  f (fun i => g (a i) (b i))

/-- Evaluation of `partialCompose`. -/
theorem partialCompose_apply {ι α : Type*} (f : (ι → Bool) → Option Bool) (g : α → α → Bool)
    (a b : ι → α) : partialCompose f g a b = f (fun i => g (a i) (b i)) :=
  rfl

/-- Currying equivalence between `Fin (2 ^ n) × Fin n → α` and `Fin (2 ^ n) → Fin n → α` identifies
`partialCompose (colBoolFn n) g` with `colCompose g n`. -/
theorem colCompose_eq_partialCompose {α : Type*} (g : α → α → Bool) (n : ℕ)
    (a b : Fin (2 ^ n) → Fin n → α) :
    colCompose g n a b =
      partialCompose (colBoolFn n) g (Function.uncurry a) (Function.uncurry b) :=
  rfl

/-! ### Partial approximate degree -/

/-- A real function `p` on the Boolean cube `ε`-approximates a partial Boolean function `f` when
`|p z - b| ≤ ε` on promise inputs `f z = some b` and `|p z| ≤ 1 + ε` on `*` inputs `f z = none`
(`collision.tex:269`). -/
@[expose] def IsPartialApprox {ι : Type*} (ε : ℝ≥0) (f : (ι → Bool) → Option Bool)
    (p : (ι → Bool) → ℝ) : Prop :=
  (∀ z b, f z = some b → |p z - BitString.bitVal ℝ b| ≤ ε) ∧
  (∀ z, f z = none → |p z| ≤ 1 + (ε : ℝ))

/-- The `ε`-approximate degree `deg_ε(f)` of a partial Boolean function `f`: the minimum degree of
a real multilinear polynomial `ε`-approximating `f` (`collision.tex:269`). -/
@[expose] noncomputable def partialApproxDegree {ι : Type*} (ε : ℝ≥0)
    (f : (ι → Bool) → Option Bool) : ℕ :=
  sInf {d | ∃ p ∈ BitString.lowDegree ℝ ι d, IsPartialApprox ε f p}

/-- The feasible degree set for `partialApproxDegree` is always nonempty (witnessed by degree
`|ι|`). -/
theorem exists_mem_lowDegree_isPartialApprox {ι : Type*} [Fintype ι] (ε : ℝ≥0)
    (f : (ι → Bool) → Option Bool) :
    ∃ p ∈ BitString.lowDegree ℝ ι (Fintype.card ι), IsPartialApprox ε f p := by
  let p : (ι → Bool) → ℝ := fun z =>
    match f z with
    | some b => BitString.bitVal ℝ b
    | none => 0
  refine ⟨p, BitString.mem_lowDegree_self p, ?_, ?_⟩
  · intro z b hfz
    simp [p, hfz]
  · intro z hfz
    simp only [p, hfz, abs_zero]
    positivity

/-- The minimum degree `partialApproxDegree ε f` is attained by some polynomial. -/
theorem exists_mem_lowDegree_partialApproxDegree {ι : Type*} [Finite ι] (ε : ℝ≥0)
    (f : (ι → Bool) → Option Bool) :
    ∃ p ∈ BitString.lowDegree ℝ ι (partialApproxDegree ε f), IsPartialApprox ε f p := by
  have := Fintype.ofFinite ι
  exact Nat.sInf_mem (s := {d | ∃ p ∈ BitString.lowDegree ℝ ι d, IsPartialApprox ε f p})
    ⟨Fintype.card ι, exists_mem_lowDegree_isPartialApprox ε f⟩

/-- A lower bound on `partialApproxDegree ε f`: if no polynomial of degree `< d` approximates `f`,
then `d ≤ partialApproxDegree ε f`. -/
theorem le_partialApproxDegree_of_not_exists {ι : Type*} [Finite ι] {ε : ℝ≥0}
    {f : (ι → Bool) → Option Bool} {d : ℕ}
    (h : ∀ p ∈ BitString.lowDegree ℝ ι (d - 1), ¬IsPartialApprox ε f p) :
    d ≤ partialApproxDegree ε f := by
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp, happrox⟩ := exists_mem_lowDegree_partialApproxDegree ε f
  exact h p (BitString.lowDegree_mono (by omega) hp) happrox

/-! ### Quantum communication protocols with prior entanglement -/

/-- Apply an Alice-plus-channel matrix `U` to a joint state in `ℂ^(HA × HB × Bool)`, acting as
the identity on Bob's workspace `HB`. -/
@[expose] def applyAlice {HA HB : Type*} [Fintype HA]
    (U : Matrix (HA × Bool) (HA × Bool) ℂ) (ψ : EuclideanSpace ℂ (HA × HB × Bool)) :
    EuclideanSpace ℂ (HA × HB × Bool) :=
  WithLp.toLp 2 fun (a, b, c) =>
    ∑ a' : HA, ∑ c' : Bool, U (a, c) (a', c') * ψ.ofLp (a', b, c')

/-- Coordinate evaluation of `applyAlice`. -/
theorem applyAlice_ofLp {HA HB : Type*} [Fintype HA]
    (U : Matrix (HA × Bool) (HA × Bool) ℂ) (ψ : EuclideanSpace ℂ (HA × HB × Bool))
    (a : HA) (b : HB) (c : Bool) :
    (applyAlice U ψ).ofLp (a, b, c) =
      ∑ a' : HA, ∑ c' : Bool, U (a, c) (a', c') * ψ.ofLp (a', b, c') :=
  rfl

/-- Apply a Bob-plus-channel matrix `V` to a joint state in `ℂ^(HA × HB × Bool)`, acting as
the identity on Alice's workspace `HA`. -/
@[expose] def applyBob {HA HB : Type*} [Fintype HB]
    (V : Matrix (HB × Bool) (HB × Bool) ℂ) (ψ : EuclideanSpace ℂ (HA × HB × Bool)) :
    EuclideanSpace ℂ (HA × HB × Bool) :=
  WithLp.toLp 2 fun (a, b, c) =>
    ∑ b' : HB, ∑ c' : Bool, V (b, c) (b', c') * ψ.ofLp (a, b', c')

/-- Coordinate evaluation of `applyBob`. -/
theorem applyBob_ofLp {HA HB : Type*} [Fintype HB]
    (V : Matrix (HB × Bool) (HB × Bool) ℂ) (ψ : EuclideanSpace ℂ (HA × HB × Bool))
    (a : HA) (b : HB) (c : Bool) :
    (applyBob V ψ).ofLp (a, b, c) =
      ∑ b' : HB, ∑ c' : Bool, V (b, c) (b', c') * ψ.ofLp (a, b', c') :=
  rfl

/-- A two-party quantum communication protocol with arbitrary prior entanglement between Alice
(holding `x : X`) and Bob (holding `y : Y`) producing an output in `Z` via a final POVM on Bob's
workspace and channel qubit, after `qubits` 1-qubit rounds. -/
structure QuantumProtocol (X Y Z : Type*) [Fintype Z] where
  /-- Basis index type of Alice's private workspace Hilbert space. -/
  HA : Type
  /-- Basis index type of Bob's private workspace Hilbert space. -/
  HB : Type
  /-- Finiteness of Alice's workspace basis. -/
  instFintypeHA : Fintype HA
  /-- Finiteness of Bob's workspace basis. -/
  instFintypeHB : Fintype HB
  /-- Decidable equality on Alice's workspace basis. -/
  instDecEqHA : DecidableEq HA
  /-- Decidable equality on Bob's workspace basis. -/
  instDecEqHB : DecidableEq HB
  /-- Number of 1-qubit communication rounds. -/
  qubits : ℕ
  /-- Shared initial entangled pure state `|φ₀⟩ ∈ ℂ^(HA × HB)`. -/
  init : EuclideanSpace ℂ (HA × HB)
  /-- Normalization `‖|φ₀⟩‖ = 1`. -/
  init_norm : ‖init‖ = 1
  /-- Turn schedule: `false` = Alice acts on `(HA, C)`, `true` = Bob acts on `(HB, C)`. -/
  speaker : Fin qubits → Bool
  /-- Alice's local unitary on `HA × Bool` in round `t` given input `x`. -/
  aliceU : Fin qubits → X → Matrix (HA × Bool) (HA × Bool) ℂ
  /-- Bob's local unitary on `HB × Bool` in round `t` given input `y`. -/
  bobU : Fin qubits → Y → Matrix (HB × Bool) (HB × Bool) ℂ
  /-- Every Alice operator is unitary. -/
  aliceU_unitary : ∀ t x, aliceU t x ∈ Matrix.unitaryGroup (HA × Bool) ℂ
  /-- Every Bob operator is unitary. -/
  bobU_unitary : ∀ t y, bobU t y ∈ Matrix.unitaryGroup (HB × Bool) ℂ
  /-- Bob's final POVM on `HB × Bool` indexed by outputs `z : Z`. -/
  meas : Y → Z → Matrix (HB × Bool) (HB × Bool) ℂ
  /-- Each POVM effect is positive semidefinite. -/
  meas_posSemidef : ∀ y z, (meas y z).PosSemidef
  /-- The POVM effects sum to the identity on `HB × Bool`. -/
  meas_sum_eq_one : ∀ y, ∑ z : Z, meas y z = 1

attribute [instance] QuantumProtocol.instFintypeHA QuantumProtocol.instFintypeHB
  QuantumProtocol.instDecEqHA QuantumProtocol.instDecEqHB

namespace QuantumProtocol

variable {X Y Z : Type*} [Fintype Z]

/-- Initial joint state `|φ₀⟩_{AB} ⊗ |0⟩_C`. -/
@[expose] def initState (P : QuantumProtocol X Y Z) : EuclideanSpace ℂ (P.HA × P.HB × Bool) :=
  WithLp.toLp 2 fun (a, b, c) => if c = false then P.init.ofLp (a, b) else 0

/-- State of protocol `P` after `k ≤ P.qubits` rounds on inputs `(x, y)`. -/
@[expose] def stateAt (P : QuantumProtocol X Y Z) (x : X) (y : Y) :
    (k : ℕ) → k ≤ P.qubits → EuclideanSpace ℂ (P.HA × P.HB × Bool)
  | 0, _ => P.initState
  | k + 1, hk =>
    let ψ := P.stateAt x y k (Nat.le_of_succ_le hk)
    let t : Fin P.qubits := ⟨k, hk⟩
    if P.speaker t = false then applyAlice (P.aliceU t x) ψ else applyBob (P.bobU t y) ψ

/-- Final joint quantum state `|ψ(x, y)⟩` after all `P.qubits` rounds. -/
@[expose] def finalState (P : QuantumProtocol X Y Z) (x : X) (y : Y) :
    EuclideanSpace ℂ (P.HA × P.HB × Bool) :=
  P.stateAt x y P.qubits le_rfl

/-- Probability that `P` outputs `z : Z` on inputs `(x, y)`:
`Re ⟨ψ(x, y) | (I_A ⊗ E_z(y)) | ψ(x, y)⟩`. -/
@[expose] noncomputable def outProb (P : QuantumProtocol X Y Z) (x : X) (y : Y) (z : Z) : ℝ :=
  let ψ := P.finalState x y
  (∑ a : P.HA, ∑ bc₁ : P.HB × Bool, ∑ bc₂ : P.HB × Bool,
    star (ψ.ofLp (a, bc₁.1, bc₁.2)) * P.meas y z bc₁ bc₂ * ψ.ofLp (a, bc₂.1, bc₂.2)).re

/-- Probability that `P` outputs an invalid answer for relation `R` on `(x, y)`. -/
@[expose] noncomputable def errorProb (P : QuantumProtocol X Y Z) (R : X → Y → Z → Prop)
    (x : X) (y : Y) : ℝ :=
  ∑ z : Z, @ite _ (R x y z) (Classical.propDecidable _) 0 (P.outProb x y z)

/-- Protocol `P` solves relation `R` with error at most `ε` on all inputs. -/
@[expose] def Solves (P : QuantumProtocol X Y Z) (ε : ℝ) (R : X → Y → Z → Prop) : Prop :=
  ∀ x y, P.errorProb R x y ≤ ε

/-- Entanglement-assisted quantum communication complexity `Q*_ε(R)` of a relation `R`. -/
@[expose] noncomputable def ecomplexity (ε : ℝ) (R : X → Y → Z → Prop) : ℕ∞ :=
  ⨅ P : {P : QuantumProtocol X Y Z // P.Solves ε R}, (P.1.qubits : ℕ∞)

/-- Coordinate evaluation of `initState`. -/
theorem initState_ofLp (P : QuantumProtocol X Y Z) (a : P.HA) (b : P.HB) (c : Bool) :
    P.initState.ofLp (a, b, c) = if c = false then P.init.ofLp (a, b) else 0 :=
  rfl

/-- State after `0` rounds is `initState`. -/
theorem stateAt_zero (P : QuantumProtocol X Y Z) (x : X) (y : Y) (h : 0 ≤ P.qubits) :
    P.stateAt x y 0 h = P.initState :=
  rfl

/-- One-round state transition equation for `stateAt`. -/
theorem stateAt_succ (P : QuantumProtocol X Y Z) (x : X) (y : Y) (k : ℕ) (hk : k + 1 ≤ P.qubits) :
    P.stateAt x y (k + 1) hk =
      if P.speaker ⟨k, hk⟩ = false then
        applyAlice (P.aliceU ⟨k, hk⟩ x) (P.stateAt x y k (Nat.le_of_succ_le hk))
      else
        applyBob (P.bobU ⟨k, hk⟩ y) (P.stateAt x y k (Nat.le_of_succ_le hk)) :=
  rfl

/-- `finalState` equals `stateAt` at round `P.qubits`. -/
theorem finalState_eq_stateAt (P : QuantumProtocol X Y Z) (x : X) (y : Y) :
    P.finalState x y = P.stateAt x y P.qubits le_rfl :=
  rfl

/-- Born-rule expansion of `outProb`. -/
theorem outProb_eq_re_sum (P : QuantumProtocol X Y Z) (x : X) (y : Y) (z : Z) :
    P.outProb x y z =
      (∑ a : P.HA, ∑ bc₁ : P.HB × Bool, ∑ bc₂ : P.HB × Bool,
        star ((P.finalState x y).ofLp (a, bc₁.1, bc₁.2)) * P.meas y z bc₁ bc₂ *
          (P.finalState x y).ofLp (a, bc₂.1, bc₂.2)).re :=
  rfl

/-- Sum formula for `errorProb`. -/
theorem errorProb_eq_sum (P : QuantumProtocol X Y Z) (R : X → Y → Z → Prop) (x : X) (y : Y) :
    P.errorProb R x y =
      ∑ z : Z, @ite _ (R x y z) (Classical.propDecidable _) 0 (P.outProb x y z) :=
  rfl

/-- Off the promise (`f x y = none`), a Boolean quantum protocol has error probability `0`. -/
theorem errorProb_bool_of_eq_none {f : X → Y → Option Bool} (P : QuantumProtocol X Y Bool)
    {x : X} {y : Y} (h : f x y = none) : P.errorProb (partialRel f) x y = 0 := by
  rw [errorProb_eq_sum]
  refine Finset.sum_eq_zero fun z _ => ?_
  have hz : partialRel f x y z := partialRel_of_eq_none h z
  simp only [eq_true hz, ↓reduceIte]

/-- On `f x y = some false`, a Boolean quantum protocol's error probability is
`P.outProb x y true`. -/
theorem errorProb_bool_of_eq_some_false {f : X → Y → Option Bool} (P : QuantumProtocol X Y Bool)
    {x : X} {y : Y} (h : f x y = some false) :
    P.errorProb (partialRel f) x y = P.outProb x y true := by
  rw [errorProb_eq_sum, Fintype.sum_bool]
  have ht : ¬partialRel f x y true := by rw [partialRel_of_eq_some_iff h]; decide
  have hf : partialRel f x y false := (partialRel_of_eq_some_iff h false).mpr rfl
  simp only [eq_false ht, eq_true hf, ↓reduceIte, add_zero]

/-- On `f x y = some true`, a Boolean quantum protocol's error probability is
`P.outProb x y false`. -/
theorem errorProb_bool_of_eq_some_true {f : X → Y → Option Bool} (P : QuantumProtocol X Y Bool)
    {x : X} {y : Y} (h : f x y = some true) :
    P.errorProb (partialRel f) x y = P.outProb x y false := by
  rw [errorProb_eq_sum, Fintype.sum_bool]
  have ht : partialRel f x y true := (partialRel_of_eq_some_iff h true).mpr rfl
  have hf : ¬partialRel f x y false := by rw [partialRel_of_eq_some_iff h]; decide
  simp only [eq_true ht, eq_false hf, ↓reduceIte, zero_add]

/-- Infimum characterization of `QuantumProtocol.ecomplexity`. -/
theorem ecomplexity_eq_iInf (ε : ℝ) (R : X → Y → Z → Prop) :
    QuantumProtocol.ecomplexity ε R =
      ⨅ P : {P : QuantumProtocol X Y Z // P.Solves ε R}, (P.1.qubits : ℕ∞) :=
  rfl

/-- Comap of a quantum communication protocol along input transformations `a : X' → X` and
`b : Y' → Y`. -/
@[expose] def comap {X' Y' : Type*} (a : X' → X) (b : Y' → Y)
    (P : QuantumProtocol X Y Z) : QuantumProtocol X' Y' Z where
  HA := P.HA
  HB := P.HB
  instFintypeHA := P.instFintypeHA
  instFintypeHB := P.instFintypeHB
  instDecEqHA := P.instDecEqHA
  instDecEqHB := P.instDecEqHB
  qubits := P.qubits
  init := P.init
  init_norm := P.init_norm
  speaker := P.speaker
  aliceU t x' := P.aliceU t (a x')
  bobU t y' := P.bobU t (b y')
  aliceU_unitary t x' := P.aliceU_unitary t (a x')
  bobU_unitary t y' := P.bobU_unitary t (b y')
  meas y' := P.meas (b y')
  meas_posSemidef y' := P.meas_posSemidef (b y')
  meas_sum_eq_one y' := P.meas_sum_eq_one (b y')

/-- `comap` preserves `stateAt`. -/
theorem stateAt_comap {X' Y' : Type*} (a : X' → X) (b : Y' → Y) (P : QuantumProtocol X Y Z)
    (x' : X') (y' : Y') (k : ℕ) (hk : k ≤ P.qubits) :
    (P.comap a b).stateAt x' y' k hk = P.stateAt (a x') (b y') k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [stateAt]
    rw [ih (Nat.le_of_succ_le hk)]
    rfl

/-- `comap` preserves `outProb`. -/
theorem outProb_comap {X' Y' : Type*} (a : X' → X) (b : Y' → Y) (P : QuantumProtocol X Y Z)
    (x' : X') (y' : Y') (z : Z) :
    (P.comap a b).outProb x' y' z = P.outProb (a x') (b y') z := by
  unfold outProb finalState
  change (∑ a₀ : P.HA, ∑ bc₁ : P.HB × Bool, ∑ bc₂ : P.HB × Bool,
    star (((P.comap a b).stateAt x' y' P.qubits le_rfl).ofLp (a₀, bc₁.1, bc₁.2)) *
      P.meas (b y') z bc₁ bc₂ *
      ((P.comap a b).stateAt x' y' P.qubits le_rfl).ofLp (a₀, bc₂.1, bc₂.2)).re = _
  rw [stateAt_comap]
  rfl

/-- Rectangular reduction transfers quantum communication complexity upper bounds. -/
theorem ecomplexity_le_of_rectangularReduces {X' Y' : Type*} {ε : ℝ}
    {f : X → Y → Option Bool} {g : X' → Y' → Option Bool} (hred : RectangularReduces f g) :
    QuantumProtocol.ecomplexity ε (partialRel f) ≤
      QuantumProtocol.ecomplexity ε (partialRel g) := by
  obtain ⟨a, b, hab⟩ := hred
  refine le_iInf fun ⟨P, hP⟩ => ?_
  have hsol : (P.comap a b).Solves ε (partialRel f) := by
    intro x y
    have herr : (P.comap a b).errorProb (partialRel f) x y =
        P.errorProb (partialRel g) (a x) (b y) := by
      unfold errorProb
      refine Finset.sum_congr rfl fun z _ => ?_
      have hrel : partialRel f x y z = partialRel g (a x) (b y) z := by
        simp only [partialRel, hab x y]
      rw [outProb_comap, hrel]
    rw [herr]
    exact hP (a x) (b y)
  exact iInf_le_of_le ⟨P.comap a b, hsol⟩ le_rfl

end QuantumProtocol

end Papers.arxiv_2208_00029
