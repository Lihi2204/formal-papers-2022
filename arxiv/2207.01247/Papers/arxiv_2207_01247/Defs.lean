module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujan Pal, Jyotirmoy Poddar, "A Study Of
   Some Generalized Central Sets Theorem Along Phulara's Way", arXiv:2207.01247 (v3),
   https://arxiv.org/abs/2207.01247. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Combinatorics.CentralSet.IdealKernel
public import PaperLib.Combinatorics.CentralSet.StoneCech
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Core Definitions for Near-Zero Stone--Čech Algebra and Phulara's Theorems

This module provides the shared carrier and predicate definitions for the formalization of
`arXiv:2207.01247v3` (*Some Generalized Central Sets Theorem Near Zero Along Phulara's Way*,
Jyotirmoy Poddar and Sujan Pal):

- `DensePosAddSubsemigroup`: dense additive subsemigroups `S ⊆ ((0, +∞), +)` with canonical
  instances `posRealSubsemigroup` and `posRatSubsemigroup`.
- `zeroPlus` and `ZeroPlus`: the near-zero ultrafilter semigroup `0^+(S) ⊆ β S_d`
  (Definition 2.3).
- `IsThickNearZero`, `IsSyndeticNearZero`, `IsPiecewiseSyndeticNearZero`, `IsCentralNearZero`:
  near-zero largeness notions (Definition 2.4(1)–(2) and auxiliary kernel helpers).
- `IsNearZeroSeq`, `IsJSetNearZero`, `jZeroSetUltrafilters`: convergent near-zero sequences
  `lim (f n) = 0`, `J`-sets near zero, and `J_0(S)` (Definition 2.4(3)–(5)).
- `IsNearZeroSummableFamily`: the family `𝓩` of sequences in `S ∪ (-S) ∪ {0}` with convergent
  series of absolute values (Definition 1.3).
-/

public section

namespace Papers.arxiv_2207_01247

open Filter Set Topology

/-! ### 1. Dense Positive Additive Subsemigroups of `((0, +∞), +)` -/

/-- A dense additive subsemigroup `S` of `((0, +∞), +)` inside `(ℝ, +)`: an additive
subsemigroup of `ℝ` consisting strictly of positive real numbers and containing elements
arbitrarily close to `0`. -/
structure DensePosAddSubsemigroup where
  /-- The underlying additive subsemigroup of `ℝ`. -/
  carrier : AddSubsemigroup ℝ
  /-- Every element of `S` is strictly positive. -/
  pos : ∀ x ∈ carrier, (0 : ℝ) < x
  /-- `S` has elements arbitrarily close to `0` on the right. -/
  dense_near_zero : ∀ ε : ℝ, 0 < ε → ∃ x ∈ carrier, x < ε

namespace DensePosAddSubsemigroup

instance : SetLike DensePosAddSubsemigroup ℝ where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by
    cases S₁
    cases S₂
    congr
    exact SetLike.coe_injective h

@[simp, grind =]
theorem mem_carrier {S : DensePosAddSubsemigroup} {x : ℝ} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl

instance (S : DensePosAddSubsemigroup) : AddCommSemigroup S where
  add x y := ⟨(x : ℝ) + (y : ℝ), S.carrier.add_mem' x.2 y.2⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  add_comm _ _ := Subtype.ext (add_comm _ _)

@[simp, grind =]
theorem coe_add {S : DensePosAddSubsemigroup} (x y : S) :
    ((x + y : S) : ℝ) = (x : ℝ) + (y : ℝ) := rfl

/-- Sum of `f : ℕ → S` over a nonempty finite index set `H : Finset ℕ` in `S`. -/
@[expose]
def nonemptyFinsetSum {S : DensePosAddSubsemigroup} (H : Finset ℕ) (hH : H.Nonempty)
    (f : ℕ → S) : S :=
  ⟨∑ t ∈ H, ((f t : S) : ℝ), by
    induction hH using Finset.Nonempty.cons_induction with
    | singleton a => simp
    | cons a s ha hs ih =>
      rw [Finset.sum_cons]
      exact S.carrier.add_mem' (f a).2 ih⟩

@[simp, grind =]
theorem coe_nonemptyFinsetSum {S : DensePosAddSubsemigroup} (H : Finset ℕ) (hH : H.Nonempty)
    (f : ℕ → S) : ((nonemptyFinsetSum H hH f : S) : ℝ) = ∑ t ∈ H, ((f t : S) : ℝ) := rfl

@[simp, grind =]
theorem nonemptyFinsetSum_singleton {S : DensePosAddSubsemigroup} (a : ℕ) (f : ℕ → S) :
    nonemptyFinsetSum {a} (Finset.singleton_nonempty a) f = f a :=
  Subtype.ext (Finset.sum_singleton _ _)

/-- Every element of `S` is strictly positive as a real number. -/
theorem coe_pos (S : DensePosAddSubsemigroup) (x : S) : (0 : ℝ) < (x : ℝ) := S.pos x x.2

/-- For every `ε > 0`, there exists `x : S` with `(x : ℝ) < ε`. -/
theorem exists_lt (S : DensePosAddSubsemigroup) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : S, (x : ℝ) < ε :=
  let ⟨x, hxS, hxε⟩ := S.dense_near_zero ε hε
  ⟨⟨x, hxS⟩, hxε⟩

instance (S : DensePosAddSubsemigroup) : Nonempty S :=
  let ⟨x, _⟩ := S.exists_lt zero_lt_one
  ⟨x⟩

/-- The full positive real subsemigroup `((0, +∞), +)`. -/
@[expose]
def posRealSubsemigroup : DensePosAddSubsemigroup where
  carrier :=
    { carrier := {x : ℝ | 0 < x}
      add_mem' := fun ha hb ↦ Set.mem_ofPred_eq.mpr (add_pos ha hb) }
  pos _ hx := hx
  dense_near_zero ε hε := ⟨ε / 2, half_pos hε, half_lt_self hε⟩

/-- The positive rational subsemigroup `((0, +∞) ∩ ℚ, +)`. -/
@[expose]
def posRatSubsemigroup : DensePosAddSubsemigroup where
  carrier :=
    { carrier := {x : ℝ | 0 < x ∧ ∃ q : ℚ, (q : ℝ) = x}
      add_mem' := by
        rintro a b ⟨ha, qa, rfl⟩ ⟨hb, qb, rfl⟩
        exact ⟨add_pos ha hb, qa + qb, Rat.cast_add qa qb⟩ }
  pos _ hx := hx.1
  dense_near_zero ε hε := by
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
    exact ⟨(q : ℝ), ⟨hq0, q, rfl⟩, hqε⟩

end DensePosAddSubsemigroup

/-! ### 2. The Near-Zero Stone--Čech Subsemigroup `0^+(S)` (Definition 2.3) -/

section ZeroPlusDefs

open scoped PaperLib.UltrafilterSemigroup

/-- Definition 2.3 (`main.tex` line 288): the set `0^+(S)` of ultrafilters on discrete `S` that
converge to `0` in `ℝ`. -/
@[expose]
def zeroPlus (S : DensePosAddSubsemigroup) : Set (Ultrafilter S) :=
  {p : Ultrafilter S | ∀ ε : ℝ, 0 < ε → {x : S | (x : ℝ) < ε} ∈ p}

theorem zeroPlus_def (S : DensePosAddSubsemigroup) :
    zeroPlus S = {p : Ultrafilter S | ∀ ε : ℝ, 0 < ε → {x : S | (x : ℝ) < ε} ∈ p} := rfl

@[simp, grind =]
theorem mem_zeroPlus_iff {S : DensePosAddSubsemigroup} {p : Ultrafilter S} :
    p ∈ zeroPlus S ↔ ∀ ε : ℝ, 0 < ε → {x : S | (x : ℝ) < ε} ∈ p := Iff.rfl

/-- `0^+(S)` is closed under Stone--Čech addition. -/
theorem add_mem_zeroPlus (S : DensePosAddSubsemigroup) {p q : Ultrafilter S}
    (hp : p ∈ zeroPlus S) (hq : q ∈ zeroPlus S) : p + q ∈ zeroPlus S := by
  intro ε hε
  rw [Ultrafilter.mem_add_iff_leftAddPreimageSet]
  refine Filter.mem_of_superset (hp (ε / 2) (half_pos hε)) fun x hx ↦ ?_
  refine Filter.mem_of_superset (hq (ε / 2) (half_pos hε)) fun y hy ↦ ?_
  rw [Set.mem_ofPred_eq] at hx hy
  rw [Set.mem_leftAddPreimageSet_iff, Set.mem_ofPred_eq, DensePosAddSubsemigroup.coe_add]
  linarith

/-- The compact Hausdorff right topological additive semigroup `0^+(S)` as a subtype of
`Ultrafilter S`. -/
abbrev ZeroPlus (S : DensePosAddSubsemigroup) := zeroPlus S

instance (S : DensePosAddSubsemigroup) : Add (ZeroPlus S) :=
  ⟨fun p q ↦ ⟨p.1 + q.1, add_mem_zeroPlus S p.2 q.2⟩⟩

@[simp, grind =]
theorem coe_add_zeroPlus {S : DensePosAddSubsemigroup} (p q : ZeroPlus S) :
    ((p + q : ZeroPlus S) : Ultrafilter S) = (p : Ultrafilter S) + (q : Ultrafilter S) := rfl

instance (S : DensePosAddSubsemigroup) : AddSemigroup (ZeroPlus S) where
  add_assoc p q r := Subtype.ext (add_assoc p.1 q.1 r.1)

end ZeroPlusDefs

/-! ### 3. Near-Zero Largeness, Near-Zero Sequences, `J`-Sets Near Zero, and `𝓩` -/

section NearZeroPredicates

/-- Auxiliary near-zero thickness: `A ⊆ S` has some `ε > 0` such that for every finite subset
`F ⊆ (0, ε) ∩ S` and every `δ > 0`, there exists `y ∈ (0, δ) ∩ S` with `F + y ⊆ A`. -/
def IsThickNearZero (S : DensePosAddSubsemigroup) (A : Set S) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ F : Finset S, (∀ x ∈ F, (x : ℝ) < ε) →
    ∀ δ : ℝ, 0 < δ → ∃ y : S, (y : ℝ) < δ ∧ ∀ x ∈ F, x + y ∈ A

theorem isThickNearZero_def (S : DensePosAddSubsemigroup) (A : Set S) :
    IsThickNearZero S A =
      (∃ ε : ℝ, 0 < ε ∧ ∀ F : Finset S, (∀ x ∈ F, (x : ℝ) < ε) →
        ∀ δ : ℝ, 0 < δ → ∃ y : S, (y : ℝ) < δ ∧ ∀ x ∈ F, x + y ∈ A) := by rfl

@[simp, grind =]
theorem isThickNearZero_iff {S : DensePosAddSubsemigroup} {A : Set S} :
    IsThickNearZero S A ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ F : Finset S, (∀ x ∈ F, (x : ℝ) < ε) →
        ∀ δ : ℝ, 0 < δ → ∃ y : S, (y : ℝ) < δ ∧ ∀ x ∈ F, x + y ∈ A := by rfl

/-- Definition 2.4(2) (`main.tex` lines 302–304): a subset `A ⊆ S` is *syndetic near zero* if for
every `ε > 0`, there exist a finite subset `F ⊆ (0, ε) ∩ S` and `δ > 0` such that
`(0, δ) ∩ S ⊆ ⋃ t ∈ F, (-t + A)`. -/
def IsSyndeticNearZero (S : DensePosAddSubsemigroup) (A : Set S) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Finset S, (∀ t ∈ F, (t : ℝ) < ε) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : S, (y : ℝ) < δ → ∃ t ∈ F, t + y ∈ A

theorem isSyndeticNearZero_def (S : DensePosAddSubsemigroup) (A : Set S) :
    IsSyndeticNearZero S A =
      (∀ ε : ℝ, 0 < ε → ∃ F : Finset S, (∀ t ∈ F, (t : ℝ) < ε) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ y : S, (y : ℝ) < δ → ∃ t ∈ F, t + y ∈ A) := by rfl

@[simp, grind =]
theorem isSyndeticNearZero_iff {S : DensePosAddSubsemigroup} {A : Set S} :
    IsSyndeticNearZero S A ↔
      ∀ ε : ℝ, 0 < ε → ∃ F : Finset S, (∀ t ∈ F, (t : ℝ) < ε) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ y : S, (y : ℝ) < δ → ∃ t ∈ F, t + y ∈ A := by rfl

/-- Auxiliary piecewise syndeticity near zero: for every `δ > 0`, there exists a nonempty finite
subset `F ⊆ (0, δ) ∩ S` such that `⋃ t ∈ F, (-t + A)` is thick near zero. -/
def IsPiecewiseSyndeticNearZero (S : DensePosAddSubsemigroup) (A : Set S) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ F : Finset S, F.Nonempty ∧ (∀ t ∈ F, (t : ℝ) < δ) ∧
    IsThickNearZero S (⋃ t ∈ F, Set.leftAddPreimageSet t A)

theorem isPiecewiseSyndeticNearZero_def (S : DensePosAddSubsemigroup) (A : Set S) :
    IsPiecewiseSyndeticNearZero S A =
      (∀ δ : ℝ, 0 < δ → ∃ F : Finset S, F.Nonempty ∧ (∀ t ∈ F, (t : ℝ) < δ) ∧
        IsThickNearZero S (⋃ t ∈ F, Set.leftAddPreimageSet t A)) := by rfl

@[simp, grind =]
theorem isPiecewiseSyndeticNearZero_iff {S : DensePosAddSubsemigroup} {A : Set S} :
    IsPiecewiseSyndeticNearZero S A ↔
      ∀ δ : ℝ, 0 < δ → ∃ F : Finset S, F.Nonempty ∧ (∀ t ∈ F, (t : ℝ) < δ) ∧
        IsThickNearZero S (⋃ t ∈ F, Set.leftAddPreimageSet t A) := by rfl

/-- Definition 2.4(1) (`main.tex` lines 300–301): a subset `A ⊆ S` is *central near zero* if
there exists a minimal additive idempotent `p : ZeroPlus S` with `A ∈ (p : Ultrafilter S)`. -/
def IsCentralNearZero (S : DensePosAddSubsemigroup) (A : Set S) : Prop :=
  ∃ p : ZeroPlus S, AddSemigroup.IsMinimalIdempotentElem p ∧ A ∈ (p : Ultrafilter S)

theorem isCentralNearZero_def (S : DensePosAddSubsemigroup) (A : Set S) :
    IsCentralNearZero S A =
      (∃ p : ZeroPlus S, AddSemigroup.IsMinimalIdempotentElem p ∧ A ∈ (p : Ultrafilter S)) := by rfl

@[simp, grind =]
theorem isCentralNearZero_iff {S : DensePosAddSubsemigroup} {A : Set S} :
    IsCentralNearZero S A ↔
      ∃ p : ZeroPlus S, AddSemigroup.IsMinimalIdempotentElem p ∧ A ∈ (p : Ultrafilter S) := by rfl

/-- Definition 2.4(3) (`main.tex` lines 305–306): a sequence `f : ℕ → S` is *near zero* if
`lim_{n → ∞} (f n : ℝ) = 0`. -/
def IsNearZeroSeq (S : DensePosAddSubsemigroup) (f : ℕ → S) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ ((f n : S) : ℝ)) Filter.atTop (nhds 0)

theorem isNearZeroSeq_def (S : DensePosAddSubsemigroup) (f : ℕ → S) :
    IsNearZeroSeq S f =
      Filter.Tendsto (fun n : ℕ ↦ ((f n : S) : ℝ)) Filter.atTop (nhds 0) := by rfl

@[simp, grind =]
theorem isNearZeroSeq_iff {S : DensePosAddSubsemigroup} {f : ℕ → S} :
    IsNearZeroSeq S f ↔
      Filter.Tendsto (fun n : ℕ ↦ ((f n : S) : ℝ)) Filter.atTop (nhds 0) := by rfl

/-- Definition 2.4(4) (`main.tex` lines 307–311): a subset `A ⊆ S` is a *`J`-set near zero* if
for every finite family `F` of near-zero sequences in `S` (`IsNearZeroSeq S`) and every `δ > 0`,
there exist `a ∈ (0, δ) ∩ S` and a nonempty finite `H ⊆ ℕ` such that
`a + ∑ t ∈ H, f t ∈ A` for all `f ∈ F`. -/
def IsJSetNearZero (S : DensePosAddSubsemigroup) (A : Set S) : Prop :=
  ∀ F : Finset (ℕ → S), (∀ f ∈ F, IsNearZeroSeq S f) →
    ∀ δ : ℝ, 0 < δ → ∃ a : S, (a : ℝ) < δ ∧ ∃ (H : Finset ℕ) (hH : H.Nonempty),
      ∀ f ∈ F, a + DensePosAddSubsemigroup.nonemptyFinsetSum H hH f ∈ A

theorem isJSetNearZero_def (S : DensePosAddSubsemigroup) (A : Set S) :
    IsJSetNearZero S A =
      (∀ F : Finset (ℕ → S), (∀ f ∈ F, IsNearZeroSeq S f) →
        ∀ δ : ℝ, 0 < δ → ∃ a : S, (a : ℝ) < δ ∧ ∃ (H : Finset ℕ) (hH : H.Nonempty),
          ∀ f ∈ F, a + DensePosAddSubsemigroup.nonemptyFinsetSum H hH f ∈ A) := by rfl

@[simp, grind =]
theorem isJSetNearZero_iff {S : DensePosAddSubsemigroup} {A : Set S} :
    IsJSetNearZero S A ↔
      ∀ F : Finset (ℕ → S), (∀ f ∈ F, IsNearZeroSeq S f) →
        ∀ δ : ℝ, 0 < δ → ∃ a : S, (a : ℝ) < δ ∧ ∃ (H : Finset ℕ) (hH : H.Nonempty),
          ∀ f ∈ F, a + DensePosAddSubsemigroup.nonemptyFinsetSum H hH f ∈ A := by rfl

/-- Definition 2.4(5) (`main.tex` line 312): the set `J_0(S)` of ultrafilters `p ∈ 0^+(S)` every
member of which is a `J`-set near zero. -/
def jZeroSetUltrafilters (S : DensePosAddSubsemigroup) : Set (ZeroPlus S) :=
  {p : ZeroPlus S | ∀ A ∈ (p : Ultrafilter S), IsJSetNearZero S A}

theorem jZeroSetUltrafilters_def (S : DensePosAddSubsemigroup) :
    jZeroSetUltrafilters S =
      {p : ZeroPlus S | ∀ A ∈ (p : Ultrafilter S), IsJSetNearZero S A} := by rfl

@[simp, grind =]
theorem mem_jZeroSetUltrafilters_iff {S : DensePosAddSubsemigroup} {p : ZeroPlus S} :
    p ∈ jZeroSetUltrafilters S ↔ ∀ A ∈ (p : Ultrafilter S), IsJSetNearZero S A := by rfl

/-- Definition 1.3 (`main.tex` lines 116–124): the collection `𝓩` of sequences of sequences
`y : ℕ → ℕ → ℝ` such that for each `i : ℕ`, `y i` takes values in `S ∪ (-S) ∪ {0}` and
`∑ t, |y i t|` converges. -/
def IsNearZeroSummableFamily (S : DensePosAddSubsemigroup) (y : ℕ → ℕ → ℝ) : Prop :=
  ∀ i : ℕ, (∀ t : ℕ, y i t ∈ (S : Set ℝ) ∨ -y i t ∈ (S : Set ℝ) ∨ y i t = 0) ∧
    Summable fun t : ℕ ↦ |y i t|

theorem isNearZeroSummableFamily_def (S : DensePosAddSubsemigroup) (y : ℕ → ℕ → ℝ) :
    IsNearZeroSummableFamily S y =
      (∀ i : ℕ, (∀ t : ℕ, y i t ∈ (S : Set ℝ) ∨ -y i t ∈ (S : Set ℝ) ∨ y i t = 0) ∧
        Summable fun t : ℕ ↦ |y i t|) := by rfl

@[simp, grind =]
theorem isNearZeroSummableFamily_iff {S : DensePosAddSubsemigroup} {y : ℕ → ℕ → ℝ} :
    IsNearZeroSummableFamily S y ↔
      ∀ i : ℕ, (∀ t : ℕ, y i t ∈ (S : Set ℝ) ∨ -y i t ∈ (S : Set ℝ) ∨ y i t = 0) ∧
        Summable fun t : ℕ ↦ |y i t| := by rfl

end NearZeroPredicates

end Papers.arxiv_2207_01247
