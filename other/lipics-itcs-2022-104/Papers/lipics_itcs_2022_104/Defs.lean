module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett, Raghu Meka, Ian Mertz,
   Toniann Pitassi, Jiapeng Zhang, "Lifting with Sunflowers", lipics-itcs-2022-104, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.104. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Defs
public import CslibFrontier.Computability.Communication.Lifting.Density
public import CslibFrontier.Computability.Communication.Lifting.Gadget
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Probability.MinEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Combinatorics.BooleanFunction.ExpectationThreshold

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for "Lifting with Sunflowers"

This module defines the core mathematical structures and notation used throughout the formalization
of Lovett–Meka–Mertz–Pitassi–Zhang, *Lifting with Sunflowers* (ITCS 2022), reusing canonical
carriers from `Cslib`, `CslibFrontier`, `PaperLib`, and `Mathlib`.

## Main definitions

* `Papers.«lipics-itcs-2022-104».IsBlockRespecting`,
  `Papers.«lipics-itcs-2022-104».IsBlockRespectingSystem`,
  `Papers.«lipics-itcs-2022-104».pointerSet`: pointers and block-respecting set systems
  (Definition 1).
* `Papers.«lipics-itcs-2022-104».Restriction`, `fixCoords`, `freeCoords`, `extendRestriction`:
  partial assignments (Section 2).
* `Papers.«lipics-itcs-2022-104».minEntropy`, `deficiency`, `setDeficiency`,
  `HasBlockwiseMinEntropy`, `SystemHasBlockwiseMinEntropy`: min-entropy, deficiency, and
  blockwise min-entropy (Definitions 2–3).
* `Papers.«lipics-itcs-2022-104».IsTotalSearch`, `IsTotalBipartiteSearch`, `indGadget`,
  `liftSearch`, `SolvesDT`, `Pdt`, `Pcc`, `PccNat`: search problems, index gadget, and
  deterministic decision tree / communication complexities (Definition 4 & Section 2).
* `Papers.«lipics-itcs-2022-104».RealProtocol`, `PrccNat`, `IsTriangle`: real communication
  protocols and combinatorial triangles (Section 6.3).
* `Papers.«lipics-itcs-2022-104».IsSatisfying`, `CNF`, `monotonizeCNF`: `(p, κ)`-satisfying
  set systems and CNFs (Section 2).
* `Papers.«lipics-itcs-2022-104».conjecture11_subcube_deficiency`: Conjecture 11 (Section 4).
* `Papers.«lipics-itcs-2022-104».IsStructured`, `IsAlmostStructured`: `ρ`-structured and
  `ρ`-almost structured rectangles (Definition 13).
* `Papers.«lipics-itcs-2022-104».IsNice`: nice search problems for small-`d` graduated lifting
  (Section 6.2).
-/

public section

namespace Papers.lipics_itcs_2022_104

open Finset

/-! ### Section 2: Block-respecting set systems and restrictions (Definition 1) -/

/-- A pointer `(i, a)` selects element `a` in block `i` (Definition 1). -/
abbrev Pointer (N m : ℕ) : Type := Fin N × Fin m

/-- A set `γ` of pointers over `([m])^N` is *block-respecting* if it contains at most one pointer
per block (Definition 1). -/
@[expose] def IsBlockRespecting {N m : ℕ} (γ : Finset (Pointer N m)) : Prop :=
  ∀ p ∈ γ, ∀ q ∈ γ, p.1 = q.1 → p.2 = q.2

/-- A set system `ℱ` over `([m])^N` is *block-respecting* if every member is block-respecting
(Definition 1). -/
@[expose] def IsBlockRespectingSystem {N m : ℕ} (ℱ : Finset (Finset (Pointer N m))) : Prop :=
  ∀ γ ∈ ℱ, IsBlockRespecting γ

/-- The block-respecting pointer set `{(i, α i) | i ∈ I}` represented by `(I, α)`
(Definition 1). -/
@[expose] def pointerSet {N m : ℕ} (I : Finset (Fin N)) (α : Fin N → Fin m) :
    Finset (Pointer N m) :=
  I.image fun i => (i, α i)

theorem mem_pointerSet {N m : ℕ} {I : Finset (Fin N)} {α : Fin N → Fin m} {p : Pointer N m} :
    p ∈ pointerSet I α ↔ p.1 ∈ I ∧ α p.1 = p.2 := by
  simp only [pointerSet, mem_image]
  constructor
  · rintro ⟨i, hi, h⟩
    cases p
    simp only [Prod.mk.injEq] at h
    exact ⟨h.1 ▸ hi, h.1 ▸ h.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, h1, Prod.ext rfl h2⟩

theorem card_pointerSet {N m : ℕ} (I : Finset (Fin N)) (α : Fin N → Fin m) :
    #(pointerSet I α) = #I := by
  refine card_image_of_injOn fun i _ j _ h => ?_
  exact (Prod.mk.inj h).1

theorem isBlockRespecting_pointerSet {N m : ℕ} (I : Finset (Fin N)) (α : Fin N → Fin m) :
    IsBlockRespecting (pointerSet I α) := by
  intro p hp q hq h1
  rw [mem_pointerSet] at hp hq
  rw [← hp.2, ← hq.2, h1]

/-- A restriction (partial assignment) `ρ ∈ {0, 1, *}^n`, reusing
`Cslib.QueryComplexity.PartialAssignment`. -/
abbrev Restriction (n : ℕ) : Type := Cslib.QueryComplexity.PartialAssignment n

/-- Coordinates fixed by a restriction `ρ`. -/
abbrev fixCoords {n : ℕ} (ρ : Restriction n) : Finset (Fin n) :=
  Cslib.QueryComplexity.support ρ

/-- Free coordinates of a restriction `ρ`. -/
abbrev freeCoords {n : ℕ} (ρ : Restriction n) : Finset (Fin n) :=
  (fixCoords ρ)ᶜ

/-- The all-star (empty) restriction `*ⁿ`. -/
@[expose] def emptyRestriction (n : ℕ) : Restriction n := fun _ => none

@[simp] theorem fixCoords_emptyRestriction (n : ℕ) :
    fixCoords (emptyRestriction n) = ∅ := by
  ext i
  simp [fixCoords, emptyRestriction]

@[simp] theorem freeCoords_emptyRestriction (n : ℕ) :
    freeCoords (emptyRestriction n) = univ := by
  simp [freeCoords]

/-- Extending a restriction `ρ` on a coordinate set `I` by values `β` (Section 2, `ρ ∪ ρ'`). -/
@[expose] def extendRestriction {n : ℕ} (ρ : Restriction n) (I : Finset (Fin n))
    (β : Fin n → Bool) : Restriction n :=
  fun i => if i ∈ I then some (β i) else ρ i

theorem fixCoords_extendRestriction {n : ℕ} (ρ : Restriction n) (I : Finset (Fin n))
    (β : Fin n → Bool) :
    fixCoords (extendRestriction ρ I β) = fixCoords ρ ∪ I := by
  ext i
  simp only [fixCoords, Cslib.QueryComplexity.mem_support, extendRestriction, mem_union]
  by_cases hi : i ∈ I <;> simp [hi]

/-- Restriction `ρ'` extends `ρ` if every coordinate fixed by `ρ` has the same value in `ρ'`. -/
@[expose] def RestrictionExtends {n : ℕ} (ρ ρ' : Restriction n) : Prop :=
  ∀ i b, ρ i = some b → ρ' i = some b

theorem restrictionExtends_extendRestriction {n : ℕ} {ρ : Restriction n} {I : Finset (Fin n)}
    (hdisj : Disjoint (fixCoords ρ) I) (β : Fin n → Bool) :
    RestrictionExtends ρ (extendRestriction ρ I β) := by
  intro i b hb
  have hi : i ∉ I := by
    refine disjoint_left.mp hdisj ?_
    simp [fixCoords, hb]
  simp [extendRestriction, hi, hb]

/-! ### Section 2: Min-entropy, deficiency, and blockwise min-entropy (Definitions 2–3) -/

/-- Min-entropy `H_∞(p) = min_s log₂(1 / p(s))` of a distribution `p` (Definition 2),
reusing `Cslib.Probability.PMF.minEntropy`. -/
noncomputable abbrev minEntropy {S : Type*} (p : PMF S) : ℝ :=
  Cslib.Probability.PMF.minEntropy p

/-- Deficiency `D_∞(p) = log₂ |S| - H_∞(p)` of a distribution `p` on a finite set `S`
(Definition 2). -/
@[expose] noncomputable def deficiency {S : Type*} [Fintype S] (p : PMF S) : ℝ :=
  Real.logb 2 (Fintype.card S : ℝ) - minEntropy p

/-- Deficiency `|F| log₂ m - log₂ |X|` of the uniform distribution on a set `X ⊆ [m]^n`
supported on free coordinates `F` (Section 5.1, Claim 16). -/
@[expose] noncomputable def setDeficiency {n : ℕ} (m : ℕ) (F : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) : ℝ :=
  (#F : ℝ) * Real.logb 2 (m : ℝ) - Real.logb 2 (#X : ℝ)

/-- `X ⊆ [m]^n` has *blockwise min-entropy* at least `h` on coordinates `F` when for every
nonempty `I ⊆ F` and assignment `α`, `Pr_{x ~ X}[x[I] = α[I]] ≤ 2^{-h |I|}` (Definition 3). -/
@[expose] def HasBlockwiseMinEntropy {n m : ℕ} (h : ℝ) (F : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) : Prop :=
  Cslib.Communication.Lifting.IsDense ((2 : ℝ) ^ h) F X

theorem hasBlockwiseMinEntropy_iff {n m : ℕ} {h : ℝ} {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} :
    HasBlockwiseMinEntropy h F X ↔
      ∀ I ⊆ F, I.Nonempty → ∀ α : Fin n → Fin m,
        (#(X.filter fun x => ∀ i ∈ I, x i = α i) : ℝ) * ((2 : ℝ) ^ h) ^ #I ≤ #X :=
  Iff.rfl

/-- For a general block-respecting set system `ℱ` over `[N] × [m]` and block subset `I ⊆ [N]`,
`marginalFilter ℱ I` retains all `γ ∈ ℱ` that contain a pointer in every block of `I`
(Section 2). -/
@[expose] def marginalFilter {N m : ℕ} (ℱ : Finset (Finset (Pointer N m)))
    (I : Finset (Fin N)) : Finset (Finset (Pointer N m)) :=
  ℱ.filter fun γ => ∀ i ∈ I, ∃ a : Fin m, (i, a) ∈ γ

/-- A block-respecting set system `ℱ` over `[N] × [m]` has *blockwise min-entropy* at least `h`
if for every nonempty `I ⊆ [N]` with `marginalFilter ℱ I` nonempty, and every `α : Fin N → Fin m`,
at most a `2^{-h |I|}` fraction of `marginalFilter ℱ I` contains `pointerSet I α`
(Definition 3). -/
@[expose] def SystemHasBlockwiseMinEntropy {N m : ℕ} (h : ℝ)
    (ℱ : Finset (Finset (Pointer N m))) : Prop :=
  ∀ I : Finset (Fin N), I.Nonempty →
    ∀ α : Fin N → Fin m,
      (#((marginalFilter ℱ I).filter fun γ => pointerSet I α ⊆ γ) : ℝ) *
        ((2 : ℝ) ^ h) ^ #I ≤ #(marginalFilter ℱ I)

/-! ### Section 2: Search problems, index gadget, and complexities (Definition 4) -/

/-- A search problem `f ⊆ Z × O` is *total* if every `z ∈ Z` has at least one valid solution
`o ∈ O` (Section 2). -/
@[expose] def IsTotalSearch {Z O : Type*} (f : Z → O → Prop) : Prop :=
  ∀ z : Z, ∃ o : O, f z o

/-- A bipartite search problem `F ⊆ X × Y × O` is *total* if every `(x, y)` has at least one
valid solution (Section 2). -/
@[expose] def IsTotalBipartiteSearch {X Y O : Type*} (F : X → Y → O → Prop) : Prop :=
  ∀ x : X, ∀ y : Y, ∃ o : O, F x y o

/-- `n` copies of the index gadget `IND_m^n` (Definition 4), reusing
`Cslib.Communication.Lifting.ind`. -/
abbrev indGadget {n m : ℕ} (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) :
    Fin n → Bool :=
  Cslib.Communication.Lifting.ind x y

/-- The lifted search problem `f ∘ IND_m^n` (Definition 4), reusing
`Cslib.Communication.Lifting.lift`. -/
abbrev liftSearch {n m : ℕ} {O : Type*} (f : (Fin n → Bool) → O → Prop) :
    (Fin n → Fin m) → (Fin n → Fin m → Bool) → O → Prop :=
  Cslib.Communication.Lifting.lift f

/-- A decision tree `t` solves search problem `f` if `f z (t.eval z)` holds for all `z`
(Section 2). -/
@[expose] def SolvesDT {n : ℕ} {O : Type*} (t : Cslib.DecisionTree (Fin n) O)
    (f : (Fin n → Bool) → O → Prop) : Prop :=
  ∀ z : Fin n → Bool, f z (t.eval z)

/-- Deterministic decision-tree complexity `P^{dt}(f)`: the least depth of a decision tree solving
the search problem `f` (Section 2). -/
@[expose] noncomputable def Pdt {n : ℕ} {O : Type*} (f : (Fin n → Bool) → O → Prop) : ℕ :=
  sInf {d : ℕ | ∃ t : Cslib.DecisionTree (Fin n) O, SolvesDT t f ∧ t.depth ≤ d}

/-- Deterministic communication complexity `P^{cc}(F)` as an extended natural number, reusing
`Cslib.Communication.Protocol.ecomplexity` (Section 2). -/
noncomputable abbrev Pcc {X Y O : Type*} (F : X → Y → O → Prop) : ℕ∞ :=
  Cslib.Communication.Protocol.ecomplexity F Set.univ Set.univ

/-- Natural-number deterministic communication complexity `P^{cc}(F)` for solvable bipartite
search problems (Section 2). -/
@[expose] noncomputable def PccNat {X Y O : Type*} (F : X → Y → O → Prop) : ℕ :=
  sInf {d : ℕ | ∃ p : Cslib.Communication.Protocol X Y O,
    p.Solves F Set.univ Set.univ ∧ p.depth ≤ d}

/-! ### Section 6.3: Real communication protocols and combinatorial triangles -/

/-- A real communication protocol between Alice (`x : X`) and Bob (`y : Y`) with outputs in `O`.
At each internal node, Alice sends `aliceVal x : ℝ`, Bob sends `bobVal y : ℝ`, and the protocol
branches left (`ifGe`) iff `aliceVal x ≥ bobVal y` and right (`ifLt`) otherwise (Section 6.3). -/
inductive RealProtocol (X Y O : Type*) where
  | output (o : O)
  | branch (aliceVal : X → ℝ) (bobVal : Y → ℝ) (ifGe ifLt : RealProtocol X Y O)

namespace RealProtocol

variable {X Y O : Type*}

/-- Output of a real communication protocol on `(x, y)`. -/
@[expose] noncomputable def run : RealProtocol X Y O → X → Y → O
  | output o, _, _ => o
  | branch A B pGe pLt, x, y => by
      classical
      exact if B y ≤ A x then pGe.run x y else pLt.run x y

/-- Structural depth of a real communication protocol. -/
@[expose] def depth : RealProtocol X Y O → ℕ
  | output _ => 0
  | branch _ _ pGe pLt => max pGe.depth pLt.depth + 1

@[simp] theorem depth_output (o : O) : (output o : RealProtocol X Y O).depth = 0 := rfl

@[simp] theorem depth_branch (A : X → ℝ) (B : Y → ℝ) (pGe pLt : RealProtocol X Y O) :
    (branch A B pGe pLt).depth = max pGe.depth pLt.depth + 1 := rfl

/-- A real protocol solves bipartite search problem `F` on rectangle `A × B`. -/
@[expose] def Solves (p : RealProtocol X Y O) (F : X → Y → O → Prop)
    (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, F x y (p.run x y)

end RealProtocol

/-- Natural-number real communication complexity `P^{rcc}(F)` (Section 6.3). -/
@[expose] noncomputable def PrccNat {X Y O : Type*} (F : X → Y → O → Prop) : ℕ :=
  sInf {d : ℕ | ∃ p : RealProtocol X Y O, p.Solves F Set.univ Set.univ ∧ p.depth ≤ d}

/-- Embedding a deterministic Boolean communication protocol into a real communication protocol
of identical depth (Section 6.3). -/
@[expose] noncomputable def toRealProtocol {X Y O : Type*} :
    Cslib.Communication.Protocol X Y O → RealProtocol X Y O
  | .output o => .output o
  | .alice send p₀ p₁ =>
      .branch (fun x => if send x then 0 else 1) (fun _ => (1 / 2 : ℝ))
        (toRealProtocol p₀) (toRealProtocol p₁)
  | .bob send p₀ p₁ =>
      .branch (fun _ => (1 / 2 : ℝ)) (fun y => if send y then 1 else 0)
        (toRealProtocol p₀) (toRealProtocol p₁)

/-- A combinatorial triangle `T ⊆ X × Y` with respect to strict total orders `ltX`, `ltY` on
`X`, `Y` (Section 6.3). -/
@[expose] def IsTriangle {α β : Type*} (X : Finset α) (Y : Finset β) (T : Finset (α × β)) :
    Prop :=
  T ⊆ X ×ˢ Y ∧
    ∃ (ltX : α → α → Prop) (ltY : β → β → Prop),
      (∀ x ∈ X, ¬ ltX x x) ∧
      (∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ x₃ ∈ X, ltX x₁ x₂ → ltX x₂ x₃ → ltX x₁ x₃) ∧
      (∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ → ltX x₁ x₂ ∨ ltX x₂ x₁) ∧
      (∀ y ∈ Y, ¬ ltY y y) ∧
      (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ∀ y₃ ∈ Y, ltY y₁ y₂ → ltY y₂ y₃ → ltY y₁ y₃) ∧
      (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → ltY y₁ y₂ ∨ ltY y₂ y₁) ∧
      (∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y, ltX x₁ x₂ → (x₂, y) ∈ T → (x₁, y) ∈ T) ∧
      (∀ x ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ltY y₁ y₂ → (x, y₂) ∈ T → (x, y₁) ∈ T)

/-! ### Section 2: `(p, κ)`-satisfying families and CNFs (Claim 8) -/

/-- A set system `ℱ` over a finite universe `U` is `(p, κ)`-satisfying if a `p`-random subset
`y ⊆_p U` misses every `γ ∈ ℱ` with probability at most `κ` (Section 2). -/
@[expose] noncomputable def IsSatisfying {U : Type*} [Fintype U]
    (p κ : ℝ) (ℱ : Finset (Finset U)) : Prop :=
  1 - BooleanFunction.pBiasedMeasure p (BooleanFunction.upperClosureFamily ℱ) ≤ κ

/-- A clause over `Fin n` without complementary literals `x_i` and `¬x_i` (Claim 8).
`pos` is the set of variables occurring positively (`x_i`) and `neg` is the set of variables
occurring negatively (`¬x_i`). -/
@[ext] structure NonTautClause (n : ℕ) where
  /-- Variables occurring positively (`x_i`). -/
  pos : Finset (Fin n)
  /-- Variables occurring negatively (`¬x_i`). -/
  neg : Finset (Fin n)
  disjoint_pos_neg : Disjoint pos neg

/-- Evaluation of a non-tautological clause on `x : Fin n → Bool`. -/
@[expose] def NonTautClause.eval {n : ℕ} (C : NonTautClause n) (x : Fin n → Bool) : Bool :=
  decide ((∃ i ∈ C.pos, x i = true) ∨ (∃ i ∈ C.neg, x i = false))

/-- A CNF formula over `Fin n` with no clause containing both `x_i` and `¬x_i` (Claim 8). -/
abbrev CNF (n : ℕ) : Type := List (NonTautClause n)

/-- Evaluation of a CNF formula on `x : Fin n → Bool`. -/
@[expose] def evalCNF {n : ℕ} (Φ : CNF n) (x : Fin n → Bool) : Bool :=
  Φ.all fun C => C.eval x

/-- Replacing every positive literal `x_i` in a clause with `¬x_i` (Claim 8). -/
@[expose] def NonTautClause.monotonize {n : ℕ} (C : NonTautClause n) : NonTautClause n where
  pos := ∅
  neg := C.pos ∪ C.neg
  disjoint_pos_neg := disjoint_empty_left _

/-- Replacing every positive literal `x_i` in a CNF with `¬x_i` (`C^{mon}` in Claim 8). -/
@[expose] def monotonizeCNF {n : ℕ} (Φ : CNF n) : CNF n :=
  Φ.map NonTautClause.monotonize

/-! ### Section 4: Conjecture 11 -/

/-- **Conjecture 11** (Section 4): There exists a constant `c > 0` such that for all sufficiently
large `m`, any `N` and `Δ ≥ 0`, and any distributions `X` on `[m]^N` and `Y` on `({0,1}^m)^N` each
having entropy deficiency at most `Δ`, the image distribution `IND_m^N(X, Y)` contains a subcube of
codimension at most `c Δ` in its support. -/
@[expose] def conjecture11_subcube_deficiency : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ (N : ℕ) (Δ : ℝ), 0 ≤ Δ →
    ∀ (pX : PMF (Fin N → Fin m)) (pY : PMF (Fin N → Fin m → Bool)),
      deficiency pX ≤ Δ → deficiency pY ≤ Δ →
      ∃ (I : Finset (Fin N)) (α : Fin N → Bool),
        (#I : ℝ) ≤ c * Δ ∧
        ∀ z : Fin N → Bool, (∀ i ∈ I, z i = α i) →
          ∃ x y, pX x ≠ 0 ∧ pY y ≠ 0 ∧ indGadget x y = z

/-! ### Section 5.1 & Section 6: Structured rectangles (Definition 13) and nice search problems -/

/-- A rectangle `X × Y ⊆ [m]^n × ({0,1}^m)^n` is `(δ, d, ρ)`-*structured* if:
1. `IND_m^J(x, y) = ρ[J]` for all `x ∈ X, y ∈ Y` where `J = fix(ρ)`;
2. `X` is nonempty, fixed to a single value on `J`, and has blockwise min-entropy at least
   `(1 - δ) log₂ m` on `Jᶜ`;
3. `|Y| ≥ 2^{m n - d log₂ m - |J| log₂ m}`.
Setting `δ = 0.05` recovers Definition 13 verbatim. -/
@[ext] structure IsStructured {n m : ℕ} (δ d : ℝ) (ρ : Restriction n)
    (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool)) : Prop where
  X_nonempty : X.Nonempty
  Y_nonempty : Y.Nonempty
  ind_fixed : ∀ x ∈ X, ∀ y ∈ Y, ∀ i b, ρ i = some b → y i (x i) = b
  X_fixed : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∈ fixCoords ρ, x i = x' i
  X_dense : HasBlockwiseMinEntropy ((1 - δ) * Real.logb 2 (m : ℝ)) (freeCoords ρ) X
  Y_large : (2 : ℝ) ^ ((m * n : ℝ) - d * Real.logb 2 (m : ℝ) -
    (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) ≤ (#Y : ℝ)

/-- A rectangle `X × Y` is `(δ, slack, d, ρ)`-*almost structured* when the blockwise min-entropy
requirement is relaxed by `slack` bits (`(1 - δ) log₂ m - slack`; Definition 13). -/
@[ext] structure IsAlmostStructured {n m : ℕ} (δ slack d : ℝ) (ρ : Restriction n)
    (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool)) : Prop where
  X_nonempty : X.Nonempty
  Y_nonempty : Y.Nonempty
  ind_fixed : ∀ x ∈ X, ∀ y ∈ Y, ∀ i b, ρ i = some b → y i (x i) = b
  X_fixed : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∈ fixCoords ρ, x i = x' i
  X_dense : HasBlockwiseMinEntropy ((1 - δ) * Real.logb 2 (m : ℝ) - slack) (freeCoords ρ) X
  Y_large : (2 : ℝ) ^ ((m * n : ℝ) - d * Real.logb 2 (m : ℝ) -
    (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) ≤ (#Y : ℝ)

/-- Partial assignment `ρ'` *certifies* that `o` is not a valid output of `f` if every total input
agreeing with `ρ'` fails `f z o` (Section 6.2). -/
@[expose] def CertifiesNotOutput {n : ℕ} {O : Type*} (f : (Fin n → Bool) → O → Prop)
    (o : O) (ρ' : Restriction n) : Prop :=
  ∀ z : Fin n → Bool, Cslib.QueryComplexity.Agrees ρ' z → ¬ f z o

/-- A search problem `f` is `C`-*nice* (Section 6.2) if for any output `o`, any partial assignment
`ρ` admitting `o` (i.e. some total extension of `ρ` admits `o`), and any partial assignment `ρ'`
extending `ρ` certifying `¬ f · o` that minimizes `|fix(ρ') ∩ free(ρ)|`, we have
`|fix(ρ') ∩ free(ρ)| ≤ 2^{C d log₂(max d 2)}` where `d = P^{dt}(f)`. -/
@[expose] def IsNice {n : ℕ} {O : Type*} (C : ℝ) (f : (Fin n → Bool) → O → Prop) : Prop :=
  ∀ (o : O) (ρ : Restriction n),
    (∃ z : Fin n → Bool, Cslib.QueryComplexity.Agrees ρ z ∧ f z o) →
    ∀ (ρ' : Restriction n),
      RestrictionExtends ρ ρ' →
      CertifiesNotOutput f o ρ' →
      (∀ ρ'' : Restriction n, RestrictionExtends ρ ρ'' → CertifiesNotOutput f o ρ'' →
        #(fixCoords ρ' ∩ freeCoords ρ) ≤ #(fixCoords ρ'' ∩ freeCoords ρ)) →
      (#(fixCoords ρ' ∩ freeCoords ρ) : ℝ) ≤
        (2 : ℝ) ^ (C * (Pdt f : ℝ) * Real.logb 2 (max (Pdt f : ℝ) 2))

end Papers.lipics_itcs_2022_104
