module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Saraswati Nanoti, "Eternal
   Vertex Cover on Bipartite and Co-Bipartite Graphs", arXiv:2201.03820,
   https://arxiv.org/abs/2201.03820. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.CrossComposition
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Tactic.Linarith

/-!
# Parameterized Preliminaries, PPT, and RBDS Lower Bound (`arXiv:2201.03820`, Section 2)

This module formalizes the parameterized complexity framework of `arXiv:2201.03820` Section 2 on top
of `Cslib.Complexity` (`HasPolyKernel`, `HasPolyCompression`, `ORCrossComposes`):

1. **Polynomial parameter transformations** (`IsPolyParamTransformation`, `PolyParamReducible`,
   Definition at `main.tex:511`) and **Proposition `prop:npc`** (`main.tex:514–516`): a polynomial
   parameter transformation transfers polynomial compressions backwards and `NP`-hardness forwards.
2. **Red-Blue Dominating Set** (`RBDSInstance`, `encRBDS`, `RBDS`, `RBDSParam`) parameterized by
   `|B| + k`.
3. **Self-contained OR-cross-composition from `SAT` to `RBDS`** (`SAT_orCrossComposes_RBDS`),
   yielding **Proposition `prop:rbds-npc`** (`main.tex:520–521`, Corollary 19.6 of Fomin et al.)
   and `NP`-hardness of `RBDS` (`RBDS_npHard`) strictly under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2201_03820.IsPolyParamTransformation`, `PolyParamReducible`: polynomial
  parameter transformations (`≤_ppt`).
- `Papers.arxiv_2201_03820.RBDSInstance`, `encRBDS`, `RBDS`, `RBDSParam`: Red-Blue Dominating Set
  parameterized by `|B| + k`.
- `Papers.arxiv_2201_03820.satListToRBDS`: explicit polynomial-time OR-cross-composition from
  `SAT` into `(RBDS, RBDSParam)`.

## Main results

- `hasPolyCompression_of_polyParamReducible` (`prop:npc`): existence of a polynomial compression
  pulls back along a polynomial parameter transformation.
- `SAT_orCrossComposes_RBDS`: `SAT` OR-cross-composes into `(RBDS, RBDSParam)`.
- `RBDS_npHard`: `RBDS` is `NP`-hard.
- `coNP_subset_NPPoly_of_hasPolyCompression_RBDS`, `NP_subset_coNPPoly_of_hasPolyCompression_RBDS`,
  `not_hasPolyCompression_RBDS` (`prop:rbds-npc`): `RBDS` parameterized by `|B| + k` admits no
  polynomial compression unless `coNP ⊆ NP/poly` (equivalently `NP ⊆ coNP/poly`).
-/

public section

namespace Papers.arxiv_2201_03820

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

section PolyParamTransformation

variable {α β : Type}

/-- A **polynomial parameter transformation** (`f` with polynomial parameter bound `p`) from a
parameterized problem `(P, κP)` to `(Q, κQ)` (`arXiv:2201.03820`, Section 2, Definition at
`main.tex:511`). -/
structure IsPolyParamTransformation (encP : α ↪ List Bool) (κP : α → ℕ) (P : Set α)
    (encQ : β ↪ List Bool) (κQ : β → ℕ) (Q : Set β) (f : α → β) (p : ℕ → ℕ) : Prop where
  /-- The transformation is computable in polynomial time. -/
  polyTime : ComputableInPolyTime f encP encQ
  /-- The transformation preserves membership. -/
  mem_iff : ∀ a, a ∈ P ↔ f a ∈ Q
  /-- The parameter bound is polynomially bounded. -/
  polyBound : PolynomiallyBounded p
  /-- The output parameter is bounded by `p` of the input parameter. -/
  param_le : ∀ a, κQ (f a) ≤ p (κP a)

/-- `(P, κP)` is **polynomial parameter reducible** to `(Q, κQ)` (`P ≤_ppt Q`, `arXiv:2201.03820`,
Section 2, Definition at `main.tex:511`). -/
def PolyParamReducible (encP : α ↪ List Bool) (κP : α → ℕ) (P : Set α)
    (encQ : β ↪ List Bool) (κQ : β → ℕ) (Q : Set β) : Prop :=
  ∃ (f : α → β) (p : ℕ → ℕ), IsPolyParamTransformation encP κP P encQ κQ Q f p

/-- Construct a `PolyParamReducible` witness from an explicit PPT. -/
theorem IsPolyParamTransformation.polyParamReducible {encP : α ↪ List Bool} {κP : α → ℕ}
    {P : Set α} {encQ : β ↪ List Bool} {κQ : β → ℕ} {Q : Set β} {f : α → β} {p : ℕ → ℕ}
    (h : IsPolyParamTransformation encP κP P encQ κQ Q f p) :
    PolyParamReducible encP κP P encQ κQ Q :=
  ⟨f, p, h⟩

/-- Every polynomial parameter transformation is in particular a polynomial-time many-one
reduction. -/
theorem PolyParamReducible.polyTimeReducible {encP : α ↪ List Bool} {κP : α → ℕ} {P : Set α}
    {encQ : β ↪ List Bool} {κQ : β → ℕ} {Q : Set β}
    (h : PolyParamReducible encP κP P encQ κQ Q) :
    PolyTimeReducible encP encQ P Q :=
  let ⟨f, _, hf⟩ := h
  ⟨f, hf.polyTime, hf.mem_iff⟩

/-- **Proposition `prop:npc`** (`arXiv:2201.03820`, `main.tex:514–516`): if there is a polynomial
parameter transformation from `(P, κP)` to `(Q, κQ)` and `(Q, κQ)` admits a polynomial compression,
then `(P, κP)` also admits a polynomial compression. -/
theorem hasPolyCompression_of_polyParamReducible {encP : α ↪ List Bool} {κP : α → ℕ} {P : Set α}
    {encQ : β ↪ List Bool} {κQ : β → ℕ} {Q : Set β}
    (hred : PolyParamReducible encP κP P encQ κQ Q)
    (hQ : HasPolyCompression encQ κQ Q) :
    HasPolyCompression encP κP P := by
  obtain ⟨f, p, hf⟩ := hred
  obtain ⟨R, K, h, hh, hK⟩ := hQ
  obtain ⟨T, hT, hKTS⟩ := hK.polyTime
  -- Turn `K` into `ComputableInO` using linear space bound, just as in `Compression.lean`.
  have hKO : ComputableInO K encQ encBits (fun b => T ((encQ b).length + κQ b))
      (fun b => T ((encQ b).length + κQ b)) := by
    obtain ⟨c, hc⟩ := hKTS.exists_space_linear
    exact .of_bounds hc (c + 1) (fun b => by nlinarith) (fun b => by nlinarith)
      fun b => (hKTS.length_le b).trans (by nlinarith)
  obtain ⟨df, ef, hfd⟩ := hf.polyTime.exists_degree
  have hcomp := hKO.comp hfd.inO
  obtain ⟨c0, hTS, -⟩ := hcomp
  obtain ⟨cT, dT, hcT⟩ := polynomiallyBounded_iff_le.mp hT
  obtain ⟨cp, dp, hcp⟩ := polynomiallyBounded_iff_le.mp hf.polyBound
  obtain ⟨ch, dh, hch⟩ := polynomiallyBounded_iff_le.mp hh
  obtain ⟨cf, degf, hcf⟩ := hf.polyTime.polyBounded_length.exists_le
  -- Bound the composed time and space by a polynomial in `|encP a| + κP a`.
  let T' : ℕ → ℕ := fun n =>
    c0 * ((n + 1) ^ df + (n + 1) ^ ef +
      cT * (cf * (n + 1) ^ degf + cp * (n + 1) ^ dp + 1) ^ dT + 1)
  have hT' : PolynomiallyBounded T' := by dsimp only [T']; fun_prop
  have hbound : ∀ a : α,
      c0 * (((encP a).length + 1) ^ df + T ((encQ (f a)).length + κQ (f a)) + 1) ≤
        T' ((encP a).length + κP a) ∧
      c0 * (((encP a).length + 1) ^ ef + T ((encQ (f a)).length + κQ (f a)) + 1) ≤
        T' ((encP a).length + κP a) := by
    intro a
    set N := (encP a).length + κP a
    have h1 : (encP a).length + 1 ≤ N + 1 := by omega
    have h2 : κP a + 1 ≤ N + 1 := by omega
    have hlenf : (encQ (f a)).length ≤ cf * (N + 1) ^ degf :=
      (hcf a).trans (Nat.mul_le_mul_left cf (Nat.pow_le_pow_left h1 degf))
    have hparam : κQ (f a) ≤ cp * (N + 1) ^ dp :=
      (hf.param_le a).trans ((hcp (κP a)).trans
        (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left h2 dp)))
    have hTval : T ((encQ (f a)).length + κQ (f a)) ≤
        cT * (cf * (N + 1) ^ degf + cp * (N + 1) ^ dp + 1) ^ dT :=
      (hcT _).trans (Nat.mul_le_mul_left cT (Nat.pow_le_pow_left (by omega) dT))
    have hdf : ((encP a).length + 1) ^ df ≤ (N + 1) ^ df := Nat.pow_le_pow_left h1 df
    have hef : ((encP a).length + 1) ^ ef ≤ (N + 1) ^ ef := Nat.pow_le_pow_left h1 ef
    constructor <;> dsimp only [T'] <;>
      exact Nat.mul_le_mul_left c0 (by omega)
  let h' : ℕ → ℕ := fun k => ch * (cp * (k + 1) ^ dp + 1) ^ dh
  have hh' : PolynomiallyBounded h' := by dsimp only [h']; fun_prop
  refine ⟨R, K ∘ f, h', hh', ⟨T', hT', hTS.mono (fun a => (hbound a).1) (fun a => (hbound a).1)⟩,
    fun a => (hK.mem_iff (f a)).trans (hf.mem_iff a).symm, fun a => ?_⟩
  have hparam : κQ (f a) ≤ cp * (κP a + 1) ^ dp := (hf.param_le a).trans (hcp (κP a))
  exact (hK.length_le (f a)).trans ((hch _).trans
    (Nat.mul_le_mul_left ch (Nat.pow_le_pow_left (by omega) dh)))

end PolyParamTransformation

section RBDS

/-- An instance `(red, blue, edges, k)` of **Red-Blue Dominating Set** (`arXiv:2201.03820`,
Section 2, `main.tex:518`): a bipartite graph with red vertices `red`, blue vertices `blue`,
red-to-blue edges `edges`, and domination budget `k`. -/
@[ext]
structure RBDSInstance where
  /-- List of declared red vertex identifiers. -/
  red : List ℕ
  /-- List of declared blue vertex identifiers. -/
  blue : List ℕ
  /-- List of edges `(r, b)` between red vertices `r` and blue vertices `b`. -/
  edges : List (ℕ × ℕ)
  /-- Maximum size of a red subset dominating all blue vertices. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `RBDSInstance`. -/
enc_structure encRBDS : RBDSInstance where
  red : (encList encNat),
  blue : (encList encNat),
  edges : (encList (encPair encNat encNat)),
  k : encNat

/-- The parameter `|B| + k` for **Red-Blue Dominating Set** (`arXiv:2201.03820`, Section 2,
`main.tex:520`). -/
def RBDSParam (x : RBDSInstance) : ℕ :=
  x.blue.toFinset.card + x.k

/-- Value of the `RBDS` parameter `|B| + k`. -/
theorem rbdsParam_eq (x : RBDSInstance) : RBDSParam x = x.blue.toFinset.card + x.k := by
  rfl

/-- The bipartite simple graph associated with an `RBDSInstance`: red vertices on the left
(`Sum.inl`) and blue vertices on the right (`Sum.inr`). -/
def RBDSInstance.toSimpleGraph (x : RBDSInstance) :
    SimpleGraph ({r // r ∈ x.red} ⊕ {b // b ∈ x.blue}) where
  Adj u v :=
    match u, v with
    | .inl r, .inr b => (r.1, b.1) ∈ x.edges
    | .inr b, .inl r => (r.1, b.1) ∈ x.edges
    | _, _ => False
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

/-- Adjacency between a red vertex and a blue vertex in `x.toSimpleGraph`. -/
theorem RBDSInstance.toSimpleGraph_adj_inl_inr (x : RBDSInstance)
    (r : {r // r ∈ x.red}) (b : {b // b ∈ x.blue}) :
    x.toSimpleGraph.Adj (.inl r) (.inr b) ↔ (r.1, b.1) ∈ x.edges :=
  Iff.rfl

/-- The graph of every `RBDSInstance` is bipartite. -/
theorem RBDSInstance.isBipartite_toSimpleGraph (x : RBDSInstance) :
    x.toSimpleGraph.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1)) ?_⟩
  intro u v huv
  cases u <;> cases v
  · exact False.elim huv
  · simp
  · simp
  · exact False.elim huv

/-- **Red-Blue Dominating Set** (`arXiv:2201.03820`, Section 2, `main.tex:518`): there exists a
subset `S` of at most `k` red vertices such that every blue vertex has a neighbor in `S`. -/
def RBDS : Set RBDSInstance :=
  {x | ∃ S : Finset ℕ, (∀ r ∈ S, r ∈ x.red) ∧ S.card ≤ x.k ∧
    ∀ b ∈ x.blue, ∃ r ∈ S, (r, b) ∈ x.edges}

/-- Membership characterization for `RBDS`. -/
theorem mem_RBDS_iff {x : RBDSInstance} :
    x ∈ RBDS ↔
      ∃ S : Finset ℕ, (∀ r ∈ S, r ∈ x.red) ∧ S.card ≤ x.k ∧
        ∀ b ∈ x.blue, ∃ r ∈ S, (r, b) ∈ x.edges :=
  Iff.rfl

/-- Characterization of `RBDS` in terms of `x.toSimpleGraph`. -/
theorem mem_RBDS_iff_toSimpleGraph {x : RBDSInstance} :
    x ∈ RBDS ↔
      ∃ S : Finset {r // r ∈ x.red}, S.card ≤ x.k ∧
        ∀ b : {b // b ∈ x.blue}, ∃ r ∈ S, x.toSimpleGraph.Adj (.inl r) (.inr b) := by
  classical
  constructor
  · rintro ⟨S, hSR, hcard, hdom⟩
    refine ⟨S.subtype (· ∈ x.red), ?_, fun b => ?_⟩
    · have hmap : (S.subtype (· ∈ x.red)).map (.subtype _) = S :=
        (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hSR)
      rw [← Finset.card_map (.subtype _), hmap]
      exact hcard
    · obtain ⟨r, hrS, hrb⟩ := hdom b.1 b.2
      exact ⟨⟨r, hSR r hrS⟩, Finset.mem_subtype.2 hrS, hrb⟩
  · rintro ⟨S, hcard, hdom⟩
    refine ⟨S.map (.subtype _), ?_, by simpa using hcard, fun b hb => ?_⟩
    · intro r hr
      obtain ⟨r', -, rfl⟩ := Finset.mem_map.1 hr
      exact r'.2
    · obtain ⟨r, hrS, hrb⟩ := hdom ⟨b, hb⟩
      exact ⟨r.1, Finset.mem_map.2 ⟨r, hrS, rfl⟩, hrb⟩

end RBDS

section CrossComposition

/-! ### Self-contained OR-cross-composition from `SAT` into `(RBDS, RBDSParam)` -/

/-- Polynomial equivalence key on `CNF ℕ`: pairs `(φ.vars.length, φ.length)` injectively in unary.
-/
private def satKey (φ : CNF ℕ) : ℕ :=
  (φ.vars.length + φ.length) * (φ.vars.length + φ.length + 1) + φ.length

private theorem satKey_injective {φ ψ : CNF ℕ} (h : satKey φ = satKey ψ) :
    φ.vars.length = ψ.vars.length ∧ φ.length = ψ.length := by
  unfold satKey at h
  set s₁ := φ.vars.length + φ.length
  set s₂ := ψ.vars.length + ψ.length
  have hφ : φ.length ≤ s₁ := by omega
  have hψ : ψ.length ≤ s₂ := by omega
  have hs : s₁ = s₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : s₁ * (s₁ + 1) + φ.length < s₂ * (s₂ + 1) := by nlinarith
      omega
    · have : s₂ * (s₂ + 1) + ψ.length < s₁ * (s₁ + 1) := by nlinarith
      omega
  have hm : φ.length = ψ.length := by
    rw [hs] at h; omega
  exact ⟨by omega, hm⟩

private theorem computableInPolyTime_satKey :
    ComputableInPolyTime satKey encCNF encUnary := by
  have h1 : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.length) encCNF encUnary :=
    SAT.computableInPolyTime_vars_length id'
  have h2 : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    SAT.computableInPolyTime_length id'
  unfold satKey
  fun_prop

/-- Blue selector vertex `0`. -/
private def blueSel : ℕ := 0

/-- Blue vertex for clause index `c`. -/
private def blueClause (c : ℕ) : ℕ := 3 * c + 1

/-- Blue vertex for variable position `x`. -/
private def blueVar (x : ℕ) : ℕ := 3 * x + 2

/-- Blue vertex enforcing bit `p` of instance index matches polarity `b` for variable `x`. -/
private def blueCheck (x p : ℕ) (b : Bool) : ℕ :=
  3 * Nat.pair x (2 * p + b.toNat) + 3

/-- Red vertex selecting instance `i`. -/
private def redInst (i : ℕ) : ℕ := 2 * i

/-- Red vertex assigning value `v` to variable position `x` in instance `i`. -/
private def redLit (i x : ℕ) (v : Bool) : ℕ :=
  2 * Nat.pair i (2 * x + v.toNat) + 1

/-- Read bit `p` of `i` directly from its LSB-first binary representation `encNat i`. -/
private def natBit (i p : ℕ) : Bool :=
  (encNat i).getD p false

private theorem natBit_eq_testBit (i p : ℕ) : natBit i p = i.testBit p := by
  rw [natBit, encNat_apply, Nat.testBit_eq_inth]
  rfl

private theorem eq_of_natBit_eq {i j d : ℕ} (hi : i < 2 ^ d) (hj : j < 2 ^ d)
    (h : ∀ p < d, natBit i p = natBit j p) : i = j := by
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < d
  · simpa only [natBit_eq_testBit] using h p hp
  · have h1 : i < 2 ^ p := hi.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hp))
    have h2 : j < 2 ^ p := hj.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hp))
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]

private theorem redInst_ne_redLit (i j x : ℕ) (v : Bool) : redInst i ≠ redLit j x v := by
  unfold redInst redLit; omega

private theorem redInst_injective : Function.Injective redInst := by
  intro a b h; unfold redInst at h; omega

private theorem redLit_injective {i₁ i₂ x₁ x₂ : ℕ} {v₁ v₂ : Bool}
    (h : redLit i₁ x₁ v₁ = redLit i₂ x₂ v₂) : i₁ = i₂ ∧ x₁ = x₂ ∧ v₁ = v₂ := by
  unfold redLit at h
  have hp : Nat.pair i₁ (2 * x₁ + v₁.toNat) = Nat.pair i₂ (2 * x₂ + v₂.toNat) := by omega
  have h1 := congrArg (fun z => (Nat.unpair z).1) hp
  have h2 := congrArg (fun z => (Nat.unpair z).2) hp
  simp only [Nat.unpair_pair] at h1 h2
  refine ⟨h1, ?_, ?_⟩
  · cases v₁ <;> cases v₂ <;> simp at h2 <;> omega
  · cases v₁ <;> cases v₂ <;> simp at h2 ⊢ <;> omega

private theorem blueSel_ne_blueClause (c : ℕ) : blueSel ≠ blueClause c := by
  unfold blueSel blueClause; omega

private theorem blueSel_ne_blueVar (x : ℕ) : blueSel ≠ blueVar x := by
  unfold blueSel blueVar; omega

private theorem blueSel_ne_blueCheck (x p : ℕ) (b : Bool) : blueSel ≠ blueCheck x p b := by
  unfold blueSel blueCheck; omega

private theorem blueClause_ne_blueVar (c x : ℕ) : blueClause c ≠ blueVar x := by
  unfold blueClause blueVar; omega

private theorem blueClause_ne_blueCheck (c x p : ℕ) (b : Bool) :
    blueClause c ≠ blueCheck x p b := by
  unfold blueClause blueCheck; omega

private theorem blueVar_ne_blueCheck (x y p : ℕ) (b : Bool) :
    blueVar x ≠ blueCheck y p b := by
  unfold blueVar blueCheck; omega

private theorem blueVar_injective : Function.Injective blueVar := by
  intro a b h; unfold blueVar at h; omega

private theorem blueClause_injective : Function.Injective blueClause := by
  intro a b h; unfold blueClause at h; omega

private theorem blueCheck_injective {x₁ x₂ p₁ p₂ : ℕ} {b₁ b₂ : Bool}
    (h : blueCheck x₁ p₁ b₁ = blueCheck x₂ p₂ b₂) : x₁ = x₂ ∧ p₁ = p₂ ∧ b₁ = b₂ := by
  unfold blueCheck at h
  have hp : Nat.pair x₁ (2 * p₁ + b₁.toNat) = Nat.pair x₂ (2 * p₂ + b₂.toNat) := by omega
  have h1 := congrArg (fun z => (Nat.unpair z).1) hp
  have h2 := congrArg (fun z => (Nat.unpair z).2) hp
  simp only [Nat.unpair_pair] at h1 h2
  refine ⟨h1, ?_, ?_⟩
  · cases b₁ <;> cases b₂ <;> simp at h2 <;> omega
  · cases b₁ <;> cases b₂ <;> simp at h2 ⊢ <;> omega

/-- Explicit OR-cross-composition mapping a list of CNF formulas `l` (all sharing the same number
of variable occurrences `n` and clauses `m`) into a single `RBDSInstance` with `|B| + k =
O(m + n · log₂ |l|)`. -/
def satListToRBDS (l : List (CNF ℕ)) : RBDSInstance :=
  let n := (l.headD []).vars.length
  let m := (l.headD []).length
  let t := l.length
  let d := Nat.log 2 t + 1
  let redInsts := (List.range t).map redInst
  let redLits := (List.range t).flatMap fun i =>
    (List.range n).flatMap fun x =>
      [redLit i x false, redLit i x true]
  let blueClauses := (List.range m).map blueClause
  let blueVars := (List.range n).map blueVar
  let blueChecks := (List.range n).flatMap fun x =>
    (List.range d).flatMap fun p =>
      [blueCheck x p false, blueCheck x p true]
  let instEdges := (List.range t).flatMap fun i =>
    (redInst i, blueSel) ::
      (List.range n).flatMap fun x =>
        (List.range d).map fun p => (redInst i, blueCheck x p (natBit i p))
  let litVarBitEdges := (List.range t).flatMap fun i =>
    (List.range n).flatMap fun x =>
      [false, true].flatMap fun v =>
        (redLit i x v, blueVar x) ::
          (List.range d).map fun p => (redLit i x v, blueCheck x p (!(natBit i p)))
  let clauseEdges := l.zipIdx.flatMap fun p =>
    p.1.compact.zipIdx.flatMap fun c =>
      c.1.map fun lit => (redLit p.2 lit.1 lit.2, blueClause c.2)
  ⟨redInsts ++ redLits,
   blueSel :: (blueClauses ++ blueVars ++ blueChecks),
   instEdges ++ litVarBitEdges ++ clauseEdges,
   n + 1⟩

private theorem computableInPolyTime_redInst :
    ComputableInPolyTime redInst encUnary encNat := by
  unfold redInst
  exact binary_mul' (const 2) unary_to_binary

private theorem computableInPolyTime_redLit :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => redLit p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBool) encNat := by
  unfold redLit
  have h1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => p.1.1)
      (encPair (encPair encUnary encUnary) encBool) encNat :=
    unary_to_binary.comp ((fst encUnary encUnary).comp (fst _ _))
  have h2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => 2 * p.1.2 + p.2.toNat)
      (encPair (encPair encUnary encUnary) encBool) encNat := by
    have hx : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => p.1.2)
        (encPair (encPair encUnary encUnary) encBool) encUnary :=
      (snd encUnary encUnary).comp (fst _ _)
    have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => p.2.toNat)
        (encPair (encPair encUnary encUnary) encBool) encUnary := by
      have hto : ComputableInPolyTime Bool.toNat encBool encUnary := by
        have heq : Bool.toNat = fun b : Bool => if b then 1 else 0 := by
          funext b; cases b <;> rfl
        rw [heq]; fun_prop
      exact hto.comp (snd _ _)
    exact unary_to_binary.comp (unary_add.comp ((unary_mul.comp ((const 2).prod hx)).prod hb))
  exact binary_add' (binary_mul' (const 2) (binary_pair' h1 h2)) (const 1)

private theorem computableInPolyTime_blueClause :
    ComputableInPolyTime blueClause encUnary encNat := by
  unfold blueClause
  exact binary_add' (binary_mul' (const 3) unary_to_binary) (const 1)

private theorem computableInPolyTime_blueVar :
    ComputableInPolyTime blueVar encUnary encNat := by
  unfold blueVar
  exact binary_add' (binary_mul' (const 3) unary_to_binary) (const 2)

private theorem computableInPolyTime_blueCheck :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => blueCheck p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBool) encNat := by
  unfold blueCheck
  have h1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => p.1.1)
      (encPair (encPair encUnary encUnary) encBool) encNat :=
    unary_to_binary.comp ((fst encUnary encUnary).comp (fst _ _))
  have h2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => 2 * p.1.2 + p.2.toNat)
      (encPair (encPair encUnary encUnary) encBool) encNat := by
    have hp : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => p.1.2)
        (encPair (encPair encUnary encUnary) encBool) encUnary :=
      (snd encUnary encUnary).comp (fst _ _)
    have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => p.2.toNat)
        (encPair (encPair encUnary encUnary) encBool) encUnary := by
      have hto : ComputableInPolyTime Bool.toNat encBool encUnary := by
        have heq : Bool.toNat = fun b : Bool => if b then 1 else 0 := by
          funext b; cases b <;> rfl
        rw [heq]; fun_prop
      exact hto.comp (snd _ _)
    exact unary_to_binary.comp (unary_add.comp ((unary_mul.comp ((const 2).prod hp)).prod hb))
  exact binary_add' (binary_mul' (const 3) (binary_pair' h1 h2)) (const 3)

private theorem computableInPolyTime_natBit :
    ComputableInPolyTime (fun p : ℕ × ℕ => natBit p.1 p.2)
      (encPair encUnary encUnary) encBool := by
  unfold natBit
  exact bitsGetDWithInput
    (encoding_comp (unary_to_binary.comp (fst encUnary encUnary)))
    (snd encUnary encUnary) false

private theorem computableInPolyTime_redInst_comp {γ : Type} {enc : γ ↪ List Bool} {i : γ → ℕ}
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun c => redInst (i c)) enc encNat :=
  computableInPolyTime_redInst.comp' hi

private theorem computableInPolyTime_redLit_comp {γ : Type} {enc : γ ↪ List Bool}
    {i x : γ → ℕ} {v : γ → Bool}
    (hi : ComputableInPolyTime i enc encUnary) (hx : ComputableInPolyTime x enc encUnary)
    (hv : ComputableInPolyTime v enc encBool) :
    ComputableInPolyTime (fun c => redLit (i c) (x c) (v c)) enc encNat :=
  computableInPolyTime_redLit.comp' ((hi.prod hx).prod hv)

private theorem computableInPolyTime_blueClause_comp {γ : Type} {enc : γ ↪ List Bool} {c : γ → ℕ}
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => blueClause (c a)) enc encNat :=
  computableInPolyTime_blueClause.comp' hc

private theorem computableInPolyTime_blueVar_comp {γ : Type} {enc : γ ↪ List Bool} {x : γ → ℕ}
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a => blueVar (x a)) enc encNat :=
  computableInPolyTime_blueVar.comp' hx

private theorem computableInPolyTime_blueCheck_comp {γ : Type} {enc : γ ↪ List Bool}
    {x p : γ → ℕ} {b : γ → Bool}
    (hx : ComputableInPolyTime x enc encUnary) (hp : ComputableInPolyTime p enc encUnary)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun c => blueCheck (x c) (p c) (b c)) enc encNat :=
  computableInPolyTime_blueCheck.comp' ((hx.prod hp).prod hb)

private theorem computableInPolyTime_natBit_comp {γ : Type} {enc : γ ↪ List Bool}
    {i p : γ → ℕ}
    (hi : ComputableInPolyTime i enc encUnary) (hp : ComputableInPolyTime p enc encUnary) :
    ComputableInPolyTime (fun c => natBit (i c) (p c)) enc encBool :=
  computableInPolyTime_natBit.comp' (hi.prod hp)

private theorem computableInPolyTime_headVarsLen :
    ComputableInPolyTime (fun l : List (CNF ℕ) => (l.headD []).vars.length)
      (encList encCNF) encUnary :=
  (SAT.computableInPolyTime_vars_length id').comp' (headD (encA := encCNF) [])

private theorem computableInPolyTime_logLenSucc :
    ComputableInPolyTime (fun l : List (CNF ℕ) => Nat.log 2 l.length + 1)
      (encList encCNF) encUnary :=
  unary_add.comp' ((unary_log_two.comp' (length_list encCNF)).prod (const 1))

private theorem computableInPolyTime_satList_red :
    ComputableInPolyTime
      (fun l : List (CNF ℕ) =>
        (List.range l.length).map redInst ++
          (List.range l.length).flatMap fun i =>
            (List.range (l.headD []).vars.length).flatMap fun x =>
              [redLit i x false, redLit i x true])
      (encList encCNF) (encList encNat) := by
  have hRedInsts : ComputableInPolyTime
      (fun l : List (CNF ℕ) => (List.range l.length).map redInst)
      (encList encCNF) (encList encNat) :=
    (map computableInPolyTime_redInst).comp' (unary_range' (length_list encCNF))
  have hRedLitsInner : ComputableInPolyTime
      (fun p : (List (CNF ℕ) × ℕ) × ℕ => [redLit p.1.2 p.2 false, redLit p.1.2 p.2 true])
      (encPair (encPair (encList encCNF) encUnary) encUnary) (encList encNat) := by
    have hi : ComputableInPolyTime (fun p : (List (CNF ℕ) × ℕ) × ℕ => p.1.2)
        (encPair (encPair (encList encCNF) encUnary) encUnary) encUnary :=
      (snd (encList encCNF) encUnary).comp' (fst (encPair (encList encCNF) encUnary) encUnary)
    have hx : ComputableInPolyTime (fun p : (List (CNF ℕ) × ℕ) × ℕ => p.2)
        (encPair (encPair (encList encCNF) encUnary) encUnary) encUnary :=
      snd (encPair (encList encCNF) encUnary) encUnary
    exact cons' (computableInPolyTime_redLit_comp hi hx (const false))
      (cons' (computableInPolyTime_redLit_comp hi hx (const true)) (const []))
  have hRedLitsMid : ComputableInPolyTime
      (fun p : List (CNF ℕ) × ℕ =>
        (List.range (p.1.headD []).vars.length).flatMap fun x =>
          [redLit p.2 x false, redLit p.2 x true])
      (encPair (encList encCNF) encUnary) (encList encNat) :=
    flatMapWithInput
      (unary_range' (computableInPolyTime_headVarsLen.comp' (fst (encList encCNF) encUnary)))
      hRedLitsInner
  have hRedLits : ComputableInPolyTime
      (fun l : List (CNF ℕ) => (List.range l.length).flatMap fun i =>
        (List.range (l.headD []).vars.length).flatMap fun x =>
          [redLit i x false, redLit i x true])
      (encList encCNF) (encList encNat) :=
    flatMapWithInput (unary_range' (length_list encCNF)) hRedLitsMid
  exact listAppend' hRedInsts hRedLits

private theorem computableInPolyTime_satList_blue :
    ComputableInPolyTime
      (fun l : List (CNF ℕ) =>
        blueSel ::
          (((List.range (l.headD []).length).map blueClause ++
              (List.range (l.headD []).vars.length).map blueVar) ++
            (List.range (l.headD []).vars.length).flatMap fun x =>
              (List.range (Nat.log 2 l.length + 1)).flatMap fun p =>
                [blueCheck x p false, blueCheck x p true]))
      (encList encCNF) (encList encNat) := by
  have hm : ComputableInPolyTime (fun l : List (CNF ℕ) => (l.headD []).length)
      (encList encCNF) encUnary :=
    (SAT.computableInPolyTime_length id').comp' (headD (encA := encCNF) [])
  have hBlueClauses : ComputableInPolyTime
      (fun l : List (CNF ℕ) => (List.range (l.headD []).length).map blueClause)
      (encList encCNF) (encList encNat) :=
    (map computableInPolyTime_blueClause).comp' (unary_range' hm)
  have hBlueVars : ComputableInPolyTime
      (fun l : List (CNF ℕ) => (List.range (l.headD []).vars.length).map blueVar)
      (encList encCNF) (encList encNat) :=
    (map computableInPolyTime_blueVar).comp' (unary_range' computableInPolyTime_headVarsLen)
  have hBlueChecksInner : ComputableInPolyTime
      (fun p : (List (CNF ℕ) × ℕ) × ℕ => [blueCheck p.1.2 p.2 false, blueCheck p.1.2 p.2 true])
      (encPair (encPair (encList encCNF) encUnary) encUnary) (encList encNat) := by
    have hx : ComputableInPolyTime (fun p : (List (CNF ℕ) × ℕ) × ℕ => p.1.2)
        (encPair (encPair (encList encCNF) encUnary) encUnary) encUnary :=
      (snd (encList encCNF) encUnary).comp' (fst (encPair (encList encCNF) encUnary) encUnary)
    have hp : ComputableInPolyTime (fun p : (List (CNF ℕ) × ℕ) × ℕ => p.2)
        (encPair (encPair (encList encCNF) encUnary) encUnary) encUnary :=
      snd (encPair (encList encCNF) encUnary) encUnary
    exact cons' (computableInPolyTime_blueCheck_comp hx hp (const false))
      (cons' (computableInPolyTime_blueCheck_comp hx hp (const true)) (const []))
  have hBlueChecksMid : ComputableInPolyTime
      (fun p : List (CNF ℕ) × ℕ =>
        (List.range (Nat.log 2 p.1.length + 1)).flatMap fun q =>
          [blueCheck p.2 q false, blueCheck p.2 q true])
      (encPair (encList encCNF) encUnary) (encList encNat) :=
    flatMapWithInput
      (unary_range' (computableInPolyTime_logLenSucc.comp' (fst (encList encCNF) encUnary)))
      hBlueChecksInner
  have hBlueChecks : ComputableInPolyTime
      (fun l : List (CNF ℕ) => (List.range (l.headD []).vars.length).flatMap fun x =>
        (List.range (Nat.log 2 l.length + 1)).flatMap fun p =>
          [blueCheck x p false, blueCheck x p true])
      (encList encCNF) (encList encNat) :=
    flatMapWithInput (unary_range' computableInPolyTime_headVarsLen) hBlueChecksMid
  exact cons' (const blueSel) (listAppend' (listAppend' hBlueClauses hBlueVars) hBlueChecks)

private theorem computableInPolyTime_satList_instEdges :
    ComputableInPolyTime
      (fun l : List (CNF ℕ) => (List.range l.length).flatMap fun i =>
        (redInst i, blueSel) ::
          (List.range (l.headD []).vars.length).flatMap fun x =>
            (List.range (Nat.log 2 l.length + 1)).map fun p =>
              (redInst i, blueCheck x p (natBit i p)))
      (encList encCNF) (encList (encPair encNat encNat)) := by
  have hLeaf : ComputableInPolyTime
      (fun q : ((List (CNF ℕ) × ℕ) × ℕ) × ℕ =>
        (redInst q.1.1.2, blueCheck q.1.2 q.2 (natBit q.1.1.2 q.2)))
      (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encUnary)
      (encPair encNat encNat) := by
    have hi : ComputableInPolyTime (fun q : ((List (CNF ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2)
        (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encUnary) encUnary :=
      (snd (encList encCNF) encUnary).comp'
        ((fst (encPair (encList encCNF) encUnary) encUnary).comp'
          (fst (encPair (encPair (encList encCNF) encUnary) encUnary) encUnary))
    have hx : ComputableInPolyTime (fun q : ((List (CNF ℕ) × ℕ) × ℕ) × ℕ => q.1.2)
        (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encUnary) encUnary :=
      (snd (encPair (encList encCNF) encUnary) encUnary).comp'
        (fst (encPair (encPair (encList encCNF) encUnary) encUnary) encUnary)
    have hp : ComputableInPolyTime (fun q : ((List (CNF ℕ) × ℕ) × ℕ) × ℕ => q.2)
        (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encUnary) encUnary :=
      snd (encPair (encPair (encList encCNF) encUnary) encUnary) encUnary
    have hbit : ComputableInPolyTime (fun q : ((List (CNF ℕ) × ℕ) × ℕ) × ℕ => natBit q.1.1.2 q.2)
        (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encUnary) encBool :=
      computableInPolyTime_natBit_comp hi hp
    exact (computableInPolyTime_redInst_comp hi).prod
      (computableInPolyTime_blueCheck_comp hx hp hbit)
  have hMid : ComputableInPolyTime
      (fun q : (List (CNF ℕ) × ℕ) × ℕ =>
        (List.range (Nat.log 2 q.1.1.length + 1)).map fun p =>
          (redInst q.1.2, blueCheck q.2 p (natBit q.1.2 p)))
      (encPair (encPair (encList encCNF) encUnary) encUnary) (encList (encPair encNat encNat)) :=
    mapWithInput
      (unary_range' (computableInPolyTime_logLenSucc.comp' ((fst (encList encCNF) encUnary).comp'
        (fst (encPair (encList encCNF) encUnary) encUnary)))) hLeaf
  have hOuter : ComputableInPolyTime
      (fun q : List (CNF ℕ) × ℕ =>
        (redInst q.2, blueSel) ::
          (List.range (q.1.headD []).vars.length).flatMap fun x =>
            (List.range (Nat.log 2 q.1.length + 1)).map fun p =>
              (redInst q.2, blueCheck x p (natBit q.2 p)))
      (encPair (encList encCNF) encUnary) (encList (encPair encNat encNat)) :=
    cons' ((computableInPolyTime_redInst_comp (snd (encList encCNF) encUnary)).prod (const blueSel))
      (flatMapWithInput
        (unary_range' (computableInPolyTime_headVarsLen.comp' (fst (encList encCNF) encUnary)))
        hMid)
  exact flatMapWithInput (unary_range' (length_list encCNF)) hOuter

private theorem computableInPolyTime_satList_litEdges :
    ComputableInPolyTime
      (fun l : List (CNF ℕ) => (List.range l.length).flatMap fun i =>
        (List.range (l.headD []).vars.length).flatMap fun x =>
          [false, true].flatMap fun v =>
            (redLit i x v, blueVar x) ::
              (List.range (Nat.log 2 l.length + 1)).map fun p =>
                (redLit i x v, blueCheck x p (!(natBit i p))))
      (encList encCNF) (encList (encPair encNat encNat)) := by
  have hi1 : ComputableInPolyTime (fun q : ((List (CNF ℕ) × ℕ) × ℕ) × Bool => q.1.1.2)
      (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encBool) encUnary :=
    (snd (encList encCNF) encUnary).comp'
      ((fst (encPair (encList encCNF) encUnary) encUnary).comp'
        (fst (encPair (encPair (encList encCNF) encUnary) encUnary) encBool))
  have hx1 : ComputableInPolyTime (fun q : ((List (CNF ℕ) × ℕ) × ℕ) × Bool => q.1.2)
      (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encBool) encUnary :=
    (snd (encPair (encList encCNF) encUnary) encUnary).comp'
      (fst (encPair (encPair (encList encCNF) encUnary) encUnary) encBool)
  have hv1 : ComputableInPolyTime (fun q : ((List (CNF ℕ) × ℕ) × ℕ) × Bool => q.2)
      (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encBool) encBool :=
    snd (encPair (encPair (encList encCNF) encUnary) encUnary) encBool
  have hLeaf : ComputableInPolyTime
      (fun q : (((List (CNF ℕ) × ℕ) × ℕ) × Bool) × ℕ =>
        (redLit q.1.1.1.2 q.1.1.2 q.1.2, blueCheck q.1.1.2 q.2 (!(natBit q.1.1.1.2 q.2))))
      (encPair (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encBool) encUnary)
      (encPair encNat encNat) := by
    have hi2 : ComputableInPolyTime
        (fun q : (((List (CNF ℕ) × ℕ) × ℕ) × Bool) × ℕ => q.1.1.1.2)
        (encPair (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encBool) encUnary)
        encUnary :=
      hi1.comp'
        (fst (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encBool) encUnary)
    have hx2 : ComputableInPolyTime
        (fun q : (((List (CNF ℕ) × ℕ) × ℕ) × Bool) × ℕ => q.1.1.2)
        (encPair (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encBool) encUnary)
        encUnary :=
      hx1.comp'
        (fst (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encBool) encUnary)
    have hv2 : ComputableInPolyTime
        (fun q : (((List (CNF ℕ) × ℕ) × ℕ) × Bool) × ℕ => q.1.2)
        (encPair (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encBool) encUnary)
        encBool :=
      hv1.comp'
        (fst (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encBool) encUnary)
    have hp2 : ComputableInPolyTime
        (fun q : (((List (CNF ℕ) × ℕ) × ℕ) × Bool) × ℕ => q.2)
        (encPair (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encBool) encUnary)
        encUnary :=
      snd (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encBool) encUnary
    have hbit : ComputableInPolyTime
        (fun q : (((List (CNF ℕ) × ℕ) × ℕ) × Bool) × ℕ => !(natBit q.1.1.1.2 q.2))
        (encPair (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encBool) encUnary)
        encBool :=
      bool_not.comp' (computableInPolyTime_natBit_comp hi2 hp2)
    exact (computableInPolyTime_redLit_comp hi2 hx2 hv2).prod
      (computableInPolyTime_blueCheck_comp hx2 hp2 hbit)
  have hBool : ComputableInPolyTime
      (fun q : ((List (CNF ℕ) × ℕ) × ℕ) × Bool =>
        (redLit q.1.1.2 q.1.2 q.2, blueVar q.1.2) ::
          (List.range (Nat.log 2 q.1.1.1.length + 1)).map fun p =>
            (redLit q.1.1.2 q.1.2 q.2, blueCheck q.1.2 p (!(natBit q.1.1.2 p))))
      (encPair (encPair (encPair (encList encCNF) encUnary) encUnary) encBool)
      (encList (encPair encNat encNat)) :=
    cons' ((computableInPolyTime_redLit_comp hi1 hx1 hv1).prod
        (computableInPolyTime_blueVar_comp hx1))
      (mapWithInput
        (unary_range' (computableInPolyTime_logLenSucc.comp' ((fst (encList encCNF) encUnary).comp'
          ((fst (encPair (encList encCNF) encUnary) encUnary).comp'
            (fst (encPair (encPair (encList encCNF) encUnary) encUnary) encBool)))))
        hLeaf)
  have hMid : ComputableInPolyTime
      (fun q : (List (CNF ℕ) × ℕ) × ℕ =>
        [false, true].flatMap fun v =>
          (redLit q.1.2 q.2 v, blueVar q.2) ::
            (List.range (Nat.log 2 q.1.1.length + 1)).map fun p =>
              (redLit q.1.2 q.2 v, blueCheck q.2 p (!(natBit q.1.2 p))))
      (encPair (encPair (encList encCNF) encUnary) encUnary) (encList (encPair encNat encNat)) :=
    flatMapWithInput (encA := encBool) (const [false, true]) hBool
  have hOuter : ComputableInPolyTime
      (fun q : List (CNF ℕ) × ℕ =>
        (List.range (q.1.headD []).vars.length).flatMap fun x =>
          [false, true].flatMap fun v =>
            (redLit q.2 x v, blueVar x) ::
              (List.range (Nat.log 2 q.1.length + 1)).map fun p =>
                (redLit q.2 x v, blueCheck x p (!(natBit q.2 p))))
      (encPair (encList encCNF) encUnary) (encList (encPair encNat encNat)) :=
    flatMapWithInput
      (unary_range' (computableInPolyTime_headVarsLen.comp' (fst (encList encCNF) encUnary)))
      hMid
  exact flatMapWithInput (unary_range' (length_list encCNF)) hOuter

private theorem computableInPolyTime_satList_clauseEdges :
    ComputableInPolyTime
      (fun l : List (CNF ℕ) => l.zipIdx.flatMap fun p =>
        p.1.compact.zipIdx.flatMap fun c =>
          c.1.map fun lit => (redLit p.2 lit.1 lit.2, blueClause c.2))
      (encList encCNF) (encList (encPair encNat encNat)) := by
  have hLeaf : ComputableInPolyTime
      (fun q : ((List (CNF ℕ) × (CNF ℕ × ℕ)) × (List (Literal ℕ) × ℕ)) × Literal ℕ =>
        (redLit q.1.1.2.2 q.2.1 q.2.2, blueClause q.1.2.2))
      (encPair (encPair (encPair (encList encCNF) (encPair encCNF encUnary))
        (encPair (encList (encPair encUnary encBool)) encUnary)) (encPair encUnary encBool))
      (encPair encNat encNat) := by
    have hi : ComputableInPolyTime
        (fun q : ((List (CNF ℕ) × (CNF ℕ × ℕ)) × (List (Literal ℕ) × ℕ)) × Literal ℕ => q.1.1.2.2)
        (encPair (encPair (encPair (encList encCNF) (encPair encCNF encUnary))
          (encPair (encList (encPair encUnary encBool)) encUnary)) (encPair encUnary encBool))
        encUnary :=
      (snd encCNF encUnary).comp
        ((snd (encList encCNF) (encPair encCNF encUnary)).comp
          ((fst (encPair (encList encCNF) (encPair encCNF encUnary))
              (encPair (encList (encPair encUnary encBool)) encUnary)).comp
            (fst (encPair (encPair (encList encCNF) (encPair encCNF encUnary))
              (encPair (encList (encPair encUnary encBool)) encUnary))
              (encPair encUnary encBool))))
    have hci : ComputableInPolyTime
        (fun q : ((List (CNF ℕ) × (CNF ℕ × ℕ)) × (List (Literal ℕ) × ℕ)) × Literal ℕ => q.1.2.2)
        (encPair (encPair (encPair (encList encCNF) (encPair encCNF encUnary))
          (encPair (encList (encPair encUnary encBool)) encUnary)) (encPair encUnary encBool))
        encUnary :=
      (snd (encList (encPair encUnary encBool)) encUnary).comp
        ((snd (encPair (encList encCNF) (encPair encCNF encUnary))
            (encPair (encList (encPair encUnary encBool)) encUnary)).comp
          (fst (encPair (encPair (encList encCNF) (encPair encCNF encUnary))
            (encPair (encList (encPair encUnary encBool)) encUnary))
            (encPair encUnary encBool)))
    have hlit1 : ComputableInPolyTime
        (fun q : ((List (CNF ℕ) × (CNF ℕ × ℕ)) × (List (Literal ℕ) × ℕ)) × Literal ℕ => q.2.1)
        (encPair (encPair (encPair (encList encCNF) (encPair encCNF encUnary))
          (encPair (encList (encPair encUnary encBool)) encUnary)) (encPair encUnary encBool))
        encUnary :=
      (fst encUnary encBool).comp
        (snd (encPair (encPair (encList encCNF) (encPair encCNF encUnary))
          (encPair (encList (encPair encUnary encBool)) encUnary)) (encPair encUnary encBool))
    have hlit2 : ComputableInPolyTime
        (fun q : ((List (CNF ℕ) × (CNF ℕ × ℕ)) × (List (Literal ℕ) × ℕ)) × Literal ℕ => q.2.2)
        (encPair (encPair (encPair (encList encCNF) (encPair encCNF encUnary))
          (encPair (encList (encPair encUnary encBool)) encUnary)) (encPair encUnary encBool))
        encBool :=
      (snd encUnary encBool).comp
        (snd (encPair (encPair (encList encCNF) (encPair encCNF encUnary))
          (encPair (encList (encPair encUnary encBool)) encUnary)) (encPair encUnary encBool))
    exact (computableInPolyTime_redLit.comp ((hi.prod hlit1).prod hlit2)).prod
      (computableInPolyTime_blueClause.comp hci)
  have hMid : ComputableInPolyTime
      (fun q : (List (CNF ℕ) × (CNF ℕ × ℕ)) × (List (Literal ℕ) × ℕ) =>
        q.2.1.map fun lit => (redLit q.1.2.2 lit.1 lit.2, blueClause q.2.2))
      (encPair (encPair (encList encCNF) (encPair encCNF encUnary))
        (encPair (encList (encPair encUnary encBool)) encUnary))
      (encList (encPair encNat encNat)) :=
    mapWithInput ((fst (encList (encPair encUnary encBool)) encUnary).comp
      (snd (encPair (encList encCNF) (encPair encCNF encUnary))
        (encPair (encList (encPair encUnary encBool)) encUnary))) hLeaf
  have hOuter : ComputableInPolyTime
      (fun q : List (CNF ℕ) × (CNF ℕ × ℕ) =>
        q.2.1.compact.zipIdx.flatMap fun c =>
          c.1.map fun lit => (redLit q.2.2 lit.1 lit.2, blueClause c.2))
      (encPair (encList encCNF) (encPair encCNF encUnary)) (encList (encPair encNat encNat)) :=
    flatMapWithInput
      ((zipIdx (encList (encPair encUnary encBool))).comp
        ((CNF.isPolyTime_compact encNat).comp
          ((fst encCNF encUnary).comp (snd (encList encCNF) (encPair encCNF encUnary))))) hMid
  exact flatMapWithInput (zipIdx encCNF) hOuter

/-- `satListToRBDS` is computable in polynomial time. -/
theorem computableInPolyTime_satListToRBDS :
    ComputableInPolyTime satListToRBDS (encList encCNF) encRBDS := by
  have hn : ComputableInPolyTime (fun l : List (CNF ℕ) => (l.headD []).vars.length)
      (encList encCNF) encUnary :=
    (SAT.computableInPolyTime_vars_length id').comp (headD (encA := encCNF) [])
  have hK : ComputableInPolyTime (fun l : List (CNF ℕ) => (l.headD []).vars.length + 1)
      (encList encCNF) encNat :=
    unary_to_binary.comp (unary_add.comp (hn.prod (const 1)))
  unfold satListToRBDS
  exact encRBDS_mk_polyTime
    computableInPolyTime_satList_red
    computableInPolyTime_satList_blue
    (listAppend'
      (listAppend' computableInPolyTime_satList_instEdges computableInPolyTime_satList_litEdges)
      computableInPolyTime_satList_clauseEdges)
    hK

/-- Correctness of the OR-cross-composition `satListToRBDS`: on any nonempty list `l` of CNF
formulas having identical variable-occurrence counts and clause counts, `satListToRBDS l ∈ RBDS`
if and only if some formula in `l` is satisfiable. -/
theorem satListToRBDS_mem_iff {l : List (CNF ℕ)} (hl : l ≠ [])
    (hkey : ∀ φ ∈ l, ∀ ψ ∈ l, φ.vars.length = ψ.vars.length ∧ φ.length = ψ.length) :
    satListToRBDS l ∈ RBDS ↔ ∃ φ ∈ l, φ ∈ SAT := by
  classical
  obtain ⟨φ₀, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  set L := φ₀ :: l'
  set n := φ₀.vars.length
  set m := φ₀.length
  set t := L.length
  set d := Nat.log 2 t + 1
  have ht_pos : 0 < t := by simp [t, L]
  have ht_lt : t < 2 ^ d := Nat.lt_pow_succ_log_self (by omega) t
  have hsame : ∀ φ ∈ L, φ.vars.length = n ∧ φ.length = m := fun φ hφ =>
    hkey φ hφ φ₀ List.mem_cons_self
  have hhead : L.headD [] = φ₀ := rfl
  -- Membership characterizations for vertices and edges of `satListToRBDS L`
  have hmem_red : ∀ r, r ∈ (satListToRBDS L).red ↔
      (∃ i < t, r = redInst i) ∨
      (∃ i < t, ∃ x < n, ∃ v : Bool, r = redLit i x v) := by
    intro r
    simp only [satListToRBDS, hhead, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, x, hx, rfl | rfl⟩)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨i, hi, x, hx, false, rfl⟩
      · exact Or.inr ⟨i, hi, x, hx, true, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, x, hx, v, rfl⟩)
      · exact Or.inl ⟨i, hi, rfl⟩
      · cases v
        · exact Or.inr ⟨i, hi, x, hx, Or.inl rfl⟩
        · exact Or.inr ⟨i, hi, x, hx, Or.inr rfl⟩
  have hmem_blue : ∀ b, b ∈ (satListToRBDS L).blue ↔
      b = blueSel ∨ (∃ c < m, b = blueClause c) ∨ (∃ x < n, b = blueVar x) ∨
      (∃ x < n, ∃ p < d, ∃ bit : Bool, b = blueCheck x p bit) := by
    intro b
    simp only [satListToRBDS, hhead, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | ((⟨c, hc, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, p, hp, rfl | rfl⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨c, hc, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, hx, p, hp, false, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, hx, p, hp, true, rfl⟩))
    · rintro (rfl | ⟨c, hc, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, p, hp, bit, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl ⟨c, hc, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨x, hx, rfl⟩))
      · cases bit
        · exact Or.inr (Or.inr ⟨x, hx, p, hp, Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨x, hx, p, hp, Or.inr rfl⟩)
  have hmem_edge : ∀ r b, (r, b) ∈ (satListToRBDS L).edges ↔
      (∃ i < t, r = redInst i ∧ (b = blueSel ∨
        ∃ x < n, ∃ p < d, b = blueCheck x p (natBit i p))) ∨
      (∃ i < t, ∃ x < n, ∃ v : Bool, r = redLit i x v ∧
        (b = blueVar x ∨ ∃ p < d, b = blueCheck x p (!(natBit i p)))) ∨
      (∃ φ i, L[i]? = some φ ∧ ∃ c ci, φ.compact[ci]? = some c ∧
        ∃ lit ∈ c, r = redLit i lit.1 lit.2 ∧ b = blueClause ci) := by
    intro r b
    simp only [satListToRBDS, hhead, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.mem_range, List.mem_map, Prod.mk.injEq, List.not_mem_nil, or_false,
      List.mem_zipIdx_iff_getElem?, Prod.exists]
    constructor
    · rintro ((⟨i, hi, ⟨rfl, rfl⟩ | ⟨x, hx, p, hp, rfl, rfl⟩⟩ |
        ⟨i, hi, x, hx, v, hv, ⟨rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩⟩) |
        ⟨φ, i, hφ, c, ci, hc, a, b₁, hlit, rfl, rfl⟩)
      · exact Or.inl ⟨i, hi, rfl, Or.inl rfl⟩
      · exact Or.inl ⟨i, hi, rfl, Or.inr ⟨x, hx, p, hp, rfl⟩⟩
      · exact Or.inr (Or.inl ⟨i, hi, x, hx, v, rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨i, hi, x, hx, v, rfl, Or.inr ⟨p, hp, rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨φ, i, hφ, c, ci, hc, a, b₁, hlit, rfl, rfl⟩)
    · rintro (⟨i, hi, rfl, rfl | ⟨x, hx, p, hp, rfl⟩⟩ |
        ⟨i, hi, x, hx, v, rfl, rfl | ⟨p, hp, rfl⟩⟩ |
        ⟨φ, i, hφ, c, ci, hc, a, b₁, hlit, rfl, rfl⟩)
      · exact Or.inl (Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩)
      · exact Or.inl (Or.inl ⟨i, hi, Or.inr ⟨x, hx, p, hp, rfl, rfl⟩⟩)
      · exact Or.inl (Or.inr ⟨i, hi, x, hx, v, by cases v <;> simp, Or.inl ⟨rfl, rfl⟩⟩)
      · exact Or.inl (Or.inr ⟨i, hi, x, hx, v, by cases v <;> simp, Or.inr ⟨p, hp, rfl, rfl⟩⟩)
      · exact Or.inr ⟨φ, i, hφ, c, ci, hc, a, b₁, hlit, rfl, rfl⟩
  constructor
  · -- Backward direction: RBDS solution of size ≤ n + 1 yields a satisfiable `φ ∈ L`.
    rintro ⟨S, hSR, hcard, hdom⟩
    -- Define the `n + 1` pairwise-separating blue targets (`blueSel`, `blueVar x`).
    have hsel_dom : ∃ i < t, redInst i ∈ S := by
      obtain ⟨r, hrS, hrb⟩ := hdom blueSel ((hmem_blue blueSel).2 (Or.inl rfl))
      rcases (hmem_edge r blueSel).1 hrb with ⟨i, hi, rfl, -⟩ |
        ⟨_, _, x, _, _, _, h1 | ⟨p, _, h2⟩⟩ | ⟨_, _, _, _, ci, _, _, _, _, h3⟩
      · exact ⟨i, hi, hrS⟩
      · exact absurd h1 (blueSel_ne_blueVar x)
      · exact absurd h2 (blueSel_ne_blueCheck x p _)
      · exact absurd h3 (blueSel_ne_blueClause ci)
    obtain ⟨i₀, hi₀, hi₀S⟩ := hsel_dom
    have hvar_dom : ∀ x < n, ∃ j < t, ∃ v : Bool, redLit j x v ∈ S := by
      intro x hx
      obtain ⟨r, hrS, hrb⟩ := hdom (blueVar x)
        ((hmem_blue _).2 (Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩))))
      rcases (hmem_edge r (blueVar x)).1 hrb with ⟨_, _, _, h1 | ⟨y, _, p, _, h2⟩⟩ |
        ⟨j, hj, y, _, v, rfl, h1 | ⟨p, _, h2⟩⟩ | ⟨_, _, _, _, ci, _, _, _, _, h3⟩
      · exact absurd h1 (blueSel_ne_blueVar x).symm
      · exact absurd h2 (blueVar_ne_blueCheck x y p _)
      · obtain rfl := blueVar_injective h1
        exact ⟨j, hj, v, hrS⟩
      · exact absurd h2 (blueVar_ne_blueCheck x y p _)
      · exact absurd h3 (blueClause_ne_blueVar ci x).symm
    choose j_of hj_lt v_of hlitS using hvar_dom
    -- Form the subset `T ⊆ S` of size `n + 1` from `redInst i₀` and `redLit (j x) x (v x)`.
    let litFinset : Finset ℕ := (Finset.univ : Finset (Fin n)).image
      (fun x : Fin n => redLit (j_of x.1 x.2) x.1 (v_of x.1 x.2))
    have hlit_card : litFinset.card = n := by
      rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (redLit_injective hab).2.1),
        Finset.card_fin]
    have hi₀_not_lit : redInst i₀ ∉ litFinset := by
      intro hmem
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hmem
      exact redInst_ne_redLit i₀ (j_of x.1 x.2) x.1 (v_of x.1 x.2) hx.symm
    let T : Finset ℕ := insert (redInst i₀) litFinset
    have hT_sub : T ⊆ S := by
      intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hrl
      · exact hi₀S
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hrl
        exact hlitS x.1 x.2
    have hT_card : T.card = n + 1 := by
      rw [Finset.card_insert_of_notMem hi₀_not_lit, hlit_card]
    have hS_eq : S = T :=
      (Finset.eq_of_subset_of_card_le hT_sub (by change S.card ≤ n + 1 at hcard; omega)).symm
    -- Every `j_of x` must equal `i₀` via the bit-check blue vertices!
    have hj_eq : ∀ x (hx : x < n), j_of x hx = i₀ := by
      intro x hx
      apply eq_of_natBit_eq ((hj_lt x hx).trans ht_lt) (hi₀.trans ht_lt)
      intro p hp
      let target := blueCheck x p (!(natBit i₀ p))
      obtain ⟨r, hrS, hrb⟩ := hdom target
        ((hmem_blue target).2 (Or.inr (Or.inr (Or.inr ⟨x, hx, p, hp, !(natBit i₀ p), rfl⟩))))
      rw [hS_eq] at hrS
      rcases Finset.mem_insert.1 hrS with rfl | hrl
      · -- `redInst i₀` cannot dominate `blueCheck x p (!(natBit i₀ p))`
        rcases (hmem_edge (redInst i₀) target).1 hrb with
          ⟨i, _, hi_eq, h1 | ⟨y, _, q, _, h2⟩⟩ |
          ⟨_, _, _, _, _, hne, -⟩ | ⟨_, _, _, _, _, _, _, _, hne, -⟩
        · exact absurd h1 (blueSel_ne_blueCheck x p _).symm
        · obtain rfl := redInst_injective hi_eq
          obtain ⟨-, rfl, hbit⟩ := blueCheck_injective h2
          cases natBit i₀ p <;> simp at hbit
        · exact absurd hne (redInst_ne_redLit _ _ _ _)
        · exact absurd hne (redInst_ne_redLit _ _ _ _)
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hrl
        rcases (hmem_edge _ target).1 hrb with
          ⟨_, _, hne, -⟩ |
          ⟨i, _, z, _, v, heq, h1 | ⟨q, _, h2⟩⟩ |
          ⟨_, _, _, _, ci, _, _, _, _, h3⟩
        · exact absurd hne.symm (redInst_ne_redLit _ _ _ _)
        · obtain ⟨rfl, rfl, rfl⟩ := redLit_injective heq
          exact absurd h1 (blueVar_ne_blueCheck _ _ _ _).symm
        · obtain ⟨rfl, rfl, rfl⟩ := redLit_injective heq
          obtain ⟨rfl, rfl, hbit⟩ := blueCheck_injective h2
          cases h1 : natBit (j_of y.1 y.2) p <;> cases h2 : natBit i₀ p <;> simp_all
        · exact absurd h3 (blueClause_ne_blueCheck ci x p _).symm
    -- Now extract the formula `φ = L[i₀]` and show `φ.compact` is satisfied by `x ↦ v_of x`.
    set φ := L[i₀]
    have hφ_get : L[i₀]? = some φ := List.getElem?_eq_getElem hi₀
    have hφ_mem : φ ∈ L := List.mem_of_getElem? hφ_get
    have hφ_len : φ.compact.length = m := by
      rw [CNF.length_compact]
      exact (hsame φ hφ_mem).2
    refine ⟨φ, hφ_mem, (CNF.satisfiable_compact φ).1 ?_⟩
    let σ : ℕ → Bool := fun x => if hx : x < n then v_of x hx else false
    refine ⟨σ, (CNF.eval_eq_true_iff σ φ.compact).2 fun c hc => ?_⟩
    obtain ⟨ci, hci_lt, rfl⟩ := List.mem_iff_getElem.1 hc
    have hci_m : ci < m := hφ_len ▸ hci_lt
    obtain ⟨r, hrS, hrb⟩ := hdom (blueClause ci)
      ((hmem_blue _).2 (Or.inr (Or.inl ⟨ci, hci_m, rfl⟩)))
    rw [hS_eq] at hrS
    rcases Finset.mem_insert.1 hrS with rfl | hrl
    · rcases (hmem_edge (redInst i₀) (blueClause ci)).1 hrb with
        ⟨_, _, _, h1 | ⟨x, _, p, _, h2⟩⟩ |
        ⟨_, _, _, _, _, hne, -⟩ | ⟨_, _, _, _, _, _, _, _, hne, -⟩
      · exact absurd h1 (blueSel_ne_blueClause ci).symm
      · exact absurd h2 (blueClause_ne_blueCheck ci x p _)
      · exact absurd hne (redInst_ne_redLit _ _ _ _)
      · exact absurd hne (redInst_ne_redLit _ _ _ _)
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hrl
      rcases (hmem_edge _ (blueClause ci)).1 hrb with
        ⟨_, _, hne, -⟩ |
        ⟨_, _, y, _, _, _, h1 | ⟨p, _, h2⟩⟩ |
        ⟨φ', i', hφ', c', ci', hc', lit, hlit, heq, hci_eq⟩
      · exact absurd hne.symm (redInst_ne_redLit _ _ _ _)
      · exact absurd h1 (blueClause_ne_blueVar ci y)
      · exact absurd h2 (blueClause_ne_blueCheck ci y p _)
      · obtain ⟨hi_eq, hx_eq, hv_eq⟩ := redLit_injective heq
        obtain rfl := blueClause_injective hci_eq
        have hi' : i' = i₀ := hi_eq.symm.trans (hj_eq x.1 x.2)
        subst hi'
        have hφ_eq : φ' = φ := Option.some_injective _ (hφ'.symm.trans hφ_get)
        subst hφ_eq
        have hc_eq : c' = φ.compact[ci] := Option.some_injective _
          (hc'.symm.trans (List.getElem?_eq_getElem hci_lt))
        subst hc_eq
        rw [Clause.eval_eq_true_iff]
        refine ⟨lit, hlit, ?_⟩
        simp only [σ, ← hx_eq, x.2, ↓reduceDIte, hv_eq]
  · -- Forward direction: some `φ ∈ L` is satisfiable → construct RBDS solution of size `n + 1`.
    rintro ⟨φ, hφL, hφSat⟩
    obtain ⟨i, hi_get⟩ := List.mem_iff_getElem?.1 hφL
    have hi_lt : i < t := (List.getElem?_eq_some_iff.1 hi_get).1
    obtain ⟨σ, hσ⟩ := (CNF.satisfiable_compact φ).2 hφSat
    let S : Finset ℕ := insert (redInst i)
      ((Finset.univ : Finset (Fin n)).image fun x : Fin n => redLit i x.1 (σ x.1))
    refine ⟨S, ?_, ?_, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hrl
      · exact (hmem_red _).2 (Or.inl ⟨i, hi_lt, rfl⟩)
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hrl
        exact (hmem_red _).2 (Or.inr ⟨i, hi_lt, x.1, x.2, σ x.1, rfl⟩)
    · change S.card ≤ n + 1
      calc S.card ≤ ((Finset.univ : Finset (Fin n)).image _).card + 1 := Finset.card_insert_le _ _
        _ ≤ (Finset.univ : Finset (Fin n)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = n + 1 := by rw [Finset.card_fin]
    · intro b hb
      rcases (hmem_blue b).1 hb with rfl | ⟨ci, hci, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, p, hp, bit, rfl⟩
      · exact ⟨redInst i, Finset.mem_insert_self _ _,
          (hmem_edge _ _).2 (Or.inl ⟨i, hi_lt, rfl, Or.inl rfl⟩)⟩
      · have hci' : ci < φ.compact.length := by
          rw [CNF.length_compact, (hsame φ hφL).2]; exact hci
        have hceval := (CNF.eval_eq_true_iff σ φ.compact).1 hσ _ (List.getElem_mem hci')
        obtain ⟨lit, hlit, hval⟩ := (Clause.eval_eq_true_iff σ _).1 hceval
        have hlit_lt : lit.1 < n := by
          rw [← (hsame φ hφL).1]
          exact CNF.mem_vars_compact_lt φ
            (List.mem_map.2 ⟨lit, List.mem_flatten.2 ⟨_, List.getElem_mem hci', hlit⟩, rfl⟩)
        refine ⟨redLit i lit.1 (σ lit.1),
          Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨lit.1, hlit_lt⟩, Finset.mem_univ _, rfl⟩),
          (hmem_edge _ _).2 (Or.inr (Or.inr ⟨φ, i, hi_get, φ.compact[ci], ci,
            List.getElem?_eq_getElem hci', lit, hlit, ?_, rfl⟩))⟩
        rw [hval]
      · exact ⟨redLit i x (σ x),
          Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩),
          (hmem_edge _ _).2 (Or.inr (Or.inl ⟨i, hi_lt, x, hx, σ x, rfl, Or.inl rfl⟩))⟩
      · by_cases hbit : bit = natBit i p
        · subst hbit
          exact ⟨redInst i, Finset.mem_insert_self _ _,
            (hmem_edge _ _).2 (Or.inl ⟨i, hi_lt, rfl, Or.inr ⟨x, hx, p, hp, rfl⟩⟩)⟩
        · have hnot : bit = !(natBit i p) := by
            cases bit <;> cases hb : natBit i p <;> simp_all
          subst hnot
          exact ⟨redLit i x (σ x),
            Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩),
            (hmem_edge _ _).2 (Or.inr (Or.inl ⟨i, hi_lt, x, hx, σ x, rfl, Or.inr ⟨p, hp, rfl⟩⟩))⟩

/-- **`SAT` OR-cross-composes into `(RBDS, RBDSParam)`**: every nonempty list of CNF formulas with
the same variable-occurrence and clause counts maps to an `RBDSInstance` with parameter
`|B| + k ≤ poly(max_len + log₂ |l|)`. -/
theorem SAT_orCrossComposes_RBDS :
    ORCrossComposes encCNF SAT encRBDS RBDSParam RBDS := by
  refine ⟨fun p => decide (satKey p.1 = satKey p.2), satListToRBDS,
    fun s => 2 * s * s + 5 * s + 3,
    IsPolyEquivalence.of_key computableInPolyTime_satKey,
    by fun_prop,
    computableInPolyTime_satListToRBDS,
    fun l hl hrel => satListToRBDS_mem_iff hl fun φ hφ ψ hψ =>
      satKey_injective (of_decide_eq_true (hrel φ hφ ψ hψ)),
    fun N l hl _ hlen => ?_⟩
  obtain ⟨φ₀, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  have hhead : (φ₀ :: l').headD [] = φ₀ := rfl
  have hn : φ₀.vars.length ≤ N :=
    (SAT.length_vars_le φ₀).trans (hlen φ₀ List.mem_cons_self)
  have hm : φ₀.length ≤ N :=
    (length_le_length_encList _ φ₀).trans (hlen φ₀ List.mem_cons_self)
  have hblue_len : (satListToRBDS (φ₀ :: l')).blue.length =
      1 + φ₀.length + φ₀.vars.length +
        2 * (φ₀.vars.length * (Nat.log 2 (φ₀ :: l').length + 1)) := by
    simp only [satListToRBDS, hhead, List.length_cons, List.length_nil, List.length_append,
      List.length_map, List.length_range, List.length_flatMap, List.map_const', List.sum_replicate,
      smul_eq_mul]
    ring
  have hcard_le : (satListToRBDS (φ₀ :: l')).blue.toFinset.card ≤
      (satListToRBDS (φ₀ :: l')).blue.length := List.toFinset_card_le _
  have hk_eq : (satListToRBDS (φ₀ :: l')).k = φ₀.vars.length + 1 := by
    simp [satListToRBDS]
  unfold RBDSParam
  rw [hk_eq]
  set s := N + Nat.log 2 (φ₀ :: l').length with hs
  have hmul : φ₀.vars.length * (Nat.log 2 (φ₀ :: l').length + 1) ≤ s * (s + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **`RBDS` is `NP`-hard**, obtained by specializing `satListToRBDS` to singleton lists `[φ]`. -/
theorem RBDS_npHard : NPHard encRBDS RBDS := by
  have hred : PolyTimeReducible encCNF encRBDS SAT RBDS := by
    refine ⟨fun φ => satListToRBDS [φ], ?_, fun φ => ?_⟩
    · exact computableInPolyTime_satListToRBDS.comp (cons' id' (const []))
    · have h := satListToRBDS_mem_iff (l := [φ]) (by simp) (by simp)
      simpa using h.symm
  exact CookLevin.SAT_npComplete.2.trans hred

/-- **Proposition `prop:rbds-npc`** (`arXiv:2201.03820`, `main.tex:520–521`, Corollary 19.6 of
Fomin et al.): if `RBDS` parameterized by `|B| + k` admits a polynomial compression, then
`coNP ⊆ NP/poly` for every encoding of instances. -/
theorem coNP_subset_NPPoly_of_hasPolyCompression_RBDS
    (h : HasPolyCompression encRBDS RBDSParam RBDS) {δ : Type} (encC : δ ↪ List Bool) :
    coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_orCrossComposes CookLevin.SAT_npComplete.2 SAT_orCrossComposes_RBDS h encC

/-- Equivalent `NP ⊆ coNP/poly` form of Proposition `prop:rbds-npc`. -/
theorem NP_subset_coNPPoly_of_hasPolyCompression_RBDS
    (h : HasPolyCompression encRBDS RBDSParam RBDS) {δ : Type} (encC : δ ↪ List Bool) :
    NP encC ⊆ coNPPoly encC :=
  NP_subset_coNPPoly_of_orCrossComposes CookLevin.SAT_npComplete.2 SAT_orCrossComposes_RBDS h encC

/-- Contrapositive form of Proposition `prop:rbds-npc`: unless `coNP ⊆ NP/poly`, `RBDS`
parameterized by `|B| + k` does not admit a polynomial compression. -/
theorem not_hasPolyCompression_RBDS {δ : Type} {encC : δ ↪ List Bool}
    (hcoNP : ¬coNP encC ⊆ NPPoly encC) :
    ¬HasPolyCompression encRBDS RBDSParam RBDS :=
  not_hasPolyCompression_of_orCrossComposes CookLevin.SAT_npComplete.2 SAT_orCrossComposes_RBDS
    hcoNP

end CrossComposition

end Papers.arxiv_2201_03820
