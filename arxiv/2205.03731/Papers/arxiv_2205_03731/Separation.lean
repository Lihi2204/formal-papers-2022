module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Liu, Yonglong Li, Pengfei Huang, Paul H.
   Siegel, "Rate-Constrained Shaping Codes for Finite-State Channels With Cost",
   arXiv:2205.03731 (v1), https://arxiv.org/abs/2205.03731v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03731.Equivalence

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Separation Theorems for Optimal Shaping Codes (`arXiv:2205.03731v1`, Section V.C)

This module formalizes Section V.C (`paper.tex:978-992`) of Liu–Li–Huang–Siegel
(`arXiv:2205.03731v1`):
1. Prefix-free bit-to-`q`-bit chunk packing (`nonemptyBits`, `padToChunks`,
   `isPrefixFreeCode_padToChunks`), sequential execution on a binary shaping code (`runWalkList`),
   existence of a closed irreducible terminal state component for any state-transition code
   (`exists_closedIrredStateSet_of_transitions`), and the concatenated finite-state shaping code
   `concatFSCode` together with its non-asymptotic modified-cost master bound
   (`concatFSCode_codeTotalCost_le`).
2. **Theorem 11** (`state::thm::separation_type2`: `separation_type2`): on any channel with no
   cost-0 cycle (`1 < λ(0)`), the minimum Type-II total cost `H₂(X) / S⋆` is achieved arbitrarily
   closely by concatenating an optimal prefix-free lossless block compressor `ψ` with an optimal
   binary Type-II shaping code `φ_sh` for `uniformSource Bool` (constructed via complete generalized
   Varn coding).
3. **Theorem 12** (`state::thm::separation_type1`: `separation_type1`, `separation_type1_diverse`):
   at any Type-I pair `(S, f)` (`0 ≤ S`, `0 < f`, `H(S) = H₂(X) / f`), both the minimum average
   cost `W(S)` and the target expansion factor `f` are achieved arbitrarily closely by concatenating
   an optimal prefix-free lossless block compressor `ψ` with an optimal binary Type-I shaping code
   `φ_sh` for `uniformSource Bool` at expansion factor `f' = f / H₂(X)`.
4. **Type-I-to-Type-II replacement remark** (`paper.tex:992`, `separation_type1_via_type2`): on the
   `S`-tilted modified channel `w'_S = modifiedCostChannel ch (maxentropicKernel ch S)`, we have
   `type2ExpStar w'_S = 1`, `maxentropicEntropyRate w'_S 1 = maxentropicEntropyRate ch S`, and
   `f⋆_{w'_S}(Bool) = f / H₂(X)`, so the binary Type-I shaper in Theorem 12 is equivalently an
   asymptotically optimal binary Type-II shaper on `w'_S` (and on `ch` itself at `S = S⋆` via
   `equivalence_type1to2`).
5. Concrete separation witnesses on `flashMemoryChannel` (`flashMemoryChannel_separation_witness`)
   for a non-uniform binary i.i.d. source (`(1/3, 2/3)`).

## Main declarations

- `nonemptyBits`, `padToChunks`, `isPrefixFreeCode_padToChunks`, `runWalkList`,
  `exists_closedIrredStateSet_of_transitions`, `concatFSCode`, `concatFSCode_codeTotalCost_le`.
- `separation_type2`, `separation_type1`, `separation_type1_diverse`,
  `modifiedChannel_type2_params`, `separation_type1_via_type2`,
  `flashMemoryChannel_separation_witness`.

## Source correspondence

- `paper.tex:978-992`: Section V.C, Theorem 11
  (`state::thm::separation_type2`), Theorem 12 (`state::thm::separation_type1`), and the
  Theorem 9 (`state::thm::equivalence_type1to2`) replacement remark.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03731

open Filter InformationTheory ProbabilityTheory TauCeti
open scoped BigOperators Matrix Topology

section BitChunkingAndConcatenation

/-- Replaces the empty bitstring `[]` with `[false]` while preserving every nonempty bitstring. -/
def nonemptyBits (bs : List Bool) : List Bool :=
  if bs.isEmpty then [false] else bs

lemma nonemptyBits_def (bs : List Bool) :
    nonemptyBits bs = if bs.isEmpty then [false] else bs := by
  simp only [nonemptyBits]

lemma nonemptyBits_eq_self {bs : List Bool} (hbs : bs ≠ []) : nonemptyBits bs = bs := by
  cases bs with
  | nil => exact False.elim (hbs rfl)
  | cons _ _ => simp [nonemptyBits]

lemma nonemptyBits_ne_nil (bs : List Bool) : nonemptyBits bs ≠ [] := by
  cases bs with
  | nil => simp [nonemptyBits]
  | cons _ _ => simp [nonemptyBits]

lemma length_nonemptyBits_pos (bs : List Bool) : 1 ≤ (nonemptyBits bs).length := by
  cases bs <;> simp [nonemptyBits]

/-- Packs a bitstring `bs` into `(bs.length + q - 1) / q` blocks of length `q` (`1 ≤ q`),
right-padding the final block with `false`. -/
def padToChunks (q : ℕ) (_hq : 1 ≤ q) (bs : List Bool) : List (Fin q → Bool) :=
  List.ofFn fun j : Fin ((bs.length + q - 1) / q) ↦
    fun i : Fin q ↦ bs.getD (j.1 * q + i.1) false

lemma padToChunks_def (q : ℕ) (hq : 1 ≤ q) (bs : List Bool) :
    padToChunks q hq bs = List.ofFn fun j : Fin ((bs.length + q - 1) / q) ↦
      fun i : Fin q ↦ bs.getD (j.1 * q + i.1) false := by
  simp only [padToChunks]

@[simp]
lemma padToChunks_length (q : ℕ) (hq : 1 ≤ q) (bs : List Bool) :
    (padToChunks q hq bs).length = (bs.length + q - 1) / q := by
  rw [padToChunks_def, List.length_ofFn]

lemma length_padToChunks_ge_one {q : ℕ} (hq : 1 ≤ q) {bs : List Bool} (hbs : bs ≠ []) :
    1 ≤ (padToChunks q hq bs).length := by
  rw [padToChunks_length]
  have hlen : 1 ≤ bs.length := List.length_pos_of_ne_nil hbs
  exact Nat.div_pos (by omega) hq

lemma padToChunks_ne_nil {q : ℕ} (hq : 1 ≤ q) {bs : List Bool} (hbs : bs ≠ []) :
    padToChunks q hq bs ≠ [] :=
  List.ne_nil_of_length_pos (length_padToChunks_ge_one hq hbs)

lemma length_le_padToChunks_mul {q : ℕ} (hq : 1 ≤ q) (bs : List Bool) :
    bs.length ≤ (padToChunks q hq bs).length * q := by
  rw [padToChunks_length]
  have hdm := Nat.div_add_mod (bs.length + q - 1) q
  have hml := Nat.mod_lt (bs.length + q - 1) (by omega : 0 < q)
  rw [Nat.mul_comm] at hdm
  omega

lemma padToChunks_nonemptyBits_length_real_le {q : ℕ} (hq : 1 ≤ q) (bs : List Bool) :
    ((padToChunks q hq (nonemptyBits bs)).length : ℝ) ≤
      (bs.length : ℝ) / (q : ℝ) + 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [padToChunks_length]
  have hnat : ((nonemptyBits bs).length + q - 1) / q * q ≤ bs.length + q := by
    have hdm := Nat.div_mul_le_self ((nonemptyBits bs).length + q - 1) q
    cases bs with
    | nil =>
      simp only [nonemptyBits, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil]
        at hdm ⊢
      rw [show 0 + 1 + q - 1 = q by omega, Nat.div_self hq, one_mul]
      omega
    | cons _ _ =>
      simp only [nonemptyBits, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hdm ⊢
      omega
  have hreal : ((((nonemptyBits bs).length + q - 1) / q : ℕ) : ℝ) * (q : ℝ) ≤
      (bs.length : ℝ) + (q : ℝ) := by
    exact_mod_cast hnat
  have hdiv : ((((nonemptyBits bs).length + q - 1) / q : ℕ) : ℝ) ≤
      ((bs.length : ℝ) + (q : ℝ)) / (q : ℝ) :=
    (le_div_iff₀ hq_pos).mpr hreal
  calc ((((nonemptyBits bs).length + q - 1) / q : ℕ) : ℝ)
      ≤ ((bs.length : ℝ) + (q : ℝ)) / (q : ℝ) := hdiv
    _ = (bs.length : ℝ) / (q : ℝ) + 1 := by field_simp [hq_pos.ne']

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {r : ℕ} (hr : r < l.length) :
    l.getD r d = l[r] := by
  simp [List.getD_eq_getElem?_getD, hr]

private lemma prefix_or_prefix_of_padToChunks_prefix {q : ℕ} (hq : 1 ≤ q) {bs₁ bs₂ : List Bool}
    (_h₁ : bs₁ ≠ []) (_h₂ : bs₂ ≠ [])
    (hpref : padToChunks q hq bs₁ <+: padToChunks q hq bs₂) :
    bs₁ <+: bs₂ ∨ bs₂ <+: bs₁ := by
  let k₁ := (bs₁.length + q - 1) / q
  let k₂ := (bs₂.length + q - 1) / q
  have hk : k₁ ≤ k₂ := by
    have hl := hpref.length_le
    simpa [padToChunks_length] using hl
  have hchunk : ∀ j : ℕ, (hj : j < k₁) → ∀ i : Fin q,
      bs₁.getD (j * q + i.1) false = bs₂.getD (j * q + i.1) false := by
    intro j hj i
    have hj1 : j < (padToChunks q hq bs₁).length := by simpa [padToChunks_length] using hj
    have hj2 : j < (padToChunks q hq bs₂).length := by
      simpa [padToChunks_length] using lt_of_lt_of_le hj hk
    have helem : (padToChunks q hq bs₁)[j]'hj1 = (padToChunks q hq bs₂)[j]'hj2 :=
      hpref.getElem hj1
    have h1j : (padToChunks q hq bs₁)[j]'hj1 = fun i' : Fin q ↦ bs₁.getD (j * q + i'.1) false := by
      simp [padToChunks]
    have h2j : (padToChunks q hq bs₂)[j]'hj2 = fun i' : Fin q ↦ bs₂.getD (j * q + i'.1) false := by
      simp [padToChunks]
    exact congrFun (h1j.symm.trans (helem.trans h2j)) i
  have hget : ∀ r : ℕ, r < min bs₁.length bs₂.length →
      ∀ (hr1 : r < bs₁.length) (hr2 : r < bs₂.length), bs₁[r]'hr1 = bs₂[r]'hr2 := by
    intro r hr hr1 hr2
    have hlt_mul : r < k₁ * q := by
      have hmul := length_le_padToChunks_mul hq bs₁
      rw [padToChunks_length] at hmul
      exact lt_of_lt_of_le hr1 hmul
    have hj : r / q < k₁ := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt_mul)
    have hi : r % q < q := Nat.mod_lt r hq
    have hdm : r / q * q + r % q = r := by rw [mul_comm]; exact Nat.div_add_mod r q
    have hc := hchunk (r / q) hj ⟨r % q, hi⟩
    dsimp only at hc
    rw [hdm, list_getD_eq_getElem bs₁ false hr1, list_getD_eq_getElem bs₂ false hr2] at hc
    exact hc
  rcases le_total bs₁.length bs₂.length with hlen | hlen
  · left
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
    have hi2' : i < bs₂.length := lt_of_lt_of_le hi1 hlen
    rw [List.getElem_take]
    exact hget i (lt_min hi1 hi2') hi1 hi2'
  · right
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
    have hi1' : i < bs₁.length := lt_of_lt_of_le hi1 hlen
    rw [List.getElem_take]
    exact (hget i (lt_min hi1' hi1) hi1' hi1).symm

/-- Padding codewords of an injective prefix-free binary code into nonempty `q`-bit chunks yields an
injective prefix-free code over `Fin q → Bool`. -/
theorem isPrefixFreeCode_padToChunks {U : Type*} (ψ : U → List Bool)
    (hψ : InformationTheory.IsPrefixFreeCode ψ) {q : ℕ} (hq : 1 ≤ q) :
    InformationTheory.IsPrefixFreeCode (fun u ↦ padToChunks q hq (nonemptyBits (ψ u))) := by
  rw [InformationTheory.isPrefixFreeCode_iff_forall_prefix]
  intro u₁ u₂ hpref
  by_contra hne
  have hne1 : ψ u₁ ≠ [] := fun h0 ↦ hne ((InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp
    hψ) u₁ u₂ (h0 ▸ List.nil_prefix))
  have hne2 : ψ u₂ ≠ [] := fun h0 ↦
    (Ne.symm hne) ((InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp
      hψ) u₂ u₁ (h0 ▸ List.nil_prefix))
  rw [nonemptyBits_eq_self hne1, nonemptyBits_eq_self hne2] at hpref
  rcases prefix_or_prefix_of_padToChunks_prefix hq hne1 hne2 hpref with h | h
  · exact hne ((InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hψ) u₁ u₂ h)
  · exact (Ne.symm hne) ((InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hψ) u₂ u₁ h)

/-- Sequentially encodes a finite list of `q`-bit blocks `bs` on a binary shaping code `φ`,
returning the terminal channel state and concatenated directed walk. -/
@[expose] def runWalkList {V : Type*} [Fintype V] {ch : CostlyChannel V} {q : ℕ}
    (φ : FSCode ch Bool q) (v : V) :
    List (Fin q → Bool) → Σ t : V, ArrowWalk ch.graph.AdjHom v t
  | [] => ⟨v, ArrowWalk.nil v⟩
  | b :: bs =>
    let rest := runWalkList φ (φ.endState v b) bs
    ⟨rest.1, (φ.codewalk v b).comp rest.2⟩

lemma runWalkList_cons_fst {V : Type*} [Fintype V] {ch : CostlyChannel V} {q : ℕ}
    (φ : FSCode ch Bool q) (v : V) (b : Fin q → Bool) (bs : List (Fin q → Bool)) :
    (runWalkList φ v (b :: bs)).1 = (runWalkList φ (φ.endState v b) bs).1 := rfl

lemma runWalkList_cons_snd {V : Type*} [Fintype V] {ch : CostlyChannel V} {q : ℕ}
    (φ : FSCode ch Bool q) (v : V) (b : Fin q → Bool) (bs : List (Fin q → Bool)) :
    (runWalkList φ v (b :: bs)).2 =
      (φ.codewalk v b).comp (runWalkList φ (φ.endState v b) bs).2 := rfl

lemma pos_length_runWalkList {V : Type*} [Fintype V] {ch : CostlyChannel V} {q : ℕ}
    (φ : FSCode ch Bool q) (v : V) :
    ∀ {bs : List (Fin q → Bool)}, bs ≠ [] → 1 ≤ (runWalkList φ v bs).2.length
  | [], h => absurd rfl h
  | b :: bs, _ => by
    dsimp only [runWalkList]
    rw [← length_walkEdges ch, walkEdges_comp, List.length_append, length_walkEdges]
    have hpos := φ.pos_length v b
    omega

private lemma edgeSeqCost_nonneg {V : Type*} [Fintype V] (costCh : CostlyChannel V)
    (es : List (V × V)) : 0 ≤ edgeSeqCost costCh es := by
  rw [edgeSeqCost_def]
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
    exact costCh.cost_nonneg e.1 e.2

lemma edgeSeqCost_walkEdges_runWalkList_le {V : Type*} [Fintype V] {ch : CostlyChannel V}
    (costCh : CostlyChannel V) {q : ℕ} (φ : FSCode ch Bool q) {B : ℝ}
    (hB : ∀ v' (b : Fin q → Bool), edgeSeqCost costCh (walkEdges ch (φ.codewalk v' b)) ≤ B) :
    ∀ (bs : List (Fin q → Bool)) (v : V),
      edgeSeqCost costCh (walkEdges ch (runWalkList φ v bs).2) ≤ (bs.length : ℝ) * B
  | [], v => by simp [runWalkList]
  | b :: bs, v => by
    have ih := edgeSeqCost_walkEdges_runWalkList_le costCh φ hB bs (φ.endState v b)
    have hstep := hB v b
    dsimp only [runWalkList]
    rw [walkEdges_comp, edgeSeqCost_append, List.length_cons, Nat.cast_succ]
    linarith

private lemma prefix_or_prefix_of_prefix_append_sep {α : Type*} {l₁ l₂ L : List α}
    (h₁ : l₁ <+: L) (h₂ : l₂ <+: L) : l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  obtain ⟨t₁, ht₁⟩ := h₁
  obtain ⟨t₂, ht₂⟩ := h₂
  have e₁ : l₁ = L.take l₁.length := by rw [← ht₁, List.take_left]
  have e₂ : l₂ = L.take l₂.length := by rw [← ht₂, List.take_left]
  rcases le_total l₁.length l₂.length with hle | hle
  · left; have h := List.take_prefix l₁.length (L.take l₂.length)
    rw [List.take_take, min_eq_left hle] at h; rwa [← e₁, ← e₂] at h
  · right; have h := List.take_prefix l₂.length (L.take l₁.length)
    rw [List.take_take, min_eq_left hle] at h; rwa [← e₁, ← e₂] at h

private lemma not_prefix_walkEdges_runWalkList {V : Type*} [Fintype V] {ch : CostlyChannel V}
    {q : ℕ} (φ : FSCode ch Bool q) :
    ∀ (bs₁ bs₂ : List (Fin q → Bool)) (v : V),
      bs₁ ≠ [] → bs₂ ≠ [] → ¬ bs₁ <+: bs₂ → ¬ bs₂ <+: bs₁ →
        ¬ walkEdges ch (runWalkList φ v bs₁).2 <+: walkEdges ch (runWalkList φ v bs₂).2
  | [], _, _, h1, _, _, _ => absurd rfl h1
  | _, [], _, _, h2, _, _ => absurd rfl h2
  | b₁ :: t₁, b₂ :: t₂, v, _, _, hn12, hn21 => by
    intro hpref
    dsimp only [runWalkList] at hpref
    rw [walkEdges_comp, walkEdges_comp] at hpref
    by_cases hb : b₁ = b₂
    · subst hb
      have hrest : walkEdges ch (runWalkList φ (φ.endState v b₁) t₁).2 <+:
          walkEdges ch (runWalkList φ (φ.endState v b₁) t₂).2 :=
        (List.prefix_append_right_inj _).mp hpref
      have ht1 : t₁ ≠ [] := fun h0 ↦ hn12 (by subst h0; exact ⟨t₂, rfl⟩)
      have ht2 : t₂ ≠ [] := fun h0 ↦ hn21 (by subst h0; exact ⟨t₁, rfl⟩)
      have hn12' : ¬ t₁ <+: t₂ := fun ⟨s, hs⟩ ↦ hn12 ⟨s, by rw [← hs]; rfl⟩
      have hn21' : ¬ t₂ <+: t₁ := fun ⟨s, hs⟩ ↦ hn21 ⟨s, by rw [← hs]; rfl⟩
      exact not_prefix_walkEdges_runWalkList φ t₁ t₂ (φ.endState v b₁) ht1 ht2 hn12' hn21' hrest
    · have hp1 : walkEdges ch (φ.codewalk v b₁) <+:
          walkEdges ch (φ.codewalk v b₂) ++
            walkEdges ch (runWalkList φ (φ.endState v b₂) t₂).2 :=
        (List.prefix_append _ _).trans hpref
      have hp2 : walkEdges ch (φ.codewalk v b₂) <+:
          walkEdges ch (φ.codewalk v b₂) ++
            walkEdges ch (runWalkList φ (φ.endState v b₂) t₂).2 :=
        List.prefix_append _ _
      rcases prefix_or_prefix_of_prefix_append_sep hp1 hp2 with h | h
      · exact hb ((InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp (φ.prefix_free v))
          b₁ b₂ h)
      · exact hb ((InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp (φ.prefix_free v))
          b₂ b₁ h).symm

/-- Builds an `FSCode ch X m` from a state-transition rule, codewalks, positivity, prefix-freeness,
and starting state `v₀`. -/
def mkFSCodeWithStart {V : Type*} [Fintype V] {ch : CostlyChannel V} {X : Type*} {m : ℕ}
    (endState : V → (Fin m → X) → V)
    (codewalk : ∀ v w, ArrowWalk ch.graph.AdjHom v (endState v w))
    (pos_length : ∀ v w, 1 ≤ (codewalk v w).length)
    (prefix_free : ∀ v, InformationTheory.IsPrefixFreeCode (fun w ↦ walkEdges ch (codewalk v w)))
    (v₀ : V) : FSCode ch X m where
  endState := endState
  codewalk := codewalk
  pos_length := pos_length
  prefix_free := prefix_free
  startState := v₀

/-- Every finite state-transition code over a nonempty finite channel and nonempty source alphabet
admits a starting state `v₀ ∈ VG` and a closed irreducible state component `VG`. -/
theorem exists_closedIrredStateSet_of_transitions {V : Type*} [Fintype V] [Nonempty V]
    {ch : CostlyChannel V} {X : Type*} [Nonempty X] {m : ℕ}
    (endState : V → (Fin m → X) → V)
    (codewalk : ∀ v w, ArrowWalk ch.graph.AdjHom v (endState v w))
    (pos_length : ∀ v w, 1 ≤ (codewalk v w).length)
    (prefix_free : ∀ v, InformationTheory.IsPrefixFreeCode (fun w ↦ walkEdges ch (codewalk v w))) :
    ∃ (v₀ : V) (VG : Finset V),
      IsClosedIrredStateSet (mkFSCodeWithStart endState codewalk pos_length prefix_free v₀) VG := by
  classical
  let S : Finset (Finset V) :=
    Finset.univ.filter fun C : Finset V ↦ C.Nonempty ∧ ∀ v ∈ C, ∀ w : Fin m → X, endState v w ∈ C
  have huniv : Finset.univ ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.univ_nonempty, fun _ _ _ ↦ Finset.mem_univ _⟩
  obtain ⟨VG, hVG_mem, hVG_min⟩ := Finset.exists_min_image S Finset.card ⟨Finset.univ, huniv⟩
  have hVG_spec := (Finset.mem_filter.mp hVG_mem).2
  obtain ⟨v₀, hv₀⟩ := hVG_spec.1
  let φ : FSCode ch X m := mkFSCodeWithStart endState codewalk pos_length prefix_free v₀
  refine ⟨v₀, VG, ?_⟩
  rw [isClosedIrredStateSet_def]
  refine ⟨hv₀, hVG_spec.2, ?_⟩
  have hnonneg : ∀ a b : StateSub VG, 0 ≤ (stateGraph φ VG).adjMatrix ℝ a b := fun a b ↦ by
    simp only [Digraph.adjMatrix_apply]; split_ifs <;> norm_num
  let _ : Quiver (StateSub VG) := ((stateGraph φ VG).adjMatrix ℝ).toQuiver
  refine ⟨hnonneg, fun u v ↦ ?_⟩
  let Rsub : Finset (StateSub VG) :=
    Finset.univ.filter fun t : StateSub VG ↦ ∃ p : Quiver.Path u t, 0 < p.length
  let R : Finset V := Rsub.image Subtype.val
  have hR_sub : R ⊆ VG := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact t.2
  let w₀ : Fin m → X := fun _ ↦ Classical.arbitrary X
  have hR_ne : R.Nonempty := by
    let t₁ : StateSub VG := ⟨endState u.1 w₀, hVG_spec.2 u.1 u.2 w₀⟩
    have hadj : (stateGraph φ VG).Adj u t₁ := (stateGraph_adj φ VG u t₁).mpr ⟨w₀, rfl⟩
    have hpos : 0 < (stateGraph φ VG).adjMatrix ℝ u t₁ := by
      rw [Digraph.adjMatrix_apply_of_adj hadj]; exact zero_lt_one
    have ht₁ : t₁ ∈ Rsub :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Quiver.Hom.toPath (PLift.up hpos), by
        simp [Quiver.Hom.toPath]⟩⟩
    exact ⟨t₁.1, Finset.mem_image_of_mem Subtype.val ht₁⟩
  have hR_closed : ∀ x ∈ R, ∀ w : Fin m → X, endState x w ∈ R := by
    intro x hx w
    rcases Finset.mem_image.mp hx with ⟨t, ht_mem, rfl⟩
    obtain ⟨p, _⟩ := (Finset.mem_filter.mp ht_mem).2
    let t' : StateSub VG := ⟨endState t.1 w, hVG_spec.2 t.1 t.2 w⟩
    have hadj : (stateGraph φ VG).Adj t t' := (stateGraph_adj φ VG t t').mpr ⟨w, rfl⟩
    have hpos : 0 < (stateGraph φ VG).adjMatrix ℝ t t' := by
      rw [Digraph.adjMatrix_apply_of_adj hadj]; exact zero_lt_one
    have ht' : t' ∈ Rsub :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.cons (PLift.up hpos), by simp⟩⟩
    exact Finset.mem_image_of_mem Subtype.val ht'
  have hR_mem : R ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_ne, hR_closed⟩
  have hR_eq : R = VG := Finset.eq_of_subset_of_card_le hR_sub (hVG_min R hR_mem)
  have hv_R : v.1 ∈ R := by rw [hR_eq]; exact v.2
  rcases Finset.mem_image.mp hv_R with ⟨v', hv'_mem, hv'_eq⟩
  obtain rfl : v' = v := Subtype.ext hv'_eq
  exact (Finset.mem_filter.mp hv'_mem).2

/-- Concatenates a binary prefix-free block compressor `ψ : (Fin m → X) → List Bool` with a
binary shaping code `φ : FSCode ch Bool q` (`1 ≤ q`) via `padToChunks` and `runWalkList`. -/
def concatFSCode {V : Type*} [Fintype V] {ch : CostlyChannel V}
    {X : Type*} {m q : ℕ} (ψ : (Fin m → X) → List Bool)
    (hψ : InformationTheory.IsPrefixFreeCode ψ) (φ : FSCode ch Bool q) (hq : 1 ≤ q)
    (v₀ : V) : FSCode ch X m :=
  mkFSCodeWithStart
    (fun v u ↦ (runWalkList φ v (padToChunks q hq (nonemptyBits (ψ u)))).1)
    (fun v u ↦ (runWalkList φ v (padToChunks q hq (nonemptyBits (ψ u)))).2)
    (fun v u ↦ pos_length_runWalkList φ v
      (padToChunks_ne_nil hq (nonemptyBits_ne_nil (ψ u))))
    (fun v ↦ InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun u₁ u₂ hpref ↦ by
      by_contra hne
      have hpf_c := isPrefixFreeCode_padToChunks ψ hψ hq
      have hne1 : padToChunks q hq (nonemptyBits (ψ u₁)) ≠ [] :=
        padToChunks_ne_nil hq (nonemptyBits_ne_nil (ψ u₁))
      have hne2 : padToChunks q hq (nonemptyBits (ψ u₂)) ≠ [] :=
        padToChunks_ne_nil hq (nonemptyBits_ne_nil (ψ u₂))
      have hn12 : ¬ padToChunks q hq (nonemptyBits (ψ u₁)) <+:
          padToChunks q hq (nonemptyBits (ψ u₂)) := fun hp ↦
        hne ((InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hpf_c) u₁ u₂ hp)
      have hn21 : ¬ padToChunks q hq (nonemptyBits (ψ u₂)) <+:
          padToChunks q hq (nonemptyBits (ψ u₁)) := fun hp ↦
        (Ne.symm hne) ((InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hpf_c) u₂ u₁ hp)
      exact not_prefix_walkEdges_runWalkList φ _ _ v hne1 hne2 hn12 hn21 hpref)
    v₀

lemma exists_closedIrredStateSet_concatFSCode {V : Type*} [Fintype V] [Nonempty V]
    {ch : CostlyChannel V} {X : Type*} [Nonempty X] {m q : ℕ}
    (ψ : (Fin m → X) → List Bool) (hψ : InformationTheory.IsPrefixFreeCode ψ)
    (φ : FSCode ch Bool q) (hq : 1 ≤ q) :
    ∃ (v₀ : V) (VG : Finset V), IsClosedIrredStateSet (concatFSCode ψ hψ φ hq v₀) VG :=
  exists_closedIrredStateSet_of_transitions _ _ _ _

lemma codeTotalCost_eq_sum_edgeSeqCost {V : Type*} [Fintype V] {ch : CostlyChannel V}
    (costCh : CostlyChannel V) {X : Type*} [Fintype X] {q : ℕ}
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    codeTotalCost costCh φ src hVG =
      (∑ p : StateSub VG × (Fin q → X), codewordStationaryDist φ src hVG p *
        edgeSeqCost costCh (walkEdges ch (φ.codewalk p.1.1 p.2))) / (q : ℝ) := by
  classical
  rw [codeTotalCost_def]
  congr 1
  simp_rw [expectedEdgeCount_def, Finset.sum_mul, Finset.sum_comm (s := Finset.univ)
    (t := (Finset.univ : Finset (StateSub VG × (Fin q → X))))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [edgeSeqCost_eq_sum_countEdgeOcc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- Non-asymptotic master cost bound for `concatFSCode` under any edge-cost channel `costCh`:
if each `q`-bit codeword of `φ` has `costCh`-walk cost at most `B`, then the concatenated code's
total cost per source symbol is at most `(L(ψ)/m + q/m) * (B/q)`. -/
theorem concatFSCode_codeTotalCost_le {V : Type*} [Fintype V] {ch : CostlyChannel V}
    (costCh : CostlyChannel V) {X : Type*} [Fintype X] {m q : ℕ}
    (hm : 1 ≤ m) (hq : 1 ≤ q) (ψ : (Fin m → X) → List Bool)
    (hψ : InformationTheory.IsPrefixFreeCode ψ) (φ : FSCode ch Bool q) (v₀ : V)
    (src : IIDSource X) {VG : Finset V}
    (hVG : IsClosedIrredStateSet (concatFSCode ψ hψ φ hq v₀) VG) {B : ℝ}
    (hB : ∀ v' (b : Fin q → Bool), edgeSeqCost costCh (walkEdges ch (φ.codewalk v' b)) ≤ B) :
    codeTotalCost costCh (concatFSCode ψ hψ φ hq v₀) src hVG ≤
      (InformationTheory.expectedCodeLength (wordPMF src m) (fun u ↦ (ψ u).length) / (m : ℝ) +
          (q : ℝ) / (m : ℝ)) * (B / (q : ℝ)) := by
  let Φ := concatFSCode ψ hψ φ hq v₀
  have hB_nn : 0 ≤ B := (edgeSeqCost_nonneg costCh _).trans (hB v₀ (fun _ ↦ false))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hwalk_le : ∀ (v : V) (u : Fin m → X),
      edgeSeqCost costCh (walkEdges ch (Φ.codewalk v u)) ≤
        (((ψ u).length : ℝ) / (q : ℝ) + 1) * B := fun v u ↦ by
    have h1 := edgeSeqCost_walkEdges_runWalkList_le costCh φ hB
      (padToChunks q hq (nonemptyBits (ψ u))) v
    have h2 := padToChunks_nonemptyBits_length_real_le hq (ψ u)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hB_nn)
  have hsum_vg : ∑ v : StateSub VG, stateStationaryDist Φ src hVG v.1 = 1 := by
    have h1 := (stateStationaryDist_isProbDist Φ src hVG).sum_eq_one
    have hsub : (∑ v : StateSub VG, stateStationaryDist Φ src hVG v.1) =
        ∑ v ∈ VG, stateStationaryDist Φ src hVG v :=
      Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ u.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hsub, Finset.sum_subset (Finset.subset_univ VG) fun v _ hv ↦
      stateStationaryDist_eq_zero_of_notMem Φ src hVG hv, h1]
  have hsum_bd :
      ∑ p : StateSub VG × (Fin m → X), codewordStationaryDist Φ src hVG p *
        edgeSeqCost costCh (walkEdges ch (Φ.codewalk p.1.1 p.2)) ≤
      (InformationTheory.expectedCodeLength (wordPMF src m) (fun u ↦ (ψ u).length) / (q : ℝ) +
        1) * B := by
    calc ∑ p : StateSub VG × (Fin m → X), codewordStationaryDist Φ src hVG p *
            edgeSeqCost costCh (walkEdges ch (Φ.codewalk p.1.1 p.2))
        ≤ ∑ p : StateSub VG × (Fin m → X), codewordStationaryDist Φ src hVG p *
            ((((ψ p.2).length : ℝ) / (q : ℝ) + 1) * B) :=
          Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hwalk_le p.1.1 p.2)
            ((codewordStationaryDist_isProbDist Φ src hVG).nonneg p)
      _ = ∑ v : StateSub VG, stateStationaryDist Φ src hVG v.1 *
            ∑ u : Fin m → X, (wordPMF src m u).toReal *
              ((((ψ u).length : ℝ) / (q : ℝ) + 1) * B) := by
          simp_rw [codewordStationaryDist_apply, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
      _ = ∑ u : Fin m → X, (wordPMF src m u).toReal *
            ((((ψ u).length : ℝ) / (q : ℝ) + 1) * B) := by
          rw [← Finset.sum_mul, hsum_vg, one_mul]
      _ = (InformationTheory.expectedCodeLength (wordPMF src m) (fun u ↦ (ψ u).length) / (q : ℝ) +
            1) * B := by
          rw [InformationTheory.expectedCodeLength_def]
          have hterm : ∀ u : Fin m → X, (wordPMF src m u).toReal *
              ((((ψ u).length : ℝ) / (q : ℝ) + 1) * B) =
              ((wordPMF src m u).toReal * ((ψ u).length : ℝ)) * (B / (q : ℝ)) +
                (wordPMF src m u).toReal * B := fun u ↦ by ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
            PMF.sum_toReal_eq_one (wordPMF src m), one_mul]
          ring
  rw [codeTotalCost_eq_sum_edgeSeqCost]
  refine (div_le_div_of_nonneg_right hsum_bd hm_pos.le).trans_eq ?_
  field_simp [hm_pos.ne', hq_pos.ne']

end BitChunkingAndConcatenation

section SeparationTheorems

variable {V : Type*} [Fintype V]

private lemma tendsto_varnUpperBound_div (b : ℕ) (C : ℝ) :
    Tendsto (fun q : ℕ ↦ (Real.logb 2 ((2 ^ q + b : ℕ) : ℝ) + C) / (q : ℝ))
      atTop (𝓝 (1 : ℝ)) := by
  let D : ℝ := Real.logb 2 (1 + (b : ℝ)) + C
  have h1 : ∀ q : ℕ, 1 ≤ q →
      (Real.logb 2 ((2 ^ q + b : ℕ) : ℝ) + C) / (q : ℝ) ≤ 1 + D / (q : ℝ) := fun q hq ↦ by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ q := pow_pos zero_lt_two q
    have h2p_ge : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    have hfac : ((2 ^ q + b : ℕ) : ℝ) = (2 : ℝ) ^ q * (1 + (b : ℝ) / (2 : ℝ) ^ q) := by
      push_cast; field_simp [h2p_pos.ne']
    have h1b_pos : 0 < 1 + (b : ℝ) / (2 : ℝ) ^ q := by positivity
    have h1b_le : 1 + (b : ℝ) / (2 : ℝ) ^ q ≤ 1 + (b : ℝ) := by
      gcongr; exact div_le_self (Nat.cast_nonneg b) h2p_ge
    have hlog_eq : Real.logb 2 ((2 ^ q + b : ℕ) : ℝ) =
        (q : ℝ) + Real.logb 2 (1 + (b : ℝ) / (2 : ℝ) ^ q) := by
      rw [hfac, Real.logb_mul h2p_pos.ne' h1b_pos.ne', Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
    have hlog_le : Real.logb 2 (1 + (b : ℝ) / (2 : ℝ) ^ q) ≤ Real.logb 2 (1 + (b : ℝ)) :=
      Real.logb_le_logb_of_le (b := 2) (by norm_num) h1b_pos h1b_le
    rw [hlog_eq]
    calc ((q : ℝ) + Real.logb 2 (1 + (b : ℝ) / (2 : ℝ) ^ q) + C) / (q : ℝ)
        ≤ ((q : ℝ) + Real.logb 2 (1 + (b : ℝ)) + C) / (q : ℝ) := by gcongr
      _ = 1 + D / (q : ℝ) := by dsimp only [D]; field_simp [hq_pos.ne']; ring
  have h0 : ∀ q : ℕ, 1 ≤ q →
      1 + C / (q : ℝ) ≤ (Real.logb 2 ((2 ^ q + b : ℕ) : ℝ) + C) / (q : ℝ) := fun q hq ↦ by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ q := pow_pos zero_lt_two q
    have hle : (2 : ℝ) ^ q ≤ ((2 ^ q + b : ℕ) : ℝ) := by push_cast; linarith
    have hlog : (q : ℝ) ≤ Real.logb 2 ((2 ^ q + b : ℕ) : ℝ) := by
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) h2p_pos hle
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    calc 1 + C / (q : ℝ) = ((q : ℝ) + C) / (q : ℝ) := by field_simp [hq_pos.ne']
      _ ≤ (Real.logb 2 ((2 ^ q + b : ℕ) : ℝ) + C) / (q : ℝ) := by gcongr
  have hlo : Tendsto (fun q : ℕ ↦ 1 + C / (q : ℝ)) atTop (𝓝 1) := by
    have hz : Tendsto (fun q : ℕ ↦ C / (q : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add hz
  have hhi : Tendsto (fun q : ℕ ↦ 1 + D / (q : ℝ)) atTop (𝓝 1) := by
    have hz : Tendsto (fun q : ℕ ↦ D / (q : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    ((eventually_ge_atTop 1).mono h0) ((eventually_ge_atTop 1).mono h1)

private lemma exists_completeExtendVarn_bound [Nonempty V] (ch : CostlyChannel V)
    {P : Matrix V V ℝ} (hP_stoch : IsStochasticMatrix P)
    (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j) (hlt : 1 < perronRootS ch 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : ℕ) (_ : 1 ≤ q) (hcard : Fintype.card V ≤ (Fintype.card Bool) ^ q) (B : ℝ),
      0 ≤ B ∧ B / (q : ℝ) < 1 + δ ∧
      let v_pick := Classical.arbitrary V
      let φ_sh := completeExtendFSCode
        (generalizedVarnCode ch hP_stoch hP_supp hlt Bool q v_pick) hcard
      ∀ (v_k : V) (w : Fin q → Bool),
        edgeSeqCost (modifiedCostChannel ch P hP_stoch hP_supp)
          (walkEdges ch (φ_sh.codewalk v_k w)) ≤ B := by
  let modCh := modifiedCostChannel ch P hP_stoch hP_supp
  let C : ℝ := ((Fintype.card V + 1 : ℕ) : ℝ) * maxCost modCh
  have hlim := tendsto_varnUpperBound_div (Fintype.card V) C
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  let q : ℕ := max (max 1 (Fintype.card V)) N
  have hq1 : 1 ≤ q := (le_max_left 1 (Fintype.card V)).trans (le_max_left _ N)
  have hqV : Fintype.card V ≤ q := (le_max_right 1 (Fintype.card V)).trans (le_max_left _ N)
  have hB_lt : (Real.logb 2 ((2 ^ q + Fintype.card V : ℕ) : ℝ) + C) / (q : ℝ) < 1 + δ := by
    have hq := hN q (le_max_right _ N)
    rw [Real.dist_eq] at hq
    linarith [(abs_lt.mp hq).2]
  have hcard : Fintype.card V ≤ (Fintype.card Bool) ^ q := by
    rw [Fintype.card_bool]
    exact hqV.trans (Nat.lt_two_pow_self.le)
  let B : ℝ := Real.logb 2 ((2 ^ q + Fintype.card V : ℕ) : ℝ) + C
  have hB_nn : 0 ≤ B := by
    have h1 : (1 : ℝ) ≤ ((2 ^ q + Fintype.card V : ℕ) : ℝ) := by
      exact_mod_cast (Nat.one_le_pow q 2 (by omega)).trans (Nat.le_add_right _ _)
    have hlog := Real.logb_nonneg (b := 2) (by norm_num) h1
    have hC_nn : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (maxCost_nonneg modCh)
    linarith
  refine ⟨q, hq1, hcard, B, hB_nn, hB_lt, fun v_k w ↦ ?_⟩
  rw [← walkCost_modifiedCostChannel_eq_edgeSeqCost ch hP_stoch hP_supp]
  let v_pick := Classical.arbitrary V
  have h1 := (completeExtendFSCode_walkCost_le hP_stoch hP_supp
    (generalizedVarnCode ch hP_stoch hP_supp hlt Bool q v_pick) hcard v_k w).2
  have h2 := generalizedVarnCode_walkCost_le ch hP_stoch hP_supp hlt Bool q v_pick v_k w
  have hM := (varnMaxLeaves_bounds ch hP_stoch hP_supp hlt Bool q).2
  have hM_pos : (0 : ℝ) < (varnMaxLeaves ch hP_stoch hP_supp hlt Bool q : ℝ) := by
    exact_mod_cast (Nat.one_le_pow q (Fintype.card Bool) (by simp)).trans
      (varnMaxLeaves_bounds ch hP_stoch hP_supp hlt Bool q).1
  have hM_le : (varnMaxLeaves ch hP_stoch hP_supp hlt Bool q : ℝ) ≤
      ((2 ^ q + Fintype.card V : ℕ) : ℝ) := by
    rw [Fintype.card_bool] at hM
    exact_mod_cast hM
  have hlog_le : Real.logb 2 (varnMaxLeaves ch hP_stoch hP_supp hlt Bool q : ℝ) ≤
      Real.logb 2 ((2 ^ q + Fintype.card V : ℕ) : ℝ) :=
    Real.logb_le_logb_of_le (b := 2) (by norm_num) hM_pos hM_le
  have hC_eq : C = (Fintype.card V : ℝ) * maxCost modCh + maxCost modCh := by
    dsimp only [C]; push_cast; ring
  dsimp only [B]
  linarith

private lemma exists_nat_add_div_lt (q : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ m : ℕ, 1 ≤ m ∧ ((q + 1 : ℕ) : ℝ) / (m : ℝ) < r := by
  obtain ⟨m, hm⟩ := exists_nat_gt (((q + 1 : ℕ) : ℝ) / r)
  refine ⟨max 1 m, le_max_left _ _, ?_⟩
  have hm_ge : (((q + 1 : ℕ) : ℝ) / r) < (max 1 m : ℕ) :=
    lt_of_lt_of_le hm (by exact_mod_cast le_max_right 1 m)
  have hm_pos : (0 : ℝ) < ((max 1 m : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 m
  rwa [div_lt_iff₀ hm_pos, ← div_lt_iff₀' hr]

private lemma one_lt_perronRootS_zero_of_maxentropicEntropyRate_pos [Nonempty V]
    (ch : CostlyChannel V) {H_X S f : ℝ} (hHX : 0 < H_X) (hf : 0 < f)
    (hH : maxentropicEntropyRate ch S = H_X / f) : 1 < perronRootS ch 0 := by
  have hHS_pos : 0 < maxentropicEntropyRate ch S := by rw [hH]; exact div_pos hHX hf
  have hle := edgeFlowEntropyRate_le_logb_perronRootS_zero ch
    (isStationaryEdgeFlow_maxentropicEdgeDist ch S)
  rw [← maxentropicEntropyRate_eq_edgeFlowEntropyRate] at hle
  by_contra! hlam_le
  have hlog_le : Real.logb 2 (perronRootS ch 0) ≤ Real.logb 2 1 :=
    Real.logb_le_logb_of_le (by norm_num) (perronRootS_pos ch 0) hlam_le
  rw [Real.logb_one] at hlog_le
  linarith

private lemma exists_prefixFreeCode_concat_rate {X : Type*} [Fintype X]
    (src : IIDSource X) (q : ℕ) {ε_comp r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ ε_comp) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (ψ : (Fin m → X) → List Bool),
      InformationTheory.IsPrefixFreeCode ψ ∧
      InformationTheory.expectedCodeLength (wordPMF src m) (fun u ↦ (ψ u).length) / (m : ℝ) <
          InformationTheory.pmfEntropyBase 2 src.pmf + ε_comp ∧
        InformationTheory.expectedCodeLength (wordPMF src m) (fun u ↦ (ψ u).length) / (m : ℝ) +
          (q : ℝ) / (m : ℝ) < InformationTheory.pmfEntropyBase 2 src.pmf + r := by
  obtain ⟨m, hm, hm_bd⟩ := exists_nat_add_div_lt q hr_pos
  have hbool : 2 ≤ Fintype.card Bool := by decide
  obtain ⟨ψ, hψ, _, hψ_lt⟩ := InformationTheory.exists_isPrefixFreeCode_blockRate_bounds hm
    hbool (fun x ↦ src.pmf_ne_zero x)
  rw [Fintype.card_bool] at hψ_lt
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1q : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q + 1)
  have h1m : (1 : ℝ) / (m : ℝ) < r := (div_le_div_of_nonneg_right h1q hm_pos.le).trans_lt hm_bd
  have hcomp : InformationTheory.expectedCodeLength (wordPMF src m)
      (fun u ↦ (ψ u).length) / (m : ℝ) <
      InformationTheory.pmfEntropyBase 2 src.pmf + ε_comp := by
    rw [wordPMF_def]
    exact hψ_lt.trans (by linarith)
  have hcat : InformationTheory.expectedCodeLength (wordPMF src m)
      (fun u ↦ (ψ u).length) / (m : ℝ) + (q : ℝ) / (m : ℝ) <
      InformationTheory.pmfEntropyBase 2 src.pmf + r := by
    rw [wordPMF_def]
    have hadd : (1 : ℝ) / (m : ℝ) + (q : ℝ) / (m : ℝ) = ((q + 1 : ℕ) : ℝ) / (m : ℝ) := by
      push_cast; ring
    linarith
  exact ⟨m, hm, ψ, hψ, hcomp, hcat⟩

private lemma concatFSCode_modifiedCost_sub_lt (ch : CostlyChannel V)
    {P : Matrix V V ℝ} (hP_stoch : IsStochasticMatrix P)
    (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    {X : Type*} [Fintype X] {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (ψ : (Fin m → X) → List Bool) (hψ : InformationTheory.IsPrefixFreeCode ψ)
    (φ_sh : FSCode ch Bool q) (v₀ : V) (src : IIDSource X) {VG : Finset V}
    (hVG : IsClosedIrredStateSet (concatFSCode ψ hψ φ_sh hq v₀) VG) {B δ_q r Δ : ℝ}
    (hB_nn : 0 ≤ B) (hδ_nn : 0 ≤ δ_q) (hr_pos : 0 < r) (hΔ : 0 < Δ)
    (hwalk_le : ∀ (v_k : V) (w : Fin q → Bool),
      edgeSeqCost (modifiedCostChannel ch P hP_stoch hP_supp)
        (walkEdges ch (φ_sh.codewalk v_k w)) ≤ B)
    (hL_lt : InformationTheory.expectedCodeLength (wordPMF src m) (fun u ↦ (ψ u).length) /
      (m : ℝ) + (q : ℝ) / (m : ℝ) < InformationTheory.pmfEntropyBase 2 src.pmf + r)
    (hB_lt : B / (q : ℝ) < 1 + δ_q)
    (hδ_le : δ_q ≤ Δ / (2 * (InformationTheory.pmfEntropyBase 2 src.pmf + 2)))
    (hr_le : r ≤ Δ / (2 * (1 + δ_q))) :
    codeTotalCost (modifiedCostChannel ch P hP_stoch hP_supp)
      (concatFSCode ψ hψ φ_sh hq v₀) src hVG -
      InformationTheory.pmfEntropyBase 2 src.pmf < Δ := by
  let H_X := InformationTheory.pmfEntropyBase 2 src.pmf
  have hHX_nn : 0 ≤ H_X := InformationTheory.pmfEntropyBase_nonneg 2 src.pmf
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hconcat := concatFSCode_codeTotalCost_le (modifiedCostChannel ch P hP_stoch hP_supp)
    hm hq ψ hψ φ_sh v₀ src hVG hwalk_le
  have hprod_lt :
      (InformationTheory.expectedCodeLength (wordPMF src m) (fun u ↦ (ψ u).length) / (m : ℝ) +
        (q : ℝ) / (m : ℝ)) * (B / (q : ℝ)) < (H_X + r) * (1 + δ_q) := by
    have hL_nn : 0 ≤
        InformationTheory.expectedCodeLength (wordPMF src m) (fun u ↦ (ψ u).length) / (m : ℝ) +
          (q : ℝ) / (m : ℝ) :=
      add_nonneg (div_nonneg (InformationTheory.expectedCodeLength_nonneg _ _) hm_pos.le)
        (div_nonneg hq_pos.le hm_pos.le)
    have hBq_nn : 0 ≤ B / (q : ℝ) := div_nonneg hB_nn hq_pos.le
    exact mul_lt_mul' hL_lt.le hB_lt hBq_nn (add_pos_of_nonneg_of_pos hHX_nn hr_pos)
  have hterm1 : H_X * δ_q < Δ / 2 := by
    have hden : (0 : ℝ) < H_X + 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hδ_le hHX_nn
    have hfrac : H_X / (H_X + 2) < 1 := by rw [div_lt_one hden]; linarith
    calc H_X * δ_q ≤ H_X * (Δ / (2 * (H_X + 2))) := hmul
      _ = (Δ / 2) * (H_X / (H_X + 2)) := by field_simp [hden.ne']
      _ < (Δ / 2) * 1 := mul_lt_mul_of_pos_left hfrac (by positivity)
      _ = Δ / 2 := mul_one _
  have hterm2 : r * (1 + δ_q) ≤ Δ / 2 := by
    have h1d : (1 + δ_q) ≠ 0 := by positivity
    calc r * (1 + δ_q) ≤ (Δ / (2 * (1 + δ_q))) * (1 + δ_q) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
      _ = Δ / 2 := by field_simp [h1d]
  have hexp : (H_X + r) * (1 + δ_q) = H_X + H_X * δ_q + r * (1 + δ_q) := by ring
  linarith

private lemma exists_concat_shaping_codes [Nonempty V] (ch : CostlyChannel V)
    {P : Matrix V V ℝ} (hP_stoch : IsStochasticMatrix P)
    (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j) (hlt : 1 < perronRootS ch 0)
    {X : Type*} [Fintype X] [Nonempty X] (src : IIDSource X)
    {ε_comp δ_sh_b Δ : ℝ} (hεc : 0 < ε_comp) (hδ_sh_b : 0 < δ_sh_b) (hΔ : 0 < Δ) :
    ∃ (m q : ℕ) (_ : 1 ≤ m) (hq : 1 ≤ q)
      (ψ : (Fin m → X) → List Bool) (hψ : InformationTheory.IsPrefixFreeCode ψ)
      (φ_sh : FSCode ch Bool q) (VG_sh : Finset V) (hVG_sh : IsClosedIrredStateSet φ_sh VG_sh)
      (v₀ : V) (VG : Finset V)
      (hVG : IsClosedIrredStateSet (concatFSCode ψ hψ φ_sh hq v₀) VG),
      InformationTheory.expectedCodeLength (wordPMF src m) (fun u ↦ (ψ u).length) / (m : ℝ) <
          InformationTheory.pmfEntropyBase 2 src.pmf + ε_comp ∧
        codeTotalCost (modifiedCostChannel ch P hP_stoch hP_supp) φ_sh (uniformSource Bool)
          hVG_sh < 1 + δ_sh_b ∧
        codeTotalCost (modifiedCostChannel ch P hP_stoch hP_supp) (concatFSCode ψ hψ φ_sh hq v₀)
          src hVG - InformationTheory.pmfEntropyBase 2 src.pmf < Δ := by
  let H_X := InformationTheory.pmfEntropyBase 2 src.pmf
  have hHX_nn : 0 ≤ H_X := InformationTheory.pmfEntropyBase_nonneg 2 src.pmf
  let δ_q : ℝ := min δ_sh_b (Δ / (2 * (H_X + 2)))
  have hδ_q : 0 < δ_q := lt_min hδ_sh_b (by positivity)
  obtain ⟨q, hq, hcard, B, hB_nn, hB_lt, hwalk_le⟩ :=
    exists_completeExtendVarn_bound ch hP_stoch hP_supp hlt hδ_q
  let r : ℝ := min ε_comp (Δ / (2 * (1 + δ_q)))
  have hr_pos : 0 < r := lt_min hεc (by positivity)
  obtain ⟨m, hm, ψ, hψ, hcomp_lt, hL_lt⟩ :=
    exists_prefixFreeCode_concat_rate src q hr_pos (min_le_left _ _)
  let v_pick := Classical.arbitrary V
  let φ_sh := completeExtendFSCode (generalizedVarnCode ch hP_stoch hP_supp hlt Bool q v_pick) hcard
  let hVG_sh := isClosedIrredStateSet_completeExtendFSCode
    (generalizedVarnCode ch hP_stoch hP_supp hlt Bool q v_pick) hcard
  have hcost_sh : codeTotalCost (modifiedCostChannel ch P hP_stoch hP_supp)
      φ_sh (uniformSource Bool) hVG_sh < 1 + δ_sh_b := by
    have hle : codeTotalCost (modifiedCostChannel ch P hP_stoch hP_supp)
        φ_sh (uniformSource Bool) hVG_sh ≤ B / (q : ℝ) :=
      codeTotalCost_le_of_walkCost_le hP_stoch hP_supp hq φ_sh (uniformSource Bool) hVG_sh
        fun v_k w ↦ by
          rw [walkCost_modifiedCostChannel_eq_edgeSeqCost ch hP_stoch hP_supp]
          exact hwalk_le v_k w
    have hlt1 : codeTotalCost (modifiedCostChannel ch P hP_stoch hP_supp)
        φ_sh (uniformSource Bool) hVG_sh < 1 + δ_q := hle.trans_lt hB_lt
    exact hlt1.trans_le (add_le_add_right (min_le_left _ _) _)
  obtain ⟨v₀, VG, hVG⟩ := exists_closedIrredStateSet_concatFSCode ψ hψ φ_sh hq
  have hconcat_mod := concatFSCode_modifiedCost_sub_lt ch hP_stoch hP_supp hm hq ψ hψ φ_sh v₀ src
    hVG hB_nn hδ_q.le hr_pos hΔ hwalk_le hL_lt hB_lt (min_le_right _ _) (min_le_right _ _)
  exact ⟨m, q, hm, hq, ψ, hψ, φ_sh, Finset.univ, hVG_sh, v₀, VG, hVG,
    hcomp_lt, hcost_sh, hconcat_mod⟩

/-- **Theorem 11 (`state::thm::separation_type2`, `paper.tex:982-986`)**:
for any finite-state channel with no cost-0 cycle and `1 < λ(0)` and any i.i.d. source `src`,
the optimal Type-II total cost `H₂(X) / S⋆` can be approximated arbitrarily closely by
concatenating an injective prefix-free binary block compressor `ψ : (Fin m → X) → List Bool`
with a binary Type-II optimal shaping code `φ_sh` for `uniformSource Bool`. -/
theorem separation_type2 [Nonempty V] (ch : CostlyChannel V) (hno : NoCostZeroCycle ch)
    (hlt : 1 < perronRootS ch 0) {X : Type*} [Fintype X] [Nonempty X] (src : IIDSource X)
    {ε_comp ε_sh ε : ℝ} (hεc : 0 < ε_comp) (hεs : 0 < ε_sh) (hε : 0 < ε) :
    ∃ (m q : ℕ) (_ : 1 ≤ m) (hq : 1 ≤ q)
      (ψ : (Fin m → X) → List Bool) (hψ : InformationTheory.IsPrefixFreeCode ψ)
      (φ_sh : FSCode ch Bool q) (VG_sh : Finset V) (hVG_sh : IsClosedIrredStateSet φ_sh VG_sh)
      (v₀ : V) (VG : Finset V)
      (hVG : IsClosedIrredStateSet (concatFSCode ψ hψ φ_sh hq v₀) VG),
      InformationTheory.expectedCodeLength (wordPMF src m) (fun u ↦ (ψ u).length) / (m : ℝ) <
          InformationTheory.pmfEntropyBase 2 src.pmf + ε_comp ∧
        totalCost φ_sh (uniformSource Bool) hVG_sh < 1 / type2ExpStar ch + ε_sh ∧
        InformationTheory.pmfEntropyBase 2 src.pmf / type2ExpStar ch ≤
          totalCost (concatFSCode ψ hψ φ_sh hq v₀) src hVG ∧
        totalCost (concatFSCode ψ hψ φ_sh hq v₀) src hVG <
          InformationTheory.pmfEntropyBase 2 src.pmf / type2ExpStar ch + ε := by
  let SStar := type2ExpStar ch
  have hS_pos : 0 < SStar := type2ExpStar_pos ch hno hlt
  let H_X := InformationTheory.pmfEntropyBase 2 src.pmf
  let PStar := maxentropicKernel ch SStar
  let hP_stoch := isStochasticMatrix_maxentropicKernel ch SStar
  let hP_supp : ∀ i j, 0 < PStar i j ↔ ch.graph.Adj i j := fun _ _ ↦
    maxentropicKernel_pos_iff_adj ch
  obtain ⟨m, q, hm, hq, ψ, hψ, φ_sh, VG_sh, hVG_sh, v₀, VG, hVG, hcomp_lt, hcost_sh, hmod_lt⟩ :=
    exists_concat_shaping_codes ch hP_stoch hP_supp hlt src hεc
      (mul_pos hεs hS_pos) (mul_pos hε hS_pos)
  have hsh_lt : totalCost φ_sh (uniformSource Bool) hVG_sh < 1 / SStar + ε_sh := by
    have hbr := codeTotalCost_modifiedCostChannel_type2ExpStar ch hno hlt φ_sh
      (uniformSource Bool) hVG_sh
    rw [codeTotalCost_eq_totalCost] at hbr
    have hmul : SStar * totalCost φ_sh (uniformSource Bool) hVG_sh < 1 + ε_sh * SStar := by
      rw [← hbr]; exact hcost_sh
    have hdiv := (lt_div_iff₀' hS_pos).mpr hmul
    have hsplit : (1 + ε_sh * SStar) / SStar = 1 / SStar + ε_sh := by field_simp [hS_pos.ne']
    linarith
  let Φ := concatFSCode ψ hψ φ_sh hq v₀
  have hlower : H_X / SStar ≤ totalCost Φ src hVG := by
    have hf_pos : 0 < expansionFactor Φ src hVG := expansionFactor_pos Φ src hVG hm
    have hflow := isStationaryEdgeFlow_asymptoticEdgeProb Φ src hVG
    have hfeas := shaping_feasibility_entropy_bound Φ src hVG hm
    rw [totalCost_def, asymptoticAvgCost_def]
    exact type2_shaping_flow_bound ch hno hlt hf_pos hflow hfeas
  have hupper : totalCost Φ src hVG < H_X / SStar + ε := by
    have hbr := codeTotalCost_modifiedCostChannel_type2ExpStar ch hno hlt Φ src hVG
    rw [codeTotalCost_eq_totalCost] at hbr
    have hmul : SStar * totalCost Φ src hVG < H_X + ε * SStar := by rw [← hbr]; linarith
    have hdiv := (lt_div_iff₀' hS_pos).mpr hmul
    have hsplit : (H_X + ε * SStar) / SStar = H_X / SStar + ε := by field_simp [hS_pos.ne']
    linarith
  exact ⟨m, q, hm, hq, ψ, hψ, φ_sh, VG_sh, hVG_sh, v₀, VG, hVG,
    hcomp_lt, hsh_lt, hlower, hupper⟩

/-- **Theorem 12 (`state::thm::separation_type1`, `paper.tex:988-991`)**:
for any Type-I pair `(S, f)` (`0 ≤ S`, `0 < f`, `H(S) = H₂(X) / f`) and positive tolerances
`γ, η, ε_comp, δ_sh, η_sh > 0`, there exist an optimal prefix-free lossless block compressor `ψ`
and a binary Type-I optimal shaping code `φ_sh` for `uniformSource Bool` at expansion factor
`f' = f / H₂(X)` (`|A(φ_sh) - W(S)| < δ_sh`, `|f(φ_sh) - f'| < η_sh`) whose concatenation `Φ`
simultaneously satisfies `|A(Φ) - W(S)| < γ` and `|f(Φ) - f| < η`. -/
theorem separation_type1 [Nonempty V] (ch : CostlyChannel V) {X : Type*} [Fintype X] [Nonempty X]
    (src : IIDSource X) (hHX : 0 < InformationTheory.pmfEntropyBase 2 src.pmf)
    {S f : ℝ} (hS : 0 ≤ S) (hf : 0 < f)
    (hH : maxentropicEntropyRate ch S = InformationTheory.pmfEntropyBase 2 src.pmf / f)
    {γ η ε_comp δ_sh η_sh : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (hεc : 0 < ε_comp) (hδ_sh : 0 < δ_sh) (hη_sh : 0 < η_sh) :
    ∃ (m q : ℕ) (_ : 1 ≤ m) (hq : 1 ≤ q)
      (ψ : (Fin m → X) → List Bool) (hψ : InformationTheory.IsPrefixFreeCode ψ)
      (φ_sh : FSCode ch Bool q) (VG_sh : Finset V) (hVG_sh : IsClosedIrredStateSet φ_sh VG_sh)
      (v₀ : V) (VG : Finset V)
      (hVG : IsClosedIrredStateSet (concatFSCode ψ hψ φ_sh hq v₀) VG),
      InformationTheory.expectedCodeLength (wordPMF src m) (fun u ↦ (ψ u).length) / (m : ℝ) <
          InformationTheory.pmfEntropyBase 2 src.pmf + ε_comp ∧
        |asymptoticAvgCost φ_sh (uniformSource Bool) hVG_sh - maxentropicAvgCost ch S| < δ_sh ∧
        |expansionFactor φ_sh (uniformSource Bool) hVG_sh -
          f / InformationTheory.pmfEntropyBase 2 src.pmf| < η_sh ∧
        |asymptoticAvgCost (concatFSCode ψ hψ φ_sh hq v₀) src hVG - maxentropicAvgCost ch S| < γ ∧
        |expansionFactor (concatFSCode ψ hψ φ_sh hq v₀) src hVG - f| < η := by
  let H_X := InformationTheory.pmfEntropyBase 2 src.pmf
  have hlt : 1 < perronRootS ch 0 :=
    one_lt_perronRootS_zero_of_maxentropicEntropyRate_pos ch hHX hf hH
  obtain ⟨δ_main, hδ_main_pos, hequiv_main⟩ := equivalence_type1 ch src hHX hS hf hH hγ hη
  have hHB_eq : InformationTheory.pmfEntropyBase 2 (uniformSource Bool).pmf = 1 := by
    rw [pmfEntropyBase_uniformSource, Fintype.card_bool, Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num)]
  let f' : ℝ := f / H_X
  have hf' : 0 < f' := div_pos hf hHX
  have hH' : maxentropicEntropyRate ch S =
      InformationTheory.pmfEntropyBase 2 (uniformSource Bool).pmf / f' := by
    rw [hH, hHB_eq]; dsimp only [f', H_X]; field_simp [hHX.ne', hf.ne']
  obtain ⟨δ_unif, hδ_unif_pos, hequiv_unif⟩ :=
    equivalence_type1 ch (uniformSource Bool) (by linarith) hS hf' hH' hδ_sh hη_sh
  let P_S := maxentropicKernel ch S
  let hP_stoch := isStochasticMatrix_maxentropicKernel ch S
  let hP_supp : ∀ i j, 0 < P_S i j ↔ ch.graph.Adj i j := fun _ _ ↦
    maxentropicKernel_pos_iff_adj ch
  obtain ⟨m, q, hm, hq, ψ, hψ, φ_sh, VG_sh, hVG_sh, v₀, VG, hVG, hcomp_lt, hcost_sh, hconcat_mod⟩ :=
    exists_concat_shaping_codes ch hP_stoch hP_supp hlt src hεc hδ_unif_pos hδ_main_pos
  have hsh_mod : codeTotalCost (modifiedCostChannel ch P_S hP_stoch hP_supp)
      φ_sh (uniformSource Bool) hVG_sh -
      InformationTheory.pmfEntropyBase 2 (uniformSource Bool).pmf < δ_unif := by
    rw [hHB_eq]; linarith
  obtain ⟨hsh_avg, hsh_f⟩ := hequiv_unif φ_sh hVG_sh hq hsh_mod
  obtain ⟨h_avg, h_f⟩ := hequiv_main (concatFSCode ψ hψ φ_sh hq v₀) hVG hm hconcat_mod
  exact ⟨m, q, hm, hq, ψ, hψ, φ_sh, VG_sh, hVG_sh, v₀, VG, hVG,
    hcomp_lt, hsh_avg, hsh_f, h_avg, h_f⟩

/-- **Theorem 12 (`state::thm::separation_type1`)**, cost-diverse feasibility version:
for any cost-diverse channel `ch` and target expansion factor `f > 0` with
`H_∞ < H₂(X) / f ≤ log₂ λ(0)`, the Type-I optimum `type1MinAvgCostOpt ch (H₂(X) / f)` and target
expansion factor `f` are achieved arbitrarily closely by concatenating a lossless compressor with a
binary Type-I optimal shaping code at `f / H₂(X)`. -/
theorem separation_type1_diverse [Nonempty V] (ch : CostlyChannel V) (hdiv : IsCostDiverse ch)
    {X : Type*} [Fintype X] [Nonempty X] (src : IIDSource X)
    (hHX : 0 < InformationTheory.pmfEntropyBase 2 src.pmf) {f : ℝ} (hf : 0 < f)
    (hlo : maxentropicEntropyRateInf ch < InformationTheory.pmfEntropyBase 2 src.pmf / f)
    (hhi : InformationTheory.pmfEntropyBase 2 src.pmf / f ≤ Real.logb 2 (perronRootS ch 0))
    {γ η ε_comp δ_sh η_sh : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (hεc : 0 < ε_comp) (hδ_sh : 0 < δ_sh) (hη_sh : 0 < η_sh) :
    ∃ (m q : ℕ) (_ : 1 ≤ m) (hq : 1 ≤ q)
      (ψ : (Fin m → X) → List Bool) (hψ : InformationTheory.IsPrefixFreeCode ψ)
      (φ_sh : FSCode ch Bool q) (VG_sh : Finset V) (hVG_sh : IsClosedIrredStateSet φ_sh VG_sh)
      (v₀ : V) (VG : Finset V)
      (hVG : IsClosedIrredStateSet (concatFSCode ψ hψ φ_sh hq v₀) VG),
      InformationTheory.expectedCodeLength (wordPMF src m) (fun u ↦ (ψ u).length) / (m : ℝ) <
          InformationTheory.pmfEntropyBase 2 src.pmf + ε_comp ∧
        |asymptoticAvgCost φ_sh (uniformSource Bool) hVG_sh -
          type1MinAvgCostOpt ch (InformationTheory.pmfEntropyBase 2 src.pmf / f)| < δ_sh ∧
        |expansionFactor φ_sh (uniformSource Bool) hVG_sh -
          f / InformationTheory.pmfEntropyBase 2 src.pmf| < η_sh ∧
        |asymptoticAvgCost (concatFSCode ψ hψ φ_sh hq v₀) src hVG -
          type1MinAvgCostOpt ch (InformationTheory.pmfEntropyBase 2 src.pmf / f)| < γ ∧
        |expansionFactor (concatFSCode ψ hψ φ_sh hq v₀) src hVG - f| < η := by
  rcases eq_or_lt_of_le hhi with heq | hlt0
  · have hS0_eq : maxentropicEntropyRate ch 0 = InformationTheory.pmfEntropyBase 2 src.pmf / f := by
      rw [maxentropicEntropyRate_zero, heq]
    have hopt_eq : type1MinAvgCostOpt ch (InformationTheory.pmfEntropyBase 2 src.pmf / f) =
        maxentropicAvgCost ch 0 := by
      rw [← hS0_eq]
      exact type1MinAvgCostOpt_eq_maxentropicAvgCost ch le_rfl
    simpa only [← hopt_eq] using
      separation_type1 ch src hHX le_rfl hf hS0_eq hγ hη hεc hδ_sh hη_sh
  · rw [← maxentropicEntropyRate_zero ch] at hlt0
    obtain ⟨S, ⟨hS_nn, hS_eq⟩, _⟩ :=
      existsUnique_type1_exp_of_isCostDiverse ch hdiv hlo hlt0
    have hopt_eq : type1MinAvgCostOpt ch (InformationTheory.pmfEntropyBase 2 src.pmf / f) =
        maxentropicAvgCost ch S := by
      rw [← hS_eq]
      exact type1MinAvgCostOpt_eq_maxentropicAvgCost ch hS_nn
    simpa only [← hopt_eq] using
      separation_type1 ch src hHX hS_nn hf hS_eq hγ hη hεc hδ_sh hη_sh

private lemma const_of_stochastic_isIrreducible_mulVec_one {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_irr : P.IsIrreducible) {u : V → ℝ}
    (hPu : P *ᵥ u = (1 : ℝ) • u) : ∀ i j : V, u i = u j := by
  classical
  by_cases hE : IsEmpty V
  · intro i; exact False.elim (hE.false i)
  have hNE : Nonempty V := not_isEmpty_iff.mp hE
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset V) u Finset.univ_nonempty
  have hconst_max : ∀ k : V, u k = u i₀ := by
    have hstep : ∀ x y : V, 0 < P x y → u x = u i₀ → u y = u i₀ := by
      intro x y hPxy hx_max
      have hmul : ∑ j : V, P x j * (u i₀ - u j) = 0 := by
        have hx_eq : ∑ j : V, P x j * u j = u x := by
          simpa [Matrix.mulVec, dotProduct] using congrFun hPu x
        have h1 : ∑ j : V, P x j * u i₀ = u i₀ := by
          rw [← Finset.sum_mul, hP_stoch.row_sum x, one_mul]
        have hsub : ∀ j : V, P x j * (u i₀ - u j) = P x j * u i₀ - P x j * u j :=
          fun j ↦ by ring
        simp_rw [hsub, Finset.sum_sub_distrib, h1, hx_eq, hx_max, sub_self]
      have hnn : ∀ j ∈ (Finset.univ : Finset V), 0 ≤ P x j * (u i₀ - u j) := fun j _ ↦
        mul_nonneg (hP_stoch.nonneg x j) (sub_nonneg.mpr (hi₀_max j (Finset.mem_univ j)))
      have hy0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hmul y (Finset.mem_univ y)
      have hdiff0 : u i₀ - u y = 0 := (mul_eq_zero.mp hy0).resolve_left hPxy.ne'
      linarith
    intro k
    obtain ⟨p, _⟩ := hP_irr.connected i₀ k
    let _ : Quiver V := P.toQuiver
    have hind : ∀ {t : V}, Quiver.Path i₀ t → u t = u i₀ := by
      intro t q
      induction q with
      | nil => rfl
      | cons _ e ih => exact hstep _ _ e.down ih
    exact hind p
  intro i j
  exact (hconst_max i).trans (hconst_max j).symm

/-- Parameters of the `S`-tilted modified channel `w'_S = modifiedCostChannel ch (maxentropicKernel
ch S)` (`paper.tex:817, 992`): `w'_S` has no cost-0 cycle, `1 < λ_{w'_S}(0) = λ(0)`, unique
Type-II exponent `S⋆(w'_S) = 1`, stationary kernel `P_{w'_S}(1) = P(S)`, entropy rate
`H_{w'_S}(1) = H(S)`, and average cost `W_{w'_S}(1) = H(S)`. -/
theorem modifiedChannel_type2_params [Nonempty V] (ch : CostlyChannel V)
    (hlt : 1 < perronRootS ch 0) (S : ℝ) :
    let P_S := maxentropicKernel ch S
    let hP_stoch := isStochasticMatrix_maxentropicKernel ch S
    let hP_supp : ∀ i j, 0 < P_S i j ↔ ch.graph.Adj i j := fun _ _ ↦
      maxentropicKernel_pos_iff_adj ch
    let wCh := modifiedCostChannel ch P_S hP_stoch hP_supp
    NoCostZeroCycle wCh ∧
      1 < perronRootS wCh 0 ∧
      costEnumMatrix wCh 1 = P_S ∧
      type2ExpStar wCh = 1 ∧
      maxentropicKernel wCh 1 = P_S ∧
      maxentropicDist wCh 1 = maxentropicDist ch S ∧
      maxentropicEntropyRate wCh 1 = maxentropicEntropyRate ch S ∧
      maxentropicAvgCost wCh 1 = maxentropicEntropyRate ch S := by
  classical
  intro P_S hP_stoch hP_supp wCh
  have hno : NoCostZeroCycle wCh := modifiedChannel_noCostZeroCycle ch hP_stoch hP_supp hlt
  have hD0 : costEnumMatrix wCh 0 = costEnumMatrix ch 0 := by
    ext i j
    by_cases hij : ch.graph.Adj i j
    · have hij' : wCh.graph.Adj i j := by rwa [modifiedCostChannel_graph]
      simp only [costEnumMatrix_apply_of_adj wCh hij', costEnumMatrix_apply_of_adj ch hij,
        neg_zero, zero_mul, Real.rpow_zero]
    · have hij' : ¬ wCh.graph.Adj i j := by rwa [modifiedCostChannel_graph]
      rw [costEnumMatrix_apply_of_not_adj wCh hij', costEnumMatrix_apply_of_not_adj ch hij]
  have hlt' : 1 < perronRootS wCh 0 := by
    rwa [perronRootS_def, hD0, ← perronRootS_def]
  have hD1 : costEnumMatrix wCh 1 = P_S := by
    ext i j
    by_cases hij : ch.graph.Adj i j
    · have hij' : wCh.graph.Adj i j := by rwa [modifiedCostChannel_graph]
      rw [costEnumMatrix_apply_of_adj wCh hij', modifiedCostChannel_cost, neg_one_mul,
        two_rpow_neg_modifiedCost_eq ch hP_supp hij]
    · have hij' : ¬ wCh.graph.Adj i j := by rwa [modifiedCostChannel_graph]
      rw [costEnumMatrix_apply_of_not_adj wCh hij']
      exact (maxentropicKernel_eq_zero_of_not_adj ch hij).symm
  have hmul1 : costEnumMatrix wCh 1 *ᵥ (fun _ : V ↦ (1 : ℝ)) =
      (1 : ℝ) • (fun _ : V ↦ (1 : ℝ)) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul, hD1]
    exact hP_stoch.row_sum i
  have hlam1 : perronRootS wCh 1 = 1 := by
    rw [perronRootS_def]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec (costEnumMatrix_isIrreducible wCh 1)
      zero_le_one (fun _ ↦ zero_lt_one) hmul1
  have hSstar1 : type2ExpStar wCh = 1 := (eq_type2ExpStar_of_perronRootS_eq_one wCh hno hlam1).symm
  have hDu := mulVec_rightPerronVec wCh 1
  rw [hlam1, hD1] at hDu
  have hu_const : ∀ i j : V, rightPerronVec wCh 1 i = rightPerronVec wCh 1 j :=
    const_of_stochastic_isIrreducible_mulVec_one hP_stoch
      (maxentropicKernel_isIrreducible ch S) hDu
  have hker1 : maxentropicKernel wCh 1 = P_S := by
    ext i j
    by_cases hij : ch.graph.Adj i j
    · rw [maxentropicKernel_apply, hD1, hlam1, one_mul, hu_const i j]
      have hu_ne : rightPerronVec wCh 1 j ≠ 0 := (rightPerronVec_pos wCh 1 j).ne'
      field_simp [hu_ne]
    · rw [maxentropicKernel_eq_zero_of_not_adj wCh (by rwa [modifiedCostChannel_graph])]
      exact (maxentropicKernel_eq_zero_of_not_adj ch hij).symm
  have hU_S := (maxentropicKernel_isIrreducible ch S).isUnichain hP_stoch
  have hdist1 : maxentropicDist wCh 1 = maxentropicDist ch S := by
    have hs1 := isStationaryMeasure_maxentropicDist wCh 1
    have hs2 := isStationaryMeasure_maxentropicDist ch S
    rw [hker1] at hs1
    exact (hU_S.eq_stationary (isProbDist_maxentropicDist wCh 1) hs1).trans
      (hU_S.eq_stationary (isProbDist_maxentropicDist ch S) hs2).symm
  have hH1 : maxentropicEntropyRate wCh 1 = maxentropicEntropyRate ch S := by
    rw [maxentropicEntropyRate_def, maxentropicEntropyRate_def, hker1, hdist1]
  have hW1 : maxentropicAvgCost wCh 1 = maxentropicEntropyRate ch S := by
    have heq := maxentropicEntropyRate_eq wCh 1
    rw [hlam1, Real.logb_one, zero_add, one_mul, hH1] at heq
    exact heq.symm
  exact ⟨hno, hlt', hD1, hSstar1, hker1, hdist1, hH1, hW1⟩

/-- **Section V.C Remark (`paper.tex:992`)**:
in Theorem 12 (`separation_type1`), the optimal binary Type-I shaping code `φ_sh` at expansion
factor `f' = f / H₂(X)` on `ch` is equivalently an asymptotically optimal binary Type-II shaping
code for `uniformSource Bool` on the `S`-tilted channel `w'_S` (`S⋆(w'_S) = 1`), and at `S = S⋆`
is an asymptotically optimal Type-II shaping code on `ch` itself via Theorem 9
(`equivalence_type1to2`). -/
theorem separation_type1_via_type2 [Nonempty V] (ch : CostlyChannel V) {X : Type*} [Fintype X]
    [Nonempty X] (src : IIDSource X) (hHX : 0 < InformationTheory.pmfEntropyBase 2 src.pmf)
    {S f : ℝ} (hS : 0 ≤ S) (hf : 0 < f)
    (hH : maxentropicEntropyRate ch S = InformationTheory.pmfEntropyBase 2 src.pmf / f)
    {γ η ε_comp δ_sh η_sh : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (hεc : 0 < ε_comp) (hδ_sh : 0 < δ_sh) (hη_sh : 0 < η_sh) :
    let P_S := maxentropicKernel ch S
    let hP_stoch := isStochasticMatrix_maxentropicKernel ch S
    let hP_supp : ∀ i j, 0 < P_S i j ↔ ch.graph.Adj i j := fun _ _ ↦
      maxentropicKernel_pos_iff_adj ch
    let wCh := modifiedCostChannel ch P_S hP_stoch hP_supp
    ∃ (m q : ℕ) (_ : 1 ≤ m) (hq : 1 ≤ q)
      (ψ : (Fin m → X) → List Bool) (hψ : InformationTheory.IsPrefixFreeCode ψ)
      (φ_sh : FSCode ch Bool q) (VG_sh : Finset V) (hVG_sh : IsClosedIrredStateSet φ_sh VG_sh)
      (v₀ : V) (VG : Finset V)
      (hVG : IsClosedIrredStateSet (concatFSCode ψ hψ φ_sh hq v₀) VG),
      type2ExpStar wCh = 1 ∧
        InformationTheory.pmfEntropyBase 2 (uniformSource Bool).pmf /
            maxentropicEntropyRate wCh 1 =
          f / InformationTheory.pmfEntropyBase 2 src.pmf ∧
        codeTotalCost wCh φ_sh (uniformSource Bool) hVG_sh <
          InformationTheory.pmfEntropyBase 2 (uniformSource Bool).pmf / type2ExpStar wCh +
            δ_sh ∧
        |asymptoticAvgCost φ_sh (uniformSource Bool) hVG_sh - maxentropicAvgCost ch S| < δ_sh ∧
        |expansionFactor φ_sh (uniformSource Bool) hVG_sh -
          f / InformationTheory.pmfEntropyBase 2 src.pmf| < η_sh ∧
        InformationTheory.expectedCodeLength (wordPMF src m) (fun u ↦ (ψ u).length) / (m : ℝ) <
          InformationTheory.pmfEntropyBase 2 src.pmf + ε_comp ∧
        |asymptoticAvgCost (concatFSCode ψ hψ φ_sh hq v₀) src hVG - maxentropicAvgCost ch S| < γ ∧
        |expansionFactor (concatFSCode ψ hψ φ_sh hq v₀) src hVG - f| < η := by
  intro P_S hP_stoch hP_supp wCh
  have hlt : 1 < perronRootS ch 0 :=
    one_lt_perronRootS_zero_of_maxentropicEntropyRate_pos ch hHX hf hH
  obtain ⟨_, _, _, hSstar1, _, _, hH1, _⟩ := modifiedChannel_type2_params ch hlt S
  obtain ⟨δ_main, hδ_main_pos, hequiv_main⟩ := equivalence_type1 ch src hHX hS hf hH hγ hη
  have hHB_eq : InformationTheory.pmfEntropyBase 2 (uniformSource Bool).pmf = 1 := by
    rw [pmfEntropyBase_uniformSource, Fintype.card_bool, Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num)]
  let H_X := InformationTheory.pmfEntropyBase 2 src.pmf
  let f' : ℝ := f / H_X
  have hf' : 0 < f' := div_pos hf hHX
  have hH' : maxentropicEntropyRate ch S =
      InformationTheory.pmfEntropyBase 2 (uniformSource Bool).pmf / f' := by
    rw [hH, hHB_eq]; dsimp only [f', H_X]; field_simp [hHX.ne', hf.ne']
  obtain ⟨δ_unif, hδ_unif_pos, hequiv_unif⟩ :=
    equivalence_type1 ch (uniformSource Bool) (by linarith) hS hf' hH' hδ_sh hη_sh
  obtain ⟨m, q, hm, hq, ψ, hψ, φ_sh, VG_sh, hVG_sh, v₀, VG, hVG, hcomp_lt, hcost_sh, hconcat_mod⟩ :=
    exists_concat_shaping_codes ch hP_stoch hP_supp hlt src hεc (lt_min hδ_unif_pos hδ_sh)
      hδ_main_pos
  have hsh_mod : codeTotalCost wCh φ_sh (uniformSource Bool) hVG_sh -
      InformationTheory.pmfEntropyBase 2 (uniformSource Bool).pmf < δ_unif := by
    rw [hHB_eq]
    have h1 : min δ_unif δ_sh ≤ δ_unif := min_le_left _ _
    change codeTotalCost wCh φ_sh (uniformSource Bool) hVG_sh < 1 + min δ_unif δ_sh at hcost_sh
    linarith
  obtain ⟨hsh_avg, hsh_f⟩ := hequiv_unif φ_sh hVG_sh hq hsh_mod
  have hsh_t2 : codeTotalCost wCh φ_sh (uniformSource Bool) hVG_sh <
      InformationTheory.pmfEntropyBase 2 (uniformSource Bool).pmf / type2ExpStar wCh + δ_sh := by
    rw [hHB_eq, hSstar1, div_one]
    have h1 : min δ_unif δ_sh ≤ δ_sh := min_le_right _ _
    change codeTotalCost wCh φ_sh (uniformSource Bool) hVG_sh < 1 + min δ_unif δ_sh at hcost_sh
    linarith
  obtain ⟨h_avg, h_f⟩ := hequiv_main (concatFSCode ψ hψ φ_sh hq v₀) hVG hm hconcat_mod
  have hf'_wCh : InformationTheory.pmfEntropyBase 2 (uniformSource Bool).pmf /
      maxentropicEntropyRate wCh 1 = f / H_X := by
    rw [hHB_eq, hH1, hH]
    dsimp only [H_X]
    field_simp [hHX.ne', hf.ne']
  exact ⟨m, q, hm, hq, ψ, hψ, φ_sh, VG_sh, hVG_sh, v₀, VG, hVG,
    hSstar1, hf'_wCh, hsh_t2, hsh_avg, hsh_f, hcomp_lt, h_avg, h_f⟩

/-- Concrete non-vacuity witness on `flashMemoryChannel` and the biased `(1/3, 2/3)` binary
i.i.d. source demonstrating that the joint hypotheses of both `separation_type2` (Theorem 11) and
`separation_type1` (Theorem 12) hold simultaneously at `(S⋆, f⋆)` for a non-uniform source. -/
theorem flashMemoryChannel_separation_witness :
    let w : Bool → ENNReal := fun b ↦ if b then 1 / 3 else 2 / 3
    have hw : ∑ b : Bool, w b = 1 := by
      rw [Fintype.sum_bool]
      simp only [w, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.add_div, show (1 : ENNReal) + 2 = 3 by norm_num,
        ENNReal.div_self (by norm_num) (by simp)]
    let src : IIDSource Bool :=
      ⟨PMF.ofFintype w hw, fun b ↦ by cases b <;> simp [w]⟩
    let SStar := type2ExpStar flashMemoryChannel
    let fStar := InformationTheory.pmfEntropyBase 2 src.pmf /
      maxentropicEntropyRate flashMemoryChannel SStar
    NoCostZeroCycle flashMemoryChannel ∧
      1 < perronRootS flashMemoryChannel 0 ∧
      0 < InformationTheory.pmfEntropyBase 2 src.pmf ∧
      0 ≤ SStar ∧
      0 < fStar ∧
      maxentropicEntropyRate flashMemoryChannel SStar =
        InformationTheory.pmfEntropyBase 2 src.pmf / fStar := by
  intro w hw src SStar fStar
  have h1 := flashMemoryChannel_type2_witness.1
  have hS_pos : 0 < SStar :=
    type2ExpStar_pos flashMemoryChannel flashMemoryChannel_noCostZeroCycle h1
  have hHS_pos : 0 < maxentropicEntropyRate flashMemoryChannel SStar :=
    maxentropicEntropyRate_type2ExpStar_pos flashMemoryChannel flashMemoryChannel_noCostZeroCycle h1
  have hHX_pos : 0 < InformationTheory.pmfEntropyBase 2 src.pmf := by
    have hnn := InformationTheory.pmfEntropyBase_nonneg 2 src.pmf
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hsh : InformationTheory.pmfShannonEntropyReal src.pmf = 0 := by
      rw [InformationTheory.pmfEntropyBase_def] at h0
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rcases div_eq_zero_iff.mp h0.symm with h | h
      · simpa [InformationTheory.pmfShannonEntropyReal_def] using h
      · exact absurd h (by simpa using hlog2)
    obtain ⟨a, ha⟩ := (InformationTheory.pmfShannonEntropyReal_eq_zero_iff src.pmf).mp hsh
    have hba := congrFun (congrArg DFunLike.coe ha) (!a)
    cases a <;> simp [src, w, PMF.pure_apply] at hba
  have hf_pos : 0 < fStar := div_pos hHX_pos hHS_pos
  refine ⟨flashMemoryChannel_noCostZeroCycle, h1, hHX_pos, hS_pos.le, hf_pos, ?_⟩
  dsimp only [fStar]
  field_simp [hHS_pos.ne']

end SeparationTheorems

end Papers.arxiv_2205_03731

end
