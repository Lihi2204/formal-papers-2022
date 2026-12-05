module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2205_02168.AlgebraicCharBase
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.ProofSystems

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Signed Multilinear Decomposition to Line Formulations (Section 6.1–6.2)

Provides `restrictML`, finite partial matchings, and `linePtrFormulation_of_signed_decomp`
turning a signed multilinear decomposition of `1` into an `EoL` or `SoL` pointer formulation.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL

public section

/-! ### Restriction and finite partial-matching helpers for Lemmas 5 and 8 -/

/-- Restrict a multilinear polynomial `p` by fixing variables in `W` according to `α : W → Bool`. -/
public noncomputable def restrictML {V : Type*} [DecidableEq V] (p : MLPoly V ℤ)
    (W : Finset V) (α : W → Bool) : MLPoly V ℤ :=
  p.sum fun S c => if ∀ v : W, v.1 ∈ S → α v = true then Finsupp.single (S \ W) c else 0

/-- Override Boolean assignment `y` on the variable subset `W` using `α : W → Bool`. -/
@[expose] public def patchAssign {V : Type*} [DecidableEq V] (W : Finset V) (α : W → Bool)
    (y : V → Bool) : V → Bool :=
  fun v => if h : v ∈ W then α ⟨v, h⟩ else y v

public theorem patchAssign_apply {V : Type*} [DecidableEq V] (W : Finset V) (α : W → Bool)
    (y : V → Bool) (v : V) :
    patchAssign W α y v = if h : v ∈ W then α ⟨v, h⟩ else y v := rfl

public theorem evalML_restrictML {V : Type*} [DecidableEq V] (p : MLPoly V ℤ)
    (W : Finset V) (α : W → Bool) (y : V → Bool) :
    evalML (restrictML p W α) y = evalML p (patchAssign W α y) := by
  classical
  unfold restrictML
  rw [evalML_finsupp_sum]
  conv_rhs => rw [evalML_eq_sum]; rw [Finsupp.sum]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hα : ∀ v : W, v.1 ∈ S → α v = true
  · rw [ite_eq_left_iff.mpr (fun hn => (hn hα).elim)]
    rw [evalML_single]
    congr 1
    have hiff : (∀ v ∈ S \ W, y v = true) ↔ (∀ v ∈ S, patchAssign W α y v = true) := by
      constructor
      · intro h v hv
        unfold patchAssign
        split_ifs with hvW
        · exact hα ⟨v, hvW⟩ hv
        · exact h v (Finset.mem_sdiff.mpr ⟨hv, hvW⟩)
      · intro h v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvW⟩
        have := h v hvS
        simpa [patchAssign, hvW] using this
    by_cases h : ∀ v ∈ S \ W, y v = true
    · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim),
        ite_eq_left_iff.mpr (fun hn => (hn (hiff.mp h)).elim)]
    · rw [ite_eq_right_iff.mpr (fun hp => (h hp).elim),
        ite_eq_right_iff.mpr (fun hp => (h (hiff.mpr hp)).elim)]
  · rw [ite_eq_right_iff.mpr (fun hp => (hα hp).elim)]
    rw [evalML_zero]
    push Not at hα
    rcases hα with ⟨⟨v, hvW⟩, hvS, hvF⟩
    have hnot : ¬ ∀ w ∈ S, patchAssign W α y w = true := fun hall => by
      have := hall v hvS
      simp [patchAssign, hvW, hvF] at this
    rw [ite_eq_right_iff.mpr (fun hn => (hnot hn).elim), mul_zero]

public theorem restrictML_apply_eq {V : Type*} [DecidableEq V] (p : MLPoly V ℤ)
    (W : Finset V) (α : W → Bool) (R : Finset V) :
    restrictML p W α R =
      ∑ S ∈ p.support.filter (fun S => (∀ v : W, v.1 ∈ S → α v = true) ∧ S \ W = R), p S := by
  classical
  unfold restrictML
  rw [Finsupp.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  dsimp only
  by_cases hα : ∀ v : W, v.1 ∈ S → α v = true
  · rw [ite_eq_left_iff.mpr (fun h => (h hα).elim)]
    by_cases hR : S \ W = R
    · rw [ite_eq_left_iff.mpr (fun h => (h ⟨hα, hR⟩).elim), hR, Finsupp.single_eq_same]
    · rw [ite_eq_right_iff.mpr (fun h => (hR h.2).elim), Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h => (hR h).elim)]
  · rw [ite_eq_right_iff.mpr (fun h => (hα h).elim),
      ite_eq_right_iff.mpr (fun h => (hα h.1).elim),
      Finsupp.coe_zero, Pi.zero_apply]

/-- Canonical partial matching between two finite sets `A, B : Finset ι` with `A.card ≤ B.card`:
returns `(fwd, bwd)` where `fwd` maps every `a ∈ A` into `B`, `bwd` maps its image back to `A`,
and `fwd`/`bwd` are mutual inverses on `A` and `fwd(A)`. -/
private noncomputable def finsetPartialMatch {ι : Type*} [DecidableEq ι]
    (A B : Finset ι) (hcard : A.card ≤ B.card) :
    (ι → Option ι) × (ι → Option ι) :=
  let eA := A.equivFin
  let eB := B.equivFin
  let fwd : ι → Option ι := fun a =>
    if ha : a ∈ A then
      some (eB.symm ⟨(eA ⟨a, ha⟩).val, lt_of_lt_of_le (eA ⟨a, ha⟩).isLt hcard⟩).val
    else none
  let bwd : ι → Option ι := fun b =>
    if hb : b ∈ B then
      if hlt : (eB ⟨b, hb⟩).val < A.card then
        some (eA.symm ⟨(eB ⟨b, hb⟩).val, hlt⟩).val
      else none
    else none
  (fwd, bwd)

private theorem finsetPartialMatch_spec {ι : Type*} [DecidableEq ι]
    (A B : Finset ι) (hcard : A.card ≤ B.card) :
    let m := finsetPartialMatch A B hcard
    (∀ a ∈ A, ∃ b ∈ B, m.1 a = some b ∧ m.2 b = some a) ∧
    (∀ a, a ∉ A → m.1 a = none) ∧
    (∀ b, b ∉ B → m.2 b = none) ∧
    (∀ b a, m.2 b = some a → a ∈ A ∧ b ∈ B ∧ m.1 a = some b) ∧
    (A.card = B.card → ∀ b ∈ B, ∃ a ∈ A, m.2 b = some a ∧ m.1 a = some b) := by
  intro m
  let eA := A.equivFin
  let eB := B.equivFin
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    let k : Fin B.card := ⟨(eA ⟨a, ha⟩).val, lt_of_lt_of_le (eA ⟨a, ha⟩).isLt hcard⟩
    let b := (eB.symm k).val
    have hb : b ∈ B := (eB.symm k).property
    refine ⟨b, hb, ?_, ?_⟩
    · simp [m, finsetPartialMatch, ha, b, k, eA, eB]
    · dsimp +zeta only [m, finsetPartialMatch]
      simp only [hb, ↓reduceDIte]
      split_ifs with hlt'
      · congr 1
        have heB : eB ⟨b, hb⟩ = k := eB.apply_symm_apply k
        have hidx : (⟨(eB ⟨b, hb⟩).val, hlt'⟩ : Fin A.card) = eA ⟨a, ha⟩ :=
          Fin.ext (congrArg (Fin.val (n := B.card)) heB)
        rw [hidx, eA.symm_apply_apply]
      · exfalso; apply hlt'
        have heB : eB ⟨b, hb⟩ = k := eB.apply_symm_apply k
        rw [heB]; exact (eA ⟨a, ha⟩).isLt
  · intro a ha; simp [m, finsetPartialMatch, ha]
  · intro b hb; simp [m, finsetPartialMatch, hb]
  · intro b a hba
    by_cases hb : b ∈ B
    · simp only [m, finsetPartialMatch, hb, ↓reduceDIte] at hba
      by_cases hlt : (eB ⟨b, hb⟩).val < A.card
      · simp only [eB, hlt, ↓reduceDIte] at hba
        injection hba with ha_eq
        have ha : a ∈ A := ha_eq ▸ (eA.symm ⟨(eB ⟨b, hb⟩).val, hlt⟩).property
        refine ⟨ha, hb, ?_⟩
        simp only [m, finsetPartialMatch, ha, ↓reduceDIte]
        congr 1
        have heA : eA ⟨a, ha⟩ = ⟨(eB ⟨b, hb⟩).val, hlt⟩ := by
          have : (⟨a, ha⟩ : {x // x ∈ A}) = eA.symm ⟨(eB ⟨b, hb⟩).val, hlt⟩ :=
            Subtype.ext ha_eq.symm
          rw [this, eA.apply_symm_apply]
        have hidx : (⟨(eA ⟨a, ha⟩).val, lt_of_lt_of_le (eA ⟨a, ha⟩).isLt hcard⟩ : Fin B.card) =
            eB ⟨b, hb⟩ := Fin.ext (congrArg (Fin.val (n := A.card)) heA)
        rw [hidx, eB.symm_apply_apply]
      · simp only [eB, hlt, ↓reduceDIte] at hba; cases hba
    · simp only [m, finsetPartialMatch, hb, ↓reduceDIte] at hba; cases hba
  · intro heq b hb
    have hlt : (eB ⟨b, hb⟩).val < A.card := by rw [heq]; exact (eB ⟨b, hb⟩).isLt
    let a := (eA.symm ⟨(eB ⟨b, hb⟩).val, hlt⟩).val
    have ha : a ∈ A := (eA.symm ⟨(eB ⟨b, hb⟩).val, hlt⟩).property
    refine ⟨a, ha, ?_, ?_⟩
    · simp [m, finsetPartialMatch, hb, hlt, a, eA, eB]
    · simp only [m, finsetPartialMatch, ha, ↓reduceDIte]
      congr 1
      have heA : eA ⟨a, ha⟩ = ⟨(eB ⟨b, hb⟩).val, hlt⟩ := eA.apply_symm_apply _
      have hidx : (⟨(eA ⟨a, ha⟩).val, lt_of_lt_of_le (eA ⟨a, ha⟩).isLt hcard⟩ : Fin B.card) =
          eB ⟨b, hb⟩ := Fin.ext (congrArg (Fin.val (n := A.card)) heA)
      rw [hidx, eB.symm_apply_apply]

/-- Helper: finite signed-copy node type for multilinear polynomials `P : Fin K → MLPoly V ℤ`
plus the distinguished node `none` representing `-1` (monomial `∅`, sign `-`). -/
private abbrev SignedNode {V : Type*} {K : ℕ} (P : Fin K → MLPoly V ℤ) :=
  Option ((i : Fin K) × (S : (P i).support) × Fin (P i S.1).natAbs)

private noncomputable instance instFintypeSignedNode {V : Type*} {K : ℕ}
    (P : Fin K → MLPoly V ℤ) : Fintype (SignedNode P) := by
  classical
  infer_instance

private def signedNodeMonomial {V : Type*} {K : ℕ} {P : Fin K → MLPoly V ℤ} :
    SignedNode P → Finset V
  | none => ∅
  | some ⟨_, S, _⟩ => S.1

private def signedNodeIsPos {V : Type*} {K : ℕ} {P : Fin K → MLPoly V ℤ} :
    SignedNode P → Bool
  | none => false
  | some ⟨i, S, _⟩ => decide (0 < P i S.1)

private theorem card_signedNode {V : Type*} {K : ℕ} (P : Fin K → MLPoly V ℤ) :
    Fintype.card (SignedNode P) = 1 + ∑ i : Fin K, unaryNormML (P i) := by
  classical
  simp only [SignedNode, Fintype.card_option, Fintype.card_sigma, Fintype.card_fin,
    Finset.univ_eq_attach, unaryNormML_eq_sum, Nat.add_comm 1]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_attach (P i).support (fun S => (P i S).natAbs)]

private theorem int_sum_eq_card_pos_sub_neg {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ a ∈ s, f a) =
      ((∑ a ∈ s.filter (fun a => 0 < f a), (f a).natAbs : ℕ) : ℤ) -
      ((∑ a ∈ s.filter (fun a => f a < 0), (f a).natAbs : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert, Finset.filter_insert]
    by_cases hpos : 0 < f a
    · have hnot : ¬ f a < 0 := by omega
      have hna : a ∉ s.filter (fun a => 0 < f a) := by simp [ha]
      simp only [hpos, hnot, ↓reduceIte]
      rw [Finset.sum_insert hna, Nat.cast_add]
      have habs : ((f a).natAbs : ℤ) = f a := Int.natAbs_of_nonneg (le_of_lt hpos)
      omega
    · by_cases hneg : f a < 0
      · have hna : a ∉ s.filter (fun a => f a < 0) := by simp [ha]
        simp only [hpos, hneg, ↓reduceIte]
        rw [Finset.sum_insert hna, Nat.cast_add]
        have habs : ((f a).natAbs : ℤ) = -f a := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
        omega
      · have h0 : f a = 0 := by omega
        simp only [hpos, hneg, ↓reduceIte]
        rw [h0, zero_add]
        exact ih

private theorem card_signedNode_filter_eq {V : Type*} {K : ℕ}
    (P : Fin K → MLPoly V ℤ) (i : Fin K) (pred : Finset V → Prop) [DecidablePred pred]
    (pos : Bool) :
    (Finset.univ.filter fun u : SignedNode P =>
      (match u with
      | none => false
      | some ⟨j, S, _⟩ => decide (j = i ∧ pred S.1 ∧ decide (0 < P j S.1) = pos)) = true).card =
    ∑ S ∈ (P i).support.filter (fun S => pred S ∧ decide (0 < P i S) = pos), (P i S).natAbs := by
  classical
  let s1 := Finset.univ.filter fun u : SignedNode P =>
    (match u with
    | none => false
    | some ⟨j, S, _⟩ => decide (j = i ∧ pred S.1 ∧ decide (0 < P j S.1) = pos)) = true
  let s2 := ((P i).support.filter (fun S => pred S ∧ decide (0 < P i S) = pos)).biUnion
    fun S => (Finset.univ : Finset (Fin (P i S).natAbs)).image fun c =>
      if hS : S ∈ (P i).support then (some ⟨i, ⟨S, hS⟩, c⟩ : SignedNode P) else none
  have heq : s1 = s2 := by
    ext u
    simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image]
    cases u with
    | none =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro S hS c hEq
      have hSm : S ∈ (P i).support := hS.1
      simp only [hSm, ↓reduceDIte] at hEq
      exact Option.some_ne_none _ hEq
    | some x =>
      rcases x with ⟨j, ⟨S, hS⟩, c⟩
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨rfl, hp, hpos⟩
        refine ⟨S, ⟨hS, hp, hpos⟩, c, ?_⟩
        simp [hS]
      · rintro ⟨S', ⟨hS', hp', hpos'⟩, c', heq'⟩
        simp only [hS', ↓reduceDIte, Option.some.injEq, Sigma.mk.injEq] at heq'
        rcases heq' with ⟨rfl, hrest⟩
        have hS_eq : S' = S := by
          have := eq_of_heq hrest
          exact congrArg (fun z : (T : (P i).support) × Fin (P i T.1).natAbs => z.1.1) this
        subst hS_eq
        exact ⟨rfl, hp', hpos'⟩
  change s1.card = _
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hSm : S ∈ (P i).support := (Finset.mem_filter.mp hS).1
    rw [Finset.card_image_of_injective]
    · simp
    · intro c₁ c₂ hEq
      simp only [hSm, ↓reduceDIte, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hEq
      exact hEq
  · intro S₁ hS₁ S₂ hS₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rcases Finset.mem_image.mp hu1 with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp hu2 with ⟨c₂, _, hEq⟩
    have hSm1 := (Finset.mem_filter.mp hS₁).1
    have hSm2 := (Finset.mem_filter.mp hS₂).1
    simp only [hSm1, hSm2, ↓reduceDIte, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq,
      true_and] at hEq
    have := congrArg Subtype.val hEq.1
    exact hne this.symm

/-- Build a `LinePtrFormulation` from a list of multilinear polynomials `P : Fin K → MLPoly V ℤ`
summing to `1`, given for each group `i : Fin K` a variable subset `W i` and a witness-clause
condition on `(i, α)` (`main.tex:1043-1087, 1161-1214`). -/
public theorem linePtrFormulation_of_signed_decomp {V O : Type*} [DecidableEq V]
    {R : TotalSearchProblem V O} {K : ℕ} (P : Fin K → MLPoly V ℤ)
    (hsum : (∑ i : Fin K, P i) = Finsupp.single ∅ 1)
    (W : Fin K → Finset V) (out : Fin K → O) (d : ℕ) (isEoL : Bool)
    (hdeg : ∀ i : Fin K, ∀ S ∈ (P i).support, (W i ∪ S).card ≤ d)
    (hgroup : ∀ (i : Fin K) (α : W i → Bool),
      (∀ x : V → Bool, (∀ v : W i, x v.1 = α v) → R.rel x (out i)) ∨
      (restrictML (P i) (W i) α = 0) ∨
      (isEoL = false ∧ (∀ S ∈ (P i).support, S ⊆ W i) ∧ restrictML (P i) (W i) α ∅ ≤ 0)) :
    let L := 1 + ∑ i : Fin K, unaryNormML (P i)
    have : NeZero L := ⟨by omega⟩
    ∃ F : LinePtrFormulation R L isEoL, F.HasDepth d := by
  classical
  intro L
  have : NeZero L := ⟨by omega⟩
  have hcardL : Fintype.card (SignedNode P) = L := card_signedNode P
  -- Construct an equivalence `eNode : SignedNode P ≃ Fin L` sending `none ↦ 0`!
  let zFin : Fin L := ⟨0, Nat.pos_of_ne_zero (NeZero.ne L)⟩
  let eRaw : SignedNode P ≃ Fin L := Fintype.equivFinOfCardEq hcardL
  let eNode : SignedNode P ≃ Fin L := eRaw.trans (Equiv.swap (eRaw none) zFin)
  have heNode_none : eNode none = zFin := by simp [eNode]
  have heNode_eq_zero_iff : ∀ u : SignedNode P, (eNode u).val = 0 ↔ u = none := by
    intro u
    constructor
    · intro h
      have hu : eNode u = eNode none := by rw [heNode_none]; exact Fin.ext h
      exact eNode.injective hu
    · intro h; subst h; rw [heNode_none]
  -- Outer matching: for each monomial `S`, `Neg(S).card = Pos(S).card`.
  let outerNeg (S : Finset V) : Finset (SignedNode P) :=
    Finset.univ.filter fun u => signedNodeMonomial u = S ∧ signedNodeIsPos u = false
  let outerPos (S : Finset V) : Finset (SignedNode P) :=
    Finset.univ.filter fun u => signedNodeMonomial u = S ∧ signedNodeIsPos u = true
  have houter_card : ∀ S : Finset V, (outerNeg S).card = (outerPos S).card := by
    intro S
    have hcoeff : (∑ i : Fin K, P i S) - (if S = ∅ then (1 : ℤ) else 0) = 0 := by
      have h1 := congrArg (fun f : MLPoly V ℤ => f S) hsum
      have hsum_app : (∑ i : Fin K, P i) S = ∑ i : Fin K, P i S := by
        induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
        | empty => simp
        | insert a s ha _ => simp [Finset.sum_insert ha]
      rw [hsum_app, Finsupp.single_apply] at h1
      have hcomm : (if (∅ : Finset V) = S then (1 : ℤ) else 0) =
          if S = ∅ then 1 else 0 := by
        by_cases h : S = ∅ <;> simp [h, eq_comm]
      rw [hcomm] at h1
      omega
    have hpos_card : (outerPos S).card =
        ∑ i : Fin K, if 0 < P i S then (P i S).natAbs else 0 := by
      have hpart : outerPos S =
          (Finset.univ : Finset (Fin K)).biUnion fun i =>
            Finset.univ.filter fun u : SignedNode P =>
              (match u with
              | none => false
              | some ⟨j, T, _⟩ => decide (j = i ∧ T.1 = S ∧ decide (0 < P j T.1) = true)) =
                true := by
        ext u
        simp only [outerPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        cases u with
        | none => simp [signedNodeIsPos]
        | some x =>
          rcases x with ⟨j, T, c⟩
          simp [signedNodeMonomial, signedNodeIsPos]
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [card_signedNode_filter_eq P i (fun T => T = S) true]
        by_cases hgt : 0 < P i S
        · have hmem : S ∈ (P i).support := Finsupp.mem_support_iff.mpr (by omega)
          have hfilt : (P i).support.filter (fun T => T = S ∧ decide (0 < P i T) = true) =
              {S} := by
            ext T; simp only [Finset.mem_filter, Finset.mem_singleton, decide_eq_true_eq]
            constructor
            · rintro ⟨_, rfl, _⟩; rfl
            · rintro rfl; exact ⟨hmem, rfl, hgt⟩
          rw [hfilt]; simp [hgt]
        · have hfilt : (P i).support.filter (fun T => T = S ∧ decide (0 < P i T) = true) =
              ∅ := by
            ext T; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
              decide_eq_true_eq]
            rintro _ rfl; exact hgt
          rw [hfilt]; simp [hgt]
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u h1 h2
        cases u with
        | none => simp at h1
        | some x =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at h1 h2
          exact hne (h1.1.symm.trans h2.1)
    have hneg_card : (outerNeg S).card =
        (if S = ∅ then 1 else 0) + ∑ i : Fin K, if P i S < 0 then (P i S).natAbs else 0 := by
      have hsplit : outerNeg S =
          (if S = ∅ then {(none : SignedNode P)} else ∅) ∪
          (Finset.univ : Finset (Fin K)).biUnion fun i =>
            Finset.univ.filter fun u : SignedNode P =>
              (match u with
              | none => false
              | some ⟨j, T, _⟩ => decide (j = i ∧ T.1 = S ∧ decide (0 < P j T.1) = false)) =
                true := by
        ext u
        simp only [outerNeg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion]
        cases u with
        | none =>
          by_cases hS : S = ∅
          · subst hS; simp [signedNodeMonomial, signedNodeIsPos]
          · simp [signedNodeMonomial, signedNodeIsPos, hS, eq_comm]
        | some x =>
          rcases x with ⟨j, T, c⟩
          by_cases hS : S = ∅ <;> simp [signedNodeMonomial, signedNodeIsPos, hS]
      rw [hsplit, Finset.card_union_of_disjoint]
      · congr 1
        · split_ifs <;> simp
        · rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [card_signedNode_filter_eq P i (fun T => T = S) false]
            by_cases hlt : P i S < 0
            · have hmem : S ∈ (P i).support := Finsupp.mem_support_iff.mpr (by omega)
              have hnot : ¬ 0 < P i S := by omega
              have hfilt : (P i).support.filter (fun T => T = S ∧ decide (0 < P i T) = false) =
                  {S} := by
                ext T; simp only [Finset.mem_filter, Finset.mem_singleton, decide_eq_false_iff_not]
                constructor
                · rintro ⟨_, rfl, _⟩; rfl
                · rintro rfl; exact ⟨hmem, rfl, hnot⟩
              rw [hfilt]; simp [hlt]
            · have hfilt : (P i).support.filter (fun T => T = S ∧ decide (0 < P i T) = false) =
                  ∅ := by
                ext T; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
                  decide_eq_false_iff_not]
                rintro hTm rfl hnot
                have hne0 := Finsupp.mem_support_iff.mp hTm
                omega
              rw [hfilt]; simp [hlt]
          · intro i₁ _ i₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro u h1 h2
            cases u with
            | none => simp at h1
            | some x =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at h1 h2
              exact hne (h1.1.symm.trans h2.1)
      · rw [Finset.disjoint_left]
        intro u h1 h2
        split_ifs at h1
        · simp only [Finset.mem_singleton] at h1; subst h1; simp at h2
        · simp at h1
    have hdiff := int_sum_eq_card_pos_sub_neg Finset.univ (fun i : Fin K => P i S)
    simp only [Finset.sum_filter] at hdiff
    have hcast : ((outerPos S).card : ℤ) - ((outerNeg S).card : ℤ) =
        (∑ i : Fin K, P i S) - (if S = ∅ then (1 : ℤ) else 0) := by
      rw [hpos_card, hneg_card, hdiff, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
      have h1 : (∑ i : Fin K, ((if 0 < P i S then (P i S).natAbs else 0 : ℕ) : ℤ)) =
          ∑ i : Fin K, if 0 < P i S then ((P i S).natAbs : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      have h2 : (∑ i : Fin K, ((if P i S < 0 then (P i S).natAbs else 0 : ℕ) : ℤ)) =
          ∑ i : Fin K, if P i S < 0 then ((P i S).natAbs : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      have h3 : ((if S = ∅ then (1 : ℕ) else 0 : ℕ) : ℤ) = if S = ∅ then 1 else 0 := by
        split_ifs <;> simp
      rw [h1, h2, h3]
      omega
    omega
  -- Inner matching on group `i`, restriction `α : W i → Bool`, remainder `R : Finset V`:
  let innerPos (i : Fin K) (α : W i → Bool) (R : Finset V) : Finset (SignedNode P) :=
    Finset.univ.filter fun u =>
      (match u with
      | none => false
      | some ⟨j, S, _⟩ =>
        decide (j = i ∧ ((∀ v : W i, v.1 ∈ S.1 → α v = true) ∧ S.1 \ W i = R) ∧
          decide (0 < P j S.1) = true)) = true
  let innerNeg (i : Fin K) (α : W i → Bool) (R : Finset V) : Finset (SignedNode P) :=
    Finset.univ.filter fun u =>
      (match u with
      | none => false
      | some ⟨j, S, _⟩ =>
        decide (j = i ∧ ((∀ v : W i, v.1 ∈ S.1 → α v = true) ∧ S.1 \ W i = R) ∧
          decide (0 < P j S.1) = false)) = true
  have hinner_diff : ∀ (i : Fin K) (α : W i → Bool) (R : Finset V),
      ((innerPos i α R).card : ℤ) - ((innerNeg i α R).card : ℤ) =
        restrictML (P i) (W i) α R := by
    intro i α R
    rw [restrictML_apply_eq, int_sum_eq_card_pos_sub_neg]
    have hp := card_signedNode_filter_eq P i
      (fun S => (∀ v : W i, v.1 ∈ S → α v = true) ∧ S \ W i = R) true
    have hn := card_signedNode_filter_eq P i
      (fun S => (∀ v : W i, v.1 ∈ S → α v = true) ∧ S \ W i = R) false
    have hfp : ((P i).support.filter (fun S =>
        ((∀ v : W i, v.1 ∈ S → α v = true) ∧ S \ W i = R) ∧ decide (0 < P i S) = true)) =
        ((P i).support.filter (fun S =>
          (∀ v : W i, v.1 ∈ S → α v = true) ∧ S \ W i = R)).filter (fun S => 0 < P i S) := by
      ext S; simp [and_assoc]
    have hfn : ((P i).support.filter (fun S =>
        ((∀ v : W i, v.1 ∈ S → α v = true) ∧ S \ W i = R) ∧ decide (0 < P i S) = false)) =
        ((P i).support.filter (fun S =>
          (∀ v : W i, v.1 ∈ S → α v = true) ∧ S \ W i = R)).filter (fun S => P i S < 0) := by
      ext S
      simp only [Finset.mem_filter, decide_eq_false_iff_not, and_assoc]
      constructor
      · rintro ⟨hS, h1, h2, hnot⟩
        have hne0 := Finsupp.mem_support_iff.mp hS
        exact ⟨hS, h1, h2, by omega⟩
      · rintro ⟨hS, h1, h2, hlt⟩
        exact ⟨hS, h1, h2, by omega⟩
    dsimp only [innerPos, innerNeg]
    rw [hp, hn, hfp, hfn]
  -- Define partner functions `outerFwd`/`outerBwd` (`Neg → Pos`)
  -- and `innerFwd`/`innerBwd` (`Pos → Neg`).
  let outerFwd (u : SignedNode P) : Option (SignedNode P) :=
    (finsetPartialMatch (outerNeg (signedNodeMonomial u)) (outerPos (signedNodeMonomial u))
      (le_of_eq (houter_card _))).1 u
  let outerBwd (u : SignedNode P) : Option (SignedNode P) :=
    (finsetPartialMatch (outerNeg (signedNodeMonomial u)) (outerPos (signedNodeMonomial u))
      (le_of_eq (houter_card _))).2 u
  -- Inner matching: only active when `restrictML = 0` (perfect `+ ↔ -`) OR `isEoL = false ∧
  -- P i supported in W i ∧ restrictML ∅ ≤ 0` (all `+` matched into `-`).
  let innerPartner (i : Fin K) (α : W i → Bool) (R : Finset V) :
      (SignedNode P → Option (SignedNode P)) × (SignedNode P → Option (SignedNode P)) :=
    if hle : (innerPos i α R).card ≤ (innerNeg i α R).card ∧
        (restrictML (P i) (W i) α = 0 ∨
          (isEoL = false ∧ (∀ S ∈ (P i).support, S ⊆ W i) ∧ restrictML (P i) (W i) α ∅ ≤ 0)) then
      finsetPartialMatch (innerPos i α R) (innerNeg i α R) hle.1
    else (fun _ => none, fun _ => none)
  -- Helper: compute `succ` and `pred` of `u : SignedNode P` as a function of `x : V → Bool`
  -- depending ONLY on `W i ∪ S` (or `∅` for `none`).
  let succNode (u : SignedNode P) (x : V → Bool) : Fin L :=
    match u with
    | none =>
      match outerFwd none with
      | some w => eNode w
      | none => zFin
    | some ⟨i, S, c⟩ =>
      if ∀ v ∈ S.1, x v = true then
        if signedNodeIsPos u = false then
          match outerFwd u with
          | some w => eNode w
          | none => zFin
        else
          let α : W i → Bool := fun v => x v.1
          match (innerPartner i α (S.1 \ W i)).1 u with
          | some w => eNode w
          | none => zFin
      else zFin
  let predNode (u : SignedNode P) (x : V → Bool) : Fin L :=
    match u with
    | none => zFin
    | some ⟨i, S, c⟩ =>
      if ∀ v ∈ S.1, x v = true then
        if signedNodeIsPos u = true then
          match outerBwd u with
          | some w => eNode w
          | none => zFin
        else
          let α : W i → Bool := fun v => x v.1
          match (innerPartner i α (S.1 \ W i)).2 u with
          | some w => eNode w
          | none => zFin
      else zFin
  -- Query variables needed for node `u`: `∅` for `none`, `W i ∪ S` for `some ⟨i, S, _⟩`.
  let nodeVars : SignedNode P → List V
    | none => []
    | some ⟨i, S, _⟩ => (W i ∪ S.1).toList
  have hdep_succ : ∀ (u : SignedNode P) (x : V → Bool),
      succNode u (fun v => if v ∈ nodeVars u then x v else false) = succNode u x := by
    intro u x
    cases u with
    | none => rfl
    | some z =>
      rcases z with ⟨i, S, c⟩
      have hS : ∀ v ∈ S.1, (if v ∈ nodeVars (some ⟨i, S, c⟩) then x v else false) = x v := by
        intro v hv
        have : v ∈ nodeVars (some ⟨i, S, c⟩) :=
          Finset.mem_toList.mpr (Finset.mem_union_right _ hv)
        simp [this]
      have hW : ∀ v : W i, (if v.1 ∈ nodeVars (some ⟨i, S, c⟩) then x v.1 else false) = x v.1 := by
        intro v
        have : v.1 ∈ nodeVars (some ⟨i, S, c⟩) :=
          Finset.mem_toList.mpr (Finset.mem_union_left _ v.2)
        simp [this]
      dsimp only [succNode]
      have hiff : (∀ v ∈ S.1, (if v ∈ nodeVars (some ⟨i, S, c⟩) then x v else false) = true) ↔
          (∀ v ∈ S.1, x v = true) :=
        ⟨fun h v hv => by rw [← hS v hv]; exact h v hv,
         fun h v hv => by rw [hS v hv]; exact h v hv⟩
      have hα : (fun v : W i => if v.1 ∈ nodeVars (some ⟨i, S, c⟩) then x v.1 else false) =
          fun v : W i => x v.1 := funext hW
      by_cases hsat : ∀ v ∈ S.1, x v = true
      · rw [ite_eq_left_iff.mpr (fun h => (h (hiff.mpr hsat)).elim),
          ite_eq_left_iff.mpr (fun h => (h hsat).elim)]
        rw [hα]
      · rw [ite_eq_right_iff.mpr (fun h => (hsat (hiff.mp h)).elim),
          ite_eq_right_iff.mpr (fun h => (hsat h).elim)]
  have hdep_pred : ∀ (u : SignedNode P) (x : V → Bool),
      predNode u (fun v => if v ∈ nodeVars u then x v else false) = predNode u x := by
    intro u x
    cases u with
    | none => rfl
    | some z =>
      rcases z with ⟨i, S, c⟩
      have hS : ∀ v ∈ S.1, (if v ∈ nodeVars (some ⟨i, S, c⟩) then x v else false) = x v := by
        intro v hv
        have : v ∈ nodeVars (some ⟨i, S, c⟩) :=
          Finset.mem_toList.mpr (Finset.mem_union_right _ hv)
        simp [this]
      have hW : ∀ v : W i, (if v.1 ∈ nodeVars (some ⟨i, S, c⟩) then x v.1 else false) = x v.1 := by
        intro v
        have : v.1 ∈ nodeVars (some ⟨i, S, c⟩) :=
          Finset.mem_toList.mpr (Finset.mem_union_left _ v.2)
        simp [this]
      dsimp only [predNode]
      have hiff : (∀ v ∈ S.1, (if v ∈ nodeVars (some ⟨i, S, c⟩) then x v else false) = true) ↔
          (∀ v ∈ S.1, x v = true) :=
        ⟨fun h v hv => by rw [← hS v hv]; exact h v hv,
         fun h v hv => by rw [hS v hv]; exact h v hv⟩
      have hα : (fun v : W i => if v.1 ∈ nodeVars (some ⟨i, S, c⟩) then x v.1 else false) =
          fun v : W i => x v.1 := funext hW
      by_cases hsat : ∀ v ∈ S.1, x v = true
      · rw [ite_eq_left_iff.mpr (fun h => (h (hiff.mpr hsat)).elim),
          ite_eq_left_iff.mpr (fun h => (h hsat).elim)]
        rw [hα]
      · rw [ite_eq_right_iff.mpr (fun h => (hsat (hiff.mp h)).elim),
          ite_eq_right_iff.mpr (fun h => (hsat h).elim)]
  let fallbackO : O := Classical.choose (R.total fun _ => false)
  let succDT (v : Fin L) : DecisionTree V (Fin L) :=
    DecisionTree.queryAll (succNode (eNode.symm v)) (nodeVars (eNode.symm v)) (fun _ => false)
  let predDT (v : Fin L) : DecisionTree V (Fin L) :=
    DecisionTree.queryAll (predNode (eNode.symm v)) (nodeVars (eNode.symm v)) (fun _ => false)
  let solDT (v : Fin L) : DecisionTree V O :=
    match eNode.symm v with
    | none => DecisionTree.leaf fallbackO
    | some ⟨i, _, _⟩ => DecisionTree.leaf (out i)
  have hsucc_eval : ∀ v x, (succDT v).eval x = succNode (eNode.symm v) x := fun v x => by
    simp only [succDT, DecisionTree.eval_queryAll]
    exact hdep_succ (eNode.symm v) x
  have hpred_eval : ∀ v x, (predDT v).eval x = predNode (eNode.symm v) x := fun v x => by
    simp only [predDT, DecisionTree.eval_queryAll]
    exact hdep_pred (eNode.symm v) x
  -- Core correctness: check `lineHasOut` and `lineHasIn` for every node `u`.
  refine ⟨{
    succ := succDT
    pred := predDT
    sol := solDT
    correct := fun x v hv => by
      let y : LineVar L → Bool := fun
        | (false, u, t) => bitOfNat (finBits L) ((succDT u).eval x).val t
        | (true, u, t) => bitOfNat (finBits L) ((predDT u).eval x).val t
      have hls : ∀ w, lineSucc y w = succNode (eNode.symm w) x := fun w => by
        change decodeFin L (bitOfNat (finBits L) ((succDT w).eval x).val) = _
        have hlt : ((succDT w).eval x).val < 2 ^ finBits L :=
          lt_of_lt_of_le ((succDT w).eval x).isLt (le_two_pow_finBits L)
        simp only [decodeFin_eq_dite]
        rw [decodeNat_bitOfNat hlt, dite_eq_left ((succDT w).eval x).isLt, Fin.eta, hsucc_eval]
      have hlp : ∀ w, linePred y w = predNode (eNode.symm w) x := fun w => by
        change decodeFin L (bitOfNat (finBits L) ((predDT w).eval x).val) = _
        have hlt : ((predDT w).eval x).val < 2 ^ finBits L :=
          lt_of_lt_of_le ((predDT w).eval x).isLt (le_two_pow_finBits L)
        simp only [decodeFin_eq_dite]
        rw [decodeNat_bitOfNat hlt, dite_eq_left ((predDT w).eval x).isLt, Fin.eta, hpred_eval]
      -- Every active `-` node has an outgoing outer edge; every active `+` node has an incoming
      -- outer edge.
      have houter_out : ∀ u : SignedNode P, signedNodeIsPos u = false →
          (∀ a ∈ signedNodeMonomial u, x a = true) → lineHasOut y (eNode u) := by
        intro u hneg hsat
        have hu_mem : u ∈ outerNeg (signedNodeMonomial u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hneg⟩
        obtain ⟨w, hw_mem, hfwd, hbwd⟩ :=
          (finsetPartialMatch_spec _ _ (le_of_eq (houter_card (signedNodeMonomial u)))).1 u hu_mem
        have hw_mon : signedNodeMonomial w = signedNodeMonomial u :=
          (Finset.mem_filter.mp hw_mem).2.1
        have hw_pos : signedNodeIsPos w = true := (Finset.mem_filter.mp hw_mem).2.2
        have hw_ne_none : w ≠ none := by intro h; subst h; simp [signedNodeIsPos] at hw_pos
        have hsu : succNode u x = eNode w := by
          cases u with
          | none => simp only [succNode, outerFwd, hfwd]
          | some z =>
            rcases z with ⟨i, S, c⟩
            change ∀ a ∈ S.1, x a = true at hsat
            have hfwd' : outerFwd (some ⟨i, S, c⟩) = some w := hfwd
            dsimp only [succNode]
            rw [ite_eq_left_iff.mpr (fun h => (h hsat).elim)]
            simp only [hneg, ↓reduceIte, hfwd']
        have hpw : predNode w x = eNode u := by
          cases w with
          | none => exact (hw_ne_none rfl).elim
          | some z =>
            rcases z with ⟨i, S, c⟩
            have hsatw : ∀ a ∈ S.1, x a = true := by
              change ∀ a ∈ signedNodeMonomial (some ⟨i, S, c⟩), x a = true
              rw [hw_mon]; exact hsat
            have hbwd' : outerBwd (some ⟨i, S, c⟩) = some u := by
              unfold outerBwd; rw [hw_mon]; exact hbwd
            dsimp only [predNode]
            rw [ite_eq_left_iff.mpr (fun h => (h hsatw).elim)]
            simp only [hw_pos, ↓reduceIte, hbwd']
        refine ⟨?_, ?_⟩
        · rw [hls, Equiv.symm_apply_apply, hsu]
          intro h0; exact hw_ne_none ((heNode_eq_zero_iff w).mp h0)
        · rw [hls, Equiv.symm_apply_apply, hsu, hlp, Equiv.symm_apply_apply, hpw]
      have houter_in : ∀ u : SignedNode P, signedNodeIsPos u = true →
          (∀ a ∈ signedNodeMonomial u, x a = true) → lineHasIn y (eNode u) := by
        intro u hpos hsat
        have hu_mem : u ∈ outerPos (signedNodeMonomial u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hpos⟩
        obtain ⟨w, hw_mem, hbwd, hfwd⟩ :=
          (finsetPartialMatch_spec _ _ (le_of_eq (houter_card (signedNodeMonomial u)))).2.2.2.2
            (houter_card _) u hu_mem
        have hw_mon : signedNodeMonomial w = signedNodeMonomial u :=
          (Finset.mem_filter.mp hw_mem).2.1
        have hw_neg : signedNodeIsPos w = false := (Finset.mem_filter.mp hw_mem).2.2
        have hu_ne_none : u ≠ none := by intro h; subst h; simp [signedNodeIsPos] at hpos
        have hpu : predNode u x = eNode w := by
          cases u with
          | none => exact (hu_ne_none rfl).elim
          | some z =>
            rcases z with ⟨i, S, c⟩
            change ∀ a ∈ S.1, x a = true at hsat
            have hbwd' : outerBwd (some ⟨i, S, c⟩) = some w := hbwd
            dsimp only [predNode]
            rw [ite_eq_left_iff.mpr (fun h => (h hsat).elim)]
            simp only [hpos, ↓reduceIte, hbwd']
        have hsw : succNode w x = eNode u := by
          cases w with
          | none =>
            have hfwd' : outerFwd none = some u := by
              unfold outerFwd; rw [hw_mon]; exact hfwd
            simp only [succNode, hfwd']
          | some z =>
            rcases z with ⟨i, S, c⟩
            have hsatw : ∀ a ∈ S.1, x a = true := by
              change ∀ a ∈ signedNodeMonomial (some ⟨i, S, c⟩), x a = true
              rw [hw_mon]; exact hsat
            have hfwd' : outerFwd (some ⟨i, S, c⟩) = some u := by
              unfold outerFwd; rw [hw_mon]; exact hfwd
            dsimp only [succNode]
            rw [ite_eq_left_iff.mpr (fun h => (h hsatw).elim)]
            simp only [hw_neg, ↓reduceIte, hfwd']
        refine ⟨fun h0 => hu_ne_none ((heNode_eq_zero_iff u).mp h0), ?_⟩
        rw [hlp, Equiv.symm_apply_apply, hpu, hls, Equiv.symm_apply_apply, hsw]
      -- Case-analyze `u = eNode.symm v`.
      cases hu : eNode.symm v with
      | none =>
        exfalso
        have hv_eq : v = eNode none := by rw [← hu, Equiv.apply_symm_apply]
        have hv0 : v.val = 0 := by rw [hv_eq, heNode_none]
        have hout0 : lineHasOut y v := by
          rw [hv_eq]
          exact houter_out none rfl (by simp [signedNodeMonomial])
        cases isEoL <;> simp only [↓reduceIte, Bool.false_eq_true, eolRel_iff, solRel_iff] at hv
        · rcases hv with ⟨_, hno⟩ | ⟨hne0, _⟩
          · exact hno hout0
          · exact hne0 hv0
        · rcases hv with (⟨_, hno⟩ | ⟨hne0, _⟩) | ⟨hne0, _⟩
          · exact hno hout0
          · exact hne0 hv0
          · exact hne0 hv0
      | some z =>
        rcases z with ⟨i, S, c⟩
        have hv_eq : v = eNode (some ⟨i, S, c⟩) := by rw [← hu, Equiv.apply_symm_apply]
        have hsol_eq : (solDT v).eval x = out i := by simp [solDT, hu, DecisionTree.eval_leaf]
        rw [hsol_eq]
        -- Must have `∀ a ∈ S.1, x a = true` (otherwise `succNode = predNode = zFin`, so neither
        -- `lineHasOut` nor `lineHasIn`, contradicting `hv` since `v.val ≠ 0`!).
        have hv_ne0 : v.val ≠ 0 := by
          rw [hv_eq]; intro h0; exact Option.some_ne_none _ ((heNode_eq_zero_iff _).mp h0)
        have hsatS : ∀ a ∈ S.1, x a = true := by
          by_contra hnsat
          have hno_out : ¬ lineHasOut y v := by
            intro ho
            have h1 := ho.1
            rw [hls, hu] at h1
            simp [succNode, hnsat, zFin] at h1
          have hno_in : ¬ lineHasIn y v := by
            intro hi
            have h1 := hi.2
            rw [hlp, hu] at h1
            simp only [predNode, hnsat, ↓reduceIte] at h1
            -- `predNode` is `zFin`, whose `succ` is a `+` node (`outerFwd none`), Wait: what if
            -- `outerFwd none = some ⟨i, S, c⟩`? Then `S = ∅`, so `∀ a ∈ ∅, x a = true`!
            have hls0 : lineSucc y zFin = eNode (Option.getD (outerFwd none) none) := by
              rw [hls, ← heNode_none, Equiv.symm_apply_apply]
              simp only [succNode]
              cases outerFwd none <;> simp [heNode_none]
            have hu_mem0 : (none : SignedNode P) ∈ outerNeg ∅ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
            obtain ⟨w, hw_mem, hfwd, _⟩ :=
              (finsetPartialMatch_spec _ _ (le_of_eq (houter_card ∅))).1 none hu_mem0
            have hw_mon : signedNodeMonomial w = ∅ := (Finset.mem_filter.mp hw_mem).2.1
            have hfwd_eq : outerFwd none = some w := hfwd
            rw [hls0, hfwd_eq] at h1
            simp only [Option.getD_some] at h1
            have hw_eq : w = some ⟨i, S, c⟩ := eNode.injective (h1.trans hv_eq)
            rw [hw_eq] at hw_mon
            exact hnsat (by simp [signedNodeMonomial] at hw_mon; simp [hw_mon])
          cases isEoL <;> simp only [↓reduceIte, Bool.false_eq_true, eolRel_iff, solRel_iff,
            lineProperSink_iff, lineProperSource_iff] at hv
          · rcases hv with ⟨h0, _⟩ | ⟨_, hi, _⟩
            · exact hv_ne0 h0
            · exact hno_in hi
          · rcases hv with (⟨h0, _⟩ | ⟨_, hi, _⟩) | ⟨_, _, ho⟩
            · exact hv_ne0 h0
            · exact hno_in hi
            · exact hno_out ho
        -- Apply `hgroup i α` where `α := fun a : W i => x a.1`!
        let α : W i → Bool := fun a => x a.1
        rcases hgroup i α with hrel | hzero | ⟨hisF, hsubW, hle0⟩
        · exact hrel x (fun _ => rfl)
        · -- `restrictML (P i) (W i) α = 0`: perfect inner matching on `(i, α, S \ W i)`, so `v`
          -- has BOTH `lineHasOut` AND `lineHasIn` — contradicting `hv`!
          exfalso
          let R := S.1 \ W i
          have hcard_in : (innerPos i α R).card = (innerNeg i α R).card := by
            have hd := hinner_diff i α R
            rw [hzero] at hd; simp at hd; omega
          have hcond_in : (innerPos i α R).card ≤ (innerNeg i α R).card ∧
              (restrictML (P i) (W i) α = 0 ∨
                (isEoL = false ∧ (∀ T ∈ (P i).support, T ⊆ W i) ∧
                  restrictML (P i) (W i) α ∅ ≤ 0)) :=
            ⟨le_of_eq hcard_in, Or.inl hzero⟩
          have hsurv : ∀ a : W i, a.1 ∈ S.1 → α a = true := fun a ha => hsatS a.1 ha
          have hboth : lineHasOut y v ∧ lineHasIn y v := by
            cases hpos : signedNodeIsPos (some ⟨i, S, c⟩)
            · refine ⟨by rw [hv_eq]; exact houter_out _ hpos hsatS, ?_⟩
              have hmem : (some ⟨i, S, c⟩ : SignedNode P) ∈ innerNeg i α R := by
                simp only [innerNeg, Finset.mem_filter, Finset.mem_univ, true_and,
                  decide_eq_true_eq]
                exact ⟨⟨hsurv, rfl⟩, hpos⟩
              obtain ⟨w, hw_mem, hbwd, hfwd⟩ :=
                (finsetPartialMatch_spec _ _ hcond_in.1).2.2.2.2 hcard_in _ hmem
              cases w with
              | none => simp [innerPos] at hw_mem
              | some z' =>
                rcases z' with ⟨j', T', c'⟩
                simp only [innerPos, Finset.mem_filter, Finset.mem_univ, true_and,
                  decide_eq_true_eq] at hw_mem
                rcases hw_mem with ⟨rfl, ⟨hsurv', hR'⟩, hpos'⟩
                have hsatT : ∀ a ∈ T'.1, x a = true := by
                  intro a ha
                  by_cases haW : a ∈ W j'
                  · exact hsurv' ⟨a, haW⟩ ha
                  · have haR : a ∈ R := by rw [← hR']; exact Finset.mem_sdiff.mpr ⟨ha, haW⟩
                    exact hsatS a (Finset.mem_sdiff.mp haR).1
                have hpu : predNode (some ⟨j', S, c⟩) x = eNode (some ⟨j', T', c'⟩) := by
                  dsimp only [predNode]
                  rw [ite_eq_left_iff.mpr (fun h => (h hsatS).elim)]
                  simp only [hpos, Bool.false_eq_true, ↓reduceIte]
                  change (match (innerPartner j' α R).2 (some ⟨j', S, c⟩) with
                    | some w => eNode w | none => zFin) = _
                  have hip : innerPartner j' α R = finsetPartialMatch (innerPos j' α R)
                      (innerNeg j' α R) hcond_in.1 := dite_eq_left hcond_in
                  rw [hip, hbwd]
                have hsw : succNode (some ⟨j', T', c'⟩) x = eNode (some ⟨j', S, c⟩) := by
                  have hposT : signedNodeIsPos (some ⟨j', T', c'⟩) = true := decide_eq_true hpos'
                  dsimp only [succNode]
                  rw [ite_eq_left_iff.mpr (fun h => (h hsatT).elim)]
                  simp only [hposT, Bool.true_eq_false, ↓reduceIte]
                  change (match (innerPartner j' α (T'.1 \ W j')).1 (some ⟨j', T', c'⟩) with
                    | some w => eNode w | none => zFin) = _
                  rw [hR']
                  have hip : innerPartner j' α R = finsetPartialMatch (innerPos j' α R)
                      (innerNeg j' α R) hcond_in.1 := dite_eq_left hcond_in
                  rw [hip, hfwd]
                refine ⟨hv_ne0, ?_⟩
                rw [hlp, hu, hpu, hls, Equiv.symm_apply_apply, hsw, hv_eq]
            · refine ⟨?_, by rw [hv_eq]; exact houter_in _ hpos hsatS⟩
              have hmem : (some ⟨i, S, c⟩ : SignedNode P) ∈ innerPos i α R := by
                simp only [innerPos, Finset.mem_filter, Finset.mem_univ, true_and,
                  decide_eq_true_eq]
                exact ⟨⟨hsurv, rfl⟩, of_decide_eq_true hpos⟩
              obtain ⟨w, hw_mem, hfwd, hbwd⟩ :=
                (finsetPartialMatch_spec _ _ hcond_in.1).1 _ hmem
              cases w with
              | none => simp [innerNeg] at hw_mem
              | some z' =>
                rcases z' with ⟨j', T', c'⟩
                simp only [innerNeg, Finset.mem_filter, Finset.mem_univ, true_and,
                  decide_eq_true_eq] at hw_mem
                rcases hw_mem with ⟨rfl, ⟨hsurv', hR'⟩, hneg'⟩
                have hsatT : ∀ a ∈ T'.1, x a = true := by
                  intro a ha
                  by_cases haW : a ∈ W j'
                  · exact hsurv' ⟨a, haW⟩ ha
                  · have haR : a ∈ R := by rw [← hR']; exact Finset.mem_sdiff.mpr ⟨ha, haW⟩
                    exact hsatS a (Finset.mem_sdiff.mp haR).1
                have hsu : succNode (some ⟨j', S, c⟩) x = eNode (some ⟨j', T', c'⟩) := by
                  dsimp only [succNode]
                  rw [ite_eq_left_iff.mpr (fun h => (h hsatS).elim)]
                  simp only [hpos, Bool.true_eq_false, ↓reduceIte]
                  change (match (innerPartner j' α R).1 (some ⟨j', S, c⟩) with
                    | some w => eNode w | none => zFin) = _
                  have hip : innerPartner j' α R = finsetPartialMatch (innerPos j' α R)
                      (innerNeg j' α R) hcond_in.1 := dite_eq_left hcond_in
                  rw [hip, hfwd]
                have hpw : predNode (some ⟨j', T', c'⟩) x = eNode (some ⟨j', S, c⟩) := by
                  have hnegT : signedNodeIsPos (some ⟨j', T', c'⟩) = false := hneg'
                  dsimp only [predNode]
                  rw [ite_eq_left_iff.mpr (fun h => (h hsatT).elim)]
                  simp only [hnegT, Bool.false_eq_true, ↓reduceIte]
                  change (match (innerPartner j' α (T'.1 \ W j')).2 (some ⟨j', T', c'⟩) with
                    | some w => eNode w | none => zFin) = _
                  rw [hR']
                  have hip : innerPartner j' α R = finsetPartialMatch (innerPos j' α R)
                      (innerNeg j' α R) hcond_in.1 := dite_eq_left hcond_in
                  rw [hip, hbwd]
                refine ⟨fun h0 => Option.some_ne_none _ ((heNode_eq_zero_iff _).mp (by
                  rw [hls, hu, hsu] at h0; exact h0)), ?_⟩
                rw [hls, hu, hsu, hlp, Equiv.symm_apply_apply, hpw, hv_eq]
          cases isEoL <;> simp only [↓reduceIte, Bool.false_eq_true, eolRel_iff, solRel_iff,
            lineProperSink_iff, lineProperSource_iff] at hv
          · rcases hv with ⟨h0, _⟩ | ⟨_, _, hno⟩
            · exact hv_ne0 h0
            · exact hno hboth.1
          · rcases hv with (⟨h0, _⟩ | ⟨_, _, hno⟩) | ⟨_, hni, _⟩
            · exact hv_ne0 h0
            · exact hno hboth.1
            · exact hni hboth.2
        · -- `isEoL = false`, `P i` supported in `W i`, `restrictML ∅ ≤ 0`:
          -- EVERY node in `V_i` has `lineHasOut` (either outer edge if `-`, or inner edge if `+`),
          -- so NO node in `V_i` can be a `SoL` sink!
          exfalso
          simp only [hisF, Bool.false_eq_true, ↓reduceIte, solRel_iff, lineProperSink_iff] at hv
          have hno_out : ¬ lineHasOut y v := by
            rcases hv with ⟨h0, _⟩ | ⟨_, _, hno⟩
            · exact (hv_ne0 h0).elim
            · exact hno
          apply hno_out
          cases hpos : signedNodeIsPos (some ⟨i, S, c⟩)
          · rw [hv_eq]; exact houter_out _ hpos hsatS
          · have hR0 : S.1 \ W i = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (hsubW S.1 S.2)
            have hcard_le : (innerPos i α ∅).card ≤ (innerNeg i α ∅).card := by
              have hd := hinner_diff i α ∅; omega
            have hcond_in : (innerPos i α ∅).card ≤ (innerNeg i α ∅).card ∧
                (restrictML (P i) (W i) α = 0 ∨
                  (isEoL = false ∧ (∀ T ∈ (P i).support, T ⊆ W i) ∧
                    restrictML (P i) (W i) α ∅ ≤ 0)) :=
              ⟨hcard_le, Or.inr ⟨hisF, hsubW, hle0⟩⟩
            have hsurv : ∀ a : W i, a.1 ∈ S.1 → α a = true := fun a ha => hsatS a.1 ha
            have hmem : (some ⟨i, S, c⟩ : SignedNode P) ∈ innerPos i α ∅ := by
              simp only [innerPos, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
              exact ⟨⟨hsurv, hR0⟩, of_decide_eq_true hpos⟩
            obtain ⟨w, hw_mem, hfwd, hbwd⟩ :=
              (finsetPartialMatch_spec _ _ hcond_in.1).1 _ hmem
            cases w with
            | none => simp [innerNeg] at hw_mem
            | some z' =>
              rcases z' with ⟨j', T', c'⟩
              simp only [innerNeg, Finset.mem_filter, Finset.mem_univ, true_and,
                decide_eq_true_eq] at hw_mem
              rcases hw_mem with ⟨rfl, ⟨hsurv', hR'⟩, hneg'⟩
              have hsatT : ∀ a ∈ T'.1, x a = true := fun a ha =>
                hsurv' ⟨a, hsubW T'.1 T'.2 ha⟩ ha
              have hsu : succNode (some ⟨j', S, c⟩) x = eNode (some ⟨j', T', c'⟩) := by
                dsimp only [succNode]
                rw [ite_eq_left_iff.mpr (fun h => (h hsatS).elim)]
                simp only [hpos, Bool.true_eq_false, ↓reduceIte]
                change (match (innerPartner j' α (S.1 \ W j')).1 (some ⟨j', S, c⟩) with
                  | some w => eNode w | none => zFin) = _
                rw [hR0]
                have hip : innerPartner j' α ∅ = finsetPartialMatch (innerPos j' α ∅)
                    (innerNeg j' α ∅) hcond_in.1 := dite_eq_left hcond_in
                rw [hip, hfwd]
              have hpw : predNode (some ⟨j', T', c'⟩) x = eNode (some ⟨j', S, c⟩) := by
                have hnegT : signedNodeIsPos (some ⟨j', T', c'⟩) = false := hneg'
                dsimp only [predNode]
                rw [ite_eq_left_iff.mpr (fun h => (h hsatT).elim)]
                simp only [hnegT, Bool.false_eq_true, ↓reduceIte]
                change (match (innerPartner j' α (T'.1 \ W j')).2 (some ⟨j', T', c'⟩) with
                  | some w => eNode w | none => zFin) = _
                rw [hR']
                have hip : innerPartner j' α ∅ = finsetPartialMatch (innerPos j' α ∅)
                    (innerNeg j' α ∅) hcond_in.1 := dite_eq_left hcond_in
                rw [hip, hbwd]
              refine ⟨fun h0 => Option.some_ne_none _ ((heNode_eq_zero_iff _).mp (by
                rw [hls, hu, hsu] at h0; exact h0)), ?_⟩
              rw [hls, hu, hsu, hlp, Equiv.symm_apply_apply, hpw, hv_eq]
  }, ?_, ?_, ?_⟩
  · intro v
    refine le_trans (DecisionTree.depth_queryAll_le _ _ _) ?_
    cases hu : eNode.symm v with
    | none => simp [nodeVars]
    | some z =>
      rcases z with ⟨i, S, _⟩
      simp only [nodeVars, Finset.length_toList]
      exact hdeg i S.1 S.2
  · intro v
    refine le_trans (DecisionTree.depth_queryAll_le _ _ _) ?_
    cases hu : eNode.symm v with
    | none => simp [nodeVars]
    | some z =>
      rcases z with ⟨i, S, _⟩
      simp only [nodeVars, Finset.length_toList]
      exact hdeg i S.1 S.2
  · intro v
    cases hu : eNode.symm v <;> simp [solDT, hu, DecisionTree.depth_leaf]

end

end Papers.arxiv_2205_02168
