module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Pavel Pudlák, Navid
   Talebanfard, "Linear Branching Programs and Directional Affine Extractors", arXiv:2201.10997v1,
   https://arxiv.org/abs/2201.10997, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10997.LinearBP

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formalization Notes Witnesses for Lemma 15 (`mixedness.tex:485-497`)

This module provides concrete witnesses documenting two boundary subtleties in Lemma 15
(`mixedness.tex:485-497`) of Gryaznov, Pudlák, and Talebanfard, "Linear Branching Programs and
Directional Affine Extractors" (`arXiv:2201.10997v1`):

- `exists_stronglyReadOnce_n0_no_size_le_three_mul_zero`: for `n = 0`, `3 * n * s = 0` while every
  linear branching program has at least one vertex (`source`).
- `exists_stronglyReadOnce_no_literal_edgeMultipath`: a 15-vertex strongly read-once linear BP on
  `(Fin 8 → ZMod 2)` where no query `r ∈ pre 12` completing edge `10 → 12` preserves literal
  `pre v ⊓ (post v ⊔ span {r}) = ⊥` at both ancestors `4` and `7`, explaining why multipath
  completion preserves `IsEffectivelyStronglyReadOnce` (which suffices unconditionally for
  Theorem 16, `mixedness.tex:501-503`).
-/

public section

namespace Papers.arxiv_2201_10997

section FullBPNotes

/-- Boundary witness for Lemma 15 (`mixedness.tex:485-497`): when `n = 0`, `3 * n * s = 0`, whereas
every linear branching program has at least one vertex (`source`). Thus the size bound `≤ 3 * n * s`
requires `1 ≤ n` (while `≤ s + 2 * n * s` holds unconditionally). -/
theorem exists_stronglyReadOnce_n0_no_size_le_three_mul_zero :
    ∃ (P : LinearBP (Fin 0 → ZMod 2) (ZMod 2) Unit),
      P.IsStronglyReadOnce ∧
      ∀ (V' : Type) [Fintype V'], LinearBP (Fin 0 → ZMod 2) (ZMod 2) V' →
        ¬ (Fintype.card V' ≤
          3 * Module.finrank (ZMod 2) (Fin 0 → ZMod 2) * Fintype.card Unit) := by
  let P : LinearBP (Fin 0 → ZMod 2) (ZMod 2) Unit :=
    { source := ()
      label := fun _ ↦ .sink 0
      acyclic := fun _ h ↦ by
        rcases Relation.TransGen.head'_iff.mp h with ⟨_, ⟨_, _, _, hl, _⟩, _⟩
        cases hl
      reachable := fun u ↦ by cases u; exact .refl }
  refine ⟨P, (LinearBP.isStronglyReadOnce_iff_ne_zero_and_disjoint P).mpr
      ⟨fun _ _ _ _ hl _ ↦ (by cases hl), fun _ ↦ ?_⟩, fun V' _ P' hle ↦ ?_⟩
  · have hpost : P.post () = ⊥ := by
      rw [eq_bot_iff]; exact Submodule.span_le.mpr fun _ ⟨_, _, _, hl, _⟩ ↦ by cases hl
    rw [hpost, inf_bot_eq]
  · have hpos : 0 < Fintype.card V' := Fintype.card_pos_iff.mpr ⟨P'.source⟩
    simp only [Module.finrank_fin_fun, mul_zero, zero_mul] at hle
    omega

private abbrev CE8 := Fin 8 → ZMod 2
private abbrev ceProj (i : Fin 8) : Module.Dual (ZMod 2) CE8 := LinearMap.proj i

private def ceLabel : Fin 15 → NodeKind CE8 (Fin 15) (ZMod 2)
  | 0 => .query (ceProj 4) 1 11
  | 1 => .query (ceProj 6) 2 5
  | 2 => .query (ceProj 0) 3 3
  | 3 => .query (ceProj 3) 4 4
  | 4 => .query (ceProj 2) 10 8
  | 5 => .query (ceProj 0) 6 6
  | 6 => .query (ceProj 3) 7 7
  | 7 => .query (ceProj 2) 10 9
  | 8 => .query (ceProj 0 + ceProj 1) 13 14
  | 9 => .query (ceProj 3 + ceProj 1) 13 14
  | 10 => .query (ceProj 5) 12 13
  | 11 => .query (ceProj 1) 12 12
  | 12 => .query (ceProj 7) 13 14
  | 13 => .sink 0
  | 14 => .sink 1

private def ceReachMask : Fin 15 → Nat
  | 0 => 0b111111111111111
  | 1 => 0b111011111111110
  | 2 => 0b111010100011100
  | 3 => 0b111010100011000
  | 4 => 0b111010100010000
  | 5 => 0b111011011100000
  | 6 => 0b111011011000000
  | 7 => 0b111011010000000
  | 8 => 0b110000100000000
  | 9 => 0b110001000000000
  | 10 => 0b111010000000000
  | 11 => 0b111100000000000
  | 12 => 0b111000000000000
  | 13 => 0b010000000000000
  | 14 => 0b100000000000000

private def ceReach (u v : Fin 15) : Bool := ((ceReachMask u) >>> v.1) &&& 1 == 1
private def ceStrictReach (u v : Fin 15) : Bool := (u.1 < v.1) && ceReach u v

private def ceQueryMask : Fin 15 → Nat
  | 0 => 2 ^ 4
  | 1 => 2 ^ 6
  | 2 => 2 ^ 0
  | 3 => 2 ^ 3
  | 4 => 2 ^ 2
  | 5 => 2 ^ 0
  | 6 => 2 ^ 3
  | 7 => 2 ^ 2
  | 8 => 3
  | 9 => 10
  | 10 => 2 ^ 5
  | 11 => 2 ^ 1
  | 12 => 2 ^ 7
  | 13 => 0
  | 14 => 0

private def maskVec (m : Nat) : CE8 := fun i ↦ if m.testBit i.1 then 1 else 0

private def maskDot (a b : Nat) : Bool :=
  xor (xor (xor (a.testBit 0 && b.testBit 0) (a.testBit 1 && b.testBit 1))
           (xor (a.testBit 2 && b.testBit 2) (a.testBit 3 && b.testBit 3)))
      (xor (xor (a.testBit 4 && b.testBit 4) (a.testBit 5 && b.testBit 5))
           (xor (a.testBit 6 && b.testBit 6) (a.testBit 7 && b.testBit 7)))

private def ceSplitMask (v : Fin 15) (i : Fin 8) : Nat :=
  if (v.1 == 3 || v.1 == 4 || v.1 == 8) && i.1 == 0 then 2
  else if (v.1 == 7 || v.1 == 9) && i.1 == 3 then 2
  else if (List.finRange 15).all
      (fun u ↦ !ceStrictReach u v || !maskDot (ceQueryMask u) (2 ^ i.1))
  then 2 ^ i.1
  else 0

private theorem ceLabel_edge_lt {u v : Fin 15} (h : HasEdge ceLabel u v) : u.1 < v.1 := by
  rcases h with ⟨q, z, o, hl, hmem⟩
  fin_cases u <;> simp only [ceLabel] at hl <;> cases hl
  all_goals
    rcases hmem with rfl | rfl <;> decide

private theorem ceLabel_transGen_lt {u v : Fin 15} (h : Relation.TransGen (HasEdge ceLabel) u v) :
    u.1 < v.1 := by
  induction h with
  | single he => exact ceLabel_edge_lt he
  | tail _ he ih => exact ih.trans (ceLabel_edge_lt he)

private theorem ceReach_refl : ∀ u : Fin 15, ceReach u u = true := by decide

private theorem ceReach_step {u w v : Fin 15} (he : HasEdge ceLabel u w) (h : ceReach w v = true) :
    ceReach u v = true := by
  rcases he with ⟨q, z, o, hl, hmem⟩
  have haux : ∀ (a b c : Fin 15), ((a = 0 ∧ (b = 1 ∨ b = 11)) ∨ (a = 1 ∧ (b = 2 ∨ b = 5)) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ (b = 10 ∨ b = 8)) ∨
      (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 7) ∨ (a = 7 ∧ (b = 10 ∨ b = 9)) ∨
      (a = 8 ∧ (b = 13 ∨ b = 14)) ∨ (a = 9 ∧ (b = 13 ∨ b = 14)) ∨
      (a = 10 ∧ (b = 12 ∨ b = 13)) ∨ (a = 11 ∧ b = 12) ∨ (a = 12 ∧ (b = 13 ∨ b = 14))) →
      ceReach b c = true → ceReach a c = true := by decide
  refine haux u w v ?_ h
  fin_cases u <;> simp only [ceLabel] at hl <;> cases hl
  all_goals
    rcases hmem with rfl | rfl <;> decide

private theorem ceReach_of_reflTransGen {u v : Fin 15}
    (h : Relation.ReflTransGen (HasEdge ceLabel) u v) : ceReach u v = true := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ceReach_refl _
  | head he _ ih => exact ceReach_step he ih

private theorem ceStrictReach_of_transGen {u v : Fin 15}
    (h : Relation.TransGen (HasEdge ceLabel) u v) : ceStrictReach u v = true := by
  simp only [ceStrictReach, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨ceLabel_transGen_lt h, ceReach_of_reflTransGen h.to_reflTransGen⟩

private def ceBP : LinearBP CE8 (ZMod 2) (Fin 15) where
  source := 0
  label := ceLabel
  acyclic v hv := Nat.lt_irrefl _ (ceLabel_transGen_lt hv)
  reachable v := by
    have e : ∀ (a b : Fin 15), HasEdge ceLabel a b →
        Relation.ReflTransGen (HasEdge ceLabel) a b := fun _ _ h ↦ .single h
    have r01 : Relation.ReflTransGen (HasEdge ceLabel) 0 1 := e 0 1 ⟨_, _, _, rfl, Or.inl rfl⟩
    have r011 : Relation.ReflTransGen (HasEdge ceLabel) 0 11 := e 0 11 ⟨_, _, _, rfl, Or.inr rfl⟩
    have r12 : Relation.ReflTransGen (HasEdge ceLabel) 1 2 := e 1 2 ⟨_, _, _, rfl, Or.inl rfl⟩
    have r15 : Relation.ReflTransGen (HasEdge ceLabel) 1 5 := e 1 5 ⟨_, _, _, rfl, Or.inr rfl⟩
    have r23 : Relation.ReflTransGen (HasEdge ceLabel) 2 3 := e 2 3 ⟨_, _, _, rfl, Or.inl rfl⟩
    have r34 : Relation.ReflTransGen (HasEdge ceLabel) 3 4 := e 3 4 ⟨_, _, _, rfl, Or.inl rfl⟩
    have r56 : Relation.ReflTransGen (HasEdge ceLabel) 5 6 := e 5 6 ⟨_, _, _, rfl, Or.inl rfl⟩
    have r67 : Relation.ReflTransGen (HasEdge ceLabel) 6 7 := e 6 7 ⟨_, _, _, rfl, Or.inl rfl⟩
    have r410 : Relation.ReflTransGen (HasEdge ceLabel) 4 10 := e 4 10 ⟨_, _, _, rfl, Or.inl rfl⟩
    have r48 : Relation.ReflTransGen (HasEdge ceLabel) 4 8 := e 4 8 ⟨_, _, _, rfl, Or.inr rfl⟩
    have r79 : Relation.ReflTransGen (HasEdge ceLabel) 7 9 := e 7 9 ⟨_, _, _, rfl, Or.inr rfl⟩
    have r1112 : Relation.ReflTransGen (HasEdge ceLabel) 11 12 := e 11 12 ⟨_, _, _, rfl, Or.inl rfl⟩
    have r1213 : Relation.ReflTransGen (HasEdge ceLabel) 12 13 := e 12 13 ⟨_, _, _, rfl, Or.inl rfl⟩
    have r1214 : Relation.ReflTransGen (HasEdge ceLabel) 12 14 := e 12 14 ⟨_, _, _, rfl, Or.inr rfl⟩
    fin_cases v
    · exact .refl
    · exact r01
    · exact r01.trans r12
    · exact (r01.trans r12).trans r23
    · exact ((r01.trans r12).trans r23).trans r34
    · exact r01.trans r15
    · exact (r01.trans r15).trans r56
    · exact ((r01.trans r15).trans r56).trans r67
    · exact (((r01.trans r12).trans r23).trans r34).trans r48
    · exact (((r01.trans r15).trans r56).trans r67).trans r79
    · exact (((r01.trans r12).trans r23).trans r34).trans r410
    · exact r011
    · exact r011.trans r1112
    · exact (r011.trans r1112).trans r1213
    · exact (r011.trans r1112).trans r1214

private theorem ce_eq_zero_of_eval_single {φ : Module.Dual (ZMod 2) CE8}
    (h : ∀ i : Fin 8, φ (Pi.single i 1) = 0) : φ = 0 := by
  ext i
  simpa using h i

private theorem ce_span_eval_zero {S : Set (Module.Dual (ZMod 2) CE8)} {v : CE8}
    {φ : Module.Dual (ZMod 2) CE8} (hφ : φ ∈ Submodule.span (ZMod 2) S)
    (hS : ∀ q ∈ S, q v = 0) : φ v = 0 := by
  refine Submodule.span_induction (fun q hq ↦ hS q hq) (by simp)
    (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hφ

private theorem maskDot_two_pow (k : Fin 8) (m : Nat) :
    maskDot (2 ^ k.1) m = m.testBit k.1 := by
  simp only [maskDot, Nat.testBit_two_pow]
  fin_cases k <;> simp

private theorem maskDot_three (m : Nat) :
    maskDot 3 m = xor (m.testBit 0) (m.testBit 1) := by
  have h : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool),
      xor (xor (xor (Nat.testBit 3 0 && b0) (Nat.testBit 3 1 && b1))
               (xor (Nat.testBit 3 2 && b2) (Nat.testBit 3 3 && b3)))
          (xor (xor (Nat.testBit 3 4 && b4) (Nat.testBit 3 5 && b5))
               (xor (Nat.testBit 3 6 && b6) (Nat.testBit 3 7 && b7))) = xor b0 b1 := by decide
  exact h (m.testBit 0) (m.testBit 1) (m.testBit 2) (m.testBit 3)
    (m.testBit 4) (m.testBit 5) (m.testBit 6) (m.testBit 7)

private theorem maskDot_ten (m : Nat) :
    maskDot 10 m = xor (m.testBit 3) (m.testBit 1) := by
  have h : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool),
      xor (xor (xor (Nat.testBit 10 0 && b0) (Nat.testBit 10 1 && b1))
               (xor (Nat.testBit 10 2 && b2) (Nat.testBit 10 3 && b3)))
          (xor (xor (Nat.testBit 10 4 && b4) (Nat.testBit 10 5 && b5))
               (xor (Nat.testBit 10 6 && b6) (Nat.testBit 10 7 && b7))) = xor b3 b1 := by decide
  exact h (m.testBit 0) (m.testBit 1) (m.testBit 2) (m.testBit 3)
    (m.testBit 4) (m.testBit 5) (m.testBit 6) (m.testBit 7)

private theorem ceLabel_eval_maskVec {u : Fin 15} {q : Module.Dual (ZMod 2) CE8} {z o : Fin 15}
    (hl : ceLabel u = .query q z o) (m : Nat) :
    q (maskVec m) = if maskDot (ceQueryMask u) m then 1 else 0 := by
  have h1 : ∀ k : Fin 8, (ceProj k) (maskVec m) = if maskDot (2 ^ k.1) m then 1 else 0 := by
    intro k; rw [maskDot_two_pow]; rfl
  have h8 : (ceProj 0 + ceProj 1) (maskVec m) = if maskDot 3 m then 1 else 0 := by
    rw [maskDot_three]; simp only [ceProj, LinearMap.add_apply, LinearMap.proj_apply, maskVec]
    change (if m.testBit 0 then (1 : ZMod 2) else 0) + (if m.testBit 1 then 1 else 0) = _
    cases m.testBit 0 <;> cases m.testBit 1 <;> decide
  have h9 : (ceProj 3 + ceProj 1) (maskVec m) = if maskDot 10 m then 1 else 0 := by
    rw [maskDot_ten]; simp only [ceProj, LinearMap.add_apply, LinearMap.proj_apply, maskVec]
    change (if m.testBit 3 then (1 : ZMod 2) else 0) + (if m.testBit 1 then 1 else 0) = _
    cases m.testBit 3 <;> cases m.testBit 1 <;> decide
  fin_cases u <;> simp only [ceLabel] at hl <;> cases hl
  all_goals
    dsimp only
    first
    | exact h1 _
    | exact h8
    | exact h9

private theorem ceSplitMask_spec :
    ∀ (v : Fin 15) (i : Fin 8),
      (∀ u : Fin 15, ceStrictReach u v = true →
        maskDot (ceQueryMask u) (ceSplitMask v i) = false) ∧
      (∀ u : Fin 15, ceReach v u = true →
        maskDot (ceQueryMask u) ((2 ^ i.1) ^^^ (ceSplitMask v i)) = false) := by
  decide

private theorem maskVec_xor (a b : Nat) :
    maskVec (a ^^^ b) = maskVec a + maskVec b := by
  ext i
  simp only [maskVec, Pi.add_apply, Nat.testBit_xor]
  cases a.testBit i.1 <;> cases b.testBit i.1 <;> decide

private theorem maskVec_single (i : Fin 8) : maskVec (2 ^ i.1) = Pi.single i 1 := by
  ext j
  simp only [maskVec, Pi.single_apply, Nat.testBit_two_pow]
  by_cases hji : j = i
  · subst hji; simp
  · have hne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
    simp [hji, hne]

private theorem ceBP_isStronglyReadOnce : ceBP.IsStronglyReadOnce := by
  rw [LinearBP.isStronglyReadOnce_iff_ne_zero_and_disjoint]
  refine ⟨fun v q z o hl ↦ ?_, fun v ↦ ?_⟩
  · have hne0 : ∀ (q : Module.Dual (ZMod 2) CE8) (i : Fin 8), q (Pi.single i 1) = 1 → q ≠ 0 :=
      fun q i hi hq ↦ one_ne_zero (hi.symm.trans (by rw [hq]; rfl))
    fin_cases v <;> simp only [ceBP, ceLabel] at hl <;> cases hl
    all_goals
      solve
      | (apply hne0 _ 0; simp [ceProj])
      | (apply hne0 _ 1; simp [ceProj])
      | (apply hne0 _ 2; simp [ceProj])
      | (apply hne0 _ 3; simp [ceProj])
      | (apply hne0 _ 4; simp [ceProj])
      | (apply hne0 _ 5; simp [ceProj])
      | (apply hne0 _ 6; simp [ceProj])
      | (apply hne0 _ 7; simp [ceProj])
  · rw [eq_bot_iff]
    intro φ ⟨hpre, hpost⟩
    rw [Submodule.mem_bot]
    apply ce_eq_zero_of_eval_single
    intro i
    have h1 : φ (maskVec (ceSplitMask v i)) = 0 :=
      ce_span_eval_zero hpre fun q ⟨u, z, o, hl, huv⟩ ↦ by
        rw [ceLabel_eval_maskVec hl]
        simp [(ceSplitMask_spec v i).1 u (ceStrictReach_of_transGen huv)]
    have h2 : φ (maskVec ((2 ^ i.1) ^^^ (ceSplitMask v i))) = 0 :=
      ce_span_eval_zero hpost fun q ⟨u, z, o, hl, hvu⟩ ↦ by
        rw [ceLabel_eval_maskVec hl]
        simp [(ceSplitMask_spec v i).2 u (ceReach_of_reflTransGen hvu)]
    rw [maskVec_xor, maskVec_single, map_add, h1, add_zero] at h2
    exact h2

/-- Counterexample witness for Lemma 15's (`mixedness.tex:485-497`) multipath proof on strongly
read-once BPs: there exists a strongly read-once linear BP `P` on `Fin 8 → ZMod 2` with an inner
node `w` (`12`), a parent `u` (`10`) of `w`, and two ancestors `v₁` (`4`) and `v₂` (`7`) of `u`
such that NO query `r ∈ P.pre w` making `(P.pre u ⊔ span {q_u}) ⊔ span {r} = P.pre w` can keep
both `P.pre v₁ ⊓ (P.post v₁ ⊔ span {r}) = ⊥` and `P.pre v₂ ⊓ (P.post v₂ ⊔ span {r}) = ⊥`.
Hence edge-multipath completion preserves `IsEffectivelyStronglyReadOnce` (excluding ignored
multipath queries from `post`) rather than literal `pre ⊓ post = ⊥`. -/
theorem exists_stronglyReadOnce_no_literal_edgeMultipath :
    ∃ (P : LinearBP (Fin 8 → ZMod 2) (ZMod 2) (Fin 15)) (v₁ v₂ u w : Fin 15),
      P.IsStronglyReadOnce ∧
      HasEdge P.label u w ∧
      Relation.TransGen (HasEdge P.label) v₁ u ∧
      Relation.TransGen (HasEdge P.label) v₂ u ∧
      ∀ r : Module.Dual (ZMod 2) (Fin 8 → ZMod 2),
        r ∈ P.pre w →
        (P.pre u ⊔ Submodule.span (ZMod 2) {LinearMap.proj (5 : Fin 8)}) ⊔
          Submodule.span (ZMod 2) {r} = P.pre w →
        ¬ (P.pre v₁ ⊓ (P.post v₁ ⊔ Submodule.span (ZMod 2) {r}) = ⊥ ∧
           P.pre v₂ ⊓ (P.post v₂ ⊔ Submodule.span (ZMod 2) {r}) = ⊥) := by
  refine ⟨ceBP, 4, 7, 10, 12, ceBP_isStronglyReadOnce,
    ⟨ceProj 5, 12, 13, rfl, Or.inl rfl⟩,
    .single ⟨ceProj 2, 10, 8, rfl, Or.inl rfl⟩,
    .single ⟨ceProj 2, 10, 9, rfl, Or.inl rfl⟩, ?_⟩
  rintro r hr_pre hr_span ⟨hdisj₁, hdisj₂⟩
  have hr7 : r (Pi.single 7 1) = 0 := by
    rw [← maskVec_single]
    exact ce_span_eval_zero hr_pre fun q ⟨u, z, o, hl, huv⟩ ↦ by
      rw [ceLabel_eval_maskVec hl]
      have h0 : ∀ a : Fin 15, ceStrictReach a 12 = true →
          maskDot (ceQueryMask a) (2 ^ (7 : Fin 8).1) = false := by decide
      rw [h0 u (ceStrictReach_of_transGen huv)]; rfl
  have hr1 : r (Pi.single 1 1) = 1 := by
    by_contra hne
    have hr1_0 : r (Pi.single 1 1) = 0 := by
      have : r (Pi.single 1 1) = 0 ∨ r (Pi.single 1 1) = 1 := by
        generalize r (Pi.single 1 1) = b
        fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
      exact this.resolve_right hne
    have he1_in : ceProj 1 ∈ ceBP.pre 12 :=
      Submodule.subset_span ⟨11, 12, 12, rfl, .single ⟨ceProj 1, 12, 12, rfl, Or.inl rfl⟩⟩
    rw [← hr_span] at he1_in
    have hzero : ceProj 1 (Pi.single 1 1) = 0 := by
      rcases Submodule.mem_sup.mp he1_in with ⟨a, ha, b, hb, hab⟩
      have ha1 : a (Pi.single 1 1) = 0 := by
        rcases Submodule.mem_sup.mp ha with ⟨a₁, ha₁, a₂, ha₂, haeq⟩
        have ha₁' : a₁ (Pi.single 1 1) = 0 := by
          rw [← maskVec_single]
          exact ce_span_eval_zero ha₁ fun q ⟨u, z, o, hl, huv⟩ ↦ by
            rw [ceLabel_eval_maskVec hl]
            have h0 : ∀ a : Fin 15, ceStrictReach a 10 = true →
                maskDot (ceQueryMask a) (2 ^ (1 : Fin 8).1) = false := by decide
            rw [h0 u (ceStrictReach_of_transGen huv)]; rfl
        have ha₂' : a₂ (Pi.single 1 1) = 0 :=
          ce_span_eval_zero ha₂ fun q hq ↦ by rw [Set.mem_singleton_iff.mp hq]; simp
        rw [← haeq, LinearMap.add_apply, ha₁', ha₂', add_zero]
      have hb1 : b (Pi.single 1 1) = 0 :=
        ce_span_eval_zero hb fun q hq ↦ by rw [Set.mem_singleton_iff.mp hq]; exact hr1_0
      rw [← hab, LinearMap.add_apply, ha1, hb1, add_zero]
    simp [ceProj] at hzero
  have hpre4_mem : ∀ i ∈ ({0, 3, 4, 6} : Finset (Fin 8)), ceProj i ∈ ceBP.pre 4 := by
    intro i hi
    have e01 : HasEdge ceLabel 0 1 := ⟨_, _, _, rfl, Or.inl rfl⟩
    have e12 : HasEdge ceLabel 1 2 := ⟨_, _, _, rfl, Or.inl rfl⟩
    have e23 : HasEdge ceLabel 2 3 := ⟨_, _, _, rfl, Or.inl rfl⟩
    have e34 : HasEdge ceLabel 3 4 := ⟨_, _, _, rfl, Or.inl rfl⟩
    fin_cases hi
    · exact Submodule.subset_span ⟨2, 3, 3, rfl, .head e23 (.single e34)⟩
    · exact Submodule.subset_span ⟨3, 4, 4, rfl, .single e34⟩
    · exact Submodule.subset_span ⟨0, 1, 11, rfl, .head e01 (.head e12 (.head e23 (.single e34)))⟩
    · exact Submodule.subset_span ⟨1, 2, 5, rfl, .head e12 (.head e23 (.single e34))⟩
  have hpre7_mem : ∀ i ∈ ({0, 3, 4, 6} : Finset (Fin 8)), ceProj i ∈ ceBP.pre 7 := by
    intro i hi
    have e01 : HasEdge ceLabel 0 1 := ⟨_, _, _, rfl, Or.inl rfl⟩
    have e15 : HasEdge ceLabel 1 5 := ⟨_, _, _, rfl, Or.inr rfl⟩
    have e56 : HasEdge ceLabel 5 6 := ⟨_, _, _, rfl, Or.inl rfl⟩
    have e67 : HasEdge ceLabel 6 7 := ⟨_, _, _, rfl, Or.inl rfl⟩
    fin_cases hi
    · exact Submodule.subset_span ⟨5, 6, 6, rfl, .head e56 (.single e67)⟩
    · exact Submodule.subset_span ⟨6, 7, 7, rfl, .single e67⟩
    · exact Submodule.subset_span ⟨0, 1, 11, rfl, .head e01 (.head e15 (.head e56 (.single e67)))⟩
    · exact Submodule.subset_span ⟨1, 2, 5, rfl, .head e15 (.head e56 (.single e67))⟩
  let c : Fin 8 → ZMod 2 := fun i ↦ r (Pi.single i 1)
  let φ₁ : Module.Dual (ZMod 2) CE8 :=
    r + (ceProj 0 + ceProj 1) + c 2 • ceProj 2 + c 5 • ceProj 5
  have hφ₁_pre : φ₁ ∈ ceBP.pre 4 := by
    have hEq : φ₁ = (c 0 + 1) • ceProj 0 + c 3 • ceProj 3 + c 4 • ceProj 4 + c 6 • ceProj 6 := by
      have hdiff : φ₁ - ((c 0 + 1) • ceProj 0 + c 3 • ceProj 3 +
          c 4 • ceProj 4 + c 6 • ceProj 6) = 0 := by
        apply ce_eq_zero_of_eval_single; intro i
        fin_cases i <;> simp [φ₁, c, ceProj, hr1, hr7, CharTwo.add_self_eq_zero]
      exact sub_eq_zero.mp hdiff
    rw [hEq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hpre4_mem 0 (by decide)))
      (Submodule.smul_mem _ _ (hpre4_mem 3 (by decide))))
      (Submodule.smul_mem _ _ (hpre4_mem 4 (by decide))))
      (Submodule.smul_mem _ _ (hpre4_mem 6 (by decide)))
  have hφ₁_post : φ₁ ∈ ceBP.post 4 ⊔ Submodule.span (ZMod 2) {r} := by
    have h4_2 : ceProj 2 ∈ ceBP.post 4 := Submodule.subset_span ⟨4, 10, 8, rfl, .refl⟩
    have h4_5 : ceProj 5 ∈ ceBP.post 4 :=
      Submodule.subset_span ⟨10, 12, 13, rfl, .single ⟨_, _, _, rfl, Or.inl rfl⟩⟩
    have h4_01 : ceProj 0 + ceProj 1 ∈ ceBP.post 4 :=
      Submodule.subset_span ⟨8, 13, 14, rfl, .single ⟨_, _, _, rfl, Or.inr rfl⟩⟩
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_right (Submodule.subset_span rfl))
      (Submodule.mem_sup_left h4_01))
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ h4_2)))
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ h4_5))
  have hφ₁_zero : φ₁ = 0 := by
    have hinf : φ₁ ∈ ceBP.pre 4 ⊓ (ceBP.post 4 ⊔ Submodule.span (ZMod 2) {r}) :=
      ⟨hφ₁_pre, hφ₁_post⟩
    rwa [hdisj₁, Submodule.mem_bot] at hinf
  have hc0_eq1 : c 0 + 1 = 0 := by
    have h := LinearMap.congr_fun hφ₁_zero (Pi.single 0 1)
    simpa [φ₁, c, ceProj] using h
  let φ₂ : Module.Dual (ZMod 2) CE8 :=
    r + (ceProj 3 + ceProj 1) + c 2 • ceProj 2 + c 5 • ceProj 5
  have hφ₂_pre : φ₂ ∈ ceBP.pre 7 := by
    have hEq : φ₂ = c 0 • ceProj 0 + (c 3 + 1) • ceProj 3 + c 4 • ceProj 4 + c 6 • ceProj 6 := by
      have hdiff : φ₂ - (c 0 • ceProj 0 + (c 3 + 1) • ceProj 3 +
          c 4 • ceProj 4 + c 6 • ceProj 6) = 0 := by
        apply ce_eq_zero_of_eval_single; intro i
        fin_cases i <;> simp [φ₂, c, ceProj, hr1, hr7, CharTwo.add_self_eq_zero]
      exact sub_eq_zero.mp hdiff
    rw [hEq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hpre7_mem 0 (by decide)))
      (Submodule.smul_mem _ _ (hpre7_mem 3 (by decide))))
      (Submodule.smul_mem _ _ (hpre7_mem 4 (by decide))))
      (Submodule.smul_mem _ _ (hpre7_mem 6 (by decide)))
  have hφ₂_post : φ₂ ∈ ceBP.post 7 ⊔ Submodule.span (ZMod 2) {r} := by
    have h7_2 : ceProj 2 ∈ ceBP.post 7 := Submodule.subset_span ⟨7, 10, 9, rfl, .refl⟩
    have h7_5 : ceProj 5 ∈ ceBP.post 7 :=
      Submodule.subset_span ⟨10, 12, 13, rfl, .single ⟨_, _, _, rfl, Or.inl rfl⟩⟩
    have h7_31 : ceProj 3 + ceProj 1 ∈ ceBP.post 7 :=
      Submodule.subset_span ⟨9, 13, 14, rfl, .single ⟨_, _, _, rfl, Or.inr rfl⟩⟩
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_right (Submodule.subset_span rfl))
      (Submodule.mem_sup_left h7_31))
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ h7_2)))
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ h7_5))
  have hφ₂_zero : φ₂ = 0 := by
    have hinf : φ₂ ∈ ceBP.pre 7 ⊓ (ceBP.post 7 ⊔ Submodule.span (ZMod 2) {r}) :=
      ⟨hφ₂_pre, hφ₂_post⟩
    rwa [hdisj₂, Submodule.mem_bot] at hinf
  have hc0_eq0 : c 0 = 0 := by
    have h := LinearMap.congr_fun hφ₂_zero (Pi.single 0 1)
    simpa [φ₂, c, ceProj] using h
  rw [hc0_eq0, zero_add] at hc0_eq1
  exact one_ne_zero hc0_eq1

end FullBPNotes

end Papers.arxiv_2201_10997
