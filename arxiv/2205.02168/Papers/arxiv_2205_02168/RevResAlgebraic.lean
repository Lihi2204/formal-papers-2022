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

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2205_02168.AlgebraicCharBase
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.ProofSystems
public import Papers.arxiv_2205_02168.RevResSimulations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Simulations of Reversible Resolution in Unary Sherali–Adams and Unary Nullstellensatz

Simulates `RevRes` in unary Sherali–Adams (`unarySA_of_revRes`) and `RevResT` in unary
Nullstellensatz (`unaryNS_of_revResT`) via the multilinear falsified-clause-count invariant
(`main.tex:1825, 1837`).
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL

public section

/-- Every `RevRes` refutation of a duplicate-free CNF `φ` of width `d` and size `L` yields a
unary Sherali–Adams refutation of degree at most `d` and size at most `1 + L * 2 ^ d`
(`main.tex:1825`). -/
public theorem unarySA_of_revRes {V : Type*} [DecidableEq V] {φ : CNF V}
    (hnd : ∀ c ∈ φ, c.Nodup)
    (π : RevResDeriv V) (href : π.IsRefutation φ) :
    ∃ π' : UnarySARefutation φ,
      π'.degree ≤ π.width ∧ π'.size ≤ 1 + π.size * 2 ^ π.width := by
  classical
  have hlen_le_w : ∀ {i : Fin φ.length}, (φ.get i).toFinset ∈ π.start →
      (φ.get i).length ≤ π.width := by
    intro i hi
    have hcard : (φ.get i).toFinset.card ≤ π.width :=
      π.card_le_width (List.head_mem π.nonempty) hi
    rwa [List.toFinset_card_of_nodup (hnd _ (List.get_mem φ i))] at hcard
  have hnorm_clause : ∀ (C : RevClause V), C.card ≤ π.width →
      unaryNormML (clauseNegRevML C) ≤ 2 ^ π.width := by
    intro C hC
    simp only [clauseNegRevML_eq_termML]
    refine le_trans (unaryNormML_termML_le _) ?_
    rw [List.length_map, Finset.length_toList]
    exact Nat.pow_le_pow_right (by decide) hC
  cases hcfg : π.configs with
  | nil => exact absurd hcfg π.nonempty
  | cons M₀ tl =>
    cases tl with
    | nil =>
      -- 1-configuration refutation: `∅ ∈ π.start`, so `[] ∈ φ`.
      have hst : π.start = M₀ := by simp [RevResDeriv.start_eq_head, hcfg]
      have hfn : π.finish = M₀ := by simp [RevResDeriv.finish_eq_getLast, hcfg]
      have h0mem : (∅ : RevClause V) ∈ π.start := by rw [hst, ← hfn]; exact href.2
      rcases href.1 ∅ h0mem with ⟨c, hcφ, hc0⟩
      rcases List.get_of_mem hcφ with ⟨i0, rfl⟩
      have hcnil : φ.get i0 = [] := by
        cases h : φ.get i0 with
        | nil => rfl
        | cons l ls =>
          have : l ∈ (φ.get i0).toFinset :=
            List.mem_toFinset.mpr (by rw [h]; exact List.mem_cons_self)
          rw [hc0] at this; simp at this
      let poly : Fin φ.length → MLPoly V ℤ := fun i => if i = i0 then Finsupp.single ∅ 1 else 0
      refine ⟨⟨poly, ⟨[]⟩, ?_⟩, ?_, ?_⟩
      · rw [Finset.sum_eq_single i0]
        · apply eq_of_evalML_eq; intro x
          rw [hcnil]
          simp [poly, clauseNegML_eq_termML, termML_nil,
            IntConicalJunta.toMLPoly_eq_sum, evalML_mulML, evalML_single]
        · intro i _ hne; simp [poly, hne, mulML_zero_left]
        · intro hnot; exact absurd (Finset.mem_univ i0) hnot
      · simp only [UnarySARefutation.degree_eq_max]
        refine max_le ?_ (by simp [IntConicalJunta.degree_eq_foldr])
        rw [Finset.sup_le_iff]
        intro i _
        by_cases hEq : i = i0
        · subst hEq
          have hlen0 : (φ.get i).length = 0 := congrArg List.length hcnil
          rw [hlen0]; simp [poly, degML_eq_sup]
        · simp [poly, hEq]
      · simp only [UnarySARefutation.size_eq_add]
        have hpos : 1 ≤ π.size := by
          have := revRes_configs_card_pos π href (by rw [hcfg]; exact List.mem_cons_self)
          simpa [RevResDeriv.size_eq_sum, hcfg] using this
        have hpow : 1 ≤ 2 ^ π.width := Nat.one_le_pow _ _ (by decide)
        have hmul1 : mulML (Finsupp.single (∅ : Finset V) (1 : ℤ)) (clauseNegML (φ.get i0)) =
            Finsupp.single ∅ 1 := by
          apply eq_of_evalML_eq; intro x
          rw [hcnil]
          simp [clauseNegML_eq_termML, termML_nil, evalML_mulML, evalML_single]
        have hsum :
            (∑ i : Fin φ.length, ∑ S ∈ (poly i).support,
              (poly i S).natAbs *
                unaryNormML (mulML (Finsupp.single S 1) (clauseNegML (φ.get i)))) = 1 := by
          rw [Finset.sum_eq_single i0]
          · simp only [poly, ↓reduceIte]
            have hsupp : (Finsupp.single (∅ : Finset V) (1 : ℤ)).support = {∅} := by
              simp [Finsupp.support_single]
            rw [hsupp, Finset.sum_singleton, Finsupp.single_eq_same, Int.natAbs_one, one_mul,
              hmul1, unaryNormML_single, Int.natAbs_one]
          · intro i _ hne; simp [poly, hne]
          · intro hnot; exact absurd (Finset.mem_univ i0) hnot
        rw [hsum]
        simp only [List.map_nil, List.sum_nil, add_zero]
        nlinarith
    | cons M₁ tl' =>
      -- Multi-configuration refutation: `π.start.card + rest.card ≤ π.size`.
      have hidx : ∀ C : RevClause V, C ∈ π.start → ∃ i : Fin φ.length, (φ.get i).toFinset = C := by
        intro C hC
        rcases href.1 C hC with ⟨c, hc, hEq⟩
        rcases List.get_of_mem hc with ⟨i, rfl⟩
        exact ⟨i, hEq⟩
      let pickIdx (C : RevClause V) : Option (Fin φ.length) :=
        if h : C ∈ π.start then some (Classical.choose (hidx C h)) else none
      let mult (i : Fin φ.length) : ℕ :=
        (π.start.filter fun C => pickIdx C = some i).card
      let poly : Fin φ.length → MLPoly V ℤ := fun i =>
        if mult i = 0 then 0 else Finsupp.single ∅ (mult i : ℤ)
      have hstart_eq :
          (∑ i : Fin φ.length, mulML (poly i) (clauseNegML (φ.get i))) =
          (π.start.map clauseNegRevML).sum := by
        have hsplit : ∀ (M : Multiset (RevClause V)),
            (∀ C ∈ M, C ∈ π.start) →
            (M.map clauseNegRevML).sum =
              ∑ i : Fin φ.length,
                ((M.filter fun C => pickIdx C = some i).card : ℤ) • clauseNegML (φ.get i) := by
          intro M
          induction M using Multiset.induction_on with
          | empty => intro _; simp
          | cons C rest ih =>
            intro hM
            have hCin : C ∈ π.start := hM C (Multiset.mem_cons_self C rest)
            set i0 := Classical.choose (hidx C hCin)
            have hi0 : (φ.get i0).toFinset = C := Classical.choose_spec (hidx C hCin)
            have hpick : pickIdx C = some i0 := by simp [pickIdx, hCin, i0]
            rw [Multiset.map_cons, Multiset.sum_cons,
              ih (fun D hD => hM D (Multiset.mem_cons_of_mem hD))]
            have hterm : clauseNegRevML C = clauseNegML (φ.get i0) := by
              rw [← hi0, clauseNegRevML_toFinset]
            rw [hterm]
            have hupd : ∀ i : Fin φ.length,
                (((C ::ₘ rest).filter fun D => pickIdx D = some i).card : ℤ) •
                  clauseNegML (R := ℤ) (φ.get i) =
                (if i = i0 then clauseNegML (R := ℤ) (φ.get i0) else 0) +
                  ((rest.filter fun D => pickIdx D = some i).card : ℤ) •
                    clauseNegML (R := ℤ) (φ.get i) := by
              intro i
              rw [Multiset.filter_cons, hpick]
              by_cases hEq : i = i0
              · subst hEq; simp [add_smul, add_comm]
              · have hne : some i0 ≠ some i := fun h => hEq (Option.some.inj h).symm
                simp [hne, hEq]
            have hsum_upd :
                (∑ i : Fin φ.length,
                  (((C ::ₘ rest).filter fun D => pickIdx D = some i).card : ℤ) •
                    clauseNegML (R := ℤ) (φ.get i)) =
                ∑ i : Fin φ.length,
                  ((if i = i0 then clauseNegML (R := ℤ) (φ.get i0) else 0) +
                    ((rest.filter fun D => pickIdx D = some i).card : ℤ) •
                      clauseNegML (R := ℤ) (φ.get i)) :=
              Finset.sum_congr rfl fun i _ => hupd i
            rw [hsum_upd, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0]
            simp
        rw [hsplit π.start (fun _ h => h)]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [poly]
        split_ifs with h0
        · change mulML 0 (clauseNegML (φ.get i)) = (mult i : ℤ) • clauseNegML (φ.get i)
          rw [h0]; simp [mulML_zero_left]
        · apply eq_of_evalML_eq; intro x
          rw [evalML_mulML, evalML_single]
          have hsmul : ∀ (a : ℤ) (r : MLPoly V ℤ), evalML (a • r) x = a * evalML r x := by
            intro a r; simp only [evalML_eq_sum]
            rw [Finsupp.sum_smul_index' (by intro _; simp)]
            simp only [Finsupp.sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => by ring
          rw [hsmul]
          simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, mul_one]
          rfl
      obtain ⟨rest, hfin_eq⟩ := Multiset.exists_cons_of_mem href.2
      let junta : IntConicalJunta V :=
        ⟨rest.toList.map fun C => (1, C.toList.map Std.Sat.Literal.negate)⟩
      have hfin_poly :
          (π.finish.map clauseNegRevML).sum = Finsupp.single ∅ 1 + junta.toMLPoly := by
        rw [hfin_eq, Multiset.map_cons, Multiset.sum_cons]
        have hempty : clauseNegRevML (∅ : RevClause V) = Finsupp.single ∅ 1 := by
          simp [clauseNegRevML_eq_termML, termML_nil]
        rw [hempty]
        congr 1
        simp only [IntConicalJunta.toMLPoly_eq_sum]
        dsimp only [junta]
        rw [List.map_map]
        have hcoe : (rest.map clauseNegRevML).sum = (rest.toList.map clauseNegRevML).sum := by
          conv_lhs => rw [← Multiset.coe_toList rest]
          simp
        rw [hcoe]
        congr 1
        refine List.map_congr_left fun C _ => by simp [clauseNegRevML_eq_termML]
      have hmult_mem : ∀ i : Fin φ.length, mult i ≠ 0 → (φ.get i).toFinset ∈ π.start := by
        intro i hne
        have hpos : 0 < mult i := Nat.pos_of_ne_zero hne
        rcases Multiset.card_pos_iff_exists_mem.mp hpos with ⟨C, hC⟩
        rcases Multiset.mem_filter.mp hC with ⟨hCstart, hpick⟩
        have hEq : (φ.get i).toFinset = C := by
          simp only [pickIdx, hCstart, ↓reduceDIte, Option.some.injEq] at hpick
          rw [← hpick]
          exact Classical.choose_spec (hidx C hCstart)
        rwa [hEq]
      have hsum_mult : ∑ i : Fin φ.length, mult i = π.start.card := by
        have hpart : ∀ (M : Multiset (RevClause V)), (∀ C ∈ M, C ∈ π.start) →
            ∑ i : Fin φ.length, (M.filter fun C => pickIdx C = some i).card = M.card := by
          intro M
          induction M using Multiset.induction_on with
          | empty => intro _; simp
          | cons C r ih =>
            intro hM
            have hCin := hM C (Multiset.mem_cons_self C r)
            set i0 := Classical.choose (hidx C hCin)
            have hpick : pickIdx C = some i0 := by simp [pickIdx, hCin, i0]
            have hstep : ∀ i : Fin φ.length,
                ((C ::ₘ r).filter fun D => pickIdx D = some i).card =
                (if i = i0 then 1 else 0) + (r.filter fun D => pickIdx D = some i).card := by
              intro i
              rw [Multiset.filter_cons, hpick]
              by_cases hEq : i = i0
              · subst hEq; simp [add_comm]
              · have hne : some i0 ≠ some i := fun h => hEq (Option.some.inj h).symm
                simp [hne, hEq]
            simp_rw [hstep]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0,
              ih (fun D hD => hM D (Multiset.mem_cons_of_mem hD))]
            simp [add_comm]
        exact hpart π.start (fun _ h => h)
      have hcard_start_rest : π.start.card + rest.card ≤ π.size := by
        have hst : π.start = M₀ := by simp [RevResDeriv.start_eq_head, hcfg]
        have hfn_mem : π.finish ∈ M₁ :: tl' := by
          have : π.finish = (M₁ :: tl').getLast (List.cons_ne_nil _ _) := by
            simp [RevResDeriv.finish_eq_getLast, hcfg]
          rw [this]
          exact List.getLast_mem _
        have hfn_le : π.finish.card ≤ ((M₁ :: tl').map Multiset.card).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _
            (List.mem_map.mpr ⟨π.finish, hfn_mem, rfl⟩)
        have hsz : π.size = M₀.card + ((M₁ :: tl').map Multiset.card).sum := by
          simp [RevResDeriv.size_eq_sum, hcfg]
        rw [hfin_eq, Multiset.card_cons] at hfn_le
        rw [hst, hsz]
        omega
      refine ⟨⟨poly, junta, hstart_eq.trans ((clauseNegRevML_deriv π).trans hfin_poly)⟩, ?_, ?_⟩
      · simp only [UnarySARefutation.degree_eq_max]
        refine max_le ?_ ?_
        · rw [Finset.sup_le_iff]
          intro i _
          by_cases h0 : mult i = 0
          · simp [poly, h0]
          · have hmem := hmult_mem i h0
            have hdeg0 : degML (poly i) = 0 := by
              simp [poly, h0, degML_eq_sup, Finsupp.support_single]
            split_ifs
            · exact Nat.zero_le _
            · rw [hdeg0, zero_add]; exact hlen_le_w hmem
        · have hj_le : ∀ (L : List (ℕ × List (Literal V))),
              (∀ p ∈ L, p.2.length ≤ π.width) →
              L.foldr (fun p acc => max p.2.length acc) 0 ≤ π.width := by
            intro L hL
            induction L with
            | nil => simp
            | cons a b ih =>
              simp only [List.foldr_cons, max_le_iff]
              exact ⟨hL a List.mem_cons_self, ih (fun p hp => hL p (List.mem_cons_of_mem a hp))⟩
          apply hj_le
          intro p hp
          rcases List.mem_map.mp hp with ⟨C, hC, rfl⟩
          rw [List.length_map, Finset.length_toList]
          exact π.card_le_width (List.getLast_mem π.nonempty)
            (by
              change C ∈ π.finish
              rw [hfin_eq]
              exact Multiset.mem_cons_of_mem (Multiset.mem_toList.mp hC))
      · simp only [UnarySARefutation.size_eq_add]
        have hlhs :
            (∑ i : Fin φ.length, ∑ S ∈ (poly i).support,
              (poly i S).natAbs *
                unaryNormML (mulML (Finsupp.single S 1) (clauseNegML (φ.get i)))) ≤
            π.start.card * 2 ^ π.width := by
          rw [← hsum_mult, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h0 : mult i = 0
          · simp [poly, h0]
          · have hmem := hmult_mem i h0
            have hne : (mult i : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr h0
            have hsupp : (poly i).support = {∅} := by
              simp [poly, h0, Finsupp.support_single]
            rw [hsupp, Finset.sum_singleton]
            have hval : (poly i ∅).natAbs = mult i := by simp [poly, h0]
            rw [hval]
            refine Nat.mul_le_mul_left (mult i) ?_
            refine le_trans (unaryNormML_mulML_single_le ∅ _) ?_
            rw [← clauseNegRevML_toFinset]
            exact hnorm_clause _ (π.card_le_width (List.head_mem π.nonempty) hmem)
        have hrhs :
            (junta.terms.map fun p => p.1 * unaryNormML (termML p.2)).sum ≤
            rest.card * 2 ^ π.width := by
          dsimp only [junta]
          rw [List.map_map]
          have hbound : ∀ (L : List (RevClause V)),
              (∀ C ∈ L, C.card ≤ π.width) →
              (L.map fun C => 1 * unaryNormML (termML (C.toList.map Std.Sat.Literal.negate))).sum ≤
                L.length * 2 ^ π.width := by
            intro L hL
            induction L with
            | nil => simp
            | cons C cs ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, one_mul]
              have h1 : unaryNormML (termML (C.toList.map Std.Sat.Literal.negate)) ≤ 2 ^ π.width :=
                hnorm_clause C (hL C List.mem_cons_self)
              have h2 := ih (fun D hD => hL D (List.mem_cons_of_mem C hD))
              simp only [one_mul] at h2
              have hmul : (cs.length + 1) * 2 ^ π.width = cs.length * 2 ^ π.width + 2 ^ π.width :=
                Nat.succ_mul _ _
              linarith
          have hres := hbound rest.toList fun C hC =>
            π.card_le_width (List.getLast_mem π.nonempty)
              (by
                change C ∈ π.finish; rw [hfin_eq]
                exact Multiset.mem_cons_of_mem (Multiset.mem_toList.mp hC))
          simpa [Function.comp_def, Multiset.length_toList] using hres
        have hmul : (π.start.card + rest.card) * 2 ^ π.width ≤ π.size * 2 ^ π.width :=
          Nat.mul_le_mul_right _ hcard_start_rest
        have hadd : π.start.card * 2 ^ π.width + rest.card * 2 ^ π.width =
            (π.start.card + rest.card) * 2 ^ π.width := (Nat.add_mul _ _ _).symm
        omega

/-- Every `RevResT` refutation of a duplicate-free CNF `φ` of width `d` and size `L` yields a
unary Nullstellensatz refutation of degree at most `d` and size at most `1 + L * 2 ^ d`
(`main.tex:1837`). -/
public theorem unaryNS_of_revResT {V : Type*} [DecidableEq V] {φ : CNF V}
    (hnd : ∀ c ∈ φ, c.Nodup)
    (π : RevResDeriv V) (hrefT : π.IsRefutationT φ) :
    ∃ π' : UnaryNSRefutation φ,
      π'.degree ≤ π.width ∧ π'.size ≤ 1 + π.size * 2 ^ π.width := by
  classical
  rcases hrefT with ⟨hstart_mem, rest, hfin_eq, hrest_weak⟩
  have href : π.IsRefutation φ := ⟨hstart_mem, by rw [hfin_eq]; exact Multiset.mem_cons_self _ _⟩
  have hnorm_clause : ∀ (C : RevClause V), C.card ≤ π.width →
      unaryNormML (clauseNegRevML C) ≤ 2 ^ π.width := by
    intro C hC
    simp only [clauseNegRevML_eq_termML]
    refine le_trans (unaryNormML_termML_le _) ?_
    rw [List.length_map, Finset.length_toList]
    exact Nat.pow_le_pow_right (by decide) hC
  cases hcfg : π.configs with
  | nil => exact absurd hcfg π.nonempty
  | cons M₀ tl =>
    cases tl with
    | nil =>
      have hst : π.start = M₀ := by simp [RevResDeriv.start_eq_head, hcfg]
      have hfn : π.finish = M₀ := by simp [RevResDeriv.finish_eq_getLast, hcfg]
      have h0mem : (∅ : RevClause V) ∈ π.start := by rw [hst, ← hfn]; exact href.2
      rcases hstart_mem ∅ h0mem with ⟨c, hcφ, hc0⟩
      rcases List.get_of_mem hcφ with ⟨i0, rfl⟩
      have hcnil : φ.get i0 = [] := by
        cases h : φ.get i0 with
        | nil => rfl
        | cons l ls =>
          have : l ∈ (φ.get i0).toFinset :=
            List.mem_toFinset.mpr (by rw [h]; exact List.mem_cons_self)
          rw [hc0] at this; simp at this
      let poly : Fin φ.length → MLPoly V ℤ := fun i => if i = i0 then Finsupp.single ∅ 1 else 0
      refine ⟨⟨poly, ?_⟩, ?_, ?_⟩
      · rw [Finset.sum_eq_single i0]
        · apply eq_of_evalML_eq; intro x
          rw [hcnil]
          simp [poly, clauseNegML_eq_termML, termML_nil, evalML_mulML, evalML_single]
        · intro i _ hne; simp [poly, hne, mulML_zero_left]
        · intro hnot; exact absurd (Finset.mem_univ i0) hnot
      · simp only [UnaryNSRefutation.degree_eq_sup]
        rw [Finset.sup_le_iff]
        intro i _
        by_cases hEq : i = i0
        · subst hEq
          have hlen0 : (φ.get i).length = 0 := congrArg List.length hcnil
          rw [hlen0]; simp [poly, degML_eq_sup]
        · simp [poly, hEq]
      · simp only [UnaryNSRefutation.size_eq_add_sum]
        have hpos : 1 ≤ π.size := by
          have := revRes_configs_card_pos π href (by rw [hcfg]; exact List.mem_cons_self)
          simpa [RevResDeriv.size_eq_sum, hcfg] using this
        have hpow : 1 ≤ 2 ^ π.width := Nat.one_le_pow _ _ (by decide)
        have hmul1 : mulML (Finsupp.single (∅ : Finset V) (1 : ℤ)) (clauseNegML (φ.get i0)) =
            Finsupp.single ∅ 1 := by
          apply eq_of_evalML_eq; intro x
          rw [hcnil]
          simp [clauseNegML_eq_termML, termML_nil, evalML_mulML, evalML_single]
        have hsum :
            (∑ i : Fin φ.length, unaryNormML (mulML (poly i) (clauseNegML (φ.get i)))) = 1 := by
          rw [Finset.sum_eq_single i0]
          · simp only [poly, ↓reduceIte, hmul1, unaryNormML_single, Int.natAbs_one]
          · intro i _ hne; simp [poly, hne, mulML_zero_left, unaryNormML_zero]
          · intro hnot; exact absurd (Finset.mem_univ i0) hnot
        rw [hsum]
        nlinarith
    | cons M₁ tl' =>
      have hidxStart : ∀ C : RevClause V, C ∈ π.start →
          ∃ i : Fin φ.length, (φ.get i).toFinset = C := by
        intro C hC
        rcases hstart_mem C hC with ⟨c, hc, hEq⟩
        rcases List.get_of_mem hc with ⟨i, rfl⟩
        exact ⟨i, hEq⟩
      have hidxRest : ∀ C : RevClause V, C ∈ rest →
          ∃ i : Fin φ.length, (φ.get i).toFinset ⊆ C := by
        intro C hC
        rcases hrest_weak C hC with ⟨c, hc, hsub⟩
        rcases List.get_of_mem hc with ⟨i, rfl⟩
        exact ⟨i, hsub⟩
      let pickStart (C : RevClause V) : Option (Fin φ.length) :=
        if h : C ∈ π.start then some (Classical.choose (hidxStart C h)) else none
      let pickRest (C : RevClause V) : Option (Fin φ.length) :=
        if h : C ∈ rest then some (Classical.choose (hidxRest C h)) else none
      let startMult (i : Fin φ.length) : ℕ :=
        (π.start.filter fun C => pickStart C = some i).card
      let restBucket (i : Fin φ.length) : Multiset (RevClause V) :=
        rest.filter fun C => pickRest C = some i
      let polyStart (i : Fin φ.length) : MLPoly V ℤ :=
        if startMult i = 0 then 0 else Finsupp.single ∅ (startMult i : ℤ)
      let polyRest (i : Fin φ.length) : MLPoly V ℤ :=
        ((restBucket i).map fun C => clauseNegRevML (C \ (φ.get i).toFinset)).sum
      let poly (i : Fin φ.length) : MLPoly V ℤ := polyStart i - polyRest i
      have hfactor : ∀ (C : RevClause V) (i : Fin φ.length), (φ.get i).toFinset ⊆ C →
          mulML (clauseNegRevML (C \ (φ.get i).toFinset)) (clauseNegML (φ.get i)) =
          clauseNegRevML C := by
        intro C i hsub
        apply eq_of_evalML_eq; intro x
        rw [evalML_mulML, evalML_clauseNegRevML, evalML_clauseNegML, evalML_clauseNegRevML,
          ← evalRevClause_toFinset]
        by_cases hC : evalRevClause x C = true
        · simp only [hC, ↓reduceIte]
          rcases (evalRevClause_eq_true_iff x C).mp hC with ⟨l, hlC, hxl⟩
          by_cases hli : l ∈ (φ.get i).toFinset
          · have hi : evalRevClause x (φ.get i).toFinset = true :=
              (evalRevClause_eq_true_iff _ _).mpr ⟨l, hli, hxl⟩
            rw [hi]; simp
          · have hd : evalRevClause x (C \ (φ.get i).toFinset) = true :=
              (evalRevClause_eq_true_iff _ _).mpr ⟨l, Finset.mem_sdiff.mpr ⟨hlC, hli⟩, hxl⟩
            rw [hd]; simp
        · have hCf : evalRevClause x C = false := Bool.eq_false_iff.mpr hC
          have hsub_false : ∀ {D : RevClause V}, D ⊆ C → evalRevClause x D = false := by
            intro D hDC
            by_contra hne; simp only [Bool.not_eq_false] at hne
            rcases (evalRevClause_eq_true_iff x D).mp hne with ⟨l, hlD, hxl⟩
            exact hC ((evalRevClause_eq_true_iff x C).mpr ⟨l, hDC hlD, hxl⟩)
          rw [hCf, hsub_false hsub, hsub_false Finset.sdiff_subset]
          simp
      have hmul_start : ∀ i : Fin φ.length,
          mulML (polyStart i) (clauseNegML (φ.get i)) =
            (startMult i : ℤ) • clauseNegML (φ.get i) := by
        intro i; dsimp only [polyStart]
        split_ifs with h0
        · rw [h0]; simp [mulML_zero_left]
        · apply eq_of_evalML_eq; intro x
          rw [evalML_mulML, evalML_single]
          have hsmul : ∀ (a : ℤ) (r : MLPoly V ℤ), evalML (a • r) x = a * evalML r x := by
            intro a r; simp only [evalML_eq_sum]
            rw [Finsupp.sum_smul_index' (by intro _; simp)]
            simp only [Finsupp.sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => by ring
          rw [hsmul]
          simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, mul_one]
      have hmul_rest : ∀ i : Fin φ.length,
          mulML (polyRest i) (clauseNegML (φ.get i)) =
            ((restBucket i).map clauseNegRevML).sum := by
        intro i
        have hgen : ∀ (M : Multiset (RevClause V)),
            (∀ C ∈ M, (φ.get i).toFinset ⊆ C) →
            mulML ((M.map fun C => clauseNegRevML (C \ (φ.get i).toFinset)).sum)
              (clauseNegML (φ.get i)) = (M.map clauseNegRevML).sum := by
          intro M
          induction M using Multiset.induction_on with
          | empty => intro _; simp [mulML_zero_left]
          | cons C r ih =>
            intro hM
            rw [Multiset.map_cons, Multiset.sum_cons, mulML_add_left,
              hfactor C i (hM C (Multiset.mem_cons_self C r)),
              ih (fun D hD => hM D (Multiset.mem_cons_of_mem hD)),
              Multiset.map_cons, Multiset.sum_cons]
        apply hgen
        intro C hC
        rcases Multiset.mem_filter.mp hC with ⟨hCrest, hpick⟩
        simp only [pickRest, hCrest, ↓reduceDIte, Option.some.injEq] at hpick
        rw [← hpick]
        exact Classical.choose_spec (hidxRest C hCrest)
      have hsum_start :
          (∑ i : Fin φ.length, mulML (polyStart i) (clauseNegML (φ.get i))) =
          (π.start.map clauseNegRevML).sum := by
        simp_rw [hmul_start]
        have hpart : ∀ (M : Multiset (RevClause V)), (∀ C ∈ M, C ∈ π.start) →
            (M.map clauseNegRevML).sum =
              ∑ i : Fin φ.length,
                ((M.filter fun C => pickStart C = some i).card : ℤ) • clauseNegML (φ.get i) := by
          intro M
          induction M using Multiset.induction_on with
          | empty => intro _; simp
          | cons C r ih =>
            intro hM
            have hCin := hM C (Multiset.mem_cons_self C r)
            set i0 := Classical.choose (hidxStart C hCin)
            have hi0 : (φ.get i0).toFinset = C := Classical.choose_spec (hidxStart C hCin)
            have hpick : pickStart C = some i0 := by simp [pickStart, hCin, i0]
            have hC_ml : clauseNegRevML C = clauseNegML (φ.get i0) := by
              rw [← hi0, clauseNegRevML_toFinset]
            rw [Multiset.map_cons, Multiset.sum_cons,
              ih (fun D hD => hM D (Multiset.mem_cons_of_mem hD)), hC_ml]
            have hite : clauseNegML (R := ℤ) (φ.get i0) =
                ∑ i : Fin φ.length, if i = i0 then clauseNegML (R := ℤ) (φ.get i0) else 0 := by
              rw [Finset.sum_ite_eq' Finset.univ i0]; simp
            conv_lhs => rw [hite]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Multiset.filter_cons, hpick]
            by_cases hEq : i = i0
            · subst hEq; simp [add_smul, add_comm]
            · have hne : some i0 ≠ some i := fun h => hEq (Option.some.inj h).symm
              simp [hne, hEq]
        exact (hpart π.start (fun _ h => h)).symm
      have hsum_rest :
          (∑ i : Fin φ.length, mulML (polyRest i) (clauseNegML (φ.get i))) =
          (rest.map clauseNegRevML).sum := by
        simp_rw [hmul_rest]
        have hpart : ∀ (M : Multiset (RevClause V)), (∀ C ∈ M, C ∈ rest) →
            (M.map clauseNegRevML).sum =
              ∑ i : Fin φ.length,
                ((M.filter fun C => pickRest C = some i).map clauseNegRevML).sum := by
          intro M
          induction M using Multiset.induction_on with
          | empty => intro _; simp
          | cons C r ih =>
            intro hM
            have hCin := hM C (Multiset.mem_cons_self C r)
            set i0 := Classical.choose (hidxRest C hCin)
            have hpick : pickRest C = some i0 := by simp [pickRest, hCin, i0]
            rw [Multiset.map_cons, Multiset.sum_cons,
              ih (fun D hD => hM D (Multiset.mem_cons_of_mem hD))]
            have hupd : ∀ i : Fin φ.length,
                (((C ::ₘ r).filter fun D => pickRest D = some i).map clauseNegRevML).sum =
                (if i = i0 then clauseNegRevML C else 0) +
                  ((r.filter fun D => pickRest D = some i).map clauseNegRevML).sum := by
              intro i; rw [Multiset.filter_cons, hpick]
              by_cases hEq : i = i0
              · subst hEq; simp
              · have hne : some i0 ≠ some i := fun h => hEq (Option.some.inj h).symm
                simp [hne, hEq]
            have hsum_upd :
                (∑ i : Fin φ.length,
                  (((C ::ₘ r).filter fun D => pickRest D = some i).map clauseNegRevML).sum) =
                ∑ i : Fin φ.length,
                  ((if i = i0 then clauseNegRevML C else 0) +
                    ((r.filter fun D => pickRest D = some i).map clauseNegRevML).sum) :=
              Finset.sum_congr rfl fun i _ => hupd i
            rw [hsum_upd, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0]; simp
        exact (hpart rest (fun _ h => h)).symm
      have hrefutes :
          (∑ i : Fin φ.length, mulML (poly i) (clauseNegML (φ.get i))) = Finsupp.single ∅ 1 := by
        simp_rw [poly, mulML_sub_left]
        rw [Finset.sum_sub_distrib, hsum_start, hsum_rest, clauseNegRevML_deriv π, hfin_eq,
          Multiset.map_cons, Multiset.sum_cons]
        have hempty : clauseNegRevML (∅ : RevClause V) = Finsupp.single ∅ 1 := by
          simp [clauseNegRevML_eq_termML, termML_nil]
        rw [hempty, add_sub_cancel_right]
      have hcard_start_rest : π.start.card + rest.card ≤ π.size := by
        have hst : π.start = M₀ := by simp [RevResDeriv.start_eq_head, hcfg]
        have hfn_mem : π.finish ∈ M₁ :: tl' := by
          have : π.finish = (M₁ :: tl').getLast (List.cons_ne_nil _ _) := by
            simp [RevResDeriv.finish_eq_getLast, hcfg]
          rw [this]; exact List.getLast_mem _
        have hfn_le : π.finish.card ≤ ((M₁ :: tl').map Multiset.card).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _
            (List.mem_map.mpr ⟨π.finish, hfn_mem, rfl⟩)
        have hsz : π.size = M₀.card + ((M₁ :: tl').map Multiset.card).sum := by
          simp [RevResDeriv.size_eq_sum, hcfg]
        rw [hfin_eq, Multiset.card_cons] at hfn_le
        rw [hst, hsz]; omega
      refine ⟨⟨poly, hrefutes⟩, ?_, ?_⟩
      · simp only [UnaryNSRefutation.degree_eq_sup]
        rw [Finset.sup_le_iff]
        intro i _
        split_ifs with h0
        · exact Nat.zero_le _
        · have hne_or : polyStart i ≠ 0 ∨ polyRest i ≠ 0 := by
            by_contra hboth
            push Not at hboth
            apply h0
            simp [poly, hboth.1, hboth.2]
          have hdeg_s : polyStart i ≠ 0 →
              degML (polyStart i) + (φ.get i).length ≤ π.width := by
            intro hs
            have hm0 : startMult i ≠ 0 := fun h => hs (by simp [polyStart, h])
            have hdeg0 : degML (polyStart i) = 0 := by
              simp [polyStart, hm0, degML_eq_sup, Finsupp.support_single]
            rcases Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hm0) with ⟨C, hC⟩
            rcases Multiset.mem_filter.mp hC with ⟨hCstart, hpick⟩
            have hEq : (φ.get i).toFinset = C := by
              simp only [pickStart, hCstart, ↓reduceDIte, Option.some.injEq] at hpick
              rw [← hpick]; exact Classical.choose_spec (hidxStart C hCstart)
            have hcw := π.card_le_width (List.head_mem π.nonempty) hCstart
            rw [← hEq, List.toFinset_card_of_nodup (hnd _ (List.get_mem φ i))] at hcw
            omega
          have hdeg_r : polyRest i ≠ 0 →
              degML (polyRest i) + (φ.get i).length ≤ π.width := by
            intro hr
            have hne_b : restBucket i ≠ 0 := fun h => hr (by simp [polyRest, h])
            rcases Multiset.exists_mem_of_ne_zero hne_b with ⟨C0, hC0⟩
            have hC0_rest : C0 ∈ rest := (Multiset.mem_filter.mp hC0).1
            have hsub0 : (φ.get i).toFinset ⊆ C0 := by
              have hp := (Multiset.mem_filter.mp hC0).2
              simp only [pickRest, hC0_rest, ↓reduceDIte, Option.some.injEq] at hp
              rw [← hp]; exact Classical.choose_spec (hidxRest C0 hC0_rest)
            have hlen_le : (φ.get i).length ≤ π.width := by
              rw [← List.toFinset_card_of_nodup (hnd _ (List.get_mem φ i))]
              exact le_trans (Finset.card_le_card hsub0)
                (π.card_le_width (List.getLast_mem π.nonempty)
                  (by change C0 ∈ π.finish; rw [hfin_eq]; exact Multiset.mem_cons_of_mem hC0_rest))
            have hdeg_ms : ∀ (M : Multiset (RevClause V)),
                (∀ C ∈ M, C ∈ restBucket i) →
                degML ((M.map fun C => clauseNegRevML (C \ (φ.get i).toFinset)).sum) ≤
                  π.width - (φ.get i).length := by
              intro M
              induction M using Multiset.induction_on with
              | empty => intro _; simp [degML_eq_sup]
              | cons C r ih =>
                intro hM
                rw [Multiset.map_cons, Multiset.sum_cons]
                refine le_trans (degML_add_le _ _) (max_le ?_
                  (ih fun D hD => hM D (Multiset.mem_cons_of_mem hD)))
                have hCb := hM C (Multiset.mem_cons_self C r)
                have hCrest := (Multiset.mem_filter.mp hCb).1
                have hsub : (φ.get i).toFinset ⊆ C := by
                  have hp := (Multiset.mem_filter.mp hCb).2
                  simp only [pickRest, hCrest, ↓reduceDIte, Option.some.injEq] at hp
                  rw [← hp]; exact Classical.choose_spec (hidxRest C hCrest)
                have hCw := π.card_le_width (List.getLast_mem π.nonempty)
                  (by change C ∈ π.finish; rw [hfin_eq]; exact Multiset.mem_cons_of_mem hCrest)
                have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub
                have hclen := List.toFinset_card_of_nodup (hnd _ (List.get_mem φ i))
                refine le_trans (degML_termML_le _) ?_
                rw [List.length_map, Finset.length_toList]
                omega
            have hdm : degML (polyRest i) ≤ π.width - (φ.get i).length :=
              hdeg_ms (restBucket i) (fun _ h => h)
            omega
          have hdeg_sub : degML (poly i) ≤ max (degML (polyStart i)) (degML (polyRest i)) := by
            rw [degML_le_iff]
            intro S hS
            have hS' : S ∈ (polyStart i).support ∪ (polyRest i).support := by
              have hsub' : (polyStart i - polyRest i).support ⊆
                  (polyStart i).support ∪ (-polyRest i).support := by
                rw [sub_eq_add_neg]; exact Finsupp.support_add
              rw [Finsupp.support_neg] at hsub'
              exact hsub' hS
            rcases Finset.mem_union.mp hS' with h1 | h2
            · exact le_trans (degML_le_iff.mp le_rfl S h1) (le_max_left _ _)
            · exact le_trans (degML_le_iff.mp le_rfl S h2) (le_max_right _ _)
          rcases hne_or with hs | hr
          · by_cases hr' : polyRest i = 0
            · have h0r : degML (polyRest i) = 0 := by simp [hr', degML_eq_sup]
              rw [h0r, max_eq_left (Nat.zero_le _)] at hdeg_sub
              have := hdeg_s hs; omega
            · have h1 := hdeg_s hs; have h2 := hdeg_r hr'
              rcases le_total (degML (polyStart i)) (degML (polyRest i)) with hle | hle
              · rw [max_eq_right hle] at hdeg_sub; omega
              · rw [max_eq_left hle] at hdeg_sub; omega
          · by_cases hs' : polyStart i = 0
            · have h0s : degML (polyStart i) = 0 := by simp [hs', degML_eq_sup]
              rw [h0s, max_eq_right (Nat.zero_le _)] at hdeg_sub
              have := hdeg_r hr; omega
            · have h1 := hdeg_s hs'; have h2 := hdeg_r hr
              rcases le_total (degML (polyStart i)) (degML (polyRest i)) with hle | hle
              · rw [max_eq_right hle] at hdeg_sub; omega
              · rw [max_eq_left hle] at hdeg_sub; omega
      · simp only [UnaryNSRefutation.size_eq_add_sum]
        have hterm_le : ∀ i : Fin φ.length,
            unaryNormML (mulML (poly i) (clauseNegML (φ.get i))) ≤
              (startMult i + (restBucket i).card) * 2 ^ π.width := by
          intro i
          dsimp only [poly]
          rw [mulML_sub_left, hmul_start, hmul_rest]
          refine le_trans (unaryNormML_sub_le _ _) ?_
          have h1 : unaryNormML ((startMult i : ℤ) • clauseNegML (φ.get i)) ≤
              startMult i * 2 ^ π.width := by
            rw [unaryNormML_smul, Int.natAbs_natCast]
            by_cases hm0 : startMult i = 0
            · simp [hm0]
            · refine Nat.mul_le_mul_left _ ?_
              rcases Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hm0) with ⟨C, hC⟩
              rcases Multiset.mem_filter.mp hC with ⟨hCstart, hpick⟩
              have hEq : (φ.get i).toFinset = C := by
                simp only [pickStart, hCstart, ↓reduceDIte, Option.some.injEq] at hpick
                rw [← hpick]; exact Classical.choose_spec (hidxStart C hCstart)
              rw [← clauseNegRevML_toFinset, hEq]
              exact hnorm_clause C (π.card_le_width (List.head_mem π.nonempty) hCstart)
          have h2 : unaryNormML ((restBucket i).map clauseNegRevML).sum ≤
              (restBucket i).card * 2 ^ π.width := by
            have hms : ∀ (M : Multiset (RevClause V)), (∀ C ∈ M, C.card ≤ π.width) →
                unaryNormML (M.map clauseNegRevML).sum ≤ M.card * 2 ^ π.width := by
              intro M
              induction M using Multiset.induction_on with
              | empty => intro _; simp [unaryNormML_zero]
              | cons C r ih =>
                intro hM
                rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
                refine le_trans (unaryNormML_add_le _ _) ?_
                have ha := hnorm_clause C (hM C (Multiset.mem_cons_self C r))
                have hb := ih (fun D hD => hM D (Multiset.mem_cons_of_mem hD))
                have : (r.card + 1) * 2 ^ π.width = r.card * 2 ^ π.width + 2 ^ π.width :=
                  Nat.succ_mul _ _
                omega
            exact hms _ fun C hC =>
              π.card_le_width (List.getLast_mem π.nonempty)
                (by
                  change C ∈ π.finish; rw [hfin_eq]
                  exact Multiset.mem_cons_of_mem (Multiset.mem_filter.mp hC).1)
          rw [Nat.add_mul]
          omega
        have hsum_s : ∑ i : Fin φ.length, startMult i = π.start.card := by
          have hpart : ∀ (M : Multiset (RevClause V)), (∀ C ∈ M, C ∈ π.start) →
              ∑ i : Fin φ.length, (M.filter fun C => pickStart C = some i).card = M.card := by
            intro M
            induction M using Multiset.induction_on with
            | empty => intro _; simp
            | cons C r ih =>
              intro hM
              have hCin := hM C (Multiset.mem_cons_self C r)
              set i0 := Classical.choose (hidxStart C hCin)
              have hpick : pickStart C = some i0 := by simp [pickStart, hCin, i0]
              have hst : ∀ i : Fin φ.length,
                  ((C ::ₘ r).filter fun D => pickStart D = some i).card =
                  (if i = i0 then 1 else 0) + (r.filter fun D => pickStart D = some i).card := by
                intro i; rw [Multiset.filter_cons, hpick]
                by_cases hEq : i = i0
                · subst hEq; simp [add_comm]
                · have hne : some i0 ≠ some i := fun h => hEq (Option.some.inj h).symm
                  simp [hne, hEq]
              simp_rw [hst]
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0,
                ih (fun D hD => hM D (Multiset.mem_cons_of_mem hD))]
              simp [add_comm]
          exact hpart π.start (fun _ h => h)
        have hsum_r : ∑ i : Fin φ.length, (restBucket i).card = rest.card := by
          have hpart : ∀ (M : Multiset (RevClause V)), (∀ C ∈ M, C ∈ rest) →
              ∑ i : Fin φ.length, (M.filter fun C => pickRest C = some i).card = M.card := by
            intro M
            induction M using Multiset.induction_on with
            | empty => intro _; simp
            | cons C r ih =>
              intro hM
              have hCin := hM C (Multiset.mem_cons_self C r)
              set i0 := Classical.choose (hidxRest C hCin)
              have hpick : pickRest C = some i0 := by simp [pickRest, hCin, i0]
              have hst : ∀ i : Fin φ.length,
                  ((C ::ₘ r).filter fun D => pickRest D = some i).card =
                  (if i = i0 then 1 else 0) + (r.filter fun D => pickRest D = some i).card := by
                intro i; rw [Multiset.filter_cons, hpick]
                by_cases hEq : i = i0
                · subst hEq; simp [add_comm]
                · have hne : some i0 ≠ some i := fun h => hEq (Option.some.inj h).symm
                  simp [hne, hEq]
              simp_rw [hst]
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0,
                ih (fun D hD => hM D (Multiset.mem_cons_of_mem hD))]
              simp [add_comm]
          exact hpart rest (fun _ h => h)
        calc 1 + ∑ i : Fin φ.length, unaryNormML (mulML (poly i) (clauseNegML (φ.get i)))
            ≤ 1 + ∑ i : Fin φ.length, (startMult i + (restBucket i).card) * 2 ^ π.width :=
              Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hterm_le i) 1
          _ = 1 + (∑ i : Fin φ.length, (startMult i + (restBucket i).card)) * 2 ^ π.width := by
              rw [Finset.sum_mul]
          _ = 1 + (π.start.card + rest.card) * 2 ^ π.width := by
              rw [Finset.sum_add_distrib, hsum_s, hsum_r]
          _ ≤ 1 + π.size * 2 ^ π.width :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard_start_rest) 1


end

end Papers.arxiv_2205_02168
