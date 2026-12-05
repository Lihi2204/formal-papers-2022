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
public import Papers.arxiv_2205_02168.CharacterisationsPPAD
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.ProofSystems
public import Papers.arxiv_2205_02168.SignedMatching

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Unary Sherali–Adams and `PPADS^{dt}` (Section 6.2, Lemmas 6–8, Theorem `thm:unarysa-ppads`)

Proves Lemma 6 (`lemma_sa_normal_form`), Lemma 7 (`lemma_ppads_to_unary_sa`),
Lemma 8 (`lemma_unary_sa_to_ppads`), Theorem `thm:unarysa-ppads` (`theorem_unarysa_ppads`),
and its corollary (`corollary_unarysa_ppads`).
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL

public section

/-! ## Section 6.2: Unary Sherali–Adams and `PPADS^{dt}` (Lemmas 6–8,
  Theorem `thm:unarysa-ppads`) -/

private theorem list_map_toList_sum {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

private theorem list_sum_flatMap {α M : Type*} [AddCommMonoid M]
    (L : List α) (f : α → List M) :
    (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp [ih]

private theorem termML_pos_finset {V : Type*} [DecidableEq V] (S : Finset V) :
    termML (R := ℤ) (S.toList.map fun v => (v, true)) = Finsupp.single S 1 := by
  apply eq_of_evalML_eq; intro x
  rw [evalML_termML, evalML_single, one_mul]
  have hiff : (∀ l ∈ S.toList.map fun v => (v, true), Literal.eval x l = true) ↔
      (∀ v ∈ S, x v = true) := by
    simp [Literal.eval]
  by_cases h : ∀ v ∈ S, x v = true
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

private theorem termML_append {V R : Type*} [DecidableEq V] [CommRing R]
    (t₁ t₂ : List (Literal V)) :
    termML (R := R) (t₁ ++ t₂) = mulML (termML (R := R) t₁) (termML (R := R) t₂) := by
  apply eq_of_evalML_eq; intro x
  rw [evalML_mulML, evalML_termML, evalML_termML, evalML_termML]
  by_cases h1 : ∀ l ∈ t₁, Literal.eval x l = true
  · by_cases h2 : ∀ l ∈ t₂, Literal.eval x l = true
    · have h12 : ∀ l ∈ t₁ ++ t₂, Literal.eval x l = true := fun l hl =>
        (List.mem_append.mp hl).elim (h1 l) (h2 l)
      rw [ite_eq_left h12, ite_eq_left h1, ite_eq_left h2, mul_one]
    · have h12 : ¬ ∀ l ∈ t₁ ++ t₂, Literal.eval x l = true := fun h =>
        h2 (fun l hl => h l (List.mem_append_right t₁ hl))
      rw [ite_eq_right h12, ite_eq_left h1, ite_eq_right h2, mul_zero]
  · have h12 : ¬ ∀ l ∈ t₁ ++ t₂, Literal.eval x l = true := fun h =>
      h1 (fun l hl => h l (List.mem_append_left t₂ hl))
    rw [ite_eq_right h12, ite_eq_right h1, zero_mul]

/-- **Lemma 6 (`lem:sa-normal-form`, `main.tex:1114-1123`)**: Every degree-`d`, size-`L` unary
Sherali–Adams refutation of `φ` can be placed into normal form `∑ J_i C̄_i = 1 + J_0` with the
same degree `≤ d` and size `= L`. -/
public theorem lemma_sa_normal_form {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : UnarySARefutation φ) :
    ∃ π' : NormalUnarySARefutation φ, π'.degree ≤ π.degree ∧ π'.size = π.size := by
  classical
  let posTerms (i : Fin φ.length) : List (ℕ × List (Literal V)) :=
    ((π.poly i).support.filter fun S => 0 < π.poly i S).toList.map fun S =>
      ((π.poly i S).natAbs, S.toList.map fun v => (v, true))
  let negTerms (i : Fin φ.length) : List (ℕ × List (Literal V)) :=
    ((π.poly i).support.filter fun S => π.poly i S < 0).toList.map fun S =>
      ((π.poly i S).natAbs, S.toList.map (fun v => (v,
        true)) ++ (φ.get i).map Std.Sat.Literal.negate)
  let lhsJ (i : Fin φ.length) : IntConicalJunta V := ⟨posTerms i⟩
  let rhsJ : IntConicalJunta V :=
    ⟨π.junta.terms ++ (List.finRange φ.length).flatMap negTerms⟩
  have hpos_ml : ∀ i : Fin φ.length,
      (lhsJ i).toMLPoly =
      ∑ S ∈ (π.poly i).support.filter (fun S => 0 < π.poly i S), Finsupp.single S (π.poly i S) := by
    intro i
    simp only [IntConicalJunta.toMLPoly_eq_sum, lhsJ, posTerms]
    rw [List.map_map]; dsimp only [Function.comp_def]
    have hsum : ∀ L : List (Finset V), (∀ S ∈ L, 0 < π.poly i S) →
        (L.map fun S => ((π.poly i S).natAbs : ℤ) • termML (S.toList.map fun v => (v, true))).sum =
        (L.map fun S => Finsupp.single S (π.poly i S)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons S tl ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, termML_pos_finset,
          Finsupp.smul_single, smul_eq_mul, mul_one,
          Int.natAbs_of_nonneg (le_of_lt (hL S List.mem_cons_self)),
          ih fun T hT => hL T (List.mem_cons_of_mem S hT)]
    rw [hsum _ (fun S hS => (Finset.mem_filter.mp (Finset.mem_toList.mp hS)).2)]
    exact list_map_toList_sum _ _
  have hneg_ml : ∀ i : Fin φ.length,
      ((negTerms i).map fun p => (p.1 : ℤ) • termML p.2).sum =
      mulML (∑ S ∈ (π.poly i).support.filter (fun S => π.poly i S < 0),
        Finsupp.single S (-(π.poly i S))) (clauseNegML (φ.get i)) := by
    intro i
    unfold negTerms
    rw [List.map_map, mulML_finset_sum_left]; dsimp only [Function.comp_def]
    rw [← list_map_toList_sum]
    have hsum : ∀ L : List (Finset V), (∀ S ∈ L, π.poly i S < 0) →
        (L.map fun S => ((π.poly i S).natAbs : ℤ) •
          termML (S.toList.map (fun v => (v, true)) ++ (φ.get i).map Std.Sat.Literal.negate)).sum =
        (L.map fun S => mulML (Finsupp.single S (-(π.poly i S))) (clauseNegML (φ.get i))).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons S tl ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, termML_append,
          termML_pos_finset]
        have habs : ((π.poly i S).natAbs : ℤ) = -(π.poly i S) :=
          Int.ofNat_natAbs_of_nonpos (le_of_lt (hL S List.mem_cons_self))
        rw [habs, ← mulML_smul_left, Finsupp.smul_single, smul_eq_mul, mul_one]
        change mulML (Finsupp.single S (-π.poly i S)) (clauseNegML (φ.get i)) + _ = _
        rw [ih fun T hT => hL T (List.mem_cons_of_mem S hT)]
    exact hsum _ (fun S hS => (Finset.mem_filter.mp (Finset.mem_toList.mp hS)).2)
  have hpoly_split : ∀ i : Fin φ.length,
      π.poly i =
        (∑ S ∈ (π.poly i).support.filter (fun S => 0 < π.poly i S), Finsupp.single S (π.poly i S)) -
        (∑ S ∈ (π.poly i).support.filter (fun S => π.poly i S < 0),
          Finsupp.single S (-(π.poly i S))) := by
    intro i
    apply eq_of_evalML_eq; intro x
    rw [evalML_sub, evalML_sum, evalML_sum]
    have hdisj : Disjoint ((π.poly i).support.filter fun S => 0 < π.poly i S)
        ((π.poly i).support.filter fun S => π.poly i S < 0) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : (π.poly i).support =
        ((π.poly i).support.filter fun S => 0 < π.poly i S) ∪
        ((π.poly i).support.filter fun S => π.poly i S < 0) := by
      ext S; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hS; have hne := Finsupp.mem_support_iff.mp hS
        by_cases h : 0 < π.poly i S
        · exact Or.inl ⟨hS, h⟩
        · exact Or.inr ⟨hS, by omega⟩
      · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
    conv_lhs =>
      simp only [evalML_eq_sum]
      simp only [Finsupp.sum]
      rw [hunion, Finset.sum_union hdisj]
    simp_rw [evalML_single]
    have hneg_sum : (∑ S ∈ (π.poly i).support.filter (fun S => π.poly i S < 0),
        -(π.poly i S) * if ∀ v ∈ S, x v = true then (1 : ℤ) else 0) =
        -(∑ S ∈ (π.poly i).support.filter (fun S => π.poly i S < 0),
          π.poly i S * if ∀ v ∈ S, x v = true then (1 : ℤ) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hneg_sum]; ring
  have hrefutes' :
      (∑ i : Fin φ.length, mulML (lhsJ i).toMLPoly (clauseNegML (φ.get i))) =
        Finsupp.single ∅ 1 + rhsJ.toMLPoly := by
    have hrhs_eq : rhsJ.toMLPoly =
        π.junta.toMLPoly +
          ∑ i : Fin φ.length, ((negTerms i).map fun p => (p.1 : ℤ) • termML p.2).sum := by
      simp only [IntConicalJunta.toMLPoly_eq_sum, rhsJ]
      rw [List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap, ← Fin.sum_univ_def]
    rw [hrhs_eq, ← add_assoc, ← π.refutes]
    simp_rw [hneg_ml]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpos_ml i]
    have hmul : mulML (π.poly i) (clauseNegML (φ.get i)) =
        mulML (∑ S ∈ (π.poly i).support.filter (fun S => 0 < π.poly i S),
          Finsupp.single S (π.poly i S)) (clauseNegML (φ.get i)) -
        mulML (∑ S ∈ (π.poly i).support.filter (fun S => π.poly i S < 0),
          Finsupp.single S (-(π.poly i S))) (clauseNegML (φ.get i)) := by
      conv_lhs => rw [hpoly_split i]
      exact mulML_sub_left _ _ _
    rw [hmul, sub_add_cancel]
  have hfold_le : ∀ (L : List (ℕ × List (Literal V))) (D : ℕ),
      (∀ p ∈ L, p.2.length ≤ D) → L.foldr (fun p acc => max p.2.length acc) 0 ≤ D := by
    intro L D hL
    induction L with
    | nil => simp
    | cons p tl ih =>
      simp only [List.foldr_cons]
      exact max_le (hL p List.mem_cons_self) (ih fun q hq => hL q (List.mem_cons_of_mem p hq))
  have hdeg_i_le : ∀ i : Fin φ.length, ∀ S ∈ (π.poly i).support,
      S.card + (φ.get i).length ≤ π.degree := by
    intro i S hS
    have hne : π.poly i ≠ 0 := Finsupp.support_nonempty_iff.mp ⟨S, hS⟩
    have hsup := Finset.le_sup (f := fun j : Fin φ.length =>
      if π.poly j = 0 then 0 else degML (π.poly j) + (φ.get j).length) (Finset.mem_univ i)
    have h1 : degML (π.poly i) + (φ.get i).length ≤ π.degree := by
      have : (if π.poly i = 0 then 0 else degML (π.poly i) + (φ.get i).length) ≤ π.degree :=
        le_trans hsup (le_max_left _ _)
      simpa [hne] using this
    have h2 : S.card ≤ degML (π.poly i) := degML_le_iff.mp le_rfl S hS
    omega
  refine ⟨⟨lhsJ, rhsJ, hrefutes'⟩, ?_, ?_⟩
  · -- Degree ≤ `π.degree`
    simp only [NormalUnarySARefutation.degree_eq_max]
    apply max_le
    · rw [Finset.sup_le_iff]
      intro i _
      split_ifs with hemp
      · exact Nat.zero_le _
      · have hne_pos : ((π.poly i).support.filter fun S => 0 < π.poly i S).Nonempty := by
          by_contra he
          rw [Finset.not_nonempty_iff_eq_empty] at he
          exact hemp (by simp [lhsJ, posTerms, he])
        rcases hne_pos with ⟨S₀, hS₀⟩
        have hcl : (φ.get i).length ≤ π.degree := by
          have := hdeg_i_le i S₀ (Finset.mem_filter.mp hS₀).1; omega
        have hjd : (lhsJ i).degree ≤ π.degree - (φ.get i).length := by
          simp only [IntConicalJunta.degree_eq_foldr, lhsJ]
          refine hfold_le _ _ fun p hp => ?_
          rcases List.mem_map.mp hp with ⟨S, hS, rfl⟩
          have hSm := (Finset.mem_filter.mp (Finset.mem_toList.mp hS)).1
          have := hdeg_i_le i S hSm
          simp only [List.length_map, Finset.length_toList]; omega
        omega
    · simp only [IntConicalJunta.degree_eq_foldr]; dsimp only [rhsJ]
      refine hfold_le _ _ fun p hp => ?_
      simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hp
      rcases hp with hp | ⟨i, hp⟩
      · have hjd : π.junta.degree ≤ π.degree := le_max_right _ _
        have hfold_mem : ∀ (L : List (ℕ × List (Literal V))) (q : ℕ × List (Literal V)),
            q ∈ L → q.2.length ≤ L.foldr (fun r acc => max r.2.length acc) 0 := by
          intro L q hq; induction L with
          | nil => simp at hq
          | cons a tl ih =>
            simp only [List.foldr_cons]
            rcases List.mem_cons.mp hq with rfl | hq
            · exact le_max_left _ _
            · exact le_trans (ih hq) (le_max_right _ _)
        exact le_trans (hfold_mem π.junta.terms p hp) hjd
      · rcases List.mem_map.mp hp with ⟨S, hS, rfl⟩
        have hSm := (Finset.mem_filter.mp (Finset.mem_toList.mp hS)).1
        have := hdeg_i_le i S hSm
        simp only [List.length_append, List.length_map, Finset.length_toList]
        omega
  · -- Size = `π.size`
    simp only [NormalUnarySARefutation.size_eq_add, UnarySARefutation.size_eq_add]
    dsimp only [lhsJ, rhsJ]
    rw [List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap, ← Fin.sum_univ_def]
    have hsplit_i : ∀ i : Fin φ.length,
        ((posTerms i).map fun p =>
          p.1 * unaryNormML (mulML (termML p.2) (clauseNegML (φ.get i)))).sum +
        ((negTerms i).map fun p => p.1 * unaryNormML (termML p.2)).sum =
        ∑ S ∈ (π.poly i).support,
          (π.poly i S).natAbs * unaryNormML (mulML (Finsupp.single S 1) (clauseNegML (φ.get i)))
            := by
      intro i
      unfold posTerms negTerms
      rw [List.map_map, List.map_map]
      have h1 : ∀ S : Finset V,
          unaryNormML (mulML (termML (S.toList.map fun v => (v, true))) (clauseNegML (φ.get i))) =
          unaryNormML (mulML (Finsupp.single S 1) (clauseNegML (φ.get i))) := fun S => by
        rw [termML_pos_finset]
      have h2 : ∀ S : Finset V,
          unaryNormML (termML (S.toList.map (fun v => (v, true)) ++
            (φ.get i).map Std.Sat.Literal.negate)) =
          unaryNormML (mulML (Finsupp.single S 1) (clauseNegML (φ.get i))) := fun S => by
        rw [termML_append, termML_pos_finset]; rfl
      simp_rw [Function.comp_def, h1, h2]
      rw [list_map_toList_sum, list_map_toList_sum]
      have hdisj : Disjoint ((π.poly i).support.filter fun S => 0 < π.poly i S)
          ((π.poly i).support.filter fun S => π.poly i S < 0) := by
        rw [Finset.disjoint_left]; intro S ha hb
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
      have hunion : (π.poly i).support =
          ((π.poly i).support.filter fun S => 0 < π.poly i S) ∪
          ((π.poly i).support.filter fun S => π.poly i S < 0) := by
        ext S; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hS; have hne := Finsupp.mem_support_iff.mp hS
          by_cases h : 0 < π.poly i S
          · exact Or.inl ⟨hS, h⟩
          · exact Or.inr ⟨hS, by omega⟩
        · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
      rw [← Finset.sum_union hdisj, ← hunion]
    have hsum_add :
        (∑ i : Fin φ.length,
          ((posTerms i).map fun p =>
            p.1 * unaryNormML (mulML (termML p.2) (clauseNegML (φ.get i)))).sum) +
        (∑ i : Fin φ.length, ((negTerms i).map fun p => p.1 * unaryNormML (termML p.2)).sum) =
        ∑ i : Fin φ.length, ∑ S ∈ (π.poly i).support,
          (π.poly i S).natAbs * unaryNormML (mulML (Finsupp.single S 1) (clauseNegML (φ.get i)))
            := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hsplit_i i
    omega

/-- **Lemma 7 (`main.tex:1129-1149`)**: Every depth-`d` `SoL_L` pointer formulation of `S(φ)`
yields a unary Sherali–Adams refutation of `φ` of degree `≤ 5 * d` and size
`≤ 1 + 2 * L * 2 ^ (15 * d)`. -/
public theorem lemma_ppads_to_unary_sa {V : Type*} [DecidableEq V] {φ : CNF V}
    (hφ : ¬ φ.Satisfiable) (hnd : ∀ c ∈ φ, c.Nodup) {L d : ℕ} [NeZero L]
    (F : LinePtrFormulation (searchProblemOfCNF φ hφ) L false) (hd : F.HasDepth d) :
    ∃ π : UnarySARefutation φ, π.degree ≤ 5 * d ∧ π.size ≤ 1 + 2 * L * 2 ^ (15 * d) := by
  classical
  -- Use `eolNodeTree`: `+1` leaves are `SoL` solutions (factor by `C̄_i` on LHS!), `-1` leaves are
  -- proper sources (move to RHS conical junta `J_0` as `+ D_ℓ`!).
  let T (v : Fin L) := eolNodeTree F.succ F.pred F.sol v
  have hT_depth : ∀ v, (T v).depth ≤ 5 * d := fun v =>
    depth_eolNodeTree_le F.succ F.pred F.sol hd.1 hd.2.1 hd.2.2 v
  have hT_pos_correct : ∀ (v : Fin L) (x : V → Bool) (idx : Fin φ.length),
      (T v).eval x = (1, some idx) → (φ.get idx).eval x = false := by
    intro v x idx hev
    let y : LineVar L → Bool := fun
      | (false, u, t) => bitOfNat (finBits L) ((F.succ u).eval x).val t
      | (true, u, t) => bitOfNat (finBits L) ((F.pred u).eval x).val t
    have hsucc : ∀ u, lineSucc y u = (F.succ u).eval x := fun u => by
      simp only [lineSucc_eq_decodeFin, decodeFin_eq_dite]
      have hlt : ((F.succ u).eval x).val < 2 ^ finBits L :=
        lt_of_lt_of_le ((F.succ u).eval x).isLt (le_two_pow_finBits L)
      simp [y, decodeNat_bitOfNat hlt, ((F.succ u).eval x).isLt]
    have hpred : ∀ u, linePred y u = (F.pred u).eval x := fun u => by
      simp only [linePred_eq_decodeFin, decodeFin_eq_dite]
      have hlt : ((F.pred u).eval x).val < 2 ^ finBits L :=
        lt_of_lt_of_le ((F.pred u).eval x).isLt (le_two_pow_finBits L)
      simp [y, decodeNat_bitOfNat hlt, ((F.pred u).eval x).isLt]
    dsimp only [T] at hev
    rw [eval_eolNodeTree_eq] at hev
    have hsol_and_rel : solRel y v ∧ (F.sol v).eval x = idx := by
      simp only [solRel_iff, lineProperSink_iff, lineHasOut_iff, lineHasIn_iff]
      simp only [hsucc, hpred]
      dsimp only at hev
      by_cases hv0 : v.val = 0
      · by_cases ho : ((F.succ v).eval x).val ≠ 0 ∧ (F.pred ((F.succ v).eval x)).eval x = v
        · have hho := iff_true_intro ho
          simp only [hho] at hev; simp [hv0] at hev
        · have hho := iff_false_intro ho
          simp only [hho] at hev
          exact ⟨Or.inl ⟨hv0, ho⟩, by simpa [hv0] using congrArg Prod.snd hev⟩
      · by_cases hi : v.val ≠ 0 ∧ (F.succ ((F.pred v).eval x)).eval x = v
        · have hhi := iff_true_intro hi
          by_cases ho : ((F.succ v).eval x).val ≠ 0 ∧ (F.pred ((F.succ v).eval x)).eval x = v
          · have hho := iff_true_intro ho
            simp only [hhi, hho] at hev; simp [hv0] at hev
          · have hho := iff_false_intro ho
            simp only [hhi, hho] at hev
            exact ⟨Or.inr ⟨hv0, hi, ho⟩, by simpa [hv0] using congrArg Prod.snd hev⟩
        · have hhi := iff_false_intro hi
          by_cases ho : ((F.succ v).eval x).val ≠ 0 ∧ (F.pred ((F.succ v).eval x)).eval x = v
          · have hho := iff_true_intro ho
            simp only [hhi, hho] at hev
            have hfst : (-1 : ℤ) = 1 := by simpa [hv0] using congrArg Prod.fst hev
            omega
          · have hho := iff_false_intro ho
            simp only [hhi, hho] at hev; simp [hv0] at hev
    have hrel_y :
        (if false then eolRel y v
         else solRel (fun
            | (false, u, t) => bitOfNat (finBits L) ((F.succ u).eval x).val t
            | (true, u, t) => bitOfNat (finBits L) ((F.pred u).eval x).val t) v) := by
      rw [ite_eq_right Bool.false_ne_true]
      have hy_eq : (fun
          | (false, u, t) => bitOfNat (finBits L) ((F.succ u).eval x).val t
          | (true, u, t) => bitOfNat (finBits L) ((F.pred u).eval x).val t) = y := by
        funext ⟨b, u, t⟩; cases b <;> rfl
      rw [hy_eq]
      exact hsol_and_rel.1
    have hsol := F.correct x v hrel_y
    rw [hsol_and_rel.2] at hsol
    exact hsol
  have hleaf_vals : ∀ (v : Fin L) (p : List (Literal V) × (ℤ × Option (Fin φ.length))),
      p ∈ dtLeaves (T v) →
      (p.2.1 = 0 ∧ p.2.2 = none) ∨ (p.2.1 = 1 ∧ p.2.2.isSome) ∨ (p.2.1 = -1 ∧ p.2.2.isSome) :=
    fun v p hp => mem_dtLeaves_eolNodeTree_snd F.succ F.pred F.sol v p hp
  have hfactor : ∀ (v : Fin L) (p : List (Literal V) × (ℤ × Option (Fin φ.length)))
      (idx : Fin φ.length),
      p ∈ dtLeaves (T v) ∧ p.2 = (1, some idx) ∧ termML (R := ℤ) p.1 ≠ 0 →
      ∃ rem : List (Literal V),
        mulML (termML (R := ℤ) rem) (clauseNegML (R := ℤ) (φ.get idx)) = termML (R := ℤ) p.1 ∧
        rem.length + (φ.get idx).length ≤ p.1.length := fun v p idx h =>
    (factor_termML_by_clause (R := ℤ) p.1 (φ.get idx) (hnd _ (List.get_mem _ _)) fun x hsat =>
      hT_pos_correct v x idx (by rw [dtLeaves_eval_eq_of_sat (T v) h.1 hsat, h.2.1])).resolve_left
      h.2.2
  let leafPoly (v : Fin L) (p : List (Literal V) × (ℤ × Option (Fin φ.length)))
      (idx : Fin φ.length) : MLPoly V ℤ :=
    if h : p ∈ dtLeaves (T v) ∧ p.2 = (1, some idx) ∧ termML (R := ℤ) p.1 ≠ 0 then
      termML (Classical.choose (hfactor v p idx h))
    else 0
  let poly : Fin φ.length → MLPoly V ℤ := fun idx =>
    ∑ v : Fin L, ((dtLeaves (T v)).map fun p => leafPoly v p idx).sum
  let junta : IntConicalJunta V :=
    ⟨(List.finRange L).flatMap fun v =>
      ((dtLeaves (T v)).filter fun p => decide (p.2.1 = -1)).map fun p => (1, p.1)⟩
  have hleaf_eq : ∀ (v : Fin L) (p : List (Literal V) × (ℤ × Option (Fin φ.length))),
      p ∈ dtLeaves (T v) →
      (∑ idx : Fin φ.length, mulML (leafPoly v p idx) (clauseNegML (φ.get idx))) -
      (if p.2.1 = -1 then termML p.1 else 0) = (p.2.1) • termML p.1 := by
    intro v p hp
    rcases hleaf_vals v p hp with ⟨h0, hnone⟩ | ⟨h1, hsome⟩ | ⟨hm1, _⟩
    · have hzero : ∀ idx, leafPoly v p idx = 0 := fun idx => by
        have hne : p.2 ≠ (1, some idx) := fun h => by
          have := congrArg Prod.fst h; omega
        simp [leafPoly, hne]
      simp [hzero, mulML_zero_left, h0]
    · cases hopt : p.2.2 with
      | none => simp [hopt] at hsome
      | some idx₀ =>
        have hpair : p.2 = (1, some idx₀) := Prod.ext h1 hopt
        rw [Finset.sum_eq_single idx₀]
        · by_cases h0 : termML (R := ℤ) p.1 = 0
          · simp [leafPoly, h0, h1, mulML_zero_left]
          · have hc : p ∈ dtLeaves (T v) ∧ p.2 = (1, some idx₀) ∧ termML (R := ℤ) p.1 ≠ 0 :=
              ⟨hp, hpair, h0⟩
            dsimp only [leafPoly]
            rw [dite_eq_left hc, (Classical.choose_spec (hfactor v p idx₀ hc)).1, h1, one_smul]
            simp
        · intro idx _ hne
          have hnot : ¬ (p ∈ dtLeaves (T v) ∧ p.2 = (1, some idx) ∧ termML (R := ℤ) p.1 ≠ 0) := by
            intro h; rw [hpair] at h; exact hne (Option.some.inj (Prod.mk.inj h.2.1).2.symm)
          simp [leafPoly, hnot, mulML_zero_left]
        · intro hnot; exact absurd (Finset.mem_univ idx₀) hnot
    · have hzero : ∀ idx, leafPoly v p idx = 0 := fun idx => by
        have hne : p.2 ≠ (1, some idx) := fun h => by
          have := congrArg Prod.fst h; omega
        simp [leafPoly, hne]
      simp [hzero, mulML_zero_left, hm1]
  have hrefutes :
      (∑ idx : Fin φ.length, mulML (poly idx) (clauseNegML (φ.get idx))) =
        Finsupp.single ∅ 1 + junta.toMLPoly := by
    have hjunta_ml : junta.toMLPoly =
        ∑ v : Fin L, ((dtLeaves (T v)).map fun p => if p.2.1 = -1 then termML p.1 else 0).sum := by
      simp only [IntConicalJunta.toMLPoly_eq_sum, junta]
      rw [List.map_flatMap, list_sum_flatMap, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [List.map_map]
      induction dtLeaves (T v) with
      | nil => simp
      | cons p tl ih =>
        rw [List.filter_cons]
        by_cases hm : p.2.1 = -1
        · rw [ite_eq_left (decide_eq_true hm), List.map_cons, List.map_cons,
            List.sum_cons, List.sum_cons, ite_eq_left hm, ih]
          simp only [Function.comp_def, Nat.cast_one, one_smul]
        · rw [ite_eq_right (by simpa using hm), List.map_cons, List.sum_cons,
            ite_eq_right hm, zero_add, ih]
    have hdiff_eq :
        (∑ idx : Fin φ.length, mulML (poly idx) (clauseNegML (φ.get idx))) - junta.toMLPoly =
        ∑ v : Fin L, ((dtLeaves (T v)).map fun p => (p.2.1) • termML p.1).sum := by
      rw [hjunta_ml]
      simp only [poly, mulML_finset_sum_left]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp_rw [mulML_list_sum_left, List.map_map]
      have hcomm : ∀ L' : List (List (Literal V) × (ℤ × Option (Fin φ.length))),
          (∀ p ∈ L', p ∈ dtLeaves (T v)) →
          (∑ idx : Fin φ.length,
            (L'.map fun p => mulML (leafPoly v p idx) (clauseNegML (R := ℤ) (φ.get idx))).sum) -
            (L'.map fun p => if p.2.1 = -1 then termML (R := ℤ) p.1 else 0).sum =
          (L'.map fun p => (p.2.1) • termML (R := ℤ) p.1).sum := by
        intro L' hL'
        induction L' with
        | nil => simp
        | cons p tl ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          have h1 := hleaf_eq v p (hL' p List.mem_cons_self)
          have h2 := ih fun q hq => hL' q (List.mem_cons_of_mem p hq)
          abel_nf at h1 h2 ⊢
          rw [← h1, ← h2]
          abel
      exact hcomm (dtLeaves (T v)) (fun _ h => h)
    have hsum1 :
        (∑ v : Fin L, ((dtLeaves (T v)).map fun p => (p.2.1) • termML (R := ℤ) p.1).sum) =
        Finsupp.single ∅ 1 := by
      apply eq_of_evalML_eq; intro x
      rw [evalML_sum, evalML_single]
      simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, one_mul]
      have hev : ∀ v : Fin L,
          evalML ((dtLeaves (T v)).map fun p => (p.2.1) • termML p.1).sum x = ((T v).eval x).1 :=
        fun v => evalML_dtLeaves_sum (T v) Prod.fst x
      simp_rw [hev]
      exact sum_eolNodeTree_fst F.succ F.pred F.sol x
    rw [hsum1] at hdiff_eq
    exact eq_add_of_sub_eq hdiff_eq
  refine ⟨⟨poly, junta, hrefutes⟩, ?_, ?_⟩
  · -- Degree ≤ `5 * d`
    simp only [UnarySARefutation.degree_eq_max]
    apply max_le
    · rw [Finset.sup_le_iff]
      intro idx _
      split_ifs with h0
      · exact Nat.zero_le _
      · have hcl_le : (φ.get idx).length ≤ 5 * d := by
          by_contra hgt
          apply h0
          dsimp only [poly]
          refine Finset.sum_eq_zero fun v _ => ?_
          refine List.sum_eq_zero fun r hr => ?_
          rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
          unfold leafPoly
          split_ifs with hc
          · exfalso
            have hspec := (Classical.choose_spec (hfactor v p idx hc)).2
            have hpl := dtLeaves_path_length_le (T v) hc.1
            have hTd := hT_depth v
            omega
          · rfl
        have hdeg_le : degML (poly idx) ≤ 5 * d - (φ.get idx).length := by
          refine degML_finset_sum_le Finset.univ _ _ fun v _ => ?_
          refine degML_list_sum_le _ _ fun r hr => ?_
          rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
          unfold leafPoly
          split_ifs with hc
          · refine le_trans (degML_termML_le _) ?_
            have hspec := (Classical.choose_spec (hfactor v p idx hc)).2
            have hpl := dtLeaves_path_length_le (T v) hc.1
            have hTd := hT_depth v
            omega
          · simp [degML_eq_sup]
        omega
    · have hfold_le : ∀ (L' : List (ℕ × List (Literal V))),
          (∀ p ∈ L', p.2.length ≤ 5 * d) →
          L'.foldr (fun p acc => max p.2.length acc) 0 ≤ 5 * d := by
        intro L' hL'
        induction L' with
        | nil => simp
        | cons a tl ih =>
          simp only [List.foldr_cons]
          exact max_le (hL' a List.mem_cons_self) (ih fun q hq => hL' q (List.mem_cons_of_mem a hq))
      refine hfold_le _ fun p hp => ?_
      simp only [junta, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and] at hp
      rcases hp with ⟨v, q, ⟨hq, _⟩, rfl⟩
      exact le_trans (dtLeaves_path_length_le (T v) hq) (hT_depth v)
  · -- Size ≤ `1 + 2 * L * 2 ^ (15 * d)`
    simp only [UnarySARefutation.size_eq_add]
    have hterm_lhs :
        (∑ idx : Fin φ.length, ∑ S ∈ (poly idx).support,
          (poly idx S).natAbs *
            unaryNormML (mulML (Finsupp.single S 1) (clauseNegML (φ.get idx)))) ≤
        L * 2 ^ (15 * d) := by
      have hidx_le : ∀ idx : Fin φ.length,
          (∑ S ∈ (poly idx).support,
            (poly idx S).natAbs *
            unaryNormML (mulML (Finsupp.single S 1) (clauseNegML (φ.get idx)))) ≤
          unaryNormML (poly idx) * 2 ^ (5 * d) := by
        intro idx
        by_cases h0 : poly idx = 0
        · simp [h0, unaryNormML_zero]
        · have hcl_le : (φ.get idx).length ≤ 5 * d := by
            by_contra hgt
            apply h0
            refine Finset.sum_eq_zero fun v _ => ?_
            refine List.sum_eq_zero fun r hr => ?_
            rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
            unfold leafPoly
            split_ifs with hc
            · exfalso
              have hspec := (Classical.choose_spec (hfactor v p idx hc)).2
              have hpl := dtLeaves_path_length_le (T v) hc.1
              have hTd := hT_depth v
              omega
            · rfl
          have hcl_norm : unaryNormML (clauseNegML (φ.get idx)) ≤ 2 ^ (5 * d) :=
            le_trans (unaryNormML_termML_le _) (by
              simp only [List.length_map]
              exact Nat.pow_le_pow_right (by decide) hcl_le)
          change _ ≤ (∑ S ∈ (poly idx).support, (poly idx S).natAbs) * 2 ^ (5 * d)
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun S _ => ?_
          exact Nat.mul_le_mul_left _ (le_trans (unaryNormML_mulML_single_le S _) hcl_norm)
      have hpoly_norm : (∑ idx : Fin φ.length, unaryNormML (poly idx)) ≤ L * 2 ^ (10 * d) := by
        have h1 : ∀ idx : Fin φ.length,
            unaryNormML (poly idx) ≤
            ∑ v : Fin L, ((dtLeaves (T v)).map fun p => unaryNormML (leafPoly v p idx)).sum := by
          intro idx
          refine le_trans (unaryNormML_finset_sum_le _ _) (Finset.sum_le_sum fun v _ => ?_)
          refine le_trans (unaryNormML_list_sum_le _) ?_
          rw [List.map_map]; exact le_rfl
        calc (∑ idx : Fin φ.length, unaryNormML (poly idx))
            ≤ ∑ idx : Fin φ.length, ∑ v : Fin L,
                ((dtLeaves (T v)).map fun p => unaryNormML (leafPoly v p idx)).sum :=
              Finset.sum_le_sum fun idx _ => h1 idx
          _ = ∑ v : Fin L, ∑ idx : Fin φ.length,
                ((dtLeaves (T v)).map fun p => unaryNormML (leafPoly v p idx)).sum :=
                  Finset.sum_comm
          _ ≤ ∑ _v : Fin L, 2 ^ (10 * d) := Finset.sum_le_sum fun v _ => by
              have hswap : ∀ L' : List (List (Literal V) × (ℤ × Option (Fin φ.length))),
                  (∀ p ∈ L', p ∈ dtLeaves (T v)) →
                  (∑ idx : Fin φ.length, (L'.map fun p => unaryNormML (leafPoly v p idx)).sum) ≤
                  L'.length * 2 ^ (5 * d) := by
                intro L' hL'
                induction L' with
                | nil => simp
                | cons p tl ih =>
                  simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
                  have hih := ih fun q hq => hL' q (List.mem_cons_of_mem p hq)
                  have hp_mem := hL' p List.mem_cons_self
                  have hp_bound : (∑ idx : Fin φ.length, unaryNormML (leafPoly v p idx)) ≤
                      2 ^ (5 * d) := by
                    cases hopt : p.2.2 with
                    | none =>
                      have : ∀ idx, leafPoly v p idx = 0 := fun idx => by
                        simp [leafPoly, show p.2 ≠ (1, some idx) by
                          intro h; have := congrArg Prod.snd h; simp [hopt] at this]
                      simp [this, unaryNormML_zero]
                    | some idx₀ =>
                      rw [Finset.sum_eq_single idx₀]
                      · unfold leafPoly
                        split_ifs with hc
                        · refine le_trans (unaryNormML_termML_le _) ?_
                          have hspec := (Classical.choose_spec (hfactor v p idx₀ hc)).2
                          have hpl := dtLeaves_path_length_le (T v) hc.1
                          have hTd := hT_depth v
                          exact Nat.pow_le_pow_right (by decide) (by omega)
                        · simp [unaryNormML_zero]
                      · intro idx _ hne
                        have hnot : p.2 ≠ (1, some idx) := fun h => by
                          have := congrArg Prod.snd h; rw [hopt] at this
                          exact hne (Option.some.inj this.symm)
                        simp [leafPoly, hnot, unaryNormML_zero]
                      · intro hnot; exact absurd (Finset.mem_univ idx₀) hnot
                  have : (tl.length + 1) * 2 ^ (5 * d) = 2 ^ (5 * d) + tl.length * 2 ^ (5 * d) := by
                    ring
                  omega
              have hsw := hswap (dtLeaves (T v)) (fun _ h => h)
              have hlen : (dtLeaves (T v)).length ≤ 2 ^ (5 * d) :=
                le_trans (dtLeaves_length_le (T v))
                  (Nat.pow_le_pow_right (by decide) (hT_depth v))
              calc _ ≤ (dtLeaves (T v)).length * 2 ^ (5 * d) := hsw
                _ ≤ 2 ^ (5 * d) * 2 ^ (5 * d) := Nat.mul_le_mul_right _ hlen
                _ = 2 ^ (10 * d) := by rw [← pow_add]; congr 1; omega
          _ = L * 2 ^ (10 * d) := by simp
      calc _ ≤ ∑ idx : Fin φ.length, unaryNormML (poly idx) * 2 ^ (5 * d) :=
            Finset.sum_le_sum fun idx _ => hidx_le idx
        _ = (∑ idx : Fin φ.length, unaryNormML (poly idx)) * 2 ^ (5 * d) :=
          (Finset.sum_mul _ _ _).symm
        _ ≤ L * 2 ^ (10 * d) * 2 ^ (5 * d) := Nat.mul_le_mul_right _ hpoly_norm
        _ = L * 2 ^ (15 * d) := by rw [mul_assoc, ← pow_add]; congr 2; omega
    have hterm_rhs : (junta.terms.map fun p => p.1 * unaryNormML (termML p.2)).sum ≤
        L * 2 ^ (10 * d) := by
      unfold junta
      rw [List.map_flatMap, list_sum_flatMap, ← Fin.sum_univ_def]
      calc (∑ v : Fin L, ((((dtLeaves (T v)).filter fun p => decide (p.2.1 = -1)).map fun p =>
              (1, p.1)).map fun p => p.1 * unaryNormML (termML p.2)).sum)
          ≤ ∑ _v : Fin L, 2 ^ (10 * d) := Finset.sum_le_sum fun v _ => by
              rw [List.map_map]
              have hlist_le : ∀ L' : List (List (Literal V) × (ℤ × Option (Fin φ.length))),
                  (∀ p ∈ L', p ∈ dtLeaves (T v)) →
                  (L'.map fun p => 1 * unaryNormML (termML p.1)).sum ≤ L'.length * 2 ^ (5 * d) := by
                intro L' hL'
                induction L' with
                | nil => simp
                | cons p tl ih =>
                  rw [List.map_cons, List.sum_cons, one_mul, List.length_cons]
                  have h1 : unaryNormML (termML p.1) ≤ 2 ^ (5 * d) :=
                    le_trans (unaryNormML_termML_le p.1)
                      (Nat.pow_le_pow_right (by decide)
                        (le_trans (dtLeaves_path_length_le (T v) (hL' p List.mem_cons_self))
                          (hT_depth v)))
                  have h2 := ih fun q hq => hL' q (List.mem_cons_of_mem p hq)
                  have : (tl.length + 1) * 2 ^ (5 * d) = 2 ^ (5 * d) + tl.length * 2 ^ (5 * d) := by
                    ring
                  omega
              have hf_len : ((dtLeaves (T v)).filter fun p => decide (p.2.1 = -1)).length ≤
                  2 ^ (5 * d) :=
                le_trans (List.length_filter_le _ _)
                  (le_trans (dtLeaves_length_le (T v))
                    (Nat.pow_le_pow_right (by decide) (hT_depth v)))
              calc _ ≤ ((dtLeaves (T v)).filter fun p => decide (p.2.1 =
                -1)).length * 2 ^ (5 * d) :=
                    hlist_le _ (fun p hp => (List.mem_filter.mp hp).1)
                _ ≤ 2 ^ (5 * d) * 2 ^ (5 * d) := Nat.mul_le_mul_right _ hf_len
                _ = 2 ^ (10 * d) := by rw [← pow_add]; congr 1; omega
        _ = L * 2 ^ (10 * d) := by simp
    have hpow_le : 2 ^ (10 * d) ≤ 2 ^ (15 * d) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul_le : L * 2 ^ (10 * d) ≤ L * 2 ^ (15 * d) := Nat.mul_le_mul_left L hpow_le
    nlinarith

/-- **Lemma 8 (`main.tex:1156-1214`)**: Every unary Sherali–Adams refutation of `φ` of degree `d`
and size `L` yields a depth-`d` `SoL_L` pointer formulation of `S(φ)` (via Lemma 6 normal form). -/
public theorem lemma_unary_sa_to_ppads {V : Type*} [DecidableEq V] {φ : CNF V}
    (hφ : ¬ φ.Satisfiable) (π : UnarySARefutation φ) :
    have : NeZero π.size := ⟨by simp only [UnarySARefutation.size_eq_add]; omega⟩
    ∃ F : LinePtrFormulation (searchProblemOfCNF φ hφ) π.size false,
      F.HasDepth π.degree := by
  classical
  have : NeZero π.size := ⟨by simp only [UnarySARefutation.size_eq_add]; omega⟩
  obtain ⟨π', hdeg', hsize'⟩ := lemma_sa_normal_form π
  -- Flatten all LHS terms `(i, (λ, t))` and RHS terms `(λ, t)` into a single list of groups!
  let lhsGroups : List (Option (Fin φ.length) × ℕ × List (Literal V)) :=
    (List.finRange φ.length).flatMap fun i =>
      (π'.lhsJunta i).terms.map fun p => (some i, p)
  let rhsGroups : List (Option (Fin φ.length) × ℕ × List (Literal V)) :=
    π'.rhsJunta.terms.map fun p => (none, p)
  let groups := lhsGroups ++ rhsGroups
  let K := groups.length
  let fallbackIdx : Fin φ.length :=
    Classical.choose ((searchProblemOfCNF φ hφ).total fun _ => false)
  let P : Fin K → MLPoly V ℤ := fun k =>
    match groups.get k with
    | (some i, c_w, t) => (c_w : ℤ) • mulML (termML t) (clauseNegML (φ.get i))
    | (none, c_w, t) => -((c_w : ℤ) • termML t)
  let W : Fin K → Finset V := fun k =>
    match groups.get k with
    | (some i, _, t) => (t.map Prod.fst).toFinset ∪ ((φ.get i).map Prod.fst).toFinset
    | (none, _, t) => (t.map Prod.fst).toFinset
  let out : Fin K → Fin φ.length := fun k =>
    match groups.get k with
    | (some i, _, _) => i
    | (none, _, _) => fallbackIdx
  have hsumP : (∑ k : Fin K, P k) = Finsupp.single ∅ 1 := by
    have hlist_sum : (∑ k : Fin K, P k) =
        (groups.map fun g =>
          match g with
          | (some i, c_w, t) => (c_w : ℤ) • mulML (termML t) (clauseNegML (φ.get i))
          | (none, c_w, t) => -((c_w : ℤ) • termML t)).sum := by
      rw [Fin.sum_univ_def]
      congr 1; apply List.ext_getElem
      · simp [K]
      · intro idx h1 h2
        simp only [List.getElem_map, List.getElem_finRange]
        dsimp only [P]
        rfl
    rw [hlist_sum]
    unfold groups lhsGroups rhsGroups
    rw [List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap, ← Fin.sum_univ_def]
    have hlhs :
        (∑ i : Fin φ.length,
          (((π'.lhsJunta i).terms.map fun p => (some i, p)).map fun g =>
            match g with
            | (some j, c_w, t) => (c_w : ℤ) • mulML (termML t) (clauseNegML (φ.get j))
            | (none, c_w, t) => -((c_w : ℤ) • termML t)).sum) =
        ∑ i : Fin φ.length, mulML (π'.lhsJunta i).toMLPoly (clauseNegML (φ.get i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.map_map]
      simp only [IntConicalJunta.toMLPoly_eq_sum]
      rw [mulML_list_sum_left, List.map_map]
      congr 1; refine List.map_congr_left fun p _ => ?_
      exact (mulML_smul_left _ _ _).symm
    have hrhs :
        ((π'.rhsJunta.terms.map fun p => (none, p)).map fun g =>
          match g with
          | (some j, c_w, t) => (c_w : ℤ) • mulML (termML t) (clauseNegML (φ.get j))
          | (none, c_w, t) => -((c_w : ℤ) • termML t)).sum =
        -π'.rhsJunta.toMLPoly := by
      rw [List.map_map]
      simp only [IntConicalJunta.toMLPoly_eq_sum]
      induction π'.rhsJunta.terms with
      | nil => simp
      | cons p tl ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_def] at ih ⊢
        rw [ih, neg_add]
    rw [hlhs, hrhs, π'.refutes]
    abel
  have hnorm_eq : 1 + ∑ k : Fin K, unaryNormML (P k) = π.size := by
    rw [← hsize']
    simp only [NormalUnarySARefutation.size_eq_add]
    have hlist_norm : (∑ k : Fin K, unaryNormML (P k)) =
        (groups.map fun g =>
          match g with
          | (some i, c_w, t) => c_w * unaryNormML (mulML (termML t) (clauseNegML (φ.get i)))
          | (none, c_w, t) => c_w * unaryNormML (termML t)).sum := by
      rw [Fin.sum_univ_def]
      congr 1; apply List.ext_getElem
      · simp [K]
      · intro idx h1 h2
        simp only [List.getElem_map, List.getElem_finRange]
        dsimp only [P]
        have hidx : idx < groups.length := by simpa [K] using h1
        change unaryNormML (match groups[idx]'hidx with
          | (some i, c_w, t) => (c_w : ℤ) • mulML (termML t) (clauseNegML (φ.get i))
          | (none, c_w, t) => -((c_w : ℤ) • termML t)) = _
        cases groups[idx]'hidx with
        | mk o p =>
          cases o <;> rcases p with ⟨c_w, t⟩
          · rw [unaryNormML_neg, unaryNormML_smul, Int.natAbs_natCast]
          · rw [unaryNormML_smul, Int.natAbs_natCast]
    rw [hlist_norm]
    unfold groups lhsGroups rhsGroups
    rw [List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap,
      ← Fin.sum_univ_def, List.map_map]
    have hlhs :
        (∑ i : Fin φ.length,
          (((π'.lhsJunta i).terms.map fun p => (some i, p)).map fun g =>
            match g with
            | (some j, c_w, t) => c_w * unaryNormML (mulML (termML t) (clauseNegML (φ.get j)))
            | (none, c_w, t) => c_w * unaryNormML (termML t)).sum) =
        ∑ i : Fin φ.length, ((π'.lhsJunta i).terms.map fun p =>
          p.1 * unaryNormML (mulML (termML p.2) (clauseNegML (φ.get i)))).sum := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.map_map]; rfl
    dsimp only [Function.comp_def]
    rw [hlhs, Nat.add_assoc]
  have hsupp_sub : ∀ k : Fin K, ∀ S ∈ (P k).support, S ⊆ W k := by
    have hterm_supp : ∀ (t : List (Literal V)) (S : Finset V),
        S ∈ (termML (R := ℤ) t).support → S ⊆ (t.map Prod.fst).toFinset := by
      intro t
      induction t with
      | nil =>
        intro S hS
        have := Finsupp.support_single_subset hS
        simp only [Finset.mem_singleton] at this; subst this; simp
      | cons l ls ih =>
        intro S hS
        simp only [termML_cons] at hS
        rw [Finsupp.mem_support_iff] at hS
        -- Every monomial in `mulML (litML l) (termML ls)` is `U ∪ T` with `U ⊆ {l.1}` and `T ∈
        -- support`.
        intro v hv
        by_contra hnot
        apply hS
        simp only [mulML_eq_sum]
        rw [Finsupp.sum_apply]
        refine Finset.sum_eq_zero fun U hU => ?_
        dsimp only
        rw [Finsupp.sum_apply]
        refine Finset.sum_eq_zero fun T hT => ?_
        dsimp only
        rw [Finsupp.single_apply]
        split_ifs with hUT
        · exfalso
          rw [← hUT, Finset.mem_union] at hv
          rcases hv with hvU | hvT
          · have hUsub : U ⊆ {l.1} := by
              simp only [litML_eq_ite] at hU
              split_ifs at hU
              · have := Finsupp.support_single_subset hU
                simp only [Finset.mem_singleton] at this; subst this; exact subset_rfl
              · rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hU
                by_cases h1 : U = ∅
                · subst h1; simp
                · by_cases h2 : U = {l.1}
                  · subst h2; exact subset_rfl
                  · exfalso; apply hU; simp [Ne.symm h1, Ne.symm h2]
            have := Finset.mem_singleton.mp (hUsub hvU)
            subst this
            exact hnot (List.mem_toFinset.mpr List.mem_cons_self)
          · have hv_ls := ih T hT hvT
            exact hnot (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hv_ls)))
        · rfl
    intro k S hS
    dsimp only [P, W] at hS ⊢
    generalize groups.get k = g at hS ⊢
    rcases g with ⟨o, c_w, t⟩
    cases o with
    | none =>
      rw [Finsupp.support_neg] at hS
      exact hterm_supp t S (Finsupp.support_smul hS)
    | some i =>
      have h1 := Finsupp.support_smul hS
      rw [clauseNegML_eq_termML, ← termML_append] at h1
      have hsub := hterm_supp (t ++ (φ.get i).map Std.Sat.Literal.negate) S h1
      refine Finset.Subset.trans hsub ?_
      intro v hv
      simp only [List.mem_toFinset, List.mem_map, List.mem_append, Finset.mem_union] at hv ⊢
      rcases hv with ⟨l, hl | hl, rfl⟩
      · exact Or.inl ⟨l, hl, rfl⟩
      · rcases hl with ⟨l₀, hl₀, rfl⟩
        exact Or.inr ⟨l₀, hl₀, rfl⟩
  have hdeg : ∀ k : Fin K, ∀ S ∈ (P k).support, (W k ∪ S).card ≤ π.degree := by
    intro k S hS
    have hunion : W k ∪ S = W k := Finset.union_eq_left.mpr (hsupp_sub k S hS)
    rw [hunion]
    have hfold_mem : ∀ (L' : List (ℕ × List (Literal V))) (q : ℕ × List (Literal V)),
        q ∈ L' → q.2.length ≤ L'.foldr (fun r acc => max r.2.length acc) 0 := by
      intro L' q hq; induction L' with
      | nil => simp at hq
      | cons a tl ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hq with rfl | hq
        · exact le_max_left _ _
        · exact le_trans (ih hq) (le_max_right _ _)
    have hg_mem : groups.get k ∈ groups := List.get_mem _ _
    dsimp only [W]
    cases hg : groups.get k with
    | mk o p =>
      rw [hg] at hg_mem
      cases o with
      | none =>
        rcases p with ⟨c_w, t⟩
        simp only [groups, lhsGroups, rhsGroups, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and] at hg_mem
        rcases hg_mem with ⟨_, _, _, hbad⟩ | ⟨q, hq, heq⟩
        · cases hbad
        · injection heq with _ hqeq
          rw [hqeq] at hq
          have h1 : t.length ≤ π'.rhsJunta.degree := hfold_mem _ (c_w, t) hq
          have h2 : π'.rhsJunta.degree ≤ π'.degree := le_max_right _ _
          have h3 : (t.map Prod.fst).toFinset.card ≤ t.length :=
            le_trans (List.toFinset_card_le _) (by simp)
          exact le_trans h3 (le_trans h1 (le_trans h2 hdeg'))
      | some i =>
        rcases p with ⟨c_w, t⟩
        simp only [groups, lhsGroups, rhsGroups, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and] at hg_mem
        rcases hg_mem with ⟨i', q, hq, heq⟩ | ⟨_, _, hbad⟩
        · injection heq with hi hqeq
          injection hi with hi'; subst hi'; rw [hqeq] at hq
          have hne : (π'.lhsJunta i').terms ≠ [] := List.ne_nil_of_mem hq
          have h1 : t.length ≤ (π'.lhsJunta i').degree := hfold_mem _ (c_w, t) hq
          have hsup := Finset.le_sup (f := fun j : Fin φ.length =>
            if (π'.lhsJunta j).terms = [] then 0 else (π'.lhsJunta j).degree + (φ.get j).length)
            (Finset.mem_univ i')
          have h2 : (π'.lhsJunta i').degree + (φ.get i').length ≤ π'.degree := by
            have h1' : (if (π'.lhsJunta i').terms = [] then 0
                else (π'.lhsJunta i').degree + (φ.get i').length) ≤ π'.degree :=
              le_trans hsup (le_max_left _ π'.rhsJunta.degree)
            rwa [ite_eq_right hne] at h1'
          have h3 : (t.map Prod.fst).toFinset.card ≤ t.length :=
            le_trans (List.toFinset_card_le _) (by simp)
          have h4 : ((φ.get i').map Prod.fst).toFinset.card ≤ (φ.get i').length :=
            le_trans (List.toFinset_card_le _) (by simp)
          have h5 := Finset.card_union_le
            (t.map Prod.fst).toFinset ((φ.get i').map Prod.fst).toFinset
          exact le_trans h5 (le_trans (Nat.add_le_add h3 h4)
            (le_trans (Nat.add_le_add_right h1 (φ.get i').length) (le_trans h2 hdeg')))
        · cases hbad
  have hgroup : ∀ (k : Fin K) (α : W k → Bool),
      (∀ x : V → Bool, (∀ v : W k, x v.1 = α v) → (searchProblemOfCNF φ hφ).rel x (out k)) ∨
      (restrictML (P k) (W k) α = 0) ∨
      (false = false ∧ (∀ S ∈ (P k).support, S ⊆ W k) ∧ restrictML (P k) (W k) α ∅ ≤ 0) := by
    intro k α
    let x₀ := patchAssign (W k) α (fun _ => false)
    cases hg : groups.get k with
    | mk o p =>
      cases o with
      | none =>
        rcases p with ⟨c_w, t⟩
        right; right
        refine ⟨rfl, hsupp_sub k, ?_⟩
        -- Since `P k` is supported in `W k`, `restrictML (P k) (W k) α ∅ = evalML (P k) x₀`.
        -- term) ≤ 0`.
        have heval_eq : restrictML (P k) (W k) α ∅ = evalML (P k) x₀ := by
          have h1 := evalML_restrictML (P k) (W k) α (fun _ => false)
          rw [← h1]
          have hsupp0 : ∀ S ∈ (restrictML (P k) (W k) α).support, S = ∅ := by
            intro S hS
            rw [Finsupp.mem_support_iff, restrictML_apply_eq] at hS
            obtain ⟨T, hT, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
            have hTsub := hsupp_sub k T (Finset.mem_filter.mp hT).1
            have hTeq := (Finset.mem_filter.mp hT).2.2
            rw [← hTeq, Finset.sdiff_eq_empty_iff_subset.mpr hTsub]
          simp only [evalML_eq_sum]
          rw [Finsupp.sum]
          by_cases h0 : ∅ ∈ (restrictML (P k) (W k) α).support
          · rw [Finset.sum_eq_single ∅]
            · simp
            · intro S hS hne; exact (hne (hsupp0 S hS)).elim
            · intro hnot; exact (hnot h0).elim
          · have hemp : (restrictML (P k) (W k) α).support = ∅ := by
              ext S; simp only [Finset.notMem_empty, iff_false]
              intro hS; exact h0 (hsupp0 S hS ▸ hS)
            rw [hemp, Finset.sum_empty]
            exact Finsupp.notMem_support_iff.mp h0
        rw [heval_eq]
        simp only [P, hg]
        have hsmul : evalML (-((c_w : ℤ) • termML (R := ℤ) t)) x₀ =
            -(c_w * evalML (termML (R := ℤ) t) x₀) := by
          have hneg : evalML (-((c_w : ℤ) • termML (R := ℤ) t)) x₀ =
              -evalML ((c_w : ℤ) • termML (R := ℤ) t) x₀ := by
            have := evalML_sub (0 : MLPoly V ℤ) ((c_w : ℤ) • termML (R := ℤ) t) x₀
            simpa [evalML_zero] using this
          rw [hneg]
          congr 1
          simp only [evalML_eq_sum]
          rw [Finsupp.sum_smul_index' (by intro _; simp)]
          simp only [Finsupp.sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => by ring
        rw [hsmul, evalML_termML]
        split_ifs <;> omega
      | some i =>
        rcases p with ⟨c_w, t⟩
        by_cases hsat : (φ.get i).eval x₀ = true
        · right; left
          apply eq_of_evalML_eq; intro y
          rw [evalML_restrictML, evalML_zero]
          simp only [P, hg]
          have hsmul : evalML ((c_w : ℤ) • mulML (termML t) (clauseNegML (φ.get i)))
              (patchAssign (W k) α y) =
              (c_w : ℤ) * (evalML (termML t) (patchAssign (W k) α y) *
                evalML (clauseNegML (φ.get i)) (patchAssign (W k) α y)) := by
            rw [← evalML_mulML]
            simp only [evalML_eq_sum]
            rw [Finsupp.sum_smul_index' (by intro _; simp)]
            simp only [Finsupp.sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => by ring
          rw [hsmul, evalML_clauseNegML]
          have hcl : (φ.get i).eval (patchAssign (W k) α y) = true := by
            rw [Clause.eval_eq_true_iff] at hsat ⊢
            rcases hsat with ⟨l, hl, hxl⟩
            have hlW : l.1 ∈ W k := by
              simp only [W, hg, Finset.mem_union, List.mem_toFinset, List.mem_map]
              exact Or.inr ⟨l, hl, rfl⟩
            exact ⟨l, hl, by simpa [x₀, patchAssign_apply, hlW] using hxl⟩
          rw [hcl]; simp
        · left
          intro x hx
          simp only [Bool.not_eq_true] at hsat
          change (φ.get (out k)).eval x = false
          simp only [out, hg]
          rw [← hsat]
          apply Bool.eq_iff_iff.mpr
          simp only [Clause.eval_eq_true_iff]
          constructor <;> rintro ⟨l, hl, hxl⟩ <;>
            have hlW : l.1 ∈ W k := by
              simp only [W, hg, Finset.mem_union, List.mem_toFinset, List.mem_map]
              exact Or.inr ⟨l, hl, rfl⟩
          · exact ⟨l, hl, by simpa [x₀, patchAssign_apply, hlW, hx ⟨l.1, hlW⟩] using hxl⟩
          · exact ⟨l, hl, by simpa [x₀, patchAssign_apply, hlW, hx ⟨l.1, hlW⟩] using hxl⟩
  obtain ⟨F, hFd⟩ := linePtrFormulation_of_signed_decomp P hsumP W out π.degree false hdeg hgroup
  suffices h : ∀ (L : ℕ) [NeZero L], 1 + ∑ k : Fin K, unaryNormML (P k) = L →
      ∃ F : LinePtrFormulation (searchProblemOfCNF φ hφ) L false, F.HasDepth π.degree from
    h π.size hnorm_eq
  intro L _ hL; subst hL; exact ⟨F, hFd⟩

/-- **Theorem (`thm:unarysa-ppads`, `main.tex:1095-1104`)**: Exact linear equivalence
`PPADS^{dt}(S(φ)) = Θ(uSA(φ))` between unary Sherali–Adams and pointer-level `SoL` formulations
of any unsatisfiable CNF `φ` (with duplicate-free clauses). -/
public theorem theorem_unarysa_ppads {V : Type*} [DecidableEq V] {φ : CNF V}
    (hφ : ¬ φ.Satisfiable) (hnd : ∀ c ∈ φ, c.Nodup) :
    ppadsPtrComplexity (searchProblemOfCNF φ hφ) ≤ uSAComplexity φ ∧
    uSAComplexity φ ≤ 21 * ppadsPtrComplexity (searchProblemOfCNF φ hφ) + 3 := by
  classical
  have hppads_nonemp :
      { c : ℕ | ∃ (L : ℕ) (_ : NeZero L) (d : ℕ)
        (F : LinePtrFormulation (searchProblemOfCNF φ hφ) L false),
        F.HasDepth d ∧ Nat.clog 2 L + d ≤ c }.Nonempty := by
    let vars : List V := (φ.flatMap fun c => c.map Prod.fst).dedup
    let F0 : LinePtrFormulation (searchProblemOfCNF φ hφ) 1 false := {
      succ := fun _ => DecisionTree.leaf 0
      pred := fun _ => DecisionTree.leaf 0
      sol := fun _ => DecisionTree.queryAll
        (fun x => Classical.choose ((searchProblemOfCNF φ hφ).total x))
        vars (fun _ => false)
      correct := fun x _ _ => by
        let x' : V → Bool := fun v => if v ∈ vars then x v else false
        have hspec : (φ.get (Classical.choose ((searchProblemOfCNF φ hφ).total x'))).eval x' =
            false := Classical.choose_spec ((searchProblemOfCNF φ hφ).total x')
        rw [DecisionTree.eval_queryAll]
        change (φ.get (Classical.choose ((searchProblemOfCNF φ hφ).total x'))).eval x = false
        rw [← hspec]
        apply Bool.eq_iff_iff.mpr
        simp only [Clause.eval_eq_true_iff]
        have hcφ := List.get_mem φ (Classical.choose ((searchProblemOfCNF φ hφ).total x'))
        constructor <;> rintro ⟨l, hl, hxl⟩ <;>
          have hlV : l.1 ∈ vars := List.mem_dedup.mpr
            (List.mem_flatMap.mpr ⟨_, hcφ, List.mem_map.mpr ⟨l, hl, rfl⟩⟩)
        · exact ⟨l, hl, by simpa [x', hlV] using hxl⟩
        · exact ⟨l, hl, by simpa [x', hlV] using hxl⟩
    }
    exact ⟨Nat.clog 2 1 + vars.length, 1, inferInstance, vars.length, F0,
      ⟨fun _ => by simp [F0, DecisionTree.depth_leaf],
       fun _ => by simp [F0, DecisionTree.depth_leaf],
       fun _ => DecisionTree.depth_queryAll_le _ _ _⟩, le_rfl⟩
  have huSA_nonemp :
      { c : ℕ | ∃ π : UnarySARefutation φ, Nat.clog 2 π.size + π.degree ≤ c }.Nonempty := by
    rcases hppads_nonemp with ⟨_, L, hL, d, F, hd, _⟩
    obtain ⟨π, _, _⟩ := lemma_ppads_to_unary_sa hφ hnd F hd
    exact ⟨Nat.clog 2 π.size + π.degree, π, le_rfl⟩
  constructor
  · rcases Nat.sInf_mem huSA_nonemp with ⟨π, hπ⟩
    have : NeZero π.size := ⟨by simp only [UnarySARefutation.size_eq_add]; omega⟩
    obtain ⟨F, hF⟩ := lemma_unary_sa_to_ppads hφ π
    have hle : ppadsPtrComplexity (searchProblemOfCNF φ hφ) ≤ Nat.clog 2 π.size + π.degree :=
      Nat.sInf_le ⟨π.size, inferInstance, π.degree, F, hF, le_rfl⟩
    change Nat.clog 2 π.size + π.degree ≤ uSAComplexity φ at hπ
    omega
  · rcases Nat.sInf_mem hppads_nonemp with ⟨L, hL, d, F, hd, hF⟩
    obtain ⟨π, hdeg, hsize⟩ := lemma_ppads_to_unary_sa hφ hnd F hd
    have hclog : Nat.clog 2 π.size ≤ Nat.clog 2 L + 15 * d + 3 := by
      have h1 : π.size ≤ 2 ^ (Nat.clog 2 L + 15 * d + 3) := by
        have hLle : L ≤ 2 ^ Nat.clog 2 L := Nat.le_pow_clog (by decide) L
        have hpos : 1 ≤ 2 ^ Nat.clog 2 L * 2 ^ (15 * d) :=
          Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
        have hmul : L * 2 ^ (15 * d) ≤ 2 ^ Nat.clog 2 L * 2 ^ (15 * d) :=
          Nat.mul_le_mul_right _ hLle
        calc π.size ≤ 1 + 2 * L * 2 ^ (15 * d) := hsize
          _ ≤ 4 * (2 ^ Nat.clog 2 L * 2 ^ (15 * d)) := by nlinarith
          _ ≤ 2 ^ (Nat.clog 2 L + 15 * d + 3) := by
            rw [pow_add, pow_add]
            nlinarith [Nat.two_pow_pos (Nat.clog 2 L), Nat.two_pow_pos (15 * d)]
      exact (Nat.clog_le_iff_le_pow (by decide)).mpr h1
    have hle : uSAComplexity φ ≤ Nat.clog 2 π.size + π.degree := Nat.sInf_le ⟨π, le_rfl⟩
    change Nat.clog 2 L + d ≤ ppadsPtrComplexity (searchProblemOfCNF φ hφ) at hF
    omega

/-- **Corollary (`main.tex:1106-1108`)**: For any sequence `φ_n` of `poly(log n)`-width
unsatisfiable CNFs (with duplicate-free clauses), `S(φ_n) ∈ PPADS^{dt}` iff `uSA(φ_n) =
  poly(log n)`. -/
public theorem corollary_unarysa_ppads {N : ℕ → ℕ} (φ : ∀ n, CNF (Fin (N n)))
    (hφ : ∀ n, ¬ (φ n).Satisfiable) (hnd : ∀ n, ∀ c ∈ φ n, c.Nodup)
    (hwidth : IsPolyLogIn N (fun n => maxClauseWidth (φ n))) :
    let R : QuerySearchProblemSeq := {
      inputLen := N
      Output := fun n => Fin (φ n).length
      problem := fun n => searchProblemOfCNF (φ n) (hφ n)
    }
    PPADSdt R ↔ IsPolyLogIn N (fun n => uSAComplexity (φ n)) := by
  intro R
  have htfnp : InTFNPdt R := by
    rcases hwidth with ⟨C, k, hC⟩
    refine ⟨C, k, fun n idx => ?_⟩
    let c := (φ n).get idx
    let T : DecisionTree (Fin (N n)) Bool :=
      DecisionTree.queryAll (fun x => !c.eval x) (c.map Prod.fst).dedup (fun _ => false)
    refine ⟨T, ?_, fun x => ?_⟩
    · refine le_trans (DecisionTree.depth_queryAll_le _ _ _) ?_
      have hlen : ((c.map Prod.fst).dedup).length ≤ c.width := by
        have hsub : ((c.map Prod.fst).dedup).toFinset ⊆ c.toFinset.image Prod.fst := by
          intro v hv; simp only [List.mem_toFinset, List.mem_dedup, List.mem_map] at hv
          rcases hv with ⟨l, hl, rfl⟩
          exact Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩
        calc ((c.map Prod.fst).dedup).length = ((c.map Prod.fst).dedup).toFinset.card :=
              (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm
          _ ≤ (c.toFinset.image Prod.fst).card := Finset.card_le_card hsub
          _ ≤ c.toFinset.card := Finset.card_image_le
      have hmax : ∀ (L : List (Clause (Fin (N n)))), ∀ cl ∈ L, cl.width ≤ maxClauseWidth L := by
        intro L; induction L with
        | nil => simp
        | cons a tl ih =>
          intro cl hcl
          simp only [maxClauseWidth_eq_foldr, List.foldr_cons]
          rcases List.mem_cons.mp hcl with rfl | hcl
          · exact le_max_left _ _
          · exact le_trans (ih cl hcl) (le_max_right _ _)
      exact le_trans hlen (le_trans (hmax (φ n) c (List.get_mem _ _)) (hC n))
    · simp only [T, DecisionTree.eval_queryAll, Bool.not_eq_true']
      have heq : c.eval (fun v => if v ∈ (c.map Prod.fst).dedup then x v else false) =
        c.eval x := by
        apply Bool.eq_iff_iff.mpr
        simp only [Clause.eval_eq_true_iff]
        constructor <;> rintro ⟨l, hl, hxl⟩ <;>
          have hmem : l.1 ∈ (c.map Prod.fst).dedup :=
            List.mem_dedup.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
        · exact ⟨l, hl, by simpa [hmem] using hxl⟩
        · exact ⟨l, hl, by simpa [hmem] using hxl⟩
      rw [heq]; rfl
  constructor
  · rintro ⟨_, C, k, hC⟩
    refine ⟨21 * (2 * C * C + 4 * C + 2) + 3, 2 * k + 1, fun n => ?_⟩
    obtain ⟨m, F, hFc⟩ := exists_formulation_of_dtComplexity_le (hC n)
    let L := m + 1
    let Fbit : Formulation (R.problem n) (solProblem L) :=
      F.comp ((solProblem L).ofReindexFormulation (Fintype.equivFin (LineVar L)).symm)
    have hFbit_d : Fbit.HasDepth (2 * F.depth) := by
      have h1 : F.HasDepth F.depth := F.depth_le_iff.mp le_rfl
      have h2 :
          ((solProblem L).ofReindexFormulation (Fintype.equivFin (LineVar L)).symm).HasDepth 1 :=
        ⟨fun _ => by simp [TotalSearchProblem.ofReindexFormulation_f,
          DecisionTree.depth_node, DecisionTree.depth_leaf],
         fun _ => by simp [TotalSearchProblem.ofReindexFormulation_g, DecisionTree.depth_leaf]⟩
      have hcomp : Fbit.HasDepth (1 * F.depth + F.depth) := Formulation.comp_hasDepth h1 h2
      simpa [Nat.one_mul, two_mul] using hcomp
    let Fptr := ofSoLFormulation Fbit
    have hFptr_d := ofSoLFormulation_hasDepth Fbit hFbit_d
    have hlogL : Nat.clog 2 L ≤ F.complexity := by
      by_cases hL1 : L ≤ 1
      · have : L = 1 := by omega
        simp [this]
      · have hcard_line : L ≤ Fintype.card (LineVar L) := by
          simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
          have hfb : 1 ≤ finBits L := Nat.clog_pos (by decide) (by omega)
          nlinarith
        have h1 : Nat.clog 2 L ≤ Nat.clog 2 (Fintype.card (LineVar L)) :=
          Nat.clog_mono_right 2 hcard_line
        have hcard_eq : Fintype.card (Fin (solSeq.inputLen m)) = Fintype.card (LineVar L) := by
          simp [solSeq_inputLen, L]
        simp only [Formulation.complexity_eq_add_depth] at hFc ⊢
        rw [hcard_eq] at hFc ⊢
        omega
    have hfb_le : finBits L ≤ F.complexity := hlogL
    have hFd_le : F.depth ≤ F.complexity := by
      simp only [Formulation.complexity_eq_add_depth]; omega
    have hptr_c : ppadsPtrComplexity (searchProblemOfCNF (φ n) (hφ n)) ≤
        Nat.clog 2 L + max (2 * F.depth) (finBits L * (2 * F.depth)) :=
      Nat.sInf_le ⟨L, inferInstance, _, Fptr, hFptr_d, le_rfl⟩
    have hthm := (theorem_unarysa_ppads (hφ n) (hnd n)).2
    set B := Nat.clog 2 (N n + 2)
    have hB1 : 1 ≤ B := Nat.clog_pos (by decide) (by omega)
    have hFbound : F.complexity ≤ C * B ^ k := hFc
    have hpow_le : B ^ (2 * k) ≤ B ^ (2 * k + 1) := Nat.pow_le_pow_right hB1 (by omega)
    have hpow_k : B ^ k ≤ B ^ (2 * k + 1) := Nat.pow_le_pow_right hB1 (by omega)
    have hpow_1 : 1 ≤ B ^ (2 * k + 1) := Nat.one_le_pow _ _ hB1
    have hsq : (C * B ^ k) * (C * B ^ k) = (C * C) * B ^ (2 * k) := by
      rw [two_mul, pow_add]; ring
    have hprod : finBits L * (2 * F.depth) ≤ (C * B ^ k) * (2 * (C * B ^ k)) :=
      Nat.mul_le_mul (le_trans hfb_le hFbound) (Nat.mul_le_mul_left 2 (le_trans hFd_le hFbound))
    have hmax_le : max (2 * F.depth) (finBits L * (2 * F.depth)) ≤
        (2 * C * C + 2 * C) * B ^ (2 * k + 1) + 1 := by
      apply max_le
      · calc 2 * F.depth ≤ 2 * (C * B ^ k) := Nat.mul_le_mul_left 2 (le_trans hFd_le hFbound)
          _ ≤ (2 * C * C + 2 * C) * B ^ (2 * k + 1) + 1 := by nlinarith
      · calc finBits L * (2 * F.depth) ≤ (C * B ^ k) * (2 * (C * B ^ k)) := hprod
          _ = 2 * ((C * B ^ k) * (C * B ^ k)) := by ring
          _ = 2 * ((C * C) * B ^ (2 * k)) := by rw [hsq]
          _ ≤ 2 * ((C * C) * B ^ (2 * k + 1)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hpow_le)
          _ ≤ (2 * C * C + 2 * C) * B ^ (2 * k + 1) + 1 := by nlinarith
    have htotal : Nat.clog 2 L + max (2 * F.depth) (finBits L * (2 * F.depth)) ≤
        (2 * C * C + 3 * C + 1) * B ^ (2 * k + 1) := by
      have h1 : Nat.clog 2 L ≤ C * B ^ (2 * k + 1) :=
        le_trans (le_trans hlogL hFbound) (Nat.mul_le_mul_left _ hpow_k)
      nlinarith
    nlinarith
  · rintro ⟨C, k, hC⟩
    refine ⟨htfnp, 2 * C + 3, k + 1, fun n => ?_⟩
    have hthm := (theorem_unarysa_ppads (hφ n) (hnd n)).1
    have hppads_le : ppadsPtrComplexity (searchProblemOfCNF (φ n) (hφ n)) ≤
        C * (Nat.clog 2 (N n + 2)) ^ k := le_trans hthm (hC n)
    have hppads_nonemp :
        { c : ℕ | ∃ (L : ℕ) (_ : NeZero L) (d : ℕ)
          (F : LinePtrFormulation (searchProblemOfCNF (φ n) (hφ n)) L false),
          F.HasDepth d ∧ Nat.clog 2 L + d ≤ c }.Nonempty := by
      let F0 : LinePtrFormulation (searchProblemOfCNF (φ n) (hφ n)) 1 false := {
        succ := fun _ => DecisionTree.leaf 0
        pred := fun _ => DecisionTree.leaf 0
        sol := fun _ => DecisionTree.queryAll
          (fun x => Classical.choose ((searchProblemOfCNF (φ n) (hφ n)).total x))
          Finset.univ.toList (fun _ => false)
        correct := fun x _ _ => by
          have h : (fun v => if v ∈ Finset.univ.toList then x v else false) = x := by
            funext v; simp
          rw [DecisionTree.eval_queryAll, h]
          exact Classical.choose_spec ((searchProblemOfCNF (φ n) (hφ n)).total x)
      }
      exact ⟨Nat.clog 2 1 + N n, 1, inferInstance, N n, F0,
        ⟨fun _ => by simp [F0, DecisionTree.depth_leaf],
         fun _ => by simp [F0, DecisionTree.depth_leaf],
         fun _ => le_trans (DecisionTree.depth_queryAll_le _ _ _) (by simp)⟩, le_rfl⟩
    rcases Nat.sInf_mem hppads_nonemp with ⟨L, hL, d, Fptr, hd, hLd⟩
    have hLd' : Nat.clog 2 L + d ≤ C * (Nat.clog 2 (N n + 2)) ^ k := le_trans hLd hppads_le
    rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne L) with ⟨m, rfl⟩
    let Fbit : Formulation (R.problem n) (solSeq.problem m) :=
      Fptr.toSoLFormulation.comp
        ((solProblem (m + 1)).toReindexFormulation (Fintype.equivFin (LineVar (m + 1))).symm)
    have hFbit_d : Fbit.HasDepth (2 * d) := by
      have h1 : Fptr.toSoLFormulation.HasDepth d := Fptr.toSoLFormulation_hasDepth hd
      have h2 : ((solProblem (m + 1)).toReindexFormulation
          (Fintype.equivFin (LineVar (m + 1))).symm).HasDepth 1 :=
        ⟨fun _ => by simp [TotalSearchProblem.toReindexFormulation_f,
          DecisionTree.depth_node, DecisionTree.depth_leaf],
         fun _ => by simp [TotalSearchProblem.toReindexFormulation_g, DecisionTree.depth_leaf]⟩
      have hcomp : Fbit.HasDepth (1 * d + d) := Formulation.comp_hasDepth h1 h2
      simpa [Nat.one_mul, two_mul] using hcomp
    have hdt_le : dtComplexity solSeq (R.problem n) ≤ Fbit.complexity := dtComplexity_le Fbit
    have hclog_var : Nat.clog 2 (Fintype.card (Fin (solSeq.inputLen m))) ≤
        2 * Nat.clog 2 (m + 1) + 2 := by
      have hcard : Fintype.card (Fin (solSeq.inputLen m)) = 2 * (m + 1) * finBits (m + 1) := by
        simp [solSeq_inputLen, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        ring
      rw [hcard]
      have hLle : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by decide) (m + 1)
      have hfble : finBits (m + 1) ≤ 2 ^ Nat.clog 2 (m + 1) := le_of_lt Nat.lt_two_pow_self
      have hle : 2 * (m + 1) * finBits (m + 1) ≤ 2 ^ (2 * Nat.clog 2 (m + 1) + 2) := by
        calc 2 * (m + 1) * finBits (m + 1)
            ≤ 2 * (2 ^ Nat.clog 2 (m + 1)) * (2 ^ Nat.clog 2 (m + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hLle) hfble
          _ ≤ 2 ^ (2 * Nat.clog 2 (m + 1) + 2) := by
              rw [show 2 * Nat.clog 2 (m + 1) + 2 =
                  Nat.clog 2 (m + 1) + Nat.clog 2 (m + 1) + 2 by omega, pow_add, pow_add]
              nlinarith [Nat.two_pow_pos (Nat.clog 2 (m + 1))]
      exact (Nat.clog_le_iff_le_pow (by decide)).mpr hle
    have hFbit_c : Fbit.complexity ≤ 2 * Nat.clog 2 (m + 1) + 2 * d + 2 := by
      simp only [Formulation.complexity_eq_add_depth]
      have hfd := Fbit.depth_le_iff.mpr hFbit_d
      omega
    set B := Nat.clog 2 (N n + 2)
    have hB1 : 1 ≤ B := Nat.clog_pos (by decide) (by omega)
    have hpow : B ^ k ≤ B ^ (k + 1) := Nat.pow_le_pow_right hB1 (by omega)
    have h1 : 1 ≤ B ^ (k + 1) := Nat.one_le_pow _ _ hB1
    nlinarith

end

end Papers.arxiv_2205_02168
