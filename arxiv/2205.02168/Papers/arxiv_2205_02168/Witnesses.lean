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
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2205_02168.Appendix
public import Papers.arxiv_2205_02168.AppendixWidthSize
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.Glueability
public import Papers.arxiv_2205_02168.Intersection
public import Papers.arxiv_2205_02168.NullstellensatzDesign
public import Papers.arxiv_2205_02168.PHPDesign
public import Papers.arxiv_2205_02168.ProofSystems

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Intended-Domain Witnesses

This module provides unconditional, non-degenerate witnesses inhabiting the joint hypotheses of
all major parameterized theorems and repaired source notes in the formalization of Göös et al.
(`arXiv:2205.02168`):
- `witnessCNF`: a 2-variable, 4-clause unsatisfiable duplicate-free width-2 CNF with explicit
  Resolution, `UnaryNSRefutation`, `UnarySARefutation`, `SARefutation`, `RevRes`, and `RevResT`
  refutations, jointly inhabiting the hypotheses of Theorems 3 and 6 (`theorem_characterisations`,
  `theorem_intersection`, `theorem_intersection_formal`), Theorems A.1–A.2 (`theorem_sa_coeff_ub`,
  `theorem_ns_coeff_ub`), and Corollary A.3 (`corollary_revres_width_size_ub`).
- `witness_ns_design_and_meet`: non-degenerate Nullstellensatz designs over `ℚ` on the height-2
  pyramid pebbling formula (6 vertices) and `fPHP_2^3`, jointly inhabiting `claim_meet`.
- `fpWitnessSeq` and `witness_glueable_ppp_ueopl`: a non-degenerate input-dependent search problem
  sequence jointly inhabiting `IsGlueable`, `PPPdt`, and `UEOPLdt` (the hypotheses of Lemmas
  `lem:PPP_and_glueable_implies_PPADS` and `lem:ueopl-fp`), alongside the non-`FP^{dt}` glueable
  witnesses `sodAltSeq` and `eoplStarSeq`.
- `witness_claim_inconsistent_counterexample_and_repair`: non-degenerate standing-hypothesis
  witness (`k = 2`, 3 pigeons, 2 holes, 4 input bits) for both the literal refutation
  `counterexample_claim_inconsistent_literal` and the sharp repair `claim_inconsistent_same_hole`.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.BitString Cslib.Pebbling

public section

/-! ## Non-degenerate 2-variable unsatisfiable CNF and proof-system witnesses -/

/-- The complete width-2 unsatisfiable CNF on two variables `Fin 2` (4 duplicate-free clauses). -/
@[expose] public def witnessCNF : CNF (Fin 2) :=
  [ [(0, true), (1, true)],
    [(0, true), (1, false)],
    [(0, false), (1, true)],
    [(0, false), (1, false)] ]

public theorem witnessCNF_not_satisfiable : ¬ witnessCNF.Satisfiable := by
  rintro ⟨x, hx⟩
  simp only [witnessCNF, CNF.eval, List.all_cons, List.all_nil, Bool.and_true, Clause.eval,
    List.any_cons, List.any_nil, Bool.or_false, Literal.eval] at hx
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1] at hx

public theorem witnessCNF_nodup : ∀ c ∈ witnessCNF, c.Nodup := by
  intro c hc
  simp only [witnessCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> decide

private theorem witnessCNF_sum_clauseNegML_eval (x : Fin 2 → Bool) :
    (∑ i : Fin witnessCNF.length, evalML (R := ℤ) (clauseNegML (witnessCNF.get i)) x) = 1 := by
  change (∑ i : Fin 4, evalML (R := ℤ) (clauseNegML (witnessCNF.get i)) x) = 1
  rw [Fin.sum_univ_four]
  have h0 : witnessCNF.get (0 : Fin 4) = [(0, true), (1, true)] := rfl
  have h1 : witnessCNF.get (1 : Fin 4) = [(0, true), (1, false)] := rfl
  have h2 : witnessCNF.get (2 : Fin 4) = [(0, false), (1, true)] := rfl
  have h3 : witnessCNF.get (3 : Fin 4) = [(0, false), (1, false)] := rfl
  rw [h0, h1, h2, h3]
  simp only [evalML_clauseNegML, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
    Literal.eval]
  cases x 0 <;> cases x 1 <;> decide

/-- Concrete degree-2 `UnaryNSRefutation` of `witnessCNF`. -/
public noncomputable def witnessUnaryNS : UnaryNSRefutation witnessCNF where
  poly _ := Finsupp.single ∅ 1
  refutes := by
    apply eq_of_evalML_eq
    intro x
    rw [evalML_sum, evalML_single]
    simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, mul_one]
    have hterm : ∀ i : Fin witnessCNF.length,
        evalML (R := ℤ) (mulML (Finsupp.single ∅ 1) (clauseNegML (witnessCNF.get i))) x =
        evalML (R := ℤ) (clauseNegML (witnessCNF.get i)) x := fun i => by
      rw [evalML_mulML, evalML_single]
      simp
    simp_rw [hterm]
    exact witnessCNF_sum_clauseNegML_eval x

/-- Concrete degree-2 `UnarySARefutation` of `witnessCNF`. -/
public noncomputable def witnessUnarySA : UnarySARefutation witnessCNF where
  poly _ := Finsupp.single ∅ 1
  junta := ⟨[]⟩
  refutes := by
    have hj : (⟨[]⟩ : IntConicalJunta (Fin 2)).toMLPoly = 0 := rfl
    rw [hj, add_zero]
    exact witnessUnaryNS.refutes

/-- Concrete degree-2 real `SARefutation` of `witnessCNF`. -/
public noncomputable def witnessRealSA : SARefutation witnessCNF where
  poly _ := 1
  junta := ⟨[], fun _ h => nomatch h⟩
  refutes x := by
    have hj : (⟨[], fun _ h => nomatch h⟩ : ConicalJunta (Fin 2)).eval x = 0 := rfl
    rw [hj, add_zero]
    have hterm : ∀ i : Fin witnessCNF.length,
        MvPolynomial.eval (bitPoint x) ((1 : MvPolynomial (Fin 2) ℝ) *
          (witnessCNF.get i).toBoolPoly ℝ) =
        (evalML (R := ℤ) (clauseNegML (witnessCNF.get i)) x : ℝ) := fun i => by
      rw [one_mul, eval_toBoolPoly_eq_evalML_clauseNegML, evalML_clauseNegML, evalML_clauseNegML]
      cases (witnessCNF.get i).eval x <;> simp
    simp_rw [hterm, ← Int.cast_sum, witnessCNF_sum_clauseNegML_eval x, Int.cast_one]

public theorem witnessRealSA_hasDegree : witnessRealSA.HasDegree 2 := by
  refine ⟨fun i _ => ?_, by simp [witnessRealSA, ConicalJunta.degree_eq_foldr]⟩
  have h1 : (witnessRealSA.poly i).totalDegree = 0 := MvPolynomial.totalDegree_one
  have hlen : (witnessCNF.get i).length = 2 := by
    fin_cases i <;> rfl
  omega

/-- Concrete width-2, 3-step `RevRes` and `RevResT` refutation of `witnessCNF`. -/
public def witnessRevRes : RevResDeriv (Fin 2) :=
  let c00 : RevClause (Fin 2) := {(0, true), (1, true)}
  let c01 : RevClause (Fin 2) := {(0, true), (1, false)}
  let c10 : RevClause (Fin 2) := {(0, false), (1, true)}
  let c11 : RevClause (Fin 2) := {(0, false), (1, false)}
  let d0 : RevClause (Fin 2) := {(0, true)}
  let d1 : RevClause (Fin 2) := {(0, false)}
  { configs :=
      [ c00 ::ₘ c01 ::ₘ c10 ::ₘ c11 ::ₘ 0,
        d0 ::ₘ c10 ::ₘ c11 ::ₘ 0,
        d1 ::ₘ d0 ::ₘ 0,
        (∅ : RevClause (Fin 2)) ::ₘ 0 ]
    nonempty := List.cons_ne_nil _ _
    valid := by
      refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_
        (List.IsChain.cons_cons ?_ (List.IsChain.singleton _)))
      · have h1 : insert ((1 : Fin 2), true) d0 = c00 := by decide
        have h2 : insert ((1 : Fin 2), false) d0 = c01 := by decide
        rw [← h1, ← h2]
        exact RevResStep.resolve (c10 ::ₘ c11 ::ₘ 0) d0 1 (by decide) (by decide)
      · have h1 : insert ((1 : Fin 2), true) d1 = c10 := by decide
        have h2 : insert ((1 : Fin 2), false) d1 = c11 := by decide
        have hperm : d0 ::ₘ c10 ::ₘ c11 ::ₘ 0 = c10 ::ₘ c11 ::ₘ d0 ::ₘ 0 := by
          rw [Multiset.cons_swap d0 c10, Multiset.cons_swap d0 c11]
        rw [hperm, ← h1, ← h2]
        exact RevResStep.resolve (d0 ::ₘ 0) d1 1 (by decide) (by decide)
      · have h1 : insert ((0 : Fin 2), true) (∅ : RevClause (Fin 2)) = d0 := by decide
        have h2 : insert ((0 : Fin 2), false) (∅ : RevClause (Fin 2)) = d1 := by decide
        have hperm : d1 ::ₘ d0 ::ₘ 0 = d0 ::ₘ d1 ::ₘ 0 := Multiset.cons_swap d1 d0 0
        rw [hperm, ← h1, ← h2]
        exact RevResStep.resolve 0 ∅ 0 (by decide) (by decide) }

public theorem witnessRevRes_isRefutationT : witnessRevRes.IsRefutationT witnessCNF := by
  refine ⟨fun C hC => ?_, 0, rfl, fun _ h => nomatch h⟩
  simp only [RevResDeriv.start_eq_head, witnessRevRes, List.head_cons, Multiset.mem_cons,
    Multiset.notMem_zero, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · exact ⟨[(0, true), (1, true)], by simp [witnessCNF], by decide⟩
  · exact ⟨[(0, true), (1, false)], by simp [witnessCNF], by decide⟩
  · exact ⟨[(0, false), (1, true)], by simp [witnessCNF], by decide⟩
  · exact ⟨[(0, false), (1, false)], by simp [witnessCNF], by decide⟩

public theorem witnessRevRes_isRefutation : witnessRevRes.IsRefutation witnessCNF :=
  ⟨witnessRevRes_isRefutationT.1, by simp [RevResDeriv.finish_eq_getLast, witnessRevRes]⟩

public theorem witnessRevRes_width_le : witnessRevRes.width ≤ 2 := by
  rw [RevResDeriv.width_le_iff]
  intro M hM C hC
  simp only [witnessRevRes, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl <;>
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hC
  · rcases hC with rfl | rfl | rfl | rfl <;> decide
  · rcases hC with rfl | rfl | rfl <;> decide
  · rcases hC with rfl | rfl <;> decide
  · rcases hC with rfl; decide

/-- Joint non-degenerate witness inhabiting all hypotheses of `theorem_characterisations`,
`theorem_intersection`, `theorem_intersection_formal`, `theorem_sa_coeff_ub`,
`theorem_ns_coeff_ub`, and `corollary_revres_width_size_ub`. -/
public theorem witness_characterisations_intersection_appendix :
    ¬ witnessCNF.Satisfiable ∧
    (∀ c ∈ witnessCNF, c.Nodup) ∧
    (∃ ls : List (Clause (Fin 2)), witnessCNF.IsProof ls ∧ [] ∈ ls) ∧
    Nonempty (UnaryNSRefutation witnessCNF) ∧
    Nonempty (UnarySARefutation witnessCNF) ∧
    (∃ π : SARefutation witnessCNF, π.HasDegree 2) ∧
    (∃ π : RevResDeriv (Fin 2),
      π.IsRefutation witnessCNF ∧ π.IsRefutationT witnessCNF ∧ π.width ≤ 2) := by
  obtain ⟨_, ls, hproof, hnil, _⟩ :=
    CNF.exists_refutableInSize_iff_not_satisfiable.mpr witnessCNF_not_satisfiable
  exact ⟨witnessCNF_not_satisfiable, witnessCNF_nodup, ⟨ls, hproof, hnil⟩,
    ⟨witnessUnaryNS⟩, ⟨witnessUnarySA⟩, ⟨witnessRealSA, witnessRealSA_hasDegree⟩,
    ⟨witnessRevRes, witnessRevRes_isRefutation, witnessRevRes_isRefutationT,
      witnessRevRes_width_le⟩⟩

/-! ## Non-degenerate Nullstellensatz design and `clm:meet` witness over `ℚ` -/

/-- Non-degenerate Nullstellensatz designs over `ℚ` (`pyramidPebblingCNF 2` on 6 vertices and
`fphpDesign ℚ 3 2 1`) jointly inhabiting the hypotheses of `claim_meet`. -/
public theorem witness_ns_design_and_meet :
    let _ := fintypePyramidVertex 2
    Nonempty (NSDesign (fphpPolys ℚ 3 2) 2) ∧
    ¬ NS.RefutableInDegree
        (((pyramidPebblingCNF 2).relabel Sum.inl ++
            (pyramidPebblingCNF 2).relabel Sum.inr).toBoolPolys ℚ ++
          Algebraic.boolAxioms (PyramidVertex 2 ⊕ PyramidVertex 2) ℚ) 3 := by
  let _ := fintypePyramidVertex 2
  have hpyr := pyramidPebblingCNF_not_ns_refutable ℚ 2 (by decide)
  exact ⟨⟨fphpDesign ℚ 3 2 1 (by decide) (by decide)⟩, claim_meet hpyr hpyr⟩

/-! ## Non-degenerate glueability, `PPP^{dt}`, `UEOPL^{dt}`, and `clm:inconsistent` witnesses -/

/-- A non-degenerate input-dependent total search problem in `FP^{dt}`: output bit `0` of an
`(n + 2)`-bit input. -/
@[expose] public def fpWitnessProblem (n : ℕ) : TotalSearchProblem (Fin (n + 2)) Bool where
  rel x b := b = x ⟨0, Nat.succ_pos _⟩
  total x := ⟨x ⟨0, Nat.succ_pos _⟩, rfl⟩

/-- Sequence version of `fpWitnessProblem`. -/
@[expose] public def fpWitnessSeq : QuerySearchProblemSeq where
  inputLen n := n + 2
  Output _ := Bool
  problem := fpWitnessProblem

public theorem fpWitnessSeq_nonconstant (n : ℕ) :
    ∃ x y : Fin (fpWitnessSeq.inputLen n) → Bool,
      ∀ o : fpWitnessSeq.Output n,
        ¬ ((fpWitnessSeq.problem n).rel x o ∧ (fpWitnessSeq.problem n).rel y o) := by
  refine ⟨fun _ => false, fun _ => true, fun o ⟨h1, h2⟩ => ?_⟩
  change o = false at h1
  change o = true at h2
  rw [h1] at h2
  cases h2

public theorem inTFNPdt_fpWitnessSeq : InTFNPdt fpWitnessSeq := by
  refine ⟨1, 0, fun n (b : Bool) => ?_⟩
  let T : DecisionTree (Fin (n + 2)) Bool :=
    DecisionTree.node ⟨0, Nat.succ_pos _⟩
      (DecisionTree.leaf (b == false)) (DecisionTree.leaf (b == true))
  refine ⟨T, ?_, fun (x : Fin (n + 2) → Bool) => ?_⟩
  · change T.depth ≤ 1 * _ ^ 0
    simp [T]
  · change T.eval x = true ↔ b = x ⟨0, Nat.succ_pos _⟩
    dsimp only [T]
    rw [DecisionTree.eval_node]
    cases x ⟨0, Nat.succ_pos _⟩ <;> cases b <;> simp

public theorem isGlueable_fpWitnessSeq : IsGlueable fpWitnessSeq := by
  refine ⟨1, 0, fun _ _ => ⟨0, fun n _ k _ _ P _ => ?_⟩⟩
  let T : PartialAssign (Fin (fpWitnessSeq.inputLen n)) →
      DecisionTree (Fin (fpWitnessSeq.inputLen n)) Unit := fun _ =>
    DecisionTree.node ⟨0, Nat.succ_pos _⟩ (DecisionTree.leaf ()) (DecisionTree.leaf ())
  refine ⟨T, fun _ _ => by dsimp only [T]; exact le_rfl, ?_⟩
  intro q hq _ _ hnw
  exfalso
  apply hnw
  simp only [Set.mem_iUnion] at hq
  rcases hq with ⟨p, _, r, _, hr, hcons, rfl⟩
  simp only [dtPartialLeaves_eq_aux, T, dtPartialLeavesAux_node, PartialAssign.empty_apply,
    dtPartialLeavesAux_leaf, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hr
  rcases hr with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · refine ⟨false, fun x hx => ?_⟩
    have hxr := ((PartialAssign.extends_union_iff hcons x).mp hx).2
    exact (hxr ⟨0, Nat.succ_pos _⟩ false (by simp)).symm
  · refine ⟨true, fun x hx => ?_⟩
    have hxr := ((PartialAssign.extends_union_iff hcons x).mp hx).2
    exact (hxr ⟨0, Nat.succ_pos _⟩ true (by simp)).symm

public theorem pppDt_fpWitnessSeq : PPPdt fpWitnessSeq := by
  refine ⟨inTFNPdt_fpWitnessSeq, 2, 1, fun n => ?_⟩
  let F : Formulation (fpWitnessSeq.problem n) (pigeonSeq.problem 0) := {
    f := fun _ => DecisionTree.leaf false
    g := fun _ => DecisionTree.node ⟨0, Nat.succ_pos _⟩
      (DecisionTree.leaf false) (DecisionTree.leaf true)
    correct := fun (x : Fin (n + 2) → Bool) _ _ => by
      change (DecisionTree.node (⟨0, Nat.succ_pos _⟩ : Fin (n + 2))
        (DecisionTree.leaf false) (DecisionTree.leaf true)).eval x = x ⟨0, Nat.succ_pos _⟩
      rw [DecisionTree.eval_node]
      cases x ⟨0, Nat.succ_pos _⟩ <;> simp
  }
  have hle : dtComplexity pigeonSeq (fpWitnessSeq.problem n) ≤ F.complexity := dtComplexity_le F
  have hFd : F.depth ≤ 1 := by
    rw [Formulation.depth_le_iff]
    exact ⟨fun _ => by dsimp only [F]; exact Nat.zero_le 1,
      fun _ => by dsimp only [F]; exact le_rfl⟩
  have hcard : Fintype.card (Fin (pigeonSeq.inputLen 0)) = 0 := by
    change Fintype.card (Fin (Fintype.card (Fin 2 × Fin (Nat.clog 2 1)))) = 0
    decide
  have hclog_pos : 1 ≤ Nat.clog 2 (fpWitnessSeq.inputLen n + 2) :=
    Nat.clog_pos (by decide) (by dsimp [fpWitnessSeq]; omega)
  rw [Formulation.complexity_eq_add_depth] at hle
  rw [hcard] at hle
  simp only [Nat.clog_zero_right, zero_add, pow_one] at hle ⊢
  omega

public theorem ueoplDt_fpWitnessSeq : UEOPLdt fpWitnessSeq := by
  refine ⟨inTFNPdt_fpWitnessSeq, 4, 1, fun n => ?_⟩
  let F : Formulation (fpWitnessSeq.problem n) (ueoplSeq.problem 0) := {
    f := fun _ => DecisionTree.leaf false
    g := fun _ => DecisionTree.node ⟨0, Nat.succ_pos _⟩
      (DecisionTree.leaf false) (DecisionTree.leaf true)
    correct := fun (x : Fin (n + 2) → Bool) _ _ => by
      change (DecisionTree.node (⟨0, Nat.succ_pos _⟩ : Fin (n + 2))
        (DecisionTree.leaf false) (DecisionTree.leaf true)).eval x = x ⟨0, Nat.succ_pos _⟩
      rw [DecisionTree.eval_node]
      cases x ⟨0, Nat.succ_pos _⟩ <;> simp
  }
  have hle : dtComplexity ueoplSeq (fpWitnessSeq.problem n) ≤ F.complexity := dtComplexity_le F
  have hFd : F.depth ≤ 1 := by
    rw [Formulation.depth_le_iff]
    exact ⟨fun _ => by dsimp only [F]; exact Nat.zero_le 1,
      fun _ => by dsimp only [F]; exact le_rfl⟩
  have hcard : Fintype.card (Fin (ueoplSeq.inputLen 0)) = 2 := by
    change Fintype.card (Fin (Fintype.card (Bool × (Fin 1 × Fin 1) × Fin (Nat.clog 2 2)))) = 2
    decide
  have hclog_pos : 1 ≤ Nat.clog 2 (fpWitnessSeq.inputLen n + 2) :=
    Nat.clog_pos (by decide) (by dsimp [fpWitnessSeq]; omega)
  rw [Formulation.complexity_eq_add_depth] at hle
  rw [hcard] at hle
  simp only [show Nat.clog 2 2 = 1 by decide, pow_one] at hle ⊢
  omega

/-- Joint non-degenerate witness inhabiting the hypotheses of both
`lemma_ppp_glueable_implies_ppads` and `lemma_ueopl_glueable_implies_fp` (plus the non-`FP^{dt}`
glueable sequences `sodAltSeq` and `eoplStarSeq`). -/
public theorem witness_glueable_ppp_ueopl :
    IsGlueable fpWitnessSeq ∧ PPPdt fpWitnessSeq ∧ UEOPLdt fpWitnessSeq ∧
    (IsGlueable sodAltSeq ∧ PLSdt sodAltSeq) ∧
    (IsGlueable eoplStarSeq ∧ EOPLdt eoplStarSeq ∧ ¬ InFPdt eoplStarSeq) :=
  ⟨isGlueable_fpWitnessSeq, pppDt_fpWitnessSeq, ueoplDt_fpWitnessSeq,
    ⟨lemma_sod_glueable, plsDt_sodAltSeq⟩,
    ⟨lemma_eopl_star_glueable, eoplDt_eoplStarSeq, not_inFPdt_eoplStarSeq⟩⟩

/-- Non-degenerate standing-hypothesis witness (`k = 2`, 3 pigeons, 2 holes, 4 input bits)
jointly inhabiting `counterexample_claim_inconsistent_literal` and the repaired
`claim_inconsistent_same_hole`. -/
public theorem witness_claim_inconsistent_counterexample_and_repair :
    ∃ (R : TotalSearchProblem (Fin 4) Bool) (F : PigeonPtrFormulation R 3 (by decide)),
      (∀ pair, (F.sol pair).depth ≤ 2) ∧
      IsKGlueable R 2
        { p | ∃ (i : Fin 3) (h : Fin 2), (p, h) ∈ dtPartialLeaves (F.hole i) } ∧
      (∃ (i₁ i₂ : Fin 3) (h₁ h₂ : Fin 2) (p₁ p₂ : PartialAssign (Fin 4)),
        (p₁, h₁) ∈ dtPartialLeaves (F.hole i₁) ∧
        (p₂, h₂) ∈ dtPartialLeaves (F.hole i₂) ∧
        p₁ ≠ p₂ ∧ ¬ p₁.Witnessing R ∧ ¬ p₂.Witnessing R ∧ p₁.Consistent p₂) ∧
      (∀ (i₁ i₂ : Fin 3) (j : Fin 2) (p₁ p₂ : PartialAssign (Fin 4)),
        (p₁, j) ∈ dtPartialLeaves (F.hole i₁) →
        (p₂, j) ∈ dtPartialLeaves (F.hole i₂) →
        ¬ p₁.Witnessing R → ¬ p₂.Witnessing R → p₁.Consistent p₂ →
        i₁ = i₂ ∧ p₁ = p₂) := by
  obtain ⟨R, F, hsol, hglue, i₁, i₂, h₁, h₂, p₁, p₂, hp₁, hp₂, hne, hnw₁, hnw₂, hcons⟩ :=
    counterexample_claim_inconsistent_literal 2
  exact ⟨R, F, hsol, hglue, ⟨i₁, i₂, h₁, h₂, p₁, p₂, hp₁, hp₂, hne, hnw₁, hnw₂, hcons⟩,
    fun i₁' i₂' j p₁' p₂' hp₁' hp₂' hnw₁' hnw₂' hcons' =>
      claim_inconsistent_same_hole F hsol hglue hp₁' hp₂' hnw₁' hnw₂' hcons'⟩

end

end Papers.arxiv_2205_02168
