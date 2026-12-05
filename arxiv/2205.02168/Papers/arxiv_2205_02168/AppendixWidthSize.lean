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
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2205_02168.AlgebraicCharBase
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.ProofSystems

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2205_02168.Appendix
import Papers.arxiv_2205_02168.AppendixBase
import Papers.arxiv_2205_02168.CharacterisationsPPAD
import Papers.arxiv_2205_02168.CharacterisationsPPADS
import Papers.arxiv_2205_02168.CharacterisationsRevRes
import Papers.arxiv_2205_02168.Collapse
import Papers.arxiv_2205_02168.CollapseSOPL
import Papers.arxiv_2205_02168.RevResAlgebraic

/-!
# Width-to-Size Bound for `RevRes` and `RevResT` (Appendix A, Corollary A.3)

Formalizes Corollary A.3 (`main.tex:1893-1897`):
- `revres_width_to_sod_ptrFormulation`: any width-`d` `RevRes` refutation of `φ` on `n` variables
  induces a depth-`(d + 1)` `SoD_L` pointer formulation of `S(φ)` of size `L ≤ (2 * n + 1) ^ d + 1`.
- `unarySA_to_realSA`: converts any `UnarySARefutation φ` to a real `SARefutation φ` of the same
  degree.
- `corollary_revres_width_size_ub`: combines Theorems A.1–A.2, the characterisations of
  `PPADS`/`PPAD`/`SOPL`/`EOPL`, and the black-box collapses to show that any width-`d` `RevRes`
  (resp. `RevResT`) refutation of a duplicate-free `n`-variable CNF `φ` yields a width-`O(d)`,
  size-`exp(n^{O(d)})` `RevRes` (resp. `RevResT`) refutation of `φ`.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.BitString
open scoped Nat

public section

/-! ## Helper: insertion sort in non-increasing order of a `ℕ`-valued key -/

private def insertDesc {α : Type*} (key : α → ℕ) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if key b ≤ key a then a :: b :: bs else b :: insertDesc key a bs

private def sortDesc {α : Type*} (key : α → ℕ) : List α → List α
  | [] => []
  | a :: as => insertDesc key a (sortDesc key as)

private theorem insertDesc_perm {α : Type*} (key : α → ℕ) (a : α) (l : List α) :
    (insertDesc key a l).Perm (a :: l) := by
  induction l with
  | nil => simp [insertDesc]
  | cons b bs ih =>
    unfold insertDesc
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons b ih).trans (List.Perm.swap a b bs)

private theorem sortDesc_perm {α : Type*} (key : α → ℕ) (l : List α) :
    (sortDesc key l).Perm l := by
  induction l with
  | nil => simp [sortDesc]
  | cons a as ih =>
    exact (insertDesc_perm key a (sortDesc key as)).trans (List.Perm.cons a ih)

private theorem insertDesc_pairwise {α : Type*} (key : α → ℕ) (a : α) {l : List α}
    (hl : l.Pairwise (fun x y => key y ≤ key x)) :
    (insertDesc key a l).Pairwise (fun x y => key y ≤ key x) := by
  induction l with
  | nil => simp [insertDesc]
  | cons b bs ih =>
    rcases List.pairwise_cons.mp hl with ⟨hb, hbs⟩
    unfold insertDesc
    split_ifs with hba
    · exact List.pairwise_cons.mpr ⟨fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hba
        · exact le_trans (hb y hy) hba, List.pairwise_cons.mpr ⟨hb, hbs⟩⟩
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hbs⟩
      have hmem := (insertDesc_perm key a bs).mem_iff.mp hy
      rcases List.mem_cons.mp hmem with rfl | hy'
      · omega
      · exact hb y hy'

private theorem sortDesc_pairwise {α : Type*} (key : α → ℕ) (l : List α) :
    (sortDesc key l).Pairwise (fun x y => key y ≤ key x) := by
  induction l with
  | nil => simp [sortDesc]
  | cons a as ih => exact insertDesc_pairwise key a ih

/-! ## Conversion `UnarySARefutation → SARefutation` -/

/-- Convert any integral unary Sherali–Adams refutation into a real Sherali–Adams refutation of at
most the same degree. -/
public theorem unarySA_to_realSA {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : UnarySARefutation φ) :
    ∃ πR : SARefutation φ, πR.HasDegree π.degree := by
  classical
  let polyR : Fin φ.length → MvPolynomial V ℝ := fun i => toMvPoly (mapMLIntToReal (π.poly i))
  let juntaR : ConicalJunta V := {
    terms := π.junta.terms.map fun p => ((p.1 : ℝ), p.2)
    nonneg := fun p hp => by
      rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
      exact Nat.cast_nonneg q.1
  }
  have heval_map : ∀ (q : MLPoly V ℤ) (x : V → Bool),
      evalML (mapMLIntToReal q) x = (evalML (R := ℤ) q x : ℝ) := by
    intro q x
    simp only [mapMLIntToReal_eq_mapRange, evalML_eq_sum]
    rw [Finsupp.sum_mapRange_index (by intro _; simp)]
    simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  have hjunta_eval : ∀ x : V → Bool,
      juntaR.eval x = (evalML (R := ℤ) π.junta.toMLPoly x : ℝ) := by
    intro x
    simp only [juntaR, ConicalJunta.eval_eq_sum, IntConicalJunta.toMLPoly_eq_sum]
    rw [List.map_map]
    dsimp only [Function.comp_def]
    induction π.junta.terms with
    | nil => simp [evalML_zero]
    | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons, evalML_add, Int.cast_add]
      rw [ih]; congr 1
      have hsmul : evalML ((p.1 : ℤ) • termML p.2) x = (p.1 : ℤ) * evalML (termML p.2) x := by
        simp only [evalML_eq_sum]
        rw [Finsupp.sum_smul_index' (by intro _; simp)]
        simp only [Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
      rw [hsmul, evalML_termML]
      split_ifs <;> simp
  have hdeg_toMv : ∀ (q : MLPoly V ℤ), (toMvPoly (mapMLIntToReal q)).totalDegree ≤ degML q := by
    intro q
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro m hm
    simp only [toMvPoly_eq_sum] at hm
    rw [Finsupp.sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
    obtain ⟨S, hS, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hSq : S ∈ q.support := by
      simp only [mapMLIntToReal_eq_mapRange] at hS
      exact Finsupp.support_mapRange hS
    have hdeg_term : (MvPolynomial.C (mapMLIntToReal q S) *
        ∏ v ∈ S, (MvPolynomial.X v : MvPolynomial V ℝ)).totalDegree ≤ S.card := by
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      have hprod_le : ∀ T : Finset V,
          (∏ v ∈ T, (MvPolynomial.X v : MvPolynomial V ℝ)).totalDegree ≤ T.card := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.X a : MvPolynomial V ℝ)
            (∏ v ∈ s, (MvPolynomial.X v : MvPolynomial V ℝ))
          have h2 : (MvPolynomial.X a : MvPolynomial V ℝ).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
          calc (MvPolynomial.X a * ∏ v ∈ s, (MvPolynomial.X v : MvPolynomial V ℝ)).totalDegree
              ≤ (MvPolynomial.X a : MvPolynomial V ℝ).totalDegree +
                  (∏ v ∈ s, (MvPolynomial.X v : MvPolynomial V ℝ)).totalDegree := h1
            _ ≤ 1 + s.card := Nat.add_le_add h2 ih
            _ = s.card + 1 := Nat.add_comm 1 s.card
      exact hprod_le S
    have hm_le : m.sum (fun _ k => k) ≤ (MvPolynomial.C (mapMLIntToReal q S) *
        ∏ v ∈ S, (MvPolynomial.X v : MvPolynomial V ℝ)).totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    exact le_trans hm_le (le_trans hdeg_term (degML_le_iff.mp le_rfl S hSq))
  refine ⟨⟨polyR, juntaR, fun x => ?_⟩, ?_, ?_⟩
  · have href := congrArg (fun p : MLPoly V ℤ => (evalML (R := ℤ) p x : ℝ)) π.refutes
    rw [evalML_sum, evalML_add, evalML_single, Int.cast_sum, Int.cast_add] at href
    simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, mul_one,
      Int.cast_one] at href
    rw [hjunta_eval x, ← href]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, eval_toMvPoly_bitPoint, heval_map, eval_toBoolPoly_eq_evalML_clauseNegML,
      ← mapMLIntToReal_clauseNegML, heval_map, evalML_mulML, Int.cast_mul]
  · intro i hne
    have hpi : π.poly i ≠ 0 := by
      intro h0
      apply hne
      dsimp only [polyR]
      have hm0 : mapMLIntToReal (π.poly i) = 0 := by
        rw [h0]; ext S; simp [mapMLIntToReal_eq_mapRange]
      rw [hm0]; simp [toMvPoly_eq_sum]
    have hsup := Finset.le_sup (f := fun j : Fin φ.length =>
      if π.poly j = 0 then 0 else degML (π.poly j) + (φ.get j).length) (Finset.mem_univ i)
    have hle : degML (π.poly i) + (φ.get i).length ≤ π.degree := by
      have h1 : (if π.poly i = 0 then 0 else degML (π.poly i) + (φ.get i).length) ≤ π.degree :=
        le_trans hsup (le_max_left _ π.junta.degree)
      rwa [ite_eq_right hpi] at h1
    exact le_trans (Nat.add_le_add_right (hdeg_toMv (π.poly i)) _) hle
  · have hfold : juntaR.degree = π.junta.degree := by
      simp only [juntaR, ConicalJunta.degree_eq_foldr, IntConicalJunta.degree_eq_foldr]
      induction π.junta.terms with
      | nil => simp
      | cons p tl ih => simp [ih]
    rw [hfold]; exact le_max_right _ _

/-! ## Width-`d` `RevRes` refutation → small `SoD` pointer formulation -/

/-- Any width-`d` `RevRes` refutation of `φ` on `n = Fintype.card V` variables induces a
depth-`(d + 1)` `SoD_L` pointer formulation of `S(φ)` with `L ≤ (2 * n + 1) ^ d + 1`. -/
public theorem revres_width_to_sod_ptrFormulation {V : Type*} [Fintype V] [DecidableEq V]
    {φ : CNF V} (hφ : ¬ φ.Satisfiable) {d : ℕ}
    (π : RevResDeriv V) (href : π.IsRefutation φ) (hw : π.width ≤ d) :
    ∃ (L : ℕ) (_ : NeZero L) (F : SoDPtrFormulation (searchProblemOfCNF φ hφ) L),
      L ≤ (2 * Fintype.card V + 1) ^ d + 1 ∧ F.HasDepth (d + 1) := by
  classical
  have hlen_pos : 0 < π.configs.length := List.length_pos_of_ne_nil π.nonempty
  have hφ_pos : 0 < φ.length := by
    by_contra h0
    have hnil : φ = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact hφ ⟨fun _ => false, by simp [hnil, CNF.eval]⟩
  -- Every clause appearing in `π.configs` has a well-defined first appearance index.
  let appears (C : RevClause V) : Prop :=
    ∃ t : ℕ, ∃ ht : t < π.configs.length, C ∈ π.configs.get ⟨t, ht⟩
  let firstTime (C : RevClause V) : ℕ :=
    if h : appears C then Nat.find (show ∃ t, ∃ ht : t < π.configs.length,
      C ∈ π.configs.get ⟨t, ht⟩ from h) else π.configs.length
  have happ_empty : appears (∅ : RevClause V) := by
    refine ⟨π.configs.length - 1, Nat.sub_lt hlen_pos zero_lt_one, ?_⟩
    have hlast :
        π.configs.get ⟨π.configs.length - 1, Nat.sub_lt hlen_pos zero_lt_one⟩ = π.finish := by
      simp [RevResDeriv.finish_eq_getLast, List.getLast_eq_getElem]
    rw [hlast]; exact href.2
  have hft_spec : ∀ {C : RevClause V} (h : appears C),
      ∃ ht : firstTime C < π.configs.length,
        C ∈ π.configs.get ⟨firstTime C, ht⟩ ∧
        ∀ t (ht' : t < π.configs.length), C ∈ π.configs.get ⟨t, ht'⟩ → firstTime C ≤ t := by
    intro C h
    have hft : firstTime C = Nat.find h := dite_eq_left h
    rcases Nat.find_spec h with ⟨ht, hmem⟩
    refine ⟨hft ▸ ht, ?_, fun t ht' hmt => ?_⟩
    · have : (⟨firstTime C, hft ▸ ht⟩ : Fin π.configs.length) = ⟨Nat.find h, ht⟩ := Fin.ext hft
      rw [this]; exact hmem
    · rw [hft]; exact Nat.find_min' h ⟨ht', hmt⟩
  have hft_zero_iff : ∀ {C : RevClause V}, appears C → (firstTime C = 0 ↔ C ∈ π.start) := by
    intro C h
    obtain ⟨ht, hmem, hmin⟩ := hft_spec h
    constructor
    · intro h0
      have hst : π.configs.get ⟨0, hlen_pos⟩ = π.start := by
        simp [RevResDeriv.start_eq_head, List.head_eq_getElem_zero]
      rw [← hst]
      have : (⟨0, hlen_pos⟩ : Fin π.configs.length) = ⟨firstTime C, ht⟩ := Fin.ext h0.symm
      rw [this]; exact hmem
    · intro hst
      have hmem0 : C ∈ π.configs.get ⟨0, hlen_pos⟩ := by
        simpa [RevResDeriv.start_eq_head, List.head_eq_getElem_zero] using hst
      exact Nat.eq_zero_of_le_zero (hmin 0 hlen_pos hmem0)
  -- Collect all clauses appearing at or before `firstTime ∅`.
  let S₀ : Finset (RevClause V) :=
    Finset.univ.filter fun C => appears C ∧ firstTime C ≤ firstTime ∅
  have hS₀_card : S₀.card ≤ (2 * Fintype.card V + 1) ^ d := by
    have hsub :
        S₀ ⊆ (Finset.univ : Finset { C : RevClause V // C.card ≤ d }).image Subtype.val := by
      intro C hC
      rcases (Finset.mem_filter.mp hC).2 with ⟨⟨t, ht, hmt⟩, _⟩
      have hcw : C.card ≤ π.width := π.card_le_width (List.get_mem _ ⟨t, ht⟩) hmt
      exact Finset.mem_image.mpr ⟨⟨C, le_trans hcw hw⟩, Finset.mem_univ _, rfl⟩
    calc S₀.card
        ≤ ((Finset.univ : Finset { C : RevClause V // C.card ≤ d }).image Subtype.val).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset { C : RevClause V // C.card ≤ d }).card := Finset.card_image_le
      _ = Fintype.card { C : RevClause V // C.card ≤ d } := Finset.card_univ
      _ ≤ (Fintype.card (Literal V) + 1) ^ d := card_finset_card_le d
      _ = (2 * Fintype.card V + 1) ^ d := by
          simp [Fintype.card_prod, Fintype.card_bool, mul_comm]
  have hmem_empty : (∅ : RevClause V) ∈ S₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, happ_empty, le_rfl⟩
  let P : List (RevClause V) := ∅ :: sortDesc firstTime (S₀.erase ∅).toList
  have hP_perm : P.Perm S₀.toList := by
    have h1 : (∅ :: (S₀.erase ∅).toList).Perm S₀.toList := by
      rw [List.perm_ext_iff_of_nodup]
      · intro C
        simp only [List.mem_cons, Finset.mem_toList, Finset.mem_erase]
        by_cases hC : C = ∅
        · subst hC; simp [hmem_empty]
        · simp [hC]
      · exact List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩
      · exact Finset.nodup_toList _
    exact (List.Perm.cons ∅ (sortDesc_perm firstTime _)).trans h1
  have hP_len : P.length = S₀.card := by
    rw [hP_perm.length_eq, Finset.length_toList]
  have hP_len_pos : 0 < P.length := by simp [P]
  have hP_mem_iff : ∀ C, C ∈ P ↔ C ∈ S₀ := fun C => by
    rw [hP_perm.mem_iff, Finset.mem_toList]
  have hP_pairwise : P.Pairwise (fun A B => firstTime B ≤ firstTime A) := by
    refine List.pairwise_cons.mpr ⟨fun B hB => ?_, sortDesc_pairwise firstTime _⟩
    have hB' : B ∈ S₀ := by
      have := (sortDesc_perm firstTime _).mem_iff.mp hB
      exact Finset.mem_of_mem_erase (Finset.mem_toList.mp this)
    exact (Finset.mem_filter.mp hB').2.2
  have hP_width : ∀ j : Fin P.length, (P.get j).card ≤ d := by
    intro j
    have hmem : P.get j ∈ S₀ := (hP_mem_iff _).mp (List.get_mem _ _)
    rcases (Finset.mem_filter.mp hmem).2.1 with ⟨t, ht, hmt⟩
    exact le_trans (π.card_le_width (List.get_mem _ ⟨t, ht⟩) hmt) hw
  have hP_order : ∀ (a b : Fin P.length),
      firstTime (P.get b) < firstTime (P.get a) → a.val < b.val := by
    intro a b hlt
    by_contra hge
    have hba : b.val ≤ a.val := by omega
    rcases Nat.eq_or_lt_of_le hba with heq | hlt_ba
    · have : b = a := Fin.ext heq
      rw [this] at hlt; exact lt_irrefl _ hlt
    · have hle := List.pairwise_iff_get.mp hP_pairwise b a hlt_ba
      omega
  -- Every non-axiom clause in `P` has a parent (weakening) or resolution pair with strictly smaller
  -- `firstTime`, hence strictly larger index in `P`.
  have hP_step : ∀ j : Fin P.length,
      (∃ idx : Fin φ.length, (φ.get idx).toFinset = P.get j) ∨
      (∃ j₁ : Fin P.length, j.val < j₁.val ∧ P.get j₁ ⊆ P.get j) ∨
      (∃ (v : V) (j₁ j₂ : Fin P.length),
        j.val < j₁.val ∧ j.val < j₂.val ∧
        P.get j₁ = insert (v, true) (P.get j) ∧
        P.get j₂ = insert (v, false) (P.get j)) := by
    intro j
    set C := P.get j
    have hCS : C ∈ S₀ := (hP_mem_iff C).mp (List.get_mem _ j)
    rcases (Finset.mem_filter.mp hCS).2 with ⟨hCapp, hCft_le⟩
    by_cases h0 : firstTime C = 0
    · left
      have hst : C ∈ π.start := (hft_zero_iff hCapp).mp h0
      rcases href.1 C hst with ⟨c, hcφ, hcC⟩
      rcases List.get_of_mem hcφ with ⟨idx, rfl⟩
      exact ⟨idx, hcC⟩
    · right
      obtain ⟨ht, hmem_t, hmin_t⟩ := hft_spec hCapp
      have ht_pos : 0 < firstTime C := Nat.pos_of_ne_zero h0
      let t0 := firstTime C - 1
      have ht0 : t0 < π.configs.length := by omega
      have hnot_prev : C ∉ π.configs.get ⟨t0, ht0⟩ := fun hm => by
        have := hmin_t t0 ht0 hm; omega
      have hstep : RevResStep V (π.configs.get ⟨t0, ht0⟩) (π.configs.get ⟨firstTime C, ht⟩) := by
        have hch := List.isChain_iff_getElem.mp π.valid t0 (by omega)
        have h1 : π.configs[t0] = π.configs.get ⟨t0, ht0⟩ := rfl
        have h2 : π.configs[t0 + 1] = π.configs.get ⟨firstTime C, ht⟩ := by
          simp only [List.get_eq_getElem]; congr 1; omega
        rwa [h1, h2] at hch
      have hmem_P_prev : ∀ D ∈ π.configs.get ⟨t0, ht0⟩,
          ∃ j' : Fin P.length, j.val < j'.val ∧ P.get j' = D := by
        intro D hD
        have hDapp : appears D := ⟨t0, ht0, hD⟩
        obtain ⟨_, _, hDmin⟩ := hft_spec hDapp
        have hDft : firstTime D ≤ t0 := hDmin t0 ht0 hD
        have hDS : D ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDapp, by omega⟩
        rcases List.get_of_mem ((hP_mem_iff D).mpr hDS) with ⟨j', hj'⟩
        refine ⟨j', hP_order j j' ?_, hj'⟩
        rw [hj']; change firstTime D < firstTime C; omega
      generalize hM0 : π.configs.get ⟨t0, ht0⟩ = M0 at hstep hnot_prev hmem_P_prev
      generalize hM1 : π.configs.get ⟨firstTime C, ht⟩ = M1 at hstep hmem_t
      cases hstep with
      | weaken rest D v hp hn =>
        have hCeq : C = insert (v, true) D ∨ C = insert (v, false) D := by
          rcases Multiset.mem_cons.mp hmem_t with h | h1
          · exact Or.inl h
          · rcases Multiset.mem_cons.mp h1 with h | h2
            · exact Or.inr h
            · exact (hnot_prev (Multiset.mem_cons_of_mem h2)).elim
        obtain ⟨j₁, hj₁_gt, hj₁_eq⟩ := hmem_P_prev D (Multiset.mem_cons_self _ _)
        left
        refine ⟨j₁, hj₁_gt, ?_⟩
        rw [hj₁_eq]
        rcases hCeq with h | h <;> rw [h] <;> exact Finset.subset_insert _ _
      | resolve rest D v hp hn =>
        have hCeq : C = D := by
          rcases Multiset.mem_cons.mp hmem_t with h | h1
          · exact h
          · exact (hnot_prev (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h1))).elim
        obtain ⟨j₁, hj₁_gt, hj₁_eq⟩ := hmem_P_prev (insert (v, true) D) (Multiset.mem_cons_self _ _)
        obtain ⟨j₂, hj₂_gt, hj₂_eq⟩ := hmem_P_prev (insert (v, false) D)
          (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        right
        exact ⟨v, j₁, j₂, hj₁_gt, hj₂_gt, by rw [hj₁_eq, hCeq], by rw [hj₂_eq, hCeq]⟩
  -- Build the `SoD_L` pointer formulation with `L = P.length + 1`.
  let L := P.length + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  have : NeZero L := ⟨Nat.ne_of_gt hL_pos⟩
  let clauseDT (C : RevClause V) : DecisionTree V Bool :=
    DecisionTree.queryAll (fun x => evalRevClause x C) (C.image Prod.fst).toList (fun _ => false)
  have hclauseDT_eval : ∀ (C : RevClause V) (x : V → Bool),
      (clauseDT C).eval x = evalRevClause x C := by
    intro C x
    simp only [clauseDT, DecisionTree.eval_queryAll]
    apply Bool.eq_iff_iff.mpr
    simp only [evalRevClause_eq_true_iff]
    constructor <;> rintro ⟨l, hl, hxl⟩ <;>
      have hmem : l.1 ∈ (C.image Prod.fst).toList :=
        Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨l, hl, rfl⟩)
    · exact ⟨l, hl, by simpa [hmem] using hxl⟩
    · exact ⟨l, hl, by simpa [hmem] using hxl⟩
  have hclauseDT_depth : ∀ C : RevClause V, (clauseDT C).depth ≤ C.card := fun C =>
    le_trans (DecisionTree.depth_queryAll_le _ _ _) (by
      rw [Finset.length_toList]; exact Finset.card_image_le)
  let succDT (u : Fin L × Fin L) : DecisionTree V (Option (Fin L)) :=
    if hj : u.2.val < P.length then
      if hax : ∃ idx : Fin φ.length, (φ.get idx).toFinset = P.get ⟨u.2.val, hj⟩ then
        (clauseDT (P.get ⟨u.2.val, hj⟩)).map fun sat => if !sat then some u.2 else none
      else if hrj : u.1.val ≤ u.2.val then
        (clauseDT (P.get ⟨u.2.val, hj⟩)).bind fun sat =>
          if !sat then
            let hstep := (hP_step ⟨u.2.val, hj⟩).resolve_left hax
            if hwk : ∃ j₁ : Fin P.length, u.2.val < j₁.val ∧ P.get j₁ ⊆ P.get ⟨u.2.val, hj⟩ then
              let j₁ := Classical.choose hwk
              DecisionTree.leaf (some ⟨j₁.val, Nat.lt_succ_of_lt j₁.isLt⟩)
            else
              let hres := hstep.resolve_left hwk
              let v := Classical.choose hres
              let j₁ := Classical.choose (Classical.choose_spec hres)
              let j₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec hres))
              DecisionTree.node v
                (DecisionTree.leaf (some ⟨j₁.val, Nat.lt_succ_of_lt j₁.isLt⟩))
                (DecisionTree.leaf (some ⟨j₂.val, Nat.lt_succ_of_lt j₂.isLt⟩))
          else DecisionTree.leaf none
      else DecisionTree.leaf none
    else DecisionTree.leaf none
  let solDT (u : Fin L × Fin L) : DecisionTree V (Fin φ.length) :=
    if hj : u.2.val < P.length then
      if hax : ∃ idx : Fin φ.length, (φ.get idx).toFinset = P.get ⟨u.2.val, hj⟩ then
        DecisionTree.leaf (Classical.choose hax)
      else DecisionTree.leaf ⟨0, hφ_pos⟩
    else DecisionTree.leaf ⟨0, hφ_pos⟩
  refine ⟨L, inferInstance, {
    succ := succDT
    sol := solDT
    correct := fun x u hu => by
      let y : SoDVar L → Bool := fun p => encodeOpt L (ptrBits L) ((succDT p.1).eval x) p.2
      have hsod : ∀ v, sodSucc y v = (succDT v).eval x := fun v => by
        simp only [sodSucc_eq_decodeOpt]; dsimp only [y];
          exact decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _
      have hact_iff : ∀ (r j : Fin L),
          sodActive y (r, j) ↔
          ∃ hj : j.val < P.length, evalRevClause x (P.get ⟨j.val, hj⟩) = false ∧
            ((∃ idx : Fin φ.length, (φ.get idx).toFinset = P.get ⟨j.val, hj⟩) ∨
              r.val ≤ j.val) := by
        intro r j
        rw [sodActive_iff, hsod]
        unfold succDT
        by_cases hj : j.val < P.length
        · rw [dite_eq_left hj]
          by_cases hax : ∃ idx : Fin φ.length, (φ.get idx).toFinset = P.get ⟨j.val, hj⟩
          · rw [dite_eq_left hax, DecisionTree.eval_map, hclauseDT_eval]
            cases hce : evalRevClause x (P.get ⟨j.val, hj⟩)
            · simp only [Bool.not_false, ↓reduceIte, Option.isSome_some]
              exact ⟨fun _ => ⟨hj, hce, Or.inl hax⟩, fun _ => trivial⟩
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_none,
                false_iff, not_exists]
              intro _ h; rw [hce] at h; exact Bool.false_ne_true h.1.symm
          · rw [dite_eq_right hax]
            by_cases hrj : r.val ≤ j.val
            · rw [dite_eq_left hrj, DecisionTree.eval_bind, hclauseDT_eval]
              cases hce : evalRevClause x (P.get ⟨j.val, hj⟩)
              · simp only [Bool.not_false, ↓reduceIte]
                split_ifs
                · simp only [DecisionTree.eval_leaf, Option.isSome_some]
                  exact ⟨fun _ => ⟨hj, hce, Or.inr hrj⟩, fun _ => trivial⟩
                · simp only [DecisionTree.eval_node, DecisionTree.eval_leaf]
                  cases x _ <;>
                    exact ⟨fun _ => ⟨hj, hce, Or.inr hrj⟩, fun _ => by simp⟩
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, DecisionTree.eval_leaf,
                  Option.isSome_none, false_iff, not_exists]
                intro _ h; rw [hce] at h; exact Bool.false_ne_true h.1.symm
            · rw [dite_eq_right hrj, DecisionTree.eval_leaf]
              simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
              rintro _ ⟨_, hax' | hrj'⟩
              · exact hax hax'
              · exact hrj hrj'
        · rw [dite_eq_right hj, DecisionTree.eval_leaf]
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
          intro hj'; exact (hj hj').elim
      change sodRel y u at hu
      rcases hu with ⟨hr0, hj0, hna⟩ | ⟨hrlast, hact⟩ | ⟨hrlt, k, hsk, hna⟩
      · exfalso; apply hna
        rw [hact_iff]
        refine ⟨by omega, ?_, Or.inr (by omega)⟩
        have h0eq : (⟨u.2.val, by omega⟩ : Fin P.length) = ⟨0, hP_len_pos⟩ := Fin.ext hj0
        rw [h0eq]; simp [P, evalRevClause_eq_decide]
      · rw [hact_iff] at hact
        rcases hact with ⟨hj, hfals, hax | hrj⟩
        · change (φ.get ((solDT u).eval x)).eval x = false
          dsimp only [solDT]
          rw [dite_eq_left hj, dite_eq_left hax, DecisionTree.eval_leaf,
            ← evalRevClause_toFinset, Classical.choose_spec hax]
          exact hfals
        · exfalso; dsimp only [L] at hrlast; omega
      · exfalso
        rw [hsod] at hsk
        unfold succDT at hsk
        by_cases hj : u.2.val < P.length
        · rw [dite_eq_left hj] at hsk
          by_cases hax : ∃ idx : Fin φ.length, (φ.get idx).toFinset = P.get ⟨u.2.val, hj⟩
          · rw [dite_eq_left hax, DecisionTree.eval_map, hclauseDT_eval] at hsk
            cases hf : evalRevClause x (P.get ⟨u.2.val, hj⟩)
            · simp only [hf, Bool.not_false, ↓reduceIte, Option.some.injEq] at hsk
              subst hsk
              exact hna ((hact_iff _ _).mpr ⟨hj, hf, Or.inl hax⟩)
            · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsk
              cases hsk
          · rw [dite_eq_right hax] at hsk
            by_cases hrj : u.1.val ≤ u.2.val
            · rw [dite_eq_left hrj, DecisionTree.eval_bind, hclauseDT_eval] at hsk
              cases hf : evalRevClause x (P.get ⟨u.2.val, hj⟩)
              · simp only [hf, Bool.not_false, ↓reduceIte] at hsk
                by_cases hwk : ∃ j₁ : Fin P.length,
                    u.2.val < j₁.val ∧ P.get j₁ ⊆ P.get ⟨u.2.val, hj⟩
                · rw [dite_eq_left hwk, DecisionTree.eval_leaf, Option.some.injEq] at hsk
                  set j₁ := Classical.choose hwk
                  have hj₁_spec := Classical.choose_spec hwk
                  have hk_eq : k.val = j₁.val := congrArg Fin.val hsk.symm
                  have h1_fals : evalRevClause x (P.get j₁) = false := by
                    rw [← Bool.not_eq_true, evalRevClause_eq_true_iff]
                    rintro ⟨l, hl, hxl⟩
                    have hct : evalRevClause x (P.get ⟨u.2.val, hj⟩) = true :=
                      (evalRevClause_eq_true_iff x _).mpr ⟨l, hj₁_spec.2 hl, hxl⟩
                    rw [hf] at hct; exact Bool.false_ne_true hct
                  apply hna; rw [hact_iff]
                  refine ⟨by omega, ?_, Or.inr (by dsimp; omega)⟩
                  have hfeq : (⟨k.val, by omega⟩ : Fin P.length) = j₁ := Fin.ext hk_eq
                  rwa [hfeq]
                · rw [dite_eq_right hwk, DecisionTree.eval_node, DecisionTree.eval_leaf,
                    DecisionTree.eval_leaf] at hsk
                  set hres := ((hP_step ⟨u.2.val, hj⟩).resolve_left hax).resolve_left hwk
                  set v := Classical.choose hres
                  set j₁ := Classical.choose (Classical.choose_spec hres)
                  set j₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec hres))
                  have hspec :=
                    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hres))
                  rcases hspec with ⟨hlt1, hlt2, heq1, heq2⟩
                  cases hxv : x v
                  · rw [hxv] at hsk
                    simp only [Bool.cond_false, Option.some.injEq] at hsk
                    have hk_eq : k.val = j₁.val := congrArg Fin.val hsk.symm
                    have h1_fals : evalRevClause x (P.get j₁) = false := by
                      rw [heq1, evalRevClause_insert, hxv, hf]; rfl
                    apply hna; rw [hact_iff]
                    dsimp only [j₁] at hk_eq; dsimp only at hlt1
                    refine ⟨by omega, ?_, Or.inr (by dsimp; omega)⟩
                    have hfeq : (⟨k.val, by omega⟩ : Fin P.length) = j₁ := Fin.ext hk_eq
                    rwa [hfeq]
                  · rw [hxv] at hsk
                    simp only [Bool.cond_true, Option.some.injEq] at hsk
                    have hk_eq : k.val = j₂.val := congrArg Fin.val hsk.symm
                    have h2_fals : evalRevClause x (P.get j₂) = false := by
                      rw [heq2, evalRevClause_insert, hxv, hf]; rfl
                    apply hna; rw [hact_iff]
                    dsimp only [j₂] at hk_eq; dsimp only at hlt2
                    refine ⟨by omega, ?_, Or.inr (by dsimp; omega)⟩
                    have hfeq : (⟨k.val, by omega⟩ : Fin P.length) = j₂ := Fin.ext hk_eq
                    rwa [hfeq]
              · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  DecisionTree.eval_leaf] at hsk
                cases hsk
            · rw [dite_eq_right hrj, DecisionTree.eval_leaf] at hsk; cases hsk
        · rw [dite_eq_right hj, DecisionTree.eval_leaf] at hsk; cases hsk
  }, ?_, ?_, ?_⟩
  · dsimp only [L]; omega
  · intro u
    dsimp only [succDT]
    by_cases hj : u.2.val < P.length
    · rw [dite_eq_left hj]
      by_cases hax : ∃ idx : Fin φ.length, (φ.get idx).toFinset = P.get ⟨u.2.val, hj⟩
      · rw [dite_eq_left hax, DecisionTree.depth_map]
        exact le_trans (hclauseDT_depth _) (le_trans (hP_width ⟨u.2.val, hj⟩) (Nat.le_succ _))
      · rw [dite_eq_right hax]
        by_cases hrj : u.1.val ≤ u.2.val
        · rw [dite_eq_left hrj]
          refine le_trans (DecisionTree.depth_bind_le _ _ (d := 1) fun sat => ?_) ?_
          · by_cases hsat : (!sat) = true
            · rw [ite_eq_left hsat]
              by_cases hwk : ∃ j₁ : Fin P.length,
                  u.2.val < j₁.val ∧ P.get j₁ ⊆ P.get ⟨u.2.val, hj⟩
              · rw [dite_eq_left hwk]; simp [DecisionTree.depth_leaf]
              · rw [dite_eq_right hwk]; simp [DecisionTree.depth_node, DecisionTree.depth_leaf]
            · rw [ite_eq_right hsat]; simp [DecisionTree.depth_leaf]
          · exact Nat.add_le_add_right (le_trans (hclauseDT_depth _) (hP_width ⟨u.2.val, hj⟩)) 1
        · rw [dite_eq_right hrj]; simp [DecisionTree.depth_leaf]
    · rw [dite_eq_right hj]; simp [DecisionTree.depth_leaf]
  · intro u
    dsimp only [solDT]
    split_ifs <;> simp [DecisionTree.depth_leaf]

/-! ## Corollary A.3 (`main.tex:1893-1897`): Width-to-size upper bound for `RevRes` & `RevResT` -/

/-- **Corollary A.3 (`main.tex:1893-1897`)**: Let `φ` be an unsatisfiable duplicate-free CNF
formula on `n = Fintype.card V` variables.
1. Any width-`d` `RevRes` refutation of `φ` yields a `RevRes` refutation of `φ` of width
   `≤ 30 * (d + 1)` and size `exp(n^{O(d)})`.
2. Any width-`d` `RevResT` refutation of `φ` yields a `RevResT` refutation of `φ` of width
   `≤ 140 * (2 * d + 1)` and size `exp(n^{O(d)})`. -/
public theorem corollary_revres_width_size_ub {V : Type*} [Fintype V] [DecidableEq V]
    {φ : CNF V} (hφ : ¬ φ.Satisfiable) (hnd : ∀ c ∈ φ, c.Nodup) {d : ℕ} :
    let n := Fintype.card V
    let M := (n + 1) ^ d
    let Ksa := 3 * (2 * n + 1) ^ (2 * d)
    let Bsa := Ksa ! * (M + 1) ^ Ksa
    let Ssa := 1 + (Ksa + 1) * M ^ 2 * Bsa
    let Kns := (2 * n + 1) ^ (2 * d)
    let Bns := (Kns + 1) * Nat.factorial M
    let Sns := 1 + Kns * M ^ 2 * Bns
    let Lns := 1 + Sns * Sns ^ 3 * (Sns ^ 3 + 2)
    (∀ π : RevResDeriv V, π.IsRefutation φ → π.width ≤ d →
      ∃ π' : RevResDeriv V, π'.IsRefutation φ ∧
        π'.width ≤ 30 * (d + 1) ∧
        π'.size ≤ 500 * (Ssa ^ 3 + 1) ^ 8 * (6 * (d + 1) + 1) ^ 2 * 2 ^ (60 * (d + 1))) ∧
    (∀ π : RevResDeriv V, π.IsRefutationT φ → π.width ≤ d →
      ∃ π' : RevResDeriv V, π'.IsRefutationT φ ∧
        π'.width ≤ 140 * (2 * d + 1) ∧
        π'.size ≤ 500 * (Lns + 1) ^ 8 * (28 * (2 * d + 1) + 1) ^ 2 * 2 ^ (280 * (2 * d + 1))) := by
  intro n M Ksa Bsa Ssa Kns Bns Sns Lns
  constructor
  · -- Part 1: `RevRes`
    intro π href hw
    obtain ⟨s₁, hs₁nz, F₁, hs₁_le, hF₁⟩ := revres_width_to_sod_ptrFormulation hφ π href hw
    obtain ⟨π_uSA, hdeg_uSA, _⟩ := unarySA_of_revRes hnd π href
    obtain ⟨π_SA, hdeg_SA⟩ := unarySA_to_realSA π_uSA
    have hdeg_SAd : π_SA.HasDegree d :=
      ⟨fun i hi => le_trans (hdeg_SA.1 i hi) (le_trans hdeg_uSA hw),
       le_trans hdeg_SA.2 (le_trans hdeg_uSA hw)⟩
    obtain ⟨π_small, hdeg_sm, _, _, hsize_sm⟩ := theorem_sa_coeff_ub π_SA hdeg_SAd
    have : NeZero π_small.size := ⟨by simp only [UnarySARefutation.size_eq_add]; omega⟩
    obtain ⟨F₂, hF₂⟩ := lemma_unary_sa_to_ppads hφ π_small
    have hF₂_d : F₂.HasDepth (d + 1) :=
      ⟨fun v => le_trans (hF₂.1 v) (by omega),
       fun v => le_trans (hF₂.2.1 v) (by omega),
       fun v => le_trans (hF₂.2.2 v) (by omega)⟩
    have : NeZero (max s₁ π_small.size ^ 3) :=
      ⟨by have : 0 < π_small.size := Nat.pos_of_ne_zero (NeZero.ne _); positivity⟩
    obtain ⟨F_sopl, hF_sopl⟩ := theorem_collapse_sod_sol F₁ F₂ hF₁ hF₂_d
    have hF_sopl' : F_sopl.HasDepth (6 * (d + 1)) := by simpa using hF_sopl
    obtain ⟨π', href', hw', hsize'⟩ := theorem_sopl_to_revres hφ F_sopl hF_sopl'
    have hs_le : max s₁ π_small.size ≤ Ssa := by
      apply max_le
      · have h1 : (2 * n + 1) ^ d ≤ Ksa := by
          have : (2 * n + 1) ^ d ≤ (2 * n + 1) ^ (2 * d) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          dsimp only [Ksa]; omega
        have hM1 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
        have hB1 : 1 ≤ Bsa := Nat.mul_pos (Nat.factorial_pos _) (Nat.one_le_pow _ _ (by omega))
        have hprod : Ksa + 1 ≤ (Ksa + 1) * M ^ 2 * Bsa := by
          calc Ksa + 1 = (Ksa + 1) * 1 * 1 := by ring
            _ ≤ (Ksa + 1) * M ^ 2 * Bsa :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hM1) hB1
        have hcard_eq : Fintype.card V = n := rfl
        rw [hcard_eq] at hs₁_le
        dsimp only [Ssa]; omega
      · exact hsize_sm
    refine ⟨π', href', by omega, le_trans hsize' ?_⟩
    have hpow3 : (max s₁ π_small.size) ^ 3 ≤ Ssa ^ 3 := Nat.pow_le_pow_left hs_le 3
    have hpow8 : ((max s₁ π_small.size) ^ 3 + 1) ^ 8 ≤ (Ssa ^ 3 + 1) ^ 8 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hpow3 1) 8
    have h10 : 10 * (6 * (d + 1)) = 60 * (d + 1) := by ring
    rw [h10]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow8))
  · -- Part 2: `RevResT`
    intro π hrefT hw
    have href : π.IsRefutation φ :=
      ⟨hrefT.1, by rcases hrefT.2 with ⟨r, hr, _⟩; rw [hr]; exact Multiset.mem_cons_self _ _⟩
    obtain ⟨s₁, hs₁nz, F₁, hs₁_le, hF₁⟩ := revres_width_to_sod_ptrFormulation hφ π href hw
    obtain ⟨π_uNS, hdeg_uNS, _⟩ := unaryNS_of_revResT hnd π hrefT
    obtain ⟨π_small, hdeg_sm, _, hsize_sm⟩ := theorem_ns_coeff_ub π_uNS
    have hd_le : π_uNS.degree ≤ d := le_trans hdeg_uNS hw
    have : NeZero π_small.size := ⟨by simp only [UnaryNSRefutation.size_eq_add_sum]; omega⟩
    obtain ⟨F₂, hF₂⟩ := lemma_unary_ns_to_ppad hφ π_small
    have hF₁' : F₁.HasDepth (2 * d + 1) :=
      ⟨fun u => le_trans (hF₁.1 u) (by omega), fun u => le_trans (hF₁.2 u) (by omega)⟩
    have hF₂' : F₂.HasDepth (2 * d + 1) :=
      ⟨fun v => le_trans (hF₂.1 v) (by omega),
       fun v => le_trans (hF₂.2.1 v) (by omega),
       fun v => le_trans (hF₂.2.2 v) (by omega)⟩
    obtain ⟨F_eopl, hF_eopl⟩ := theorem_collapse_sod_eol F₁ F₂ hF₁' hF₂'
    have hF_eopl' : F_eopl.HasDepth (28 * (2 * d + 1)) := by simpa using hF_eopl
    obtain ⟨π', hrefT', hw', hsize'⟩ := theorem_eopl_to_revrest hφ F_eopl hF_eopl'
    have hK_le : (2 * n + 1) ^ (2 * π_uNS.degree) ≤ Kns :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hM_le : (n + 1) ^ π_uNS.degree ≤ M := Nat.pow_le_pow_right (by omega) hd_le
    have hB_le : ((2 * n + 1) ^ (2 * π_uNS.degree) + 1) * ((n + 1) ^ π_uNS.degree)! ≤ Bns :=
      Nat.mul_le_mul (Nat.add_le_add_right hK_le 1) (Nat.factorial_le hM_le)
    have hsize_le_Sns : π_small.size ≤ Sns := by
      have hM2 : ((n + 1) ^ π_uNS.degree) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hM_le 2
      have hprod := Nat.mul_le_mul (Nat.mul_le_mul hK_le hM2) hB_le
      have hcard_eq : Fintype.card V = n := rfl
      rw [hcard_eq] at hsize_sm
      dsimp only [Sns]; omega
    have hs₁_le_Sns : s₁ ≤ Sns := by
      have h1 : (2 * n + 1) ^ d ≤ Kns := Nat.pow_le_pow_right (by omega) (by omega)
      have hM1 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
      have hB1 : 1 ≤ Bns := Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
      have hprod : Kns ≤ Kns * M ^ 2 * Bns := by
        calc Kns = Kns * 1 * 1 := by ring
          _ ≤ Kns * M ^ 2 * Bns := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM1) hB1
      have hcard_eq : Fintype.card V = n := rfl
      rw [hcard_eq] at hs₁_le
      dsimp only [Sns]; omega
    have hs_le : max s₁ π_small.size ≤ Sns := max_le hs₁_le_Sns hsize_le_Sns
    have hL_le : 1 + π_small.size * (max s₁ π_small.size) ^ 3 *
        ((max s₁ π_small.size) ^ 3 + 2) ≤ Lns := by
      have h3 : (max s₁ π_small.size) ^ 3 ≤ Sns ^ 3 := Nat.pow_le_pow_left hs_le 3
      exact Nat.add_le_add_left
        (Nat.mul_le_mul (Nat.mul_le_mul hsize_le_Sns h3) (Nat.add_le_add_right h3 2)) 1
    refine ⟨π', hrefT', by omega, le_trans hsize' ?_⟩
    have hpow8 : (1 + π_small.size * (max s₁ π_small.size) ^ 3 *
        ((max s₁ π_small.size) ^ 3 + 2) + 1) ^ 8 ≤ (Lns + 1) ^ 8 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hL_le 1) 8
    have h10 : 10 * (28 * (2 * d + 1)) = 280 * (2 * d + 1) := by ring
    rw [h10]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow8))

end

end Papers.arxiv_2205_02168
