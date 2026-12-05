module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Kush, Shubhangi Saraf, "Improved
   Low-Depth Set-Multilinear Circuit Lower Bounds", lipics-ccc-2022-38, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2022.38. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.lipics_ccc_2022_38.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Decomposition of Set-Multilinear Formulas

This module proves the structural results on set-multilinear formulas needed for Kush and Saraf
(LIPIcs CCC 2022): syntactic set-multilinearity `IsSyntacticSM` and pruning from semantic to
syntactic set-multilinearity, sum-of-products decomposition (`SMProdTerm` and
`exists_smProdTerm_decomp`), Lemma 13 (the Raz / Shpilka–Yehudayoff Product Lemma), and formula
variable restriction (`restrictFormula_evalComm`).
-/

public section

namespace Papers.lipics_ccc_2022_38

open PaperLib
open scoped BigOperators

section ListHelpers

private theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

private theorem list_sum_le_sum {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem list_foldr_max_le_foldr_max {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).foldr max 0 ≤ (l.map g).foldr max 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    exact max_le_max (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem disjoint_foldr_union {α : Type*} [DecidableEq α] {T : Finset α}
    {ts : List (Finset α)} (h : ∀ U ∈ ts, Disjoint T U) :
    Disjoint T (ts.foldr (· ∪ ·) ∅) := by
  induction ts with
  | nil => simp
  | cons U rest ih =>
    exact Finset.disjoint_union_right.mpr
      ⟨h U List.mem_cons_self, ih fun V hV => h V (List.mem_cons_of_mem _ hV)⟩

private theorem mem_foldr_union_iff {α : Type*} [DecidableEq α] {ts : List (Finset α)} {x : α} :
    x ∈ ts.foldr (· ∪ ·) ∅ ↔ ∃ T ∈ ts, x ∈ T := by
  induction ts with
  | nil => simp
  | cons U rest ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    exact ⟨fun h => h.elim (fun hU => ⟨U, Or.inl rfl, hU⟩) (fun ⟨T, hT, hx⟩ => ⟨T, Or.inr hT, hx⟩),
      fun ⟨T, hT, hx⟩ => hT.elim (fun h => h ▸ Or.inl hx) (fun h => Or.inr ⟨T, h, hx⟩)⟩

private theorem mvPoly_X_ne_zero {F ι : Type*} [CommSemiring F] [Nontrivial F] (x : ι) :
    (MvPolynomial.X x : MvPolynomial ι F) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : MvPolynomial ι F => p.coeff (Finsupp.single x 1)) h
  simp at hc

private theorem isSetMultilinear_list_sum {F : Type*} [CommSemiring F] {n d : ℕ}
    {S : Finset (Fin d)} (ps : List (MvPolynomial (Fin n × Fin d) F))
    (h : ∀ P ∈ ps, IsSetMultilinear S P) : IsSetMultilinear S ps.sum := by
  induction ps with
  | nil => exact isSetMultilinear_zero S
  | cons P rest ih =>
    exact isSetMultilinear_add (h P List.mem_cons_self)
      (ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

private theorem isSetMultilinear_list_prod {F : Type*} [CommSemiring F] {n d : ℕ}
    (cs : List (F × AlgFormula F (Fin n × Fin d))) (parts : List (Finset (Fin d)))
    (hlen : parts.length = cs.length) (hdisj : parts.Pairwise Disjoint)
    (hfac : ∀ k (hk : k < cs.length),
      IsSetMultilinear (parts[k]'(hlen ▸ hk)) (cs[k]'hk).2.evalComm) :
    IsSetMultilinear (parts.foldr (· ∪ ·) ∅)
      (cs.map fun cg => cg.1 • cg.2.evalComm).prod := by
  induction cs generalizing parts with
  | nil => cases parts with | nil => exact isSetMultilinear_one | cons _ _ => simp at hlen
  | cons cg rest ih =>
    cases parts with
    | nil => simp at hlen
    | cons T ts =>
      rw [List.pairwise_cons] at hdisj
      exact isSetMultilinear_mul (disjoint_foldr_union hdisj.1)
        (isSetMultilinear_smul cg.1 (hfac 0 (Nat.zero_lt_succ _)))
        (ih ts (Nat.succ.inj hlen) hdisj.2 fun k hk => hfac (k + 1) (Nat.succ_lt_succ hk))

private theorem exists_mem_ne_zero_of_list_sum_ne_zero {M : Type*} [AddCommMonoid M]
    {l : List M} (h : l.sum ≠ 0) : ∃ x ∈ l, x ≠ 0 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : a = 0
    · rcases ih (by simpa [ha] using h) with ⟨x, hx, hx0⟩
      exact ⟨x, List.mem_cons_of_mem _ hx, hx0⟩
    · exact ⟨a, List.mem_cons_self, ha⟩

private theorem list_prod_eq_zero_of_mem_zero {R : Type*} [CommSemiring R]
    {l : List R} (h : (0 : R) ∈ l) : l.prod = 0 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · simp
    · simp [ih ht]

private theorem le_list_sum_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Nat.le_add_right _ _
    · exact le_trans (ih ht) (Nat.le_add_left _ _)

end ListHelpers

section SyntacticSM

/-- Syntactic set-multilinearity of an algebraic formula with respect to variable sets `S`. -/
inductive IsSyntacticSM {F : Type*} {n d : ℕ} :
    Finset (Fin d) → AlgFormula F (Fin n × Fin d) → Prop
  | constOne : IsSyntacticSM ∅ .constOne
  | var (i : Fin n) (j : Fin d) : IsSyntacticSM {j} (.var (i, j))
  | sum (S : Finset (Fin d)) (cs : List (F × AlgFormula F (Fin n × Fin d)))
      (h : ∀ cg ∈ cs, IsSyntacticSM S cg.2) :
      IsSyntacticSM S (.sum cs)
  | prod (S : Finset (Fin d)) (cs : List (F × AlgFormula F (Fin n × Fin d)))
      (parts : List (Finset (Fin d)))
      (hlen : parts.length = cs.length)
      (hdisj : parts.Pairwise Disjoint)
      (hunion : parts.foldr (· ∪ ·) ∅ = S)
      (hfac : ∀ k (hk : k < cs.length),
        IsSyntacticSM (parts[k]'(hlen ▸ hk)) (cs[k]'hk).2) :
      IsSyntacticSM S (.prod cs)

theorem IsSyntacticSM.evalComm_isSetMultilinear {F : Type*} [CommSemiring F] {n d : ℕ}
    {S : Finset (Fin d)} {Φ : AlgFormula F (Fin n × Fin d)} (h : IsSyntacticSM S Φ) :
    IsSetMultilinear S Φ.evalComm := by
  induction h with
  | constOne => rw [AlgFormula.evalComm_constOne]; exact isSetMultilinear_one
  | var i j => rw [AlgFormula.evalComm_var]; exact isSetMultilinear_X i j
  | sum S cs _ ih =>
    rw [AlgFormula.evalComm_sum]
    refine isSetMultilinear_list_sum _ fun P hP => ?_
    rcases List.mem_map.mp hP with ⟨cg, hcg, rfl⟩
    exact isSetMultilinear_smul cg.1 (ih cg hcg)
  | prod S cs parts hlen hdisj hunion _ ih =>
    rw [AlgFormula.evalComm_prod, ← hunion]
    exact isSetMultilinear_list_prod cs parts hlen hdisj ih

theorem IsSyntacticSM.isSetMultilinearFormulaOn {F : Type*} [CommSemiring F] {n d : ℕ}
    {S : Finset (Fin d)} {Φ : AlgFormula F (Fin n × Fin d)} (h : IsSyntacticSM S Φ) :
    IsSetMultilinearFormulaOn S Φ := by
  refine ⟨?_, h.evalComm_isSetMultilinear⟩
  rw [← AlgFormula.forallGates_iff_forall_subformula]
  induction h with
  | constOne =>
    rw [AlgFormula.forallGates_constOne, AlgFormula.evalComm_constOne]
    exact ⟨∅, isSetMultilinear_one⟩
  | var i j =>
    rw [AlgFormula.forallGates_var, AlgFormula.evalComm_var]
    exact ⟨{j}, isSetMultilinear_X i j⟩
  | sum S cs hcs ih =>
    rw [AlgFormula.forallGates_sum_iff]
    exact ⟨⟨S, (IsSyntacticSM.sum S cs hcs).evalComm_isSetMultilinear⟩, ih⟩
  | prod S cs parts hlen hdisj hunion hfac ih =>
    rw [AlgFormula.forallGates_prod_iff]
    refine ⟨⟨S, (IsSyntacticSM.prod S cs parts hlen hdisj hunion hfac).evalComm_isSetMultilinear⟩,
      fun cg hcg => ?_⟩
    rcases List.mem_iff_getElem.mp hcg with ⟨k, hk, rfl⟩
    exact ih k hk

theorem IsSyntacticSM.card_le_one_of_prodDepth_zero {F : Type*} [CommSemiring F] {n d : ℕ}
    {S : Finset (Fin d)} {Φ : AlgFormula F (Fin n × Fin d)} (h : IsSyntacticSM S Φ)
    (hd0 : Φ.prodDepth = 0) (hne : Φ.evalComm ≠ 0) : S.card ≤ 1 := by
  induction h with
  | constOne => simp
  | var _ _ => simp
  | sum S cs _ ih =>
    rw [AlgFormula.evalComm_sum] at hne
    rw [AlgFormula.prodDepth_sum] at hd0
    rcases exists_mem_ne_zero_of_list_sum_ne_zero hne with ⟨P, hP, hP0⟩
    rcases List.mem_map.mp hP with ⟨cg, hcg, rfl⟩
    have hcg0 : cg.2.evalComm ≠ 0 := fun hz => hP0 (by simp [hz])
    have hle : cg.2.prodDepth ≤ (cs.map fun cg => cg.2.prodDepth).foldr max 0 :=
      le_foldr_max (List.mem_map.mpr ⟨cg, hcg, rfl⟩)
    exact ih cg hcg (by omega) hcg0
  | prod _ _ _ _ _ _ _ _ => rw [AlgFormula.prodDepth_prod] at hd0; omega

theorem IsSyntacticSM.evalComm_eq_C_of_empty {F : Type*} [CommSemiring F] {n d : ℕ}
    {P : MvPolynomial (Fin n × Fin d) F} (hP : IsSetMultilinear (∅ : Finset (Fin d)) P) :
    P = MvPolynomial.C (P.coeff 0) := by
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · subst hm; rfl
  · by_contra hc
    have hms : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hc
    have hex : ∃ p : Fin n × Fin d, m p ≠ 0 := by
      by_contra hall; push Not at hall; exact Ne.symm hm (Finsupp.ext hall)
    rcases hex with ⟨⟨i, j⟩, hij⟩
    have hsum : (∑ i' : Fin n, m (i', j)) = 0 := by simpa using hP m hms j
    exact hij (Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i))

private theorem IsSyntacticSM.one_le_size_of_nonempty {F : Type*} [CommSemiring F] {n d : ℕ}
    {S : Finset (Fin d)} {Φ : AlgFormula F (Fin n × Fin d)} (h : IsSyntacticSM S Φ)
    (hS : S.Nonempty) (hne : Φ.evalComm ≠ 0) : 1 ≤ Φ.size := by
  induction h with
  | constOne => simp at hS
  | var _ _ => rw [AlgFormula.size_var]
  | sum S cs _ ih =>
    rw [AlgFormula.evalComm_sum] at hne; rw [AlgFormula.size_sum]
    rcases exists_mem_ne_zero_of_list_sum_ne_zero hne with ⟨P, hP, hP0⟩
    rcases List.mem_map.mp hP with ⟨cg, hcg, rfl⟩
    exact le_trans (ih cg hcg hS fun hz => hP0 (by simp [hz]))
      (le_list_sum_of_mem (List.mem_map.mpr ⟨cg, hcg, rfl⟩))
  | prod S cs parts hlen _ hunion _ ih =>
    rw [AlgFormula.evalComm_prod] at hne; rw [AlgFormula.size_prod]
    rcases hS with ⟨j, hj⟩
    rw [← hunion, mem_foldr_union_iff] at hj
    rcases hj with ⟨T, hT, hjT⟩
    rcases List.mem_iff_getElem.mp hT with ⟨k, hk_p, rfl⟩
    have hk : k < cs.length := hlen ▸ hk_p
    have hcg0 : (cs[k]'hk).2.evalComm ≠ 0 := fun hz =>
      hne (list_prod_eq_zero_of_mem_zero (List.mem_map.mpr ⟨cs[k]'hk, List.getElem_mem hk,
        by simp [hz]⟩))
    exact le_trans (ih k hk ⟨j, hjT⟩ hcg0)
      (le_list_sum_of_mem (List.mem_map.mpr ⟨cs[k]'hk, List.getElem_mem hk, rfl⟩))

end SyntacticSM

section Pruning

private theorem sum_col_of_mem_support_list_prod {F : Type*} [CommSemiring F] {n d : ℕ}
    (ps : List (Finset (Fin d) × MvPolynomial (Fin n × Fin d) F))
    (hps : ∀ tp ∈ ps, IsSetMultilinear tp.1 tp.2)
    {m : (Fin n × Fin d) →₀ ℕ} (hm : m ∈ (ps.map Prod.snd).prod.support) (j : Fin d) :
    (∑ i : Fin n, m (i, j)) = (ps.map fun tp => if j ∈ tp.1 then 1 else 0).sum := by
  induction ps generalizing m with
  | nil => simpa using isSetMultilinear_one (F := F) (n := n) (d := d) m hm j
  | cons tp rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons] at hm ⊢
    rcases Finset.mem_add.mp (MvPolynomial.support_mul tp.2 _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    rw [hps tp List.mem_cons_self m₁ hm₁ j,
      ih (fun x hx => hps x (List.mem_cons_of_mem _ hx)) hm₂]

private theorem pairwise_disjoint_of_indicator_sum_le_one {d : ℕ}
    (parts : List (Finset (Fin d)))
    (h : ∀ j : Fin d, (parts.map fun T => if j ∈ T then 1 else 0).sum ≤ 1) :
    parts.Pairwise Disjoint := by
  induction parts with
  | nil => exact List.Pairwise.nil
  | cons T rest ih =>
    rw [List.pairwise_cons]
    refine ⟨fun U hU => Finset.disjoint_left.mpr fun j hjT hjU => ?_, ih fun j => ?_⟩
    · have hj := h j
      simp only [List.map_cons, List.sum_cons, hjT, ↓reduceIte] at hj
      have h1 : 1 ≤ (rest.map fun V => if j ∈ V then 1 else 0).sum :=
        le_list_sum_of_mem (List.mem_map.mpr ⟨U, hU, by simp [hjU]⟩)
      omega
    · have hj := h j; simp only [List.map_cons, List.sum_cons] at hj; omega

private theorem exists_mem_iff_one_le_indicator_sum {d : ℕ}
    (parts : List (Finset (Fin d))) (j : Fin d) :
    (∃ T ∈ parts, j ∈ T) ↔ 1 ≤ (parts.map fun T => if j ∈ T then 1 else 0).sum := by
  induction parts with
  | nil => simp
  | cons T rest ih =>
    simp only [List.mem_cons, List.map_cons, List.sum_cons]
    by_cases hjT : j ∈ T
    · simp only [hjT, ↓reduceIte]
      exact ⟨fun _ => by omega, fun _ => ⟨T, Or.inl rfl, hjT⟩⟩
    · simp only [hjT, ↓reduceIte, zero_add, ← ih]
      exact ⟨fun ⟨U, hU, hjU⟩ => hU.elim (fun h => absurd (h ▸ hjU) hjT) (fun h => ⟨U, h, hjU⟩),
        fun ⟨U, hU, hjU⟩ => ⟨U, Or.inr hU, hjU⟩⟩

private theorem pairwise_disjoint_and_union_of_indicator_sum {d : ℕ}
    (parts : List (Finset (Fin d))) (S : Finset (Fin d))
    (h : ∀ j : Fin d, (parts.map fun T => if j ∈ T then 1 else 0).sum = if j ∈ S then 1 else 0) :
    parts.Pairwise Disjoint ∧ parts.foldr (· ∪ ·) ∅ = S := by
  refine ⟨pairwise_disjoint_of_indicator_sum_le_one parts fun j => by rw [h j]; split_ifs <;> omega,
    ?_⟩
  ext j; rw [mem_foldr_union_iff, exists_mem_iff_one_le_indicator_sum, h j]
  split_ifs with hj <;> simp [hj]

private theorem prune_sum_list {F : Type*} [CommSemiring F] {n d : ℕ} (S : Finset (Fin d))
    (cs : List (F × AlgFormula F (Fin n × Fin d)))
    (hsub : ∀ cg ∈ cs, ∃ T : Finset (Fin d), IsSetMultilinearFormulaOn T cg.2)
    (ih : ∀ cg ∈ cs, ∀ T : Finset (Fin d), IsSetMultilinearFormulaOn T cg.2 →
      ∃ g' : AlgFormula F (Fin n × Fin d),
        IsSyntacticSM T g' ∧ g'.evalComm = cg.2.evalComm ∧
          g'.size ≤ cg.2.size ∧ g'.prodDepth ≤ cg.2.prodDepth) :
    ∃ cs' : List (F × AlgFormula F (Fin n × Fin d)),
      (∀ cg ∈ cs', IsSyntacticSM S cg.2) ∧
      (cs'.map fun cg => cg.1 • cg.2.evalComm).sum =
        smProject S (cs.map fun cg => cg.1 • cg.2.evalComm).sum ∧
      (cs'.map fun cg => cg.2.size).sum ≤ (cs.map fun cg => cg.2.size).sum ∧
      (cs'.map fun cg => cg.2.prodDepth).foldr max 0 ≤
        (cs.map fun cg => cg.2.prodDepth).foldr max 0 := by
  induction cs with
  | nil => exact ⟨[], by simp, (smProject_eq_self (isSetMultilinear_zero S)).symm, by simp, by simp⟩
  | cons cg rest ih_l =>
    rcases ih_l (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      (fun x hx => ih x (List.mem_cons_of_mem _ hx)) with ⟨rest', hrs, hre, hrsz, hrd⟩
    rcases hsub cg List.mem_cons_self with ⟨T, hT⟩
    by_cases hTS : T = S
    · subst hTS
      rcases ih cg List.mem_cons_self T hT with ⟨g', hgs, hge, hgsz, hgd⟩
      refine ⟨(cg.1, g') :: rest', fun x hx => (List.mem_cons.mp hx).elim (· ▸ hgs) (hrs x),
        ?_, Nat.add_le_add hgsz hrsz, max_le_max hgd hrd⟩
      simp only [List.map_cons, List.sum_cons]
      rw [smProject_add, smProject_smul, smProject_eq_self hT.2, hge, hre]
    · refine ⟨rest', hrs, ?_, le_trans hrsz (Nat.le_add_left _ _),
        le_trans hrd (le_max_right _ _)⟩
      simp only [List.map_cons, List.sum_cons]
      rw [smProject_add, smProject_smul, smProject_eq_zero_of_ne (Ne.symm hTS) hT.2,
        smul_zero, zero_add, hre]

/-- Any semantically set-multilinear formula can be pruned to a syntactically set-multilinear
formula computing the same polynomial with no increase in leaf count `size` or `prodDepth`. -/
theorem exists_syntacticSM_of_isSetMultilinearFormulaOn {F : Type*} [Field F] {n d : ℕ}
    {S : Finset (Fin d)} {Φ : AlgFormula F (Fin n × Fin d)}
    (hΦ : IsSetMultilinearFormulaOn S Φ) :
    ∃ Ψ : AlgFormula F (Fin n × Fin d),
      IsSyntacticSM S Ψ ∧ Ψ.evalComm = Φ.evalComm ∧
        Ψ.size ≤ Φ.size ∧ Ψ.prodDepth ≤ Φ.prodDepth := by
  induction Φ using AlgFormula.ind generalizing S with
  | constOne =>
    have h2 := hΦ.2; rw [AlgFormula.evalComm_constOne] at h2
    have hS : S = ∅ := eq_of_isSetMultilinear_ne_zero one_ne_zero h2 isSetMultilinear_one
    subst hS; exact ⟨.constOne, .constOne, rfl, le_rfl, le_rfl⟩
  | var p =>
    rcases p with ⟨i, j⟩
    have h2 := hΦ.2; rw [AlgFormula.evalComm_var] at h2
    have hS : S = {j} :=
      eq_of_isSetMultilinear_ne_zero (mvPoly_X_ne_zero (i, j)) h2 (isSetMultilinear_X i j)
    subst hS; exact ⟨.var (i, j), .var i j, rfl, le_rfl, le_rfl⟩
  | sum cs ih =>
    have hfg := (AlgFormula.forallGates_sum_iff _ cs).mp
      ((AlgFormula.forallGates_iff_forall_subformula _ _).mpr hΦ.1)
    have hsub : ∀ cg ∈ cs, ∃ T : Finset (Fin d), IsSetMultilinearFormulaOn T cg.2 :=
      fun cg hcg => by
      have hs := (AlgFormula.forallGates_iff_forall_subformula _ _).mp (hfg.2 cg hcg)
      rcases hs cg.2 (.refl cg.2) with ⟨T, hT⟩; exact ⟨T, hs, hT⟩
    rcases prune_sum_list S cs hsub (fun cg hcg _ hT => ih cg hcg hT) with
      ⟨cs', hcs_s, hcs_e, hcs_sz, hcs_d⟩
    refine ⟨.sum cs', .sum S cs' hcs_s, ?_, by simpa [AlgFormula.size_sum] using hcs_sz,
      by simpa [AlgFormula.prodDepth_sum] using hcs_d⟩
    rw [AlgFormula.evalComm_sum, hcs_e, ← AlgFormula.evalComm_sum, smProject_eq_self hΦ.2]
  | prod cs ih =>
    by_cases h0 : (AlgFormula.prod cs).evalComm = 0
    · exact ⟨.sum [], .sum S [] (by simp), by simp [AlgFormula.evalComm_sum, h0],
        by simp [AlgFormula.size_sum], by simp [AlgFormula.prodDepth_sum]⟩
    · have hfg := (AlgFormula.forallGates_prod_iff _ cs).mp
        ((AlgFormula.forallGates_iff_forall_subformula _ _).mpr hΦ.1)
      have hchoose : ∀ x : { cg : F × AlgFormula F (Fin n × Fin d) // cg ∈ cs },
          ∃ T : Finset (Fin d), ∃ g' : AlgFormula F (Fin n × Fin d),
            IsSyntacticSM T g' ∧ g'.evalComm = x.1.2.evalComm ∧
              g'.size ≤ x.1.2.size ∧ g'.prodDepth ≤ x.1.2.prodDepth := fun x => by
        have hs := (AlgFormula.forallGates_iff_forall_subformula _ _).mp (hfg.2 x.1 x.2)
        rcases hs x.1.2 (.refl x.1.2) with ⟨T, hT⟩
        rcases ih x.1 x.2 ⟨hs, hT⟩ with ⟨g', hg'⟩; exact ⟨T, g', hg'⟩
      choose T_of g'_of hg'_syn hg'_eval hg'_size hg'_depth using hchoose
      let parts := cs.attach.map T_of
      let cs' := cs.attach.map fun x => (x.1.1, g'_of x)
      have hlen : parts.length = cs'.length := by simp [parts, cs']
      have heval_eq :
          (cs'.map fun cg => cg.1 • cg.2.evalComm).prod =
            (cs.map fun cg => cg.1 • cg.2.evalComm).prod := by
        rw [← List.attach_map_val (l := cs) (f := fun cg => cg.1 • cg.2.evalComm)]
        congr 1; simp only [cs', List.map_map]
        exact List.map_congr_left fun x _ => by simp [hg'_eval x]
      rcases (Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp h0)) with ⟨m,
        hm⟩
      let ps : List (Finset (Fin d) × MvPolynomial (Fin n × Fin d) F) :=
        cs.attach.map fun x => (T_of x, x.1.1 • (g'_of x).evalComm)
      have hps_prod : (ps.map Prod.snd).prod = (AlgFormula.prod cs).evalComm := by
        rw [AlgFormula.evalComm_prod, ← heval_eq]; simp only [ps, cs', List.map_map]; rfl
      have hps_sm : ∀ tp ∈ ps, IsSetMultilinear tp.1 tp.2 := fun tp htp => by
        rcases List.mem_map.mp htp with ⟨x, _, rfl⟩
        exact isSetMultilinear_smul x.1.1 (hg'_syn x).evalComm_isSetMultilinear
      have hind : ∀ j : Fin d,
          (parts.map fun T => if j ∈ T then 1 else 0).sum = if j ∈ S then 1 else 0 := fun j => by
        have hcol := sum_col_of_mem_support_list_prod ps hps_sm (hps_prod.symm ▸ hm) j
        have hmap : (ps.map fun tp => if j ∈ tp.1 then 1 else 0) =
            (parts.map fun T => if j ∈ T then 1 else 0) := by
          simp only [ps, parts, List.map_map]; rfl
        rw [← hmap, ← hcol, hΦ.2 m hm j]
      rcases pairwise_disjoint_and_union_of_indicator_sum parts S hind with ⟨hdisj, hunion⟩
      refine ⟨.prod cs', .prod S cs' parts hlen hdisj hunion fun k hk => ?_,
        by rw [AlgFormula.evalComm_prod, AlgFormula.evalComm_prod, heval_eq], ?_, ?_⟩
      · simp only [parts, cs', List.getElem_map]; exact hg'_syn _
      · rw [AlgFormula.size_prod, AlgFormula.size_prod,
          ← List.attach_map_val (l := cs) (f := fun cg => cg.2.size)]
        simp only [cs', List.map_map]
        exact list_sum_le_sum cs.attach _ _ fun x _ => hg'_size x
      · rw [AlgFormula.prodDepth_prod, AlgFormula.prodDepth_prod,
          ← List.attach_map_val (l := cs) (f := fun cg => cg.2.prodDepth)]
        simp only [cs', List.map_map]
        exact Nat.add_le_add_left
          (list_foldr_max_le_foldr_max cs.attach _ _ fun x _ => hg'_depth x) 1

end Pruning

section SumOfProducts

/-- Structure representing a single non-trivial product term in a sum-of-products decomposition
of a syntactically set-multilinear formula of product-depth `≤ Δ` (`Δ ≥ 1`). -/
structure SMProdTerm (F : Type*) [CommSemiring F] (n d : ℕ) (S : Finset (Fin d)) (Δ : ℕ) where
  /-- Overall scalar coefficient of the product term. -/
  coeff : F
  /-- Factors `(T, g)` with nonempty disjoint variable sets `T` covering `S`. -/
  factors : List (Finset (Fin d) × AlgFormula F (Fin n × Fin d))
  /-- Pairwise disjointness of factor variable sets. -/
  disj : (factors.map Prod.fst).Pairwise Disjoint
  /-- The factor variable sets cover `S`. -/
  cover : (factors.map Prod.fst).foldr (· ∪ ·) ∅ = S
  /-- Every factor has nonempty variable set. -/
  nonempty : ∀ tf ∈ factors, tf.1.Nonempty
  /-- Every factor is syntactically set-multilinear on its set `T`. -/
  syntactic : ∀ tf ∈ factors, IsSyntacticSM tf.1 tf.2
  /-- Every factor evaluates to a nonzero polynomial. -/
  eval_ne_zero : ∀ tf ∈ factors, tf.2.evalComm ≠ 0
  /-- Every factor has product-depth at most `Δ - 1`. -/
  prodDepth_le : ∀ tf ∈ factors, tf.2.prodDepth ≤ Δ - 1
  /-- Every factor has size at least `1`. -/
  one_le_size : ∀ tf ∈ factors, 1 ≤ tf.2.size

/-- Polynomial evaluated by a product term. -/
@[expose] noncomputable def SMProdTerm.eval {F : Type*} [CommSemiring F] {n d : ℕ}
    {S : Finset (Fin d)} {Δ : ℕ} (t : SMProdTerm F n d S Δ) :
    MvPolynomial (Fin n × Fin d) F :=
  t.coeff • (t.factors.map fun tf => tf.2.evalComm).prod

/-- Total leaf count of a product term. -/
@[expose] def SMProdTerm.size {F : Type*} [CommSemiring F] {n d : ℕ} {S : Finset (Fin d)}
    {Δ : ℕ} (t : SMProdTerm F n d S Δ) : ℕ :=
  (t.factors.map fun tf => tf.2.size).sum

theorem SMProdTerm.one_le_size_of_nonempty {F : Type*} [CommSemiring F] {n d : ℕ}
    {S : Finset (Fin d)} {Δ : ℕ} (hS : S.Nonempty) (t : SMProdTerm F n d S Δ) :
    1 ≤ t.size := by
  cases hfac : t.factors with
  | nil =>
    have hcov := t.cover
    rw [hfac] at hcov
    simp only [List.map_nil, List.foldr_nil] at hcov
    rw [← hcov] at hS; simp at hS
  | cons tf rest =>
    unfold SMProdTerm.size; rw [hfac]
    have h1 := t.one_le_size tf (hfac ▸ List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons]; omega

private def SMProdTerm.smul {F : Type*} [CommSemiring F] {n d : ℕ} {S : Finset (Fin d)} {Δ : ℕ}
    (c : F) (t : SMProdTerm F n d S Δ) : SMProdTerm F n d S Δ :=
  { t with coeff := c * t.coeff }

private theorem absorb_empty_factors {F : Type*} [CommSemiring F] {n d Δ : ℕ}
    (cs : List (F × AlgFormula F (Fin n × Fin d))) (parts : List (Finset (Fin d)))
    (hlen : parts.length = cs.length) (hdisj : parts.Pairwise Disjoint)
    (hfac : ∀ k (hk : k < cs.length), IsSyntacticSM (parts[k]'(hlen ▸ hk)) (cs[k]'hk).2)
    (hne : ∀ cg ∈ cs, cg.2.evalComm ≠ 0) (hdep : ∀ cg ∈ cs, cg.2.prodDepth ≤ Δ - 1) :
    ∃ (c₀ : F) (facs : List (Finset (Fin d) × AlgFormula F (Fin n × Fin d))),
      (facs.map Prod.fst).Pairwise Disjoint ∧ (∀ U ∈ facs.map Prod.fst, U ∈ parts) ∧
      (facs.map Prod.fst).foldr (· ∪ ·) ∅ = parts.foldr (· ∪ ·) ∅ ∧
      (∀ tf ∈ facs, tf.1.Nonempty) ∧ (∀ tf ∈ facs, IsSyntacticSM tf.1 tf.2) ∧
      (∀ tf ∈ facs, tf.2.evalComm ≠ 0) ∧ (∀ tf ∈ facs, tf.2.prodDepth ≤ Δ - 1) ∧
      (∀ tf ∈ facs, 1 ≤ tf.2.size) ∧
      c₀ • (facs.map fun tf => tf.2.evalComm).prod =
        (cs.map fun cg => cg.1 • cg.2.evalComm).prod ∧
      (facs.map fun tf => tf.2.size).sum ≤ (cs.map fun cg => cg.2.size).sum := by
  induction cs generalizing parts with
  | nil =>
    cases parts with
    | nil => exact ⟨1, [], .nil, by simp, rfl, by simp, by simp, by simp, by simp, by simp,
        by simp, by simp⟩
    | cons _ _ => simp at hlen
  | cons cg rest ih =>
    cases parts with
    | nil => simp at hlen
    | cons T ts =>
      rw [List.pairwise_cons] at hdisj
      rcases ih ts (Nat.succ.inj hlen) hdisj.2
        (fun k hk => hfac (k + 1) (Nat.succ_lt_succ hk))
        (fun x hx => hne x (List.mem_cons_of_mem _ hx))
        (fun x hx => hdep x (List.mem_cons_of_mem _ hx)) with
        ⟨c₀, facs, hfd, hfsub, hfcov, hfne, hfsyn, hfev, hfdep, hfsz, hprod, hsz_le⟩
      have hsyn0 : IsSyntacticSM T cg.2 := hfac 0 (Nat.zero_lt_succ _)
      have hne0 : cg.2.evalComm ≠ 0 := hne cg List.mem_cons_self
      have hdep0 : cg.2.prodDepth ≤ Δ - 1 := hdep cg List.mem_cons_self
      by_cases hT : T.Nonempty
      · refine ⟨cg.1 * c₀, (T, cg.2) :: facs,
          List.pairwise_cons.mpr ⟨fun U hU => hdisj.1 U (hfsub U hU), hfd⟩,
          fun U hU => (List.mem_cons.mp hU).elim (fun h => h ▸ List.mem_cons_self)
            (fun h => List.mem_cons_of_mem _ (hfsub U h)),
          by simp [hfcov],
          fun tf htf => (List.mem_cons.mp htf).elim (· ▸ hT) (hfne tf),
          fun tf htf => (List.mem_cons.mp htf).elim (· ▸ hsyn0) (hfsyn tf),
          fun tf htf => (List.mem_cons.mp htf).elim (· ▸ hne0) (hfev tf),
          fun tf htf => (List.mem_cons.mp htf).elim (· ▸ hdep0) (hfdep tf),
          fun tf htf => (List.mem_cons.mp htf).elim
            (· ▸ hsyn0.one_le_size_of_nonempty hT hne0) (hfsz tf),
          ?_, Nat.add_le_add_left hsz_le _⟩
        simp only [List.map_cons, List.prod_cons]
        rw [← hprod, mul_smul, smul_mul_assoc, mul_smul_comm]
      · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
        subst hTe
        let a : F := cg.2.evalComm.coeff 0
        have hC : cg.2.evalComm = MvPolynomial.C a :=
          IsSyntacticSM.evalComm_eq_C_of_empty hsyn0.evalComm_isSetMultilinear
        refine ⟨cg.1 * a * c₀, facs, hfd, fun U hU => List.mem_cons_of_mem _ (hfsub U hU),
          by simp [hfcov], hfne, hfsyn, hfev, hfdep, hfsz, ?_,
          le_trans hsz_le (Nat.le_add_left _ _)⟩
        simp only [List.map_cons, List.prod_cons]
        rw [← hprod, hC, mul_smul, mul_smul, smul_mul_assoc, MvPolynomial.C_mul']

private theorem sum_smProdTerm_decomp {F : Type*} [CommSemiring F] {n d Δ : ℕ}
    {S : Finset (Fin d)} (cs : List (F × AlgFormula F (Fin n × Fin d)))
    (ih : ∀ cg ∈ cs,
      ∃ ts : List (SMProdTerm F n d S Δ),
        cg.2.evalComm = (ts.map SMProdTerm.eval).sum ∧
        (ts.map SMProdTerm.size).sum ≤ cg.2.size) :
    ∃ ts : List (SMProdTerm F n d S Δ),
      (cs.map fun cg => cg.1 • cg.2.evalComm).sum = (ts.map SMProdTerm.eval).sum ∧
      (ts.map SMProdTerm.size).sum ≤ (cs.map fun cg => cg.2.size).sum := by
  induction cs with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons cg rest ih_l =>
    rcases ih cg List.mem_cons_self with ⟨ts₁, hev₁, hsz₁⟩
    rcases ih_l (fun x hx => ih x (List.mem_cons_of_mem _ hx)) with ⟨ts₂, hev₂, hsz₂⟩
    refine ⟨ts₁.map (SMProdTerm.smul cg.1) ++ ts₂, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map]
      rw [hev₁, hev₂]; congr 1
      clear hev₁ hev₂ hsz₁ hsz₂ ts₂ ih ih_l rest
      induction ts₁ with
      | nil => simp
      | cons t r ihr =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, SMProdTerm.eval,
          SMProdTerm.smul, mul_smul, smul_add, ihr]
    · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map]
      have hsm : (ts₁.map (SMProdTerm.size ∘ SMProdTerm.smul cg.1)).sum =
          (ts₁.map SMProdTerm.size).sum := rfl
      rw [hsm]; exact Nat.add_le_add hsz₁ hsz₂

/-- Any syntactically set-multilinear formula on a nonempty set `S` of product-depth `≤ Δ`
(`Δ ≥ 1`) decomposes as a sum of `SMProdTerm`s whose total size is at most `Ψ.size`. -/
theorem exists_smProdTerm_decomp {F : Type*} [Field F] {n d Δ : ℕ} {S : Finset (Fin d)}
    (hS : S.Nonempty) (hΔ : 1 ≤ Δ) {Ψ : AlgFormula F (Fin n × Fin d)}
    (hΨ : IsSyntacticSM S Ψ) (hdepth : Ψ.prodDepth ≤ Δ) :
    ∃ ts : List (SMProdTerm F n d S Δ),
      Ψ.evalComm = (ts.map SMProdTerm.eval).sum ∧
      (ts.map SMProdTerm.size).sum ≤ Ψ.size := by
  induction hΨ with
  | constOne => simp at hS
  | var i j =>
    let t : SMProdTerm F n d {j} Δ :=
      { coeff := 1, factors := [({j}, .var (i, j))], disj := List.pairwise_singleton _ _,
        cover := by simp, nonempty := by simp,
        syntactic := by simp only [List.mem_singleton, forall_eq]; exact .var i j,
        eval_ne_zero := by
          simp only [List.mem_singleton, forall_eq, AlgFormula.evalComm_var]
          exact mvPoly_X_ne_zero (i, j)
        prodDepth_le := by simp, one_le_size := by simp }
    exact ⟨[t], by simp [t, SMProdTerm.eval, AlgFormula.evalComm_var],
      by simp [t, SMProdTerm.size, AlgFormula.size_var]⟩
  | sum S cs _ ih =>
    rw [AlgFormula.evalComm_sum, AlgFormula.size_sum]; rw [AlgFormula.prodDepth_sum] at hdepth
    refine sum_smProdTerm_decomp cs fun cg hcg => ih cg hcg hS (le_trans ?_ hdepth)
    exact le_foldr_max (List.mem_map.mpr ⟨cg, hcg, rfl⟩)
  | prod S cs parts hlen hdisj hunion hfac _ =>
    by_cases hzero : ∃ cg ∈ cs, cg.2.evalComm = 0
    · rcases hzero with ⟨cg, hcg, hcg0⟩
      refine ⟨[], ?_, by simp⟩
      rw [AlgFormula.evalComm_prod]
      exact list_prod_eq_zero_of_mem_zero (List.mem_map.mpr ⟨cg, hcg, by simp [hcg0]⟩)
    · push Not at hzero
      rw [AlgFormula.prodDepth_prod] at hdepth
      have hdep : ∀ cg ∈ cs, cg.2.prodDepth ≤ Δ - 1 := fun cg hcg => by
        have hle : cg.2.prodDepth ≤ (cs.map fun cg => cg.2.prodDepth).foldr max 0 :=
          le_foldr_max (List.mem_map.mpr ⟨cg, hcg, rfl⟩)
        omega
      rcases absorb_empty_factors (Δ := Δ) cs parts hlen hdisj hfac hzero hdep with
        ⟨c₀, facs, hfd, _, hfcov, hfne, hfsyn, hfev, hfdep, hfsz, hprod, hsz_le⟩
      let t : SMProdTerm F n d S Δ :=
        { coeff := c₀, factors := facs, disj := hfd, cover := hfcov.trans hunion,
          nonempty := hfne, syntactic := hfsyn, eval_ne_zero := hfev,
          prodDepth_le := hfdep, one_le_size := hfsz }
      exact ⟨[t], by simp [t, SMProdTerm.eval, AlgFormula.evalComm_prod, hprod],
        by simp [t, SMProdTerm.size, AlgFormula.size_prod, hsz_le]⟩

end SumOfProducts

section ProductLemma

/-- A single geometrically decaying product term in Lemma 13 (Product Lemma). -/
structure ProductLemmaTerm (F : Type*) [CommSemiring F] (n d : ℕ) (S : Finset (Fin d)) where
  /-- Number of factors `ℓ ≥ log₃ |S|`. -/
  len : ℕ
  /-- `ℓ ≥ 1`. -/
  len_pos : 1 ≤ len
  /-- Partition of `S` into `ℓ` disjoint variable subsets. -/
  part : Fin len → Finset (Fin d)
  /-- Factors `F_j` set-multilinear with respect to `part j`. -/
  factor : Fin len → MvPolynomial (Fin n × Fin d) F
  /-- Pairwise disjointness of `part`. -/
  disj : Set.PairwiseDisjoint Set.univ part
  /-- Covering of `S`. -/
  cover : Finset.univ.biUnion part = S
  /-- Each factor `factor j` is set-multilinear on `part j`. -/
  sm : ∀ j : Fin len, IsSetMultilinear (part j) (factor j)
  /-- Lower geometric decay `(1/3)^j |S| ≤ |part j|` (with 1-indexed `j = idx + 1`). -/
  card_ge : ∀ j : Fin len, (1 / 3 : ℝ) ^ (j.1 + 1) * (S.card : ℝ) ≤ ((part j).card : ℝ)
  /-- Upper geometric decay `|part j| ≤ (2/3)^j |S|` (with 1-indexed `j = idx + 1`). -/
  card_le : ∀ j : Fin len, ((part j).card : ℝ) ≤ (2 / 3 : ℝ) ^ (j.1 + 1) * (S.card : ℝ)
  /-- Last factor has degree 1. -/
  last_card : (part ⟨len - 1, by omega⟩).card = 1
  /-- Number of factors satisfies `ℓ ≥ log₃ |S|`. -/
  log_le_len : Real.logb 3 (S.card : ℝ) ≤ (len : ℝ)

private inductive BinSM (F : Type*) [CommSemiring F] (n d : ℕ) : Finset (Fin d) → Type _
  | leaf (S : Finset (Fin d)) (hcard : S.card = 1) (P : MvPolynomial (Fin n × Fin d) F)
      (hP : IsSetMultilinear S P) : BinSM F n d S
  | add {S : Finset (Fin d)} (A B : BinSM F n d S) : BinSM F n d S
  | mul {S₁ S₂ : Finset (Fin d)} (hdisj : Disjoint S₁ S₂)
      (h1 : S₁.Nonempty) (h2 : S₂.Nonempty)
      (A : BinSM F n d S₁) (B : BinSM F n d S₂) : BinSM F n d (S₁ ∪ S₂)

private def BinSM.size {F : Type*} [CommSemiring F] {n d : ℕ} :
    {S : Finset (Fin d)} → BinSM F n d S → ℕ
  | _, .leaf _ _ _ _ => 1
  | _, .add A B => A.size + B.size
  | _, .mul _ _ _ A B => A.size + B.size

private theorem BinSM.one_le_size {F : Type*} [CommSemiring F] {n d : ℕ} {S : Finset (Fin d)}
    (T : BinSM F n d S) : 1 ≤ T.size := by
  induction T with
  | leaf _ _ _ _ => exact le_rfl
  | add _ _ ihA _ => simp only [BinSM.size]; omega
  | mul _ _ _ _ _ ihA _ => simp only [BinSM.size]; omega

private noncomputable def BinSM.eval {F : Type*} [CommSemiring F] {n d : ℕ} :
    {S : Finset (Fin d)} → BinSM F n d S → MvPolynomial (Fin n × Fin d) F
  | _, .leaf _ _ P _ => P
  | _, .add A B => A.eval + B.eval
  | _, .mul _ _ _ A B => A.eval * B.eval

private theorem BinSM.eval_isSetMultilinear {F : Type*} [CommSemiring F] {n d : ℕ}
    {S : Finset (Fin d)} (T : BinSM F n d S) : IsSetMultilinear S T.eval := by
  induction T with
  | leaf _ _ _ hP => exact hP
  | add _ _ ihA ihB => exact isSetMultilinear_add ihA ihB
  | mul hdisj _ _ _ _ ihA ihB => exact isSetMultilinear_mul hdisj ihA ihB

private noncomputable def BinSM.smul {F : Type*} [CommSemiring F] {n d : ℕ} (c : F) :
    {S : Finset (Fin d)} → BinSM F n d S → BinSM F n d S
  | _, .leaf S hc P hP => .leaf S hc (c • P) (isSetMultilinear_smul c hP)
  | _, .add A B => .add (A.smul c) (B.smul c)
  | _, .mul hdisj h1 h2 A B => .mul hdisj h1 h2 (A.smul c) B

private theorem BinSM.size_smul {F : Type*} [CommSemiring F] {n d : ℕ} (c : F)
    {S : Finset (Fin d)} (T : BinSM F n d S) : (T.smul c).size = T.size := by
  induction T with
  | leaf _ _ _ _ => rfl
  | add _ _ ihA ihB => simp [BinSM.smul, BinSM.size, ihA, ihB]
  | mul _ _ _ _ _ ihA _ => simp [BinSM.smul, BinSM.size, ihA]

private theorem BinSM.eval_smul {F : Type*} [CommSemiring F] {n d : ℕ} (c : F)
    {S : Finset (Fin d)} (T : BinSM F n d S) : (T.smul c).eval = c • T.eval := by
  induction T with
  | leaf _ _ _ _ => rfl
  | add _ _ ihA ihB => simp [BinSM.smul, BinSM.eval, ihA, ihB, smul_add]
  | mul _ _ _ _ _ ihA _ => simp [BinSM.smul, BinSM.eval, ihA]

private theorem binSM_of_sum_list {F : Type*} [CommSemiring F] {n d : ℕ} {S : Finset (Fin d)}
    (cs : List (F × AlgFormula F (Fin n × Fin d)))
    (ih : ∀ cg ∈ cs,
      cg.2.evalComm = 0 ∨ ∃ T : BinSM F n d S, T.eval = cg.2.evalComm ∧ T.size ≤ cg.2.size) :
    (cs.map fun cg => cg.1 • cg.2.evalComm).sum = 0 ∨
      ∃ T : BinSM F n d S,
        T.eval = (cs.map fun cg => cg.1 • cg.2.evalComm).sum ∧
        T.size ≤ (cs.map fun cg => cg.2.size).sum := by
  induction cs with
  | nil => exact Or.inl rfl
  | cons cg rest ih_l =>
    rcases ih cg List.mem_cons_self with h0 | ⟨A, hAe, hAs⟩
    · rcases ih_l (fun x hx => ih x (List.mem_cons_of_mem _ hx)) with hr0 | ⟨B, hBe, hBs⟩
      · exact Or.inl (by simp [h0, hr0])
      · exact Or.inr ⟨B, by simp [h0, hBe], le_trans hBs (Nat.le_add_left _ _)⟩
    · rcases ih_l (fun x hx => ih x (List.mem_cons_of_mem _ hx)) with hr0 | ⟨B, hBe, hBs⟩
      · exact Or.inr ⟨A.smul cg.1, by simp [BinSM.eval_smul, hAe, hr0],
          by simp only [List.map_cons, List.sum_cons, BinSM.size_smul]
             exact le_trans hAs (Nat.le_add_right _ _)⟩
      · exact Or.inr ⟨.add (A.smul cg.1) B, by simp [BinSM.eval, BinSM.eval_smul, hAe, hBe],
          by simp only [List.map_cons, List.sum_cons, BinSM.size, BinSM.size_smul]
             exact Nat.add_le_add hAs hBs⟩

private theorem binSM_of_prod_list {F : Type*} [CommSemiring F] {n d : ℕ}
    (cs : List (F × AlgFormula F (Fin n × Fin d))) (parts : List (Finset (Fin d)))
    (S : Finset (Fin d)) (hS : S.Nonempty)
    (hlen : parts.length = cs.length) (hdisj : parts.Pairwise Disjoint)
    (hunion : parts.foldr (· ∪ ·) ∅ = S)
    (hfac : ∀ k (hk : k < cs.length), IsSyntacticSM (parts[k]'(hlen ▸ hk)) (cs[k]'hk).2)
    (ih : ∀ k (hk : k < cs.length), (parts[k]'(hlen ▸ hk)).Nonempty →
      (cs[k]'hk).2.evalComm = 0 ∨
        ∃ T : BinSM F n d (parts[k]'(hlen ▸ hk)),
          T.eval = (cs[k]'hk).2.evalComm ∧ T.size ≤ (cs[k]'hk).2.size) :
    (cs.map fun cg => cg.1 • cg.2.evalComm).prod = 0 ∨
      ∃ T : BinSM F n d S,
        T.eval = (cs.map fun cg => cg.1 • cg.2.evalComm).prod ∧
        T.size ≤ (cs.map fun cg => cg.2.size).sum := by
  induction cs generalizing parts S with
  | nil =>
    cases parts with
    | nil => simp only [List.foldr_nil] at hunion; subst hunion; simp at hS
    | cons _ _ => simp at hlen
  | cons cg rest ih_l =>
    cases parts with
    | nil => simp at hlen
    | cons T ts =>
      rw [List.pairwise_cons] at hdisj
      simp only [List.foldr_cons] at hunion
      have hsyn0 : IsSyntacticSM T cg.2 := hfac 0 (Nat.zero_lt_succ _)
      let U : Finset (Fin d) := ts.foldr (· ∪ ·) ∅
      have hunion' : T ∪ U = S := hunion
      by_cases hT : T.Nonempty
      · have ih0 : cg.2.evalComm = 0 ∨
            ∃ A : BinSM F n d T, A.eval = cg.2.evalComm ∧ A.size ≤ cg.2.size :=
          ih 0 (Nat.zero_lt_succ _) hT
        by_cases hU : U.Nonempty
        · subst hunion'
          rcases ih0 with h0 | ⟨A, hAe, hAs⟩
          · exact Or.inl (by simp [h0])
          · rcases ih_l ts U hU (Nat.succ.inj hlen) hdisj.2 rfl
              (fun k hk => hfac (k + 1) (Nat.succ_lt_succ hk))
              (fun k hk => ih (k + 1) (Nat.succ_lt_succ hk)) with hr0 | ⟨B, hBe, hBs⟩
            · exact Or.inl (by simp [hr0])
            · exact Or.inr ⟨.mul (disjoint_foldr_union hdisj.1) hT hU (A.smul cg.1) B,
                by simp [BinSM.eval, BinSM.eval_smul, hAe, hBe],
                by simp only [List.map_cons, List.sum_cons, BinSM.size, BinSM.size_smul]
                   exact Nat.add_le_add hAs hBs⟩
        · have hUe : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
          have hTS : T = S := by simpa [hUe] using hunion'
          subst hTS
          rcases ih0 with h0 | ⟨A, hAe, hAs⟩
          · exact Or.inl (by simp [h0])
          · have hrest_sm : IsSetMultilinear ∅ (rest.map fun x => x.1 • x.2.evalComm).prod := by
              rw [← hUe]
              exact isSetMultilinear_list_prod rest ts (Nat.succ.inj hlen) hdisj.2
                fun k hk => (hfac (k + 1) (Nat.succ_lt_succ hk)).evalComm_isSetMultilinear
            let b : F := (rest.map fun x : F × AlgFormula F (Fin n × Fin d) =>
              x.1 • x.2.evalComm).prod.coeff 0
            have hC : (rest.map fun x => x.1 • x.2.evalComm).prod = MvPolynomial.C b :=
              IsSyntacticSM.evalComm_eq_C_of_empty hrest_sm
            refine Or.inr ⟨A.smul (cg.1 * b), ?_,
              by simp only [List.map_cons, List.sum_cons, BinSM.size_smul]
                 exact le_trans hAs (Nat.le_add_right _ _)⟩
            simp only [List.map_cons, List.prod_cons, BinSM.eval_smul, hAe]
            rw [hC, mul_comm (cg.1 • cg.2.evalComm), MvPolynomial.C_mul', mul_comm cg.1 b, mul_smul]
      · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
        subst hTe
        have hUS : U = S := by simpa using hunion'
        rcases ih_l ts S hS (Nat.succ.inj hlen) hdisj.2 hUS
          (fun k hk => hfac (k + 1) (Nat.succ_lt_succ hk))
          (fun k hk => ih (k + 1) (Nat.succ_lt_succ hk)) with hr0 | ⟨B, hBe, hBs⟩
        · exact Or.inl (by simp [hr0])
        · let a : F := cg.2.evalComm.coeff 0
          have hC : cg.2.evalComm = MvPolynomial.C a :=
            IsSyntacticSM.evalComm_eq_C_of_empty hsyn0.evalComm_isSetMultilinear
          refine Or.inr ⟨B.smul (cg.1 * a), ?_,
            by simp only [List.map_cons, List.sum_cons, BinSM.size_smul]
               exact le_trans hBs (Nat.le_add_left _ _)⟩
          simp only [List.map_cons, List.prod_cons, BinSM.eval_smul, hBe]
          rw [hC, smul_mul_assoc, MvPolynomial.C_mul', mul_smul]

private theorem binSM_of_isSyntacticSM {F : Type*} [CommSemiring F] {n d : ℕ}
    {S : Finset (Fin d)} (hS : S.Nonempty) {Ψ : AlgFormula F (Fin n × Fin d)}
    (hΨ : IsSyntacticSM S Ψ) :
    Ψ.evalComm = 0 ∨ ∃ T : BinSM F n d S, T.eval = Ψ.evalComm ∧ T.size ≤ Ψ.size := by
  induction hΨ with
  | constOne => simp at hS
  | var i j =>
    exact Or.inr ⟨.leaf {j} (Finset.card_singleton j) (MvPolynomial.X (i, j))
      (isSetMultilinear_X i j), by simp [BinSM.eval, AlgFormula.evalComm_var],
      by simp [BinSM.size, AlgFormula.size_var]⟩
  | sum S cs _ ih =>
    rw [AlgFormula.evalComm_sum, AlgFormula.size_sum]
    exact binSM_of_sum_list cs fun cg hcg => ih cg hcg hS
  | prod S cs parts hlen hdisj hunion hfac ih =>
    rw [AlgFormula.evalComm_prod, AlgFormula.size_prod]
    exact binSM_of_prod_list cs parts S hS hlen hdisj hunion hfac ih

private structure ExtractRes (F : Type*) [CommSemiring F] (n d : ℕ)
    (U : Finset (Fin d)) (D : ℕ) (T : BinSM F n d U) where
  S_v : Finset (Fin d)
  hsub : S_v ⊆ U
  hlo : D ≤ 3 * S_v.card
  hhi : 3 * S_v.card < 2 * D
  V : BinSM F n d S_v
  Q : MvPolynomial (Fin n × Fin d) F
  hQ : IsSetMultilinear (U \ S_v) Q
  hV_le : V.size ≤ T.size
  rem : Option (BinSM F n d U)
  hrem_none : rem = none → T.eval = Q * V.eval
  hrem_some : ∀ T', rem = some T' → T.eval = T'.eval + Q * V.eval ∧ T'.size + V.size ≤ T.size

private theorem sdiff_union_left {α : Type*} [DecidableEq α]
    {S₁ S₂ S_v : Finset α} (hdisj : Disjoint S₁ S₂) (hsub : S_v ⊆ S₁) :
    (S₁ \ S_v) ∪ S₂ = (S₁ ∪ S₂) \ S_v := by
  ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
  exact ⟨fun h => h.elim (fun ⟨h1, hv⟩ => ⟨Or.inl h1, hv⟩)
    (fun h2 => ⟨Or.inr h2, fun hv => Finset.disjoint_left.mp hdisj (hsub hv) h2⟩),
    fun ⟨h, hv⟩ => h.elim (fun h1 => Or.inl ⟨h1, hv⟩) Or.inr⟩

private theorem union_sdiff_right {α : Type*} [DecidableEq α]
    {S₁ S₂ S_v : Finset α} (hdisj : Disjoint S₁ S₂) (hsub : S_v ⊆ S₂) :
    S₁ ∪ (S₂ \ S_v) = (S₁ ∪ S₂) \ S_v := by
  ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
  exact ⟨fun h => h.elim (fun h1 => ⟨Or.inl h1,
    fun hv => Finset.disjoint_left.mp hdisj h1 (hsub hv)⟩)
    (fun ⟨h2, hv⟩ => ⟨Or.inr h2, hv⟩),
    fun ⟨h, hv⟩ => h.elim Or.inl (fun h2 => Or.inr ⟨h2, hv⟩)⟩

private noncomputable def extractNode {F : Type*} [CommSemiring F] {n d : ℕ}
    (D : ℕ) (hD : 2 ≤ D) :
    {U : Finset (Fin d)} → (T : BinSM F n d U) → (D ≤ 3 * U.card) → ExtractRes F n d U D T
  | U, T, hU =>
    if hlt : 3 * U.card < 2 * D then
      { S_v := U, hsub := Finset.Subset.rfl, hlo := hU, hhi := hlt, V := T, Q := 1,
        hQ := by rw [Finset.sdiff_self]; exact isSetMultilinear_one,
        hV_le := le_rfl, rem := none,
        hrem_none := fun _ => (one_mul _).symm, hrem_some := fun _ h => by simp at h }
    else
      match T with
      | .leaf U hc _ _ => by omega
      | .add A B =>
        let r := extractNode D hD A hU
        { S_v := r.S_v, hsub := r.hsub, hlo := r.hlo, hhi := r.hhi, V := r.V, Q := r.Q,
          hQ := r.hQ, hV_le := le_trans r.hV_le (Nat.le_add_right _ _),
          rem := some (match r.rem with | none => B | some A' => .add A' B),
          hrem_none := fun h => by simp at h,
          hrem_some := fun T' h => by
            cases hrem : r.rem with
            | none =>
              rw [hrem] at h; cases Option.some.inj h
              exact ⟨by simp [BinSM.eval, r.hrem_none hrem, add_comm],
                by simp only [BinSM.size]; have := r.hV_le; omega⟩
            | some A' =>
              rw [hrem] at h; cases Option.some.inj h
              have ⟨he, hs⟩ := r.hrem_some A' hrem
              exact ⟨by simp only [BinSM.eval, he]; ring, by simp only [BinSM.size]; omega⟩ }
      | .mul (S₁ := S₁) (S₂ := S₂) hdisj h1 h2 A B =>
        have hcard_add : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
        if hD1 : D ≤ 3 * S₁.card then
          let r := extractNode D hD A hD1
          { S_v := r.S_v, hsub := r.hsub.trans Finset.subset_union_left,
            hlo := r.hlo, hhi := r.hhi, V := r.V, Q := r.Q * B.eval,
            hQ := by
              rw [← sdiff_union_left hdisj r.hsub]
              exact isSetMultilinear_mul (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj)
                r.hQ B.eval_isSetMultilinear,
            hV_le := le_trans r.hV_le (Nat.le_add_right _ _),
            rem := r.rem.map fun A' => .mul hdisj h1 h2 A' B,
            hrem_none := fun h => by
              cases hrem : r.rem with
              | none => simp only [BinSM.eval, r.hrem_none hrem]; ring
              | some _ => simp [hrem] at h,
            hrem_some := fun T' h => by
              cases hrem : r.rem with
              | none => simp [hrem] at h
              | some A' =>
                simp only [hrem, Option.map_some, Option.some.injEq] at h; subst h
                have ⟨he, hs⟩ := r.hrem_some A' hrem
                exact ⟨by simp only [BinSM.eval, he]; ring, by simp only [BinSM.size]; omega⟩ }
        else
          have hD2 : D ≤ 3 * S₂.card := by omega
          let r := extractNode D hD B hD2
          { S_v := r.S_v, hsub := r.hsub.trans Finset.subset_union_right,
            hlo := r.hlo, hhi := r.hhi, V := r.V, Q := A.eval * r.Q,
            hQ := by
              rw [← union_sdiff_right hdisj r.hsub]
              exact isSetMultilinear_mul (Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj)
                A.eval_isSetMultilinear r.hQ,
            hV_le := le_trans r.hV_le (Nat.le_add_left _ _),
            rem := r.rem.map fun B' => .mul hdisj h1 h2 A B',
            hrem_none := fun h => by
              cases hrem : r.rem with
              | none => simp only [BinSM.eval, r.hrem_none hrem]; ring
              | some _ => simp [hrem] at h,
            hrem_some := fun T' h => by
              cases hrem : r.rem with
              | none => simp [hrem] at h
              | some B' =>
                simp only [hrem, Option.map_some, Option.some.injEq] at h; subst h
                have ⟨he, hs⟩ := r.hrem_some B' hrem
                exact ⟨by simp only [BinSM.eval, he]; ring, by simp only [BinSM.size]; omega⟩ }

private structure WeakProdTerm (F : Type*) [CommSemiring F] (n d : ℕ) (S : Finset (Fin d)) where
  len : ℕ
  len_pos : 1 ≤ len
  part : Fin len → Finset (Fin d)
  factor : Fin len → MvPolynomial (Fin n × Fin d) F
  disj : Set.PairwiseDisjoint Set.univ part
  cover : Finset.univ.biUnion part = S
  sm : ∀ j : Fin len, IsSetMultilinear (part j) (factor j)
  last_card : (part ⟨len - 1, by omega⟩).card = 1
  card_ge : ∀ j : Fin len, (1 / 3 : ℝ) ^ (j.1 + 1) * (S.card : ℝ) ≤ ((part j).card : ℝ)
  card_le_init : ∀ j : Fin len, j.1 + 1 < len →
    ((part j).card : ℝ) ≤ (2 / 3 : ℝ) ^ (j.1 + 1) * (S.card : ℝ)
  len_eq_one_of_card_one : S.card = 1 → len = 1
  len_eq_two_of_card_two : S.card = 2 → len = 2
  card_le_of_three_le : 3 ≤ S.card →
    ∀ j : Fin len, ((part j).card : ℝ) ≤ (2 / 3 : ℝ) ^ (j.1 + 1) * (S.card : ℝ)

private def prependFin {α : Type*} {m : ℕ} (a : α) (f : Fin m → α) (j : Fin (m + 1)) : α :=
  if h : j.1 = 0 then a else f ⟨j.1 - 1, by omega⟩

private noncomputable def WeakProdTerm.prepend {F : Type*} [CommSemiring F] {n d : ℕ}
    {S S_v : Finset (Fin d)} (hsub : S_v ⊆ S) (hlo : S.card ≤ 3 * S_v.card)
    (hhi : 3 * S_v.card < 2 * S.card) {Q : MvPolynomial (Fin n × Fin d) F}
    (hQ : IsSetMultilinear (S \ S_v) Q) (t : WeakProdTerm F n d S_v) :
    WeakProdTerm F n d S :=
  have hsdiff : (S \ S_v).card = S.card - S_v.card := Finset.card_sdiff_of_subset hsub
  have hSv_le : S_v.card ≤ S.card := Finset.card_le_card hsub
  have hloR : (S.card : ℝ) ≤ 3 * (S_v.card : ℝ) := by exact_mod_cast hlo
  have hhiR : 3 * (S_v.card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast le_of_lt hhi
  have hsdiffR : ((S \ S_v).card : ℝ) = (S.card : ℝ) - (S_v.card : ℝ) := by
    rw [hsdiff, Nat.cast_sub hSv_le]
  { len := t.len + 1
    len_pos := by omega
    part := prependFin (S \ S_v) t.part
    factor := prependFin Q t.factor
    disj := by
      intro i _ j _ hij
      unfold Function.onFun prependFin
      split_ifs with hi hj hj
      · exact absurd (Fin.ext (hi.trans hj.symm)) hij
      · exact Finset.disjoint_of_subset_right
          ((Finset.subset_biUnion_of_mem t.part (Finset.mem_univ _)).trans t.cover.subset)
          Finset.sdiff_disjoint
      · exact Finset.disjoint_of_subset_left
          ((Finset.subset_biUnion_of_mem t.part (Finset.mem_univ _)).trans t.cover.subset)
          Finset.sdiff_disjoint.symm
      · exact t.disj (Set.mem_univ _) (Set.mem_univ _) fun heq =>
          hij (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
    cover := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, prependFin]
      constructor
      · rintro ⟨j, hj⟩
        split_ifs at hj with h0
        · exact (Finset.mem_sdiff.mp hj).1
        · exact hsub (t.cover ▸ Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hj⟩)
      · intro hx
        by_cases hxv : x ∈ S_v
        · rw [← t.cover] at hxv
          rcases Finset.mem_biUnion.mp hxv with ⟨j', _, hj'⟩
          exact ⟨⟨j'.1 + 1, by omega⟩, by simp [hj']⟩
        · exact ⟨⟨0, by omega⟩, by simp [Finset.mem_sdiff.mpr ⟨hx, hxv⟩]⟩
    sm := fun j => by
      unfold prependFin; split_ifs with h0
      · exact hQ
      · exact t.sm _
    last_card := by
      have hlen_pos := t.len_pos
      unfold prependFin
      simp only [Nat.add_sub_cancel, Nat.ne_of_gt hlen_pos, ↓reduceDIte]
      exact t.last_card
    card_ge := fun j => by
      unfold prependFin; split_ifs with h0
      · rw [h0, zero_add, pow_one, hsdiffR]; linarith
      · have hj : j.1 - 1 + 1 = j.1 := by omega
        calc (1 / 3 : ℝ) ^ (j.1 + 1) * (S.card : ℝ)
            = (1 / 3 : ℝ) ^ (j.1 - 1 + 1) * ((1 / 3 : ℝ) * (S.card : ℝ)) := by rw [hj]; ring
          _ ≤ (1 / 3 : ℝ) ^ (j.1 - 1 + 1) * (S_v.card : ℝ) := by gcongr; linarith
          _ ≤ ((t.part ⟨j.1 - 1, by omega⟩).card : ℝ) := t.card_ge ⟨j.1 - 1, by omega⟩
    card_le_init := fun j hlt => by
      unfold prependFin; split_ifs with h0
      · rw [h0, zero_add, pow_one, hsdiffR]; linarith
      · have hj : j.1 - 1 + 1 = j.1 := by omega
        calc ((t.part ⟨j.1 - 1, by omega⟩).card : ℝ)
            ≤ (2 / 3 : ℝ) ^ (j.1 - 1 + 1) * (S_v.card : ℝ) :=
              t.card_le_init ⟨j.1 - 1, by omega⟩ (by simp; omega)
          _ ≤ (2 / 3 : ℝ) ^ (j.1 - 1 + 1) * ((2 / 3 : ℝ) * (S.card : ℝ)) := by gcongr; linarith
          _ = (2 / 3 : ℝ) ^ (j.1 + 1) * (S.card : ℝ) := by rw [hj]; ring
    len_eq_one_of_card_one := fun h1 => by omega
    len_eq_two_of_card_two := fun h2 => by rw [t.len_eq_one_of_card_one (by omega)]
    card_le_of_three_le := fun hS3 j => by
      unfold prependFin; split_ifs with h0
      · rw [h0, zero_add, pow_one, hsdiffR]; linarith
      · by_cases hlt : j.1 < t.len
        · have hj : j.1 - 1 + 1 = j.1 := by omega
          calc ((t.part ⟨j.1 - 1, by omega⟩).card : ℝ)
              ≤ (2 / 3 : ℝ) ^ (j.1 - 1 + 1) * (S_v.card : ℝ) :=
                t.card_le_init ⟨j.1 - 1, by omega⟩ (by simp; omega)
            _ ≤ (2 / 3 : ℝ) ^ (j.1 - 1 + 1) * ((2 / 3 : ℝ) * (S.card : ℝ)) := by gcongr; linarith
            _ = (2 / 3 : ℝ) ^ (j.1 + 1) * (S.card : ℝ) := by rw [hj]; ring
        · have hj_eq : j.1 = t.len := by omega
          have hsub_idx : (⟨j.1 - 1, by omega⟩ : Fin t.len) =
              ⟨t.len - 1, by have := t.len_pos; omega⟩ := Fin.ext (by simp [hj_eq])
          rw [hsub_idx, t.last_card, Nat.cast_one, hj_eq]
          by_cases h1 : S_v.card = 1
          · rw [t.len_eq_one_of_card_one h1]
            have hS3R : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS3
            norm_num; linarith
          · by_cases h2 : S_v.card = 2
            · rw [t.len_eq_two_of_card_two h2]
              have hS4R : (4 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : 4 ≤ S.card)
              norm_num; linarith
            · have hlast := t.card_le_of_three_le (by omega)
                ⟨t.len - 1, by have := t.len_pos; omega⟩
              have hlen1 : t.len - 1 + 1 = t.len := by have := t.len_pos; omega
              simp only [t.last_card, Nat.cast_one, hlen1] at hlast
              calc (1 : ℝ) ≤ (2 / 3 : ℝ) ^ t.len * (S_v.card : ℝ) := hlast
                _ ≤ (2 / 3 : ℝ) ^ t.len * ((2 / 3 : ℝ) * (S.card : ℝ)) := by gcongr; linarith
                _ = (2 / 3 : ℝ) ^ (t.len + 1) * (S.card : ℝ) := by ring }

private theorem WeakProdTerm.prod_prepend {F : Type*} [CommSemiring F] {n d : ℕ}
    {S S_v : Finset (Fin d)} (hsub : S_v ⊆ S) (hlo : S.card ≤ 3 * S_v.card)
    (hhi : 3 * S_v.card < 2 * S.card) {Q : MvPolynomial (Fin n × Fin d) F}
    (hQ : IsSetMultilinear (S \ S_v) Q) (t : WeakProdTerm F n d S_v) :
    (∏ j : Fin (t.prepend hsub hlo hhi hQ).len, (t.prepend hsub hlo hhi hQ).factor j) =
      Q * ∏ j : Fin t.len, t.factor j := by
  change (∏ j : Fin (t.len + 1), prependFin Q t.factor j) = _
  rw [Fin.prod_univ_succ]
  simp [prependFin]

private theorem binSM_product_decomp {F : Type*} [CommSemiring F] {n d : ℕ} :
    ∀ M : ℕ, ∀ {S : Finset (Fin d)}, S.Nonempty → ∀ T : BinSM F n d S,
      T.size + S.card ≤ M →
      ∃ ts : List (WeakProdTerm F n d S),
        ts.length ≤ T.size ∧
        T.eval = (ts.map fun t => ∏ j : Fin t.len, t.factor j).sum := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro S hS T hM
    by_cases h1 : S.card = 1
    · let t : WeakProdTerm F n d S :=
        { len := 1, len_pos := le_rfl, part := fun _ => S, factor := fun _ => T.eval,
          disj := fun i _ j _ hij => absurd (Subsingleton.elim i j) hij,
          cover := by simp, sm := fun _ => T.eval_isSetMultilinear, last_card := h1,
          card_ge := fun j => by
            have hj0 : j.1 = 0 := by omega
            simp only [hj0, zero_add, pow_one, h1, Nat.cast_one]
            norm_num,
          card_le_init := fun j hj => by omega,
          len_eq_one_of_card_one := fun _ => rfl, len_eq_two_of_card_two := fun h2 => by omega,
          card_le_of_three_le := fun h3 => by omega }
      exact ⟨[t], by simpa using T.one_le_size, by simp [t]⟩
    · have hS2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hS; omega
      let r := extractNode S.card hS2 T (by omega)
      have hSv_ne : r.S_v.Nonempty := Finset.card_pos.mp (by have := r.hlo; omega)
      have hV_meas : r.V.size + r.S_v.card < M := by have := r.hV_le; have := r.hhi; omega
      rcases ih (r.V.size + r.S_v.card) hV_meas hSv_ne r.V le_rfl with ⟨tsV, hlenV, hevV⟩
      let ts₁ := tsV.map (WeakProdTerm.prepend r.hsub r.hlo r.hhi r.hQ)
      have hts₁_eval : (ts₁.map fun t => ∏ j : Fin t.len, t.factor j).sum = r.Q * r.V.eval := by
        rw [hevV]; simp only [ts₁, List.map_map]; clear hevV hlenV ts₁
        induction tsV with
        | nil => simp
        | cons t rest ihr =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_add]
          rw [WeakProdTerm.prod_prepend, ihr]
      match hrem : r.rem with
      | none =>
        exact ⟨ts₁, by simp only [ts₁, List.length_map]; exact le_trans hlenV r.hV_le,
          by rw [hts₁_eval, r.hrem_none hrem]⟩
      | some T' =>
        have ⟨hTev, hTsz⟩ := r.hrem_some T' hrem
        have hV1 : 1 ≤ r.V.size := r.V.one_le_size
        rcases ih (T'.size + S.card) (by omega) hS T' le_rfl with ⟨ts₂, hlen₂, hev₂⟩
        refine ⟨ts₁ ++ ts₂, by simp only [ts₁, List.length_append, List.length_map]; omega, ?_⟩
        simp only [List.map_append, List.sum_append]
        rw [hts₁_eval, ← hev₂, hTev, add_comm]

private theorem logb_three_le_len {F : Type*} [CommSemiring F] {n d : ℕ} {S : Finset (Fin d)}
    (hS : 1 ≤ S.card) (t : WeakProdTerm F n d S) : Real.logb 3 (S.card : ℝ) ≤ (t.len : ℝ) := by
  have hlast := t.card_ge ⟨t.len - 1, by have := t.len_pos; omega⟩
  have hidx : t.len - 1 + 1 = t.len := by have := t.len_pos; omega
  simp only [t.last_card, Nat.cast_one, hidx] at hlast
  have hpow : (S.card : ℝ) ≤ (3 : ℝ) ^ t.len := by
    have h3 : (0 : ℝ) < (3 : ℝ) ^ t.len := by positivity
    have h1 : (1 / 3 : ℝ) ^ t.len * (3 : ℝ) ^ t.len = 1 := by rw [← mul_pow]; norm_num
    nlinarith
  calc Real.logb 3 (S.card : ℝ)
      ≤ Real.logb 3 ((3 : ℝ) ^ t.len) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
    _ = (t.len : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Lemma 13 (Product Lemma): any set-multilinear formula `Φ` on `S` (`|S| ≥ 3`) with `s = Φ.size`
leaves decomposes as a sum of at most `s` geometrically decaying set-multilinear products. -/
theorem lemma13_product_lemma {F : Type*} [Field F] {n d : ℕ} {S : Finset (Fin d)}
    (hS : 3 ≤ S.card) {Φ : AlgFormula F (Fin n × Fin d)}
    (hΦ : IsSetMultilinearFormulaOn S Φ) :
    ∃ ts : List (ProductLemmaTerm F n d S),
      ts.length ≤ Φ.size ∧
      Φ.evalComm = (ts.map fun t => ∏ j : Fin t.len, t.factor j).sum := by
  rcases exists_syntacticSM_of_isSetMultilinearFormulaOn hΦ with
    ⟨Ψ, hΨ_syn, hΨ_eval, hΨ_size, _⟩
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases binSM_of_isSyntacticSM hSne hΨ_syn with h0 | ⟨T, hTe, hTs⟩
  · exact ⟨[], by simp, by rw [← hΨ_eval, h0]; simp⟩
  · rcases binSM_product_decomp (T.size + S.card) hSne T le_rfl with ⟨ws, hlen, hev⟩
    let toTerm : WeakProdTerm F n d S → ProductLemmaTerm F n d S := fun w =>
      { len := w.len, len_pos := w.len_pos, part := w.part, factor := w.factor,
        disj := w.disj, cover := w.cover, sm := w.sm, card_ge := w.card_ge,
        card_le := w.card_le_of_three_le hS, last_card := w.last_card,
        log_le_len := logb_three_le_len (by omega) w }
    refine ⟨ws.map toTerm, by simpa using le_trans hlen (le_trans hTs hΨ_size), ?_⟩
    rw [← hΨ_eval, ← hTe, hev, List.map_map]; rfl

end ProductLemma

section FormulaRestriction

private noncomputable def restrictVar (F : Type*) [CommSemiring F] (m n : ℕ)
    (p : Fin n × Fin n) : MvPolynomial (Fin m × Fin m) F :=
  if h1 : p.1.1 < m then
    if h2 : p.2.1 < m then MvPolynomial.X (⟨p.1.1, h1⟩, ⟨p.2.1, h2⟩)
    else if p.1.1 = 0 then 1 else 0
  else 0

private def restrictAlgFormula {F : Type*} {m n : ℕ} :
    AlgFormula F (Fin n × Fin n) → AlgFormula F (Fin m × Fin m)
  | .constOne => .constOne
  | .var (i, j) =>
    if h1 : i.1 < m then
      if h2 : j.1 < m then .var (⟨i.1, h1⟩, ⟨j.1, h2⟩)
      else if i.1 = 0 then .constOne else .sum []
    else .sum []
  | .sum cs => .sum (restrictAlgFormulaList cs)
  | .prod cs => .prod (restrictAlgFormulaList cs)
where
  restrictAlgFormulaList :
      List (F × AlgFormula F (Fin n × Fin n)) → List (F × AlgFormula F (Fin m × Fin m))
    | [] => []
    | (c, g) :: rest => (c, restrictAlgFormula g) :: restrictAlgFormulaList rest

private theorem restrictAlgFormulaList_eq_map {F : Type*} {m n : ℕ}
    (cs : List (F × AlgFormula F (Fin n × Fin n))) :
    restrictAlgFormula.restrictAlgFormulaList (m := m) cs =
      cs.map fun cg => (cg.1, restrictAlgFormula cg.2) := by
  induction cs with
  | nil => rfl
  | cons _ _ ih => simp [restrictAlgFormula.restrictAlgFormulaList, ih]

private theorem restrictAlgFormula_size_le {F : Type*} {m n : ℕ}
    (Φ : AlgFormula F (Fin n × Fin n)) : (restrictAlgFormula (m := m) Φ).size ≤ Φ.size := by
  induction Φ using AlgFormula.ind with
  | constOne => simp [restrictAlgFormula]
  | var p => rcases p with ⟨i, j⟩; simp only [restrictAlgFormula,
    AlgFormula.size_var]; split_ifs <;> simp
  | sum cs ih =>
    simp only [restrictAlgFormula, restrictAlgFormulaList_eq_map, AlgFormula.size_sum, List.map_map]
    exact list_sum_le_sum cs _ _ ih
  | prod cs ih =>
    simp only [restrictAlgFormula, restrictAlgFormulaList_eq_map, AlgFormula.size_prod,
      List.map_map]
    exact list_sum_le_sum cs _ _ ih

private theorem restrictAlgFormula_prodDepth_le {F : Type*} {m n : ℕ}
    (Φ : AlgFormula F (Fin n × Fin n)) :
    (restrictAlgFormula (m := m) Φ).prodDepth ≤ Φ.prodDepth := by
  induction Φ using AlgFormula.ind with
  | constOne => simp [restrictAlgFormula]
  | var p =>
    rcases p with ⟨i, j⟩; simp only [restrictAlgFormula,
      AlgFormula.prodDepth_var]; split_ifs <;> simp
  | sum cs ih =>
    simp only [restrictAlgFormula, restrictAlgFormulaList_eq_map, AlgFormula.prodDepth_sum,
      List.map_map]
    exact list_foldr_max_le_foldr_max cs _ _ ih
  | prod cs ih =>
    simp only [restrictAlgFormula, restrictAlgFormulaList_eq_map, AlgFormula.prodDepth_prod,
      List.map_map]
    exact Nat.add_le_add_left (list_foldr_max_le_foldr_max cs _ _ ih) 1

private theorem eval₂_smul {F σ τ : Type*} [CommSemiring F] (v : σ → MvPolynomial τ F)
    (c : F) (P : MvPolynomial σ F) :
    MvPolynomial.eval₂ MvPolynomial.C v (c • P) = c • MvPolynomial.eval₂ MvPolynomial.C v P := by
  rw [← MvPolynomial.C_mul', MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.C_mul']

private theorem restrictAlgFormula_evalComm {F : Type*} [CommSemiring F] {m n : ℕ}
    (Φ : AlgFormula F (Fin n × Fin n)) :
    (restrictAlgFormula (m := m) Φ).evalComm =
      MvPolynomial.eval₂ MvPolynomial.C (restrictVar F m n) Φ.evalComm := by
  induction Φ using AlgFormula.ind with
  | constOne => simp [restrictAlgFormula, AlgFormula.evalComm_constOne]
  | var p =>
    rcases p with ⟨i, j⟩
    simp only [restrictAlgFormula, restrictVar, AlgFormula.evalComm_var, MvPolynomial.eval₂_X]
    split_ifs <;> simp [AlgFormula.evalComm_var, AlgFormula.evalComm_constOne,
      AlgFormula.evalComm_sum]
  | sum cs ih =>
    simp only [restrictAlgFormula, restrictAlgFormulaList_eq_map, AlgFormula.evalComm_sum,
      List.map_map]
    change _ = MvPolynomial.eval₂Hom MvPolynomial.C (restrictVar F m n) _
    rw [map_list_sum, List.map_map]
    congr 1
    exact List.map_congr_left fun cg hcg => by
      simp only [Function.comp_apply, MvPolynomial.coe_eval₂Hom, eval₂_smul, ih cg hcg]
  | prod cs ih =>
    simp only [restrictAlgFormula, restrictAlgFormulaList_eq_map, AlgFormula.evalComm_prod,
      List.map_map]
    change _ = MvPolynomial.eval₂Hom MvPolynomial.C (restrictVar F m n) _
    rw [map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun cg hcg => by
      simp only [Function.comp_apply, MvPolynomial.coe_eval₂Hom, eval₂_smul, ih cg hcg]

private def restrictFinset (m n : ℕ) (hmn : m ≤ n) (T : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => (⟨j.1, lt_of_lt_of_le j.2 hmn⟩ : Fin n) ∈ T

private theorem isSetMultilinear_eval₂_restrictVar {F : Type*} [CommSemiring F] {m n : ℕ}
    (hmn : m ≤ n) {T : Finset (Fin n)} {P : MvPolynomial (Fin n × Fin n) F}
    (hP : IsSetMultilinear T P) :
    IsSetMultilinear (restrictFinset m n hmn T)
      (MvPolynomial.eval₂ MvPolynomial.C (restrictVar F m n) P) := by
  rw [P.as_sum]
  change IsSetMultilinear _ (MvPolynomial.eval₂Hom MvPolynomial.C (restrictVar F m n) _)
  rw [map_sum]
  refine isSetMultilinear_sum _ _ fun d_exp hd => ?_
  rcases exists_smMonomial_of_mem_support hP hd with ⟨a, rfl⟩
  have hmon : MvPolynomial.monomial (smMonomial T a) (P.coeff (smMonomial T a)) =
      P.coeff (smMonomial T a) • ∏ j : T, MvPolynomial.X (a j, j.1) := by
    rw [prod_X_eq_monomial_smMonomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, MvPolynomial.coe_eval₂Hom, eval₂_smul]
  refine isSetMultilinear_smul _ ?_
  change IsSetMultilinear _ (MvPolynomial.eval₂Hom MvPolynomial.C (restrictVar F m n) _)
  rw [map_prod]
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  by_cases hzero : ∃ j : T, restrictVar F m n (a j, j.1) = 0
  · rcases hzero with ⟨j, hj⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]; exact isSetMultilinear_zero _
  · push Not at hzero
    have hlt : ∀ j : T, (a j).1 < m := fun j => by
      by_contra hge; exact hzero j (by simp [restrictVar, hge])
    let S_lt : Finset T := Finset.univ.filter fun j : T => j.1.1 < m
    have hother : ∀ j : T, j ∉ S_lt → restrictVar F m n (a j, j.1) = 1 := fun j hj => by
      have hjge : ¬ j.1.1 < m := by simpa [S_lt] using hj
      have hne := hzero j
      simp only [restrictVar, hlt j, ↓reduceDIte, hjge] at hne ⊢
      by_cases h0 : (a j).1 = 0
      · simp [h0]
      · simp [h0] at hne
    have hprod_eq :
        (∏ j : T, restrictVar F m n (a j, j.1)) =
          ∏ j : restrictFinset m n hmn T,
            MvPolynomial.X (R := F)
              (⟨(a ⟨⟨j.1.1, lt_of_lt_of_le j.1.2 hmn⟩,
                  (Finset.mem_filter.mp j.2).2⟩).1, hlt _⟩, j.1) := by
      rw [← Finset.prod_subset (Finset.subset_univ S_lt) (fun j _ hj => hother j hj)]
      refine Finset.prod_bij
        (fun (j : T) (hj : j ∈ S_lt) =>
          (⟨⟨j.1.1, by simpa [S_lt] using hj⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩ : restrictFinset m n hmn T))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h =>
          Subtype.ext (Fin.ext (congrArg (fun x : restrictFinset m n hmn T => x.1.1) h)))
        (fun k _ => ⟨⟨⟨k.1.1, lt_of_lt_of_le k.1.2 hmn⟩, (Finset.mem_filter.mp k.2).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.1.2⟩, by ext; rfl⟩)
        (fun j hj => by
          have hjlt : j.1.1 < m := by simpa [S_lt] using hj
          simp only [restrictVar, hlt j, ↓reduceDIte, hjlt])
    rw [hprod_eq, prod_X_eq_monomial_smMonomial]
    exact isSetMultilinear_monomial_smMonomial _ _ _

private theorem restrictAlgFormula_var {F : Type*} {m n : ℕ} (i j : Fin n) :
    restrictAlgFormula (F := F) (m := m) (.var (i, j)) =
      if h1 : i.1 < m then
        if h2 : j.1 < m then .var (⟨i.1, h1⟩, ⟨j.1, h2⟩)
        else if i.1 = 0 then .constOne else .sum []
      else .sum [] :=
  rfl

private theorem restrictAlgFormula_forallGates {F : Type*} [CommSemiring F] {m n : ℕ}
    (hmn : m ≤ n) (Φ : AlgFormula F (Fin n × Fin n))
    (hΦ : Φ.ForallGates fun g => ∃ T : Finset (Fin n), IsSetMultilinear T g.evalComm) :
    (restrictAlgFormula (m := m) Φ).ForallGates
      fun g => ∃ T : Finset (Fin m), IsSetMultilinear T g.evalComm := by
  induction Φ using AlgFormula.ind with
  | constOne =>
    change (AlgFormula.constOne : AlgFormula F (Fin m × Fin m)).ForallGates _
    rw [AlgFormula.forallGates_constOne, AlgFormula.evalComm_constOne]
    exact ⟨∅, isSetMultilinear_one⟩
  | var p =>
    rcases p with ⟨i, j⟩
    rw [restrictAlgFormula_var]
    by_cases h1 : i.1 < m
    · by_cases h2 : j.1 < m
      · simp only [h1, h2, ↓reduceDIte, AlgFormula.forallGates_var, AlgFormula.evalComm_var]
        exact ⟨{⟨j.1, h2⟩}, isSetMultilinear_X ⟨i.1, h1⟩ ⟨j.1, h2⟩⟩
      · simp only [h1, h2, ↓reduceDIte]
        by_cases h0 : i.1 = 0
        · simp only [h0, ↓reduceIte, AlgFormula.forallGates_constOne, AlgFormula.evalComm_constOne]
          exact ⟨∅, isSetMultilinear_one⟩
        · simp only [h0, ↓reduceIte, AlgFormula.forallGates_sum_iff]
          exact ⟨⟨∅, by simp [AlgFormula.evalComm_sum, isSetMultilinear_zero]⟩, by simp⟩
    · simp only [h1, ↓reduceDIte, AlgFormula.forallGates_sum_iff]
      exact ⟨⟨∅, by simp [AlgFormula.evalComm_sum, isSetMultilinear_zero]⟩, by simp⟩
  | sum cs ih =>
    rcases (AlgFormula.forallGates_sum_iff _ cs).mp hΦ with ⟨⟨T, hT⟩, hcs⟩
    have hsum : restrictAlgFormula (m := m) (.sum cs) =
        .sum (cs.map fun cg => (cg.1, restrictAlgFormula cg.2)) := by
      simp only [restrictAlgFormula, restrictAlgFormulaList_eq_map]
    rw [hsum, AlgFormula.forallGates_sum_iff]
    refine ⟨⟨restrictFinset m n hmn T, ?_⟩, fun cg hcg => ?_⟩
    · rw [← hsum, restrictAlgFormula_evalComm]
      exact isSetMultilinear_eval₂_restrictVar hmn hT
    · rcases List.mem_map.mp hcg with ⟨cg', hcg', rfl⟩; exact ih cg' hcg' (hcs cg' hcg')
  | prod cs ih =>
    rcases (AlgFormula.forallGates_prod_iff _ cs).mp hΦ with ⟨⟨T, hT⟩, hcs⟩
    have hprod : restrictAlgFormula (m := m) (.prod cs) =
        .prod (cs.map fun cg => (cg.1, restrictAlgFormula cg.2)) := by
      simp only [restrictAlgFormula, restrictAlgFormulaList_eq_map]
    rw [hprod, AlgFormula.forallGates_prod_iff]
    refine ⟨⟨restrictFinset m n hmn T, ?_⟩, fun cg hcg => ?_⟩
    · rw [← hprod, restrictAlgFormula_evalComm]
      exact isSetMultilinear_eval₂_restrictVar hmn hT
    · rcases List.mem_map.mp hcg with ⟨cg', hcg', rfl⟩; exact ih cg' hcg' (hcs cg' hcg')

/-- Restricting a set-multilinear formula on `Fin n × Fin n` to `Fin m × Fin m` (`m ≤ n`)
by substituting `x_{i, j} ↦ x_{i, j}` for `i < m, j < m`, `x_{0, j} ↦ 1` for `j ≥ m`,
and all other variables to `0`. Preserves set-multilinearity, `size`, and `prodDepth`. -/
theorem restrictFormula_evalComm {F : Type*} [Field F] {m n : ℕ} (_hm : 1 ≤ m) (hmn : m ≤ n)
    (Φ : AlgFormula F (Fin n × Fin n)) (hΦ : IsSetMultilinearFormula Φ) :
    ∃ Ψ : AlgFormula F (Fin m × Fin m),
      IsSetMultilinearFormula Ψ ∧
      Ψ.size ≤ Φ.size ∧
      Ψ.prodDepth ≤ Φ.prodDepth ∧
      Ψ.evalComm =
        MvPolynomial.eval₂ MvPolynomial.C
          (fun p : Fin n × Fin n =>
            if h1 : p.1.1 < m then
              if h2 : p.2.1 < m then MvPolynomial.X (⟨p.1.1, h1⟩, ⟨p.2.1, h2⟩)
              else if p.1.1 = 0 then 1 else 0
            else 0)
          Φ.evalComm := by
  refine ⟨restrictAlgFormula (m := m) Φ, ?_, restrictAlgFormula_size_le Φ,
    restrictAlgFormula_prodDepth_le Φ, restrictAlgFormula_evalComm Φ⟩
  refine ⟨?_, ?_⟩
  · rw [← AlgFormula.forallGates_iff_forall_subformula]
    exact restrictAlgFormula_forallGates hmn Φ
      ((AlgFormula.forallGates_iff_forall_subformula _ _).mpr hΦ.1)
  · rw [restrictAlgFormula_evalComm]
    have huniv : restrictFinset m n hmn Finset.univ = Finset.univ := by
      ext j; simp [restrictFinset]
    rw [← huniv]
    exact isSetMultilinear_eval₂_restrictVar hmn hΦ.2

end FormulaRestriction

end Papers.lipics_ccc_2022_38
