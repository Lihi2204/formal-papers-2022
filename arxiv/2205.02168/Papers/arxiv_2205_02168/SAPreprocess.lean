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

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.GridCNFs
public import Papers.arxiv_2205_02168.ProofSystems
public import Papers.arxiv_2205_02168.SoDReduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Sherali–Adams Monomial Bounds and Conical Junta Preprocessing (Section 5)

This module provides the two technical foundations for the exponential Sherali–Adams coefficient
lower bound on `SoD_{n^2}` (`main.tex:862-873`):
- Monomial-count coefficient lower bound `sa_rhs_le_of_hasCoeffBound`: any degree-`d` real SA
  refutation with coefficient bound `B` satisfies `1 + J(x) ≤ |φ| · (|V| + 1)^d · B`.
- Conical junta preprocessing `preprocessSA`: turns any degree-`d` real SA refutation of
  `sodCNF (n * n)` (`n ≥ 2`) into a node-aligned, curious, syntactically non-witnessing
  refutation `PreprocessedSA n` of degree `≤ max d (2 * d * ptrBits (n * n))`, with each junta
  term touching at most `2 * d` grid nodes and `J'(x) ≤ J(x)` on all Boolean inputs.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.BitString

public section

/-! ## Monomial count and coefficient lower bound from large junta evaluation -/

private theorem list_sum_flatMap {α : Type*} (L : List α) (f : α → List ℝ) :
    (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [ih]

private theorem exists_fin_option_sum_eq {V : Type*} :
    ∀ (d : ℕ) (m : V →₀ ℕ), m.sum (fun _ e => e) ≤ d →
      ∃ g : Fin d → Option V,
        (∑ i : Fin d, match g i with | none => (0 : V →₀ ℕ) | some v => Finsupp.single v 1) =
          m := by
  classical
  intro d
  induction d with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by
      ext v
      change m v = 0
      by_contra hne
      have hv : v ∈ m.support := Finsupp.mem_support_iff.mpr hne
      have hle : m v ≤ m.sum (fun _ e => e) :=
        Finset.single_le_sum (f := fun w => m w) (fun _ _ => Nat.zero_le _) hv
      omega
    exact ⟨Fin.elim0, by simp [hm0]⟩
  | succ d ih =>
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨fun _ => none, by simp⟩
    · have hsupp : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm0
      rcases hsupp with ⟨v₀, hv₀⟩
      have hv₀_pos : 0 < m v₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv₀)
      let m' : V →₀ ℕ := m - Finsupp.single v₀ 1
      have hm_eq : m' + Finsupp.single v₀ 1 = m := by
        ext v
        simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hv : v = v₀
        · subst hv; simp; omega
        · simp [Ne.symm hv]
      have hm'_sum : m'.sum (fun _ e => e) ≤ d := by
        have hadd : (m' + Finsupp.single v₀ 1).sum (fun _ e => e) =
            m'.sum (fun _ e => e) + 1 := by
          rw [Finsupp.sum_add_index']
          · simp
          · intro _; rfl
          · intro _ _ _; rfl
        rw [hm_eq] at hadd
        omega
      obtain ⟨g, hg⟩ := ih m' hm'_sum
      refine ⟨Fin.snoc g (some v₀), ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hg, hm_eq]

/-- Every multivariate polynomial of total degree `≤ d` over a finite variable set `V` has at most
`(|V| + 1) ^ d` monomials in its support. -/
public theorem card_support_le_of_totalDegree_le {V R : Type*} [Fintype V]
    [CommSemiring R] (p : MvPolynomial V R) {d : ℕ} (hd : p.totalDegree ≤ d) :
    p.support.card ≤ (Fintype.card V + 1) ^ d := by
  classical
  let f : (Fin d → Option V) → (V →₀ ℕ) := fun g =>
    ∑ i : Fin d, match g i with | none => 0 | some v => Finsupp.single v 1
  have hsub : p.support ⊆ Finset.univ.image f := by
    intro m hm
    have hmsum : m.sum (fun _ e => e) ≤ d := le_trans (MvPolynomial.le_totalDegree hm) hd
    obtain ⟨g, hg⟩ := exists_fin_option_sum_eq d m hmsum
    exact Finset.mem_image.mpr ⟨g, Finset.mem_univ g, hg⟩
  calc p.support.card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d → Option V)).card := Finset.card_image_le
    _ = (Fintype.card V + 1) ^ d := by simp [Fintype.card_option]

/-- Any real Sherali–Adams refutation of degree `d` and coefficient bound `B` satisfies
`1 + J(x) ≤ |φ| · (|V| + 1)^d · B` at every Boolean assignment `x`. -/
public theorem sa_rhs_le_of_hasCoeffBound {V : Type*} [Fintype V]
    {φ : CNF V} {d : ℕ} {B : ℝ} (π : SARefutation φ) (hd : π.HasDegree d)
    (hB : π.HasCoeffBound B) (x : V → Bool) :
    1 + π.junta.eval x ≤ (φ.length : ℝ) * ((Fintype.card V + 1 : ℝ) ^ d) * B := by
  classical
  have hBnn : 0 ≤ B := le_trans (abs_nonneg _) (hB.1 ⟨0, by
    by_contra h0
    have hlen : φ.length = 0 := by omega
    have href := π.refutes x
    have hJ := π.junta.eval_nonneg x
    have hemp : IsEmpty (Fin φ.length) := by rw [hlen]; infer_instance
    rw [Finset.sum_eq_zero (fun i _ => hemp.elim i)] at href
    linarith⟩ 0)
  rw [← π.refutes x]
  have hterm : ∀ i : Fin φ.length,
      MvPolynomial.eval (bitPoint x) (π.poly i * (φ.get i).toBoolPoly ℝ) ≤
        ((Fintype.card V + 1 : ℝ) ^ d) * B := by
    intro i
    rw [map_mul, Clause.eval_toBoolPoly]
    by_cases hsat : (φ.get i).eval x = true
    · simp only [hsat, ↓reduceIte, mul_zero]
      positivity
    · have hsatf : (φ.get i).eval x = false := Bool.eq_false_iff.mpr hsat
      simp only [hsatf, Bool.false_eq_true, ↓reduceIte, mul_one]
      by_cases h0 : π.poly i = 0
      · simp only [h0, map_zero]
        positivity
      · have hdeg_p : (π.poly i).totalDegree ≤ d := by
          have := hd.1 i h0; omega
        rw [MvPolynomial.eval_eq]
        have h1 :
            (∑ m ∈ (π.poly i).support,
              (π.poly i).coeff m * ∏ v ∈ m.support, bitPoint x v ^ m v) ≤
            ∑ m ∈ (π.poly i).support, B := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hprod_nn_le :
              (0 : ℝ) ≤ (∏ v ∈ m.support, (bitPoint x v : ℝ) ^ m v) ∧
              (∏ v ∈ m.support, (bitPoint x v : ℝ) ^ m v) ≤ 1 := by
            induction m.support using Finset.induction_on with
            | empty => simp
            | insert v s hv ih =>
              rw [Finset.prod_insert hv]
              have hv0 : (0 : ℝ) ≤ (bitPoint x v : ℝ) ^ m v := by
                unfold bitPoint bitVal; cases x v <;> positivity
              have hv1 : (bitPoint x v : ℝ) ^ m v ≤ 1 := by
                unfold bitPoint bitVal
                cases x v
                · by_cases hmv : m v = 0 <;> simp [hmv]
                · simp
              exact ⟨mul_nonneg hv0 ih.1,
                le_trans (mul_le_mul hv1 ih.2 ih.1 zero_le_one) (by norm_num)⟩
          have hprod_le := hprod_nn_le.2
          have hprod_nn := hprod_nn_le.1
          calc (π.poly i).coeff m * ∏ v ∈ m.support, (bitPoint x v : ℝ) ^ m v
              ≤ |(π.poly i).coeff m| * ∏ v ∈ m.support, (bitPoint x v : ℝ) ^ m v :=
                mul_le_mul_of_nonneg_right (le_abs_self _) hprod_nn
            _ ≤ B * 1 := mul_le_mul (hB.1 i m) hprod_le hprod_nn hBnn
            _ = B := mul_one B
        have hcard : ((π.poly i).support.card : ℝ) ≤ (Fintype.card V + 1 : ℝ) ^ d := by
          exact_mod_cast card_support_le_of_totalDegree_le (π.poly i) hdeg_p
        calc _ ≤ ∑ _m ∈ (π.poly i).support, B := h1
          _ = ((π.poly i).support.card : ℝ) * B := by simp
          _ ≤ ((Fintype.card V + 1 : ℝ) ^ d) * B := mul_le_mul_of_nonneg_right hcard hBnn
  calc (∑ i : Fin φ.length, MvPolynomial.eval (bitPoint x) (π.poly i * (φ.get i).toBoolPoly ℝ))
      ≤ ∑ _i : Fin φ.length, ((Fintype.card V + 1 : ℝ) ^ d) * B :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (φ.length : ℝ) * (((Fintype.card V + 1 : ℝ) ^ d) * B) := by simp
    _ = (φ.length : ℝ) * ((Fintype.card V + 1 : ℝ) ^ d) * B := by ring

/-! ## Step 1: Preprocessing real SA refutations of `sodCNF (n * n)` -/

/-- Boolean evaluation of a term (conjunction of literals). -/
@[expose] public def evalTermBool {V : Type*} (t : List (Literal V)) (x : V → Bool) : Bool :=
  decide (∀ l ∈ t, Literal.eval x l = true)

/-- Polynomial representation of a conjunction of literals over `ℝ`. -/
public noncomputable def termMvPoly {V : Type*} : List (Literal V) → MvPolynomial V ℝ
  | [] => 1
  | l :: ls => (if l.2 then MvPolynomial.X l.1 else 1 - MvPolynomial.X l.1) * termMvPoly ls

public theorem eval_termMvPoly {V : Type*} (t : List (Literal V)) (x : V → Bool) :
    MvPolynomial.eval (bitPoint x) (termMvPoly t) =
      if ∀ l ∈ t, Literal.eval x l = true then 1 else 0 := by
  induction t with
  | nil => simp [termMvPoly]
  | cons l ls ih =>
    simp only [termMvPoly, map_mul, ih, List.mem_cons, forall_eq_or_imp]
    have hlit :
        MvPolynomial.eval (bitPoint x)
          (if l.2 then MvPolynomial.X l.1 else (1 - MvPolynomial.X l.1 : MvPolynomial V ℝ)) =
        if Literal.eval x l = true then 1 else 0 := by
      cases hb : l.2 <;> cases hx : x l.1 <;> simp [Literal.eval, bitPoint, bitVal, hb, hx]
    rw [hlit]
    by_cases hl : Literal.eval x l = true
    · by_cases hls : ∀ l' ∈ ls, Literal.eval x l' = true
      · rw [ite_eq_left_iff.mpr (fun h => (h hl).elim),
          ite_eq_left_iff.mpr (fun h => (h hls).elim),
          ite_eq_left_iff.mpr (fun h => (h ⟨hl, hls⟩).elim), mul_one]
      · rw [ite_eq_left_iff.mpr (fun h => (h hl).elim),
          ite_eq_right_iff.mpr (fun h => (hls h).elim),
          ite_eq_right_iff.mpr (fun h => (hls h.2).elim), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h => (hl h).elim), zero_mul,
        ite_eq_right_iff.mpr (fun h => (hl h.1).elim)]

public theorem totalDegree_termMvPoly_le {V : Type*} (t : List (Literal V)) :
    (termMvPoly t).totalDegree ≤ t.length := by
  induction t with
  | nil => simp [termMvPoly]
  | cons l ls ih =>
    simp only [termMvPoly, List.length_cons]
    have h1 := MvPolynomial.totalDegree_mul
      (if l.2 then MvPolynomial.X l.1 else (1 - MvPolynomial.X l.1 : MvPolynomial V ℝ))
      (termMvPoly ls)
    have hlit :
        (if l.2 then MvPolynomial.X l.1
          else (1 - MvPolynomial.X l.1 : MvPolynomial V ℝ)).totalDegree ≤ 1 := by
      have hX : (MvPolynomial.X l.1 : MvPolynomial V ℝ).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      split_ifs
      · exact hX
      · exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) hX)
    omega

/-- Consistency of a term: no variable appears with both polarities. -/
@[expose] public def TermConsistent {V : Type*} (t : List (Literal V)) : Prop :=
  ∀ v : V, ¬ ((v, true) ∈ t ∧ (v, false) ∈ t)

/-- Split a term `t` over a list of variables `vars`, expanding `t = t · x_v + t · ¬x_v` for each
variable `v ∈ vars` not yet mentioned in `t`. -/
public def splitOnVars {V : Type*} [DecidableEq V] :
    List V → List (Literal V) → List (List (Literal V))
  | [], t => [t]
  | v :: vs, t =>
    if (v, true) ∈ t ∨ (v, false) ∈ t then splitOnVars vs t
    else splitOnVars vs ((v, true) :: t) ++ splitOnVars vs ((v, false) :: t)

private theorem eval_splitOnVars {V : Type*} [DecidableEq V] (vars : List V)
    (t : List (Literal V)) (x : V → Bool) :
    ((splitOnVars vars t).map fun t' =>
      if ∀ l ∈ t', Literal.eval x l = true then (1 : ℝ) else 0).sum =
    if ∀ l ∈ t, Literal.eval x l = true then 1 else 0 := by
  induction vars generalizing t with
  | nil => simp [splitOnVars]
  | cons v vs ih =>
    unfold splitOnVars
    by_cases hv : (v, true) ∈ t ∨ (v, false) ∈ t
    · simp only [hv, ↓reduceIte]; exact ih t
    · simp only [hv, ↓reduceIte, List.map_append, List.sum_append, ih]
      simp only [List.mem_cons, forall_eq_or_imp]
      have hlit_t : Literal.eval x (v, true) = x v := by simp [Literal.eval]
      have hlit_f : Literal.eval x (v, false) = !x v := by simp [Literal.eval]
      rw [hlit_t, hlit_f]
      by_cases ht : ∀ l ∈ t, Literal.eval x l = true
      · cases hx : x v
        · rw [ite_eq_right_iff.mpr (fun h => by have := h.1; simp at this),
            ite_eq_left_iff.mpr (fun h => (h ⟨by simp, ht⟩).elim),
            ite_eq_left_iff.mpr (fun h => (h ht).elim)]; ring
        · rw [ite_eq_left_iff.mpr (fun h => (h ⟨by simp, ht⟩).elim),
            ite_eq_right_iff.mpr (fun h => by have := h.1; simp at this),
            ite_eq_left_iff.mpr (fun h => (h ht).elim)]; ring
      · rw [ite_eq_right_iff.mpr (fun h => (ht h.2).elim),
          ite_eq_right_iff.mpr (fun h => (ht h.2).elim),
          ite_eq_right_iff.mpr (fun h => (ht h).elim)]; ring

private theorem mem_splitOnVars_props {V : Type*} [DecidableEq V] (vars : List V)
    (t : List (Literal V)) (hnd : t.Nodup) (hcons : TermConsistent t)
    {t' : List (Literal V)} (ht' : t' ∈ splitOnVars vars t) :
    t'.Nodup ∧ TermConsistent t' ∧ (∀ l ∈ t, l ∈ t') ∧
    (∀ l ∈ t', l ∈ t ∨ l.1 ∈ vars) ∧
    (∀ v ∈ vars, (v, true) ∈ t' ∨ (v, false) ∈ t') ∧
    t'.length ≤ t.length + vars.length := by
  induction vars generalizing t with
  | nil =>
    simp only [splitOnVars, List.mem_singleton] at ht'
    subst ht'
    exact ⟨hnd, hcons, fun _ h => h, fun _ h => Or.inl h, by simp, by simp⟩
  | cons v vs ih =>
    unfold splitOnVars at ht'
    by_cases hv : (v, true) ∈ t ∨ (v, false) ∈ t
    · simp only [hv, ↓reduceIte] at ht'
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih t hnd hcons ht'
      refine ⟨h1, h2, h3, fun l hl => ?_, fun w hw => ?_, by simp; omega⟩
      · rcases h4 l hl with hlt | hlv
        · exact Or.inl hlt
        · exact Or.inr (List.mem_cons_of_mem v hlv)
      · rcases List.mem_cons.mp hw with rfl | hw
        · rcases hv with h | h
          · exact Or.inl (h3 _ h)
          · exact Or.inr (h3 _ h)
        · exact h5 w hw
    · simp only [hv, ↓reduceIte, List.mem_append] at ht'
      push Not at hv
      have hbranch : ∀ b : Bool,
          ((v, b) :: t).Nodup ∧ TermConsistent ((v, b) :: t) := by
        intro b
        refine ⟨List.nodup_cons.mpr ⟨by cases b <;> simp [hv.1, hv.2], hnd⟩, ?_⟩
        intro w ⟨hwt, hwf⟩
        simp only [List.mem_cons, Prod.mk.injEq] at hwt hwf
        rcases hwt with ⟨rfl, hb⟩ | hwt <;> rcases hwf with ⟨hvw, hb'⟩ | hwf
        · cases b <;> simp_all
        · exact hv.2 hwf
        · subst hvw; exact hv.1 hwt
        · exact hcons w ⟨hwt, hwf⟩
      rcases ht' with ht' | ht'
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
          ih ((v, true) :: t) (hbranch true).1 (hbranch true).2 ht'
        refine ⟨h1, h2, fun l hl => h3 l (List.mem_cons_of_mem _ hl), fun l hl => ?_,
          fun w hw => ?_, by simp at h6 ⊢; omega⟩
        · rcases h4 l hl with hlt | hlv
          · rcases List.mem_cons.mp hlt with rfl | hlt
            · exact Or.inr List.mem_cons_self
            · exact Or.inl hlt
          · exact Or.inr (List.mem_cons_of_mem v hlv)
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact Or.inl (h3 _ List.mem_cons_self)
          · exact h5 w hw
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
          ih ((v, false) :: t) (hbranch false).1 (hbranch false).2 ht'
        refine ⟨h1, h2, fun l hl => h3 l (List.mem_cons_of_mem _ hl), fun l hl => ?_,
          fun w hw => ?_, by simp at h6 ⊢; omega⟩
        · rcases h4 l hl with hlt | hlv
          · rcases List.mem_cons.mp hlt with rfl | hlt
            · exact Or.inr List.mem_cons_self
            · exact Or.inl hlt
          · exact Or.inr (List.mem_cons_of_mem v hlv)
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact Or.inr (h3 _ List.mem_cons_self)
          · exact h5 w hw

/-- All `ptrBits N` variables belonging to grid node `u` in `SoDVar N`. -/
@[expose] public def sodNodeVars {N : ℕ} (u : Fin N × Fin N) : List (SoDVar N) :=
  (List.finRange (ptrBits N)).map (sodSuccVar u)

/-- Grid nodes touched by a term `t` over `SoDVar N`. -/
public def termNodes {N : ℕ} (t : List (Literal (SoDVar N))) : Finset (Fin N × Fin N) :=
  (t.map fun l => l.1.1).toFinset

public theorem mem_termNodes_iff {N : ℕ} {t : List (Literal (SoDVar N))} {u : Fin N × Fin N} :
    u ∈ termNodes t ↔ ∃ l ∈ t, l.1.1 = u := by
  simp [termNodes]

/-- Node-aligned property: for every node `u` touched by `t`, every bit of `u` is read by `t`. -/
@[expose] public def TermNodeAligned {N : ℕ} (t : List (Literal (SoDVar N))) : Prop :=
  ∀ u ∈ termNodes t, ∀ s : Fin (ptrBits N),
    (sodSuccVar u s, true) ∈ t ∨ (sodSuccVar u s, false) ∈ t

/-- Decode the successor pointer of node `u` directly from a node-aligned consistent term `t`. -/
@[expose] public def termDecodeSucc {N : ℕ} (t : List (Literal (SoDVar N))) (u : Fin N × Fin N) :
    Option (Fin N) :=
  decodeOpt N (fun s => decide ((sodSuccVar u s, true) ∈ t))

public theorem termDecodeSucc_eq_sodSucc {N : ℕ} {t : List (Literal (SoDVar N))}
    (hcons : TermConsistent t) (halign : TermNodeAligned t)
    {u : Fin N × Fin N} (hu : u ∈ termNodes t) {x : SoDVar N → Bool}
    (htx : ∀ l ∈ t, Literal.eval x l = true) :
    termDecodeSucc t u = sodSucc x u := by
  simp only [termDecodeSucc, sodSucc_eq_decodeOpt]
  congr 1
  funext s
  rcases halign u hu s with ht | hf
  · have hx := htx _ ht
    simp only [Literal.eval, sodSuccVar_apply] at hx
    rw [decide_eq_true ht]
    exact hx.symm
  · have hx := htx _ hf
    have hnot : (sodSuccVar u s, true) ∉ t := fun ht => hcons (sodSuccVar u s) ⟨ht, hf⟩
    simp only [Literal.eval, sodSuccVar_apply, beq_false, Bool.not_eq_true'] at hx
    rw [decide_eq_false hnot]
    exact hx.symm

/-- Curious property on `n × n` subgrids of `(n * n) × (n * n)`: if `t` touches a node `u = (r, c)`
on the last row of a subgrid (`r % n = n - 1` and `r + 1 < n * n`) with non-null successor
`some k`, then `t` also touches `(r + 1, k)`. -/
@[expose] public def TermCurious (n : ℕ) (t : List (Literal (SoDVar (n * n)))) : Prop :=
  ∀ (u : Fin (n * n) × Fin (n * n)), u ∈ termNodes t →
    u.1.val % n = n - 1 → ∀ (hr : u.1.val + 1 < n * n) (k : Fin (n * n)),
      termDecodeSucc t u = some k → (⟨u.1.val + 1, hr⟩, k) ∈ termNodes t

/-- Syntactic non-witnessing property: `t` does not falsify any clause of `sodCNF N`. -/
@[expose] public def TermNonWitnessing {N : ℕ} [NeZero N] (t : List (Literal (SoDVar N))) : Prop :=
  ∀ idx : Fin (sodCNF N).length, ¬ ∀ l ∈ (sodCNF N).get idx, l.negate ∈ t

/-- Every clause of `sodCNF N` has no duplicate literals. -/
private theorem nodup_mem_sodCNF (N : ℕ) [NeZero N] {c : Clause (SoDVar N)} (hc : c ∈ sodCNF N) :
    c.Nodup := by
  have hbn_nd : ∀ (u : Fin N × Fin N) (w : ℕ), (blockNeClause (sodSuccVar u) w).Nodup := by
    intro u w
    simp only [blockNeClause_eq_map]
    refine (List.nodup_finRange (ptrBits N)).map ?_
    intro t₁ t₂ heq
    have h1 := (Prod.mk.inj heq).1
    exact (Prod.mk.inj h1).2
  simp only [sodCNF_eq_append] at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc
  rcases hc with (⟨w, _, rfl⟩ | ⟨j, k, rfl⟩) | ⟨i, hi⟩
  · exact hbn_nd _ _
  · exact hbn_nd _ _
  · split_ifs at hi with hlt
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hi
      rcases hi with ⟨j, k, w, _, rfl⟩
      rw [List.nodup_append]
      refine ⟨hbn_nd _ _, hbn_nd _ _, ?_⟩
      intro l₁ hl₁ l₂ hl₂ heq
      subst heq
      simp only [blockNeClause_eq_map, List.mem_map, List.mem_finRange, true_and] at hl₁ hl₂
      rcases hl₁ with ⟨t₁, ht₁⟩
      rcases hl₂ with ⟨t₂, ht₂⟩
      have hvar := (Prod.mk.inj (ht₁.trans ht₂.symm)).1
      have hrow := congrArg (fun v : SoDVar N => v.1.1.val) hvar
      simp only [sodSuccVar_apply] at hrow
      omega
    · simp at hi

/-- Structured preprocessed real Sherali–Adams refutation of `sodCNF (n * n)`. -/
public structure PreprocessedSA (n : ℕ) [NeZero n] where
  /-- Clause multiplier polynomials. -/
  poly : Fin (sodCNF (n * n)).length → MvPolynomial (SoDVar (n * n)) ℝ
  /-- Preprocessed conical junta with curious, node-aligned, non-witnessing terms. -/
  junta : ConicalJunta (SoDVar (n * n))
  /-- Degree upper bound on the refutation. -/
  deg : ℕ
  /-- Upper bound on the number of grid nodes touched by each junta term. -/
  maxNodes : ℕ
  /-- Refutation identity on all Boolean assignments. -/
  refutes : ∀ x : SoDVar (n * n) → Bool,
    (∑ idx : Fin (sodCNF (n * n)).length,
      MvPolynomial.eval (bitPoint x) (poly idx * ((sodCNF (n * n)).get idx).toBoolPoly ℝ)) =
      1 + junta.eval x
  polyDeg : ∀ idx : Fin (sodCNF (n * n)).length,
    poly idx ≠ 0 → (poly idx).totalDegree + ((sodCNF (n * n)).get idx).length ≤ deg
  termProps : ∀ p ∈ junta.terms,
    p.2.Nodup ∧ TermConsistent p.2 ∧ TermNodeAligned p.2 ∧ TermCurious n p.2 ∧
    TermNonWitnessing p.2 ∧ (termNodes p.2).card ≤ maxNodes

private theorem sum_filter_option_eq {α : Type*} {m : ℕ} (L : List α)
    (f : α → Option (Fin m)) (g : α → ℝ) (hsome : ∀ a ∈ L, (f a).isSome = true) :
    (∑ idx : Fin m, ((L.filter fun a => f a == some idx).map g).sum) = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha := hsome a List.mem_cons_self
    cases hfa : f a with
    | none => simp [hfa] at ha
    | some idx₀ =>
      have hih := ih (fun x hx => hsome x (List.mem_cons_of_mem a hx))
      have hsplit : ∀ idx : Fin m,
          (((a :: tl).filter fun x => f x == some idx).map g).sum =
          (if idx = idx₀ then g a else 0) +
            ((tl.filter fun x => f x == some idx).map g).sum := by
        intro idx
        rw [List.filter_cons, hfa]
        by_cases heq : idx = idx₀
        · subst heq; simp
        · have hne : (some idx₀ == some idx) = false := by
            simp [beq_eq_false_iff_ne, Ne.symm heq]
          simp [hne, heq]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ idx₀ (fun _ => g a)]
      simp [hih]

public theorem sum_filter_not_add_filter {α : Type*} (L : List α) (p : α → Bool) (g : α → ℝ) :
    ((L.filter fun a => !p a).map g).sum + ((L.filter p).map g).sum = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.filter_cons, List.filter_cons]
    cases hpa : p a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.sum_cons] <;> linarith

private theorem totalDegree_list_sum_le {V R : Type*} [CommSemiring R]
    (L : List (MvPolynomial V R)) (D : ℕ) (hL : ∀ p ∈ L, p.totalDegree ≤ D) :
    L.sum.totalDegree ≤ D := by
  induction L with
  | nil => simp
  | cons p tl ih =>
    simp only [List.sum_cons]
    exact le_trans (MvPolynomial.totalDegree_add p tl.sum)
      (max_le (hL p List.mem_cons_self) (ih fun q hq => hL q (List.mem_cons_of_mem p hq)))

private def alignTerm (n : ℕ) (t : List (Literal (SoDVar (n * n)))) :
    List (List (Literal (SoDVar (n * n)))) :=
  let us := (t.map fun l => l.1.1).dedup
  splitOnVars (us.flatMap sodNodeVars) t

private def curiousTerm (n : ℕ) (t : List (Literal (SoDVar (n * n)))) :
    List (List (Literal (SoDVar (n * n)))) :=
  let us := (t.map fun l => l.1.1).dedup
  let succs : List (Fin (n * n) × Fin (n * n)) := us.filterMap fun u =>
    if h : u.1.val % n = n - 1 ∧ u.1.val + 1 < n * n then
      match termDecodeSucc t u with
      | none => none
      | some k => some ((⟨u.1.val + 1, h.2⟩ : Fin (n * n)), k)
    else none
  splitOnVars (succs.flatMap sodNodeVars) t

private def expandTerm (n : ℕ) (t : List (Literal (SoDVar (n * n)))) :
    List (List (Literal (SoDVar (n * n)))) :=
  let td := t.dedup
  if ∀ l ∈ td, l.negate ∉ td then
    (alignTerm n td).flatMap (curiousTerm n)
  else []

private theorem eval_expandTerm (n : ℕ) (t : List (Literal (SoDVar (n * n))))
    (x : SoDVar (n * n) → Bool) :
    ((expandTerm n t).map fun t' =>
      if ∀ l ∈ t', Literal.eval x l = true then (1 : ℝ) else 0).sum =
    if ∀ l ∈ t, Literal.eval x l = true then 1 else 0 := by
  unfold expandTerm
  dsimp +zeta only
  have hdedup_iff : (∀ l ∈ t.dedup, Literal.eval x l = true) ↔
      (∀ l ∈ t, Literal.eval x l = true) := by
    simp [List.mem_dedup]
  have hite_eq : ∀ (s : List (Literal (SoDVar (n * n)))),
      @ite ℝ (∀ l ∈ s, Literal.eval x l = true) Fintype.decidableForallFintype 1 0 =
      @ite ℝ (∀ l ∈ s, Literal.eval x l = true)
        (List.decidableBAll (fun l => Literal.eval x l = true) s) 1 0 := fun s => by
    split_ifs <;> rfl
  simp_rw [hite_eq]
  by_cases hcons : ∀ l ∈ t.dedup, l.negate ∉ t.dedup
  · rw [ite_eq_left_iff.mpr (fun hn => (hn hcons).elim)]
    rw [List.map_flatMap, list_sum_flatMap]
    have hinner :
        (((alignTerm n t.dedup).map fun t1 =>
          ((curiousTerm n t1).map fun t2 =>
            @ite ℝ (∀ l ∈ t2, Literal.eval x l = true)
              (List.decidableBAll (fun l => Literal.eval x l = true) t2) 1 0).sum).sum) =
        ((alignTerm n t.dedup).map fun t1 =>
          @ite ℝ (∀ l ∈ t1, Literal.eval x l = true)
            (List.decidableBAll (fun l => Literal.eval x l = true) t1) 1 0).sum := by
      congr 1
      refine List.map_congr_left fun t1 _ => ?_
      unfold curiousTerm
      exact eval_splitOnVars _ t1 x
    rw [hinner]
    unfold alignTerm
    rw [eval_splitOnVars]
    split_ifs with h1 h2 h3
    · rfl
    · exact (h2 (hdedup_iff.mp h1)).elim
    · exact (h1 (hdedup_iff.mpr h3)).elim
    · rfl
  · rw [ite_eq_right_iff.mpr (fun hp => (hcons hp).elim), List.map_nil, List.sum_nil]
    push Not at hcons
    rcases hcons with ⟨l, hl, hneg⟩
    have hnot : ¬ ∀ l' ∈ t, Literal.eval x l' = true := by
      intro hall
      have h1 := hall l (List.mem_dedup.mp hl)
      have h2 := hall l.negate (List.mem_dedup.mp hneg)
      rw [Literal.eval_negate, h1] at h2
      simp at h2
    have hite : ∀ (inst : Decidable (∀ l ∈ t, Literal.eval x l = true)),
        (0 : ℝ) = @ite ℝ _ inst 1 0 := fun inst => by
      cases inst with
      | isTrue h => exact (hnot h).elim
      | isFalse _ => rfl
    exact hite _

private theorem expandTerm_props {n d : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    (t : List (Literal (SoDVar (n * n)))) (htd : t.length ≤ d)
    {t' : List (Literal (SoDVar (n * n)))} (ht' : t' ∈ expandTerm n t) :
    t'.Nodup ∧ TermConsistent t' ∧ TermNodeAligned t' ∧ TermCurious n t' ∧
    (termNodes t').card ≤ 2 * d ∧ t'.length ≤ 2 * d * ptrBits (n * n) := by
  classical
  let N := n * n
  let b := ptrBits N
  have : NeZero N := ⟨by have := NeZero.ne n; positivity⟩
  unfold expandTerm at ht'
  dsimp only at ht'
  split_ifs at ht' with hcons
  · rw [List.mem_flatMap] at ht'
    rcases ht' with ⟨t1, ht1, ht2⟩
    have hcons_td : TermConsistent t.dedup := by
      intro v ⟨htv, hfv⟩
      exact hcons (v, true) htv hfv
    have hnd_td : t.dedup.Nodup := List.nodup_dedup t
    have hlen_td : t.dedup.length ≤ d :=
      le_trans (List.Sublist.length_le (List.dedup_sublist t)) htd
    set us1 := (t.dedup.map fun l => l.1.1).dedup
    have hus1_len : us1.length ≤ d := by
      calc us1.length ≤ (t.dedup.map fun l => l.1.1).length :=
            List.Sublist.length_le (List.dedup_sublist _)
        _ = t.dedup.length := List.length_map _
        _ ≤ d := hlen_td
    unfold alignTerm at ht1
    obtain ⟨hnd1, hcons1, hsub1, hmem1, hcov1, _⟩ :=
      mem_splitOnVars_props (us1.flatMap sodNodeVars) t.dedup hnd_td hcons_td ht1
    have hnodes1 : ∀ u, u ∈ termNodes t1 ↔ u ∈ us1 := by
      intro u
      simp only [termNodes, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨l, hl, rfl⟩
        rcases hmem1 l hl with hltd | hlvar
        · exact List.mem_dedup.mpr (List.mem_map.mpr ⟨l, hltd, rfl⟩)
        · simp only [List.mem_flatMap, sodNodeVars, List.mem_map, List.mem_finRange,
            true_and] at hlvar
          rcases hlvar with ⟨u', hu', s, hs⟩
          have : u' = l.1.1 := congrArg Prod.fst hs
          exact this ▸ hu'
      · intro hu
        have hmem_var : sodSuccVar u ⟨0, Nat.clog_pos (by decide) (by
            have := NeZero.ne N; omega)⟩ ∈ us1.flatMap sodNodeVars := by
          rw [List.mem_flatMap]
          exact ⟨u, hu, List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩⟩
        rcases hcov1 _ hmem_var with ht_in | hf_in
        · exact ⟨_, ht_in, rfl⟩
        · exact ⟨_, hf_in, rfl⟩
    have halign1 : TermNodeAligned t1 := by
      intro u hu s
      have hu1 : u ∈ us1 := (hnodes1 u).mp hu
      refine hcov1 (sodSuccVar u s) ?_
      rw [List.mem_flatMap]
      exact ⟨u, hu1, List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩⟩
    have hlen1_le : t1.length ≤ d * b := by
      have hinj : Set.InjOn Prod.fst (t1.toFinset : Set (Literal (SoDVar N))) := by
        intro l₁ hl₁ l₂ hl₂ heq
        rw [Finset.mem_coe, List.mem_toFinset] at hl₁ hl₂
        rcases l₁ with ⟨v₁, b₁⟩; rcases l₂ with ⟨v₂, b₂⟩
        dsimp at heq; subst heq
        cases b₁ <;> cases b₂
        · rfl
        · exact (hcons1 v₁ ⟨hl₂, hl₁⟩).elim
        · exact (hcons1 v₁ ⟨hl₁, hl₂⟩).elim
        · rfl
      have himg_sub : t1.toFinset.image Prod.fst ⊆
          (termNodes t1).biUnion (fun u => Finset.univ.image (sodSuccVar u)) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
        rw [List.mem_toFinset] at hl
        rw [Finset.mem_biUnion]
        exact ⟨l.1.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩),
          Finset.mem_image.mpr ⟨l.1.2, Finset.mem_univ _, rfl⟩⟩
      have hcard_nodes : (termNodes t1).card ≤ d := by
        have hsub_u : termNodes t1 ⊆ us1.toFinset := fun u hu =>
          List.mem_toFinset.mpr ((hnodes1 u).mp hu)
        calc (termNodes t1).card ≤ us1.toFinset.card := Finset.card_le_card hsub_u
          _ ≤ us1.length := List.toFinset_card_le us1
          _ ≤ d := hus1_len
      calc t1.length = t1.toFinset.card := (List.toFinset_card_of_nodup hnd1).symm
        _ = (t1.toFinset.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((termNodes t1).biUnion (fun u => Finset.univ.image (sodSuccVar u))).card :=
            Finset.card_le_card himg_sub
        _ ≤ ∑ u ∈ termNodes t1, (Finset.univ.image (sodSuccVar u)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ termNodes t1, b := Finset.sum_le_sum fun u _ => by
            calc (Finset.univ.image (sodSuccVar u)).card ≤
                  (Finset.univ : Finset (Fin b)).card := Finset.card_image_le
              _ = b := by simp
        _ = (termNodes t1).card * b := by simp
        _ ≤ d * b := Nat.mul_le_mul_right b hcard_nodes
    set us2 := (t1.map fun l => l.1.1).dedup
    set succs := us2.filterMap fun u =>
      if h : u.1.val % n = n - 1 ∧ u.1.val + 1 < N then
        match termDecodeSucc t1 u with
        | none => none
        | some k => some ((⟨u.1.val + 1, h.2⟩ : Fin N), k)
      else none
    have hus2_len : us2.length ≤ d := by
      have heq_set : us2.toFinset = termNodes t1 := by
        ext u; simp [us2, termNodes]
      have hcard_nodes : (termNodes t1).card ≤ d := by
        have hsub_u : termNodes t1 ⊆ us1.toFinset := fun u hu =>
          List.mem_toFinset.mpr ((hnodes1 u).mp hu)
        exact le_trans (Finset.card_le_card hsub_u)
          (le_trans (List.toFinset_card_le us1) hus1_len)
      rw [← List.toFinset_card_of_nodup (List.nodup_dedup _), heq_set]
      exact hcard_nodes
    have hsuccs_len : succs.length ≤ d :=
      le_trans (List.length_filterMap_le _ _) hus2_len
    unfold curiousTerm at ht2
    dsimp only at ht2
    obtain ⟨hnd2, hcons2, hsub2, hmem2, hcov2, hlen2⟩ :=
      mem_splitOnVars_props (succs.flatMap sodNodeVars) t1 hnd1 hcons1 ht2
    have hnodes2_sub : termNodes t' ⊆ termNodes t1 ∪ succs.toFinset := by
      intro u hu
      simp only [termNodes, List.mem_toFinset, List.mem_map] at hu
      rcases hu with ⟨l, hl, rfl⟩
      rcases hmem2 l hl with hlt1 | hlvar
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hlt1, rfl⟩))
      · simp only [List.mem_flatMap, sodNodeVars, List.mem_map, List.mem_finRange,
          true_and] at hlvar
        rcases hlvar with ⟨u', hu', s, hs⟩
        have : u' = l.1.1 := congrArg Prod.fst hs
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr (this ▸ hu'))
    have halign2 : TermNodeAligned t' := by
      intro u hu s
      rcases Finset.mem_union.mp (hnodes2_sub hu) with hu1 | hus
      · rcases halign1 u hu1 s with h | h
        · exact Or.inl (hsub2 _ h)
        · exact Or.inr (hsub2 _ h)
      · refine hcov2 (sodSuccVar u s) ?_
        rw [List.mem_flatMap]
        exact ⟨u, List.mem_toFinset.mp hus, List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩⟩
    have hcur2 : TermCurious n t' := by
      intro u hu hmod hr k hdec
      rcases Finset.mem_union.mp (hnodes2_sub hu) with hu1 | hus
      · have hdec1 : termDecodeSucc t1 u = some k := by
          rw [← hdec]
          unfold termDecodeSucc
          congr 1; funext s
          by_cases h1 : (sodSuccVar u s, true) ∈ t1
          · rw [decide_eq_true h1, decide_eq_true (hsub2 _ h1)]
          · rcases halign1 u hu1 s with ht | hf
            · exact (h1 ht).elim
            · have hf2 := hsub2 _ hf
              have hnot2 : (sodSuccVar u s, true) ∉ t' := fun ht2 =>
                hcons2 _ ⟨ht2, hf2⟩
              rw [decide_eq_false h1, decide_eq_false hnot2]
        have hsucc_mem : (⟨u.1.val + 1, hr⟩, k) ∈ succs := by
          rw [List.mem_filterMap]
          refine ⟨u, List.mem_dedup.mpr (List.mem_toFinset.mp hu1), ?_⟩
          have hcond : u.1.val % n = n - 1 ∧ u.1.val + 1 < N := ⟨hmod, hr⟩
          rw [dite_eq_left hcond, hdec1]
        have hv_mem : sodSuccVar (⟨u.1.val + 1, hr⟩, k)
            ⟨0, Nat.clog_pos (by decide) (by have := NeZero.ne N; omega)⟩ ∈
            succs.flatMap sodNodeVars := by
          rw [List.mem_flatMap]
          exact ⟨_, hsucc_mem, List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩⟩
        rcases hcov2 _ hv_mem with ht_in | hf_in
        · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, ht_in, rfl⟩)
        · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hf_in, rfl⟩)
      · exfalso
        have hus' := List.mem_toFinset.mp hus
        rw [List.mem_filterMap] at hus'
        rcases hus' with ⟨u₀, _, hopt⟩
        split_ifs at hopt with hc
        cases hds : termDecodeSucc t1 u₀ with
        | none => simp [hds] at hopt
        | some k₀ =>
          rw [hds] at hopt
          injection hopt with hpair
          have hrow : u.1.val = u₀.1.val + 1 := congrArg (fun v => v.1.val) hpair.symm
          have hmod0 : (u₀.1.val + 1) % n = 0 := by
            rw [Nat.add_mod, hc.1, Nat.mod_eq_of_lt (by omega : 1 < n),
              Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
          rw [hrow, hmod0] at hmod
          omega
    have hcard2 : (termNodes t').card ≤ 2 * d := by
      have hcard1 : (termNodes t1).card ≤ d := by
        have hsub_u : termNodes t1 ⊆ us1.toFinset := fun u hu =>
          List.mem_toFinset.mpr ((hnodes1 u).mp hu)
        exact le_trans (Finset.card_le_card hsub_u)
          (le_trans (List.toFinset_card_le us1) hus1_len)
      calc (termNodes t').card ≤ (termNodes t1 ∪ succs.toFinset).card :=
            Finset.card_le_card hnodes2_sub
        _ ≤ (termNodes t1).card + succs.toFinset.card := Finset.card_union_le _ _
        _ ≤ d + succs.length := Nat.add_le_add hcard1 (List.toFinset_card_le succs)
        _ ≤ 2 * d := by omega
    have hflat_len : (succs.flatMap sodNodeVars).length ≤ d * b := by
      rw [List.length_flatMap]
      have hsum_le : (succs.map fun u => (sodNodeVars u).length).sum = succs.length * b := by
        induction succs with
        | nil => simp
        | cons a tl ihs =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ihs]
          have : (sodNodeVars a).length = b := by simp [sodNodeVars, b]
          rw [this, Nat.succ_mul, Nat.add_comm]
      rw [hsum_le]
      exact Nat.mul_le_mul_right b hsuccs_len
    refine ⟨hnd2, hcons2, halign2, hcur2, hcard2, ?_⟩
    change t'.length ≤ 2 * d * b
    have : 2 * d * b = d * b + d * b := by ring
    omega
  · simp at ht'

private theorem filter_not_mem_length_add_le {α : Type*} [DecidableEq α]
    (t c : List α) (ht : t.Nodup) (hc : c.Nodup) (hsub : ∀ a ∈ c, a ∈ t) :
    (t.filter (fun a => decide (a ∉ c))).length + c.length ≤ t.length := by
  have hsubf : c.toFinset ⊆ t.toFinset := fun a ha =>
    List.mem_toFinset.mpr (hsub a (List.mem_toFinset.mp ha))
  have hfiltf : (t.filter (fun a => decide (a ∉ c))).toFinset = t.toFinset \ c.toFinset := by
    ext a; simp [Finset.mem_sdiff, List.mem_toFinset]
  have hcard := Finset.card_sdiff_add_card_eq_card hsubf
  rw [← hfiltf, List.toFinset_card_of_nodup (ht.filter _),
    List.toFinset_card_of_nodup hc, List.toFinset_card_of_nodup ht] at hcard
  omega

private theorem eval_expandAllTerms (n : ℕ)
    (terms : List (ℝ × List (Literal (SoDVar (n * n))))) (x : SoDVar (n * n) → Bool) :
    ((terms.flatMap fun p => (expandTerm n p.2).map fun t' => (p.1, t')).map fun q =>
      q.1 * if ∀ l ∈ q.2, Literal.eval x l = true then (1 : ℝ) else 0).sum =
    (terms.map fun p =>
      p.1 * if ∀ l ∈ p.2, Literal.eval x l = true then (1 : ℝ) else 0).sum := by
  rw [List.map_flatMap, list_sum_flatMap]
  induction terms with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    congr 1
    rw [List.map_map]
    have hsc : ∀ ts : List (List (Literal (SoDVar (n * n)))),
        (ts.map fun t' =>
          p.1 * if ∀ l ∈ t', Literal.eval x l = true then (1 : ℝ) else 0).sum =
        p.1 * (ts.map fun t' =>
          if ∀ l ∈ t', Literal.eval x l = true then (1 : ℝ) else 0).sum := by
      intro ts
      induction ts with
      | nil => simp
      | cons a as iha => simp only [List.map_cons, List.sum_cons, iha, mul_add]
    change ((expandTerm n p.2).map fun t' =>
      p.1 * if ∀ l ∈ t', Literal.eval x l = true then (1 : ℝ) else 0).sum = _
    rw [hsc (expandTerm n p.2), eval_expandTerm]

private theorem conicalJunta_eval_eq_fintype {V : Type*} [DecidableEq V] [Fintype V]
    (J : ConicalJunta V) (x : V → Bool) :
    J.eval x =
      (J.terms.map fun p =>
        p.1 * @ite ℝ (∀ l ∈ p.2, Literal.eval x l = true)
          Fintype.decidableForallFintype 1 0).sum := by
  simp only [ConicalJunta.eval_eq_sum]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  congr 1
  split_ifs <;> rfl

/-- Preprocess any degree-`d` real Sherali–Adams refutation of `sodCNF (n * n)` (`n ≥ 2`) into a
node-aligned, curious, non-witnessing refutation with `deg ≤ max d (2 * d * ptrBits (n * n))`,
`maxNodes ≤ 2 * d`, and `J'(x) ≤ J(x)` on all inputs (`main.tex:868-873`). -/
public theorem preprocessSA {n d : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    (π : SARefutation (sodCNF (n * n))) (hd : π.HasDegree d) :
    ∃ π' : PreprocessedSA n,
      π'.deg ≤ max d (2 * d * ptrBits (n * n)) ∧
      π'.maxNodes ≤ 2 * d ∧
      ∀ x : SoDVar (n * n) → Bool, π'.junta.eval x ≤ π.junta.eval x := by
  let N := n * n
  let b := ptrBits N
  have : NeZero N := ⟨by have := NeZero.ne n; positivity⟩
  -- Expand all terms of `π.junta`
  let allTerms : List (ℝ × List (Literal (SoDVar N))) :=
    π.junta.terms.flatMap fun p => (expandTerm n p.2).map fun t' => (p.1, t')
  have hall_eval : ∀ x : SoDVar N → Bool,
      (allTerms.map fun q => q.1 * if ∀ l ∈ q.2, Literal.eval x l = true then 1 else 0).sum =
      π.junta.eval x := fun x =>
    (eval_expandAllTerms n π.junta.terms x).trans (conicalJunta_eval_eq_fintype π.junta x).symm
  classical
  have hall_props : ∀ q ∈ allTerms,
      0 ≤ q.1 ∧ q.2.Nodup ∧ TermConsistent q.2 ∧ TermNodeAligned q.2 ∧ TermCurious n q.2 ∧
      (termNodes q.2).card ≤ 2 * d ∧ q.2.length ≤ 2 * d * b := by
    intro q hq
    simp only [allTerms, List.mem_flatMap, List.mem_map] at hq
    rcases hq with ⟨p, hp, t', ht', rfl⟩
    have hfold : ∀ (L : List (ℝ × List (Literal (SoDVar N)))) (D : ℕ),
        L.foldr (fun p acc => max p.2.length acc) 0 ≤ D → ∀ p ∈ L, p.2.length ≤ D := by
      intro L D hD
      induction L with
      | nil => simp
      | cons a tl ihl =>
        simp only [List.foldr_cons, max_le_iff] at hD
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hD.1
        · exact ihl hD.2 r hr
    have hplen : p.2.length ≤ d := hfold π.junta.terms d hd.2 p hp
    exact ⟨π.junta.nonneg p hp, expandTerm_props hn2 p.2 hplen ht'⟩
  -- Step 4: partition `allTerms` into non-witnessing vs witnessing, moving witnessing terms to LHS.
  let isWit (t : List (Literal (SoDVar N))) : Bool :=
    @ite Bool (∃ idx : Fin (sodCNF N).length, ∀ l ∈ (sodCNF N).get idx, l.negate ∈ t)
      (Classical.propDecidable _) true false
  let nonWitTerms := allTerms.filter (fun q => !isWit q.2)
  let witTerms := allTerms.filter (fun q => isWit q.2)
  let witIdx (t : List (Literal (SoDVar N))) : Option (Fin (sodCNF N).length) :=
    if h : ∃ idx : Fin (sodCNF N).length, ∀ l ∈ (sodCNF N).get idx, l.negate ∈ t then
      some (Classical.choose h)
    else none
  have hwitIdx_spec : ∀ {t : List (Literal (SoDVar N))} {idx : Fin (sodCNF N).length},
      witIdx t = some idx → ∀ l ∈ (sodCNF N).get idx, l.negate ∈ t := by
    intro t idx hEq
    unfold witIdx at hEq
    split_ifs at hEq with hex
    injection hEq with hidx
    rw [← hidx]
    exact Classical.choose_spec hex
  let remTerm (idx : Fin (sodCNF N).length) (t : List (Literal (SoDVar N))) :
      List (Literal (SoDVar N)) :=
    t.filter (fun l => decide (l ∉ ((sodCNF N).get idx).map Std.Sat.Literal.negate))
  have hrem_eval : ∀ (idx : Fin (sodCNF N).length) (t : List (Literal (SoDVar N))),
      (∀ l ∈ (sodCNF N).get idx, l.negate ∈ t) →
      ∀ x : SoDVar N → Bool,
        MvPolynomial.eval (bitPoint x)
          (termMvPoly (remTerm idx t) * ((sodCNF N).get idx).toBoolPoly ℝ) =
        if ∀ l ∈ t, Literal.eval x l = true then 1 else 0 := by
    intro idx t hwit x
    rw [map_mul, eval_termMvPoly, Clause.eval_toBoolPoly]
    have hiff :
        ((∀ l ∈ remTerm idx t, Literal.eval x l = true) ∧ ((sodCNF N).get idx).eval x = false) ↔
        (∀ l ∈ t, Literal.eval x l = true) := by
      constructor
      · rintro ⟨hrem, hcl⟩ l hl
        by_cases hneg : l ∈ ((sodCNF N).get idx).map Std.Sat.Literal.negate
        · rcases List.mem_map.mp hneg with ⟨l₀, hl₀, rfl⟩
          rw [Literal.eval_negate, Bool.not_eq_true']
          rw [← Bool.not_eq_true]
          intro ht
          have hct : ((sodCNF N).get idx).eval x = true :=
            (Clause.eval_eq_true_iff x _).mpr ⟨l₀, hl₀, (Literal.eval_eq_true_iff x l₀).mp ht⟩
          rw [hcl] at hct; exact Bool.false_ne_true hct
        · exact hrem l (List.mem_filter.mpr ⟨hl, decide_eq_true hneg⟩)
      · intro hall
        refine ⟨fun l hl => hall l (List.mem_filter.mp hl).1, ?_⟩
        rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]
        rintro ⟨l₀, hl₀, hxl₀⟩
        have h1 := hall l₀.negate (hwit l₀ hl₀)
        rw [Literal.eval_negate] at h1
        have h2 := (Literal.eval_eq_true_iff x l₀).mpr hxl₀
        rw [h2] at h1; simp at h1
    have hcl_ite : (if ((sodCNF N).get idx).eval x = true then (0 : ℝ) else 1) =
        if ((sodCNF N).get idx).eval x = false then 1 else 0 := by
      cases ((sodCNF N).get idx).eval x <;> simp
    have hmul_ite : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        (if P then (1 : ℝ) else 0) * (if Q then 1 else 0) =
          if P ∧ Q then 1 else 0 := fun P Q _ _ => by
      split_ifs <;> simp_all
    rw [hcl_ite, hmul_ite]
    split_ifs with h1 h2 h3
    · rfl
    · exact (h2 (hiff.mp h1)).elim
    · exact (h1 (hiff.mpr h3)).elim
    · rfl
  have hrem_len : ∀ (idx : Fin (sodCNF N).length) (t : List (Literal (SoDVar N))),
      t.Nodup → (∀ l ∈ (sodCNF N).get idx, l.negate ∈ t) →
      (remTerm idx t).length + ((sodCNF N).get idx).length ≤ t.length := by
    intro idx t hnd hwit
    have hcl_nd : (((sodCNF N).get idx).map Std.Sat.Literal.negate).Nodup := by
      refine (nodup_mem_sodCNF N (List.get_mem _ _)).map ?_
      intro a b hab
      rcases a with ⟨va, ba⟩; rcases b with ⟨vb, bb⟩
      simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, hb⟩
      cases ba <;> cases bb <;> simp at hb ⊢
    have hsub : ∀ l ∈ ((sodCNF N).get idx).map Std.Sat.Literal.negate, l ∈ t := by
      intro l hl
      rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
      exact hwit l₀ hl₀
    have hle := filter_not_mem_length_add_le t (((sodCNF N).get idx).map Std.Sat.Literal.negate)
      hnd hcl_nd hsub
    simpa [remTerm, List.length_map] using hle
  let shiftPoly (idx : Fin (sodCNF N).length) : MvPolynomial (SoDVar N) ℝ :=
    ((witTerms.filter (fun q => witIdx q.2 == some idx)).map fun q =>
      MvPolynomial.C q.1 * termMvPoly (remTerm idx q.2)).sum
  let poly' : Fin (sodCNF N).length → MvPolynomial (SoDVar N) ℝ := fun idx =>
    π.poly idx - shiftPoly idx
  let junta' : ConicalJunta (SoDVar N) := {
    terms := nonWitTerms
    nonneg := fun q hq => (hall_props q (List.mem_filter.mp hq).1).1
  }
  have hshift_eval : ∀ x : SoDVar N → Bool,
      (∑ idx : Fin (sodCNF N).length,
        MvPolynomial.eval (bitPoint x) (shiftPoly idx * ((sodCNF N).get idx).toBoolPoly ℝ)) =
      (witTerms.map fun q =>
        q.1 * if ∀ l ∈ q.2, Literal.eval x l = true then 1 else 0).sum := by
    intro x
    have hidx_eval : ∀ idx : Fin (sodCNF N).length,
        MvPolynomial.eval (bitPoint x) (shiftPoly idx * ((sodCNF N).get idx).toBoolPoly ℝ) =
        ((witTerms.filter (fun q => witIdx q.2 == some idx)).map fun q =>
          q.1 * if ∀ l ∈ q.2, Literal.eval x l = true then 1 else 0).sum := by
      intro idx
      have hlist_eval : ∀ (L : List (ℝ × List (Literal (SoDVar N)))),
          (∀ q ∈ L, ∀ l ∈ (sodCNF N).get idx, l.negate ∈ q.2) →
          MvPolynomial.eval (bitPoint x)
            ((L.map fun q => MvPolynomial.C q.1 * termMvPoly (remTerm idx q.2)).sum *
              ((sodCNF N).get idx).toBoolPoly ℝ) =
          (L.map fun q => q.1 * if ∀ l ∈ q.2, Literal.eval x l = true then 1 else 0).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons q tl ih =>
          simp only [List.map_cons, List.sum_cons, add_mul, map_add]
          rw [ih (fun r hr => hL r (List.mem_cons_of_mem q hr))]
          congr 1
          rw [mul_assoc, map_mul, MvPolynomial.eval_C,
            hrem_eval idx q.2 (hL q List.mem_cons_self) x]
      refine hlist_eval _ fun q hq => ?_
      have hfilt := (List.mem_filter.mp hq).2
      exact hwitIdx_spec (beq_iff_eq.mp hfilt)
    simp_rw [hidx_eval]
    refine sum_filter_option_eq witTerms (fun q => witIdx q.2)
      (fun q => q.1 * if ∀ l ∈ q.2, Literal.eval x l = true then 1 else 0) ?_
    intro q hq
    have hw : isWit q.2 = true := (List.mem_filter.mp hq).2
    have hex : ∃ idx : Fin (sodCNF N).length, ∀ l ∈ (sodCNF N).get idx, l.negate ∈ q.2 := by
      dsimp only [isWit] at hw
      split_ifs at hw with hex
      exact hex
    simp only [witIdx, dite_eq_left hex, Option.isSome_some]
  have hrefutes' : ∀ x : SoDVar N → Bool,
      (∑ idx : Fin (sodCNF N).length,
        MvPolynomial.eval (bitPoint x) (poly' idx * ((sodCNF N).get idx).toBoolPoly ℝ)) =
      1 + junta'.eval x := by
    intro x
    have hsub_sum :
        (∑ idx : Fin (sodCNF N).length,
          MvPolynomial.eval (bitPoint x) (poly' idx * ((sodCNF N).get idx).toBoolPoly ℝ)) =
        (∑ idx : Fin (sodCNF N).length,
          MvPolynomial.eval (bitPoint x) (π.poly idx * ((sodCNF N).get idx).toBoolPoly ℝ)) -
        (∑ idx : Fin (sodCNF N).length,
          MvPolynomial.eval (bitPoint x) (shiftPoly idx * ((sodCNF N).get idx).toBoolPoly ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp [poly', sub_mul, map_sub]
    rw [hsub_sum, π.refutes x, hshift_eval x, conicalJunta_eval_eq_fintype junta' x]
    have hpart := sum_filter_not_add_filter allTerms (fun q => isWit q.2)
      (fun q => q.1 * if ∀ l ∈ q.2, Literal.eval x l = true then 1 else 0)
    rw [hall_eval x] at hpart
    dsimp only [junta', nonWitTerms, witTerms] at hpart ⊢
    linarith
  have hjunta_le : ∀ x : SoDVar N → Bool, junta'.eval x ≤ π.junta.eval x := by
    intro x
    have hpart := sum_filter_not_add_filter allTerms (fun q => isWit q.2)
      (fun q => q.1 * if ∀ l ∈ q.2, Literal.eval x l = true then 1 else 0)
    rw [hall_eval x] at hpart
    have hwit_nn : 0 ≤ (witTerms.map fun q =>
        q.1 * if ∀ l ∈ q.2, Literal.eval x l = true then (1 : ℝ) else 0).sum := by
      refine List.sum_nonneg ?_
      intro r hr
      rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
      have hqnn := (hall_props q (List.mem_filter.mp hq).1).1
      split_ifs <;> linarith
    rw [conicalJunta_eval_eq_fintype junta' x]
    dsimp only [junta', nonWitTerms, witTerms] at hpart hwit_nn ⊢
    linarith
  have hpolyDeg' : ∀ idx : Fin (sodCNF N).length,
      poly' idx ≠ 0 →
      (poly' idx).totalDegree + ((sodCNF N).get idx).length ≤ max d (2 * d * b) := by
    intro idx hne
    have hshift_deg : shiftPoly idx ≠ 0 →
        (shiftPoly idx).totalDegree + ((sodCNF N).get idx).length ≤ 2 * d * b := by
      intro hsh_ne
      have hne_list : (witTerms.filter (fun q => witIdx q.2 == some idx)) ≠ [] := by
        intro hemp
        apply hsh_ne
        simp [shiftPoly, hemp]
      have hcl_le : ((sodCNF N).get idx).length ≤ 2 * d * b := by
        cases hL : witTerms.filter (fun q => witIdx q.2 == some idx) with
        | nil => exact (hne_list hL).elim
        | cons q0 tl =>
          have hq0 : q0 ∈ witTerms.filter (fun q => witIdx q.2 == some idx) := by
            rw [hL]; exact List.mem_cons_self
          have hq0_all := (List.mem_filter.mp (List.mem_filter.mp hq0).1).1
          have hq0_props := hall_props q0 hq0_all
          have hq0_wit := hwitIdx_spec (beq_iff_eq.mp (List.mem_filter.mp hq0).2)
          have hrl := hrem_len idx q0.2 hq0_props.2.1 hq0_wit
          omega
      have htd : (shiftPoly idx).totalDegree ≤ 2 * d * b - ((sodCNF N).get idx).length := by
        refine totalDegree_list_sum_le _ _ fun p hp => ?_
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        have hq_all := (List.mem_filter.mp (List.mem_filter.mp hq).1).1
        have hq_props := hall_props q hq_all
        have hq_wit := hwitIdx_spec (beq_iff_eq.mp (List.mem_filter.mp hq).2)
        have hrl := hrem_len idx q.2 hq_props.2.1 hq_wit
        have h1 : (MvPolynomial.C q.1 * termMvPoly (remTerm idx q.2)).totalDegree ≤
            (termMvPoly (remTerm idx q.2)).totalDegree :=
          le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
        have h2 := totalDegree_termMvPoly_le (remTerm idx q.2)
        omega
      omega
    by_cases hpi : π.poly idx = 0
    · have hsh_ne : shiftPoly idx ≠ 0 := by
        intro h0; apply hne; simp [poly', hpi, h0]
      have hEq : poly' idx = -shiftPoly idx := by simp [poly', hpi]
      rw [hEq, MvPolynomial.totalDegree_neg]
      exact le_trans (hshift_deg hsh_ne) (le_max_right _ _)
    · by_cases hsh : shiftPoly idx = 0
      · have hEq : poly' idx = π.poly idx := by simp [poly', hsh]
        rw [hEq]
        exact le_trans (hd.1 idx hpi) (le_max_left _ _)
      · have h1 := MvPolynomial.totalDegree_sub (π.poly idx) (shiftPoly idx)
        have h2 := hd.1 idx hpi
        have h3 := hshift_deg hsh
        change (π.poly idx - shiftPoly idx).totalDegree + ((sodCNF N).get idx).length ≤
          max d (2 * d * b)
        rcases le_total (π.poly idx).totalDegree (shiftPoly idx).totalDegree with hle | hle
        · rw [max_eq_right hle] at h1
          exact le_trans (Nat.add_le_add_right h1 _) (le_trans h3 (le_max_right _ _))
        · rw [max_eq_left hle] at h1
          exact le_trans (Nat.add_le_add_right h1 _) (le_trans h2 (le_max_left _ _))
  refine ⟨{
    poly := poly'
    junta := junta'
    deg := max d (2 * d * b)
    maxNodes := 2 * d
    refutes := hrefutes'
    polyDeg := hpolyDeg'
    termProps := fun q hq => by
      have hfilt := List.mem_filter.mp hq
      have hp := hall_props q hfilt.1
      have hnw : TermNonWitnessing q.2 := by
        intro idx hall
        have hw : isWit q.2 = true := by
          dsimp only [isWit]
          split_ifs with h
          · rfl
          · exact (h ⟨idx, hall⟩).elim
        simp [hw] at hfilt
      exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hnw, hp.2.2.2.2.2.1⟩
  }, le_rfl, le_rfl, hjunta_le⟩

end

end Papers.arxiv_2205_02168
