module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming-Deh A. Huang, "On product
   decomposition", arXiv:2201.00653, https://arxiv.org/abs/2201.00653. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2201_00653.FieldEquations
public import Papers.arxiv_2201_00653.UnivariateFrobenius
public import Papers.arxiv_2201_00653.DisjointFallDegree

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Rational-Point Last Fall Degree Bounds (Theorem 3.5, `\label{dGE}`)

This module proves the single-block univariate Frobenius last fall degree bound
(`lastFallDegree_univarFrobSystem_le`), both parts of Theorem 3.5 (`\label{dGE}`):
1. $d_{\mathcal{G} \cup \mathcal{E}} \le d + q$ (`lastFallDegree_union_fieldEqSet_le`),
2. $d_{\mathcal{G} \cup \mathcal{E}'} \le d p$ (`lastFallDegree_union_frobeniusChainSet_le`),
and a non-vacuous benchmark over $\mathbb{F}_4 = \mathrm{GaloisField}\, 2\, 2$
(`intended_domain_fieldEquations_benchmark`), under standard Lean axioms, following Subsection 3.2
of Ming-Deh A. Huang, *On product decomposition* (`arXiv:2201.00653v1`).

## Main declarations

* `Papers.«arxiv-2201.00653».lastFallDegree_univarFrobSystem_le`: single-block Frobenius bound
  $d_{\{f(X_0)\} \cup \mathcal{E}'_1} \le d p$.
* `Papers.«arxiv-2201.00653».lastFallDegree_union_fieldEqSet_le`: Theorem 3.5(1) (`\label{dGE}`),
  $d_{\mathcal{G} \cup \mathcal{E}} \le d + q$.
* `Papers.«arxiv-2201.00653».lastFallDegree_union_frobeniusChainSet_le`: Theorem 3.5(2)
  (`\label{dGE}`), $d_{\mathcal{G} \cup \mathcal{E}'} \le d p$.
* `Papers.«arxiv-2201.00653».intended_domain_fieldEquations_benchmark`: joint non-vacuity witness
  over $\mathbb{F}_4$ with shear matrices and quadratic polynomials.

## Source correspondence

* Subsection 3.2 (lines 381–417 of `arXiv:2201.00653v1`): `lastFallDegree_union_fieldEqSet_le`
  and `lastFallDegree_union_frobeniusChainSet_le` (Theorem 3.5, `\label{dGE}`).
-/

public section

namespace Papers.arxiv_2201_00653

open scoped BigOperators Matrix

noncomputable section

section Theorem35

variable {k : Type*}

private lemma nodal_univ_eq_X_pow_card_sub_X [Field k] [Fintype k] :
    Lagrange.nodal (Finset.univ : Finset k) id =
      Polynomial.X ^ Fintype.card k - Polynomial.X := by
  classical
  have hdeg_lt : (Lagrange.nodal (Finset.univ : Finset k) id -
      (Polynomial.X ^ Fintype.card k - Polynomial.X)).natDegree < Fintype.card k := by
    have hmon1 : (Lagrange.nodal (Finset.univ : Finset k) id).Monic :=
      Lagrange.nodal_monic (v := id)
    have hmon2 : (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial k).Monic :=
      Polynomial.monic_X_pow_sub (by
        rw [Polynomial.degree_X]
        exact WithBot.coe_lt_coe.mpr Fintype.one_lt_card)
    have hdeg1 : (Lagrange.nodal (Finset.univ : Finset k) id).natDegree = Fintype.card k := by
      simp [Lagrange.natDegree_nodal]
    have hdeg2 : (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial k).natDegree =
        Fintype.card k := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow _
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact Fintype.one_lt_card
    by_cases h0 : Lagrange.nodal (Finset.univ : Finset k) id -
        (Polynomial.X ^ Fintype.card k - Polynomial.X) = 0
    · rw [h0, Polynomial.natDegree_zero]; exact Fintype.card_pos
    · rw [Polynomial.natDegree_lt_iff_degree_lt h0]
      by_contra! hge
      let diff : Polynomial k :=
        Lagrange.nodal (Finset.univ : Finset k) id - (Polynomial.X ^ Fintype.card k - Polynomial.X)
      have hlt_le : Fintype.card k ≤ diff.natDegree := by
        dsimp only [diff]
        rw [Polynomial.degree_eq_natDegree h0] at hge
        exact WithBot.coe_le_coe.mp hge
      have hle_q : diff.natDegree ≤ Fintype.card k :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg1.le hdeg2.le)
      have heq_q : diff.natDegree = Fintype.card k := le_antisymm hle_q hlt_le
      have hc1 : (Lagrange.nodal (Finset.univ : Finset k) id).coeff (Fintype.card k) = 1 := by
        have h1 := hmon1.coeff_natDegree
        rwa [hdeg1] at h1
      have hc2 : (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial k).coeff
          (Fintype.card k) = 1 := by
        have h2 := hmon2.coeff_natDegree
        rwa [hdeg2] at h2
      have hlc : diff.leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, heq_q]
        dsimp only [diff]
        rw [Polynomial.coeff_sub, hc1, hc2, sub_self]
      exact Polynomial.leadingCoeff_ne_zero.mpr h0 hlc
  by_contra hne
  have hsub_ne : Lagrange.nodal (Finset.univ : Finset k) id -
      (Polynomial.X ^ Fintype.card k - Polynomial.X) ≠ 0 := sub_ne_zero.mpr hne
  have hroots : ∀ a : k, a ∈ (Lagrange.nodal (Finset.univ : Finset k) id -
      (Polynomial.X ^ Fintype.card k - Polynomial.X)).roots := fun a ↦ by
    rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
      (eval_nodal_id_eq_zero_iff (Finset.univ : Finset k) a).mpr (Finset.mem_univ a),
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, FiniteField.pow_card,
      sub_self, sub_self]
  have hcard_le : Fintype.card k ≤ (Lagrange.nodal (Finset.univ : Finset k) id -
      (Polynomial.X ^ Fintype.card k - Polynomial.X)).roots.card := by
    have hsub : (Finset.univ : Finset k) ⊆ (Lagrange.nodal (Finset.univ : Finset k) id -
        (Polynomial.X ^ Fintype.card k - Polynomial.X)).roots.toFinset :=
      fun a _ ↦ Multiset.mem_toFinset.mpr (hroots a)
    exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
  exact absurd (hcard_le.trans (Polynomial.card_roots' _)) (not_le.mpr hdeg_lt)

private lemma monic_dvd_fieldPoly_eq_nodal [Field k] [Fintype k] [DecidableEq k]
    {h : Polynomial k} (hmon : h.Monic)
    (hdvd : h ∣ Polynomial.X ^ Fintype.card k - Polynomial.X) :
    h = Lagrange.nodal h.roots.toFinset id := by
  have he : Polynomial.X ^ Fintype.card k - Polynomial.X =
      Lagrange.nodal (Finset.univ : Finset k) id :=
    nodal_univ_eq_X_pow_card_sub_X.symm
  rw [he] at hdvd
  have hsep : h.Separable :=
    (Polynomial.separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h ↦ h).of_dvd hdvd
  have hnodup : h.roots.Nodup := Polynomial.nodup_roots hsep
  have hsplits_univ : (Lagrange.nodal (Finset.univ : Finset k) id).Splits := by
    rw [Lagrange.nodal_eq]
    exact Polynomial.Splits.prod fun a _ ↦ Polynomial.Splits.X_sub_C a
  have hsplits : h.Splits :=
    hsplits_univ.of_dvd (Lagrange.nodal_monic (v := id)).ne_zero hdvd
  conv_lhs => rw [hsplits.eq_prod_roots_of_monic hmon]
  rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr hnodup]
  rfl

private lemma base_p_sum_lt {p m : ℕ} (s : Fin m →₀ ℕ)
    (hs : ∀ j : Fin m, s j < p) :
    ∑ j : Fin m, s j * p ^ j.val < p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    let s' : Fin m →₀ ℕ := s.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn
    have hs' : ∀ j : Fin m, s' j < p := fun j ↦ by
      simpa [s'] using hs j.castSucc
    have hlt' : ∑ j : Fin m, s' j * p ^ j.val < p ^ m := ih s' hs'
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ j : Fin m, s j.castSucc * p ^ j.castSucc.val =
        ∑ j : Fin m, s' j * p ^ j.val := by
      refine Finset.sum_congr rfl fun j _ ↦ by simp [s']
    rw [hcast, Fin.val_last]
    have hlast : s (Fin.last m) + 1 ≤ p := hs (Fin.last m)
    calc (∑ j : Fin m, s' j * p ^ j.val) + s (Fin.last m) * p ^ m
        < p ^ m + s (Fin.last m) * p ^ m := Nat.add_lt_add_right hlt' _
      _ = (s (Fin.last m) + 1) * p ^ m := by ring
      _ ≤ p * p ^ m := Nat.mul_le_mul_right _ hlast
      _ = p ^ (m + 1) := by rw [pow_succ']

private lemma base_p_sum_inj {p m : ℕ} (hp : 1 ≤ p) {s t : Fin m →₀ ℕ}
    (hs : ∀ j : Fin m, s j < p) (ht : ∀ j : Fin m, t j < p)
    (heq : ∑ j : Fin m, s j * p ^ j.val = ∑ j : Fin m, t j * p ^ j.val) : s = t := by
  induction m with
  | zero => ext j; exact Fin.elim0 j
  | succ m ih =>
    let s' : Fin m →₀ ℕ := s.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn
    let t' : Fin m →₀ ℕ := t.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn
    have hs' : ∀ j : Fin m, s' j < p := fun j ↦ by simpa [s'] using hs j.castSucc
    have ht' : ∀ j : Fin m, t' j < p := fun j ↦ by simpa [t'] using ht j.castSucc
    have hlt_s := base_p_sum_lt s' hs'
    have hlt_t := base_p_sum_lt t' ht'
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    have hcs : ∑ j : Fin m, s j.castSucc * p ^ j.castSucc.val = ∑ j : Fin m, s' j * p ^ j.val :=
      Finset.sum_congr rfl fun j _ ↦ by simp [s']
    have hct : ∑ j : Fin m, t j.castSucc * p ^ j.castSucc.val = ∑ j : Fin m, t' j * p ^ j.val :=
      Finset.sum_congr rfl fun j _ ↦ by simp [t']
    rw [hcs, hct, Fin.val_last] at heq
    have hpos : 0 < p ^ m := pow_pos (by omega) m
    have hdiv_s : (∑ j : Fin m, s' j * p ^ j.val + s (Fin.last m) * p ^ m) / p ^ m =
        s (Fin.last m) := by
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt_s, zero_add]
    have hdiv_t : (∑ j : Fin m, t' j * p ^ j.val + t (Fin.last m) * p ^ m) / p ^ m =
        t (Fin.last m) := by
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt_t, zero_add]
    have hlast : s (Fin.last m) = t (Fin.last m) := by rw [← hdiv_s, heq, hdiv_t]
    have hsum' : ∑ j : Fin m, s' j * p ^ j.val = ∑ j : Fin m, t' j * p ^ j.val := by
      rw [hlast] at heq; exact Nat.add_right_cancel heq
    have hst' : s' = t' := ih hs' ht' hsum'
    ext j
    refine Fin.lastCases hlast (fun i ↦ ?_) j
    have := DFunLike.congr_fun hst' i
    simpa [s', t'] using this

private lemma lastFallDegree_univarFrobSystem_zero [Field k] [Fintype k] {p m : ℕ} [NeZero m]
    (hp : Nat.Prime p) (hcard : Fintype.card k = p ^ m) :
    lastFallDegree (univarFrobSystem k p m 0) = 0 := by
  classical
  let S := univarFrobSystem k p m 0
  rw [← Nat.le_zero, lastFallDegree_le_iff_forall_ge_eq_idealDeg]
  intro t _
  refine le_antisymm (fallSubspace_le_idealDeg S t) fun P hP ↦ ?_
  obtain ⟨hPI, hPdeg⟩ := Submodule.mem_inf.mp hP
  rw [mem_polyDegLe_iff] at hPdeg
  have hred : ∀ D : ℕ, D ≤ t → ∀ Q : MvPolynomial (Fin m) k, Q.totalDegree ≤ D →
      ∃ R : MvPolynomial (Fin m) k,
        ModFall S t Q R ∧ R.totalDegree ≤ D ∧ ∀ j : Fin m, R.degreeOf j < p := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro hDt Q hQD
      have hmon : ∀ s : Fin m →₀ ℕ, ∃ r : MvPolynomial (Fin m) k, s ∈ Q.support →
          ModFall S t (MvPolynomial.monomial s (Q.coeff s)) r ∧
          r.totalDegree ≤ D ∧ ∀ j : Fin m, r.degreeOf j < p := by
        intro s
        by_cases hs : s ∈ Q.support
        · have hsdeg : s.degree ≤ D := (MvPolynomial.le_totalDegree hs).trans hQD
          by_cases hbad : ∃ j : Fin m, p ≤ s j
          · obtain ⟨j, hjp⟩ := hbad
            have hjs : s j ≤ s.degree := by
              rw [Finsupp.degree_apply]
              by_cases hjsup : j ∈ s.support
              · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hjsup
              · rw [Finsupp.notMem_support_iff.mp hjsup]; exact Nat.zero_le _
            have hpt : p ≤ t := (hjp.trans (hjs.trans hsdeg)).trans hDt
            have hDpos : 1 ≤ D := by have := hp.two_le; omega
            let s' : Fin m →₀ ℕ := s - Finsupp.single j p
            have hs'_add : s' + Finsupp.single j p = s := tsub_add_cancel_of_le fun l ↦ by
              by_cases hlj : l = j
              · subst hlj; simpa using hjp
              · simp [hlj]
            have hs'_deg : s'.degree + p = s.degree := by
              rw [← hs'_add, Finsupp.degree.map_add, Finsupp.degree_single]
            let step : MvPolynomial (Fin m) k :=
              MvPolynomial.monomial (s' + Finsupp.single (j + 1) 1) (Q.coeff s)
            have hstep_deg : step.totalDegree ≤ D - 1 := by
              refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
              change (s' + Finsupp.single (j + 1) 1).degree ≤ D - 1
              rw [Finsupp.degree.map_add, Finsupp.degree_single]
              have := hp.two_le; omega
            have hdiff : MvPolynomial.monomial s (Q.coeff s) - step =
                MvPolynomial.monomial s' (Q.coeff s) *
                  (MvPolynomial.X j ^ p - MvPolynomial.X (j + 1)) := by
              rw [mul_sub, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X]
              simp only [MvPolynomial.monomial_mul_monomial, mul_one, hs'_add]
              rfl
            have hdeg_gen : (MvPolynomial.X j ^ p - MvPolynomial.X (j + 1) :
                MvPolynomial (Fin m) k).totalDegree = p := by
              rw [sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt,
                MvPolynomial.totalDegree_X_pow]
              rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X,
                MvPolynomial.totalDegree_X_pow]
              exact hp.one_lt
            have hgen_mem : MvPolynomial.X j ^ p - MvPolynomial.X (j + 1) ∈ fallSubspace S t :=
              subset_fallSubspace (mem_univarFrobSystem_iff.mpr (Or.inr ⟨j, rfl⟩))
                (by rw [hdeg_gen]; exact hpt)
            have hstep_mod : ModFall S t (MvPolynomial.monomial s (Q.coeff s)) step := by
              rw [modFall_iff_sub_mem, hdiff]
              refine mul_mem_fallSubspace hgen_mem _ ?_
              exact (MvPolynomial.totalDegree_mul _ _).trans <|
                (Nat.add_le_add (MvPolynomial.totalDegree_monomial_le _ _) hdeg_gen.le).trans
                  (hs'_deg.trans_le (hsdeg.trans hDt))
            obtain ⟨r, hsr, hrD, hrdeg⟩ := ih (D - 1) (by omega) (by omega) step hstep_deg
            exact ⟨r, fun _ ↦ ⟨hstep_mod.trans hsr, hrD.trans (Nat.sub_le D 1), hrdeg⟩⟩
          · push Not at hbad
            refine ⟨MvPolynomial.monomial s (Q.coeff s), fun _ ↦ ⟨ModFall.refl _,
              (MvPolynomial.totalDegree_monomial_le _ _).trans hsdeg, fun j ↦ ?_⟩⟩
            rw [MvPolynomial.degreeOf_lt_iff hp.pos]
            intro w hw
            rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hw)]
            exact hbad j
        · exact ⟨0, fun h ↦ absurd h hs⟩
      choose r hr using hmon
      refine ⟨∑ s ∈ Q.support, r s, ?_, ?_, fun j ↦ ?_⟩
      · conv_lhs => rw [Q.as_sum]
        exact ModFall.sum Q.support fun s hs ↦ (hr s hs).1
      · exact (MvPolynomial.totalDegree_finsetSum _ _).trans
          (Finset.sup_le fun s hs ↦ (hr s hs).2.1)
      · rw [MvPolynomial.degreeOf_lt_iff hp.pos]
        intro w hw
        obtain ⟨s, hs, hws⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hw)
        exact (MvPolynomial.degreeOf_lt_iff hp.pos).mp ((hr s hs).2.2 j) w hws
  obtain ⟨R, hPR, -, hRdeg⟩ := hred P.totalDegree hPdeg P le_rfl
  have hRI : R ∈ Ideal.span S := hPR.mem_idealSpan_iff.mp hPI
  let Q : Polynomial k :=
    MvPolynomial.aeval (fun j : Fin m ↦ (Polynomial.X : Polynomial k) ^ p ^ j.val) R
  have hQ_eq : Q = ∑ s ∈ R.support,
      Polynomial.monomial (∑ j : Fin m, s j * p ^ j.val) (R.coeff s) := by
    dsimp only [Q]
    conv_lhs => rw [R.as_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod, Polynomial.algebraMap_eq,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    congr 1
    calc ∏ j ∈ s.support, ((Polynomial.X : Polynomial k) ^ p ^ j.val) ^ s j
        = ∏ j ∈ s.support, (Polynomial.X : Polynomial k) ^ (s j * p ^ j.val) :=
          Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]
      _ = (Polynomial.X : Polynomial k) ^ (∑ j ∈ s.support, s j * p ^ j.val) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = (Polynomial.X : Polynomial k) ^ (∑ j : Fin m, s j * p ^ j.val) := by
          congr 1; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          rw [Finsupp.notMem_support_iff.mp hj, zero_mul]
  have hR_lt : ∀ s ∈ R.support, ∀ j : Fin m, s j < p := fun s hs j ↦
    (MvPolynomial.degreeOf_lt_iff hp.pos).mp (hRdeg j) s hs
  have hQ_eval : ∀ a : k, Q.eval a = 0 := by
    intro a
    have ha : Q.eval a = MvPolynomial.eval (fun j : Fin m ↦ a ^ p ^ j.val) R := by
      dsimp only [Q]
      have hae : Q.eval a = Polynomial.aeval a Q := rfl
      rw [hae]
      have hcomp : (Polynomial.aeval a).comp
          (MvPolynomial.aeval (fun j : Fin m ↦ (Polynomial.X : Polynomial k) ^ p ^ j.val)) =
          MvPolynomial.aeval (fun j : Fin m ↦ a ^ p ^ j.val) := by
        apply MvPolynomial.algHom_ext; intro j; simp
      exact AlgHom.congr_fun hcomp R
    rw [ha]
    have hpt : (fun j : Fin m ↦ a ^ p ^ j.val) ∈ MvPolynomial.zeroLocus k (Ideal.span S) := by
      rw [MvPolynomial.zeroLocus_span]
      intro q hq
      change q ∈ univarFrobSystem k p m 0 at hq
      rw [mem_univarFrobSystem_iff] at hq
      rcases hq with rfl | ⟨j, rfl⟩
      · simp
      · simp only [map_sub, map_pow, MvPolynomial.aeval_X, sub_eq_zero]
        exact pow_p_pow_fin_succ hcard a j
    simpa using hpt R hRI
  have hQ0 : Q = 0 := by
    by_contra hQne
    have hQdeg : Q.natDegree < Fintype.card k := by
      rw [hQ_eq, hcard]
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      exact ⟨pow_pos hp.pos m, fun s hs ↦
        (Polynomial.natDegree_monomial_le _).trans_lt (base_p_sum_lt s (hR_lt s hs))⟩
    have hsub : (Finset.univ : Finset k) ⊆ Q.roots.toFinset := fun a _ ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQne).mpr (hQ_eval a))
    have hle : Fintype.card k ≤ Q.natDegree :=
      (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Q))
    omega
  have hR0 : R = 0 := by
    ext s
    by_cases hs : s ∈ R.support
    · have hcoeff : Q.coeff (∑ j : Fin m, s j * p ^ j.val) = R.coeff s := by
        rw [hQ_eq, ← Polynomial.lcoeff_apply, map_sum]
        simp_rw [Polynomial.lcoeff_apply]
        rw [Finset.sum_eq_single s]
        · simp
        · intro t ht hts
          rw [Polynomial.coeff_monomial]
          have hne : ∑ j : Fin m, t j * p ^ j.val ≠ ∑ j : Fin m, s j * p ^ j.val :=
            fun heq ↦ hts (base_p_sum_inj hp.one_le (hR_lt t ht) (hR_lt s hs) heq)
          exact Finsupp.single_eq_of_ne hne.symm
        · intro h; exact absurd hs h
      rw [← hcoeff, hQ0, Polynomial.coeff_zero]
      rfl
    · exact MvPolynomial.notMem_support_iff.mp hs
  subst hR0
  exact modFall_zero_right.mp hPR

/-- **Single-block Frobenius last fall degree bound**: For any finite field $k$ with $|k| = p^m$
and any univariate polynomial $f \in k[X]$ of degree at most $d$,
$d_{\{f(X_0)\} \cup \mathcal{E}'_1} \le d p$. -/
theorem lastFallDegree_univarFrobSystem_le [Field k] [Fintype k] {p m : ℕ} [NeZero m]
    (hp : Nat.Prime p) (hcard : Fintype.card k = p ^ m) {d : ℕ} {f : Polynomial k}
    (hf : f.natDegree ≤ d) :
    lastFallDegree (univarFrobSystem k p m f) ≤ d * p := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [lastFallDegree_univarFrobSystem_zero hp hcard]; exact Nat.zero_le _
  rcases Nat.eq_zero_or_pos f.natDegree with hd0 | hd1
  · have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : f.coeff 0 ≠ 0 := fun h ↦ hf0 (by rw [hfC, h, map_zero])
    have h1 : (1 : MvPolynomial (Fin m) k) ∈ fallSubspace (univarFrobSystem k p m f) 0 := by
      have hfmem : MvPolynomial.C (f.coeff 0) ∈ fallSubspace (univarFrobSystem k p m f) 0 := by
        have h := subset_fallSubspace (F := univarFrobSystem k p m f)
          (mem_univarFrobSystem_iff.mpr (Or.inl rfl)) (by rw [totalDegree_aeval_X, hd0])
        have haev : Polynomial.aeval (MvPolynomial.X (0 : Fin m)) f =
            MvPolynomial.C (f.coeff 0) := by
          conv_lhs => rw [hfC]
          simp [MvPolynomial.algebraMap_eq]
        rwa [haev] at h
      have hsm := Submodule.smul_mem _ (f.coeff 0)⁻¹ hfmem
      simpa [← MvPolynomial.C_mul', ← map_mul, inv_mul_cancel₀ hc0] using hsm
    rw [lastFallDegree_eq_zero_of_one_mem_zero h1]; exact Nat.zero_le _
  · let S := univarFrobSystem k p m f
    let d₁ := f.natDegree
    have hd₁_le : d₁ ≤ d := hf
    have hB_le : p * d₁ ≤ d * p := by rw [mul_comm]; exact Nat.mul_le_mul_right p hd₁_le
    let g0 := EuclideanDomain.gcd f (Polynomial.X ^ Fintype.card k - Polynomial.X)
    have hg0_ne : g0 ≠ 0 := fun h0 ↦ hf0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left _ _))
    have hlc_ne : g0.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0_ne
    let h := g0 * Polynomial.C g0.leadingCoeff⁻¹
    have hh_monic : h.Monic := Polynomial.monic_mul_leadingCoeff_inv hg0_ne
    let u0 : (Polynomial k)ˣ :=
      ⟨Polynomial.C g0.leadingCoeff⁻¹, Polynomial.C g0.leadingCoeff,
        by rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one],
        by rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one]⟩
    have hh_ass : Associated g0 h := ⟨u0, rfl⟩
    have hh_mem_B : Polynomial.aeval (MvPolynomial.X (0 : Fin m)) h ∈ fallSubspace S (d * p) :=
      fallSubspace_mono_deg hB_le <|
        modFall_zero_right.mp (modFall_associated_gcd_fieldPoly_zero hp hcard hf0 hh_ass)
    have hh_dvd_f : h ∣ f := dvd_trans hh_ass.dvd' (EuclideanDomain.gcd_dvd_left _ _)
    have hh_dvd_e : h ∣ Polynomial.X ^ Fintype.card k - Polynomial.X :=
      dvd_trans hh_ass.dvd' (EuclideanDomain.gcd_dvd_right _ _)
    rw [lastFallDegree_le_iff_forall_ge_eq_idealDeg]
    intro t ht
    have hpd₁_t : p * d₁ ≤ t := hB_le.trans ht
    have h2d₁_t : 2 * d₁ ≤ t := (Nat.mul_le_mul_right d₁ hp.two_le).trans hpd₁_t
    have hh_mem_t : Polynomial.aeval (MvPolynomial.X (0 : Fin m)) h ∈ fallSubspace S t :=
      fallSubspace_mono_deg ht hh_mem_B
    rcases Nat.eq_zero_or_pos h.natDegree with hh0 | hhpos
    · have hh1 : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hh_monic hh0
      have h1 : (1 : MvPolynomial (Fin m) k) ∈ fallSubspace S t := by simpa [hh1] using hh_mem_t
      rw [one_mem_fallSubspace_iff.mp h1]
      exact (inf_eq_right.mpr fun q hq ↦
        mem_idealSpan_of_mem_fallSubspace
          ((one_mem_fallSubspace_iff.mp h1).symm ▸ hq)).symm
    · have hfmem_t : Polynomial.aeval (MvPolynomial.X (0 : Fin m)) f ∈ fallSubspace S t :=
        subset_fallSubspace (mem_univarFrobSystem_iff.mpr (Or.inl rfl))
          (by rw [totalDegree_aeval_X]
              exact hd₁_le.trans (Nat.le_trans (Nat.le_mul_of_pos_right d hp.pos) ht))
      choose gj hgj_deg hgj_mod using fun j : Fin m ↦
        modFall_var_frobeniusChain_univariate hp hd1 j
      have hmon_red : ∀ D : ℕ, D ≤ t → ∀ s : Fin m →₀ ℕ, s.degree = D →
          ∃ u : Polynomial k, u.natDegree < d₁ ∧
            ModFall S t (MvPolynomial.monomial s (1 : k))
              (Polynomial.aeval (MvPolynomial.X 0) u) := by
        intro D
        induction D with
        | zero =>
          intro _ s hs0
          have hs_eq : s = 0 := by
            ext j
            simp only [Finsupp.coe_zero, Pi.zero_apply]
            by_contra hne
            have hj : j ∈ s.support := Finsupp.mem_support_iff.mpr hne
            have hle : s j ≤ s.degree := by
              rw [Finsupp.degree_apply]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
            exact absurd ((Nat.pos_of_ne_zero hne).trans_le (hle.trans_eq hs0)) (Nat.lt_irrefl 0)
          subst hs_eq
          exact ⟨1, by simpa using hd1, by simp⟩
        | succ D ih =>
          intro hDt s hsD
          have hne : s.support.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
            subst hemp; simp at hsD
          obtain ⟨j, hj⟩ := hne
          have h1sj : 1 ≤ s j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
          let s' : Fin m →₀ ℕ := s - Finsupp.single j 1
          have hs'_add : s' + Finsupp.single j 1 = s := tsub_add_cancel_of_le fun l ↦ by
            by_cases hlj : l = j
            · subst hlj; simpa using h1sj
            · simp [hlj]
          have hs'_deg : s'.degree = D := by
            have hadd : s'.degree + 1 = D + 1 := by
              calc s'.degree + 1 = s'.degree + (Finsupp.single j 1).degree := by
                      rw [Finsupp.degree_single]
                _ = (s' + Finsupp.single j 1).degree := (Finsupp.degree.map_add _ _).symm
                _ = D + 1 := by rw [hs'_add, hsD]
            omega
          obtain ⟨u, hu_deg, hu_mod⟩ := ih (by omega) s' hs'_deg
          have hstep1 : ModFall S t (MvPolynomial.monomial s (1 : k))
              (Polynomial.aeval (MvPolynomial.X 0) u * MvPolynomial.X j) := by
            have hms : MvPolynomial.monomial s (1 : k) =
                MvPolynomial.monomial s' (1 : k) * MvPolynomial.X j := by
              rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hs'_add]
            rw [hms]
            refine hu_mod.mul_right_of_deg le_rfl (MvPolynomial.X j) ?_
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have hs'_tot : (MvPolynomial.monomial s' (1 : k)).totalDegree ≤ D :=
              (MvPolynomial.totalDegree_monomial_le _ _).trans hs'_deg.le
            have hsub_deg : (MvPolynomial.monomial s' (1 : k) -
                Polynomial.aeval (MvPolynomial.X 0) u).totalDegree ≤ max D (d₁ - 1) :=
              (MvPolynomial.totalDegree_sub _ _).trans <|
                max_le (hs'_tot.trans (le_max_left _ _))
                  ((by rw [totalDegree_aeval_X]; omega :
                    (Polynomial.aeval (MvPolynomial.X 0) u : MvPolynomial (Fin m) k).totalDegree ≤
                      d₁ - 1).trans (le_max_right _ _))
            have hX_deg : (MvPolynomial.X j : MvPolynomial (Fin m) k).totalDegree = 1 :=
              MvPolynomial.totalDegree_X j
            rw [hX_deg]
            exact (Nat.add_le_add_right hsub_deg 1).trans (by omega)
          have hstep2 : ModFall S t
              (Polynomial.aeval (MvPolynomial.X 0) u * MvPolynomial.X j)
              (Polynomial.aeval (MvPolynomial.X 0) (u * gj j)) := by
            rw [map_mul]
            refine (hgj_mod j).mul_left_of_deg hpd₁_t (Polynomial.aeval (MvPolynomial.X 0) u) ?_
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have hX_le : (MvPolynomial.X j : MvPolynomial (Fin m) k).totalDegree ≤ 1 :=
              (MvPolynomial.totalDegree_X j).le
            have hsub_deg : (MvPolynomial.X j -
                Polynomial.aeval (MvPolynomial.X 0) (gj j) :
                  MvPolynomial (Fin m) k).totalDegree ≤ max 1 (d₁ - 1) :=
              (MvPolynomial.totalDegree_sub _ _).trans <|
                max_le (hX_le.trans (le_max_left _ _))
                  ((by rw [totalDegree_aeval_X]; have := hgj_deg j; omega :
                    (Polynomial.aeval (MvPolynomial.X 0) (gj j) :
                      MvPolynomial (Fin m) k).totalDegree ≤ d₁ - 1).trans (le_max_right _ _))
            rw [totalDegree_aeval_X]
            exact (Nat.add_le_add (show u.natDegree ≤ d₁ - 1 by omega) hsub_deg).trans (by omega)
          have hstep3 : ModFall S t
              (Polynomial.aeval (MvPolynomial.X 0) (u * gj j))
              (Polynomial.aeval (MvPolynomial.X 0) ((u * gj j) % f)) :=
            modFall_univar_mod_of_mem hf0 hfmem_t (u * gj j) <|
              Polynomial.natDegree_mul_le.trans (by have := hgj_deg j; omega)
          exact ⟨(u * gj j) % f, Polynomial.natDegree_mod_lt _ (by omega),
            hstep1.trans (hstep2.trans hstep3)⟩
      refine le_antisymm (fallSubspace_le_idealDeg S t) fun P hP ↦ ?_
      obtain ⟨hPI, hPdeg⟩ := Submodule.mem_inf.mp hP
      rw [mem_polyDegLe_iff] at hPdeg
      have hP_u : ∃ u : Polynomial k, u.natDegree < d₁ ∧
          ModFall S t P (Polynomial.aeval (MvPolynomial.X 0) u) := by
        have hmon : ∀ s : Fin m →₀ ℕ, ∃ u : Polynomial k, s ∈ P.support →
            u.natDegree < d₁ ∧
            ModFall S t (MvPolynomial.monomial s (P.coeff s))
              (Polynomial.aeval (MvPolynomial.X 0) u) := by
          intro s
          by_cases hs : s ∈ P.support
          · obtain ⟨u, hu_deg, hu_mod⟩ :=
              hmon_red s.degree ((MvPolynomial.le_totalDegree hs).trans hPdeg) s rfl
            refine ⟨Polynomial.C (P.coeff s) * u, fun _ ↦ ⟨?_, ?_⟩⟩
            · exact (Polynomial.natDegree_C_mul_le _ _).trans_lt hu_deg
            · have hsm := hu_mod.smul (P.coeff s)
              change ModFall S t (P.coeff s • MvPolynomial.monomial s (1 : k))
                (P.coeff s • Polynomial.aeval (MvPolynomial.X 0) u) at hsm
              rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, Algebra.smul_def] at hsm
              rw [map_mul, Polynomial.aeval_C]
              exact hsm
          · exact ⟨0, fun h ↦ absurd h hs⟩
        choose u hu using hmon
        refine ⟨∑ s ∈ P.support, u s, ?_, ?_⟩
        · refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
          rw [Finset.fold_max_lt]
          exact ⟨hd1, fun s hs ↦ (hu s hs).1⟩
        · rw [map_sum]
          conv_lhs => rw [P.as_sum]
          exact ModFall.sum P.support fun s hs ↦ (hu s hs).2
      obtain ⟨u, hu_deg, hPu⟩ := hP_u
      let r : Polynomial k := u % h
      have hPr : ModFall S t P (Polynomial.aeval (MvPolynomial.X 0) r) :=
        hPu.trans (modFall_univar_mod_of_mem hh_monic.ne_zero hh_mem_t u
          (hu_deg.le.trans (hd₁_le.trans (Nat.le_trans (Nat.le_mul_of_pos_right d hp.pos) ht))))
      have hr_deg : r.natDegree < h.natDegree :=
        Polynomial.natDegree_mod_lt u (Nat.ne_of_gt hhpos)
      have hrI : Polynomial.aeval (MvPolynomial.X (0 : Fin m)) r ∈ Ideal.span S :=
        hPr.mem_idealSpan_iff.mp hPI
      have hr_roots : ∀ a ∈ h.roots.toFinset, r.eval a = 0 := by
        intro a ha
        have hha : h.eval a = 0 :=
          (Polynomial.mem_roots hh_monic.ne_zero).mp (Multiset.mem_toFinset.mp ha)
        have hfa : f.eval a = 0 := by
          obtain ⟨q, hq⟩ := hh_dvd_f; simp [hq, hha]
        have hpt : (fun j : Fin m ↦ a ^ p ^ j.val) ∈ MvPolynomial.zeroLocus k (Ideal.span S) := by
          rw [MvPolynomial.zeroLocus_span]
          intro q hq
          change q ∈ univarFrobSystem k p m f at hq
          rw [mem_univarFrobSystem_iff] at hq
          rcases hq with rfl | ⟨j, rfl⟩
          · have : MvPolynomial.aeval (fun j : Fin m ↦ a ^ p ^ j.val)
                (Polynomial.aeval (MvPolynomial.X (0 : Fin m) : MvPolynomial (Fin m) k) f) =
                f.eval a := by
              have hae : f.eval a = Polynomial.aeval a f := rfl
              rw [hae]
              have hc : (MvPolynomial.aeval (fun j : Fin m ↦ a ^ p ^ j.val)).comp
                  (Polynomial.aeval (MvPolynomial.X (0 : Fin m) : MvPolynomial (Fin m) k)) =
                  Polynomial.aeval a := by
                apply Polynomial.algHom_ext; simp
              exact AlgHom.congr_fun hc f
            rw [this, hfa]
          · simp only [map_sub, map_pow, MvPolynomial.aeval_X, sub_eq_zero]
            exact pow_p_pow_fin_succ hcard a j
        have hev := hpt _ hrI
        have hr_eq : MvPolynomial.aeval (fun j : Fin m ↦ a ^ p ^ j.val)
            (Polynomial.aeval (MvPolynomial.X (0 : Fin m) : MvPolynomial (Fin m) k) r) =
            r.eval a := by
          have hae : r.eval a = Polynomial.aeval a r := rfl
          rw [hae]
          have hc : (MvPolynomial.aeval (fun j : Fin m ↦ a ^ p ^ j.val)).comp
              (Polynomial.aeval (MvPolynomial.X (0 : Fin m) : MvPolynomial (Fin m) k)) =
              Polynomial.aeval a := by
            apply Polynomial.algHom_ext; simp
          exact AlgHom.congr_fun hc r
        rwa [hr_eq] at hev
      have hr0 : r = 0 := by
        by_contra hrne
        have hcard_h : h.roots.toFinset.card = h.natDegree := by
          have hn := monic_dvd_fieldPoly_eq_nodal hh_monic hh_dvd_e
          conv_rhs => rw [hn, Lagrange.natDegree_nodal]
        have hsub : h.roots.toFinset ⊆ r.roots.toFinset := fun a ha ↦
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hrne).mpr (hr_roots a ha))
        have hle : h.natDegree ≤ r.natDegree := by
          rw [← hcard_h]
          exact (Finset.card_le_card hsub).trans
            ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' r))
        exact absurd (hle.trans_lt hr_deg) (Nat.lt_irrefl _)
      rw [hr0, map_zero] at hPr
      exact modFall_zero_right.mp hPr

private lemma span_and_deg_of_rho_lam [Field k] {n d : ℕ}
    {g : Fin n → MvPolynomial (Fin n) k} {f : Fin n → Polynomial k}
    {ρ lam : Matrix.GeneralLinearGroup (Fin n) k}
    (hg_deg : ∀ i, (g i).totalDegree ≤ d)
    (hg_eq : ∀ i, g i = ∑ j, MvPolynomial.C (ρ.1 i j) * pullbackGL lam (inCoord j (f j))) :
    Submodule.span k (pullbackPolySet lam⁻¹ (Set.range g)) =
      Submodule.span k (Set.range fun j ↦ inCoord j (f j)) ∧
    (∀ j, (f j).natDegree ≤ d) := by
  have hpull : ∀ i, pullbackGL lam⁻¹ (g i) =
      ∑ j, MvPolynomial.C (ρ.1 i j) * inCoord j (f j) := fun i ↦ by
    rw [hg_eq i, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hC : pullbackGL lam⁻¹ (MvPolynomial.C (ρ.1 i j)) = MvPolynomial.C (ρ.1 i j) := by
      simpa [MvPolynomial.algebraMap_eq] using AlgEquiv.commutes (pullbackGL lam⁻¹) (ρ.1 i j)
    rw [map_mul, hC, ← pullbackGL_symm, AlgEquiv.symm_apply_apply]
  have hinv : ∀ j, inCoord j (f j) =
      ∑ i, MvPolynomial.C (ρ⁻¹.1 j i) * pullbackGL lam⁻¹ (g i) := fun j ↦ by
    simp_rw [hpull, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hmul : ∀ l, ∑ i, MvPolynomial.C (ρ⁻¹.1 j i) *
        (MvPolynomial.C (ρ.1 i l) * inCoord l (f l)) =
        MvPolynomial.C ((ρ⁻¹.1 * ρ.1) j l) * inCoord l (f l) := fun l ↦ by
      simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, Matrix.mul_apply]
    simp_rw [hmul]
    have hone : ρ⁻¹.1 * ρ.1 = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hone, Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [Ne.symm hlj]
    · intro h; exact absurd (Finset.mem_univ j) h
  refine ⟨le_antisymm ?_ ?_, fun j ↦ ?_⟩
  · rw [Submodule.span_le]
    intro p hp
    rw [mem_pullbackPolySet_iff] at hp
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hp
    rw [hpull i]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change inCoord j (f j) ∈ Submodule.span k (pullbackPolySet lam⁻¹ (Set.range g))
    rw [hinv j]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (mem_pullbackPolySet_iff.mpr ⟨g i, ⟨i, rfl⟩, rfl⟩))
  · rw [← totalDegree_inCoord j (f j), hinv j]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [MvPolynomial.totalDegree_C, zero_add, totalDegree_pullbackGL]
      exact hg_deg i

/-- **Finite-field rational-point last fall degree bound**: let $k$ be a finite field of
cardinality $q$, and suppose $\vec{g} = \rho \circ \vec{f} \circ \lambda$ with
$\rho, \lambda \in \mathrm{GL}_n(k)$, $f_i \in k[X_i]$, and $\deg g_i \le d$ for all $i$. Then
$d_{\mathcal{G} \cup \mathcal{E}} \le d + q$. -/
theorem lastFallDegree_union_fieldEqSet_le [Field k] [Fintype k] {n d : ℕ}
    {g : Fin n → MvPolynomial (Fin n) k} {f : Fin n → Polynomial k}
    {ρ lam : Matrix.GeneralLinearGroup (Fin n) k}
    (hg_deg : ∀ i, (g i).totalDegree ≤ d)
    (hg_eq : ∀ i, g i = ∑ j, MvPolynomial.C (ρ.1 i j) * pullbackGL lam (inCoord j (f j))) :
    lastFallDegree (Set.range g ∪ fieldEqSet (Fin n) k) ≤ d + Fintype.card k := by
  classical
  obtain ⟨hspan, hf_deg⟩ := span_and_deg_of_rho_lam hg_deg hg_eq
  rw [← lastFallDegree_pullback_union_fieldEqSet lam⁻¹ (Set.range g)]
  refine lastFallDegree_union_le_of_deg_le_of_span_eq (d := d) ?_ ?_ hspan (Nat.le_add_right _ _) ?_
  · intro p hp
    rw [mem_pullbackPolySet_iff] at hp
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hp
    rw [totalDegree_pullbackGL]; exact hg_deg i
  · rintro _ ⟨i, rfl⟩; rw [totalDegree_inCoord]; exact hf_deg i
  · let F' : Set (MvPolynomial (Fin n) k) :=
      (Set.range fun i ↦ inCoord i (f i)) ∪ fieldEqSet (Fin n) k
    let ePoly : Polynomial k := Polynomial.X ^ Fintype.card k - Polynomial.X
    have he_eq : ePoly = Lagrange.nodal (Finset.univ : Finset k) id :=
      nodal_univ_eq_X_pow_card_sub_X.symm
    have he_ne : ePoly ≠ 0 := by
      rw [he_eq]; exact (Lagrange.nodal_monic (v := id)).ne_zero
    have he_deg : ePoly.natDegree = Fintype.card k := by
      rw [he_eq, Lagrange.natDegree_nodal]; simp
    let h0 : Fin n → Polynomial k := fun i ↦ EuclideanDomain.gcd ePoly (f i)
    have hh0_ne : ∀ i, h0 i ≠ 0 := fun i hzero ↦
      he_ne (zero_dvd_iff.mp (hzero ▸ EuclideanDomain.gcd_dvd_left ePoly (f i)))
    let h : Fin n → Polynomial k := fun i ↦ h0 i * Polynomial.C (h0 i).leadingCoeff⁻¹
    have hh_monic : ∀ i, (h i).Monic := fun i ↦ Polynomial.monic_mul_leadingCoeff_inv (hh0_ne i)
    have hh_ass : ∀ i, Associated (h0 i) (h i) := fun i ↦
      ⟨⟨Polynomial.C (h0 i).leadingCoeff⁻¹, Polynomial.C (h0 i).leadingCoeff,
        by rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr (hh0_ne i)),
          map_one],
        by rw [← map_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr (hh0_ne i)),
          map_one]⟩, rfl⟩
    let V : Fin n → Finset k := fun i ↦ (h i).roots.toFinset
    have hh_nodal : ∀ i, h i = Lagrange.nodal (V i) id := fun i ↦
      monic_dvd_fieldPoly_eq_nodal (hh_monic i)
        (dvd_trans (hh_ass i).dvd' (EuclideanDomain.gcd_dvd_left ePoly (f i)))
    refine lastFallDegree_le_of_prod_zeroLocus_of_nodal_mem (V := V) ?_ ?_
    · intro p hp x hx
      have hxZ : x ∈ MvPolynomial.zeroLocus k (Ideal.span F') := by
        rw [MvPolynomial.zeroLocus_span]
        intro q hq
        rcases hq with ⟨i, rfl⟩ | hmem
        · have hhi : (h i).eval (x i) = 0 := by
            rw [hh_nodal i, eval_nodal_id_eq_zero_iff]; exact hx i
          obtain ⟨q', hq'⟩ := dvd_trans (hh_ass i).dvd' (EuclideanDomain.gcd_dvd_right ePoly (f i))
          simp [hq', hhi]
        · rw [mem_fieldEqSet_iff] at hmem
          obtain ⟨i, rfl⟩ := hmem
          simp [FiniteField.pow_card]
      simpa using hxZ p hp
    · intro i
      have hfi_mem : inCoord i (f i) ∈ fallSubspace F' (d + Fintype.card k) :=
        subset_fallSubspace (Or.inl ⟨i, rfl⟩)
          (by rw [totalDegree_inCoord]; exact (hf_deg i).trans (Nat.le_add_right _ _))
      have hei_mem : inCoord i ePoly ∈ fallSubspace F' (d + Fintype.card k) := by
        have hmem : inCoord i ePoly ∈ fieldEqSet (Fin n) k :=
          mem_fieldEqSet_iff.mpr ⟨i, by simp [ePoly]⟩
        exact subset_fallSubspace (Or.inr hmem)
          (by rw [totalDegree_inCoord, he_deg]; exact Nat.le_add_left _ _)
      obtain ⟨A, B, hAB, hAdeg, hBdeg⟩ := exists_bezout_deg_le ePoly (f i) he_ne
      have hsum_le : ePoly.natDegree + (f i).natDegree ≤ d + Fintype.card k := by
        rw [he_deg]; have := hf_deg i; omega
      have hh0_mem : inCoord i (h0 i) ∈ fallSubspace F' (d + Fintype.card k) := by
        change inCoord i (EuclideanDomain.gcd ePoly (f i)) ∈ _
        rw [← hAB, map_add, map_mul, map_mul]
        refine add_mem ?_ ?_
        · refine mul_mem_fallSubspace hfi_mem (inCoord i A) ?_
          rw [← map_mul, totalDegree_inCoord]; exact hAdeg.trans hsum_le
        · refine mul_mem_fallSubspace hei_mem (inCoord i B) ?_
          rw [← map_mul, totalDegree_inCoord]; exact hBdeg.trans hsum_le
      have hh_mem : inCoord i (h i) ∈ fallSubspace F' (d + Fintype.card k) := by
        dsimp only [h]
        rw [map_mul, inCoord_C, mul_comm, MvPolynomial.C_mul']
        exact Submodule.smul_mem _ _ hh0_mem
      have hnod : ∏ a ∈ V i, (MvPolynomial.X i - MvPolynomial.C a) = inCoord i (h i) := by
        rw [hh_nodal i, Lagrange.nodal_eq, map_prod]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        simp
      rw [hnod]
      exact hh_mem

/-- **Frobenius-chain rational-point last fall degree bound**: over a finite field $k$ with
$|k| = p^m$ ($p$ prime, $m \ge 1$), if $\vec{g} = \rho \circ \vec{f} \circ \lambda$ with
$\rho, \lambda \in \mathrm{GL}_n(k)$, $f_i \in k[X_i]$, and $\deg g_i \le d$ for all $i$, then
the Frobenius-chain lifted system satisfies $d_{\mathcal{G} \cup \mathcal{E}'} \le d p$. -/
theorem lastFallDegree_union_frobeniusChainSet_le [Field k] [Fintype k] {p m n d : ℕ} [NeZero m]
    (hp : Nat.Prime p) (hcard : Fintype.card k = p ^ m)
    {g : Fin n → MvPolynomial (Fin n) k} {f : Fin n → Polynomial k}
    {ρ lam : Matrix.GeneralLinearGroup (Fin n) k}
    (hg_deg : ∀ i, (g i).totalDegree ≤ d)
    (hg_eq : ∀ i, g i = ∑ j, MvPolynomial.C (ρ.1 i j) * pullbackGL lam (inCoord j (f j))) :
    lastFallDegree (liftBlockZeroSet m (Set.range g) ∪ frobeniusChainSet (Fin n) k p m) ≤
      d * p := by
  obtain ⟨hspan, hf_deg⟩ := span_and_deg_of_rho_lam hg_deg hg_eq
  rw [lastFallDegree_union_frobeniusChainSet_eq_pullback hp hcard lam⁻¹ (Set.range g)]
  have hspan_lift :
      Submodule.span k (liftBlockZeroSet m (pullbackPolySet lam⁻¹ (Set.range g))) =
        Submodule.span k (liftBlockZeroSet m (Set.range fun i ↦ inCoord i (f i))) := by
    have h := congrArg (Submodule.map (liftBlockZero (Fin n) m k).toLinearMap) hspan
    simpa [Submodule.map_span, liftBlockZeroSet_def] using h
  refine lastFallDegree_union_le_of_deg_le_of_span_eq (d := d) ?_ ?_ hspan_lift
    (Nat.le_mul_of_pos_right d hp.pos) ?_
  · intro q hq
    rw [mem_liftBlockZeroSet_iff] at hq
    obtain ⟨p₀, hp₀, rfl⟩ := hq
    rw [mem_pullbackPolySet_iff] at hp₀
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hp₀
    rw [totalDegree_liftBlockZero, totalDegree_pullbackGL]; exact hg_deg i
  · intro q hq
    rw [mem_liftBlockZeroSet_iff] at hq
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hq
    rw [totalDegree_liftBlockZero, totalDegree_inCoord]; exact hf_deg i
  · have hunion :
        liftBlockZeroSet m (Set.range fun i ↦ inCoord i (f i)) ∪ frobeniusChainSet (Fin n) k p m =
          ⋃ i : Fin n, MvPolynomial.rename (fun j : Fin m ↦ (i, j)) ''
            univarFrobSystem k p m (f i) := by
      ext q
      simp only [Set.mem_union, mem_liftBlockZeroSet_iff, Set.mem_range, mem_frobeniusChainSet_iff,
        Set.mem_iUnion, Set.mem_image, mem_univarFrobSystem_iff]
      constructor
      · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
        · refine ⟨i, Polynomial.aeval (MvPolynomial.X 0) (f i), Or.inl rfl, ?_⟩
          have hc : (MvPolynomial.rename (fun j : Fin m ↦ (i, j))).comp
              (Polynomial.aeval (MvPolynomial.X (0 : Fin m))) =
              (liftBlockZero (Fin n) m k).comp (inCoord i) := by
            apply Polynomial.algHom_ext
            simp [liftBlockZero_def, inCoord_def]
          exact AlgHom.congr_fun hc (f i)
        · exact ⟨i, MvPolynomial.X j ^ p - MvPolynomial.X (j + 1), Or.inr ⟨j, rfl⟩, by simp⟩
      · rintro ⟨i, _, rfl | ⟨j, rfl⟩, rfl⟩
        · left
          refine ⟨inCoord i (f i), ⟨i, rfl⟩, ?_⟩
          have hc : (liftBlockZero (Fin n) m k).comp (inCoord i) =
              (MvPolynomial.rename (fun j : Fin m ↦ (i, j))).comp
                (Polynomial.aeval (MvPolynomial.X (0 : Fin m))) := by
            apply Polynomial.algHom_ext
            simp [liftBlockZero_def, inCoord_def]
          exact AlgHom.congr_fun hc (f i)
        · exact Or.inr ⟨(i, j), by simp⟩
    rw [hunion]
    exact lastFallDegree_disjoint_blocks_le (fun i ↦ univarFrobSystem k p m (f i))
      (fun i ↦ lastFallDegree_univarFrobSystem_le hp hcard (hf_deg i))

end Theorem35

/-! ### Joint Non-Vacuity Benchmark over $\mathbb{F}_4$ -/

section NonVacuityBenchmark

/-- Joint non-vacuity witness instantiating both the $d + q$ field-equation bound and the
$d p$ Frobenius-chain bound over $k = \mathbb{F}_4 = \mathrm{GaloisField}\, 2\, 2$
($p = 2, m = 2, q = 4$) with $n = 2$, the nontrivial shear matrix
$\lambda = \rho = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{F}_4)$,
and quadratic univariate polynomials $f_0(X) = X^2 + X$, $f_1(X) = X^2 + 1$. -/
theorem intended_domain_fieldEquations_benchmark :
    let k := GaloisField 2 2
    let _ : Fintype k := Fintype.ofFinite k
    let S : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![1, 1], ![0, 1]]
    have hS : S * S = 1 := by
      have h2 : (1 : k) + 1 = 0 := by
        simpa [one_add_one_eq_two] using (CharP.cast_eq_zero k 2)
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, h2]
    let lam : Matrix.GeneralLinearGroup (Fin 2) k := ⟨S, S, hS, hS⟩
    let f : Fin 2 → Polynomial k := ![Polynomial.X ^ 2 + Polynomial.X, Polynomial.X ^ 2 + 1]
    let g : Fin 2 → MvPolynomial (Fin 2) k :=
      fun i ↦ ∑ j, MvPolynomial.C (lam.1 i j) * pullbackGL lam (inCoord j (f j))
    (∀ i, (g i).totalDegree ≤ 2) ∧
    (lastFallDegree (Set.range g ∪ fieldEqSet (Fin 2) k) ≤ 6) ∧
    (lastFallDegree (liftBlockZeroSet 2 (Set.range g) ∪ frobeniusChainSet (Fin 2) k 2 2) ≤ 4) := by
  intro k _ S hS lam f g
  have hcard : Fintype.card k = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by norm_num)
  have hf_deg : ∀ j, (f j).natDegree ≤ 2 := fun j ↦ by
    fin_cases j
    · refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp [Polynomial.natDegree_X]
    · refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp
  have hg_deg : ∀ i, (g i).totalDegree ≤ 2 := fun i ↦ by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [MvPolynomial.totalDegree_C, zero_add, totalDegree_pullbackGL, totalDegree_inCoord]
      exact hf_deg j
  have h1 : lastFallDegree (Set.range g ∪ fieldEqSet (Fin 2) k) ≤ 2 + Fintype.card k :=
    lastFallDegree_union_fieldEqSet_le (ρ := lam) (lam := lam) hg_deg (fun _ ↦ rfl)
  have h2 : lastFallDegree (liftBlockZeroSet 2 (Set.range g) ∪ frobeniusChainSet (Fin 2) k 2 2) ≤
      2 * 2 :=
    lastFallDegree_union_frobeniusChainSet_le (ρ := lam) (lam := lam) Nat.prime_two hcard
      hg_deg (fun _ ↦ rfl)
  exact ⟨hg_deg, by simpa [hcard] using h1, h2⟩

end NonVacuityBenchmark

end

end Papers.arxiv_2201_00653
