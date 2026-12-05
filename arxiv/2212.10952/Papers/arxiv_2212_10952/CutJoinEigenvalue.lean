module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Alexandrov, "On W-operators and
   superintegrability for dessins d'enfant", arXiv:2212.10952 (v1),
   https://arxiv.org/abs/2212.10952, DOI: https://doi.org/10.1140/epjc/s10052-023-11308-1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import Papers.arxiv_2212_10952.PermCutJoin

/-!
# Cut-and-Join Eigenvalue of $\widehat{W}_0$ on Schur Polynomials

Proves the cut-and-join action of the operator $\widehat{W}_0$ (Eq. (1) of `arXiv:2212.10952v1`)
on time-variable Schur polynomials `timeSchur R lam`:

* `Papers.arxiv_2212_10952.eulerOp_apply_of_isWeightedHomogeneous`:
  Euler degree identity $\sum_{k \ge 1} k t_k \partial_k f = d \cdot f$ for weighted-homogeneous
  polynomials of weight `d`.
* `Papers.arxiv_2212_10952.cutJoin_permTimePsum`:
  cut-and-join action on permutation-indexed power sums
  $(\mathrm{cutJoinA} + \mathrm{cutJoinB})(p_\sigma) = \sum_{u < v} p_{\sigma \cdot (u, v)}$.
* `Papers.arxiv_2212_10952.wZero_timeSchur`:
  eigenvalue theorem $\widehat{W}_0(s_\lambda({\bf t})) =
  \bigl(\sum_{(i,j)\in\lambda}(j - i) + N |\lambda|\bigr) s_\lambda({\bf t})$.

## Source correspondence

`MM.tex` (`arXiv:2212.10952v1`), Section 2 (around Eqs. (1),
(6)–(8)).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10952

open Finset MvPolynomial
open YoungDiagram (ofPartition)

/-! ### 1. Euler operator eigenvalue on weighted-homogeneous polynomials -/

section EulerEigenvalue

variable (R : Type*) [CommRing R]

private lemma timePsum_mul_pderiv_monomial (α : ℕ+ →₀ ℕ) (c : R) (k : ℕ+) :
    timePsum R k * MvPolynomial.pderiv k (MvPolynomial.monomial α c) =
      if k ∈ α.support then ((k : ℕ) * α k : R) • MvPolynomial.monomial α c else 0 := by
  rw [timePsum_def, MvPolynomial.pderiv_monomial]
  by_cases hk : k ∈ α.support
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    have hadd : Finsupp.single k 1 + (α - Finsupp.single k 1) = α := by
      ext j
      rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hjk
      · subst hjk
        have hkpos : 0 < α k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
        omega
      · omega
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_assoc, ← pow_one (MvPolynomial.X k),
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.C_mul_monomial, one_mul, hadd, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      MvPolynomial.C_mul_monomial]
    congr 1
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Finsupp.notMem_support_iff.mp hk, Nat.cast_zero,
      mul_zero, MvPolynomial.monomial_zero, mul_zero]

/-- On any weighted-homogeneous polynomial $p \in R[{\bf t}]$ of weight $d$, the Euler operator
satisfies $\sum_{k \ge 1} k t_k \partial_k p = d \cdot p$. -/
theorem eulerOp_apply_of_isWeightedHomogeneous {d : ℕ} {p : MvPolynomial ℕ+ R}
    (hp : p.IsWeightedHomogeneous PNat.val d) :
    eulerOp R p = (d : R) • p := by
  rw [eulerOp_apply_eq_sum R p le_rfl]
  conv_lhs =>
    arg 2; ext k
    rw [show p = ∑ α ∈ p.support, MvPolynomial.monomial α (p.coeff α) from p.as_sum,
      map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [p.as_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hwt : Finsupp.weight PNat.val α = d := hp (MvPolynomial.mem_support_iff.mp hα)
  simp_rw [timePsum_mul_pderiv_monomial R α (p.coeff α)]
  have hsub : α.support ⊆ pnatIcc (polyMaxVar R p) := fun k hk ↦
    mem_pnatIcc_iff.mpr ((le_monMaxVar hk).trans (monMaxVar_le_polyMaxVar hα))
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
    ← Finset.sum_smul]
  congr 1
  rw [← hwt, Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul, Nat.cast_sum, Nat.cast_mul, mul_comm]

theorem eulerOp_timeSchur [Algebra ℚ R] {d : ℕ} (lam : d.Partition) :
    eulerOp R (timeSchur R lam) = (d : R) • timeSchur R lam :=
  eulerOp_apply_of_isWeightedHomogeneous R (isWeightedHomogeneous_timeSchur R lam)

end EulerEigenvalue

/-! ### 2. Cut-and-join operators on `timePsum` products -/

section ProductCutJoin

variable (R : Type*) [CommRing R]

private lemma polyMaxVar_prod_le {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial ℕ+ R) {B : ℕ} (h : ∀ i ∈ s, polyMaxVar R (g i) ≤ B) :
    polyMaxVar R (∏ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ← MvPolynomial.C_1, polyMaxVar_C]
    exact Nat.zero_le B
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine (polyMaxVar_mul_le R _ _).trans (max_le (h a (Finset.mem_insert_self a s)) ?_)
    exact ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)

private lemma two_mul_inv_two [Algebra ℚ R] :
    (2 : R) * algebraMap ℚ R (2 : ℚ)⁻¹ = 1 := by
  rw [← Nat.cast_two (R := R), ← map_natCast (algebraMap ℚ R) 2, ← map_mul, Nat.cast_two,
    mul_inv_cancel₀ (by norm_num), map_one]

private lemma pderiv_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → MvPolynomial ℕ+ R) (r : ℕ+) :
    MvPolynomial.pderiv r (∏ i ∈ s, g i) =
      ∑ i ∈ s, MvPolynomial.pderiv r (g i) * ∏ j ∈ s.erase i, g j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih, Finset.mul_sum,
      Finset.sum_insert ha, Finset.erase_insert ha]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]
    ring

private lemma pderiv_prod_timePsum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ+) (r : ℕ+) :
    MvPolynomial.pderiv r (∏ i : ι, timePsum R (f i)) =
      ∑ i : ι, if f i = r then
        ((r : ℕ) : R) • ∏ j ∈ Finset.univ.erase i, timePsum R (f j)
      else 0 := by
  rw [pderiv_finset_prod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_timePsum]
  by_cases h : f i = r
  · subst h
    simp only [ite_true, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  · simp [Ne.symm h, h]

private lemma pderiv_pderiv_prod_timePsum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ+) (k m : ℕ+) :
    MvPolynomial.pderiv k (MvPolynomial.pderiv m (∏ i : ι, timePsum R (f i))) =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        if f i = m ∧ f j = k then
          ((k : ℕ) * (m : ℕ) : R) •
            ∏ q ∈ (Finset.univ.erase i).erase j, timePsum R (f q)
        else 0 := by
  rw [pderiv_prod_timePsum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hm : f i = m
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), Derivation.map_smul, pderiv_finset_prod,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pderiv_timePsum]
    by_cases hk : f j = k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk.symm h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hm, hk⟩ h), hk,
        ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, smul_smul, mul_comm ((m : ℕ) : R)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk), zero_mul, smul_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hk)]
  · simp only [hm, ite_false, false_and, Finset.sum_const_zero, map_zero]

private lemma cutJoinA_prod_timePsum [Algebra ℚ R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ+) :
    (2 : R) • cutJoinA R (∏ i : ι, timePsum R (f i)) =
      ∑ i : ι, ((f i : ℕ) : R) •
        ∑ k ∈ pnatIcc ((f i : ℕ) - 1),
          timePsum R k *
            timePsum R (Nat.succPNat ((f i : ℕ) - (k : ℕ) - 1)) *
            ∏ q ∈ Finset.univ.erase i, timePsum R (f q) := by
  let B := Finset.univ.sup (fun i : ι ↦ (f i : ℕ)) + 1
  have hB : polyMaxVar R (∏ i : ι, timePsum R (f i)) ≤ B := by
    refine polyMaxVar_prod_le R _ _ fun i _ ↦ ?_
    exact (polyMaxVar_timePsum R (f i)).trans
      (Nat.le_trans (Finset.le_sup (f := fun j : ι ↦ (f j : ℕ)) (Finset.mem_univ i)) (by omega))
  rw [cutJoinA_apply_eq_sum R _ hB, smul_smul, two_mul_inv_two R, one_smul]
  simp_rw [pderiv_prod_timePsum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := pnatIcc B) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm (s := pnatIcc B) (t := pnatIcc B)]
  have hiB : (f i : ℕ) ≤ B :=
    (Finset.le_sup (f := fun j : ι ↦ (f j : ℕ)) (Finset.mem_univ i)).trans (by omega)
  have hinner : ∀ k ∈ pnatIcc B,
      (∑ m ∈ pnatIcc B, timePsum R k * timePsum R m *
        if f i = k + m then
          (((k + m : ℕ+) : ℕ) : R) • ∏ q ∈ Finset.univ.erase i, timePsum R (f q)
        else 0) =
      if k ∈ pnatIcc ((f i : ℕ) - 1) then
        ((f i : ℕ) : R) • (timePsum R k *
          timePsum R (Nat.succPNat ((f i : ℕ) - (k : ℕ) - 1)) *
          ∏ q ∈ Finset.univ.erase i, timePsum R (f q))
      else 0 := fun k _ ↦ by
    by_cases hk : k ∈ pnatIcc ((f i : ℕ) - 1)
    · have hkl : (k : ℕ) < (f i : ℕ) := by
        have := mem_pnatIcc_iff.mp hk; have := (f i).pos; omega
      let m₀ : ℕ+ := Nat.succPNat ((f i : ℕ) - (k : ℕ) - 1)
      have hm₀_val : (m₀ : ℕ) = (f i : ℕ) - (k : ℕ) := by
        simp only [m₀, Nat.succPNat_coe]; omega
      have hm₀B : m₀ ∈ pnatIcc B := mem_pnatIcc_iff.mpr (by omega)
      have hiff : ∀ m : ℕ+, f i = k + m ↔ m = m₀ := fun m ↦ by
        rw [← PNat.coe_inj, ← PNat.coe_inj, PNat.add_coe, hm₀_val]; omega
      have hcongr : ∀ m ∈ pnatIcc B,
          timePsum R k * timePsum R m *
            (if f i = k + m then
              (((k + m : ℕ+) : ℕ) : R) • ∏ q ∈ Finset.univ.erase i, timePsum R (f q)
            else 0) =
          if m = m₀ then ((f i : ℕ) : R) • (timePsum R k * timePsum R m₀ *
            ∏ q ∈ Finset.univ.erase i, timePsum R (f q)) else 0 := fun m _ ↦ by
        by_cases h : m = m₀
        · subst h
          have heq : f i = k + m₀ := (hiff m₀).mpr rfl
          simp only [heq, ite_true, mul_smul_comm]
        · have hne : f i ≠ k + m := mt (hiff m).mp h
          simp [h, hne]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd hm₀B h), ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hkge : (f i : ℕ) ≤ (k : ℕ) := by
        have hnot := mt mem_pnatIcc_iff.mpr hk; have := (f i).pos; omega
      have hne : f i ≠ k + m := fun heq ↦ by
        have hv := congrArg PNat.val heq; simp only [PNat.add_coe] at hv
        have := m.pos; omega
      simp [hne]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (fun k hk ↦ mem_pnatIcc_of_le (by omega) hk), Finset.smul_sum]

private lemma cutJoinB_prod_timePsum [Algebra ℚ R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ+) :
    (2 : R) • cutJoinB R (∏ i : ι, timePsum R (f i)) =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        ((f i : ℕ) * (f j : ℕ) : R) •
          (timePsum R (f i + f j) *
            ∏ q ∈ (Finset.univ.erase i).erase j, timePsum R (f q)) := by
  let B := Finset.univ.sup (fun i : ι ↦ (f i : ℕ)) + 1
  have hB : polyMaxVar R (∏ i : ι, timePsum R (f i)) ≤ B := by
    refine polyMaxVar_prod_le R _ _ fun i _ ↦ ?_
    exact (polyMaxVar_timePsum R (f i)).trans
      (Nat.le_trans (Finset.le_sup (f := fun j : ι ↦ (f j : ℕ)) (Finset.mem_univ i)) (by omega))
  rw [cutJoinB_apply_eq_sum R _ hB, smul_smul, two_mul_inv_two R, one_smul]
  simp_rw [pderiv_pderiv_prod_timePsum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := pnatIcc B) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := pnatIcc B) (t := Finset.univ.erase i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiB : f i ∈ pnatIcc B := mem_pnatIcc_iff.mpr
    ((Finset.le_sup (f := fun q : ι ↦ (f q : ℕ)) (Finset.mem_univ i)).trans (by omega))
  have hjB : f j ∈ pnatIcc B := mem_pnatIcc_iff.mpr
    ((Finset.le_sup (f := fun q : ι ↦ (f q : ℕ)) (Finset.mem_univ j)).trans (by omega))
  have hcongr : ∀ k ∈ pnatIcc B,
      (∑ m ∈ pnatIcc B, timePsum R (k + m) *
        if f i = m ∧ f j = k then
          ((k : ℕ) * (m : ℕ) : R) • ∏ q ∈ (Finset.univ.erase i).erase j, timePsum R (f q)
        else 0) =
      if k = f j then
        ((f i : ℕ) * (f j : ℕ) : R) • (timePsum R (f i + f j) *
          ∏ q ∈ (Finset.univ.erase i).erase j, timePsum R (f q))
      else 0 := fun k _ ↦ by
    by_cases hk : k = f j
    · subst hk
      have hterm : ∀ m ∈ pnatIcc B,
          timePsum R (f j + m) *
            (if f i = m ∧ f j = f j then
              ((f j : ℕ) * (m : ℕ) : R) • ∏ q ∈ (Finset.univ.erase i).erase j, timePsum R (f q)
            else 0) =
          if m = f i then
            ((f i : ℕ) * (f j : ℕ) : R) • (timePsum R (f i + f j) *
              ∏ q ∈ (Finset.univ.erase i).erase j, timePsum R (f q))
          else 0 := fun m _ ↦ by
        by_cases hm : m = f i
        · subst hm; simp only [ite_true, and_self, mul_smul_comm, mul_comm, add_comm]
        · simp [Ne.symm hm, hm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd hiB h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp [Ne.symm hk]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd hjB h)]

end ProductCutJoin

/-! ### 3. Cut-and-join action on `permTimePsum` -/

section PermAction

variable (R : Type*) [CommRing R] [Algebra ℚ R]

private lemma cutJoin_permTimePsum_rat {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    cutJoinA ℚ (permTimePsum ℚ σ) + cutJoinB ℚ (permTimePsum ℚ σ) =
      ∑ p ∈ Equiv.Perm.transpositionPairs d, permTimePsum ℚ (σ * Equiv.swap p.1 p.2) := by
  classical
  have h2sum : (2 : ℚ) • ∑ p ∈ Equiv.Perm.transpositionPairs d,
      permTimePsum ℚ (σ * Equiv.swap p.1 p.2) =
      ∑ u : Fin d, ∑ v ∈ Finset.univ.erase u, permTimePsum ℚ (σ * Equiv.swap u v) := by
    have hsplit_off : (∑ u : Fin d, ∑ v ∈ Finset.univ.erase u,
        permTimePsum ℚ (σ * Equiv.swap u v)) =
        (∑ u : Fin d, ∑ v ∈ Finset.univ.filter (fun v : Fin d ↦ u < v),
          permTimePsum ℚ (σ * Equiv.swap u v)) +
        (∑ u : Fin d, ∑ v ∈ Finset.univ.filter (fun v : Fin d ↦ v < u),
          permTimePsum ℚ (σ * Equiv.swap u v)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hdisj : Disjoint (Finset.univ.filter (fun v : Fin d ↦ u < v))
          (Finset.univ.filter (fun v : Fin d ↦ v < u)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (lt_asymm h1 h2)
      have hunion : Finset.univ.erase u =
          Finset.univ.filter (fun v : Fin d ↦ u < v) ∪
            Finset.univ.filter (fun v : Fin d ↦ v < u) := by
        ext v
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ne_iff_lt_or_gt.trans or_comm
      rw [hunion, Finset.sum_union hdisj]
    have hlt_eq : (∑ u : Fin d, ∑ v ∈ Finset.univ.filter (fun v : Fin d ↦ u < v),
        permTimePsum ℚ (σ * Equiv.swap u v)) =
        ∑ p ∈ Equiv.Perm.transpositionPairs d, permTimePsum ℚ (σ * Equiv.swap p.1 p.2) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ (p.1, p.2))
        (fun p hp ↦ by
          rw [Finset.mem_sigma] at hp
          exact Equiv.Perm.mem_transpositionPairs_iff.mpr (Finset.mem_filter.mp hp.2).2)
        (fun a _ b _ hab ↦ by
          rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
          cases hab; rfl)
        (fun q hq ↦ ⟨⟨q.1, q.2⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Equiv.Perm.mem_transpositionPairs_iff.mp hq⟩⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hgt_eq : (∑ u : Fin d, ∑ v ∈ Finset.univ.filter (fun v : Fin d ↦ v < u),
        permTimePsum ℚ (σ * Equiv.swap u v)) =
        ∑ p ∈ Equiv.Perm.transpositionPairs d, permTimePsum ℚ (σ * Equiv.swap p.1 p.2) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ by
          rw [Finset.mem_sigma] at hp
          exact Equiv.Perm.mem_transpositionPairs_iff.mpr (Finset.mem_filter.mp hp.2).2)
        (fun a _ b _ hab ↦ by
          rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
          cases hab; rfl)
        (fun q hq ↦ ⟨⟨q.2, q.1⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Equiv.Perm.mem_transpositionPairs_iff.mp hq⟩⟩, rfl⟩)
        (fun p _ ↦ by rw [Equiv.swap_comm p.1 p.2])
    rw [hsplit_off, hlt_eq, hgt_eq, two_smul]
  have hsplit_cyc : (∑ u : Fin d, ∑ v ∈ Finset.univ.erase u,
      permTimePsum ℚ (σ * Equiv.swap u v)) =
      (∑ u : Fin d, ∑ v ∈ Finset.univ.erase u,
        if σ.SameCycle u v then permTimePsum ℚ (σ * Equiv.swap u v) else 0) +
      (∑ u : Fin d, ∑ v ∈ Finset.univ.erase u,
        if ¬ σ.SameCycle u v then permTimePsum ℚ (σ * Equiv.swap u v) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : σ.SameCycle u v <;> simp [h]
  have hcut : (∑ u : Fin d, ∑ v ∈ Finset.univ.erase u,
      if σ.SameCycle u v then permTimePsum ℚ (σ * Equiv.swap u v) else 0) =
      (2 : ℚ) • cutJoinA ℚ (permTimePsum ℚ σ) := by
    rw [permTimePsum_eq_prod_orbitLen, cutJoinA_prod_timePsum]
    have hfib : (∑ u : Fin d, ∑ v ∈ Finset.univ.erase u,
        if σ.SameCycle u v then permTimePsum ℚ (σ * Equiv.swap u v) else 0) =
        ∑ ω : PermOrbit σ, ∑ u ∈ orbitFinset σ ω,
          ∑ k ∈ pnatIcc ((orbitLen σ ω : ℕ) - 1),
            timePsum ℚ k *
              timePsum ℚ (Nat.succPNat ((orbitLen σ ω : ℕ) - (k : ℕ) - 1)) *
              ∏ η ∈ Finset.univ.erase ω, timePsum ℚ (orbitLen σ η) := by
      have hpart := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (PermOrbit σ)))
        (g := permOrbitMk σ) (fun _ _ ↦ Finset.mem_univ _)
        (fun u ↦ ∑ v ∈ Finset.univ.erase u,
          if σ.SameCycle u v then permTimePsum ℚ (σ * Equiv.swap u v) else 0)).symm
      rw [hpart]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [filter_permOrbitMk_eq_orbitFinset]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hωu : permOrbitMk σ u = ω :=
        (mem_orbitFinset_iff σ ω u).mp hu
      let L : ℕ := (orbitLen σ ω : ℕ)
      have hv_iff : ∀ v ∈ Finset.univ.erase u,
          (if σ.SameCycle u v then permTimePsum ℚ (σ * Equiv.swap u v) else 0) =
          if v ∈ (orbitFinset σ ω).erase u then permTimePsum ℚ (σ * Equiv.swap u v) else 0 :=
        fun v hv ↦ by
          have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
          by_cases h : σ.SameCycle u v
          · have hv_orb : v ∈ orbitFinset σ ω := (mem_orbitFinset_iff σ ω v).mpr
              ((permOrbitMk_eq_iff.mpr h.symm).trans hωu)
            simp [h, hv_orb, hvu]
          · have hv_orb : v ∉ (orbitFinset σ ω).erase u := fun hmem ↦ h (by
              have hvmem := (Finset.mem_erase.mp hmem).2
              exact permOrbitMk_eq_iff.mp (hωu.trans ((mem_orbitFinset_iff σ ω v).mp hvmem).symm))
            simp [h, hv_orb]
      rw [Finset.sum_congr rfl hv_iff, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr fun v hv ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, Finset.mem_univ v⟩]
      symm
      refine Finset.sum_bij (fun (k : ℕ+) _ ↦ σ^[(k : ℕ)] u)
        (fun k hk ↦ by
          have hklt : (k : ℕ) < L := by
            have := mem_pnatIcc_iff.mp hk; have := (orbitLen σ ω).pos; omega
          have hcyc_orb : σ.SameCycle u (σ^[(k : ℕ)] u) := ⟨(k : ℕ), perm_pow_apply σ (k : ℕ) u⟩
          have hmem_orb : σ^[(k : ℕ)] u ∈ orbitFinset σ ω := (mem_orbitFinset_iff σ ω _).mpr
            ((permOrbitMk_eq_iff.mpr hcyc_orb.symm).trans hωu)
          have hmin : Function.minimalPeriod σ u = L := by
            dsimp only [L]; rw [← hωu]; exact minimalPeriod_eq_orbitLen σ u
          have hne_u : σ^[(k : ℕ)] u ≠ u := fun h ↦ by
            have hk' : (k : ℕ) < Function.minimalPeriod σ u := hmin ▸ hklt
            have h0' : 0 < Function.minimalPeriod σ u :=
              hmin ▸ (orbitLen σ ω).pos
            have h0k := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hk' h0').mp h
            exact k.ne_zero h0k
          exact Finset.mem_erase.mpr ⟨hne_u, hmem_orb⟩)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          have h1 : (k₁ : ℕ) < L := by
            have := mem_pnatIcc_iff.mp hk₁; have := (orbitLen σ ω).pos; omega
          have h2 : (k₂ : ℕ) < L := by
            have := mem_pnatIcc_iff.mp hk₂; have := (orbitLen σ ω).pos; omega
          have hmin : Function.minimalPeriod σ u = L := by
            dsimp only [L]; rw [← hωu]; exact minimalPeriod_eq_orbitLen σ u
          have h1' : (k₁ : ℕ) < Function.minimalPeriod σ u := hmin ▸ h1
          have h2' : (k₂ : ℕ) < Function.minimalPeriod σ u := hmin ▸ h2
          exact PNat.coe_injective
            ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod h1' h2').mp heq))
        (fun v hv ↦ by
          rcases Finset.mem_erase.mp hv with ⟨hvu, hv_orb⟩
          have hcyc : σ.SameCycle u v := permOrbitMk_eq_iff.mp
            (hωu.trans ((mem_orbitFinset_iff σ ω v).mp hv_orb).symm)
          obtain ⟨k, ⟨hkI, hkeq⟩, _⟩ := sameCycle_exists_unique_iterate σ hvu.symm hcyc
          rw [Finset.mem_Ico, hωu] at hkI
          refine ⟨⟨k, hkI.1⟩, mem_pnatIcc_iff.mpr ?_, hkeq⟩
          change k ≤ (orbitLen σ ω : ℕ) - 1
          omega)
        (fun (k : ℕ+) hk ↦ by
          have hklt : (k : ℕ) < L := by
            have := mem_pnatIcc_iff.mp hk; have := (orbitLen σ ω).pos; omega
          have hmin : Function.minimalPeriod σ u = L := by
            dsimp only [L]; rw [← hωu]; exact minimalPeriod_eq_orbitLen σ u
          have hne_u : u ≠ σ^[(k : ℕ)] u := fun h ↦ by
            have h0' : 0 < Function.minimalPeriod σ u := hmin ▸ (orbitLen σ ω).pos
            have hk' : (k : ℕ) < Function.minimalPeriod σ u := hmin ▸ hklt
            have h0k := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod h0' hk').mp h
            exact k.ne_zero h0k.symm
          have hcyc_uk : σ.SameCycle u (σ^[(k : ℕ)] u) := ⟨(k : ℕ), perm_pow_apply σ (k : ℕ) u⟩
          obtain ⟨k', hk', hk'eq, hres⟩ :=
            permTimePsum_mul_swap_of_sameCycle_rat σ hne_u hcyc_uk
          have hk_uniq : k' = (k : ℕ) := by
            obtain ⟨k₀, _, huniq⟩ := sameCycle_exists_unique_iterate σ hne_u hcyc_uk
            have ha := huniq k' ⟨Finset.mem_Ico.mpr hk', hk'eq⟩
            have hb := huniq (k : ℕ) ⟨Finset.mem_Ico.mpr ⟨k.pos, by rw [hωu]; exact hklt⟩, rfl⟩
            exact ha.trans hb.symm
          symm
          rw [hres]
          have horb : ∀ (α β : PermOrbit σ) (hαβ : α = β)
              (hkα : 0 < k' ∧ k' < (orbitLen σ α : ℕ)),
              timePsum ℚ ⟨k', hkα.1⟩ *
                timePsum ℚ ⟨(orbitLen σ α : ℕ) - k', Nat.sub_pos_of_lt hkα.2⟩ *
                ∏ η ∈ Finset.univ.erase α, timePsum ℚ (orbitLen σ η) =
              timePsum ℚ k *
                timePsum ℚ (Nat.succPNat ((orbitLen σ β : ℕ) - (k : ℕ) - 1)) *
                ∏ η ∈ Finset.univ.erase β, timePsum ℚ (orbitLen σ η) := by
            rintro α _ rfl hkα
            have hltα : k' < (orbitLen σ α : ℕ) := hkα.2
            have hlt_k : (k : ℕ) < (orbitLen σ α : ℕ) := hk_uniq ▸ hltα
            congr 1
            · congr 1
              · congr 1; exact PNat.coe_injective (by simp [hk_uniq])
              · congr 1; exact PNat.coe_injective (by
                  change (orbitLen σ α : ℕ) - k' =
                    (Nat.succPNat ((orbitLen σ α : ℕ) - (k : ℕ) - 1) : ℕ)
                  rw [Nat.succPNat_coe, hk_uniq]
                  omega)
          exact horb (permOrbitMk σ u) ω hωu hk')
    rw [hfib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.sum_const, ← orbitLen_coe, ← Nat.cast_smul_eq_nsmul ℚ]
  have hjoin : (∑ u : Fin d, ∑ v ∈ Finset.univ.erase u,
      if ¬ σ.SameCycle u v then permTimePsum ℚ (σ * Equiv.swap u v) else 0) =
      (2 : ℚ) • cutJoinB ℚ (permTimePsum ℚ σ) := by
    rw [permTimePsum_eq_prod_orbitLen, cutJoinB_prod_timePsum]
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (PermOrbit σ)))
      (g := permOrbitMk σ) (fun _ _ ↦ Finset.mem_univ _)
      (fun u ↦ ∑ v ∈ Finset.univ.erase u,
        if ¬ σ.SameCycle u v then permTimePsum ℚ (σ * Equiv.swap u v) else 0)).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
    have hinner_fib : ∀ u ∈ orbitFinset σ ω₁,
        (∑ v ∈ Finset.univ.erase u,
          if ¬ σ.SameCycle u v then permTimePsum ℚ (σ * Equiv.swap u v) else 0) =
        ∑ ω₂ ∈ Finset.univ.erase ω₁, ∑ v ∈ orbitFinset σ ω₂,
          timePsum ℚ (orbitLen σ ω₁ + orbitLen σ ω₂) *
            ∏ η ∈ (Finset.univ.erase ω₁).erase ω₂, timePsum ℚ (orbitLen σ η) := by
      intro u hu
      have hωu : permOrbitMk σ u = ω₁ :=
        (mem_orbitFinset_iff σ ω₁ u).mp hu
      have hpart := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ.erase u)
        (t := (Finset.univ : Finset (PermOrbit σ)))
        (g := permOrbitMk σ) (fun _ _ ↦ Finset.mem_univ _)
        (fun v ↦ if ¬ σ.SameCycle u v then permTimePsum ℚ (σ * Equiv.swap u v) else 0)).symm
      rw [hpart, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₁)]
      have hω₁_zero : (∑ v ∈ (Finset.univ.erase u).filter
          (fun v ↦ permOrbitMk σ v = ω₁),
          if ¬ σ.SameCycle u v then permTimePsum ℚ (σ * Equiv.swap u v) else 0) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hvv := (Finset.mem_filter.mp hv).2
        have hcyc : σ.SameCycle u v := permOrbitMk_eq_iff.mp (hωu.trans hvv.symm)
        simp [hcyc]
      rw [hω₁_zero, zero_add]
      refine Finset.sum_congr rfl fun ω₂ hω₂ ↦ ?_
      have hne12 : ω₂ ≠ ω₁ := (Finset.mem_erase.mp hω₂).1
      have hfilt : (Finset.univ.erase u).filter
          (fun v ↦ permOrbitMk σ v = ω₂) = orbitFinset σ ω₂ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          mem_orbitFinset_iff]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun hvu ↦ hne12 (h.symm.trans (hvu ▸ hωu)), h⟩⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hωv : permOrbitMk σ v = ω₂ :=
        (mem_orbitFinset_iff σ ω₂ v).mp hv
      have hncyc : ¬ σ.SameCycle u v := fun hc ↦
        hne12 ((hωv.symm.trans (permOrbitMk_eq_iff.mpr hc.symm)).trans hωu)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hncyc h),
        permTimePsum_mul_swap_of_not_sameCycle_rat σ hncyc, hωu, hωv]
    rw [filter_permOrbitMk_eq_orbitFinset, Finset.sum_congr rfl hinner_fib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_
    simp_rw [Finset.sum_const, ← orbitLen_coe, nsmul_eq_mul]
    norm_cast
    change ((orbitLen σ ω₁ : ℕ) : MvPolynomial ℕ+ ℚ) *
        (((orbitLen σ ω₂ : ℕ) : MvPolynomial ℕ+ ℚ) * _) =
      ((orbitLen σ ω₁ : ℕ) * (orbitLen σ ω₂ : ℕ) : ℕ) • _
    rw [nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  have h2tot : (2 : ℚ) • (cutJoinA ℚ (permTimePsum ℚ σ) + cutJoinB ℚ (permTimePsum ℚ σ)) =
      (2 : ℚ) • ∑ p ∈ Equiv.Perm.transpositionPairs d,
        permTimePsum ℚ (σ * Equiv.swap p.1 p.2) := by
    rw [smul_add, ← hcut, ← hjoin, ← hsplit_cyc, h2sum]
  exact smul_right_injective (MvPolynomial ℕ+ ℚ) (by norm_num) h2tot

private lemma map_timePsum (k : ℕ+) :
    MvPolynomial.map (algebraMap ℚ R) (timePsum ℚ k) = timePsum R k := by
  simp [timePsum_def, Algebra.smul_def, MvPolynomial.algebraMap_eq]

private lemma map_timePsumPart {d : ℕ} (ρ : d.Partition) :
    MvPolynomial.map (algebraMap ℚ R) (timePsumPart ℚ ρ) = timePsumPart R ρ := by
  rw [timePsumPart_eq_monomial, timePsumPart_eq_monomial, MvPolynomial.aeval_monomial,
    MvPolynomial.aeval_monomial, map_one, one_mul, map_one, one_mul, Finsupp.prod, Finsupp.prod,
    map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← timePsum_def, ← timePsum_def, map_pow, map_timePsum]

private lemma map_cutJoinA (p : MvPolynomial ℕ+ ℚ) :
    MvPolynomial.map (algebraMap ℚ R) (cutJoinA ℚ p) =
      cutJoinA R (MvPolynomial.map (algebraMap ℚ R) p) := by
  rw [cutJoinA_apply_eq_sum ℚ p
      (le_max_left _ (polyMaxVar R (MvPolynomial.map (algebraMap ℚ R) p))),
    cutJoinA_apply_eq_sum R (MvPolynomial.map (algebraMap ℚ R) p)
      (le_max_right (polyMaxVar ℚ p) _)]
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.map_C,
    ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  congr 1
  simp only [map_sum, map_mul, map_timePsum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [MvPolynomial.pderiv_map]

private lemma map_cutJoinB (p : MvPolynomial ℕ+ ℚ) :
    MvPolynomial.map (algebraMap ℚ R) (cutJoinB ℚ p) =
      cutJoinB R (MvPolynomial.map (algebraMap ℚ R) p) := by
  rw [cutJoinB_apply_eq_sum ℚ p
      (le_max_left _ (polyMaxVar R (MvPolynomial.map (algebraMap ℚ R) p))),
    cutJoinB_apply_eq_sum R (MvPolynomial.map (algebraMap ℚ R) p)
      (le_max_right (polyMaxVar ℚ p) _)]
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.map_C,
    ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  congr 1
  simp only [map_sum, map_mul, map_timePsum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map]

/-- Cut-and-join action on permutation-indexed power sums over any commutative `ℚ`-algebra `R`:
$(\mathrm{cutJoinA} + \mathrm{cutJoinB})(p_\sigma({\bf t})) =
\sum_{u < v} p_{\sigma \cdot (u, v)}({\bf t})$. -/
theorem cutJoin_permTimePsum {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (cutJoinA R + cutJoinB R) (permTimePsum R σ) =
      ∑ p ∈ Equiv.Perm.transpositionPairs d, permTimePsum R (σ * Equiv.swap p.1 p.2) := by
  have h := congrArg (MvPolynomial.map (algebraMap ℚ R)) (cutJoin_permTimePsum_rat σ)
  simp only [map_add, map_sum, map_cutJoinA, map_cutJoinB] at h
  simp only [permTimePsum_def, map_timePsumPart] at h ⊢
  exact h

end PermAction

/-! ### 4. Cut-and-join eigenvalue theorem on Schur polynomials -/

section SchurEigenvalue

variable (R : Type*) [CommRing R] [Algebra ℚ R]

private lemma sum_swap_spechtChar {d : ℕ} (lam : d.Partition) (π : Equiv.Perm (Fin d)) :
    ∑ p ∈ Equiv.Perm.transpositionPairs d, TauCeti.spechtChar lam (π * Equiv.swap p.1 p.2) =
      (ofPartition lam).contentSum * TauCeti.spechtChar lam π := by
  suffices hq : ∑ p ∈ Equiv.Perm.transpositionPairs d,
      (TauCeti.spechtChar lam (π * Equiv.swap p.1 p.2) : ℚ) =
      ((ofPartition lam).contentSum : ℚ) * (TauCeti.spechtChar lam π : ℚ) by
    exact_mod_cast hq
  let ρ := (TauCeti.spechtModule (R := ℚ) lam).ρ
  have htr : ∀ σ : Equiv.Perm (Fin d),
      (TauCeti.spechtChar lam σ : ℚ) =
        LinearMap.trace ℚ (TauCeti.spechtModule (R := ℚ) lam)
          (Representation.asAlgebraHom ρ (MonoidAlgebra.single σ (1 : ℚ))) := fun σ ↦ by
    rw [Representation.asAlgebraHom_single_one, TauCeti.spechtChar_cast]
    rfl
  simp_rw [htr]
  have hsum : ∑ p ∈ Equiv.Perm.transpositionPairs d,
      MonoidAlgebra.single (π * Equiv.swap p.1 p.2) (1 : ℚ) =
      MonoidAlgebra.single π (1 : ℚ) * Equiv.Perm.transpositionSum ℚ d := by
    rw [Equiv.Perm.transpositionSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, one_mul]
  rw [← map_sum (LinearMap.trace ℚ (TauCeti.spechtModule (R := ℚ) lam)),
    ← map_sum (Representation.asAlgebraHom ρ), hsum, map_mul,
    TauCeti.asAlgebraHom_transpositionSum_spechtModule lam,
    show (LinearMap.id : Module.End ℚ (TauCeti.spechtModule (R := ℚ) lam)) = 1 from rfl,
    mul_smul_comm, mul_one, map_smul, smul_eq_mul, mul_comm, ← htr π]

/-- Cut-and-join eigenvalue of `cutJoinA R + cutJoinB R` on `timeSchur R lam`:
$(\widehat{W}_0|_{N=0})(s_\lambda({\bf t})) = \sum_{(i,j)\in\lambda}(j - i) \cdot
s_\lambda({\bf t})$. -/
theorem cutJoin_timeSchur {d : ℕ} (lam : d.Partition) :
    (cutJoinA R + cutJoinB R) (timeSchur R lam) =
      (((ofPartition lam).contentSum : ℤ) : R) • timeSchur R lam := by
  rw [timeSchur_eq_sum_perm, map_smul, map_sum]
  simp_rw [← permTimePsum_def]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      (cutJoinA R + cutJoinB R) ((TauCeti.spechtChar lam σ : R) • permTimePsum R σ) =
        ∑ p ∈ Equiv.Perm.transpositionPairs d,
          (TauCeti.spechtChar lam σ : R) • permTimePsum R (σ * Equiv.swap p.1 p.2) := by
    intro σ
    rw [map_smul, cutJoin_permTimePsum, Finset.smul_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinv : ∀ p ∈ Equiv.Perm.transpositionPairs d,
      (∑ σ : Equiv.Perm (Fin d),
        (TauCeti.spechtChar lam σ : R) • permTimePsum R (σ * Equiv.swap p.1 p.2)) =
      ∑ π : Equiv.Perm (Fin d),
        (TauCeti.spechtChar lam (π * Equiv.swap p.1 p.2) : R) • permTimePsum R π := by
    intro p _
    refine Finset.sum_bij (fun σ _ ↦ σ * Equiv.swap p.1 p.2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ mul_right_cancel h)
      (fun π _ ↦ ⟨π * Equiv.swap p.1 p.2, Finset.mem_univ _, by
        rw [mul_assoc, Equiv.swap_mul_self, mul_one]⟩)
      (fun σ _ ↦ by rw [mul_assoc, Equiv.swap_mul_self, mul_one])
  rw [Finset.sum_congr rfl hinv, Finset.sum_comm]
  have hcollect : ∀ π : Equiv.Perm (Fin d),
      (∑ p ∈ Equiv.Perm.transpositionPairs d,
        (TauCeti.spechtChar lam (π * Equiv.swap p.1 p.2) : R) • permTimePsum R π) =
      (((ofPartition lam).contentSum : ℤ) : R) •
        ((TauCeti.spechtChar lam π : R) • permTimePsum R π) := fun π ↦ by
    rw [← Finset.sum_smul]
    have hs := congrArg (Int.cast (R := R)) (sum_swap_spechtChar lam π)
    simp only [Int.cast_sum, Int.cast_mul] at hs
    rw [hs, mul_smul]
  rw [Finset.sum_congr rfl fun π _ ↦ hcollect π, ← Finset.smul_sum, smul_comm]

/-- Cut-and-join eigenvalue theorem for $\widehat{W}_0$ (Eq. (1) of `MM.tex`):
$\widehat{W}_0(s_\lambda({\bf t})) = \bigl(\sum_{(i,j)\in\lambda}(j - i) + N |\lambda|\bigr)
s_\lambda({\bf t})$. -/
theorem wZero_timeSchur (N : R) {d : ℕ} (lam : d.Partition) :
    wZero R N (timeSchur R lam) =
      ((((ofPartition lam).contentSum : ℤ) : R) + N * (d : R)) • timeSchur R lam := by
  rw [wZero_def, LinearMap.add_apply, LinearMap.smul_apply, cutJoin_timeSchur,
    eulerOp_timeSchur, add_smul, ← smul_eq_mul, smul_assoc]

end SchurEigenvalue

end Papers.arxiv_2212_10952
