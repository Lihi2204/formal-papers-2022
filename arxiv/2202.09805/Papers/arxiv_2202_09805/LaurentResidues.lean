module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Arreche, Yi Zhang, "Mahler
   discrete residues and summability for rational functions", arXiv:2202.09805 (v1),
   https://arxiv.org/abs/2202.09805, DOI: https://doi.org/10.1145/3476446.3536186. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09805.Basic
public import Papers.arxiv_2202_09805.TrajectoriesAndTrees

import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Mahler Discrete Residues at Infinity and Laurent Summability

Formalization of the Mahler discrete residue at `∞`, the Mahler dispersion at `∞`, the
constructive Laurent Mahler reduction, and the Laurent summability criterion over a field `K`
for an integer `p ≥ 2` under standard Lean axioms.

## Main declarations

* `laurentResidue`: the Mahler discrete residue `dres(f, ∞) ∈ Trajectory p →₀ K` sending each
  maximal trajectory `θ` to `∑ j ∈ θ, fL.coeff j`.
* `laurentDisp`: the Mahler dispersion `disp(fL, ∞)` of a Laurent polynomial at `∞`.
* `laurentDisp_laurentMahlerDelta_eq_succ`: `disp(Δ_L(gL), ∞) = disp(gL, ∞) + 1` whenever
  `Δ_L(gL) ≠ 0`.
* `laurentThetaCert`, `laurentThetaRem`, `laurentCert`, `laurentRem`: constructive Mahler
  certificates and reductions `\bar{f}_L = f_L + Δ_L(g_L)` with dispersion `0`.
* `exists_laurentMahlerDelta_eq_iff_laurentResidue_eq_zero`: `fL ∈ range Δ_L` iff
  `laurentResidue p hp fL = 0`.
* `isMahlerSummable_laurentToRatFunc_iff`: `laurentToRatFunc fL` is Mahler summable in
  `RatFunc K` iff `laurentResidue p hp fL = 0`.

## Source correspondence

* Section 2.2 (`defn:dispersion` at `∞`), Section 3 (`prop:summable-dispersion` case (1),
  `cor:summable-dispersion` at `∞`), and Section 4.1 (`sec:laurent-residues`:
  `defn:laurent-residues`, `prop:laurent-residues`, `eq:harmless`, `rem:laurent-remainder`)
  of `arXiv:2202.09805v1`.
-/

public section

namespace Papers.arxiv_2202_09805

open LaurentPolynomial

section LaurentResidues

variable {K : Type*} [Field K]

/-- The Mahler discrete residue of a Laurent polynomial `fL` at `∞` (`2 ≤ p`), sending each
maximal trajectory `θ : Trajectory p` to the sum of coefficients `fL.coeff j` for `j ∈ θ`. -/
noncomputable def laurentResidue (p : ℕ) (hp : 2 ≤ p)
    (fL : LaurentPolynomial K) : Trajectory p →₀ K :=
  Finsupp.onFinset
    (fL.coeff.support.image (trajectoryOf p hp))
    (fun θ ↦ ∑ j ∈ fL.coeff.support with memTrajectory j θ, fL.coeff j)
    (fun θ hθ ↦ by
      obtain ⟨j, hj, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hθ
      rw [Finset.mem_filter] at hj
      exact Finset.mem_image.mpr ⟨j, hj.1, (eq_trajectoryOf_of_mem hp hj.2).symm⟩)

@[simp]
lemma laurentResidue_apply (p : ℕ) (hp : 2 ≤ p) (fL : LaurentPolynomial K) (θ : Trajectory p) :
    laurentResidue p hp fL θ =
      ∑ j ∈ fL.coeff.support with memTrajectory j θ, fL.coeff j :=
  Finsupp.onFinset_apply

/-- Expression for `laurentResidue p hp fL θ` as the sum of all nonzero coefficients of the
trajectory projection `trajectoryProj p hp θ fL`. -/
lemma laurentResidue_eq_sum_trajectoryProj (p : ℕ) (hp : 2 ≤ p)
    (fL : LaurentPolynomial K) (θ : Trajectory p) :
    laurentResidue p hp fL θ =
      ∑ j ∈ (trajectoryProj p hp θ fL).coeff.support, (trajectoryProj p hp θ fL).coeff j := by
  rw [laurentResidue_apply]
  have hsupp : (trajectoryProj p hp θ fL).coeff.support =
      {j ∈ fL.coeff.support | memTrajectory j θ} := by
    ext j
    simp only [Finsupp.mem_support_iff, trajectoryProj_coeff, Finset.mem_filter]
    split_ifs with hj
    · exact ⟨fun h ↦ ⟨h, hj⟩, fun h ↦ h.1⟩
    · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h.2 hj⟩
  rw [hsupp]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [trajectoryProj_coeff, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hj).2 h]

lemma laurentResidue_zero_traj (p : ℕ) (hp : 2 ≤ p) (fL : LaurentPolynomial K) :
    laurentResidue p hp fL Trajectory.zero = fL.coeff 0 := by
  rw [laurentResidue_apply]
  by_cases h0 : fL.coeff 0 = 0
  · have hemp : {j ∈ fL.coeff.support | memTrajectory j (Trajectory.zero (p := p))} = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, memTrajectory_zero,
        Finset.notMem_empty, iff_false, not_and]
      rintro hj rfl
      exact hj h0
    rw [hemp, Finset.sum_empty, h0]
  · have hsing : {j ∈ fL.coeff.support | memTrajectory j (Trajectory.zero (p := p))} = {0} := by
      ext j
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, memTrajectory_zero,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h0, h⟩⟩
    rw [hsing, Finset.sum_singleton]

/-- On a nonzero trajectory `Trajectory.orbit i hi`, `laurentResidue` equals the partial sum
`∑ k ∈ Finset.range (H + 1), fL.coeff (i * (p : ℤ) ^ k)` whenever all higher coefficients
vanish. -/
lemma laurentResidue_orbit_eq_sum_range (p : ℕ) (hp : 2 ≤ p) (fL : LaurentPolynomial K)
    {i : ℤ} (hi : ¬ (p : ℤ) ∣ i) {H : ℕ}
    (hH : ∀ k : ℕ, H < k → fL.coeff (i * (p : ℤ) ^ k) = 0) :
    laurentResidue p hp fL (Trajectory.orbit i hi) =
      ∑ k ∈ Finset.range (H + 1), fL.coeff (i * (p : ℤ) ^ k) := by
  rw [laurentResidue_apply]
  let S : Finset ℤ := (Finset.range (H + 1)).image (fun k : ℕ ↦ i * (p : ℤ) ^ k)
  have hinj : Set.InjOn (fun k : ℕ ↦ i * (p : ℤ) ^ k) (Finset.range (H + 1) : Set ℕ) := by
    intro a _ b _ hab
    exact (eq_and_eq_of_not_dvd_mul_pow_eq hp hi hi hab).2
  have hsub : {j ∈ fL.coeff.support | memTrajectory j (Trajectory.orbit i hi)} ⊆ S := by
    intro j hj
    rw [Finset.mem_filter, Finsupp.mem_support_iff, memTrajectory_orbit] at hj
    rcases hj with ⟨hj0, k, rfl⟩
    have hk : k ≤ H := by
      by_contra hlt
      push Not at hlt
      exact hj0 (hH k hlt)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  have hsumS : ∑ j ∈ S, fL.coeff j =
      ∑ k ∈ Finset.range (H + 1), fL.coeff (i * (p : ℤ) ^ k) :=
    Finset.sum_image hinj
  rw [← hsumS]
  refine Finset.sum_subset hsub fun j hjS hjnot ↦ ?_
  rw [Finset.mem_filter, Finsupp.mem_support_iff, not_and] at hjnot
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hjS
  by_contra hc
  exact hjnot hc ⟨k, rfl⟩

@[simp]
lemma laurentResidue_zero (p : ℕ) (hp : 2 ≤ p) :
    laurentResidue p hp (0 : LaurentPolynomial K) = 0 := by
  ext θ
  simp

@[simp]
lemma laurentResidue_add (p : ℕ) (hp : 2 ≤ p) (fL gL : LaurentPolynomial K) :
    laurentResidue p hp (fL + gL) = laurentResidue p hp fL + laurentResidue p hp gL := by
  ext θ
  simp only [Finsupp.coe_add, Pi.add_apply, laurentResidue_eq_sum_trajectoryProj, map_add]
  set pf := trajectoryProj p hp θ fL
  set pg := trajectoryProj p hp θ gL
  let U := pf.coeff.support ∪ pg.coeff.support
  have hsub_add : (pf + pg).coeff.support ⊆ U := by
    intro j hj
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hj
    by_cases hfj : pf.coeff j = 0
    · rw [hfj, zero_add] at hj
      exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hj)
    · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hfj)
  have hsum_add : ∑ j ∈ (pf + pg).coeff.support, (pf + pg).coeff j =
      ∑ j ∈ U, (pf + pg).coeff j :=
    Finset.sum_subset hsub_add fun j _ hj ↦ by simpa [Finsupp.mem_support_iff] using hj
  have hsum_f : ∑ j ∈ pf.coeff.support, pf.coeff j = ∑ j ∈ U, pf.coeff j :=
    Finset.sum_subset Finset.subset_union_left fun j _ hj ↦ by
      simpa [Finsupp.mem_support_iff] using hj
  have hsum_g : ∑ j ∈ pg.coeff.support, pg.coeff j = ∑ j ∈ U, pg.coeff j :=
    Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ by
      simpa [Finsupp.mem_support_iff] using hj
  rw [hsum_add, hsum_f, hsum_g, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

@[simp]
lemma laurentResidue_smul (p : ℕ) (hp : 2 ≤ p) (c : K) (fL : LaurentPolynomial K) :
    laurentResidue p hp (c • fL) = c • laurentResidue p hp fL := by
  ext θ
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    laurentResidue_eq_sum_trajectoryProj, map_smul]
  set pf := trajectoryProj p hp θ fL
  have hsub : (c • pf).coeff.support ⊆ pf.coeff.support := by
    intro j hj
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      smul_eq_mul] at hj
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hj)
  have hsum : ∑ j ∈ (c • pf).coeff.support, (c • pf).coeff j =
      ∑ j ∈ pf.coeff.support, (c • pf).coeff j :=
    Finset.sum_subset hsub fun j _ hj ↦ by
      have h0 : (c • pf).coeff j = 0 := Finsupp.notMem_support_iff.mp hj
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at h0
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, h0]
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

@[simp]
lemma laurentResidue_neg (p : ℕ) (hp : 2 ≤ p) (fL : LaurentPolynomial K) :
    laurentResidue p hp (-fL) = -laurentResidue p hp fL := by
  have h : -fL = (-1 : K) • fL := by simp
  rw [h, laurentResidue_smul]
  simp

@[simp]
lemma laurentResidue_sub (p : ℕ) (hp : 2 ≤ p) (fL gL : LaurentPolynomial K) :
    laurentResidue p hp (fL - gL) = laurentResidue p hp fL - laurentResidue p hp gL := by
  rw [sub_eq_add_neg, laurentResidue_add, laurentResidue_neg, ← sub_eq_add_neg]

/-- Applying `laurentMahlerOp p` (`1 ≤ p`) preserves the total sum of coefficients of a Laurent
polynomial. -/
lemma sum_coeff_laurentMahlerOp (p : ℕ) (hp : 1 ≤ p) (q : LaurentPolynomial K) :
    ∑ j ∈ (laurentMahlerOp p q).coeff.support, (laurentMahlerOp p q).coeff j =
      ∑ j ∈ q.coeff.support, q.coeff j := by
  have hpz : (p : ℤ) ≠ 0 := by omega
  let S : Finset ℤ := q.coeff.support.image (fun n : ℤ ↦ n * (p : ℤ))
  have hinj : Set.InjOn (fun n : ℤ ↦ n * (p : ℤ)) (q.coeff.support : Set ℤ) :=
    fun _ _ _ _ h ↦ mul_right_cancel₀ hpz h
  have hsub : (laurentMahlerOp p q).coeff.support ⊆ S := by
    intro m hm
    rw [Finsupp.mem_support_iff, laurentMahlerOp_coeff p hp] at hm
    by_cases hdiv : (p : ℤ) ∣ m
    · obtain ⟨n, rfl⟩ := hdiv
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_right (p : ℤ) n) h)] at hm
      have hdiv_eq : (p : ℤ) * n / (p : ℤ) = n := by
        rw [mul_comm]
        exact Int.mul_ediv_cancel n hpz
      rw [hdiv_eq] at hm
      exact Finset.mem_image.mpr ⟨n, Finsupp.mem_support_iff.mpr hm, mul_comm n (p : ℤ)⟩
    · exfalso
      apply hm
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hdiv
  have hsumS : ∑ j ∈ S, (laurentMahlerOp p q).coeff j = ∑ n ∈ q.coeff.support, q.coeff n := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact laurentMahlerOp_coeff_mul p hp q n
  rw [← hsumS]
  refine Finset.sum_subset hsub fun j _ hjnot ↦ ?_
  simpa [Finsupp.mem_support_iff] using hjnot

@[simp]
lemma laurentResidue_laurentMahlerOp (p : ℕ) (hp : 2 ≤ p) (fL : LaurentPolynomial K) :
    laurentResidue p hp (laurentMahlerOp p fL) = laurentResidue p hp fL := by
  ext θ
  rw [laurentResidue_eq_sum_trajectoryProj, laurentResidue_eq_sum_trajectoryProj,
    trajectoryProj_laurentMahlerOp]
  exact sum_coeff_laurentMahlerOp p (by omega) (trajectoryProj p hp θ fL)

lemma laurentResidue_laurentMahlerDelta (p : ℕ) (hp : 2 ≤ p) (fL : LaurentPolynomial K) :
    laurentResidue p hp (laurentMahlerDelta p fL) = 0 := by
  rw [laurentMahlerDelta_apply, laurentResidue_sub, laurentResidue_laurentMahlerOp, sub_self]

end LaurentResidues

section LaurentDispersion

variable {K : Type*} [Field K]

/-- Candidate dispersion exponents `d` for a Laurent polynomial `fL` at `∞`. -/
noncomputable def laurentDispSet (p : ℕ) (fL : LaurentPolynomial K) : Finset ℕ := by
  classical
  exact (Finset.range (fL.coeff.support.sup Int.natAbs + 1)).filter
    (fun d ↦ ∃ j : ℤ, j ≠ 0 ∧ fL.coeff j ≠ 0 ∧ fL.coeff (j * (p : ℤ) ^ d) ≠ 0)

/-- The Mahler dispersion `disp(fL, ∞)` of a Laurent polynomial `fL` at `∞` (`2 ≤ p`): `0` when
`fL` is constant (including `fL = 0`), and otherwise the largest `d : ℕ` for which there exists
`j ≠ 0` with `fL.coeff j ≠ 0` and `fL.coeff (j * (p : ℤ) ^ d) ≠ 0`. -/
noncomputable def laurentDisp (p : ℕ) (_hp : 2 ≤ p) (fL : LaurentPolynomial K) : ℕ :=
  (laurentDispSet p fL).sup id

private lemma lt_prime_pow_of_two_le {p : ℕ} (hp : 2 ≤ p) (d : ℕ) : d < p ^ d := by
  induction d with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    calc k + 1 ≤ p ^ k := ih
      _ < p ^ k + p ^ k := by omega
      _ = p ^ k * 2 := by ring
      _ ≤ p ^ k * p := Nat.mul_le_mul_left _ hp
      _ = p ^ (k + 1) := (pow_succ p k).symm

/-- Any `d : ℕ` witnessed by `j ≠ 0` with `fL.coeff j ≠ 0` and `fL.coeff (j * p ^ d) ≠ 0`
belongs to `laurentDispSet p fL` when `2 ≤ p`. -/
lemma mem_laurentDispSet {p : ℕ} (hp : 2 ≤ p) {fL : LaurentPolynomial K} {j : ℤ} {d : ℕ}
    (hj0 : j ≠ 0) (hcj : fL.coeff j ≠ 0) (hcd : fL.coeff (j * (p : ℤ) ^ d) ≠ 0) :
    d ∈ laurentDispSet p fL := by
  classical
  rw [laurentDispSet, Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, j, hj0, hcj, hcd⟩
  have hmem : j * (p : ℤ) ^ d ∈ fL.coeff.support := Finsupp.mem_support_iff.mpr hcd
  have hsup : (j * (p : ℤ) ^ d).natAbs ≤ fL.coeff.support.sup Int.natAbs :=
    Finset.le_sup (f := Int.natAbs) hmem
  have hj1 : 1 ≤ j.natAbs := Int.natAbs_pos.mpr hj0
  have hd : d < p ^ d := lt_prime_pow_of_two_le hp d
  have hmul : p ^ d ≤ (j * (p : ℤ) ^ d).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Lower bound on `laurentDisp p hp fL` from a witness pair `(j, j * p ^ d)` with `j ≠ 0`. -/
lemma le_laurentDisp {p : ℕ} (hp : 2 ≤ p) {fL : LaurentPolynomial K} {j : ℤ} {d : ℕ}
    (hj0 : j ≠ 0) (hcj : fL.coeff j ≠ 0) (hcd : fL.coeff (j * (p : ℤ) ^ d) ≠ 0) :
    d ≤ laurentDisp p hp fL :=
  Finset.le_sup (f := id) (mem_laurentDispSet hp hj0 hcj hcd)

/-- Upper bound characterization for `laurentDisp p hp fL`. -/
lemma laurentDisp_le_iff (p : ℕ) (hp : 2 ≤ p) (fL : LaurentPolynomial K) (m : ℕ) :
    laurentDisp p hp fL ≤ m ↔
      ∀ (j : ℤ) (d : ℕ),
        j ≠ 0 → fL.coeff j ≠ 0 → fL.coeff (j * (p : ℤ) ^ d) ≠ 0 → d ≤ m := by
  constructor
  · intro hm j d hj0 hcj hcd
    exact (le_laurentDisp hp hj0 hcj hcd).trans hm
  · intro h
    refine Finset.sup_le fun d hd ↦ ?_
    classical
    rw [laurentDispSet, Finset.mem_filter] at hd
    rcases hd.2 with ⟨j, hj0, hcj, hcd⟩
    exact h j d hj0 hcj hcd

/-- If `fL = C (fL.coeff 0)`, then `laurentDisp p hp fL = 0`. -/
lemma laurentDisp_of_eq_C (p : ℕ) (hp : 2 ≤ p) {fL : LaurentPolynomial K}
    (hC : fL = C (fL.coeff 0)) :
    laurentDisp p hp fL = 0 := by
  rw [← Nat.le_zero, laurentDisp_le_iff]
  intro j _ hj0 hcj _
  exfalso
  apply hcj
  rw [hC]
  simp [hj0]

@[simp]
lemma laurentDisp_zero (p : ℕ) (hp : 2 ≤ p) :
    laurentDisp p hp (0 : LaurentPolynomial K) = 0 :=
  laurentDisp_of_eq_C p hp (by simp)

@[simp]
lemma laurentDisp_C (p : ℕ) (hp : 2 ≤ p) (c : K) :
    laurentDisp p hp (C c) = 0 :=
  laurentDisp_of_eq_C p hp (by simp)

@[simp]
lemma laurentDisp_C_mul_T (p : ℕ) (hp : 2 ≤ p) (c : K) (n : ℤ) :
    laurentDisp p hp (C c * T n) = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [← Nat.le_zero, laurentDisp_le_iff]
    intro j d hj0 hcj hcd
    simp only [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply] at hcj hcd
    have hjn : n = j := by
      by_contra hne
      simp [hne] at hcj
    subst hjn
    have hjd : n = n * (p : ℤ) ^ d := by
      by_contra hne
      simp [hne] at hcd
    have hp_pow : (p : ℤ) ^ d = 1 := by
      have hmul : n * 1 = n * (p : ℤ) ^ d := by simpa using hjd
      exact (mul_left_cancel₀ hj0 hmul).symm
    cases d with
    | zero => exact le_rfl
    | succ k =>
      exfalso
      have hlt : 1 < p ^ (k + 1) :=
        lt_of_le_of_lt (by omega) (lt_prime_pow_of_two_le hp (k + 1))
      have hcast : (1 : ℤ) < (p : ℤ) ^ (k + 1) := by exact_mod_cast hlt
      omega

private lemma exists_coeff_ne_zero_of_ne_C (p : ℕ) (hp : 2 ≤ p) {fL : LaurentPolynomial K}
    (hne : fL ≠ C (fL.coeff 0)) :
    ∃ j : ℤ, j ≠ 0 ∧ fL.coeff j ≠ 0 ∧
      fL.coeff (j * (p : ℤ) ^ (laurentDisp p hp fL)) ≠ 0 := by
  classical
  have hex : ∃ j : ℤ, j ≠ 0 ∧ fL.coeff j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hall j hj, hj]
  obtain ⟨j₀, hj₀, hcj₀⟩ := hex
  have hmem0 : 0 ∈ laurentDispSet p fL :=
    mem_laurentDispSet hp hj₀ hcj₀ (by simpa using hcj₀)
  have hne_set : (laurentDispSet p fL).Nonempty := ⟨0, hmem0⟩
  have hsup_mem : laurentDisp p hp fL ∈ laurentDispSet p fL := by
    have hmax := Finset.max'_mem (laurentDispSet p fL) hne_set
    have heq : (laurentDispSet p fL).sup id = (laurentDispSet p fL).max' hne_set := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup_le fun x hx ↦ Finset.le_max' _ x hx
      · exact Finset.le_sup (f := id) hmax
    rw [laurentDisp, heq]
    exact hmax
  rw [laurentDispSet, Finset.mem_filter] at hsup_mem
  exact hsup_mem.2

/-- Proposition `prop:summable-dispersion` case (1) (`arXiv:2202.09805v1`): for any Laurent
polynomial `gL` with `laurentMahlerDelta p gL ≠ 0`, the dispersion at `∞` increases by `1`:
`laurentDisp p hp (laurentMahlerDelta p gL) = laurentDisp p hp gL + 1`. -/
theorem laurentDisp_laurentMahlerDelta_eq_succ (p : ℕ) (hp : 2 ≤ p) (gL : LaurentPolynomial K)
    (hne : laurentMahlerDelta p gL ≠ 0) :
    laurentDisp p hp (laurentMahlerDelta p gL) = laurentDisp p hp gL + 1 := by
  have hp1 : 1 ≤ p := by omega
  have hpz : (p : ℤ) ≠ 0 := by omega
  have hg_ne_C : gL ≠ C (gL.coeff 0) := by
    intro hC
    apply hne
    rw [hC, laurentMahlerDelta_apply, laurentMahlerOp_C, sub_self]
  set d := laurentDisp p hp gL
  refine le_antisymm ?_ ?_
  · rw [laurentDisp_le_iff]
    intro j s hj0 hfj hfjs
    by_contra hlt
    push Not at hlt
    have hdecomp : ∀ m : ℤ, m ≠ 0 → (laurentMahlerDelta p gL).coeff m ≠ 0 →
        ∃ (k : ℤ) (a : ℕ), k ≠ 0 ∧ a ≤ 1 ∧ gL.coeff k ≠ 0 ∧ m = k * (p : ℤ) ^ a := by
      intro m hm0 hfm
      rw [laurentMahlerDelta_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        laurentMahlerOp_coeff p hp1] at hfm
      by_cases hdiv : (p : ℤ) ∣ m
      · obtain ⟨k, hk_eq⟩ := hdiv
        rw [mul_comm] at hk_eq
        subst hk_eq
        have hk0 : k ≠ 0 := left_ne_zero_of_mul hm0
        by_cases hgk : gL.coeff k = 0
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_left (p : ℤ) k) h),
            Int.mul_ediv_cancel k hpz, hgk, zero_sub, neg_ne_zero] at hfm
          exact ⟨k * (p : ℤ), 0, hm0, by omega, hfm, by simp⟩
        · exact ⟨k, 1, hk0, by omega, hgk, by simp⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdiv), zero_sub, neg_ne_zero] at hfm
        exact ⟨m, 0, hm0, by omega, hfm, by simp⟩
    have hjs0 : j * (p : ℤ) ^ s ≠ 0 := mul_ne_zero hj0 (pow_ne_zero s hpz)
    obtain ⟨k₁, a, hk₁0, ha1, hgk₁, hj_eq⟩ := hdecomp j hj0 hfj
    obtain ⟨k₂, b, _, hb1, hgk₂, hjs_eq⟩ := hdecomp (j * (p : ℤ) ^ s) hjs0 hfjs
    have heq : k₁ * (p : ℤ) ^ (a + s) = k₂ * (p : ℤ) ^ b := by
      calc k₁ * (p : ℤ) ^ (a + s) = (k₁ * (p : ℤ) ^ a) * (p : ℤ) ^ s := by
            rw [pow_add, mul_assoc]
        _ = j * (p : ℤ) ^ s := by rw [← hj_eq]
        _ = k₂ * (p : ℤ) ^ b := hjs_eq
    have hbas : b ≤ a + s := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hbas
    rw [ht, add_comm b t, pow_add, ← mul_assoc] at heq
    have hk₂_eq : k₁ * (p : ℤ) ^ t = k₂ := mul_right_cancel₀ (pow_ne_zero b hpz) heq
    have ht_le : t ≤ d := by
      refine le_laurentDisp hp hk₁0 hgk₁ ?_
      rw [hk₂_eq]
      exact hgk₂
    omega
  · obtain ⟨j, hj0, hgj, hgjd⟩ := exists_coeff_ne_zero_of_ne_C p hp hg_ne_C
    have hfj : (laurentMahlerDelta p gL).coeff j ≠ 0 := by
      rw [laurentMahlerDelta_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        laurentMahlerOp_coeff p hp1]
      by_cases hdiv : (p : ℤ) ∣ j
      · obtain ⟨k, hk_eq⟩ := hdiv
        rw [mul_comm] at hk_eq
        subst hk_eq
        have hk0 : k ≠ 0 := left_ne_zero_of_mul hj0
        have hdiv_eq : k * (p : ℤ) / (p : ℤ) = k := Int.mul_ediv_cancel k hpz
        by_cases hgk : gL.coeff k = 0
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_left (p : ℤ) k) h),
            hdiv_eq, hgk, zero_sub, neg_ne_zero]
          exact hgj
        · exfalso
          have hle : d + 1 ≤ d := by
            refine le_laurentDisp hp hk0 hgk ?_
            have hexp : k * (p : ℤ) ^ (d + 1) = k * (p : ℤ) * (p : ℤ) ^ d := by
              rw [pow_succ', mul_assoc]
            rw [hexp]
            exact hgjd
          omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdiv), zero_sub, neg_ne_zero]
        exact hgj
    have hfjd1 : (laurentMahlerDelta p gL).coeff (j * (p : ℤ) ^ (d + 1)) ≠ 0 := by
      rw [laurentMahlerDelta_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      have hmul_eq : j * (p : ℤ) ^ (d + 1) = (j * (p : ℤ) ^ d) * (p : ℤ) := by
        rw [pow_succ, mul_assoc]
      have h1 : (laurentMahlerOp p gL).coeff (j * (p : ℤ) ^ (d + 1)) =
          gL.coeff (j * (p : ℤ) ^ d) := by
        rw [hmul_eq]
        exact laurentMahlerOp_coeff_mul p hp1 gL (j * (p : ℤ) ^ d)
      have h2 : gL.coeff (j * (p : ℤ) ^ (d + 1)) = 0 := by
        by_contra hc
        have hle : d + 1 ≤ d := le_laurentDisp hp hj0 hgj hc
        omega
      rw [h1, h2, sub_zero]
      exact hgjd
    exact le_laurentDisp hp hj0 hfj hfjd1

/-- Corollary `cor:summable-dispersion` at `∞`: if `laurentMahlerDelta p gL ≠ 0`, then its
dispersion at `∞` is nonzero. -/
theorem laurentDisp_laurentMahlerDelta_ne_zero (p : ℕ) (hp : 2 ≤ p) (gL : LaurentPolynomial K)
    (hne : laurentMahlerDelta p gL ≠ 0) :
    laurentDisp p hp (laurentMahlerDelta p gL) ≠ 0 := by
  rw [laurentDisp_laurentMahlerDelta_eq_succ p hp gL hne]
  omega

end LaurentDispersion

section LaurentReduction

variable {K : Type*} [Field K]

/-- For a nonzero trajectory `Trajectory.orbit i hi`, the largest exponent `h : ℕ` such that
`fL.coeff (i * (p : ℤ) ^ h) ≠ 0` (or `0` when the projection vanishes). -/
noncomputable def laurentOrbitMaxExp (p : ℕ) (hp : 2 ≤ p)
    (i : ℤ) (hi : ¬ (p : ℤ) ∣ i) (fL : LaurentPolynomial K) : ℕ := by
  classical
  let fθ := trajectoryProj p hp (Trajectory.orbit i hi) fL
  let Kset := (Finset.range (fθ.coeff.support.sup Int.natAbs + 1)).filter
    (fun k : ℕ ↦ fL.coeff (i * (p : ℤ) ^ k) ≠ 0)
  exact Kset.sup id

/-- When `trajectoryProj p hp (Trajectory.orbit i hi) fL ≠ 0`, the coefficient of `fL` at
`i * p ^ (laurentOrbitMaxExp p hp i hi fL)` is nonzero. -/
lemma laurentOrbitMaxExp_spec (p : ℕ) (hp : 2 ≤ p) {i : ℤ} (hi : ¬ (p : ℤ) ∣ i)
    {fL : LaurentPolynomial K} (hfθ : trajectoryProj p hp (Trajectory.orbit i hi) fL ≠ 0) :
    fL.coeff (i * (p : ℤ) ^ (laurentOrbitMaxExp p hp i hi fL)) ≠ 0 := by
  classical
  set fθ := trajectoryProj p hp (Trajectory.orbit i hi) fL
  set Kset := (Finset.range (fθ.coeff.support.sup Int.natAbs + 1)).filter
    (fun k : ℕ ↦ fL.coeff (i * (p : ℤ) ^ k) ≠ 0)
  have hsupp_ne : fθ.coeff.support.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hfθ ?_
    have hcoeff0 : fθ.coeff = 0 := Finsupp.support_eq_empty.mp hemp
    ext x
    exact Finsupp.ext_iff.mp hcoeff0 x
  obtain ⟨j, hj⟩ := hsupp_ne
  have hj_coeff : fθ.coeff j ≠ 0 := Finsupp.mem_support_iff.mp hj
  have hmem_traj : memTrajectory j (Trajectory.orbit i hi) := by
    by_contra hnot
    exact hj_coeff (trajectoryProj_mem_trajectorySubspace p hp (Trajectory.orbit i hi) fL j hnot)
  rcases hmem_traj with ⟨k₀, rfl⟩
  have hck₀ : fL.coeff (i * (p : ℤ) ^ k₀) ≠ 0 := by
    rwa [trajectoryProj_coeff,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨k₀, rfl⟩ h)] at hj_coeff
  have hi0 : i ≠ 0 := fun h0 ↦ hi (h0 ▸ dvd_zero _)
  have hi1 : 1 ≤ i.natAbs := Int.natAbs_pos.mpr hi0
  have hk₀_le : k₀ ≤ (i * (p : ℤ) ^ k₀).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hlt : k₀ < p ^ k₀ := lt_prime_pow_of_two_le hp k₀
    have hmul : p ^ k₀ ≤ i.natAbs * p ^ k₀ := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hk₀_sup : (i * (p : ℤ) ^ k₀).natAbs ≤ fθ.coeff.support.sup Int.natAbs :=
    Finset.le_sup (f := Int.natAbs) hj
  have hk₀_mem : k₀ ∈ Kset :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hck₀⟩
  have hK_ne : Kset.Nonempty := ⟨k₀, hk₀_mem⟩
  have hmax_mem : Kset.max' hK_ne ∈ Kset := Finset.max'_mem Kset hK_ne
  have hsup_eq : Kset.sup id = Kset.max' hK_ne := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup_le fun x hx ↦ Finset.le_max' Kset x hx
    · exact Finset.le_sup (f := id) hmax_mem
  have hgoal : laurentOrbitMaxExp p hp i hi fL ∈ Kset := by
    change Kset.sup id ∈ Kset
    rw [hsup_eq]
    exact hmax_mem
  exact (Finset.mem_filter.mp hgoal).2

/-- Every exponent `k > laurentOrbitMaxExp p hp i hi fL` has zero `fL`-coefficient along
`i * p ^ k`. -/
lemma laurentOrbitMaxExp_eq_zero_of_lt (p : ℕ) (hp : 2 ≤ p) {i : ℤ} (hi : ¬ (p : ℤ) ∣ i)
    (fL : LaurentPolynomial K) {k : ℕ} (hk : laurentOrbitMaxExp p hp i hi fL < k) :
    fL.coeff (i * (p : ℤ) ^ k) = 0 := by
  classical
  by_contra hck
  set fθ := trajectoryProj p hp (Trajectory.orbit i hi) fL
  set Kset := (Finset.range (fθ.coeff.support.sup Int.natAbs + 1)).filter
    (fun m : ℕ ↦ fL.coeff (i * (p : ℤ) ^ m) ≠ 0)
  have hj_coeff : fθ.coeff (i * (p : ℤ) ^ k) ≠ 0 := by
    rw [trajectoryProj_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨k, rfl⟩ h)]
    exact hck
  have hj_mem : i * (p : ℤ) ^ k ∈ fθ.coeff.support := Finsupp.mem_support_iff.mpr hj_coeff
  have hi0 : i ≠ 0 := fun h0 ↦ hi (h0 ▸ dvd_zero _)
  have hi1 : 1 ≤ i.natAbs := Int.natAbs_pos.mpr hi0
  have hk_le : k ≤ (i * (p : ℤ) ^ k).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hlt : k < p ^ k := lt_prime_pow_of_two_le hp k
    have hmul : p ^ k ≤ i.natAbs * p ^ k := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hk_sup : (i * (p : ℤ) ^ k).natAbs ≤ fθ.coeff.support.sup Int.natAbs :=
    Finset.le_sup (f := Int.natAbs) hj_mem
  have hk_mem : k ∈ Kset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hck⟩
  have hle : k ≤ laurentOrbitMaxExp p hp i hi fL := Finset.le_sup (f := id) hk_mem
  omega

/-- Partial certificate `g_θ^{(n)}` in the constructive reduction of `f_θ` along a nonzero
trajectory `θ = {i * p ^ k | k : ℕ}` (Section 4.1, `arXiv:2202.09805v1`). -/
@[expose]
noncomputable def laurentOrbitCertStep (p : ℕ) (fL : LaurentPolynomial K) (i : ℤ) :
    ℕ → LaurentPolynomial K
  | 0 => 0
  | n + 1 =>
    laurentOrbitCertStep p fL i n +
      C (∑ l ∈ Finset.range (n + 1), fL.coeff (i * (p : ℤ) ^ l)) * T (i * (p : ℤ) ^ n)

@[simp]
lemma laurentOrbitCertStep_zero (p : ℕ) (fL : LaurentPolynomial K) (i : ℤ) :
    laurentOrbitCertStep p fL i 0 = 0 :=
  rfl

@[simp]
lemma laurentOrbitCertStep_succ (p : ℕ) (fL : LaurentPolynomial K) (i : ℤ) (n : ℕ) :
    laurentOrbitCertStep p fL i (n + 1) =
      laurentOrbitCertStep p fL i n +
        C (∑ l ∈ Finset.range (n + 1), fL.coeff (i * (p : ℤ) ^ l)) * T (i * (p : ℤ) ^ n) :=
  rfl

/-- Every partial certificate `laurentOrbitCertStep p fL i n` lies in
`trajectorySubspace p (Trajectory.orbit i hi)`. -/
lemma laurentOrbitCertStep_mem_trajectorySubspace (p : ℕ) (fL : LaurentPolynomial K)
    {i : ℤ} (hi : ¬ (p : ℤ) ∣ i) (n : ℕ) :
    laurentOrbitCertStep p fL i n ∈ trajectorySubspace p (Trajectory.orbit i hi) := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    rw [laurentOrbitCertStep_succ]
    refine Submodule.add_mem _ ih ?_
    intro j hj
    rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd ⟨n, h.symm⟩ hj), mul_zero]

/-- Explicit expansion of `trajectoryProj p hp (Trajectory.orbit i hi) fL` as a finite sum over
`Finset.range (H + 1)` whenever all coefficients at `i * p ^ k` vanish for `k > H`. -/
lemma trajectoryProj_orbit_eq_sum_range (p : ℕ) (hp : 2 ≤ p) {i : ℤ} (hi : ¬ (p : ℤ) ∣ i)
    (fL : LaurentPolynomial K) {H : ℕ}
    (hH : ∀ k : ℕ, H < k → fL.coeff (i * (p : ℤ) ^ k) = 0) :
    trajectoryProj p hp (Trajectory.orbit i hi) fL =
      ∑ k ∈ Finset.range (H + 1), C (fL.coeff (i * (p : ℤ) ^ k)) * T (i * (p : ℤ) ^ k) := by
  ext j
  rw [trajectoryProj_coeff]
  have hsum : (∑ k ∈ Finset.range (H + 1),
      C (fL.coeff (i * (p : ℤ) ^ k)) * T (i * (p : ℤ) ^ k)).coeff j =
      ∑ k ∈ Finset.range (H + 1),
        (C (fL.coeff (i * (p : ℤ) ^ k)) * T (i * (p : ℤ) ^ k)).coeff j := by
    induction Finset.range (H + 1) using Finset.induction_on with
    | empty => simp
    | insert a s ha => simp [Finset.sum_insert ha]
  rw [hsum]
  simp only [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]
  by_cases hmem : memTrajectory j (Trajectory.orbit i hi)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
    rcases hmem with ⟨k, rfl⟩
    by_cases hk : k ≤ H
    · rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk
        have hne : i * (p : ℤ) ^ m ≠ i * (p : ℤ) ^ k := fun heq ↦
          hmk (eq_and_eq_of_not_dvd_mul_pow_eq hp hi hi heq).2
        simp [hne]
      · intro hk_not
        exact absurd (Finset.mem_range.mpr (by omega)) hk_not
    · push Not at hk
      rw [hH k hk, Finset.sum_eq_zero]
      intro m hm
      rw [Finset.mem_range] at hm
      have hne : i * (p : ℤ) ^ m ≠ i * (p : ℤ) ^ k := fun heq ↦ by
        have := (eq_and_eq_of_not_dvd_mul_pow_eq hp hi hi heq).2
        omega
      simp [hne]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), Finset.sum_eq_zero]
    intro m _
    have hne : i * (p : ℤ) ^ m ≠ j := fun heq ↦ hmem ⟨m, heq.symm⟩
    simp [hne]

/-- Inductive identity (`eq:harmless`, `arXiv:2202.09805v1`) for the partial remainder
`\bar{f}_θ^{(n)} = f_θ + Δ_L(g_θ^{(n)})` for `0 ≤ n ≤ H`. -/
theorem laurentOrbitRemStep_eq (p : ℕ) (hp : 2 ≤ p) {i : ℤ} (hi : ¬ (p : ℤ) ∣ i)
    (fL : LaurentPolynomial K) {H : ℕ}
    (hH : ∀ k : ℕ, H < k → fL.coeff (i * (p : ℤ) ^ k) = 0) :
    ∀ n : ℕ, n ≤ H →
      trajectoryProj p hp (Trajectory.orbit i hi) fL +
          laurentMahlerDelta p (laurentOrbitCertStep p fL i n) =
        (∑ k ∈ Finset.Icc (n + 1) H, C (fL.coeff (i * (p : ℤ) ^ k)) * T (i * (p : ℤ) ^ k)) +
          C (∑ l ∈ Finset.range (n + 1), fL.coeff (i * (p : ℤ) ^ l)) * T (i * (p : ℤ) ^ n)
  | 0, _ => by
    rw [laurentOrbitCertStep_zero, map_zero, add_zero,
      trajectoryProj_orbit_eq_sum_range p hp hi fL hH]
    cases H with
    | zero =>
      have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp]
      simp
    | succ H' =>
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, zero_add]
      have hIcc : Finset.Icc 1 (H' + 1) = Finset.Ico 1 (H' + 2) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [Finset.range_eq_Ico, hIcc,
        Finset.sum_eq_sum_Ico_succ_bot (a := 0) (b := H' + 2) (by omega)
          (fun k ↦ C (fL.coeff (i * (p : ℤ) ^ k)) * T (i * (p : ℤ) ^ k))]
      simp [add_comm]
  | n + 1, hnH => by
    have ih := laurentOrbitRemStep_eq p hp hi fL hH n (by omega)
    rw [laurentOrbitCertStep_succ, map_add, ← add_assoc, ih]
    set S_n := ∑ l ∈ Finset.range (n + 1), fL.coeff (i * (p : ℤ) ^ l)
    have hdelta_term :
        laurentMahlerDelta p (C S_n * T (i * (p : ℤ) ^ n)) =
          C S_n * T (i * (p : ℤ) ^ (n + 1)) - C S_n * T (i * (p : ℤ) ^ n) := by
      rw [laurentMahlerDelta_apply, map_mul, laurentMahlerOp_C, laurentMahlerOp_T]
      have hexp : i * (p : ℤ) ^ n * (p : ℤ) = i * (p : ℤ) ^ (n + 1) := by
        rw [pow_succ, mul_assoc]
      rw [hexp]
    have hIcc_split :
        ∑ k ∈ Finset.Icc (n + 1) H, C (fL.coeff (i * (p : ℤ) ^ k)) * T (i * (p : ℤ) ^ k) =
          C (fL.coeff (i * (p : ℤ) ^ (n + 1))) * T (i * (p : ℤ) ^ (n + 1)) +
            ∑ k ∈ Finset.Icc (n + 2) H, C (fL.coeff (i * (p : ℤ) ^ k)) * T (i * (p : ℤ) ^ k) := by
      have h1 : Finset.Icc (n + 1) H = Finset.Ico (n + 1) (H + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have h2 : Finset.Icc (n + 2) H = Finset.Ico (n + 2) (H + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [h1, h2]
      exact Finset.sum_eq_sum_Ico_succ_bot (a := n + 1) (b := H + 1) (by omega)
        (fun k ↦ C (fL.coeff (i * (p : ℤ) ^ k)) * T (i * (p : ℤ) ^ k))
    have hS_succ :
        C (∑ l ∈ Finset.range (n + 2), fL.coeff (i * (p : ℤ) ^ l)) * T (i * (p : ℤ) ^ (n + 1)) =
          C (fL.coeff (i * (p : ℤ) ^ (n + 1))) * T (i * (p : ℤ) ^ (n + 1)) +
            C S_n * T (i * (p : ℤ) ^ (n + 1)) := by
      rw [Finset.sum_range_succ, map_add, add_mul, add_comm]
    rw [hdelta_term, hIcc_split, hS_succ]
    ring

/-- The trajectory-wise Mahler certificate `g_θ` from Remark `rem:laurent-remainder` (`2 ≤ p`). -/
@[expose]
noncomputable def laurentThetaCert (p : ℕ) (hp : 2 ≤ p)
    (θ : Trajectory p) (fL : LaurentPolynomial K) : LaurentPolynomial K := by
  classical
  exact match θ with
  | .zero => 0
  | .orbit i hi =>
    if trajectoryProj p hp (.orbit i hi) fL = 0 then 0
    else laurentOrbitCertStep p fL i (laurentOrbitMaxExp p hp i hi fL)

/-- The trajectory-wise Mahler reduction `\bar{f}_θ = f_θ + Δ_L(g_θ)` from Remark
`rem:laurent-remainder` (`2 ≤ p`). -/
noncomputable def laurentThetaRem (p : ℕ) (hp : 2 ≤ p)
    (θ : Trajectory p) (fL : LaurentPolynomial K) : LaurentPolynomial K :=
  trajectoryProj p hp θ fL + laurentMahlerDelta p (laurentThetaCert p hp θ fL)

@[simp]
lemma laurentThetaCert_zero_traj (p : ℕ) (hp : 2 ≤ p) (fL : LaurentPolynomial K) :
    laurentThetaCert p hp Trajectory.zero fL = 0 :=
  rfl

@[simp]
lemma laurentThetaRem_zero_traj (p : ℕ) (hp : 2 ≤ p) (fL : LaurentPolynomial K) :
    laurentThetaRem p hp Trajectory.zero fL = C (fL.coeff 0) := by
  rw [laurentThetaRem, laurentThetaCert_zero_traj, map_zero, add_zero]
  ext j
  rw [trajectoryProj_coeff]
  by_cases hmem : memTrajectory j (Trajectory.zero (p := p))
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
    rw [memTrajectory_zero] at hmem
    subst hmem
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]
    rw [memTrajectory_zero] at hmem
    simp [hmem]

lemma laurentThetaCert_of_trajectoryProj_eq_zero (p : ℕ) (hp : 2 ≤ p)
    {θ : Trajectory p} {fL : LaurentPolynomial K} (h : trajectoryProj p hp θ fL = 0) :
    laurentThetaCert p hp θ fL = 0 := by
  classical
  cases θ with
  | zero => rfl
  | orbit i hi =>
    change (if trajectoryProj p hp (.orbit i hi) fL = 0 then 0 else _) = 0
    exact ite_eq_left_iff.mpr fun hne ↦ absurd h hne

lemma laurentThetaRem_of_trajectoryProj_eq_zero (p : ℕ) (hp : 2 ≤ p)
    {θ : Trajectory p} {fL : LaurentPolynomial K} (h : trajectoryProj p hp θ fL = 0) :
    laurentThetaRem p hp θ fL = 0 := by
  rw [laurentThetaRem, h, laurentThetaCert_of_trajectoryProj_eq_zero p hp h, map_zero, add_zero]

/-- `laurentThetaCert p hp θ fL` belongs to `trajectorySubspace p θ`. -/
lemma laurentThetaCert_mem_trajectorySubspace (p : ℕ) (hp : 2 ≤ p)
    (θ : Trajectory p) (fL : LaurentPolynomial K) :
    laurentThetaCert p hp θ fL ∈ trajectorySubspace p θ := by
  classical
  cases θ with
  | zero => exact Submodule.zero_mem _
  | orbit i hi =>
    change (if trajectoryProj p hp (.orbit i hi) fL = 0 then 0 else _) ∈ _
    split_ifs
    · exact Submodule.zero_mem _
    · exact laurentOrbitCertStep_mem_trajectorySubspace p fL hi _

/-- Explicit monomial formula `\bar{f}_θ = C (dres(fL, ∞)_θ) * T (i * p ^ h)` on a nonzero
orbit `θ = Trajectory.orbit i hi` with `trajectoryProj p hp θ fL ≠ 0`. -/
lemma laurentThetaRem_orbit_of_ne_zero (p : ℕ) (hp : 2 ≤ p) {i : ℤ} (hi : ¬ (p : ℤ) ∣ i)
    {fL : LaurentPolynomial K} (hfθ : trajectoryProj p hp (Trajectory.orbit i hi) fL ≠ 0) :
    laurentThetaRem p hp (Trajectory.orbit i hi) fL =
      C (laurentResidue p hp fL (Trajectory.orbit i hi)) *
        T (i * (p : ℤ) ^ (laurentOrbitMaxExp p hp i hi fL)) := by
  classical
  set h := laurentOrbitMaxExp p hp i hi fL
  have hcert : laurentThetaCert p hp (Trajectory.orbit i hi) fL =
      laurentOrbitCertStep p fL i h := by
    change (if trajectoryProj p hp (.orbit i hi) fL = 0 then 0 else _) = _
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hfθ
  have hH : ∀ k : ℕ, h < k → fL.coeff (i * (p : ℤ) ^ k) = 0 :=
    fun k hk ↦ laurentOrbitMaxExp_eq_zero_of_lt p hp hi fL hk
  rw [laurentThetaRem, hcert, laurentOrbitRemStep_eq p hp hi fL hH h le_rfl]
  have hemp : Finset.Icc (h + 1) h = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hemp, Finset.sum_empty, zero_add, laurentResidue_orbit_eq_sum_range p hp fL hi hH]

/-- `laurentThetaRem p hp θ fL = 0` if and only if `laurentResidue p hp fL θ = 0`. -/
lemma laurentThetaRem_eq_zero_iff (p : ℕ) (hp : 2 ≤ p)
    (θ : Trajectory p) (fL : LaurentPolynomial K) :
    laurentThetaRem p hp θ fL = 0 ↔ laurentResidue p hp fL θ = 0 := by
  cases θ with
  | zero =>
    rw [laurentThetaRem_zero_traj, laurentResidue_zero_traj]
    exact ⟨fun h ↦ by simpa using congrArg (fun q : LaurentPolynomial K ↦ q.coeff 0) h,
      fun h ↦ by rw [h, map_zero]⟩
  | orbit i hi =>
    by_cases hfθ : trajectoryProj p hp (Trajectory.orbit i hi) fL = 0
    · rw [laurentThetaRem_of_trajectoryProj_eq_zero p hp hfθ,
        laurentResidue_eq_sum_trajectoryProj, hfθ]
      simp
    · rw [laurentThetaRem_orbit_of_ne_zero p hp hi hfθ]
      constructor
      · intro h
        have h1 : C (laurentResidue p hp fL (Trajectory.orbit i hi)) = 0 :=
          (LaurentPolynomial.isUnit_T (R := K) _).mul_left_eq_zero.mp h
        simpa using congrArg (fun q : LaurentPolynomial K ↦ q.coeff 0) h1
      · intro h
        rw [h, map_zero, zero_mul]

/-- Every trajectory remainder `laurentThetaRem p hp θ fL` has dispersion `0` at `∞`. -/
lemma laurentDisp_laurentThetaRem_eq_zero (p : ℕ) (hp : 2 ≤ p)
    (θ : Trajectory p) (fL : LaurentPolynomial K) :
    laurentDisp p hp (laurentThetaRem p hp θ fL) = 0 := by
  cases θ with
  | zero =>
    rw [laurentThetaRem_zero_traj, laurentDisp_C]
  | orbit i hi =>
    by_cases hfθ : trajectoryProj p hp (Trajectory.orbit i hi) fL = 0
    · rw [laurentThetaRem_of_trajectoryProj_eq_zero p hp hfθ, laurentDisp_zero]
    · rw [laurentThetaRem_orbit_of_ne_zero p hp hi hfθ, laurentDisp_C_mul_T]

/-- `laurentThetaRem` commutes with scalar multiplication by `c : K`. -/
lemma laurentThetaRem_smul (p : ℕ) (hp : 2 ≤ p) (c : K)
    (θ : Trajectory p) (fL : LaurentPolynomial K) :
    laurentThetaRem p hp θ (c • fL) = c • laurentThetaRem p hp θ fL := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, zero_smul, laurentThetaRem_of_trajectoryProj_eq_zero p hp (map_zero _)]
  · cases θ with
    | zero =>
      rw [laurentThetaRem_zero_traj, laurentThetaRem_zero_traj]
      ext j
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj]
    | orbit i hi =>
      by_cases hfθ : trajectoryProj p hp (Trajectory.orbit i hi) fL = 0
      · have hcfθ : trajectoryProj p hp (Trajectory.orbit i hi) (c • fL) = 0 := by
          rw [map_smul, hfθ, smul_zero]
        rw [laurentThetaRem_of_trajectoryProj_eq_zero p hp hcfθ,
          laurentThetaRem_of_trajectoryProj_eq_zero p hp hfθ, smul_zero]
      · have hcfθ : trajectoryProj p hp (Trajectory.orbit i hi) (c • fL) ≠ 0 := by
          rw [map_smul]
          exact smul_ne_zero hc hfθ
        have hmax_eq : laurentOrbitMaxExp p hp i hi (c • fL) = laurentOrbitMaxExp p hp i hi fL := by
          refine le_antisymm ?_ ?_
          · by_contra hlt
            push Not at hlt
            have h0 := laurentOrbitMaxExp_eq_zero_of_lt p hp hi fL hlt
            have hne := laurentOrbitMaxExp_spec p hp hi hcfθ
            simp [h0] at hne
          · by_contra hlt
            push Not at hlt
            have h0 := laurentOrbitMaxExp_eq_zero_of_lt p hp hi (c • fL) hlt
            have hne := laurentOrbitMaxExp_spec p hp hi hfθ
            simp [hc, hne] at h0
        rw [laurentThetaRem_orbit_of_ne_zero p hp hi hcfθ,
          laurentThetaRem_orbit_of_ne_zero p hp hi hfθ,
          laurentResidue_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hmax_eq,
          map_mul, Algebra.smul_def, mul_assoc]
        rfl

/-- Canonical finite trajectory support `fL.coeff.support.image (trajectoryOf p hp)` of a Laurent
polynomial `fL`. -/
noncomputable def laurentTrajSupport (p : ℕ) (hp : 2 ≤ p)
    (fL : LaurentPolynomial K) : Finset (Trajectory p) := by
  classical
  exact fL.coeff.support.image (trajectoryOf p hp)

lemma laurentTrajSupport_def (p : ℕ) (hp : 2 ≤ p)
    (fL : LaurentPolynomial K) :
    laurentTrajSupport p hp fL =
      let _ := Classical.decEq (Trajectory p)
      fL.coeff.support.image (trajectoryOf p hp) := by
  ext θ
  simp [laurentTrajSupport]

/-- Outside `laurentTrajSupport p hp fL`, every trajectory projection vanishes. -/
lemma trajectoryProj_eq_zero_of_notMem_laurentTrajSupport (p : ℕ) (hp : 2 ≤ p)
    (fL : LaurentPolynomial K) (θ : Trajectory p) (hθ : θ ∉ laurentTrajSupport p hp fL) :
    trajectoryProj p hp θ fL = 0 := by
  classical
  ext j
  rw [trajectoryProj_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hj
  · have hθ_eq : θ = trajectoryOf p hp j := eq_trajectoryOf_of_mem hp hj
    have hj_not : j ∉ fL.coeff.support := by
      intro hmem
      apply hθ
      rw [laurentTrajSupport, hθ_eq]
      exact Finset.mem_image_of_mem _ hmem
    simpa [Finsupp.mem_support_iff] using hj_not
  · rfl

/-- The constructive Laurent Mahler certificate `g_L` from Remark `rem:laurent-remainder`
(`2 ≤ p`), obtained by summing `laurentThetaCert p hp θ fL` over `laurentTrajSupport p hp fL`. -/
noncomputable def laurentCert (p : ℕ) (hp : 2 ≤ p)
    (fL : LaurentPolynomial K) : LaurentPolynomial K :=
  ∑ θ ∈ laurentTrajSupport p hp fL, laurentThetaCert p hp θ fL

/-- The canonical Laurent Mahler reduction `\bar{f}_L = f_L + Δ_L(g_L)` from Remark
`rem:laurent-remainder` (`2 ≤ p`), obtained by summing `laurentThetaRem p hp θ fL` over
`laurentTrajSupport p hp fL`. -/
@[expose]
noncomputable def laurentRem (p : ℕ) (hp : 2 ≤ p)
    (fL : LaurentPolynomial K) : LaurentPolynomial K :=
  ∑ θ ∈ laurentTrajSupport p hp fL, laurentThetaRem p hp θ fL

lemma laurentRem_def (p : ℕ) (hp : 2 ≤ p)
    (fL : LaurentPolynomial K) :
    laurentRem p hp fL = ∑ θ ∈ laurentTrajSupport p hp fL, laurentThetaRem p hp θ fL :=
  rfl

/-- Fundamental decomposition `\bar{f}_L = f_L + Δ_L(g_L)` (`rem:laurent-remainder`). -/
theorem laurentRem_eq_add_laurentMahlerDelta (p : ℕ) (hp : 2 ≤ p) (fL : LaurentPolynomial K) :
    laurentRem p hp fL = fL + laurentMahlerDelta p (laurentCert p hp fL) := by
  rw [laurentRem, laurentCert]
  simp_rw [laurentThetaRem]
  rw [Finset.sum_add_distrib, map_sum,
    sum_trajectoryProj_eq p hp fL (trajectoryProj_eq_zero_of_notMem_laurentTrajSupport p hp fL)]

/-- For every maximal trajectory `θ`, the `θ`-projection of `laurentRem p hp fL` equals
`laurentThetaRem p hp θ fL`. -/
lemma trajectoryProj_laurentRem (p : ℕ) (hp : 2 ≤ p)
    (θ : Trajectory p) (fL : LaurentPolynomial K) :
    trajectoryProj p hp θ (laurentRem p hp fL) = laurentThetaRem p hp θ fL := by
  rw [laurentRem, map_sum]
  have hterm : ∀ θ' : Trajectory p,
      trajectoryProj p hp θ (laurentThetaRem p hp θ' fL) =
        if θ' = θ then laurentThetaRem p hp θ fL else 0 := by
    intro θ'
    have hmem_sub : laurentThetaRem p hp θ' fL ∈ trajectorySubspace p θ' := by
      rw [laurentThetaRem]
      refine Submodule.add_mem _ (trajectoryProj_mem_trajectorySubspace p hp θ' fL) ?_
      intro j hj
      simp only [laurentMahlerDelta_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        laurentMahlerOp_coeff p (by omega)]
      have h0 : (laurentThetaCert p hp θ' fL).coeff j = 0 :=
        laurentThetaCert_mem_trajectorySubspace p hp θ' fL j hj
      rw [h0, sub_zero]
      split_ifs with hdiv
      · obtain ⟨k, rfl⟩ := hdiv
        have hdiv_eq : (p : ℤ) * k / (p : ℤ) = k := by
          rw [mul_comm, Int.mul_ediv_cancel _ (by omega)]
        rw [hdiv_eq]
        refine laurentThetaCert_mem_trajectorySubspace p hp θ' fL k fun hk ↦ hj ?_
        rw [mul_comm]
        simpa using (mul_prime_pow_mem_iff hp θ' k 1).mpr hk
      · rfl
    split_ifs with hθ'
    · rw [hθ']
      exact (mem_trajectorySubspace_iff_trajectoryProj_eq p hp θ _).mp (hθ' ▸ hmem_sub)
    · ext j
      rw [trajectoryProj_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hj
      · have hdisj := Set.disjoint_left.mp (trajectory_disjoint hp (Ne.symm hθ')) hj
        exact hmem_sub j hdisj
      · rfl
  simp_rw [hterm]
  by_cases hθ : θ ∈ laurentTrajSupport p hp fL
  · simp [hθ]
  · simp only [Finset.sum_ite_eq', ite_eq_right_iff.mpr (fun h ↦ absurd h hθ)]
    symm
    exact laurentThetaRem_of_trajectoryProj_eq_zero p hp
      (trajectoryProj_eq_zero_of_notMem_laurentTrajSupport p hp fL θ hθ)

/-- `laurentRem p hp fL = 0` if and only if `laurentResidue p hp fL = 0`. -/
theorem laurentRem_eq_zero_iff (p : ℕ) (hp : 2 ≤ p) (fL : LaurentPolynomial K) :
    laurentRem p hp fL = 0 ↔ laurentResidue p hp fL = 0 := by
  constructor
  · intro hrem
    ext θ
    have hθ : laurentThetaRem p hp θ fL = 0 := by
      rw [← trajectoryProj_laurentRem p hp θ fL, hrem, map_zero]
    exact (laurentThetaRem_eq_zero_iff p hp θ fL).mp hθ
  · intro hres
    rw [laurentRem]
    refine Finset.sum_eq_zero fun θ _ ↦ ?_
    refine (laurentThetaRem_eq_zero_iff p hp θ fL).mpr ?_
    rw [hres, Finsupp.zero_apply]

/-- `laurentRem` commutes with scalar multiplication by `c : K`. -/
theorem laurentRem_smul (p : ℕ) (hp : 2 ≤ p) (c : K) (fL : LaurentPolynomial K) :
    laurentRem p hp (c • fL) = c • laurentRem p hp fL := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, zero_smul, (laurentRem_eq_zero_iff p hp 0).mpr (laurentResidue_zero p hp)]
  · have hsupp : laurentTrajSupport p hp (c • fL) = laurentTrajSupport p hp fL := by
      classical
      have hc_supp : (c • fL).coeff.support = fL.coeff.support := by
        ext j
        rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul,
          Finsupp.smul_apply, smul_eq_mul, mul_ne_zero_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hc, h⟩⟩
      rw [laurentTrajSupport, laurentTrajSupport, hc_supp]
    rw [laurentRem, laurentRem, hsupp, Finset.smul_sum]
    exact Finset.sum_congr rfl fun θ _ ↦ laurentThetaRem_smul p hp c θ fL

/-- The Laurent Mahler reduction `laurentRem p hp fL` always has dispersion `0` at `∞`. -/
theorem laurentDisp_laurentRem_eq_zero (p : ℕ) (hp : 2 ≤ p) (fL : LaurentPolynomial K) :
    laurentDisp p hp (laurentRem p hp fL) = 0 := by
  rw [← Nat.le_zero, laurentDisp_le_iff]
  intro j d hj0 hcj hcjd
  set θ := trajectoryOf p hp j
  have hmem_j : memTrajectory j θ := mem_trajectoryOf_self p hp j
  have hmem_jd : memTrajectory (j * (p : ℤ) ^ d) θ :=
    (mul_prime_pow_mem_iff hp θ j d).mpr hmem_j
  have hθj : (laurentThetaRem p hp θ fL).coeff j ≠ 0 := by
    rw [← trajectoryProj_laurentRem, trajectoryProj_coeff,
      ite_eq_left_iff.mpr (fun h ↦ absurd hmem_j h)]
    exact hcj
  have hθjd : (laurentThetaRem p hp θ fL).coeff (j * (p : ℤ) ^ d) ≠ 0 := by
    rw [← trajectoryProj_laurentRem, trajectoryProj_coeff,
      ite_eq_left_iff.mpr (fun h ↦ absurd hmem_jd h)]
    exact hcjd
  have hle := le_laurentDisp hp hj0 hθj hθjd
  rw [laurentDisp_laurentThetaRem_eq_zero] at hle
  exact hle

end LaurentReduction

section LaurentSummability

variable {K : Type*} [Field K]

/-- Proposition `prop:laurent-residues` (Laurent level, `arXiv:2202.09805v1`): a Laurent
polynomial `fL` belongs to the image of `laurentMahlerDelta p` (`2 ≤ p`) if and only if
`laurentResidue p hp fL = 0`. -/
theorem exists_laurentMahlerDelta_eq_iff_laurentResidue_eq_zero (p : ℕ) (hp : 2 ≤ p)
    (fL : LaurentPolynomial K) :
    (∃ gL : LaurentPolynomial K, laurentMahlerDelta p gL = fL) ↔
      laurentResidue p hp fL = 0 := by
  constructor
  · rintro ⟨gL, rfl⟩
    exact laurentResidue_laurentMahlerDelta p hp gL
  · intro hres
    refine ⟨-laurentCert p hp fL, ?_⟩
    have hrem : laurentRem p hp fL = 0 := (laurentRem_eq_zero_iff p hp fL).mpr hres
    rw [laurentRem_eq_add_laurentMahlerDelta, add_comm] at hrem
    rw [map_neg]
    exact neg_eq_iff_add_eq_zero.mpr hrem

/-- If `mahlerDelta p hp1 g = laurentToRatFunc fL` for `g : RatFunc K` and
`fL : LaurentPolynomial K` (`2 ≤ p`), then `g` lies in the image of `laurentToRatFunc`. -/
lemma exists_laurentToRatFunc_eq_of_mahlerDelta_eq_laurentToRatFunc (p : ℕ) (hp : 2 ≤ p)
    {g : RatFunc K} {fL : LaurentPolynomial K}
    (hg : mahlerDelta p (by omega) g = laurentToRatFunc fL) :
    ∃ gL : LaurentPolynomial K, laurentToRatFunc gL = g := by
  have hp1 : 1 ≤ p := by omega
  have hp0 : 0 < p := by omega
  set v : ℕ := g.denom.rootMultiplicity 0
  have hdvd_v : Polynomial.X ^ v ∣ g.denom := by
    simpa using Polynomial.pow_rootMultiplicity_dvd g.denom 0
  obtain ⟨q, hdenom_eq⟩ := hdvd_v
  have hdenom0 : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hdenom_eq ▸ hdenom0)
  have hX_not_dvd_q : ¬ (Polynomial.X ∣ q) := by
    intro hXq
    obtain ⟨r, rfl⟩ := hXq
    have hdvd_v1 : (Polynomial.X - Polynomial.C 0) ^ (v + 1) ∣ g.denom := by
      refine ⟨r, ?_⟩
      simp only [Polynomial.C_0, sub_zero, pow_succ]
      rw [hdenom_eq]
      ring
    exact (Polynomial.rootMultiplicity_le_iff hdenom0 0 v).mp le_rfl hdvd_v1
  have hq_coeff0 : q.coeff 0 ≠ 0 := fun h0 ↦ hX_not_dvd_q (Polynomial.X_dvd_iff.mpr h0)
  have hexp_q_coeff0 : (Polynomial.expand K p q).coeff 0 ≠ 0 := by
    have h0 : (Polynomial.expand K p q).coeff (0 * p) = q.coeff 0 :=
      Polynomial.coeff_expand_mul hp0 q 0
    rw [zero_mul] at h0
    rw [h0]
    exact hq_coeff0
  have hcop_exp_q_X_pow : ∀ m : ℕ, IsCoprime (Polynomial.expand K p q) (Polynomial.X ^ m) := by
    intro m
    have hnot_dvd : ¬ (Polynomial.X ∣ Polynomial.expand K p q) := fun h ↦
      hexp_q_coeff0 (Polynomial.X_dvd_iff.mp h)
    exact ((Polynomial.irreducible_X.coprime_iff_not_dvd).mpr hnot_dvd).symm.pow_right
  have hexp_q_dvd_exp_denom : Polynomial.expand K p q ∣ Polynomial.expand K p g.denom := by
    rw [hdenom_eq, map_mul]
    exact dvd_mul_left _ _
  have hcop_num_denom : IsCoprime g.num g.denom := RatFunc.isCoprime_num_denom g
  have hcop_exp_num_denom :
      IsCoprime (Polynomial.expand K p g.num) (Polynomial.expand K p g.denom) :=
    hcop_num_denom.map (Polynomial.expand K p).toRingHom
  have hcop_exp_q_num : IsCoprime (Polynomial.expand K p q) (Polynomial.expand K p g.num) := by
    obtain ⟨u, hu⟩ := hexp_q_dvd_exp_denom
    rw [hu] at hcop_exp_num_denom
    exact (IsCoprime.of_mul_right_left hcop_exp_num_denom).symm
  obtain ⟨n, f', hf'⟩ := LaurentPolynomial.exists_T_pow fL
  have hf'_rat : laurentToRatFunc fL * (RatFunc.X : RatFunc K) ^ n =
      algebraMap (Polynomial K) (RatFunc K) f' := by
    have h1 := congrArg (laurentToRatFunc (K := K)) hf'
    rw [map_mul, laurentToRatFunc_T, zpow_natCast, laurentToRatFunc_toLaurent] at h1
    exact h1.symm
  have hg_frac : g =
      algebraMap (Polynomial K) (RatFunc K) g.num /
        algebraMap (Polynomial K) (RatFunc K) g.denom :=
    (RatFunc.num_div_denom g).symm
  have hmop_frac : mahlerOp p hp1 g =
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.expand K p g.num) /
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.expand K p g.denom) := by
    conv_lhs => rw [hg_frac]
    rw [map_div₀, mahlerOp_algebraMap_polynomial, mahlerOp_algebraMap_polynomial]
  have hpoly_eq :
      Polynomial.X ^ n *
          (Polynomial.expand K p g.num * g.denom - g.num * Polynomial.expand K p g.denom) =
        f' * Polynomial.expand K p g.denom * g.denom := by
    apply RatFunc.algebraMap_injective K
    simp only [map_mul, map_sub, map_pow, RatFunc.algebraMap_X]
    have hdenom_rat : algebraMap (Polynomial K) (RatFunc K) g.denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hdenom0
    have hexp_denom_rat :
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.expand K p g.denom) ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr
        ((Polynomial.expand_ne_zero hp0).mpr hdenom0)
    have hdelta_rat :
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.expand K p g.num) /
          algebraMap (Polynomial K) (RatFunc K) (Polynomial.expand K p g.denom) -
        algebraMap (Polynomial K) (RatFunc K) g.num /
          algebraMap (Polynomial K) (RatFunc K) g.denom =
        laurentToRatFunc fL := by
      rw [← hmop_frac, ← hg_frac, ← mahlerDelta_apply]
      exact hg
    calc (RatFunc.X : RatFunc K) ^ n *
          (algebraMap (Polynomial K) (RatFunc K) (Polynomial.expand K p g.num) *
              algebraMap (Polynomial K) (RatFunc K) g.denom -
            algebraMap (Polynomial K) (RatFunc K) g.num *
              algebraMap (Polynomial K) (RatFunc K) (Polynomial.expand K p g.denom))
        = (RatFunc.X : RatFunc K) ^ n *
            (algebraMap (Polynomial K) (RatFunc K) (Polynomial.expand K p g.num) /
              algebraMap (Polynomial K) (RatFunc K) (Polynomial.expand K p g.denom) -
            algebraMap (Polynomial K) (RatFunc K) g.num /
              algebraMap (Polynomial K) (RatFunc K) g.denom) *
            algebraMap (Polynomial K) (RatFunc K) (Polynomial.expand K p g.denom) *
            algebraMap (Polynomial K) (RatFunc K) g.denom := by
          field_simp [hexp_denom_rat, hdenom_rat]
      _ = (laurentToRatFunc fL * (RatFunc.X : RatFunc K) ^ n) *
            algebraMap (Polynomial K) (RatFunc K) (Polynomial.expand K p g.denom) *
            algebraMap (Polynomial K) (RatFunc K) g.denom := by
          rw [hdelta_rat]
          ring
      _ = algebraMap (Polynomial K) (RatFunc K) f' *
            algebraMap (Polynomial K) (RatFunc K) (Polynomial.expand K p g.denom) *
            algebraMap (Polynomial K) (RatFunc K) g.denom := by
          rw [hf'_rat]
  have hdvd_rhs : Polynomial.expand K p q ∣
      f' * Polynomial.expand K p g.denom * g.denom :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hexp_q_dvd_exp_denom f') g.denom
  have hdvd_lhs : Polynomial.expand K p q ∣
      Polynomial.X ^ n *
        (Polynomial.expand K p g.num * g.denom - g.num * Polynomial.expand K p g.denom) := by
    rwa [hpoly_eq]
  have hdvd_diff : Polynomial.expand K p q ∣
      Polynomial.expand K p g.num * g.denom - g.num * Polynomial.expand K p g.denom :=
    (hcop_exp_q_X_pow n).dvd_of_dvd_mul_left hdvd_lhs
  have hdvd_second : Polynomial.expand K p q ∣ g.num * Polynomial.expand K p g.denom :=
    dvd_mul_of_dvd_right hexp_q_dvd_exp_denom g.num
  have hdvd_first : Polynomial.expand K p q ∣ Polynomial.expand K p g.num * g.denom := by
    have hadd := dvd_add hdvd_diff hdvd_second
    simpa using hadd
  have hdvd_denom : Polynomial.expand K p q ∣ g.denom :=
    hcop_exp_q_num.dvd_of_dvd_mul_left hdvd_first
  rw [hdenom_eq] at hdvd_denom
  have hdvd_q : Polynomial.expand K p q ∣ q :=
    (hcop_exp_q_X_pow v).dvd_of_dvd_mul_left hdvd_denom
  have hdeg_le : (Polynomial.expand K p q).natDegree ≤ q.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd_q hq0
  rw [Polynomial.natDegree_expand] at hdeg_le
  have hq_deg0 : q.natDegree = 0 := by nlinarith
  have hq_eq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
  refine ⟨Polynomial.toLaurent g.num * LaurentPolynomial.T (-(v : ℤ)) *
    LaurentPolynomial.C (q.coeff 0)⁻¹, ?_⟩
  rw [map_mul, map_mul, laurentToRatFunc_toLaurent, laurentToRatFunc_T, laurentToRatFunc_C,
    zpow_neg, zpow_natCast]
  conv_rhs => rw [hg_frac]
  rw [hdenom_eq, hq_eq_C, Polynomial.coeff_C_zero, map_mul, map_pow,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hXv_ne : ((RatFunc.X : RatFunc K) ^ v) ≠ 0 := pow_ne_zero v RatFunc.X_ne_zero
  have hCq_ne : (RatFunc.C (q.coeff 0) : RatFunc K) ≠ 0 :=
    (map_ne_zero_iff _ RatFunc.C_injective).mpr hq_coeff0
  field_simp [hXv_ne, hCq_ne]
  rw [mul_assoc, ← map_mul, one_div_mul_cancel hq_coeff0, map_one, mul_one]

/-- Proposition `prop:laurent-residues` (`arXiv:2202.09805v1`): for any Laurent polynomial
`fL : LaurentPolynomial K` and `2 ≤ p`, `laurentToRatFunc fL` is Mahler summable in `RatFunc K`
if and only if `laurentResidue p hp fL = 0`. -/
theorem isMahlerSummable_laurentToRatFunc_iff (p : ℕ) (hp : 2 ≤ p)
    (fL : LaurentPolynomial K) :
    IsMahlerSummable p (by omega) (laurentToRatFunc fL) ↔ laurentResidue p hp fL = 0 := by
  rw [← exists_laurentMahlerDelta_eq_iff_laurentResidue_eq_zero p hp fL]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨gL, rfl⟩ := exists_laurentToRatFunc_eq_of_mahlerDelta_eq_laurentToRatFunc p hp hg
    rw [← laurentToRatFunc_laurentMahlerDelta p (by omega) gL] at hg
    exact ⟨gL, laurentToRatFunc_injective hg⟩
  · rintro ⟨gL, rfl⟩
    exact ⟨laurentToRatFunc gL, (laurentToRatFunc_laurentMahlerDelta p (by omega) gL).symm⟩

end LaurentSummability

attribute [nolint defsWithUnderscore]
  laurentResidue laurentDispSet laurentDisp laurentOrbitMaxExp laurentOrbitCertStep
  laurentThetaCert laurentThetaRem laurentTrajSupport laurentCert laurentRem

end Papers.arxiv_2202_09805
