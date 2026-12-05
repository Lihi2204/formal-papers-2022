module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Vassena, "Structural conditions for
   saddle-node bifurcations in chemical reaction networks", arXiv:2209.14705,
   https://arxiv.org/abs/2209.14705v2, DOI: https://doi.org/10.1137/22M1527933. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

import PaperLib.Algebra.DualNumber.Matrix
import PaperLib.Algebra.Polynomial.Parity
import PaperLib.FieldTheory.IsAlgClosed.Roots
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Pure Matrix Hyperbolicity Perturbation for Simple-Zero Jacobians

This module proves the pure matrix perturbation theorem needed to clear nonzero purely imaginary
eigenvalues from a real square matrix `G : Matrix M M ℝ` with a simple zero eigenvalue
(`G.det = 0` and `G.adjugate.trace ≠ 0`) and at most one vanishing diagonal entry, by positive
diagonal column scaling `G * Matrix.diagonal t` arbitrarily close to the identity scaling `1`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2209.14705».charpoly_coeff_one`: the linear coefficient of `A.charpoly` is
  `(-1) ^ (Fintype.card M - 1) * A.adjugate.trace`.
* `Papers.«arxiv-2209.14705».charpoly_X_dvd_of_det_eq_zero`: `X ∣ A.charpoly` when `A.det = 0`.
* `Papers.«arxiv-2209.14705».charpoly_rootMultiplicity_zero_eq_one_iff`: over a nontrivial
  commutative ring, `A.charpoly.rootMultiplicity 0 = 1 ↔ A.det = 0 ∧ A.adjugate.trace ≠ 0`.
* `Papers.«arxiv-2209.14705».exists_diagonal_mul_hyperbolic_of_simple_zero`: if `G.det = 0`,
  `G.adjugate.trace ≠ 0`, and at most one diagonal entry `G i i` vanishes, then arbitrarily
  close to `1` there exists `t : M → ℝ` with `0 < t i` such that `(G * Matrix.diagonal t)` still
  has a simple zero eigenvalue and no nonzero purely imaginary eigenvalues.
* `Papers.«arxiv-2209.14705».exists_diagonal_mul_simple_zero_hyperbolic`: bundles the same
  perturbation directly with `(G * Matrix.diagonal t).charpoly.rootMultiplicity 0 = 1`.
-/

public section

namespace Papers.arxiv_2209_14705

open Matrix Polynomial
open scoped MvPolynomial

/-! ## First-Order Characteristic Polynomial Coefficient and Simple Zero Eigenvalue -/

private theorem aeval_eps_snd {R : Type*} [CommRing R] (p : R[X]) :
    (Polynomial.aeval (DualNumber.eps : DualNumber R) p).snd = p.coeff 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r =>
    rw [aeval_monomial, coeff_monomial, TrivSqZeroExt.algebraMap_eq_inl]
    rcases n with _ | _ | n
    · simp only [pow_zero, mul_one, TrivSqZeroExt.snd_inl]
      rw [Finsupp.single_apply, ite_eq_right (by decide)]
    · simp [TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps]
    · have heps2 : (DualNumber.eps : DualNumber R) ^ (n + 2) = 0 := by
        rw [pow_add, DualNumber.eps_pow_two, mul_zero]
      simp only [heps2, mul_zero, TrivSqZeroExt.snd_zero]
      rw [Finsupp.single_apply, ite_eq_right (by omega)]

/-- The coefficient of `X` in `A.charpoly` is
`(-1) ^ (Fintype.card M - 1) * A.adjugate.trace`. -/
theorem charpoly_coeff_one {R M : Type*} [CommRing R] [Fintype M] [DecidableEq M]
    (A : Matrix M M R) :
    A.charpoly.coeff 1 = (-1 : R) ^ (Fintype.card M - 1) * A.adjugate.trace := by
  rw [← aeval_eps_snd A.charpoly, Polynomial.aeval_def, ← Polynomial.eval_map,
    ← Matrix.charpoly_map A (algebraMap R (DualNumber R)), Matrix.eval_charpoly]
  have hmat : Matrix.scalar M (DualNumber.eps : DualNumber R) -
      A.map (algebraMap R (DualNumber R)) =
      (-A).map TrivSqZeroExt.inl + (1 : Matrix M M R).map TrivSqZeroExt.inr := by
    ext i j : 2 <;> by_cases hij : i = j <;>
      simp [hij, Matrix.scalar_apply, TrivSqZeroExt.algebraMap_eq_inl, DualNumber.fst_eps,
        DualNumber.snd_eps, sub_eq_add_neg, add_comm]
  rw [hmat, Matrix.snd_det_map_inl_add_map_inr, Matrix.mul_one, ← neg_one_smul R A,
    Matrix.adjugate_smul, Matrix.trace_smul, smul_eq_mul]

private theorem charpoly_coeff_zero_eq_zero_iff {R M : Type*} [CommRing R] [Fintype M]
    [DecidableEq M] (A : Matrix M M R) :
    A.charpoly.coeff 0 = 0 ↔ A.det = 0 := by
  have h := Matrix.det_eq_sign_charpoly_coeff A
  refine ⟨fun hc ↦ by rw [h, hc, mul_zero], fun hd ↦ ?_⟩
  rw [hd] at h
  have hu : ((-1 : R) ^ Fintype.card M) * ((-1 : R) ^ Fintype.card M) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simpa [← mul_assoc, hu] using (congr_arg (((-1 : R) ^ Fintype.card M) * ·) h).symm

/-- If `A.det = 0`, then `X` divides `A.charpoly`. -/
theorem charpoly_X_dvd_of_det_eq_zero {R M : Type*} [CommRing R] [Fintype M] [DecidableEq M]
    {A : Matrix M M R} (hdet : A.det = 0) :
    (X : R[X]) ∣ A.charpoly :=
  Polynomial.X_dvd_iff.mpr ((charpoly_coeff_zero_eq_zero_iff A).mpr hdet)

/-- Over a nontrivial commutative ring, `0` is a simple root of `A.charpoly` if and only if
`A.det = 0` and `A.adjugate.trace ≠ 0`. -/
theorem charpoly_rootMultiplicity_zero_eq_one_iff {R M : Type*} [CommRing R] [Nontrivial R]
    [Fintype M] [DecidableEq M] (A : Matrix M M R) :
    A.charpoly.rootMultiplicity 0 = 1 ↔ A.det = 0 ∧ A.adjugate.trace ≠ 0 := by
  have hne : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  have h1 : 1 ≤ A.charpoly.rootMultiplicity 0 ↔ (X : R[X]) ∣ A.charpoly := by
    simpa using Polynomial.le_rootMultiplicity_iff hne (a := (0 : R)) (n := 1)
  have h2 : 2 ≤ A.charpoly.rootMultiplicity 0 ↔ (X : R[X]) ^ 2 ∣ A.charpoly := by
    simpa using Polynomial.le_rootMultiplicity_iff hne (a := (0 : R)) (n := 2)
  have hrm : A.charpoly.rootMultiplicity 0 = 1 ↔
      (X : R[X]) ∣ A.charpoly ∧ ¬ ((X : R[X]) ^ 2 ∣ A.charpoly) := by
    rw [← h1, ← h2]; omega
  rw [hrm, Polynomial.X_dvd_iff, Polynomial.X_pow_dvd_iff]
  have htr1 : A.charpoly.coeff 1 ≠ 0 ↔ A.adjugate.trace ≠ 0 := by
    rw [charpoly_coeff_one]
    have hu : IsUnit ((-1 : R) ^ (Fintype.card M - 1)) := isUnit_neg_one.pow _
    exact ⟨fun h h0 ↦ h (by rw [h0, mul_zero]), fun h h0 ↦ h (hu.mul_right_eq_zero.mp h0)⟩
  constructor
  · rintro ⟨hc0, hnot⟩
    exact ⟨(charpoly_coeff_zero_eq_zero_iff A).mp hc0,
      htr1.mp fun hc1 ↦ hnot fun d hd ↦ by interval_cases d <;> assumption⟩
  · rintro ⟨hd, ht⟩
    exact ⟨(charpoly_coeff_zero_eq_zero_iff A).mpr hd,
      fun hforall ↦ htr1.mpr ht (hforall 1 (by decide))⟩

/-! ## Elementary Algebraic and Polynomial Helpers -/

private theorem trace_adjugate_map {R S M : Type*} [CommRing R] [CommRing S] [Fintype M]
    [DecidableEq M] (f : R →+* S) (A : Matrix M M R) :
    (A.map f).adjugate.trace = f A.adjugate.trace := by
  have hadj : (A.map f).adjugate = A.adjugate.map f := (RingHom.map_adjugate f A).symm
  simp [hadj, Matrix.trace, map_sum]

private theorem natDegree_comp_neg_X_of_monic {R : Type*} [CommRing R] [Nontrivial R]
    {p : R[X]} (hp : p.Monic) : (p.comp (-X)).natDegree = p.natDegree := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk
    rw [Polynomial.comp_neg_X_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, mul_zero]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.comp_neg_X_coeff, hp.coeff_natDegree, mul_one]; intro h0
    have hsq : ((-1 : R) ^ p.natDegree) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [h0, zero_pow two_ne_zero] at hsq; exact zero_ne_one hsq

private theorem optionEquivLeft_symm_eq_eval_map {R σ : Type*} [CommRing R]
    (p : (MvPolynomial σ R)[X]) :
    (MvPolynomial.optionEquivLeft R σ).symm p =
      (p.map (MvPolynomial.rename Option.some).toRingHom).eval (MvPolynomial.X none) := by
  have hC : ∀ r : MvPolynomial σ R,
      (MvPolynomial.optionEquivLeft R σ).symm (C r) = MvPolynomial.rename Option.some r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_symm_C_C]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a m ih =>
      rw [Polynomial.C_mul, map_mul, map_mul, MvPolynomial.rename_X, ih,
        MvPolynomial.optionEquivLeft_symm_C_X]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, hC,
      MvPolynomial.optionEquivLeft_symm_X]
    rfl

private theorem exists_real_box_eval_ne_zero_fin :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℂ), p ≠ 0 →
      ∀ (x₀ : Fin n → ℝ) {δ : ℝ}, 0 < δ →
        ∃ t : Fin n → ℝ, (∀ i, |t i - x₀ i| < δ) ∧
          MvPolynomial.eval (fun i ↦ (t i : ℂ)) p ≠ 0
  | 0, p, hp, x₀, δ, hδ => by
    have hdeg : p.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree_eq_zero_iff]; exact fun _ _ x ↦ Fin.elim0 x
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg
    have hc : p.coeff 0 ≠ 0 := fun hc0 ↦ hp (by rw [hdeg, hc0, map_zero])
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by rw [hdeg, MvPolynomial.eval_C]; exact hc⟩
  | n + 1, p, hp, x₀, δ, hδ => by
    let q : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n p
    have hq : q ≠ 0 := fun hq0 ↦
      hp ((MvPolynomial.finSuccEquiv ℂ n).injective (by simpa [q] using hq0))
    obtain ⟨t', ht'box, ht'ne⟩ := exists_real_box_eval_ne_zero_fin n q.leadingCoeff
      (leadingCoeff_ne_zero.mpr hq) (fun i ↦ x₀ i.succ) hδ
    let u : ℂ[X] := q.map (MvPolynomial.eval (fun i ↦ (t' i : ℂ)))
    have hu : u ≠ 0 := fun hu0 ↦ by
      have hcoeff : u.coeff q.natDegree = 0 := by simp [hu0]
      rw [Polynomial.coeff_map] at hcoeff; exact ht'ne hcoeff
    classical
    let S : Finset ℝ :=
      u.roots.toFinset.preimage Complex.ofReal fun _ _ _ _ h ↦ Complex.ofReal_injective h
    obtain ⟨r, hrIoo, hrS⟩ :=
      ((Set.Ioo_infinite (by linarith : x₀ 0 - δ < x₀ 0 + δ)).sdiff S.finite_toSet).nonempty
    refine ⟨Fin.cons r t', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j ↦ by simpa only [Fin.cons_succ] using ht'box j) i
      simp only [Fin.cons_zero]
      exact abs_sub_lt_iff.mpr ⟨by linarith [hrIoo.2], by linarith [hrIoo.1]⟩
    · have hcons : (fun i : Fin (n + 1) ↦ ((Fin.cons r t' : Fin (n + 1) → ℝ) i : ℂ)) =
          Fin.cons (r : ℂ) (fun i : Fin n ↦ (t' i : ℂ)) := by
        ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [hcons, MvPolynomial.eval_eq_eval_mv_eval']; intro hev
      exact hrS (Finset.mem_coe.mpr (Finset.mem_preimage.mpr
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hu).mpr hev))))

private theorem exists_real_box_eval_ne_zero {M : Type*} [Finite M]
    (p : MvPolynomial M ℂ) (hp : p ≠ 0) (x₀ : M → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : M → ℝ, (∀ i, |t i - x₀ i| < δ) ∧ MvPolynomial.eval (fun i ↦ (t i : ℂ)) p ≠ 0 := by
  have := Fintype.ofFinite M
  let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  have hp' : MvPolynomial.rename e p ≠ 0 :=
    fun h0 ↦ hp ((MvPolynomial.renameEquiv ℂ e).injective (by simpa using h0))
  obtain ⟨s, hsbox, hsne⟩ :=
    exists_real_box_eval_ne_zero_fin (Fintype.card M) (MvPolynomial.rename e p) hp'
      (x₀ ∘ e.symm) hδ
  refine ⟨s ∘ e, fun i ↦ by simpa using hsbox (e i), ?_⟩
  simpa [MvPolynomial.eval_rename, Function.comp_def] using hsne

/-! ## Even Symmetric Factor from Vanishing Resultant -/

private theorem exists_monic_even_dvd_of_resultant_eq_zero {M : Type*}
    {Q : (MvPolynomial M ℂ)[X]} (hQ_monic : Q.Monic) (hQ0 : Q.coeff 0 ≠ 0)
    (hres : Q.resultant (Q.comp (-X)) = 0) :
    ∃ E : (MvPolynomial M ℂ)[X],
      E.Monic ∧ 2 ≤ E.natDegree ∧ Even E.natDegree ∧ E.comp (-X) = E ∧ E ∣ Q := by
  classical
  let R := MvPolynomial M ℂ
  let K := FractionRing R
  let al : R →+* K := algebraMap R K
  have hal : Function.Injective al := IsFractionRing.injective R K
  have h2K : (2 : K) ≠ 0 := by
    intro h0
    rw [← map_ofNat al 2, ← map_zero al] at h0
    have h2R := hal h0
    rw [← map_ofNat (MvPolynomial.C : ℂ →+* R) 2, ← map_zero (MvPolynomial.C : ℂ →+* R)] at h2R
    exact absurd (MvPolynomial.C_injective M ℂ h2R) (by norm_num)
  let QK : K[X] := Q.map al
  let QK_neg : K[X] := (Q.comp (-X)).map al
  have hQK_neg_eq : QK_neg = QK.comp (-X) := by simp [QK_neg, QK, Polynomial.map_comp]
  have hresK : QK.resultant QK_neg = 0 := by
    rw [Polynomial.resultant_map_of_natDegree_eq al (hQ_monic.natDegree_map al)
      (Polynomial.natDegree_map_eq_of_injective hal (Q.comp (-X))), hres, map_zero]
  have hnotcop : ¬ IsCoprime QK QK_neg :=
    ((Polynomial.resultant_eq_zero_iff (f := QK) (g := QK_neg)).mp hresK).2
  let g : K[X] := EuclideanDomain.gcd QK QK_neg
  have hg_not_unit : ¬ IsUnit g := by
    rintro ⟨u, hu⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab QK QK_neg
    rw [show EuclideanDomain.gcd QK QK_neg = g from rfl, ← hu] at hbez
    apply hnotcop ⟨(u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdA QK QK_neg,
      (u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdB QK QK_neg, ?_⟩
    rw [← Units.inv_mul u, hbez]; ring
  obtain ⟨f, hf_monic, hf_irr, hfg⟩ := Polynomial.exists_monic_irreducible_factor g hg_not_unit
  have hf_dvd_QK : f ∣ QK := hfg.trans (EuclideanDomain.gcd_dvd_left QK QK_neg)
  have hf_dvd_QK_neg : f ∣ QK_neg := hfg.trans (EuclideanDomain.gcd_dvd_right QK QK_neg)
  have hf_pos : 1 ≤ f.natDegree := by
    by_contra h0; have hdeg0 : f.natDegree = 0 := by omega
    have hf1 : f = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, ← hdeg0, ← Polynomial.leadingCoeff,
        hf_monic.leadingCoeff, C_1]
    exact not_irreducible_one (hf1 ▸ hf_irr)
  have hf_eval0 : f.eval 0 ≠ 0 := by
    intro h0; rw [Polynomial.eval, Polynomial.eval₂_at_zero, RingHom.id_apply] at h0
    have hXQ : X ∣ QK := (Polynomial.X_dvd_iff.mpr h0).trans hf_dvd_QK
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_map] at hXQ
    exact hQ0 (hal (by simpa using hXQ))
  have hf_comp_deg : (f.comp (-X)).natDegree = f.natDegree := natDegree_comp_neg_X_of_monic hf_monic
  let fneg : K[X] := C ((-1 : K) ^ f.natDegree) * f.comp (-X)
  have hfneg_deg : fneg.natDegree = f.natDegree := by
    rw [Polynomial.natDegree_C_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), hf_comp_deg]
  have hfneg_monic : fneg.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hfneg_deg, Polynomial.coeff_C_mul,
      Polynomial.comp_neg_X_coeff, hf_monic.coeff_natDegree, mul_one, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow]
  have hfneg_dvd_QK : fneg ∣ QK := by
    rcases hf_dvd_QK_neg with ⟨h, hh⟩; rw [hQK_neg_eq] at hh
    refine ⟨C ((-1 : K) ^ f.natDegree) * h.comp (-X), ?_⟩
    have hcomp : QK = f.comp (-X) * h.comp (-X) := by
      rw [← Polynomial.mul_comp, ← hh, Polynomial.comp_neg_X_comp_neg_X]
    have hsq : C ((-1 : K) ^ f.natDegree) * C ((-1 : K) ^ f.natDegree) = 1 := by
      rw [← C_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, C_1]
    calc QK = 1 * (f.comp (-X) * h.comp (-X)) := by rw [one_mul, ← hcomp]
      _ = _ := by rw [← hsq]; dsimp [fneg]; ring
  have hfneg_irr : Irreducible fneg := by
    have hcomp_irr : Irreducible (f.comp (-X)) := by
      refine ⟨fun hu ↦ hf_irr.not_isUnit ?_, fun a b hab ↦ ?_⟩
      · simpa [Polynomial.comp_neg_X_comp_neg_X] using
          hu.map (Polynomial.compNegXAlgEquiv (R := K)).toRingHom
      · have h := congr_arg (Polynomial.compNegXAlgEquiv (R := K)) hab
        simp only [Polynomial.compNegXAlgEquiv_apply, Polynomial.comp_neg_X_comp_neg_X,
          Polynomial.mul_comp] at h
        rcases hf_irr.isUnit_or_isUnit h with ha | hb
        · left; simpa [Polynomial.comp_neg_X_comp_neg_X] using
            ha.map (Polynomial.compNegXAlgEquiv (R := K)).toRingHom
        · right; simpa [Polynomial.comp_neg_X_comp_neg_X] using
            hb.map (Polynomial.compNegXAlgEquiv (R := K)).toRingHom
    have hu : IsUnit (C ((-1 : K) ^ f.natDegree)) := isUnit_C.mpr (isUnit_neg_one.pow _)
    exact (associated_unit_mul_left (f.comp (-X)) _ hu).symm.irreducible hcomp_irr
  have hEK : ∃ EK : K[X],
      EK.Monic ∧ 2 ≤ EK.natDegree ∧ Even EK.natDegree ∧ EK.comp (-X) = EK ∧ EK ∣ QK := by
    by_cases heq : f = fneg
    · have hparity : Even f.natDegree := by
        by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
        have hfneg_eq : f.comp (-X) = -f := by
          have h1 := congr_arg (C ((-1 : K) ^ f.natDegree) * ·) heq
          simp only [fneg, hodd.neg_one_pow, map_neg, map_one, neg_one_mul, neg_neg] at h1
          exact h1.symm
        have hev0 : f.eval 0 = -f.eval 0 := by
          calc f.eval 0 = (f.comp (-X)).eval 0 := by simp [Polynomial.eval_comp]
            _ = -f.eval 0 := by rw [hfneg_eq]; simp
        have h2f : (2 : K) * f.eval 0 = 0 := by linear_combination hev0
        exact hf_eval0 ((mul_eq_zero.mp h2f).resolve_left h2K)
      refine ⟨f, hf_monic, by rcases hparity with ⟨d, hd⟩; omega, hparity, ?_, hf_dvd_QK⟩
      exact (by simpa [fneg, hparity.neg_one_pow] using heq : f = f.comp (-X)).symm
    · have hnot_assoc : ¬ Associated fneg f :=
        fun hass ↦ heq (Polynomial.eq_of_monic_of_associated hfneg_monic hf_monic hass).symm
      have hfneg_prime : Prime fneg := UniqueFactorizationMonoid.irreducible_iff_prime.mp hfneg_irr
      have hprod_dvd : f * fneg ∣ QK := by
        rcases hf_dvd_QK with ⟨h, hh⟩
        rcases hfneg_prime.dvd_or_dvd (hh ▸ hfneg_dvd_QK) with hd | hd
        · exfalso; rcases hd with ⟨c, hc⟩
          rcases hf_irr.isUnit_or_isUnit hc with hu | hu
          · exact hfneg_irr.not_isUnit hu
          · exact hnot_assoc ⟨hu.unit, hc.symm⟩
        · rw [hh]; exact mul_dvd_mul_left f hd
      refine ⟨f * fneg, hf_monic.mul hfneg_monic, ?_, ?_, ?_, hprod_dvd⟩
      · rw [hf_monic.natDegree_mul hfneg_monic, hfneg_deg]; omega
      · rw [hf_monic.natDegree_mul hfneg_monic, hfneg_deg, ← two_mul]; exact even_two_mul _
      · have hfcomp : fneg.comp (-X) = C ((-1 : K) ^ f.natDegree) * f := by
          simp only [fneg, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_neg_X_comp_neg_X]
        rw [Polynomial.mul_comp, hfcomp]; dsimp [fneg]; ring
  obtain ⟨EK, hEK_monic, hEK_deg, hEK_even, hEK_sym, hEK_dvd⟩ := hEK
  obtain ⟨E, hE_map⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hQ_monic hEK_dvd
  rw [hEK_monic.leadingCoeff, map_one, mul_one] at hE_map
  have hE_monic : E.Monic := by
    rw [Polynomial.Monic]; apply hal
    rw [map_one, ← Polynomial.leadingCoeff_map_of_injective hal, hE_map, hEK_monic.leadingCoeff]
  have hE_deg : E.natDegree = EK.natDegree := by
    rw [← hE_map, Polynomial.natDegree_map_eq_of_injective hal]
  have hE_sym : E.comp (-X) = E := Polynomial.map_injective al hal
    (by rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, hE_map, hEK_sym])
  exact ⟨E, hE_monic, hE_deg ▸ hEK_deg, hE_deg ▸ hEK_even, hE_sym,
    Polynomial.Monic.dvd_of_fraction_map_dvd_fraction_map hQ_monic hE_monic (hE_map ▸ hEK_dvd)⟩

/-! ## Homogeneity Contradiction in the Vanishing Resultant Case -/

private theorem resultant_Q_comp_neg_X_ne_zero {M : Type*} [Fintype M] [DecidableEq M]
    (G : Matrix M M ℝ) (htr : G.adjugate.trace ≠ 0)
    (hdiag : (Finset.univ.filter fun i : M ↦ G i i = 0).card ≤ 1) :
    let cHom : ℝ →+* MvPolynomial M ℂ := MvPolynomial.C.comp (algebraMap ℝ ℂ)
    let A_poly : Matrix M M (MvPolynomial M ℂ) := G.map cHom * Matrix.diagonal MvPolynomial.X
    let χ : (MvPolynomial M ℂ)[X] := A_poly.charpoly
    ∀ Q : (MvPolynomial M ℂ)[X], χ = X * Q → Q.resultant (Q.comp (-X)) ≠ 0 := by
  intro cHom A_poly χ Q hχ_eq hres0
  have hQ_monic : Q.Monic :=
    Polynomial.monic_X.of_mul_monic_left (hχ_eq ▸ Matrix.charpoly_monic A_poly)
  have hQ0 : Q.coeff 0 ≠ 0 := by
    rw [show Q.coeff 0 = χ.coeff 1 by rw [hχ_eq, Polynomial.coeff_X_mul], charpoly_coeff_one A_poly]
    intro h0
    let ev1 : MvPolynomial M ℂ →+* ℂ := MvPolynomial.eval (fun _ : M ↦ (1 : ℂ))
    have hmapA : A_poly.map ev1 = G.map (algebraMap ℝ ℂ) := by
      ext i j; simp [A_poly, Matrix.mul_diagonal, ev1, cHom, Complex.coe_algebraMap]
    have hev1 : ev1 ((-1 : MvPolynomial M ℂ) ^ (Fintype.card M - 1) *
        A_poly.adjugate.trace) = 0 := by rw [h0, map_zero]
    rw [map_mul, map_pow, map_neg, map_one, ← trace_adjugate_map ev1 A_poly, hmapA,
      trace_adjugate_map (algebraMap ℝ ℂ) G, Complex.coe_algebraMap] at hev1
    have hpow : (-1 : ℂ) ^ (Fintype.card M - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact htr (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hev1).resolve_left hpow))
  obtain ⟨E, hE_monic, hE_deg2, hE_even, hE_sym, F, hQ_eq⟩ :=
    exists_monic_even_dvd_of_resultant_eq_zero hQ_monic hQ0 hres0
  have hF_monic : F.Monic := hE_monic.of_mul_monic_left (hQ_eq ▸ hQ_monic)
  have hχ_fac : χ = X * E * F := by rw [hχ_eq, hQ_eq, mul_assoc]
  let eOpt := MvPolynomial.optionEquivLeft ℂ M
  let χ_mv := eOpt.symm χ; let E_mv := eOpt.symm E; let F_mv := eOpt.symm F
  have hχ_mv_eq : χ_mv = MvPolynomial.X none * E_mv * F_mv := by
    rw [show χ_mv = eOpt.symm χ from rfl, hχ_fac, map_mul, map_mul,
      MvPolynomial.optionEquivLeft_symm_X]
  let ι := (MvPolynomial.rename (σ := M) (R := ℂ) Option.some).toRingHom
  let M_mv := Matrix.scalar M (MvPolynomial.X none) - A_poly.map ι
  have hχ_mv_det : χ_mv = M_mv.det := by
    change eOpt.symm A_poly.charpoly = _
    rw [optionEquivLeft_symm_eq_eval_map, ← Matrix.charpoly_map A_poly ι, Matrix.eval_charpoly]
  have hAij : ∀ i j : M, A_poly i j = MvPolynomial.C (G i j : ℂ) * MvPolynomial.X j :=
    fun i j ↦ by simp [A_poly, Matrix.mul_diagonal, cHom, Complex.coe_algebraMap]
  have hM_mv_entry : ∀ i j : M,
      M_mv i j = (if i = j then MvPolynomial.X none else 0) -
        MvPolynomial.C (G i j : ℂ) * MvPolynomial.X (some j) := fun i j ↦ by
    simp [M_mv, Matrix.scalar_apply, Matrix.diagonal_apply, hAij i j, ι]
  have hχ_hom : χ_mv.IsHomogeneous (Fintype.card M) := by
    rw [hχ_mv_det, Matrix.det_apply]
    apply MvPolynomial.IsHomogeneous.sum; intro σ _
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    apply MvPolynomial.IsHomogeneous.C_mul
    rw [show Fintype.card M = ∑ _i : M, 1 by simp]
    apply MvPolynomial.IsHomogeneous.prod; intro i _
    rw [hM_mv_entry]
    apply MvPolynomial.IsHomogeneous.sub
    · split_ifs
      · exact MvPolynomial.isHomogeneous_X ℂ none
      · exact MvPolynomial.isHomogeneous_zero _ _ 1
    · exact (MvPolynomial.isHomogeneous_X ℂ (some i)).C_mul _
  have hχ_mv_ne : χ_mv ≠ 0 := fun h0 ↦
    (Matrix.charpoly_monic A_poly).ne_zero (eOpt.symm.injective (by simpa [χ_mv] using h0))
  have hF_hom : F_mv.IsHomogeneous F_mv.totalDegree := by
    rw [hχ_mv_eq] at hχ_hom hχ_mv_ne
    exact MvPolynomial.IsHomogeneous.of_mul_right hχ_hom (left_ne_zero_of_mul hχ_mv_ne)
  let s₀ : Option M →₀ ℕ := Finsupp.single none F.natDegree
  have hF_coeff_s0 : F_mv.coeff s₀ = 1 := by
    have hs0 : s₀ = (0 : M →₀ ℕ).optionElim F.natDegree := by ext ⟨m⟩ <;> simp [s₀]
    rw [hs0, ← MvPolynomial.optionEquivLeft_coeff_coeff]
    change ((eOpt F_mv).coeff F.natDegree).coeff 0 = 1
    rw [eOpt.apply_symm_apply, hF_monic.coeff_natDegree]; simp
  have hF_tdeg : F_mv.totalDegree = F.natDegree := by
    have hdeg := hF_hom.degree_eq_sum_deg_support
      (MvPolynomial.mem_support_iff.mpr (by rw [hF_coeff_s0]; exact one_ne_zero))
    rw [hF_hom.totalDegree (fun h0 ↦ by simp [h0] at hF_coeff_s0)]
    have hsum : ∑ i ∈ s₀.support, s₀ i = F.natDegree := by
      by_cases hn : F.natDegree = 0 <;> simp [s₀, Finsupp.support_single, hn]
    omega
  have hχ_degOf : ∀ m : M, χ_mv.degreeOf (some m) ≤ 1 := by
    intro m; rw [hχ_mv_det, Matrix.det_apply]
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
      ((MvPolynomial.degreeOf_prod_le _ _ _).trans ?_)
    have hterm : ∀ i : M, (M_mv (σ i) i).degreeOf (some m) ≤ if i = m then 1 else 0 := by
      intro i; rw [hM_mv_entry, sub_eq_add_neg]
      refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
      · by_cases hij : σ i = i <;> simp [hij, MvPolynomial.degreeOf_X_of_ne]
      · rw [MvPolynomial.degreeOf_neg]
        refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
        by_cases him : i = m
        · subst him; simp [MvPolynomial.degreeOf_X_self]
        · rw [MvPolynomial.degreeOf_X_of_ne (by simp [Ne.symm him]),
            ite_eq_right_iff.mpr (fun h ↦ absurd h him)]
    calc ∑ i : M, (M_mv (σ i) i).degreeOf (some m) ≤ ∑ i : M, (if i = m then 1 else 0) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 1 := by simp
  have hEF_degOf : ∀ m : M, E_mv.degreeOf (some m) + F_mv.degreeOf (some m) ≤ 1 := fun m ↦ by
    have hE0 : E_mv ≠ 0 := (map_ne_zero_iff eOpt.symm eOpt.symm.injective).mpr hE_monic.ne_zero
    have hF0 : F_mv ≠ 0 := (map_ne_zero_iff eOpt.symm eOpt.symm.injective).mpr hF_monic.ne_zero
    have hX0 : (MvPolynomial.X none : MvPolynomial (Option M) ℂ) ≠ 0 := MvPolynomial.X_ne_zero _
    have hdeg := hχ_degOf m
    rw [hχ_mv_eq, MvPolynomial.degreeOf_mul_eq (mul_ne_zero hX0 hE0) hF0,
      MvPolynomial.degreeOf_mul_eq hX0 hE0, MvPolynomial.degreeOf_X_of_ne (by simp),
      zero_add] at hdeg
    exact hdeg
  let I : Finset M := Finset.univ.filter fun m ↦ E_mv.degreeOf (some m) ≠ 0
  let killJ : MvPolynomial M ℂ →ₐ[ℂ] MvPolynomial M ℂ :=
    MvPolynomial.aeval fun m ↦ if m ∈ I then MvPolynomial.X m else 0
  have hE_killJ : E.map killJ.toRingHom = E := by
    suffices hcoeff : ∀ k : ℕ, killJ (E.coeff k) = E.coeff k by
      ext k; rw [Polynomial.coeff_map]
      exact congr_arg (fun p : MvPolynomial M ℂ ↦ p.coeff _) (hcoeff k)
    intro k; let p := E.coeff k; change killJ p = p
    conv_lhs => rw [p.as_sum, map_sum]
    conv_rhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, map_finsuppProd]
    congr 1; refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hmI : m ∈ I := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ m, fun hE0 ↦ ?_⟩
      have hd_supp : d.optionElim k ∈ E_mv.support := by
        rw [MvPolynomial.mem_support_iff, ← MvPolynomial.optionEquivLeft_coeff_coeff]
        change ((eOpt E_mv).coeff k).coeff d ≠ 0
        rw [eOpt.apply_symm_apply]; exact MvPolynomial.mem_support_iff.mp hd
      have hle := MvPolynomial.monomial_le_degreeOf (some m) hd_supp
      rw [hE0] at hle
      exact (Finsupp.mem_support_iff.mp hm) (by simpa using Nat.le_zero.mp hle)
    dsimp only; rw [map_pow, MvPolynomial.aeval_X, ite_eq_left_iff.mpr fun h ↦ absurd hmI h]
  have hF_killJ : F.map killJ.toRingHom = X ^ F.natDegree := by
    let killJ_mv : MvPolynomial (Option M) ℂ →ₐ[ℂ] MvPolynomial (Option M) ℂ :=
      MvPolynomial.aeval fun v ↦ match v with
        | none => MvPolynomial.X none
        | some m => if m ∈ I then MvPolynomial.X (some m) else 0
    have hcomm : ∀ p : MvPolynomial (Option M) ℂ,
        eOpt (killJ_mv p) = (eOpt p).map killJ.toRingHom := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hC : ∀ {σ} (ψ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ),
            ψ (MvPolynomial.C c) = MvPolynomial.C c := fun ψ ↦ by
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
        rw [hC killJ_mv, MvPolynomial.optionEquivLeft_C, Polynomial.map_C]
        change _ = Polynomial.C (killJ (MvPolynomial.C c)); rw [hC killJ]
      | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
      | mul_X p v ih =>
        rw [map_mul killJ_mv, map_mul eOpt, map_mul eOpt, Polynomial.map_mul, ih]
        congr 1; rcases v with _ | m
        · rw [MvPolynomial.aeval_X, MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X]
        · rw [MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C, MvPolynomial.aeval_X]; dsimp
          by_cases hm : m ∈ I
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, MvPolynomial.optionEquivLeft_X_some,
              MvPolynomial.aeval_X, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, map_zero,
              MvPolynomial.aeval_X, ite_eq_right_iff.mpr fun h ↦ absurd h hm, Polynomial.C_0]
    have hF_mv_killJ : killJ_mv F_mv = MvPolynomial.X none ^ F.natDegree := by
      conv_lhs => rw [F_mv.as_sum, map_sum]
      have hs0_mem : s₀ ∈ F_mv.support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hF_coeff_s0]; exact one_ne_zero)
      rw [Finset.sum_eq_single s₀]
      · rw [hF_coeff_s0, show MvPolynomial.monomial s₀ (1 : ℂ) = MvPolynomial.X none ^ F.natDegree
          by simp [s₀, MvPolynomial.X_pow_eq_monomial], map_pow]
        simp [killJ_mv]
      · intro s hs hne; rw [MvPolynomial.monomial_eq, map_mul]
        suffices hprod : killJ_mv (s.prod fun a b ↦ MvPolynomial.X a ^ b) = 0 by
          rw [hprod, mul_zero]
        have hsome : ∃ m : M, s (some m) ≠ 0 := by
          by_contra hnone; push Not at hnone; apply hne
          have hsum_deg : ∑ v ∈ s.support, s v = F.natDegree := by
            rw [← hF_tdeg, hF_hom.degree_eq_sum_deg_support hs]
          have hsum : ∑ v ∈ s.support, s v = s none := Finset.sum_eq_single none
            (fun v _ hv ↦ match v with | none => absurd rfl hv | some m => hnone m)
            (fun h0 ↦ Finsupp.notMem_support_iff.mp h0)
          ext x; rcases x with _ | m
          · simp [s₀, ← hsum, hsum_deg]
          · simp [s₀, hnone m]
        obtain ⟨m, hm⟩ := hsome
        have hm_notI : m ∉ I := fun hmI ↦ by
          have hEpos : 0 < E_mv.degreeOf (some m) := Nat.pos_of_ne_zero (Finset.mem_filter.mp hmI).2
          have hF0 : F_mv.degreeOf (some m) = 0 := by have := hEF_degOf m; omega
          have hle := MvPolynomial.monomial_le_degreeOf (some m) hs; omega
        rw [map_finsuppProd, Finsupp.prod]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hm) ?_
        rw [map_pow, show killJ_mv (MvPolynomial.X (some m)) = 0 by
          rw [MvPolynomial.aeval_X]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hm_notI,
          zero_pow hm]
      · intro hnot; exact absurd hs0_mem hnot
    have h1 := hcomm F_mv
    rw [hF_mv_killJ, eOpt.apply_symm_apply, map_pow] at h1
    rw [← h1, MvPolynomial.optionEquivLeft_X_none]
  let eI : {m : M // m ∈ I} ⊕ {m : M // m ∉ I} ≃ M := Equiv.sumCompl (· ∈ I)
  let B₁₁ : Matrix {m : M // m ∈ I} {m : M // m ∈ I} (MvPolynomial M ℂ) :=
    fun i j ↦ (A_poly.map killJ.toRingHom) i.1 j.1
  let B₂₁ : Matrix {m : M // m ∉ I} {m : M // m ∈ I} (MvPolynomial M ℂ) :=
    fun i j ↦ (A_poly.map killJ.toRingHom) i.1 j.1
  have hkill_notI : ∀ m : M, m ∉ I → killJ (MvPolynomial.X m) = 0 := fun m hm ↦ by
    rw [MvPolynomial.aeval_X]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hm
  have hB : Matrix.reindex eI.symm eI.symm (A_poly.map killJ.toRingHom) =
      Matrix.fromBlocks B₁₁ 0 B₂₁ 0 := by
    ext i j; rcases i with i | i <;> rcases j with j | j
    · rfl
    · simp [eI, A_poly, Matrix.mul_diagonal, hkill_notI j.1 j.2]
    · rfl
    · simp [eI, A_poly, Matrix.mul_diagonal, hkill_notI j.1 j.2]
  have hχ_killJ : χ.map killJ.toRingHom = B₁₁.charpoly * X ^ Fintype.card {m : M // m ∉ I} := by
    rw [show χ = A_poly.charpoly from rfl, ← Matrix.charpoly_map A_poly killJ.toRingHom,
      ← Matrix.charpoly_reindex eI.symm, hB, Matrix.charpoly_fromBlocks_zero₁₂,
      Matrix.charpoly_zero]
  have hdeg_sum : Fintype.card M = 1 + E.natDegree + F.natDegree := by
    have h1 : χ.natDegree = Fintype.card M := Matrix.charpoly_natDegree_eq_dim A_poly
    have h2 : χ.natDegree = 1 + E.natDegree + F.natDegree := by
      rw [hχ_fac, (Polynomial.monic_X.mul hE_monic).natDegree_mul hF_monic,
        Polynomial.monic_X.natDegree_mul hE_monic, Polynomial.natDegree_X, add_assoc]
    omega
  have hχ_rhs : χ.map killJ.toRingHom = X ^ (Fintype.card M - E.natDegree) * E := by
    have hpow : 1 + F.natDegree = Fintype.card M - E.natDegree := by omega
    rw [hχ_fac, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X, hE_killJ, hF_killJ,
      ← hpow, pow_add, pow_one]
    ring
  let cI := Fintype.card {m : M // m ∈ I}
  let cJ := Fintype.card {m : M // m ∉ I}
  have hcIJ : cI + cJ = Fintype.card M := by
    simpa [cI, cJ, Fintype.card_sum] using Fintype.card_congr eI
  have heq : B₁₁.charpoly * X ^ cJ = X ^ (Fintype.card M - E.natDegree) * E := by
    rw [← hχ_killJ, hχ_rhs]
  have hcJ_le : cJ ≤ Fintype.card M - E.natDegree := by
    by_contra hlt; rw [not_le] at hlt
    have h2 := heq
    rw [show cJ = (Fintype.card M - E.natDegree) + (cJ - (Fintype.card M - E.natDegree)) by omega,
      pow_add, ← mul_assoc, mul_comm B₁₁.charpoly, mul_assoc] at h2
    have hdvd : (X : (MvPolynomial M ℂ)[X]) ∣ E := by
      rw [← mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) h2]
      exact dvd_mul_of_dvd_right (dvd_pow_self X (by omega)) _
    exact hQ0 (by rw [hQ_eq, Polynomial.mul_coeff_zero, Polynomial.X_dvd_iff.mp hdvd, zero_mul])
  have hB11_eq : B₁₁.charpoly = X ^ (cI - E.natDegree) * E := by
    have h2 := heq
    rw [show Fintype.card M - E.natDegree = cJ + (cI - E.natDegree) by omega,
      pow_add, mul_assoc, mul_comm B₁₁.charpoly] at h2
    exact mul_left_cancel₀ (pow_ne_zero cJ Polynomial.X_ne_zero) h2
  have hcI_ge : 2 ≤ cI := by omega
  have : Nonempty {m : M // m ∈ I} := Fintype.card_pos_iff.mp (by omega)
  have hcoeff_lhs : B₁₁.charpoly.coeff (cI - 1) =
      - ∑ i : {m : M // m ∈ I}, MvPolynomial.C (G i.1 i.1 : ℂ) * MvPolynomial.X i.1 := by
    have htrB := Matrix.trace_eq_neg_charpoly_coeff B₁₁
    change B₁₁.trace = - B₁₁.charpoly.coeff (cI - 1) at htrB
    rw [show B₁₁.charpoly.coeff (cI - 1) = - B₁₁.trace by rw [htrB, neg_neg], Matrix.trace]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : killJ (MvPolynomial.X i.1) = MvPolynomial.X i.1 := by
      rw [MvPolynomial.aeval_X]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd i.2 hnot
    have hC : killJ (MvPolynomial.C (G i.1 i.1 : ℂ)) = MvPolynomial.C (G i.1 i.1 : ℂ) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    change killJ (A_poly i.1 i.1) = _; rw [hAij i.1 i.1, map_mul, hC, hi]
  have hcoeff_rhs : (X ^ (cI - E.natDegree) * E).coeff (cI - 1) = E.coeff (E.natDegree - 1) := by
    rw [show cI - 1 = (cI - E.natDegree) + (E.natDegree - 1) by omega, Polynomial.coeff_X_pow_mul']
    simp
  have hE_odd_coeff : E.coeff (E.natDegree - 1) = 0 := by
    have hodd : Odd (E.natDegree - 1) := by rcases hE_even with ⟨d, hd⟩; exact ⟨d - 1, by omega⟩
    have hc : (E.comp (-X)).coeff (E.natDegree - 1) = E.coeff (E.natDegree - 1) := by rw [hE_sym]
    rw [Polynomial.comp_neg_X_coeff, hodd.neg_one_pow, neg_one_mul] at hc
    have h2R : (2 : MvPolynomial M ℂ) ≠ 0 := by intro h0; simp at h0
    have h2c : (2 : MvPolynomial M ℂ) * E.coeff (E.natDegree - 1) = 0 := by
      rw [two_mul]; nth_rw 1 [← hc]; exact neg_add_cancel _
    exact (mul_eq_zero.mp h2c).resolve_left h2R
  have hsum_zero : ∑ i : {m : M // m ∈ I},
      MvPolynomial.C (G i.1 i.1 : ℂ) * MvPolynomial.X i.1 = 0 := by
    have hcongr := congr_arg (fun p : (MvPolynomial M ℂ)[X] ↦ p.coeff (cI - 1)) hB11_eq
    rw [hcoeff_lhs, hcoeff_rhs, hE_odd_coeff] at hcongr; exact neg_eq_zero.mp hcongr
  have hI_sub : I ⊆ Finset.univ.filter fun m : M ↦ G m m = 0 := by
    intro m hm; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ m, ?_⟩
    have hcoeff := congr_arg (fun p : MvPolynomial M ℂ ↦ p.coeff (Finsupp.single m 1)) hsum_zero
    simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    have hval : (∑ i : {x : M // x ∈ I},
        (MvPolynomial.C (G i.1 i.1 : ℂ) * MvPolynomial.X i.1).coeff (Finsupp.single m 1)) =
        (G m m : ℂ) := by
      rw [Finset.sum_eq_single ⟨m, hm⟩]
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]; simp
      · intro i _ hne; rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        split_ifs with heq
        · exact absurd (Subtype.ext (Finsupp.single_left_injective one_ne_zero heq)) hne
        · ring
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hval] at hcoeff; exact Complex.ofReal_eq_zero.mp hcoeff
  have hcard_le := Finset.card_le_card hI_sub
  have hcI_eq : cI = I.card := Fintype.card_coe I
  omega

/-! ## Main Perturbation Theorem -/

/-- If a real square matrix `G` has a simple zero eigenvalue (`G.det = 0` and
`G.adjugate.trace ≠ 0`) and at most one vanishing diagonal entry, then arbitrarily close to `1`
there exists a positive vector `t : M → ℝ` such that `G * Matrix.diagonal t` preserves the
simple zero eigenvalue and has no nonzero purely imaginary eigenvalues. -/
theorem exists_diagonal_mul_hyperbolic_of_simple_zero {M : Type*} [Fintype M] [DecidableEq M]
    (G : Matrix M M ℝ) (hdet : G.det = 0) (htr : G.adjugate.trace ≠ 0)
    (hdiag : (Finset.univ.filter fun i : M ↦ G i i = 0).card ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : M → ℝ, (∀ i, 0 < t i) ∧ (∀ i, |t i - 1| < ε) ∧
      (G * Matrix.diagonal t).det = 0 ∧ (G * Matrix.diagonal t).adjugate.trace ≠ 0 ∧
      ∀ z : ℂ, Polynomial.aeval z (G * Matrix.diagonal t).charpoly = 0 → z ≠ 0 → z.re ≠ 0 := by
  let cHom : ℝ →+* MvPolynomial M ℂ := MvPolynomial.C.comp (algebraMap ℝ ℂ)
  let A_poly : Matrix M M (MvPolynomial M ℂ) := G.map cHom * Matrix.diagonal MvPolynomial.X
  let χ : (MvPolynomial M ℂ)[X] := A_poly.charpoly
  have hAdet : A_poly.det = 0 := by
    have hGdet : (G.map cHom).det = cHom G.det := (RingHom.map_det cHom G).symm
    change (G.map cHom * Matrix.diagonal MvPolynomial.X).det = 0
    rw [Matrix.det_mul, hGdet, hdet, map_zero, zero_mul]
  obtain ⟨Q, hχ_eq⟩ := charpoly_X_dvd_of_det_eq_zero hAdet
  have hQ_monic : Q.Monic :=
    Polynomial.monic_X.of_mul_monic_left (hχ_eq ▸ Matrix.charpoly_monic A_poly)
  have hres_ne : Q.resultant (Q.comp (-X)) ≠ 0 :=
    resultant_Q_comp_neg_X_ne_zero G htr hdiag Q hχ_eq
  let P_tr : MvPolynomial M ℂ := A_poly.adjugate.trace
  let f : (M → ℝ) → ℂ := fun t ↦ MvPolynomial.eval (fun i ↦ (t i : ℂ)) P_tr
  have hf_cont : Continuous f :=
    (MvPolynomial.continuous_eval P_tr).comp
      (continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i))
  have hf1 : f (1 : M → ℝ) = (G.adjugate.trace : ℂ) := by
    have hmap1 : A_poly.map (MvPolynomial.eval (fun _ : M ↦ (1 : ℂ))) = G.map (algebraMap ℝ ℂ) := by
      ext i j; simp [A_poly, Matrix.mul_diagonal, cHom, Complex.coe_algebraMap]
    dsimp only [f, P_tr]; simp only [Pi.one_apply, Complex.ofReal_one]
    rw [← trace_adjugate_map (MvPolynomial.eval (fun _ : M ↦ (1 : ℂ))) A_poly, hmap1,
      trace_adjugate_map (algebraMap ℝ ℂ) G, Complex.coe_algebraMap]
  have hf1_ne : f (1 : M → ℝ) ≠ 0 := by rw [hf1]; exact Complex.ofReal_ne_zero.mpr htr
  obtain ⟨δ, hδ_pos, hδ_ne⟩ :=
    Metric.eventually_nhds_iff.mp (hf_cont.continuousAt.eventually_ne hf1_ne)
  let δ₁ : ℝ := min ε (min (1 / 2) δ)
  have hδ₁_pos : 0 < δ₁ := lt_min hε (lt_min (by norm_num) hδ_pos)
  obtain ⟨t, ht_box, ht_res⟩ :=
    exists_real_box_eval_ne_zero (Q.resultant (Q.comp (-X))) hres_ne (fun _ ↦ 1) hδ₁_pos
  have ht_pos : ∀ i, 0 < t i := fun i ↦ by
    have hlt : |t i - 1| < 1 / 2 := (ht_box i).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith [(abs_lt.mp hlt).1]
  have ht_eps : ∀ i, |t i - 1| < ε := fun i ↦ (ht_box i).trans_le (min_le_left _ _)
  have ht_det : (G * Matrix.diagonal t).det = 0 := by rw [Matrix.det_mul, hdet, zero_mul]
  let ev : MvPolynomial M ℂ →+* ℂ := MvPolynomial.eval (fun i ↦ (t i : ℂ))
  have hmap_t : A_poly.map ev = (G * Matrix.diagonal t).map (algebraMap ℝ ℂ) := by
    ext i j; simp [A_poly, Matrix.mul_diagonal, ev, cHom, Complex.coe_algebraMap]
  have ht_tr : (G * Matrix.diagonal t).adjugate.trace ≠ 0 := by
    have hdist : dist t (1 : M → ℝ) < δ := by
      rw [dist_pi_lt_iff hδ_pos]; intro i; rw [Pi.one_apply, Real.dist_eq]
      exact (ht_box i).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hft : ((G * Matrix.diagonal t).adjugate.trace : ℂ) ≠ 0 := by
      have h0 := hδ_ne hdist
      change ev A_poly.adjugate.trace ≠ 0 at h0
      rw [← trace_adjugate_map ev A_poly, hmap_t, trace_adjugate_map (algebraMap ℝ ℂ),
        Complex.coe_algebraMap] at h0
      exact h0
    exact Complex.ofReal_ne_zero.mp hft
  refine ⟨t, ht_pos, ht_eps, ht_det, ht_tr, ?_⟩
  intro z hz hzne hre
  let Q_t : ℂ[X] := Q.map ev
  let Q_t_neg : ℂ[X] := (Q.comp (-X)).map ev
  have hQ_t_monic : Q_t.Monic := hQ_monic.map ev
  have hQ_t_ne : Q_t ≠ 0 := hQ_t_monic.ne_zero
  have hQ_t_neg_eq : Q_t_neg = Q_t.comp (-X) := by simp [Q_t_neg, Q_t, Polynomial.map_comp]
  have hres_t : Q_t.resultant Q_t_neg ≠ 0 := by
    have hdeg : Q_t_neg.natDegree = (Q.comp (-X)).natDegree := by
      rw [hQ_t_neg_eq, natDegree_comp_neg_X_of_monic hQ_t_monic, hQ_monic.natDegree_map ev,
        natDegree_comp_neg_X_of_monic hQ_monic]
    rw [Polynomial.resultant_map_of_natDegree_eq ev (hQ_monic.natDegree_map ev) hdeg]; exact ht_res
  have hchar_eq : (G * Matrix.diagonal t).charpoly.map (algebraMap ℝ ℂ) = X * Q_t := by
    rw [← Matrix.charpoly_map _ (algebraMap ℝ ℂ), ← hmap_t, Matrix.charpoly_map A_poly ev,
      hχ_eq, Polynomial.map_mul, Polynomial.map_X]
  have hroot_Qt : ∀ w : ℂ,
      Polynomial.aeval w (G * Matrix.diagonal t).charpoly = 0 → w ≠ 0 → Q_t.eval w = 0 := by
    intro w hw hwne
    have hev : (X * Q_t).eval w = 0 := by
      rw [← hchar_eq, Polynomial.eval_map]; simpa [Polynomial.aeval_def] using hw
    rw [Polynomial.eval_mul, Polynomial.eval_X] at hev
    exact (mul_eq_zero.mp hev).resolve_left hwne
  have hroot_neg_z : Q_t_neg.eval z = 0 := by
    have hconj : Polynomial.aeval (-z) (G * Matrix.diagonal t).charpoly = 0 := by
      rw [← show Complex.conjAe z = -z by apply Complex.ext <;> simp [hre],
        Polynomial.aeval_algHom_apply, hz, map_zero]
    rw [hQ_t_neg_eq, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      hroot_Qt (-z) hconj (neg_ne_zero.mpr hzne)]
  have hQ_t_neg_ne : Q_t_neg ≠ 0 := fun h0 ↦
    hQ_t_ne (Polynomial.comp_neg_X_eq_zero_iff.mp (hQ_t_neg_eq ▸ h0))
  exact hres_t ((Polynomial.resultant_eq_zero_iff_exists_common_aroot ℂ hQ_t_ne hQ_t_neg_ne).mpr
    ⟨z, by simpa using hroot_Qt z hz hzne, by simpa using hroot_neg_z⟩)

/-- Corollary bundling `(G * Matrix.diagonal t).charpoly.rootMultiplicity 0 = 1` with the
hyperbolicity perturbation `exists_diagonal_mul_hyperbolic_of_simple_zero`. -/
theorem exists_diagonal_mul_simple_zero_hyperbolic {M : Type*} [Fintype M] [DecidableEq M]
    (G : Matrix M M ℝ) (hdet : G.det = 0) (htr : G.adjugate.trace ≠ 0)
    (hdiag : (Finset.univ.filter fun i : M ↦ G i i = 0).card ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : M → ℝ, (∀ i, 0 < t i) ∧ (∀ i, |t i - 1| < ε) ∧
      (G * Matrix.diagonal t).charpoly.rootMultiplicity 0 = 1 ∧
      ∀ z : ℂ, Polynomial.aeval z (G * Matrix.diagonal t).charpoly = 0 → z ≠ 0 → z.re ≠ 0 := by
  obtain ⟨t, ht1, ht2, htdet, httr, htz⟩ :=
    exists_diagonal_mul_hyperbolic_of_simple_zero G hdet htr hdiag hε
  exact ⟨t, ht1, ht2, (charpoly_rootMultiplicity_zero_eq_one_iff _).mpr ⟨htdet, httr⟩, htz⟩

end Papers.arxiv_2209_14705
