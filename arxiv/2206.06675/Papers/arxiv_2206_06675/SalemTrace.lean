module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Hachem Hichri, "Periodic
   expansion of one by Salem numbers", arXiv:2206.06675, https://arxiv.org/abs/2206.06675, DOI:
   https://doi.org/10.1017/etds.2022.66. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06675.Basic
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import PaperLib.NumberTheory.AlgebraicIntegers.RealWeil
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Algebraic, Galois, and Trace-Polynomial Properties of Salem Numbers (Section 2)

Formalizes Section 2 of Akiyama and Hichri, *Periodic expansion of one by Salem numbers*
(`arXiv:2206.06675`, lines 174–202):
1. Self-reciprocity $(\mathrm{minpoly}\ \mathbb{Z}\ \beta).\mathrm{reverse} =
   \mathrm{minpoly}\ \mathbb{Z}\ \beta$ and even degree $\deg = 2d \ge 4$.
2. Trace polynomial $G(y) \in \mathbb{Z}[X]$ (`salemTracePoly`) via Joukowsky--Weil descent
   $\Delta_{1, d}(\mathrm{minpoly}\ \mathbb{Z}\ \beta)$, irreducibility over $\mathbb{Q}$,
   $G(2) < 0$, and real roots $\beta + \beta^{-1} > 2$ and $-2 \cos \theta_i \in (-2, 2)$
   ($\theta_i \in (0, \pi)$).
3. Real factorization (`\ref{FactorSalem}`)
   $P(X) = (X - \beta)(X - \beta^{-1}) \prod_{i=1}^{d-1} (X^2 + \alpha_i X + 1)$.
4. Dubickas--Jankauskas (`\cite{DubJan:20}`) multiplicative independence of
   $\zeta_i = e^{i\theta_i}$ and $\mathbb{Q}$-linear independence of
   $1, \theta_1/\pi, \dots, \theta_{d-1}/\pi$.
5. Preservation of the Salem property, degree, and folded unit-circle angles under $\beta \mapsto
   \beta^m$ ($m \ge 1$).
-/

@[expose] public section

namespace Papers.arxiv_2206_06675

open Polynomial Set
open scoped BigOperators

section SalemSelfReciprocal

private lemma reverse_natDegree_le (p : ℤ[X]) : p.reverse.natDegree ≤ p.natDegree := by
  rw [reverse]; exact natDegree_reflect_le.trans (by simp)

private lemma sum_reverse_range (p : ℤ[X]) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (p.reverse.natDegree + 1), p.reverse.coeff i * f i =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.reverse.coeff i * f i :=
  Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (reverse_natDegree_le p) 1))
    fun _ _ hi ↦ by
      rw [coeff_eq_zero_of_natDegree_lt (not_lt.mp (Finset.mem_range.not.mp hi)), zero_mul]

private lemma eval_one_reverse (p : ℤ[X]) : p.reverse.eval 1 = p.eval 1 := by
  rw [eval_eq_sum_range, eval_eq_sum_range, sum_reverse_range]
  simp only [one_pow, mul_one, coeff_reverse]
  have hcongr : ∑ x ∈ Finset.range (p.natDegree + 1), p.coeff (revAt p.natDegree x) =
      ∑ x ∈ Finset.range (p.natDegree + 1), p.coeff (p.natDegree + 1 - 1 - x) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [revAt_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; rfl
  rw [hcongr, Finset.sum_range_reflect]

private lemma eval_neg_one_reverse (p : ℤ[X]) :
    p.reverse.eval (-1) = (-1 : ℤ) ^ p.natDegree * p.eval (-1) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, sum_reverse_range, Finset.mul_sum]
  have hcongr : ∑ x ∈ Finset.range (p.natDegree + 1), p.reverse.coeff x * (-1 : ℤ) ^ x =
      ∑ x ∈ Finset.range (p.natDegree + 1),
        (-1 : ℤ) ^ p.natDegree *
          (p.coeff (p.natDegree + 1 - 1 - x) * (-1 : ℤ) ^ (p.natDegree + 1 - 1 - x)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_reverse, revAt_le hk_le, Nat.add_sub_add_right]
    have hpow : (-1 : ℤ) ^ p.natDegree * (-1 : ℤ) ^ (p.natDegree - k) = (-1 : ℤ) ^ k := by
      rw [← pow_add, show p.natDegree + (p.natDegree - k) = 2 * (p.natDegree - k) + k by omega,
        pow_add, pow_mul]; norm_num
    calc p.coeff (p.natDegree - k) * (-1 : ℤ) ^ k
        = p.coeff (p.natDegree - k) *
            ((-1 : ℤ) ^ p.natDegree * (-1 : ℤ) ^ (p.natDegree - k)) := by rw [hpow]
      _ = (-1 : ℤ) ^ p.natDegree *
            (p.coeff (p.natDegree - k) * (-1 : ℤ) ^ (p.natDegree - k)) := by ring
  rw [hcongr]
  exact Finset.sum_range_reflect
    (fun k ↦ (-1 : ℤ) ^ p.natDegree * (p.coeff k * (-1 : ℤ) ^ k)) (p.natDegree + 1)

private lemma intCast_eval_eq_aeval {K : Type*} [Field K] (p : ℤ[X]) (n : ℤ) :
    ((p.eval n : ℤ) : K) = aeval (n : K) p := by
  rw [aeval_def, eval]; exact (eval₂_hom (algebraMap ℤ K) n).symm.trans (by simp)

/-- Self-reciprocity of the integer minimal polynomial of a Salem number $\beta$. -/
theorem minpoly_int_reverse_eq {β : ℝ} (hβ : β.IsSalem) :
    (minpoly ℤ β).reverse = minpoly ℤ β := by
  set P := minpoly ℤ β
  have hP_mon : P.Monic := minpoly.monic hβ.isIntegral
  have hrev_map : (P.map (algebraMap ℤ ℚ)).reverse = P.reverse.map (algebraMap ℤ ℚ) := by
    ext i; rw [coeff_reverse, coeff_map, coeff_map, coeff_reverse, hP_mon.natDegree_map]
  have hdvd_rat : P.map (Int.castRingHom ℚ) ∣ P.reverse.map (Int.castRingHom ℚ) := by
    have h1 := hβ.minpoly_rat_dvd_reverse
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.isIntegral, hrev_map] at h1
  obtain ⟨Q, hPQ⟩ :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P P.reverse hP_mon.isPrimitive).mpr
      hdvd_rat
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ mt reverse_eq_zero.mp hP_mon.ne_zero)
  have hQ_deg : Q.natDegree = 0 := by
    have hmul := hP_mon.natDegree_mul' hQ_ne
    have hle : (P * Q).natDegree ≤ P.natDegree := hPQ ▸ reverse_natDegree_le P
    omega
  set c : ℤ := Q.coeff 0
  have hQ_eq : Q = C c := eq_C_of_natDegree_eq_zero hQ_deg
  have hPc0 : P.coeff 0 = c := by
    have htop := congrArg (fun f : ℤ[X] ↦ f.coeff P.natDegree) hPQ
    rwa [coeff_reverse, revAt_le le_rfl, Nat.sub_self, hQ_eq, coeff_mul_C,
      hP_mon.coeff_natDegree, one_mul] at htop
  have hc_sq : c * c = 1 := by
    have h0 := congrArg (fun f : ℤ[X] ↦ f.coeff 0) hPQ
    rw [coeff_reverse, revAt_zero, hP_mon.coeff_natDegree, hQ_eq, coeff_mul_C, hPc0] at h0
    exact h0.symm
  rcases mul_self_eq_one_iff.mp hc_sq with hc1 | hcm1
  · rw [hPQ, hQ_eq, hc1, map_one, mul_one]
  · exfalso
    have hrev_neg : P.reverse = -P := by rw [hPQ, hQ_eq, hcm1, map_neg, map_one, mul_neg, mul_one]
    have hev1 : P.eval 1 = 0 := by
      have h1 := eval_one_reverse P; rw [hrev_neg, eval_neg] at h1; omega
    have hmem1 : (1 : ℂ) ∈ (minpoly ℚ β).rootSet ℂ := by
      have hcast := intCast_eval_eq_aeval (K := ℂ) P 1
      simp only [Int.cast_one] at hcast
      rw [hβ.isIntegral.rootSet_minpoly_rat_eq, hP_mon.mem_rootSet, ← hcast, hev1, Int.cast_zero]
    exact hβ.ne_of_mem_rootSet_minpoly_of_le_one hmem1 (q := 1) (by norm_num) (by simp)

/-- Every Salem number $\beta$ has algebraic degree
$4 \le \deg(\mathrm{minpoly}\ \mathbb{Z}\ \beta)$. -/
theorem four_le_natDegree_minpoly_int {β : ℝ} (hβ : β.IsSalem) :
    4 ≤ (minpoly ℤ β).natDegree :=
  hβ.four_le_natDegree_minpoly_int

/-- Every Salem number $\beta$ has even algebraic degree. -/
theorem even_natDegree_minpoly_int {β : ℝ} (hβ : β.IsSalem) :
    Even (minpoly ℤ β).natDegree := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  set P := minpoly ℤ β
  have hev : P.eval (-1) = 0 := by
    have h1 := eval_neg_one_reverse P
    rw [minpoly_int_reverse_eq hβ, hodd.neg_one_pow] at h1
    have h2 : P.eval (-1) = -P.eval (-1) := by simpa using h1
    omega
  have hmem : (-1 : ℂ) ∈ (minpoly ℚ β).rootSet ℂ := by
    have hcast := intCast_eval_eq_aeval (K := ℂ) P (-1)
    simp only [Int.cast_neg, Int.cast_one] at hcast
    rw [hβ.isIntegral.rootSet_minpoly_rat_eq, (minpoly.monic hβ.isIntegral).mem_rootSet,
      ← hcast, hev, Int.cast_zero]
  exact hβ.ne_of_mem_rootSet_minpoly_of_le_one hmem (q := -1) (by norm_num) (by simp)

/-- $\deg(\mathrm{minpoly}\ \mathbb{Z}\ \beta) = 2 d$ where $d = \deg / 2$. -/
theorem natDegree_minpoly_int_eq_two_mul {β : ℝ} (hβ : β.IsSalem) :
    (minpoly ℤ β).natDegree = 2 * ((minpoly ℤ β).natDegree / 2) := by
  rcases even_natDegree_minpoly_int hβ with ⟨k, hk⟩; omega

/-- $2 \le \deg(\mathrm{minpoly}\ \mathbb{Z}\ \beta) / 2$ for every Salem number $\beta$. -/
theorem two_le_half_natDegree_minpoly_int {β : ℝ} (hβ : β.IsSalem) :
    2 ≤ (minpoly ℤ β).natDegree / 2 := by
  have h4 := four_le_natDegree_minpoly_int hβ; omega

/-- $\mathrm{minpoly}\ \mathbb{Z}\ \beta$ is a monic $1$-reciprocal polynomial of genus $d$. -/
theorem isQReciprocalPoly_minpoly_int {β : ℝ} (hβ : β.IsSalem) :
    (minpoly ℤ β).IsQReciprocalPoly 1 ((minpoly ℤ β).natDegree / 2) := by
  rw [isQReciprocalPoly_iff_coeff]
  refine ⟨minpoly.monic hβ.isIntegral, natDegree_minpoly_int_eq_two_mul hβ, fun i hi ↦ ?_⟩
  simp only [one_pow, mul_one, one_mul]
  have hcoeff := congrArg (fun f : ℤ[X] ↦ f.coeff i) (minpoly_int_reverse_eq hβ)
  rw [coeff_reverse, revAt_le (natDegree_minpoly_int_eq_two_mul hβ ▸ hi),
    natDegree_minpoly_int_eq_two_mul hβ] at hcoeff
  exact hcoeff.symm

end SalemSelfReciprocal

section SalemTracePolynomial

/-- Trace polynomial $G(y) = \Delta_{1, d}(\mathrm{minpoly}\ \mathbb{Z}\ \beta) \in \mathbb{Z}[X]$
of a Salem number $\beta$. -/
noncomputable def salemTracePoly (β : ℝ) : ℤ[X] :=
  Polynomial.realWeilDescentPoly 1 ((minpoly ℤ β).natDegree / 2) (minpoly ℤ β)

/-- `salemTracePoly β` is monic for a Salem number $\beta$. -/
theorem monic_salemTracePoly {β : ℝ} (hβ : β.IsSalem) : (salemTracePoly β).Monic :=
  Polynomial.monic_realWeilDescentPoly zero_lt_one (isQReciprocalPoly_minpoly_int hβ)

/-- `salemTracePoly β` has degree $d = \deg(\mathrm{minpoly}\ \mathbb{Z}\ \beta) / 2$. -/
theorem natDegree_salemTracePoly {β : ℝ} (hβ : β.IsSalem) :
    (salemTracePoly β).natDegree = (minpoly ℤ β).natDegree / 2 :=
  Polynomial.natDegree_realWeilDescentPoly zero_lt_one (isQReciprocalPoly_minpoly_int hβ)

/-- Lifting `salemTracePoly β` via `Polynomial.weilLiftPoly` recovers `minpoly ℤ β`. -/
theorem weilLiftPoly_salemTracePoly_eq {β : ℝ} (hβ : β.IsSalem) :
    Polynomial.weilLiftPoly 1 ((minpoly ℤ β).natDegree / 2) (salemTracePoly β) =
      minpoly ℤ β :=
  Polynomial.weilLiftPoly_realWeilDescentPoly zero_lt_one (isQReciprocalPoly_minpoly_int hβ)

private lemma natDegree_eq_zero_or_eq_of_monic_dvd_salemTracePoly {β : ℝ} (hβ : β.IsSalem)
    {q : ℤ[X]} (hq_mon : q.Monic) (hdvd : q ∣ salemTracePoly β) :
    q.natDegree = 0 ∨ q.natDegree = (minpoly ℤ β).natDegree / 2 := by
  have hlift_dvd : Polynomial.weilLiftPoly 1 q.natDegree q ∣ minpoly ℤ β := by
    rw [← weilLiftPoly_salemTracePoly_eq hβ]
    exact (Polynomial.dvd_iff_weilLiftPoly_dvd zero_lt_one hq_mon (monic_salemTracePoly hβ) rfl
      (natDegree_salemTracePoly hβ)).mp hdvd
  have hlift_rat_dvd :
      (Polynomial.weilLiftPoly 1 q.natDegree q).map (algebraMap ℤ ℚ) ∣ minpoly ℚ β := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.isIntegral]
    exact Polynomial.map_dvd (algebraMap ℤ ℚ) hlift_dvd
  have hlift_mon := Polynomial.monic_weilLiftPoly 1 hq_mon rfl
  have hlift_deg := Polynomial.natDegree_weilLiftPoly 1 hq_mon rfl
  rcases (minpoly.irreducible hβ.isIntegral.tower_top).dvd_iff.mp hlift_rat_dvd with
    hunit | ⟨u, hu⟩
  · left; have h0 := natDegree_eq_zero_of_isUnit hunit
    rw [hlift_mon.natDegree_map, hlift_deg] at h0; omega
  · right; have hdeg_eq := congrArg natDegree hu
    rw [natDegree_mul (minpoly.ne_zero hβ.isIntegral.tower_top) u.ne_zero,
      natDegree_eq_zero_of_isUnit u.isUnit, add_zero, hlift_mon.natDegree_map, hlift_deg,
      hβ.isIntegral.natDegree_minpoly_rat_eq, natDegree_minpoly_int_eq_two_mul hβ] at hdeg_eq
    omega

/-- `salemTracePoly β` is irreducible over $\mathbb{Q}$. -/
theorem irreducible_salemTracePoly_rat {β : ℝ} (hβ : β.IsSalem) :
    Irreducible ((salemTracePoly β).map (algebraMap ℤ ℚ)) := by
  set G := salemTracePoly β
  have hG_mon : G.Monic := monic_salemTracePoly hβ
  have hG_deg : G.natDegree = (minpoly ℤ β).natDegree / 2 := natDegree_salemTracePoly hβ
  have hd2 := two_le_half_natDegree_minpoly_int hβ
  have hG_int_irr : Irreducible G := by
    refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
    have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hG_mon.ne_zero)
    have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hG_mon.ne_zero)
    have hdeg_sum : a.natDegree + b.natDegree = G.natDegree := by
      rw [hab, natDegree_mul ha_ne hb_ne]
    have hlead_mul : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hab, hG_mon.leadingCoeff]
    have hu_lead : IsUnit a.leadingCoeff :=
      isUnit_iff_dvd_one.mpr ⟨b.leadingCoeff, hlead_mul.symm⟩
    have ha_cases : a.natDegree = 0 ∨ a.natDegree = (minpoly ℤ β).natDegree / 2 := by
      rcases Int.isUnit_iff.mp hu_lead with h1 | hm1
      · exact natDegree_eq_zero_or_eq_of_monic_dvd_salemTracePoly hβ h1 ⟨b, hab⟩
      · have hna : (-a).Monic := by rw [Monic, leadingCoeff_neg, hm1, neg_neg]
        simpa [natDegree_neg] using
          natDegree_eq_zero_or_eq_of_monic_dvd_salemTracePoly hβ hna (neg_dvd.mpr ⟨b, hab⟩)
    rcases ha_cases with ha0 | had
    · left
      rw [eq_C_of_natDegree_eq_zero ha0, show a.coeff 0 = a.leadingCoeff by rw [leadingCoeff, ha0]]
      exact hu_lead.map C
    · right; have hb0 : b.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hb0, show b.coeff 0 = b.leadingCoeff by rw [leadingCoeff, hb0]]
      exact (isUnit_iff_dvd_one.mpr ⟨a.leadingCoeff, by linarith⟩).map C
  exact hG_mon.irreducible_iff_irreducible_map_fraction_map.mp hG_int_irr

private lemma aeval_salemTracePoly_eq_zero_iff {β : ℝ} (hβ : β.IsSalem) {z w : ℂ}
    (hz : z ≠ 0) (hw : z + z⁻¹ = w) :
    aeval w (salemTracePoly β) = 0 ↔ aeval z (minpoly ℤ β) = 0 := by
  set d := (minpoly ℤ β).natDegree / 2
  have h1 : aeval z (minpoly ℤ β) = z ^ d * aeval w (salemTracePoly β) := by
    rw [← weilLiftPoly_salemTracePoly_eq hβ,
      Polynomial.aeval_weilLiftPoly 1 d (natDegree_salemTracePoly hβ).le hz,
      Nat.cast_one, one_div, hw]
  rw [h1, mul_eq_zero]
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (pow_ne_zero d hz)⟩

private lemma exists_complex_add_inv_eq (w : ℂ) : ∃ z : ℂ, z ≠ 0 ∧ z + z⁻¹ = w := by
  have hd : (X ^ 2 - C w * X + 1 : ℂ[X]).natDegree = 2 := by compute_degree!
  have hdeg : (X ^ 2 - C w * X + 1 : ℂ[X]).degree ≠ 0 := by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (hd ▸ Nat.zero_lt_two)), hd]; norm_num
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (X ^ 2 - C w * X + 1) hdeg
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one] at hz
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  refine ⟨z, hz0, mul_left_cancel₀ hz0 ?_⟩
  rw [mul_add, mul_inv_cancel₀ hz0]; linear_combination hz

/-- Every complex root of `salemTracePoly β` is real and equals $\beta + \beta^{-1}$ or lies in
$(-2, 2)$. -/
theorem salemTracePoly_complex_root_mem {β : ℝ} (hβ : β.IsSalem) {w : ℂ}
    (hw : aeval w (salemTracePoly β) = 0) :
    w.im = 0 ∧ (w.re = β + β⁻¹ ∨ w.re ∈ Set.Ioo (-2) 2) := by
  obtain ⟨z, hz0, hzw⟩ := exists_complex_add_inv_eq w
  have hz_mem : z ∈ (minpoly ℚ β).rootSet ℂ := by
    rw [hβ.isIntegral.rootSet_minpoly_rat_eq, (minpoly.monic hβ.isIntegral).mem_rootSet]
    exact (aeval_salemTracePoly_eq_zero_iff hβ hz0 hzw).mp hw
  by_cases hzb : z = (β : ℂ)
  · subst hzb; exact ⟨by rw [← hzw]; norm_cast, Or.inl (by rw [← hzw]; norm_cast)⟩
  · by_cases hzbi : z = (β : ℂ)⁻¹
    · subst hzbi; exact ⟨by rw [← hzw, inv_inv]; norm_cast,
        Or.inl (by rw [← hzw, inv_inv, add_comm]; norm_cast)⟩
    · have hnorm1 : ‖z‖ = 1 := le_antisymm (hβ.norm_le_one hz_mem hzb)
        (hβ.one_le_norm_of_mem_rootSet_minpoly_of_ne_inv hz_mem hzbi)
      have hns1 : Complex.normSq z = 1 := by
        rw [Complex.normSq_eq_norm_sq, hnorm1, one_pow]
      have hinv_star : z⁻¹ = starRingEnd ℂ z := by rw [Complex.inv_def, hns1]; simp
      have hw_eq : w = ((2 * z.re : ℝ) : ℂ) := by
        rw [← hzw, hinv_star]
        apply Complex.ext
        · simp; ring
        · simp
      have him_ne : z.im ≠ 0 := by
        intro him0
        have hsq1 : z.re ^ 2 = 1 := by
          have h1 := Complex.normSq_apply z; rw [hns1, him0] at h1; linarith
        rcases sq_eq_one_iff.mp hsq1 with hre1 | hrem1
        · exact hβ.ne_of_mem_rootSet_minpoly_of_le_one hz_mem (q := 1) (by norm_num)
            (Complex.ext (by simpa using hre1) (by simpa using him0))
        · exact hβ.ne_of_mem_rootSet_minpoly_of_le_one hz_mem (q := -1) (by norm_num)
            (Complex.ext (by simpa using hrem1) (by simpa using him0))
      have hre_sq_lt : z.re ^ 2 < 1 := by
        have h1 := Complex.normSq_apply z; rw [hns1] at h1; nlinarith [sq_pos_of_ne_zero him_ne]
      rw [hw_eq, Complex.ofReal_re]
      exact ⟨Complex.ofReal_im _,
        Or.inr ⟨by nlinarith [sq_nonneg (z.re + 1)], by nlinarith [sq_nonneg (z.re - 1)]⟩⟩

/-- Over $\mathbb{R}$, `salemTracePoly β` splits into linear factors. -/
theorem splits_salemTracePoly_real {β : ℝ} (hβ : β.IsSalem) :
    ((salemTracePoly β).map (algebraMap ℤ ℝ)).Splits := by
  refine Splits.of_splits_algebraMap
    (IsAlgClosed.splits (((salemTracePoly β).map (algebraMap ℤ ℝ)).map (algebraMap ℝ ℂ)))
    fun z hz ↦ ?_
  have hz_ne : ((salemTracePoly β).map (algebraMap ℤ ℝ)) ≠ 0 :=
    ((monic_salemTracePoly hβ).map (algebraMap ℤ ℝ)).ne_zero
  have h0 : aeval z (salemTracePoly β) = 0 := by
    have h1 := (mem_rootSet_of_ne hz_ne).mp hz
    rw [aeval_def, eval₂_map] at h1
    exact h1
  exact ⟨z.re, Complex.ext rfl (salemTracePoly_complex_root_mem hβ h0).1.symm⟩

/-- Over $\mathbb{R}$, the real roots of `salemTracePoly β` have no duplicates. -/
theorem nodup_roots_salemTracePoly_real {β : ℝ} (hβ : β.IsSalem) :
    ((salemTracePoly β).map (algebraMap ℤ ℝ)).roots.Nodup := by
  have hmap : ((salemTracePoly β).map (algebraMap ℤ ℝ)) =
      ((salemTracePoly β).map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℝ) := by
    rw [Polynomial.map_map]; congr 1
  rw [hmap]; exact nodup_roots (irreducible_salemTracePoly_rat hβ).separable.map

private lemma add_inv_mem_roots_salemTracePoly_real {β : ℝ} (hβ : β.IsSalem) :
    β + β⁻¹ ∈ ((salemTracePoly β).map (algebraMap ℤ ℝ)).roots := by
  have hmon_R : ((salemTracePoly β).map (algebraMap ℤ ℝ)).Monic :=
    (monic_salemTracePoly hβ).map (algebraMap ℤ ℝ)
  rw [mem_roots hmon_R.ne_zero, IsRoot.def, eval_map, ← aeval_def]
  refine (algebraMap ℝ ℂ).injective ?_
  rw [map_zero]
  have h1 : (algebraMap ℝ ℂ) (aeval (β + β⁻¹) (salemTracePoly β)) =
      aeval ((β : ℂ) + (β : ℂ)⁻¹) (salemTracePoly β) := by
    simpa using (aeval_algebraMap_apply ℂ (β + β⁻¹) (salemTracePoly β)).symm
  have hβ0 : aeval (β : ℂ) (minpoly ℤ β) = 0 := by
    change aeval (algebraMap ℝ ℂ β) (minpoly ℤ β) = 0
    rw [aeval_algebraMap_apply ℂ β (minpoly ℤ β), minpoly.aeval ℤ β, map_zero]
  rw [h1, aeval_salemTracePoly_eq_zero_iff hβ (by exact_mod_cast hβ.pos.ne') rfl, hβ0]

/-- Finite set of roots of `salemTracePoly β` in $(-2, 2)$. -/
noncomputable def salemSmallTraceFinset (β : ℝ) : Finset ℝ :=
  (((salemTracePoly β).map (algebraMap ℤ ℝ)).roots.erase (β + β⁻¹)).toFinset

/-- Cardinality of `salemSmallTraceFinset β` equals $d - 1$. -/
theorem card_salemSmallTraceFinset {β : ℝ} (hβ : β.IsSalem) :
    (salemSmallTraceFinset β).card = (minpoly ℤ β).natDegree / 2 - 1 := by
  set G_R := (salemTracePoly β).map (algebraMap ℤ ℝ)
  have hcard : G_R.roots.card = (minpoly ℤ β).natDegree / 2 := by
    rw [← (splits_salemTracePoly_real hβ).natDegree_eq_card_roots,
      (monic_salemTracePoly hβ).natDegree_map, natDegree_salemTracePoly hβ]
  rw [salemSmallTraceFinset,
    Multiset.toFinset_card_of_nodup ((nodup_roots_salemTracePoly_real hβ).erase _),
    Multiset.card_erase_of_mem (add_inv_mem_roots_salemTracePoly_real hβ), hcard,
    Nat.pred_eq_sub_one]

/-- Parameters $\alpha_i = -2\cos\theta_i \in (-2, 2)$ ($i \in \mathrm{Fin}(d - 1)$) in
`\ref{FactorSalem}`. -/
noncomputable def salemAlpha (β : ℝ) (i : Fin ((minpoly ℤ β).natDegree / 2 - 1)) : ℝ :=
  if h : (salemSmallTraceFinset β).card = (minpoly ℤ β).natDegree / 2 - 1 then
    -((salemSmallTraceFinset β).orderIsoOfFin h i : ℝ)
  else 0

theorem salemAlpha_def {β : ℝ} (hβ : β.IsSalem) (i : Fin ((minpoly ℤ β).natDegree / 2 - 1)) :
    salemAlpha β i =
      -((salemSmallTraceFinset β).orderIsoOfFin (card_salemSmallTraceFinset hβ) i : ℝ) :=
  dite_eq_left (card_salemSmallTraceFinset hβ)

/-- `salemAlpha β` is injective. -/
theorem salemAlpha_injective {β : ℝ} (hβ : β.IsSalem) : Function.Injective (salemAlpha β) := by
  intro i j hij
  rw [salemAlpha_def hβ, salemAlpha_def hβ, neg_inj, Subtype.coe_inj] at hij
  exact ((salemSmallTraceFinset β).orderIsoOfFin (card_salemSmallTraceFinset hβ)).injective hij

/-- Each $-\alpha_i$ is a real root of `salemTracePoly β`. -/
theorem neg_salemAlpha_mem_roots_salemTracePoly {β : ℝ} (hβ : β.IsSalem)
    (i : Fin ((minpoly ℤ β).natDegree / 2 - 1)) :
    -salemAlpha β i ∈ ((salemTracePoly β).map (algebraMap ℤ ℝ)).roots := by
  rw [salemAlpha_def hβ, neg_neg]
  have hmem := ((salemSmallTraceFinset β).orderIsoOfFin (card_salemSmallTraceFinset hβ) i).2
  dsimp only [salemSmallTraceFinset] at hmem
  rw [Multiset.mem_toFinset] at hmem
  exact Multiset.mem_of_mem_erase hmem

/-- Every parameter `salemAlpha β i` lies strictly in $(-2, 2)$. -/
theorem salemAlpha_mem_Ioo {β : ℝ} (hβ : β.IsSalem)
    (i : Fin ((minpoly ℤ β).natDegree / 2 - 1)) :
    salemAlpha β i ∈ Set.Ioo (-2) 2 := by
  let r : ℝ := ((salemSmallTraceFinset β).orderIsoOfFin (card_salemSmallTraceFinset hβ) i : ℝ)
  have hmem := ((salemSmallTraceFinset β).orderIsoOfFin (card_salemSmallTraceFinset hβ) i).2
  dsimp only [salemSmallTraceFinset] at hmem
  rw [Multiset.mem_toFinset] at hmem
  obtain ⟨hne, hroot⟩ := (nodup_roots_salemTracePoly_real hβ).mem_erase_iff.mp hmem
  have hmon_R : ((salemTracePoly β).map (algebraMap ℤ ℝ)).Monic :=
    (monic_salemTracePoly hβ).map (algebraMap ℤ ℝ)
  rw [mem_roots hmon_R.ne_zero, IsRoot.def, eval_map, ← aeval_def] at hroot
  have hroot' : aeval r (salemTracePoly β) = 0 := hroot
  have h0 : aeval (r : ℂ) (salemTracePoly β) = 0 := by
    have h1 : (algebraMap ℝ ℂ) (aeval r (salemTracePoly β)) = 0 := by rw [hroot', map_zero]
    rwa [← aeval_algebraMap_apply ℂ r (salemTracePoly β)] at h1
  have hcases := (salemTracePoly_complex_root_mem hβ h0).2
  simp only [Complex.ofReal_re] at hcases
  rcases hcases with heq | hIoo
  · exact (hne heq).elim
  · rw [salemAlpha_def hβ]; exact ⟨by linarith [hIoo.2], by linarith [hIoo.1]⟩

/-- Real linear factorization
$G(X) = (X - (\beta + \beta^{-1})) \prod_{i=1}^{d-1} (X + \alpha_i)$. -/
theorem salemTracePoly_map_real_eq {β : ℝ} (hβ : β.IsSalem) :
    (salemTracePoly β).map (algebraMap ℤ ℝ) =
      (X - C (β + β⁻¹)) *
        ∏ i : Fin ((minpoly ℤ β).natDegree / 2 - 1), (X + C (salemAlpha β i)) := by
  set G_R := (salemTracePoly β).map (algebraMap ℤ ℝ)
  have hmon_R : G_R.Monic := (monic_salemTracePoly hβ).map (algebraMap ℤ ℝ)
  have hsp_R : G_R.Splits := splits_salemTracePoly_real hβ
  have herase : G_R.roots = (β + β⁻¹) ::ₘ G_R.roots.erase (β + β⁻¹) :=
    (Multiset.cons_erase (add_inv_mem_roots_salemTracePoly_real hβ)).symm
  have hfin_eq : (G_R.roots.erase (β + β⁻¹)).toFinset.val = G_R.roots.erase (β + β⁻¹) :=
    Multiset.dedup_eq_self.mpr ((nodup_roots_salemTracePoly_real hβ).erase _)
  let iso := (salemSmallTraceFinset β).orderIsoOfFin (card_salemSmallTraceFinset hβ)
  have hprod_fin :
      (∏ r ∈ salemSmallTraceFinset β, (X - C r)) =
        ∏ i : Fin ((minpoly ℤ β).natDegree / 2 - 1), (X + C (salemAlpha β i)) := by
    rw [← Finset.prod_coe_sort (salemSmallTraceFinset β)]
    refine Finset.prod_bij (fun x _ ↦ iso.symm x)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ iso.symm.injective h)
      (fun i _ ↦ ⟨iso i, Finset.mem_univ _, iso.symm_apply_apply i⟩) (fun x _ ↦ ?_)
    have hx_eq : (iso (iso.symm x) : ℝ) = x := congrArg Subtype.val (iso.apply_symm_apply x)
    rw [salemAlpha_def hβ]
    change X - C (x : ℝ) = X + C (-((iso (iso.symm x) : ℝ)))
    rw [hx_eq, map_neg, sub_eq_add_neg]
  rw [hsp_R.eq_prod_roots_of_monic hmon_R, herase,
    Multiset.map_cons, Multiset.prod_cons, ← hfin_eq]
  exact congrArg ((X - C (β + β⁻¹)) * ·) hprod_fin

/-- The trace polynomial $G(y)$ of a Salem number $\beta$ satisfies $G(2) < 0$. -/
theorem eval_two_salemTracePoly_lt_zero {β : ℝ} (hβ : β.IsSalem) :
    (salemTracePoly β).eval 2 < 0 := by
  suffices hreal : (((salemTracePoly β).map (algebraMap ℤ ℝ)).eval 2) < 0 by
    have hev : (((salemTracePoly β).eval (2 : ℤ) : ℤ) : ℝ) =
        ((salemTracePoly β).map (algebraMap ℤ ℝ)).eval 2 := by
      rw [intCast_eval_eq_aeval (K := ℝ), aeval_def, eval_map]; norm_num
    rw [← hev, show (0 : ℝ) = ((0 : ℤ) : ℝ) from Int.cast_zero.symm] at hreal
    exact Int.cast_lt.mp hreal
  rw [salemTracePoly_map_real_eq hβ, eval_mul, eval_sub, eval_X, eval_C, eval_prod]
  have hgt2 : 2 < β + β⁻¹ := by
    have hβ0 : 0 < β := hβ.pos
    have hmul : 2 * β < β * β + 1 := by nlinarith [hβ.one_lt]
    have hdiv := (div_lt_div_iff_of_pos_right hβ0).mpr hmul
    rwa [mul_div_cancel_right₀ 2 hβ0.ne', add_div, mul_div_cancel_right₀ β hβ0.ne', one_div] at hdiv
  have hprod_pos : 0 < ∏ i : Fin ((minpoly ℤ β).natDegree / 2 - 1),
      (X + C (salemAlpha β i)).eval 2 := by
    refine Finset.prod_pos fun i _ ↦ ?_
    simp only [eval_add, eval_X, eval_C]; linarith [(salemAlpha_mem_Ioo hβ i).1]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hgt2) hprod_pos

/-- Conjugate angles $\theta_i = \arccos(-\alpha_i / 2) \in (0, \pi)$ of a Salem number $\beta$. -/
noncomputable def salemTheta (β : ℝ) (i : Fin ((minpoly ℤ β).natDegree / 2 - 1)) : ℝ :=
  Real.arccos (-(salemAlpha β i / 2))

theorem salemTheta_mem_Ioo {β : ℝ} (hβ : β.IsSalem)
    (i : Fin ((minpoly ℤ β).natDegree / 2 - 1)) :
    salemTheta β i ∈ Set.Ioo 0 Real.pi := by
  have hα := salemAlpha_mem_Ioo hβ i
  exact ⟨Real.arccos_pos.mpr (by linarith [hα.1]), Real.arccos_lt_pi.mpr (by linarith [hα.2])⟩

theorem salemAlpha_eq_neg_two_mul_cos {β : ℝ} (hβ : β.IsSalem)
    (i : Fin ((minpoly ℤ β).natDegree / 2 - 1)) :
    salemAlpha β i = -2 * Real.cos (salemTheta β i) := by
  have hα := salemAlpha_mem_Ioo hβ i
  rw [salemTheta, Real.cos_arccos (by linarith [hα.2]) (by linarith [hα.1])]; ring

theorem salemTheta_unique (β : ℝ) (i : Fin ((minpoly ℤ β).natDegree / 2 - 1)) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 Real.pi) (hcos : salemAlpha β i = -2 * Real.cos t) :
    t = salemTheta β i :=
  (Real.arccos_eq_of_eq_cos ht.1.le ht.2.le (by linarith)).symm

theorem salemTheta_injective {β : ℝ} (hβ : β.IsSalem) : Function.Injective (salemTheta β) := by
  intro i j hij; apply salemAlpha_injective hβ
  rw [salemAlpha_eq_neg_two_mul_cos hβ i, salemAlpha_eq_neg_two_mul_cos hβ j, hij]

/-- Upper-half-plane unit-circle Galois conjugates $\zeta_i = \exp(\theta_i \sqrt{-1})$. -/
noncomputable def salemUnitRoot (β : ℝ) (i : Fin ((minpoly ℤ β).natDegree / 2 - 1)) : ℂ :=
  Complex.exp (salemTheta β i * Complex.I)

@[simp] theorem norm_salemUnitRoot (β : ℝ) (i : Fin ((minpoly ℤ β).natDegree / 2 - 1)) :
    ‖salemUnitRoot β i‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (salemTheta β i)

theorem salemUnitRoot_im_pos {β : ℝ} (hβ : β.IsSalem)
    (i : Fin ((minpoly ℤ β).natDegree / 2 - 1)) :
    0 < (salemUnitRoot β i).im := by
  unfold salemUnitRoot; rw [Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_mem_Ioo (salemTheta_mem_Ioo hβ i)

theorem salemUnitRoot_injective {β : ℝ} (hβ : β.IsSalem) :
    Function.Injective (salemUnitRoot β) := by
  intro i j hij; apply salemTheta_injective hβ
  have hre : (salemUnitRoot β i).re = (salemUnitRoot β j).re := congrArg Complex.re hij
  simp only [salemUnitRoot, Complex.exp_ofReal_mul_I_re] at hre
  exact Real.injOn_cos ⟨(salemTheta_mem_Ioo hβ i).1.le, (salemTheta_mem_Ioo hβ i).2.le⟩
    ⟨(salemTheta_mem_Ioo hβ j).1.le, (salemTheta_mem_Ioo hβ j).2.le⟩ hre

theorem salemUnitRoot_ne_inv {β : ℝ} (hβ : β.IsSalem)
    (i j : Fin ((minpoly ℤ β).natDegree / 2 - 1)) :
    salemUnitRoot β i ≠ (salemUnitRoot β j)⁻¹ := by
  intro heq
  have him : (salemUnitRoot β i).im = ((salemUnitRoot β j)⁻¹).im := congrArg Complex.im heq
  have hinv_im : ((salemUnitRoot β j)⁻¹).im = -(salemUnitRoot β j).im := by
    rw [Complex.inv_im, Complex.normSq_eq_norm_sq, norm_salemUnitRoot, one_pow, div_one]
  linarith [salemUnitRoot_im_pos hβ i, salemUnitRoot_im_pos hβ j]

theorem salemUnitRoot_mem_rootSet {β : ℝ} (hβ : β.IsSalem)
    (i : Fin ((minpoly ℤ β).natDegree / 2 - 1)) :
    salemUnitRoot β i ∈ (minpoly ℚ β).rootSet ℂ := by
  rw [hβ.isIntegral.rootSet_minpoly_rat_eq, (minpoly.monic hβ.isIntegral).mem_rootSet]
  refine (aeval_salemTracePoly_eq_zero_iff hβ (Complex.exp_ne_zero _)
    (w := ((-salemAlpha β i : ℝ) : ℂ)) ?_).mp ?_
  · have hinv : (Complex.exp ((salemTheta β i : ℂ) * Complex.I))⁻¹ =
        Complex.exp (-(salemTheta β i : ℂ) * Complex.I) := by rw [← Complex.exp_neg]; ring_nf
    rw [hinv, Complex.exp_ofReal_mul_I, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg, salemAlpha_eq_neg_two_mul_cos hβ i]
    push_cast; ring
  · have hroot := neg_salemAlpha_mem_roots_salemTracePoly hβ i
    have hmon_R : ((salemTracePoly β).map (algebraMap ℤ ℝ)).Monic :=
      (monic_salemTracePoly hβ).map (algebraMap ℤ ℝ)
    rw [mem_roots hmon_R.ne_zero, IsRoot.def, eval_map, ← aeval_def] at hroot
    change aeval (algebraMap ℝ ℂ (-salemAlpha β i)) (salemTracePoly β) = 0
    rw [aeval_algebraMap_apply ℂ (-salemAlpha β i) (salemTracePoly β), hroot, map_zero]

end SalemTracePolynomial

section SalemFactorization

/-- **Real factorization of the minimal polynomial of a Salem number (`\ref{FactorSalem}`)**:
$P(X) = (X - \beta)(X - \beta^{-1}) \prod_{i=1}^{d-1} (X^2 + \alpha_i X + 1)$. -/
theorem salem_minpoly_factorization {β : ℝ} (hβ : β.IsSalem) :
    (minpoly ℤ β).map (algebraMap ℤ ℝ) =
      (X - C β) * (X - C β⁻¹) *
        ∏ i : Fin ((minpoly ℤ β).natDegree / 2 - 1),
          (X ^ 2 + C (salemAlpha β i) * X + 1) := by
  have hd2 : 2 ≤ (minpoly ℤ β).natDegree / 2 := two_le_half_natDegree_minpoly_int hβ
  set d := (minpoly ℤ β).natDegree / 2
  refine eq_of_infinite_eval_eq _ _
    ((Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℝ))).mono fun x hx ↦ ?_)
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hx
  have hlhs : ((minpoly ℤ β).map (algebraMap ℤ ℝ)).eval x =
      x ^ d * ((salemTracePoly β).map (algebraMap ℤ ℝ)).eval (x + x⁻¹) := by
    rw [eval_map, ← aeval_def, ← weilLiftPoly_salemTracePoly_eq hβ,
      Polynomial.aeval_weilLiftPoly 1 d (natDegree_salemTracePoly hβ).le hx,
      Nat.cast_one, one_div, aeval_def, ← eval_map]
  change ((minpoly ℤ β).map (algebraMap ℤ ℝ)).eval x =
    ((X - C β) * (X - C β⁻¹) * ∏ i, (X ^ 2 + C (salemAlpha β i) * X + 1)).eval x
  rw [hlhs, salemTracePoly_map_real_eq hβ]
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_one, eval_prod]
  rw [show x ^ d = x * x ^ (d - 1) by
    conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]]
  calc x * x ^ (d - 1) * ((x + x⁻¹ - (β + β⁻¹)) * ∏ i, (x + x⁻¹ + salemAlpha β i))
      = (x * (x + x⁻¹ - (β + β⁻¹))) * (x ^ (d - 1) * ∏ i, (x + x⁻¹ + salemAlpha β i)) := by ring
    _ = (x - β) * (x - β⁻¹) * ∏ i, (x ^ 2 + salemAlpha β i * x + 1) := by
        congr 1
        · field_simp [hx, hβ.pos.ne']; ring
        · have hpow : x ^ (d - 1) = ∏ _i : Fin (d - 1), x := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hpow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          field_simp [hx]; ring

end SalemFactorization

section DubickasJankauskas

/-- **Dubickas--Jankauskas multiplicative independence (`\cite{DubJan:20}`)**: if
$\prod_{i=1}^{d-1} \zeta_i^{k_i} = 1$ with $k_i \in \mathbb{Z}$, then $k = 0$. -/
theorem salem_unit_roots_multiplicatively_independent {β : ℝ} (hβ : β.IsSalem)
    {k : Fin ((minpoly ℤ β).natDegree / 2 - 1) → ℤ}
    (hk : ∏ i, salemUnitRoot β i ^ k i = 1) : k = 0 := by
  by_contra hk_ne
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, k i₀ ≠ 0 := Function.ne_iff.mp hk_ne
  set P := minpoly ℚ β
  have hP_irr : Irreducible P := minpoly.irreducible hβ.isIntegral.tower_top
  let K := P.SplittingField
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hι_inj : Function.Injective ι := RingHom.injective ι.toRingHom
  have himg : ι '' P.rootSet K = P.rootSet ℂ := (SplittingField.splits P).image_rootSet ι
  have hβ_mem : (β : ℂ) ∈ P.rootSet ℂ :=
    ofReal_mem_rootSet_minpoly hβ.isIntegral.tower_top.isAlgebraic
  rw [← himg] at hβ_mem
  obtain ⟨wβ, hwβ_mem, hwβ_eq⟩ := hβ_mem
  have hw_ex : ∀ i, ∃ w ∈ P.rootSet K, ι w = salemUnitRoot β i := fun i ↦ by
    have hm := salemUnitRoot_mem_rootSet hβ i; rwa [← himg] at hm
  choose w hw_mem hw_eq using hw_ex
  have hmin_eq : minpoly ℚ wβ = minpoly ℚ (w i₀) :=
    (minpoly.eq_of_irreducible_of_monic hP_irr (aeval_eq_zero_of_mem_rootSet hwβ_mem)
      (minpoly.monic hβ.isIntegral.tower_top)).symm.trans
      (minpoly.eq_of_irreducible_of_monic hP_irr (aeval_eq_zero_of_mem_rootSet (hw_mem i₀))
        (minpoly.monic hβ.isIntegral.tower_top))
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit K).mp hmin_eq
  have hprod_K : ∏ i, w i ^ k i = 1 := by
    apply hι_inj; rw [map_prod, map_one]; simp only [map_zpow₀, hw_eq]; exact hk
  have hσ_prod : ∏ i, σ (w i) ^ k i = 1 := by
    have h1 : σ (∏ i, w i ^ k i) = σ 1 := congrArg σ hprod_K
    rw [map_prod, map_one] at h1; simpa only [map_zpow₀] using h1
  have hprod_C : ∏ i, ι (σ (w i)) ^ k i = 1 := by
    have h1 : ι (∏ i, σ (w i) ^ k i) = ι 1 := congrArg ι hσ_prod
    rw [map_prod, map_one] at h1; simpa only [map_zpow₀] using h1
  have hnorm_prod : ∏ i, ‖ι (σ (w i))‖ ^ k i = 1 := by
    have h1 := congrArg Norm.norm hprod_C
    rw [norm_prod, norm_one] at h1; simpa only [norm_zpow] using h1
  have hnorm_i₀ : ‖ι (σ (w i₀))‖ = β := by
    have hσ' : σ (w i₀) = wβ := hσ
    rw [hσ', hwβ_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ.pos]
  have hnorm_other : ∀ i, i ≠ i₀ → ‖ι (σ (w i))‖ = 1 := by
    intro i hne
    have hmem_i : ι (σ (w i)) ∈ P.rootSet ℂ := by
      rw [← himg]; exact ⟨σ (w i), smul_mem_rootSet σ (hw_mem i), rfl⟩
    have hne_β : ι (σ (w i)) ≠ (β : ℂ) := by
      intro heq
      have h1 : w i = w i₀ := σ.injective (hι_inj (heq.trans (hwβ_eq.symm.trans
        (congrArg ι hσ.symm))))
      exact hne (salemUnitRoot_injective hβ ((hw_eq i).symm.trans ((congrArg ι h1).trans
        (hw_eq i₀))))
    have hne_inv : ι (σ (w i)) ≠ (β : ℂ)⁻¹ := by
      intro heq
      have hmul1 : ι (σ (w i) * σ (w i₀)) = 1 := by
        have hσ' : σ (w i₀) = wβ := hσ
        rw [map_mul, heq, hσ', hwβ_eq, inv_mul_cancel₀ (by exact_mod_cast hβ.pos.ne')]
      have hmulK : w i * w i₀ = 1 := by
        apply σ.injective; apply hι_inj; rw [map_mul, hmul1, map_one, map_one]
      have hmulC : salemUnitRoot β i * salemUnitRoot β i₀ = 1 := by
        rw [← hw_eq i, ← hw_eq i₀, ← map_mul, hmulK, map_one]
      exact salemUnitRoot_ne_inv hβ i i₀ (eq_inv_of_mul_eq_one_left hmulC)
    exact le_antisymm (hβ.norm_le_one hmem_i hne_β)
      (hβ.one_le_norm_of_mem_rootSet_minpoly_of_ne_inv hmem_i hne_inv)
  have hβ_pow : β ^ k i₀ = 1 := by
    rw [← hnorm_i₀, ← hnorm_prod]; symm
    refine Finset.prod_eq_single i₀ (fun i _ hne ↦ ?_)
      (fun hnot ↦ (hnot (Finset.mem_univ i₀)).elim)
    rw [hnorm_other i hne, one_zpow]
  exact hi₀ ((zpow_eq_one_iff_right₀ hβ.pos.le hβ.one_lt.ne').mp hβ_pow)

/-- Sign-relaxed multiplicative independence: if $(\prod_i \zeta_i^{k_i})^2 = 1$, then $k = 0$. -/
theorem salem_unit_roots_pow_sq_eq_one_imp {β : ℝ} (hβ : β.IsSalem)
    {k : Fin ((minpoly ℤ β).natDegree / 2 - 1) → ℤ}
    (hk : (∏ i, salemUnitRoot β i ^ k i) ^ 2 = 1) : k = 0 := by
  have h2 : ∏ i, salemUnitRoot β i ^ (2 * k i) = 1 := by
    calc ∏ i, salemUnitRoot β i ^ (2 * k i)
        = ∏ i, (salemUnitRoot β i ^ k i) ^ (2 : ℤ) :=
          Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm, zpow_mul]
      _ = (∏ i, salemUnitRoot β i ^ k i) ^ 2 := by rw [← Finset.prod_pow]; rfl
      _ = 1 := hk
  ext i
  have hi : 2 * k i = 0 := congrFun (salem_unit_roots_multiplicatively_independent hβ h2) i
  simp only [Pi.zero_apply]; omega

/-- **$\mathbb{Q}$-linear independence of Salem conjugate angles (`\cite{DubJan:20}`)**:
$1, \theta_1 / \pi, \dots, \theta_{d-1} / \pi$ are linearly independent over $\mathbb{Q}$. -/
theorem salem_angles_linearIndependent_rat {β : ℝ} (hβ : β.IsSalem)
    {q₀ : ℚ} {q : Fin ((minpoly ℤ β).natDegree / 2 - 1) → ℚ}
    (hq : (q₀ : ℝ) + ∑ i, (q i : ℝ) * (salemTheta β i / Real.pi) = 0) :
    q₀ = 0 ∧ q = 0 := by
  set N : ℕ := q₀.den * ∏ i, (q i).den
  have hN_ne : (N : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos q₀.den_pos (Finset.prod_pos fun i _ ↦ (q i).den_pos)).ne'
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℤ, (m₀ : ℝ) = (N : ℝ) * (q₀ : ℝ) :=
    ⟨q₀.num * ↑(∏ i, (q i).den), by
      have hden : (N : ℝ) = (q₀.den : ℝ) * ((∏ i, (q i).den : ℕ) : ℝ) := by simp [N]
      rw [hden, Rat.cast_def]; push_cast; field_simp [Nat.cast_ne_zero.mpr q₀.den_pos.ne']⟩
  have hq_int : ∀ i, ∃ ki : ℤ, (ki : ℝ) = 2 * (N : ℝ) * (q i : ℝ) := fun i ↦ by
    obtain ⟨P, hP⟩ := Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ i)
    refine ⟨2 * (q₀.den : ℤ) * (P : ℤ) * (q i).num, ?_⟩
    have hN_eq : (N : ℝ) = (q₀.den : ℝ) * ((q i).den : ℝ) * (P : ℝ) := by
      have : N = q₀.den * ((q i).den * P) := by rw [← hP]
      rw [this]; push_cast; ring
    rw [hN_eq, Rat.cast_def]; push_cast; field_simp [Nat.cast_ne_zero.mpr (q i).den_pos.ne']
  choose k hk using hq_int
  have hangle : (2 * (m₀ : ℝ) * Real.pi) + ∑ i, (k i : ℝ) * salemTheta β i = 0 := by
    have hmul := congrArg (fun x : ℝ ↦ 2 * (N : ℝ) * Real.pi * x) hq
    rw [mul_zero, mul_add, Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦
      show 2 * (N : ℝ) * Real.pi * ((q i : ℝ) * (salemTheta β i / Real.pi)) =
        (k i : ℝ) * salemTheta β i by rw [hk i]; field_simp [Real.pi_ne_zero],
      show 2 * (N : ℝ) * Real.pi * (q₀ : ℝ) = 2 * (m₀ : ℝ) * Real.pi by rw [hm₀]; ring] at hmul
    exact hmul
  have hexp1 : ∏ i, salemUnitRoot β i ^ k i = 1 := by
    have h0 : Complex.exp
        (((2 * (m₀ : ℝ) * Real.pi + ∑ i, (k i : ℝ) * salemTheta β i : ℝ) : ℂ) * Complex.I) =
        1 := by rw [hangle, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    push_cast at h0
    have h2pi : Complex.exp (2 * ((m₀ : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I) = 1 := by
      rw [show 2 * ((m₀ : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I =
          (m₀ : ℤ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [add_mul, Complex.exp_add, h2pi, one_mul, Finset.sum_mul, Complex.exp_sum] at h0
    refine (Finset.prod_congr rfl fun i _ ↦ ?_).symm.trans h0
    unfold salemUnitRoot; rw [← Complex.exp_int_mul]; congr 1; ring
  have hk0 : k = 0 := salem_unit_roots_multiplicatively_independent hβ hexp1
  have hq_zero : q = 0 := by
    ext i
    have hki : (k i : ℝ) = 0 := by rw [hk0]; simp
    rw [hk i] at hki
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hki).resolve_left (mul_ne_zero two_ne_zero hN_ne))
  have hq₀_zero : q₀ = 0 := by
    rw [hq_zero] at hq
    change (q₀ : ℝ) + ∑ i, ((0 : ℚ) : ℝ) * (salemTheta β i / Real.pi) = 0 at hq
    simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at hq
    exact Rat.cast_eq_zero.mp hq
  exact ⟨hq₀_zero, hq_zero⟩

end DubickasJankauskas

section SalemPowers

private lemma rootSet_minpoly_pow_image {β : ℝ} (hβ : IsIntegral ℤ β) (m : ℕ) :
    (minpoly ℚ (β ^ m)).rootSet ℂ = (fun z : ℂ ↦ z ^ m) '' (minpoly ℚ β).rootSet ℂ := by
  set P := minpoly ℚ β
  set Q := minpoly ℚ (β ^ m)
  have hP_irr : Irreducible P := minpoly.irreducible hβ.tower_top
  have hQ_irr : Irreducible Q := minpoly.irreducible (hβ.pow m).tower_top
  let L := (P * Q).SplittingField
  let ι : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hι_inj : Function.Injective ι := RingHom.injective ι.toRingHom
  have hPQ_ne : ((P * Q).map (algebraMap ℚ L)) ≠ 0 :=
    Polynomial.map_ne_zero (mul_ne_zero hP_irr.ne_zero hQ_irr.ne_zero)
  have hPQ_sp : ((P * Q).map (algebraMap ℚ L)).Splits := SplittingField.splits (P * Q)
  have himgP : ι '' P.rootSet L = P.rootSet ℂ :=
    (hPQ_sp.of_dvd hPQ_ne (Polynomial.map_dvd _ (dvd_mul_right P Q))).image_rootSet ι
  have himgQ : ι '' Q.rootSet L = Q.rootSet ℂ :=
    (hPQ_sp.of_dvd hPQ_ne (Polynomial.map_dvd _ (dvd_mul_left Q P))).image_rootSet ι
  have hβ_mem : (β : ℂ) ∈ P.rootSet ℂ :=
    ofReal_mem_rootSet_minpoly hβ.tower_top.isAlgebraic
  rw [← himgP] at hβ_mem
  obtain ⟨uβ, huβ_mem, huβ_eq⟩ := hβ_mem
  have hmin_uβ_pow : minpoly ℚ (uβ ^ m) = Q := by
    have hmp := minpoly.algHom_eq (A := ℚ) ι hι_inj (uβ ^ m)
    rw [map_pow, huβ_eq, ← Complex.ofReal_pow, minpoly_rat_ofReal] at hmp; exact hmp.symm
  ext w; constructor
  · intro hw; rw [← himgQ] at hw; obtain ⟨uw, huw_mem, huw_eq⟩ := hw
    have hmin_uw : minpoly ℚ uw = Q :=
      (minpoly.eq_of_irreducible_of_monic hQ_irr (aeval_eq_zero_of_mem_rootSet huw_mem)
        (minpoly.monic (hβ.pow m).tower_top)).symm
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).mp (hmin_uw.trans hmin_uβ_pow.symm)
    refine ⟨ι (σ uβ), by rw [← himgP]; exact ⟨σ uβ, smul_mem_rootSet σ huβ_mem, rfl⟩, ?_⟩
    dsimp only; have hσ' : σ uβ ^ m = uw := by rw [← map_pow]; exact hσ
    rw [← map_pow, hσ', huw_eq]
  · rintro ⟨z, hz, rfl⟩; rw [← himgP] at hz; obtain ⟨uz, huz_mem, huz_eq⟩ := hz
    have hmin_uz : minpoly ℚ uz = minpoly ℚ uβ :=
      (minpoly.eq_of_irreducible_of_monic hP_irr (aeval_eq_zero_of_mem_rootSet huz_mem)
        (minpoly.monic hβ.tower_top)).symm.trans
        (minpoly.eq_of_irreducible_of_monic hP_irr (aeval_eq_zero_of_mem_rootSet huβ_mem)
          (minpoly.monic hβ.tower_top))
    obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).mp hmin_uz
    have hτ' : τ uβ = uz := hτ
    have hτ_pow : τ (uβ ^ m) = uz ^ m := by rw [map_pow, hτ']
    have hmin_uz_pow : minpoly ℚ (uz ^ m) = Q :=
      ((Normal.minpoly_eq_iff_mem_orbit L).mpr ⟨τ, hτ_pow⟩).trans hmin_uβ_pow
    rw [← himgQ]; refine ⟨uz ^ m, ?_, by rw [map_pow, huz_eq]⟩
    rw [(minpoly.monic (hβ.pow m).tower_top).mem_rootSet]
    have h0 : aeval (uz ^ m) (minpoly ℚ (uz ^ m)) = 0 := minpoly.aeval ℚ (uz ^ m)
    rwa [hmin_uz_pow] at h0

private def singleZ {n : ℕ} (a : Fin n) (c : ℤ) (r : Fin n) : ℤ := if r = a then c else 0

private lemma singleZ_self {n : ℕ} (a : Fin n) (c : ℤ) : singleZ a c a = c :=
  ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

private lemma singleZ_of_ne {n : ℕ} (a : Fin n) (c : ℤ) {r : Fin n} (hr : r ≠ a) :
    singleZ a c r = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (hr h).elim

private lemma prod_zpow_singleZ {n : ℕ} (f : Fin n → ℂ) (a : Fin n) (c : ℤ) :
    ∏ r : Fin n, f r ^ singleZ a c r = f a ^ c := by
  rw [Finset.prod_eq_single (M := ℂ) (f := fun r : Fin n ↦ f r ^ singleZ a c r) a
    (fun r _ hr ↦ by rw [singleZ_of_ne a c hr, zpow_zero])
    (fun hnot ↦ (hnot (Finset.mem_univ a)).elim), singleZ_self]

/-- Every positive integer power $\beta^m$ ($m \ge 1$) of a Salem number $\beta$ is a
Salem number. -/
theorem isSalem_pow {β : ℝ} (hβ : β.IsSalem) {m : ℕ} (hm : 1 ≤ m) : (β ^ m).IsSalem := by
  have hm0 : m ≠ 0 := by omega
  refine ⟨one_lt_pow₀ hβ.one_lt hm0, ⟨hβ.isIntegral.pow m, fun w hw hne ↦ ?_⟩, ?_⟩
  · rw [rootSet_minpoly_pow_image hβ.isIntegral m] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hzb : z ≠ (β : ℂ) := by rintro rfl; exact hne (Complex.ofReal_pow β m).symm
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) (hβ.norm_le_one hz hzb)
  · have hd2 := two_le_half_natDegree_minpoly_int hβ
    let i₀ : Fin ((minpoly ℤ β).natDegree / 2 - 1) := ⟨0, by omega⟩
    refine ⟨salemUnitRoot β i₀ ^ m, ?_, by rw [norm_pow, norm_salemUnitRoot, one_pow]⟩
    rw [rootSet_minpoly_pow_image hβ.isIntegral m]
    exact ⟨salemUnitRoot β i₀, salemUnitRoot_mem_rootSet hβ i₀, rfl⟩

/-- $\deg(\mathrm{minpoly}\ \mathbb{Z}\ (\beta^m)) = \deg(\mathrm{minpoly}\ \mathbb{Z}\ \beta)$
for every $m \ge 1$. -/
theorem natDegree_minpoly_int_pow {β : ℝ} (hβ : β.IsSalem) {m : ℕ} (hm : 1 ≤ m) :
    (minpoly ℤ (β ^ m)).natDegree = (minpoly ℤ β).natDegree := by
  set d := (minpoly ℤ β).natDegree / 2
  have hm0 : m ≠ 0 := by omega
  have hne0 : ∀ r, salemUnitRoot β r ≠ 0 := fun r ↦ by
    unfold salemUnitRoot; exact Complex.exp_ne_zero _
  rw [← (hβ.isIntegral.pow m).natDegree_minpoly_rat_eq, natDegree_minpoly_int_eq_two_mul hβ]
  set P := minpoly ℚ β
  set Q := minpoly ℚ (β ^ m)
  have hQ_card : Fintype.card (Q.rootSet ℂ) = Q.natDegree :=
    card_rootSet_eq_natDegree
      (Irreducible.separable (minpoly.irreducible (hβ.isIntegral.pow m).tower_top))
      (IsAlgClosed.splits (Q.map (algebraMap ℚ ℂ)))
  have hP_card : Fintype.card (P.rootSet ℂ) = 2 * d := by
    rw [card_rootSet_eq_natDegree
        (Irreducible.separable (minpoly.irreducible hβ.isIntegral.tower_top))
        (IsAlgClosed.splits (P.map (algebraMap ℚ ℂ))),
      hβ.isIntegral.natDegree_minpoly_rat_eq, natDegree_minpoly_int_eq_two_mul hβ]
  have hle : Q.natDegree ≤ 2 * d := by
    rw [← hQ_card, ← hP_card, ← Set.toFinset_card, ← Set.toFinset_card]
    refine (Finset.card_le_card (t := (P.rootSet ℂ).toFinset.image (fun z : ℂ ↦ z ^ m))
      fun w hw ↦ ?_).trans Finset.card_image_le
    rw [Set.mem_toFinset, rootSet_minpoly_pow_image hβ.isIntegral m] at hw
    obtain ⟨z, hz, rfl⟩ := hw; exact Finset.mem_image.mpr ⟨z, Set.mem_toFinset.mpr hz, rfl⟩
  let U1 : Finset ℂ := (Finset.univ : Finset (Fin (d - 1))).image (fun i ↦ salemUnitRoot β i ^ m)
  let U2 : Finset ℂ :=
    (Finset.univ : Finset (Fin (d - 1))).image (fun i ↦ (salemUnitRoot β i)⁻¹ ^ m)
  let S : Finset ℂ := insert ((β : ℂ) ^ m) (insert (((β : ℂ)⁻¹) ^ m) (U1 ∪ U2))
  have hS_sub : S ⊆ (Q.rootSet ℂ).toFinset := by
    intro w hw; rw [Set.mem_toFinset, rootSet_minpoly_pow_image hβ.isIntegral m]
    simp only [S, U1, U2, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hw
    rcases hw with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨(β : ℂ), ofReal_mem_rootSet_minpoly hβ.isIntegral.tower_top.isAlgebraic, rfl⟩
    · exact ⟨(β : ℂ)⁻¹, hβ.inv_mem_rootSet_minpoly
        (ofReal_mem_rootSet_minpoly hβ.isIntegral.tower_top.isAlgebraic), rfl⟩
    · exact ⟨salemUnitRoot β i, salemUnitRoot_mem_rootSet hβ i, rfl⟩
    · exact ⟨(salemUnitRoot β i)⁻¹,
        hβ.inv_mem_rootSet_minpoly (salemUnitRoot_mem_rootSet hβ i), rfl⟩
  have hinj1 : ∀ i ∈ (Finset.univ : Finset (Fin (d - 1))),
      ∀ j ∈ (Finset.univ : Finset (Fin (d - 1))),
      salemUnitRoot β i ^ m = salemUnitRoot β j ^ m → i = j := by
    intro i _ j _ hij; by_contra hne
    have hrel : ∏ r : Fin (d - 1),
        salemUnitRoot β r ^ (singleZ i (m : ℤ) r - singleZ j (m : ℤ) r) = 1 := by
      simp only [zpow_sub₀ (hne0 _), Finset.prod_div_distrib, prod_zpow_singleZ, zpow_natCast]
      rw [hij, div_self (pow_ne_zero m (hne0 j))]
    have h0 := congrFun (salem_unit_roots_multiplicatively_independent hβ hrel) i
    rw [Pi.zero_apply, singleZ_self, singleZ_of_ne j (m : ℤ) (r := i) hne, sub_zero] at h0
    exact hm0 (Int.natCast_eq_zero.mp h0)
  have hinj2 : ∀ i ∈ (Finset.univ : Finset (Fin (d - 1))),
      ∀ j ∈ (Finset.univ : Finset (Fin (d - 1))),
      (salemUnitRoot β i)⁻¹ ^ m = (salemUnitRoot β j)⁻¹ ^ m → i = j :=
    fun i hi j hj hij ↦ hinj1 i hi j hj (inv_injective (by rw [← inv_pow, ← inv_pow]; exact hij))
  have hdisj : Disjoint U1 U2 := by
    rw [Finset.disjoint_left]; rintro _ hi hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hj
    have hrel : ∏ r : Fin (d - 1),
        salemUnitRoot β r ^ (singleZ i (m : ℤ) r + singleZ j (m : ℤ) r) = 1 := by
      simp only [zpow_add₀ (hne0 _), Finset.prod_mul_distrib, prod_zpow_singleZ, zpow_natCast]
      rw [← heq, inv_pow, inv_mul_cancel₀ (pow_ne_zero m (hne0 j))]
    have h0 := congrFun (salem_unit_roots_multiplicatively_independent hβ hrel) i
    rw [Pi.zero_apply, singleZ_self] at h0
    by_cases hij : i = j
    · subst hij; rw [singleZ_self] at h0; omega
    · rw [singleZ_of_ne j (m : ℤ) (r := i) hij, add_zero] at h0
      exact hm0 (Int.natCast_eq_zero.mp h0)
  have hnorm_ge1 : ∀ w ∈ U1 ∪ U2, ‖w‖ = 1 := by
    intro w hw; rcases Finset.mem_union.mp hw with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; rw [norm_pow, norm_salemUnitRoot, one_pow]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      rw [norm_pow, norm_inv, norm_salemUnitRoot, inv_one, one_pow]
  have hβ_norm : 1 < ‖(β : ℂ) ^ m‖ := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ.pos]
    exact one_lt_pow₀ hβ.one_lt hm0
  have hβinv_norm : ‖((β : ℂ)⁻¹) ^ m‖ < 1 := by
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ.pos]
    exact pow_lt_one₀ (inv_nonneg.mpr hβ.pos.le) (inv_lt_one_of_one_lt₀ hβ.one_lt) hm0
  have hS_card : S.card = 2 * d := by
    have hnot1 : (β : ℂ) ^ m ∉ insert (((β : ℂ)⁻¹) ^ m) (U1 ∪ U2) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h ↦ by linarith [congrArg Norm.norm h], fun h ↦ by linarith [hnorm_ge1 _ h]⟩
    have hnot2 : ((β : ℂ)⁻¹) ^ m ∉ U1 ∪ U2 := fun h ↦ by linarith [hnorm_ge1 _ h]
    dsimp only [S]
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
      Finset.card_image_of_injOn hinj2, Finset.card_fin]
    have hd2 := two_le_half_natDegree_minpoly_int hβ; omega
  have hge : 2 * d ≤ Q.natDegree := by
    rw [← hQ_card, ← Set.toFinset_card, ← hS_card]; exact Finset.card_le_card hS_sub
  omega

/-- Folded unit-circle conjugate angles $\phi_i \in (0, \pi)$ of $\beta^m$ ($m \ge 1$) with
$\cos \phi_i = \cos(m \theta_i)$. -/
theorem salem_pow_unit_conjugates {β : ℝ} (hβ : β.IsSalem) {m : ℕ} (hm : 1 ≤ m)
    (i : Fin ((minpoly ℤ β).natDegree / 2 - 1)) :
    ∃! φ : ℝ, φ ∈ Set.Ioo 0 Real.pi ∧
      Real.cos φ = Real.cos ((m : ℝ) * salemTheta β i) ∧
      Complex.exp (φ * Complex.I) ∈ (minpoly ℚ (β ^ m)).rootSet ℂ ∧
      (Complex.exp (φ * Complex.I) = salemUnitRoot β i ^ m ∨
        Complex.exp (φ * Complex.I) = (salemUnitRoot β i ^ m)⁻¹) ∧
      aeval (2 * Real.cos φ) (salemTracePoly (β ^ m)) = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hβm : (β ^ m).IsSalem := isSalem_pow hβ hm
  set z : ℂ := salemUnitRoot β i ^ m
  have hz_exp : z = Complex.exp ((((m : ℝ) * salemTheta β i : ℝ) : ℂ) * Complex.I) := by
    rw [show z = salemUnitRoot β i ^ m from rfl, salemUnitRoot, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hz_re : z.re = Real.cos ((m : ℝ) * salemTheta β i) := by
    rw [hz_exp, Complex.exp_ofReal_mul_I_re]
  have hz_im : z.im = Real.sin ((m : ℝ) * salemTheta β i) := by
    rw [hz_exp, Complex.exp_ofReal_mul_I_im]
  have hz_norm : ‖z‖ = 1 := by
    rw [show z = salemUnitRoot β i ^ m from rfl, norm_pow, norm_salemUnitRoot, one_pow]
  have hz_im_ne : z.im ≠ 0 := by
    intro him0
    have hsq1 : z.re ^ 2 = 1 := by
      have h1 := Complex.normSq_apply z
      rw [Complex.normSq_eq_norm_sq, hz_norm, one_pow, him0] at h1; linarith
    have hz_sq : z ^ 2 = 1 := by
      apply Complex.ext
      · simp only [sq, Complex.mul_re, him0, mul_zero, sub_zero, Complex.one_re]
        simpa [sq] using hsq1
      · simp [sq, him0]
    have hrel : ∏ r : Fin ((minpoly ℤ β).natDegree / 2 - 1),
        salemUnitRoot β r ^ singleZ i (2 * (m : ℤ)) r = 1 := by
      rw [prod_zpow_singleZ, mul_comm (2 : ℤ), zpow_mul, zpow_two, ← sq, zpow_natCast]
      exact hz_sq
    have h0 : 2 * (m : ℤ) = 0 := by
      simpa [singleZ] using congrFun (salem_unit_roots_multiplicatively_independent hβ hrel) i
    omega
  have hcos_lt : -1 < Real.cos ((m : ℝ) * salemTheta β i) ∧
      Real.cos ((m : ℝ) * salemTheta β i) < 1 := by
    have h1 := Real.sin_sq_add_cos_sq ((m : ℝ) * salemTheta β i)
    rw [← hz_im] at h1
    have hsq := sq_pos_of_ne_zero hz_im_ne
    exact ⟨by nlinarith [sq_nonneg (Real.cos ((m : ℝ) * salemTheta β i) + 1)],
      by nlinarith [sq_nonneg (Real.cos ((m : ℝ) * salemTheta β i) - 1)]⟩
  set φ : ℝ := Real.arccos (Real.cos ((m : ℝ) * salemTheta β i))
  have hφ_Ioo : φ ∈ Set.Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.mpr hcos_lt.2, Real.arccos_lt_pi.mpr hcos_lt.1⟩
  have hφ_cos : Real.cos φ = Real.cos ((m : ℝ) * salemTheta β i) :=
    Real.cos_arccos hcos_lt.1.le hcos_lt.2.le
  have hsin_sq : Real.sin φ ^ 2 = Real.sin ((m : ℝ) * salemTheta β i) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq φ
    have h2 := Real.sin_sq_add_cos_sq ((m : ℝ) * salemTheta β i)
    rw [hφ_cos] at h1; linarith
  have hor : Complex.exp (φ * Complex.I) = z ∨ Complex.exp (φ * Complex.I) = z⁻¹ := by
    have hinv_z :
        z⁻¹ = Complex.exp (((-((m : ℝ) * salemTheta β i) : ℝ) : ℂ) * Complex.I) := by
      rw [hz_exp, ← Complex.exp_neg]; push_cast; ring_nf
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hsin_eq | hsin_neg
    · left; exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, hz_re, hφ_cos])
        (by rw [Complex.exp_ofReal_mul_I_im, hz_im, hsin_eq])
    · right; exact Complex.ext
        (by rw [Complex.exp_ofReal_mul_I_re, hinv_z, Complex.exp_ofReal_mul_I_re,
          Real.cos_neg, hφ_cos])
        (by rw [Complex.exp_ofReal_mul_I_im, hinv_z, Complex.exp_ofReal_mul_I_im,
          Real.sin_neg, hsin_neg])
  have hz_mem : z ∈ (minpoly ℚ (β ^ m)).rootSet ℂ := by
    rw [rootSet_minpoly_pow_image hβ.isIntegral m]
    exact ⟨salemUnitRoot β i, salemUnitRoot_mem_rootSet hβ i, rfl⟩
  have hexp_mem : Complex.exp (φ * Complex.I) ∈ (minpoly ℚ (β ^ m)).rootSet ℂ := by
    rcases hor with heq | heq
    · rwa [heq]
    · rw [heq]; exact hβm.inv_mem_rootSet_minpoly hz_mem
  have htrace_root : aeval (2 * Real.cos φ) (salemTracePoly (β ^ m)) = 0 := by
    refine (algebraMap ℝ ℂ).injective ?_
    rw [map_zero]
    have h1 : (algebraMap ℝ ℂ) (aeval (2 * Real.cos φ) (salemTracePoly (β ^ m))) =
        aeval ((2 * Real.cos φ : ℝ) : ℂ) (salemTracePoly (β ^ m)) := by
      simpa using (aeval_algebraMap_apply ℂ (2 * Real.cos φ) (salemTracePoly (β ^ m))).symm
    have hcoe : ((2 * Real.cos φ : ℝ) : ℂ) =
        Complex.exp (φ * Complex.I) + (Complex.exp (φ * Complex.I))⁻¹ := by
      have hinv : (Complex.exp (φ * Complex.I))⁻¹ = Complex.exp (-(φ : ℂ) * Complex.I) := by
        rw [← Complex.exp_neg]; ring_nf
      rw [hinv, Complex.exp_ofReal_mul_I, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I,
        Real.cos_neg, Real.sin_neg]; push_cast; ring
    rw [h1, aeval_salemTracePoly_eq_zero_iff hβm (Complex.exp_ne_zero _) hcoe.symm,
      ← (minpoly.monic hβm.isIntegral).mem_rootSet, ← hβm.isIntegral.rootSet_minpoly_rat_eq]
    exact hexp_mem
  refine ⟨φ, ⟨hφ_Ioo, hφ_cos, hexp_mem, hor, htrace_root⟩, ?_⟩
  rintro ψ ⟨hψ_Ioo, hψ_cos, _, _, _⟩
  exact (Real.arccos_eq_of_eq_cos hψ_Ioo.1.le hψ_Ioo.2.le hψ_cos.symm).symm

end SalemPowers

end Papers.arxiv_2206_06675
