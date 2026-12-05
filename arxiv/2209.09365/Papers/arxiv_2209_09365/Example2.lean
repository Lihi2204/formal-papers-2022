module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renat Gontsov, Irina Goryuchkina, Alberto
   Lastra, "Small divisors in the problem of the convergence of generalized power series
   solutions of $q$-difference equations", arXiv:2209.09365, https://arxiv.org/abs/2209.09365.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2209_09365.Defs
public import Papers.arxiv_2209_09365.Majorant
public import Papers.arxiv_2209_09365.LiftGFPS
public import Papers.arxiv_2209_09365.Reduction
public import Papers.arxiv_2209_09365.MainTheorems
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.NumberTheory.Transcendental.Liouville.Basic

/-!
# Example 2: Convergence of a Two-Parameter Family for a $q$-Painlevé III Analogue

This module formalizes Example 2 of R. Gontsov, I. Goryuchkina, and A. Lastra,
*Small divisors in the problem of the convergence of generalized power series solutions of
$q$-difference equations* (`arXiv:2209.09365`, Section 3): the $q$-difference equation
$y\,\sigma^2 y - (\sigma y)^2 - z^2 y^4 - z^2 = 0$ with $q = e^{2\pi\mathrm{i}\omega}$, its
unique two-parameter formal solution family parametrized by $c_{0,0} \neq 0$ and
$-1 < \mathrm{Re}\,r < 1$, unit-circle placement of $q^{2 \pm 2r}$, and polydisc/sector
convergence via Theorem 1 under the Diophantine condition (including algebraic irrational $\omega$
with $\mathrm{Im}\,r \neq 0$). All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2209_09365

open Complex Polynomial MvPolynomial

public section

/-! ### Definitions for Example 2 -/

/-- The unit-modulus base parameter $q = e^{2\pi\mathrm{i}\omega}$ of Example 2. -/
noncomputable def ex2Q (ω : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * (ω : ℂ))
theorem ex2Q_def (ω : ℝ) : ex2Q ω = Complex.exp (2 * Real.pi * I * (ω : ℂ)) := by rfl

/-- The $q$-Painlevé III analogue $y\,\sigma^2 y - (\sigma y)^2 - z^2 y^4 - z^2 = 0$. -/
noncomputable def ex2F : MvPolynomial (Option (Fin 3)) ℂ :=
  MvPolynomial.X (some 0) * MvPolynomial.X (some 2) - MvPolynomial.X (some 1) ^ 2 -
    MvPolynomial.X none ^ 2 * MvPolynomial.X (some 0) ^ 4 - MvPolynomial.X none ^ 2
theorem ex2F_def :
    ex2F = MvPolynomial.X (some 0) * MvPolynomial.X (some 2) - MvPolynomial.X (some 1) ^ 2 -
      MvPolynomial.X none ^ 2 * MvPolynomial.X (some 0) ^ 4 - MvPolynomial.X none ^ 2 := by rfl

/-- The exponent pair $(\alpha_1, \alpha_2) = (2 - 2r, 2 + 2r)$ of Example 2. -/
def ex2Alpha (r : ℂ) : Fin 2 → ℂ := ![2 - 2 * r, 2 + 2 * r]
theorem ex2Alpha_def (r : ℂ) : ex2Alpha r = ![2 - 2 * r, 2 + 2 * r] := by rfl
@[simp] theorem ex2Alpha_zero (r : ℂ) : ex2Alpha r 0 = 2 - 2 * r := by rw [ex2Alpha_def]; rfl
@[simp] theorem ex2Alpha_one (r : ℂ) : ex2Alpha r 1 = 2 + 2 * r := by rw [ex2Alpha_def]; rfl

/-- Both exponents $2 - 2r$ and $2 + 2r$ have positive real part for $-1 < \mathrm{Re}\,r < 1$. -/
theorem ex2Alpha_re_pos {r : ℂ} (hr : -1 < r.re ∧ r.re < 1) (i : Fin 2) :
    0 < (ex2Alpha r i).re := by fin_cases i <;> simp <;> linarith

/-- The linearized polynomial $L(\xi) = c_{0,0}(\xi - q^r)^2$ of Example 2. -/
noncomputable def ex2L (q c00 r : ℂ) : Polynomial ℂ :=
  Polynomial.C c00 * (Polynomial.X - Polynomial.C (qPow q r)) ^ 2
theorem ex2L_def (q c00 r : ℂ) :
    ex2L q c00 r = Polynomial.C c00 * (Polynomial.X - Polynomial.C (qPow q r)) ^ 2 := by rfl

/-- $\deg L = 2$ whenever $c_{0,0} \neq 0$. -/
theorem ex2L_natDegree {q c00 r : ℂ} (hc : c00 ≠ 0) : (ex2L q c00 r).natDegree = 2 := by
  rw [ex2L_def, Polynomial.natDegree_C_mul hc, (Polynomial.monic_X_sub_C _).natDegree_pow,
    Polynomial.natDegree_X_sub_C, mul_one]

/-- $L(0) \neq 0$ whenever $c_{0,0} \neq 0$. -/
theorem ex2L_eval_zero_ne {q c00 r : ℂ} (hc : c00 ≠ 0) : (ex2L q c00 r).eval 0 ≠ 0 := by
  simp only [ex2L_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, zero_sub]
  exact mul_ne_zero hc (pow_ne_zero 2 (neg_ne_zero.mpr (qPow_ne_zero q r)))

/-- The unique root of `ex2L q c00 r` (for $c_{0,0} \neq 0$) is $q^r$. -/
theorem ex2L_root_iff {q c00 r : ℂ} (hc : c00 ≠ 0) (a : ℂ) :
    (ex2L q c00 r).eval a = 0 ↔ a = qPow q r := by simp [ex2L_def, hc, sub_eq_zero]

/-- The reduced right-hand side polynomial $-q^{2r}(u_0 u_2 - u_1^2) + z_1 + z_2(c_{0,0}+u_0)^4$. -/
noncomputable def ex2ReducedPoly (q c00 r : ℂ) : MvPolynomial (Sum (Fin 2) (Fin 3)) ℂ :=
  -MvPolynomial.C (qPow q (2 * r)) *
      (MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 2) - MvPolynomial.X (Sum.inr 1) ^ 2) +
    MvPolynomial.X (Sum.inl 0) +
    MvPolynomial.X (Sum.inl 1) * (MvPolynomial.C c00 + MvPolynomial.X (Sum.inr 0)) ^ 4
theorem ex2ReducedPoly_def (q c00 r : ℂ) :
    ex2ReducedPoly q c00 r = -MvPolynomial.C (qPow q (2 * r)) *
        (MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 2) - MvPolynomial.X (Sum.inr 1) ^ 2) +
      MvPolynomial.X (Sum.inl 0) +
      MvPolynomial.X (Sum.inl 1) * (MvPolynomial.C c00 + MvPolynomial.X (Sum.inr 0)) ^ 4 := by rfl

/-- Admissibility of `ex2ReducedPoly q c00 r`. -/
theorem ex2ReducedPoly_admissible (q c00 r : ℂ) :
    IsAdmissibleReducedPoly (ex2ReducedPoly q c00 r) := by
  rw [isAdmissibleReducedPoly_iff]; intro d hd; by_contra h; push Not at h
  obtain ⟨hz0, hu_lt⟩ := h
  have hz : ∀ i : Fin 2, d (Sum.inl i) = 0 := fun i => by
    simpa using congr_arg (fun f : Fin 2 →₀ ℕ => f i) hz0
  refine (MvPolynomial.mem_support_iff.mp hd) ?_
  change (MvPolynomial.lcoeff ℂ d) (ex2ReducedPoly q c00 r) = 0
  rw [ex2ReducedPoly_def, map_add, map_add, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply,
    MvPolynomial.lcoeff_apply, MvPolynomial.coeff_X, MvPolynomial.coeff_X_mul']
  have h1 : Finsupp.single (Sum.inl (0 : Fin 2) : Sum (Fin 2) (Fin 3)) 1 ≠ d := fun heq => by
    have := congr_arg (fun f : Sum (Fin 2) (Fin 3) →₀ ℕ => f (Sum.inl 0)) heq; simp [hz 0] at this
  have h02 : Finsupp.single (Sum.inr (0 : Fin 3) : Sum (Fin 2) (Fin 3)) 1 +
      Finsupp.single (Sum.inr (2 : Fin 3) : Sum (Fin 2) (Fin 3)) 1 ≠ d := fun heq => by
    have : multiDeg (uPart d) = 2 := by rw [← heq, multiDeg_eq_sum, Fin.sum_univ_three]; simp
    omega
  have h11 : Finsupp.single (Sum.inr (1 : Fin 3) : Sum (Fin 2) (Fin 3)) 2 ≠ d := fun heq => by
    have : multiDeg (uPart d) = 2 := by rw [← heq, multiDeg_eq_sum, Fin.sum_univ_three]; simp
    omega
  have hquad : (-MvPolynomial.C (qPow q (2 * r)) *
      (MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 2) - MvPolynomial.X (Sum.inr 1) ^ 2 :
        MvPolynomial (Sum (Fin 2) (Fin 3)) ℂ)).coeff d = 0 := by
    rw [← map_neg MvPolynomial.C, MvPolynomial.coeff_C_mul, ← MvPolynomial.lcoeff_apply, map_sub,
      MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply,
      show (MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 2) :
          MvPolynomial (Sum (Fin 2) (Fin 3)) ℂ) =
        MvPolynomial.monomial (Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inr 2) 1) 1 by
        simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial],
      show (MvPolynomial.X (Sum.inr 1) ^ 2 : MvPolynomial (Sum (Fin 2) (Fin 3)) ℂ) =
        MvPolynomial.monomial (Finsupp.single (Sum.inr 1) 2) 1 by
        simp [MvPolynomial.X, MvPolynomial.monomial_pow],
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      ite_eq_right_iff.mpr fun heq => (h02 heq).elim,
      ite_eq_right_iff.mpr fun heq => (h11 heq).elim, sub_self, mul_zero]
  rw [hquad]; simp [h1, hz 1]

/-! ### Exact Taylor Remainder Identity and Semigroup Membership -/

private lemma ex2L_coeff_zero (q c00 r : ℂ) : (ex2L q c00 r).coeff 0 = c00 * qPow q r ^ 2 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ex2L_def]; simp

private lemma ex2L_expand (q c00 r : ℂ) :
    ex2L q c00 r = Polynomial.C c00 * (Polynomial.X ^ 2 -
      Polynomial.C (2 * qPow q r) * Polynomial.X + Polynomial.C (qPow q r ^ 2)) := by
  rw [ex2L_def]; congr 1; simp [sub_sq, map_mul, map_pow, map_ofNat]; ring

private lemma ex2L_coeff_one (q c00 r : ℂ) : (ex2L q c00 r).coeff 1 = -2 * c00 * qPow q r := by
  rw [ex2L_expand]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num; ring

private lemma ex2L_coeff_two (q c00 r : ℂ) : (ex2L q c00 r).coeff 2 = c00 := by
  rw [ex2L_expand]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num

private lemma dilatationPow_smul_zPow (q c00 r : ℂ) (k : ℕ) :
    dilatationPow q k (c00 • zPow r) = HahnSeries.C (c00 * qPow q r ^ k) * zPow r := by
  ext e; rw [dilatationPow_coeff, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul, zPow_def, HahnSeries.coeff_single]
  split_ifs with h; · subst h; rw [ofExpKey_toExpKey]; ring
  · simp

private lemma ex2_taylorRemainder_poly_eq (q c00 r : ℂ) :
    taylorRemainder ex2F q (c00 • zPow r) r r (ex2L q c00 r) =
      MvPolynomial.aeval (Sum.elim (fun i : Fin 2 => MvPolynomial.C (zPow (ex2Alpha r i)))
        (fun k : Fin 3 => MvPolynomial.X k)) (ex2ReducedPoly q c00 r) := by
  have hq2 : qPow q r ^ 2 = qPow q (2 * r) := by rw [← qPow_nat_mul]; norm_num
  have hz_cancel : zPow (-(r + r)) * (zPow r * zPow r) = 1 := by
    rw [← zPow_add, ← zPow_add, neg_add_cancel, zPow_zero]
  have hz_sub : zPow (-(r + r)) * zSeries ^ 2 = zPow (2 - 2 * r) := by
    rw [zSeries_def, sq, ← zPow_add, ← zPow_add]; congr 1; ring
  have hz_add : zPow (-(r + r)) * (zSeries ^ 2 * zPow r ^ 4) = zPow (2 + 2 * r) := by
    rw [zSeries_def, sq, pow_succ, pow_succ, pow_succ, pow_one,
      ← zPow_add, ← zPow_add, ← zPow_add, ← zPow_add, ← zPow_add, ← zPow_add]; congr 1; ring
  have hC_eq : ∀ a : ℂ, (algebraMap ℂ (MvPolynomial (Fin 3) (HahnSeries ExpKey ℂ))) a =
      MvPolynomial.C (HahnSeries.C a) := fun _ => rfl
  rw [taylorRemainder_def, taylorShift_def, ex2F_def, ex2ReducedPoly_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one,
    ex2L_coeff_zero, ex2L_coeff_one, ex2L_coeff_two, map_sub, map_add, map_neg, map_mul, map_pow,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C, Option.elim_some, Option.elim_none,
    Sum.elim_inl, Sum.elim_inr, ex2Alpha_zero, ex2Alpha_one, dilatationPow_smul_zPow, hC_eq]
  let C3 : HahnSeries ExpKey ℂ →+* MvPolynomial (Fin 3) (HahnSeries ExpKey ℂ) := MvPolynomial.C
  have hC2r : C3 (HahnSeries.C (qPow q r)) ^ 2 = C3 (HahnSeries.C (qPow q (2 * r))) := by
    rw [← map_pow, ← map_pow, hq2]
  have hC2 : C3 (HahnSeries.C 2) = 2 := by rw [map_ofNat, map_ofNat]
  have hC1 : C3 (zPow (-(r + r))) * C3 (zPow r) ^ 2 = 1 := by
    rw [← map_pow, ← map_mul, sq, hz_cancel, map_one]
  have hC3 : C3 (zPow (-(r + r))) * C3 zSeries ^ 2 * C3 (zPow r) ^ 4 = C3 (zPow (2 + 2 * r)) := by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, mul_assoc, hz_add]
  have hC4 : C3 (zPow (-(r + r))) * C3 zSeries ^ 2 = C3 (zPow (2 - 2 * r)) := by
    rw [← map_pow, ← map_mul, hz_sub]
  change _ = _; dsimp only [C3] at hC2r hC2 hC1 hC3 hC4; rw [hC2]
  linear_combination -(MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2) * hC2r
    - MvPolynomial.C (HahnSeries.C (qPow q r)) ^ 2 *
      ((MvPolynomial.C (HahnSeries.C c00) + MvPolynomial.X 0) *
        (MvPolynomial.C (HahnSeries.C c00) + MvPolynomial.X 2) -
        (MvPolynomial.C (HahnSeries.C c00) + MvPolynomial.X 1) ^ 2) * hC1 +
    (MvPolynomial.C (HahnSeries.C c00) + MvPolynomial.X 0) ^ 4 * hC3 + hC4

/-- Evaluating the Taylor remainder of `ex2F` at `(ψ, σψ, σ²ψ)` equals `evalGFPSReducedRHS`. -/
theorem ex2_taylorRemainder_eq (q c00 r : ℂ) (ψ : HahnSeries ExpKey ℂ) :
    MvPolynomial.aeval (fun k : Fin 3 => dilatationPow q k.val ψ)
        (taylorRemainder ex2F q (c00 • zPow r) r r (ex2L q c00 r)) =
      evalGFPSReducedRHS q (ex2Alpha r) (ex2ReducedPoly q c00 r) ψ := by
  rw [ex2_taylorRemainder_poly_eq, evalGFPSReducedRHS_def]
  change ((MvPolynomial.aeval (fun k : Fin 3 => dilatationPow q k.val ψ)).restrictScalars ℂ
      |>.comp (MvPolynomial.aeval _)) (ex2ReducedPoly q c00 r) = _
  congr 1; apply MvPolynomial.algHom_ext; rintro (i | k) <;> simp

private lemma zPow_prod_eq_zPow_multiDot {s : ℕ} (α : Fin s → ℂ) (k : Fin s →₀ ℕ) :
    ∏ i : Fin s, zPow (α i) ^ k i = zPow (multiDot k α) := by
  have hpow : ∀ (a : ℂ) (m : ℕ), zPow a ^ m = zPow ((m : ℂ) * a) := fun a m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, ← zPow_add]; congr 1; push_cast; ring
  simp_rw [hpow, multiDot_eq_sum]
  induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← zPow_add]

/-- Every exponent occurring in the Taylor remainder of `ex2F` lies in the semigroup generated by
`(2 - 2r, 2 + 2r)` with admissibility `k ≠ 0 ∨ |p| ≥ 2`. -/
theorem ex2_taylorExponentsInSemigroup (q c00 r : ℂ) :
    TaylorExponentsInSemigroup ex2F q (c00 • zPow r) r r (ex2L q c00 r) (ex2Alpha r) := by
  classical
  rw [taylorExponentsInSemigroup_iff]; intro p; rw [ex2_taylorRemainder_poly_eq]
  set M := ex2ReducedPoly q c00 r
  have hcoeff :
      (MvPolynomial.aeval (Sum.elim (fun i : Fin 2 => MvPolynomial.C (zPow (ex2Alpha r i)))
        (fun k : Fin 3 => MvPolynomial.X k)) M).coeff p = ∑ d ∈ M.support,
          if uPart d = p then HahnSeries.C (M.coeff d) * zPow (multiDot (zPart d) (ex2Alpha r))
          else 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fintype.prod_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
    have hz : (∏ i : Fin 2, (MvPolynomial.C (zPow (ex2Alpha r i)) :
          MvPolynomial (Fin 3) (HahnSeries ExpKey ℂ)) ^ d (Sum.inl i)) =
        MvPolynomial.C (zPow (multiDot (zPart d) (ex2Alpha r))) := by
      simp_rw [← map_pow, ← map_prod, ← zPart_apply d, zPow_prod_eq_zPow_multiDot]
    have hu : (∏ k : Fin 3, (MvPolynomial.X k : MvPolynomial (Fin 3) (HahnSeries ExpKey ℂ)) ^
          d (Sum.inr k)) = MvPolynomial.monomial (uPart d) 1 := by
      rw [Fin.prod_univ_three]
      simp only [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
        smul_eq_mul, mul_one, MvPolynomial.monomial_mul_monomial]
      exact congrArg (fun s => MvPolynomial.monomial s (1 : HahnSeries ExpKey ℂ))
        (Finsupp.ext fun k => by fin_cases k <;> simp)
    change ((MvPolynomial.C (HahnSeries.C (M.coeff d)) :
      MvPolynomial (Fin 3) (HahnSeries ExpKey ℂ)) * (_ * _)).coeff p = _
    rw [hz, hu, ← mul_assoc, ← MvPolynomial.C_mul, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
  rw [hcoeff]
  have hmem : ∀ e ∈ (∑ d ∈ M.support,
        if uPart d = p then HahnSeries.C (M.coeff d) * zPow (multiDot (zPart d) (ex2Alpha r))
        else 0).support,
      ∃ d ∈ M.support, uPart d = p ∧ toExpKey (multiDot (zPart d) (ex2Alpha r)) = e := by
    intro e he; rw [HahnSeries.mem_support, HahnSeries.coeff_sum] at he
    obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    split_ifs at hne with hup
    · rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, zPow_def,
        HahnSeries.coeff_single] at hne
      simp only [mul_ite, mul_one, mul_zero, ne_eq, ite_eq_right_iff, Classical.not_imp] at hne
      exact ⟨d, hd, hup, hne.1.symm⟩
    · simp at hne
  refine ⟨(Finset.finite_toSet (M.support.image fun d =>
      toExpKey (multiDot (zPart d) (ex2Alpha r)))).subset fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨d, hd, _, rfl⟩ := hmem e he
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
  · obtain ⟨d, hd, hup, rfl⟩ := hmem e he
    exact ⟨zPart d, (ofExpKey_toExpKey _).symm,
      hup ▸ (isAdmissibleReducedPoly_iff M).mp (ex2ReducedPoly_admissible q c00 r) d hd⟩

/-! ### Logarithm Branch of `ex2Q`, Unit-Circle Placement, and Non-Resonance -/

private lemma logBranch_exp_of_im_mem_Ico {w : ℂ} (h0 : 0 ≤ w.im) (h2 : w.im < 2 * Real.pi) :
    logBranch (Complex.exp w) = w := by
  have harg : argNonneg (Complex.exp w) = w.im := by
    rw [argNonneg_def]; by_cases hpi : w.im ≤ Real.pi
    · rw [show (Complex.exp w).arg = w.im by
        rw [Complex.arg_exp, toIocMod_eq_self]; exact ⟨by linarith [Real.pi_pos], by linarith⟩,
        ite_eq_left_iff.mpr fun h => (h h0).elim]
    · push Not at hpi
      rw [show (Complex.exp w).arg = w.im - 2 * Real.pi by
        rw [Complex.arg_exp, ← toIocMod_sub Real.two_pi_pos (-Real.pi) w.im, toIocMod_eq_self]
        exact ⟨by linarith, by linarith⟩, ite_eq_right_iff.mpr fun h => by linarith]; ring
  rw [logBranch_def, Complex.norm_exp, Real.log_exp, harg, Complex.re_add_im]

private lemma ex2_logBranch_fract (ω : ℝ) :
    logBranch (ex2Q ω) = 2 * Real.pi * I * ((Int.fract ω : ℝ) : ℂ) := by
  have hexp : ex2Q ω = Complex.exp (2 * Real.pi * I * ((Int.fract ω : ℝ) : ℂ)) := by
    rw [ex2Q_def, show 2 * Real.pi * I * (ω : ℂ) =
      2 * Real.pi * I * ((Int.fract ω : ℝ) : ℂ) + (⌊ω⌋ : ℂ) * (2 * Real.pi * I) by
        have hflC : ((Int.fract ω : ℝ) : ℂ) + (⌊ω⌋ : ℂ) = (ω : ℂ) := by
          exact_mod_cast Int.fract_add_floor ω
        linear_combination -(2 * Real.pi * I) * hflC,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]
  have him : (2 * Real.pi * I * ((Int.fract ω : ℝ) : ℂ)).im = 2 * Real.pi * Int.fract ω := by
    simp [Complex.mul_im, Complex.mul_re]
  exact logBranch_exp_of_im_mem_Ico
    (by rw [him]; exact mul_nonneg (by positivity) (Int.fract_nonneg ω))
    (by rw [him]; nlinarith [Int.fract_lt_one ω, Real.pi_pos])

private lemma ex2_fract_pos_of_irrational {ω : ℝ} (hω : Irrational ω) : 0 < Int.fract ω :=
  lt_of_le_of_ne (Int.fract_nonneg ω) fun h0 =>
    hω ⟨⌊ω⌋, by simpa using (show ω = (⌊ω⌋ : ℝ) by linarith [Int.fract_add_floor ω]).symm⟩

private lemma ex2_norm_qPow (ω : ℝ) (lam : ℂ) :
    ‖qPow (ex2Q ω) lam‖ = Real.exp (-(2 * Real.pi * Int.fract ω * lam.im)) := by
  rw [norm_qPow, ex2_logBranch_fract]; congr 1; simp [Complex.mul_re, Complex.mul_im]; ring

/-- When $\omega \in \mathbb{R} \setminus \mathbb{Q}$ and $\mathrm{Im}\,r \neq 0$, the multipliers
$q^{2 - 2r}$ and $q^{2 + 2r}$ lie on opposite sides of the unit circle. -/
theorem ex2_q_placement_im_ne {ω : ℝ} {r : ℂ} (hω : Irrational ω) (hrim : r.im ≠ 0) :
    (‖qPow (ex2Q ω) (2 - 2 * r)‖ < 1 ∧ 1 < ‖qPow (ex2Q ω) (2 + 2 * r)‖) ∨
      (1 < ‖qPow (ex2Q ω) (2 - 2 * r)‖ ∧ ‖qPow (ex2Q ω) (2 + 2 * r)‖ < 1) := by
  have hfpos : 0 < Int.fract ω := ex2_fract_pos_of_irrational hω
  have h1 : ‖qPow (ex2Q ω) (2 - 2 * r)‖ = Real.exp (4 * Real.pi * Int.fract ω * r.im) := by
    rw [ex2_norm_qPow]; congr 1; simp; ring
  have h2 : ‖qPow (ex2Q ω) (2 + 2 * r)‖ = Real.exp (-(4 * Real.pi * Int.fract ω * r.im)) := by
    rw [ex2_norm_qPow]; congr 1; simp; ring
  rw [h1, h2, Real.exp_lt_one_iff, Real.one_lt_exp_iff, Real.one_lt_exp_iff, Real.exp_lt_one_iff]
  have hpos : 0 < 4 * Real.pi * Int.fract ω := by positivity
  rcases lt_or_gt_of_ne hrim with hneg | hgt
  · exact Or.inl ⟨mul_neg_of_pos_of_neg hpos hneg, neg_pos.mpr (mul_neg_of_pos_of_neg hpos hneg)⟩
  · exact Or.inr ⟨mul_pos hpos hgt, neg_lt_zero.mpr (mul_pos hpos hgt)⟩

/-- When $\mathrm{Im}\,r = 0$, both multipliers $q^{2 - 2r}$ and $q^{2 + 2r}$ lie on the unit
circle. -/
theorem ex2_q_placement_im_eq (ω : ℝ) {r : ℂ} (hrim : r.im = 0) :
    ‖qPow (ex2Q ω) (2 - 2 * r)‖ = 1 ∧ ‖qPow (ex2Q ω) (2 + 2 * r)‖ = 1 := by
  constructor <;> rw [ex2_norm_qPow] <;> simp [hrim]

/-- Non-resonance for Example 2 whenever $\omega$ is irrational and $\mathrm{Im}\,r \neq 0$. -/
theorem ex2_nores_of_im_ne_zero {ω : ℝ} {r : ℂ} (hω : Irrational ω) (hrim : r.im ≠ 0) :
    ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd (ex2Q ω) (ex2Alpha r) m ≠ 1 := by
  intro m hm h1
  rw [qProd_eq_qPow, qPow_def, ex2_logBranch_fract, Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hmul : multiDot m (ex2Alpha r) * ((Int.fract ω : ℝ) : ℂ) = (k : ℂ) :=
    mul_left_cancel₀ h2piI (by linear_combination hk)
  have him := congr_arg Complex.im hmul
  rw [multiDot_eq_sum, Fin.sum_univ_two, ex2Alpha_zero, ex2Alpha_one] at him
  simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, zero_mul, add_zero, zero_add, zero_sub] at him
  have hfpos : 0 < Int.fract ω := ex2_fract_pos_of_irrational hω
  have hm_eq : m 0 = m 1 := by
    have hdiff : ((m 1 : ℝ) - (m 0 : ℝ)) * (2 * r.im * Int.fract ω) = 0 := by linarith
    have hnz : 2 * r.im * Int.fract ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hrim) hfpos.ne'
    exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hnz)).symm
  have hm0_ne : m 0 ≠ 0 := fun h0 => hm (Finsupp.ext fun i => by
    fin_cases i
    · exact h0
    · exact hm_eq.symm.trans h0)
  have hre := congr_arg Complex.re hmul
  rw [multiDot_eq_sum, Fin.sum_univ_two, ex2Alpha_zero, ex2Alpha_one, hm_eq] at hre
  simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, zero_mul, sub_zero] at hre
  have hlin : (4 * (m 1 : ℝ)) * Int.fract ω = (k : ℝ) := by linarith
  have hrat : ((((k + 4 * (m 1 : ℤ) * ⌊ω⌋ : ℤ) : ℚ) / (4 * (m 1 : ℤ) : ℚ) : ℚ) : ℝ) = ω := by
    have hm1_ne : (m 1 : ℝ) ≠ 0 := by exact_mod_cast (hm_eq ▸ hm0_ne)
    push_cast; rw [div_eq_iff (mul_ne_zero (by norm_num) hm1_ne)]
    nlinarith [Int.fract_add_floor ω]
  exact hω ⟨(k + 4 * (m 1 : ℤ) * ⌊ω⌋ : ℤ) / (4 * (m 1 : ℤ) : ℚ), hrat⟩

/-- Non-resonance for Example 2 follows from the Diophantine condition at $a = q^r$. -/
theorem ex2_nores_of_diophantine {q r : ℂ} {c ν : ℝ}
    (hD : DiophantineCond q r (ex2Alpha r) (qPow q r) c ν) :
    ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd q (ex2Alpha r) m ≠ 1 := by
  rw [diophantineCond_iff] at hD; intro m hm h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (by rwa [qProd_eq_qPow, qPow_def] at h1)
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp
      (r * logBranch q - logBranch (qPow q r)) = 1 by
    rw [Complex.exp_sub, ← qPow_def, exp_logBranch (qPow_ne_zero q r),
      div_self (qPow_ne_zero q r)])
  have hbd := hD.2.2 m hm (k + j)
  rw [show (r + multiDot m (ex2Alpha r)) * logBranch q - logBranch (qPow q r) -
      2 * Real.pi * ((k + j : ℤ) : ℂ) * I = 0 by push_cast; linear_combination hk + hj,
    norm_zero] at hbd
  linarith [mul_pos hD.1 (Real.rpow_pos_of_pos
    (show (0 : ℝ) < (multiDeg m : ℝ) by exact_mod_cast multiDeg_pos_iff.mpr hm) (-ν))]

/-- Non-resonance of `ex2L` at `q^r * qProd q (ex2Alpha r) m` from `qProd ≠ 1`. -/
theorem ex2L_nonres_of_nores {q c00 r : ℂ} (hc : c00 ≠ 0)
    (hnores : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd q (ex2Alpha r) m ≠ 1) :
    ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → (ex2L q c00 r).eval (qPow q r * qProd q (ex2Alpha r) m) ≠ 0 := by
  intro m hm h0; rw [ex2L_root_iff hc] at h0
  exact hnores m hm (mul_left_cancel₀ (qPow_ne_zero q r) (by simpa using h0))

/-! ### Two-Parameter Family of Formal Solutions and Uniqueness -/

/-- The unique multivariate reduced power series solution $\tilde{\psi}(z_1, z_2)$ for Example 2. -/
noncomputable def ex2ReducedSol (q c00 r : ℂ) (hc : c00 ≠ 0)
    (hnores : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd q (ex2Alpha r) m ≠ 1) :
    MvPowerSeries (Fin 2) ℂ :=
  (exists_unique_reducedSolution (ex2L q c00 r) q r (ex2Alpha r) (ex2ReducedPoly q c00 r)
    (ex2ReducedPoly_admissible q c00 r) (ex2L_nonres_of_nores hc hnores)).choose

/-- `ex2ReducedSol` satisfies the reduced multivariate equation for Example 2. -/
theorem ex2ReducedSol_spec (q c00 r : ℂ) (hc : c00 ≠ 0)
    (hnores : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd q (ex2Alpha r) m ≠ 1) :
    IsReducedSolution (ex2L q c00 r) q r (ex2Alpha r) (ex2ReducedPoly q c00 r)
      (ex2ReducedSol q c00 r hc hnores) :=
  (exists_unique_reducedSolution (ex2L q c00 r) q r (ex2Alpha r) (ex2ReducedPoly q c00 r)
    (ex2ReducedPoly_admissible q c00 r) (ex2L_nonres_of_nores hc hnores)).choose_spec.1

/-- Uniqueness of `ex2ReducedSol` among reduced formal power series solutions. -/
theorem ex2ReducedSol_unique {q c00 r : ℂ} (hc : c00 ≠ 0)
    (hnores : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd q (ex2Alpha r) m ≠ 1)
    {ψm : MvPowerSeries (Fin 2) ℂ}
    (hψm : IsReducedSolution (ex2L q c00 r) q r (ex2Alpha r) (ex2ReducedPoly q c00 r) ψm) :
    ψm = ex2ReducedSol q c00 r hc hnores :=
  (exists_unique_reducedSolution (ex2L q c00 r) q r (ex2Alpha r) (ex2ReducedPoly q c00 r)
    (ex2ReducedPoly_admissible q c00 r) (ex2L_nonres_of_nores hc hnores)).choose_spec.2 ψm hψm

/-- The GFPS tail $\psi(z) = \tilde{\psi}(z^{2 - 2r}, z^{2 + 2r})$ of Example 2. -/
noncomputable def ex2Psi (q c00 r : ℂ) (hc : c00 ≠ 0) (hr : -1 < r.re ∧ r.re < 1)
    (hnores : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd q (ex2Alpha r) m ≠ 1) : HahnSeries ExpKey ℂ :=
  evalMvPowerSeriesExp (ex2Alpha r) (ex2Alpha_re_pos hr) (ex2ReducedSol q c00 r hc hnores)
theorem ex2Psi_def (q c00 r : ℂ) (hc : c00 ≠ 0) (hr : -1 < r.re ∧ r.re < 1)
    (hnores : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd q (ex2Alpha r) m ≠ 1) :
    ex2Psi q c00 r hc hr hnores =
      evalMvPowerSeriesExp (ex2Alpha r) (ex2Alpha_re_pos hr) (ex2ReducedSol q c00 r hc hnores) :=
  by rfl

/-- The two-parameter formal solution $\varphi = c_{0,0} z^r + z^r \psi$ of Example 2. -/
noncomputable def ex2Phi (q c00 r : ℂ) (hc : c00 ≠ 0) (hr : -1 < r.re ∧ r.re < 1)
    (hnores : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd q (ex2Alpha r) m ≠ 1) : HahnSeries ExpKey ℂ :=
  c00 • zPow r + zPow r * ex2Psi q c00 r hc hr hnores
theorem ex2Phi_def (q c00 r : ℂ) (hc : c00 ≠ 0) (hr : -1 < r.re ∧ r.re < 1)
    (hnores : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd q (ex2Alpha r) m ≠ 1) :
    ex2Phi q c00 r hc hr hnores = c00 • zPow r + zPow r * ex2Psi q c00 r hc hr hnores := by rfl

private lemma zPow_coeff_self (a : ℂ) : (zPow a).coeff (toExpKey a) = 1 := by
  rw [zPow_def, HahnSeries.coeff_single_same]

private lemma zPow_coeff_of_ne {a : ℂ} {e : ExpKey} (h : e ≠ toExpKey a) :
    (zPow a).coeff e = 0 := by
  rw [zPow_def, HahnSeries.coeff_single]
  split_ifs with he
  · exact (h he).elim
  · rfl

private lemma ex2_evalQDiffEq_eq_zero_iff {q c00 r : ℂ} (hc : c00 ≠ 0) (ψ : HahnSeries ExpKey ℂ) :
    evalQDiffEq ex2F q (c00 • zPow r + zPow r * ψ) = 0 ↔
      applyLinearOp (ex2L q c00 r) q r ψ =
        evalGFPSReducedRHS q (ex2Alpha r) (ex2ReducedPoly q c00 r) ψ := by
  have hlin : MvPolynomial.aeval (fun k : Fin 3 => dilatationPow q k.val ψ)
      (∑ k : Fin 3, MvPolynomial.C (HahnSeries.C ((ex2L q c00 r).coeff k.val * qPow q r ^ k.val) :
        HahnSeries ExpKey ℂ) * MvPolynomial.X k) = applyLinearOp (ex2L q c00 r) q r ψ := by
    rw [map_sum]; simp_rw [map_mul (MvPolynomial.aeval _), MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
    rw [applyLinearOp_def, Polynomial.sum_def, Fin.sum_univ_eq_sum_range
      (fun k => HahnSeries.C ((ex2L q c00 r).coeff k * qPow q r ^ k) * dilatationPow q k ψ)]
    symm; refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Polynomial.le_natDegree_of_mem_supp k hk).trans (ex2L_natDegree hc).le))) fun k _ hk => ?_
    simp only [Polynomial.mem_support_iff, not_not] at hk; simp [hk]
  have hid : applyLinearOp (ex2L q c00 r) q r ψ -
      zPow (-(r + r)) * evalQDiffEq ex2F q (c00 • zPow r + zPow r * ψ) =
      evalGFPSReducedRHS q (ex2Alpha r) (ex2ReducedPoly q c00 r) ψ := by
    rw [← ex2_taylorRemainder_eq, taylorRemainder_def, map_sub, hlin, eval_taylorShift]
  refine ⟨fun h0 => by rwa [h0, mul_zero, sub_zero] at hid, fun heq => ?_⟩
  have := congr_arg (zPow (r + r) * ·)
    (show zPow (-(r + r)) * evalQDiffEq ex2F q (c00 • zPow r + zPow r * ψ) = 0 by
      linear_combination -hid + heq)
  rwa [← mul_assoc, ← zPow_add, add_neg_cancel, zPow_zero, one_mul, mul_zero] at this

/-- `ex2Phi` is a generalized formal power series solution of `ex2F`. -/
theorem ex2Phi_isFormalSolution {q c00 r : ℂ} (hc : c00 ≠ 0) (hr : -1 < r.re ∧ r.re < 1)
    (hnores : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd q (ex2Alpha r) m ≠ 1) :
    IsFormalSolution ex2F q (ex2Phi q c00 r hc hr hnores) := by
  rw [isFormalSolution_iff, ex2Phi_def]
  refine ⟨isGFPS_add (isGFPS_smul _ (isGFPS_zPow r))
    (isGFPS_mul (isGFPS_zPow r) (isGFPS_evalMvPowerSeriesExp _ _ _)), ?_⟩
  rw [ex2_evalQDiffEq_eq_zero_iff hc, ex2Psi_def, applyLinearOp_evalMvPowerSeriesExp,
    evalGFPSReducedRHS_evalMvPowerSeriesExp,
    ((isReducedSolution_iff ..).mp (ex2ReducedSol_spec q c00 r hc hnores)).2]

private lemma ex2Psi_support_re_pos {q c00 r : ℂ} (hc : c00 ≠ 0) (hr : -1 < r.re ∧ r.re < 1)
    (hnores : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd q (ex2Alpha r) m ≠ 1)
    {e : ExpKey} (he : e ∈ (ex2Psi q c00 r hc hr hnores).support) : 0 < (ofExpKey e).re :=
  evalMvPowerSeriesExp_zero_coeff (ex2Alpha r) (ex2Alpha_re_pos hr)
    ((isReducedSolution_iff ..).mp (ex2ReducedSol_spec q c00 r hc hnores)).1 he

private lemma ex2Psi_support_mem_multiDot {q c00 r : ℂ} (hc : c00 ≠ 0) (hr : -1 < r.re ∧ r.re < 1)
    (hnores : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd q (ex2Alpha r) m ≠ 1)
    {e : ExpKey} (he : e ∈ (ex2Psi q c00 r hc hr hnores).support) :
    ∃ m : Fin 2 →₀ ℕ, m ≠ 0 ∧ ofExpKey e = multiDot m (ex2Alpha r) := by
  rw [HahnSeries.mem_support, ex2Psi_def, evalMvPowerSeriesExp_coeff] at he
  obtain ⟨m, hm, hmc⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact ⟨m, fun h0 => hmc (by rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ((isReducedSolution_iff ..).mp (ex2ReducedSol_spec q c00 r hc hnores)).1]),
    ((mem_multiDotFiber _ _ e m).mp hm).symm⟩

private lemma ex2_hahn_mul_support_re_ge {f g : HahnSeries ExpKey ℂ} {a b : ℝ}
    (hf : ∀ e ∈ f.support, a ≤ (ofExpKey e).re) (hg : ∀ e ∈ g.support, b ≤ (ofExpKey e).re) :
    ∀ e ∈ (f * g).support, a + b ≤ (ofExpKey e).re := fun e he => by
  rcases Set.mem_add.mp (HahnSeries.support_mul_subset he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
  rw [ofExpKey_add, Complex.add_re]; exact add_le_add (hf e₁ he₁) (hg e₂ he₂)

/-- The leading linear part of `ex2F` along `ex2Phi` at leading exponent $r$ is `ex2L q c00 r`. -/
theorem ex2Phi_hasLeadingLinearPart {q c00 r : ℂ} (hc : c00 ≠ 0) (hr : -1 < r.re ∧ r.re < 1)
    (hnores : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd q (ex2Alpha r) m ≠ 1) :
    HasLeadingLinearPart ex2F q (ex2Phi q c00 r hc hr hnores) r (ex2L q c00 r) := by
  set φ := ex2Phi q c00 r hc hr hnores; set ψ := ex2Psi q c00 r hc hr hnores
  have hzero_of_gt : ∀ f : HahnSeries ExpKey ℂ, (∀ e ∈ f.support, r.re < (ofLex e).1) →
      f.coeff (toExpKey r) = 0 := fun f hf => by
    by_contra hne; have hgt := hf _ (by simpa [HahnSeries.mem_support] using hne)
    rw [← ofExpKey_re, ofExpKey_toExpKey] at hgt; exact lt_irrefl _ hgt
  have hzrψ_gt : ∀ k : ℕ, ∀ e ∈ (zPow r * dilatationPow q k ψ).support, r.re < (ofLex e).1 :=
    fun k e he => by
      rw [HahnSeries.mem_support, zPow_mul_coeff, dilatationPow_coeff] at he
      have hpos := ex2Psi_support_re_pos hc hr hnores (right_ne_zero_of_mul he)
      rw [ofExpKey_sub, ofExpKey_toExpKey, Complex.sub_re, ofExpKey_re] at hpos; linarith
  have hdil_eq : ∀ k : ℕ, dilatationPow q k φ = HahnSeries.C (c00 * qPow q r ^ k) * zPow r +
      HahnSeries.C (qPow q r ^ k) * (zPow r * dilatationPow q k ψ) := fun k => by
    rw [show φ = c00 • zPow r + zPow r * ψ from ex2Phi_def q c00 r hc hr hnores,
      map_add, dilatationPow_smul_zPow, dilatationPow_zPow_mul]
  have hφ_ge : ∀ e ∈ φ.support, r.re ≤ (ofExpKey e).re := fun e he => by
    rw [show φ = c00 • zPow r + zPow r * ψ from ex2Phi_def q c00 r hc hr hnores] at he
    rcases HahnSeries.support_add_subset _ _ he with h1 | h2
    · rw [HahnSeries.mem_support, HahnSeries.coeff_smul, smul_eq_mul] at h1
      have hsub := HahnSeries.support_single_subset (by
        simpa [zPow_def, HahnSeries.mem_support] using right_ne_zero_of_mul h1)
      rw [Set.mem_singleton_iff.mp hsub, ofExpKey_toExpKey]
    · rw [ofExpKey_re]; exact (hzrψ_gt 0 e (by simpa [dilatationPow_zero] using h2)).le
  have hterm_gt : ∀ e ∈ (zSeries ^ 2 * φ ^ 3).support, r.re < (ofLex e).1 := fun e he => by
    have hz2 : ∀ x ∈ (zSeries ^ 2 : HahnSeries ExpKey ℂ).support, 2 ≤ (ofExpKey x).re := by
      intro x hx; rw [zSeries_def, sq, ← zPow_add, zPow_def] at hx
      rw [Set.mem_singleton_iff.mp (HahnSeries.support_single_subset hx), ofExpKey_toExpKey]
      norm_num
    have hφ3 : ∀ x ∈ (φ ^ 3).support, r.re + r.re + r.re ≤ (ofExpKey x).re := by
      rw [pow_succ, sq]
      exact ex2_hahn_mul_support_re_ge (ex2_hahn_mul_support_re_ge hφ_ge hφ_ge) hφ_ge
    have hge := ex2_hahn_mul_support_re_ge hz2 hφ3 e he; rw [ofExpKey_re] at hge; linarith [hr.1]
  have hC_zPow : ∀ (a : ℂ) (e : ExpKey), e ∈ (HahnSeries.C a * zPow r).support →
      e = toExpKey r := fun a e he => by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.mem_support, HahnSeries.coeff_smul, smul_eq_mul] at he
    exact Set.mem_singleton_iff.mp (HahnSeries.support_single_subset
      (by simpa [zPow_def, HahnSeries.mem_support] using right_ne_zero_of_mul he))
  have hC_gt : ∀ (a : ℂ) (f : HahnSeries ExpKey ℂ), (∀ e ∈ f.support, r.re < (ofLex e).1) →
      ∀ e ∈ (HahnSeries.C a * f).support, r.re < (ofLex e).1 := fun a f hf e he => by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.mem_support, HahnSeries.coeff_smul, smul_eq_mul] at he
    exact hf e (by simpa [HahnSeries.mem_support] using right_ne_zero_of_mul he)
  rw [hasLeadingLinearPart_iff]
  refine ⟨fun h0 => ex2L_eval_zero_ne hc (by rw [h0, Polynomial.eval_zero]),
    (ex2L_natDegree hc).le, fun k => ?_⟩
  fin_cases k <;> dsimp only
  · have hp0 : evalQDiffEq (MvPolynomial.pderiv (some (0 : Fin 3)) ex2F) q φ =
        dilatationPow q 2 φ - HahnSeries.C 4 * (zSeries ^ 2 * φ ^ 3) := by
      rw [show MvPolynomial.pderiv (some (0 : Fin 3)) ex2F =
          MvPolynomial.X (some 2) - 4 * (MvPolynomial.X none ^ 2 * MvPolynomial.X (some 0) ^ 3) by
        rw [ex2F_def]; simp [map_sub, MvPolynomial.pderiv_X]; ring, evalQDiffEq_def]
      simp only [map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
        qDiffArgs_some, qDiffArgs_none, Fin.val_zero, Fin.val_two, dilatationPow_zero]
    rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hp0, hdil_eq 2, ex2L_coeff_zero]
    refine ⟨by simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.C_mul_eq_smul,
        HahnSeries.coeff_smul, smul_eq_mul, zPow_coeff_self, hzero_of_gt _ (hzrψ_gt 2),
        hzero_of_gt _ hterm_gt]; ring, fun e he => ?_⟩
    rw [sub_eq_add_neg] at he; rcases HahnSeries.support_add_subset _ _ he with h1 | h2
    · rcases HahnSeries.support_add_subset _ _ h1 with h1a | h1b
      · exact Or.inl (hC_zPow _ e h1a)
      · exact Or.inr (hC_gt _ _ (hzrψ_gt 2) e h1b)
    · rw [HahnSeries.support_neg] at h2; exact Or.inr (hC_gt _ _ hterm_gt e h2)
  · have hp1 : evalQDiffEq (MvPolynomial.pderiv (some (1 : Fin 3)) ex2F) q φ =
        HahnSeries.C (-2) * dilatationPow q 1 φ := by
      rw [show MvPolynomial.pderiv (some (1 : Fin 3)) ex2F = -2 * MvPolynomial.X (some 1) by
        rw [ex2F_def]; simp [map_sub, MvPolynomial.pderiv_X], evalQDiffEq_def]
      simp only [map_mul, map_neg, map_ofNat, MvPolynomial.aeval_X, qDiffArgs_some, Fin.val_one]
    rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hp1, hdil_eq 1, ex2L_coeff_one, mul_add]
    refine ⟨by rw [HahnSeries.coeff_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
        HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
        HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul, zPow_coeff_self,
        hzero_of_gt _ (hzrψ_gt 1)]; ring, fun e he => ?_⟩
    rcases HahnSeries.support_add_subset _ _ he with h1 | h2
    · rw [← mul_assoc, ← map_mul] at h1; exact Or.inl (hC_zPow _ e h1)
    · rw [← mul_assoc, ← map_mul] at h2; exact Or.inr (hC_gt _ _ (hzrψ_gt 1) e h2)
  · have hp2 : evalQDiffEq (MvPolynomial.pderiv (some (2 : Fin 3)) ex2F) q φ = φ := by
      rw [show MvPolynomial.pderiv (some (2 : Fin 3)) ex2F = MvPolynomial.X (some 0) by
        rw [ex2F_def]; simp [map_sub, MvPolynomial.pderiv_X], evalQDiffEq_def]
      simp only [MvPolynomial.aeval_X, qDiffArgs_some, Fin.val_zero, dilatationPow_zero]
    rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hp2, ex2L_coeff_two,
      show φ = HahnSeries.C c00 * zPow r + zPow r * ψ by
        rw [show φ = c00 • zPow r + zPow r * ψ from ex2Phi_def q c00 r hc hr hnores,
          HahnSeries.C_mul_eq_smul]]
    refine ⟨(by
      have h0 := hzero_of_gt _ (hzrψ_gt 0); rw [dilatationPow_zero] at h0
      simp only [HahnSeries.coeff_add, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
        smul_eq_mul, zPow_coeff_self, h0, mul_one, add_zero]), fun e he => ?_⟩
    rcases HahnSeries.support_add_subset _ _ he with h1 | h2
    · exact Or.inl (hC_zPow _ e h1)
    · exact Or.inr (hzrψ_gt 0 e (by simpa [dilatationPow_zero] using h2))

/-- Uniqueness of `ex2Psi` among positive-real-part GFPS solutions around $c_{0,0} z^r$. -/
theorem ex2Psi_unique {q c00 r : ℂ} (hc : c00 ≠ 0) (hr : -1 < r.re ∧ r.re < 1)
    (hnores : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd q (ex2Alpha r) m ≠ 1)
    {ψ' : HahnSeries ExpKey ℂ} (hψ'_gfps : IsGFPS ψ')
    (hψ'_pos : ∀ e ∈ ψ'.support, 0 < (ofExpKey e).re)
    (hψ'_sol : evalQDiffEq ex2F q (c00 • zPow r + zPow r * ψ') = 0)
    (hψ'_nores : ∀ e ∈ ψ'.support, (ex2L q c00 r).eval (qPow q r * qPow q (ofExpKey e)) ≠ 0) :
    ψ' = ex2Psi q c00 r hc hr hnores := by
  refine gfps_reduced_unique (ex2ReducedPoly_admissible q c00 r) (ex2Alpha_re_pos hr)
    hψ'_gfps (isGFPS_evalMvPowerSeriesExp _ _ _) hψ'_pos
    (fun e he => ex2Psi_support_re_pos hc hr hnores he)
    ((ex2_evalQDiffEq_eq_zero_iff hc ψ').mp hψ'_sol)
    ((ex2_evalQDiffEq_eq_zero_iff hc _).mp
      (((isFormalSolution_iff ..).mp (ex2Phi_isFormalSolution hc hr hnores)).2)) fun e he => ?_
  rw [sub_eq_add_neg] at he; rcases HahnSeries.support_add_subset _ _ he with h1 | h2
  · exact hψ'_nores e h1
  · rw [HahnSeries.support_neg] at h2
    obtain ⟨m, hm_ne, hme⟩ := ex2Psi_support_mem_multiDot hc hr hnores h2
    rw [hme, ← qProd_eq_qPow]; exact ex2L_nonres_of_nores hc hnores m hm_ne

/-- When $\mathrm{Im}\,r \neq 0$, the exponents $m_1(2 - 2r) + m_2(2 + 2r)$ are pairwise
distinct. -/
theorem ex2_multiDot_injective {r : ℂ} (hrim : r.im ≠ 0) :
    Function.Injective (fun m : Fin 2 →₀ ℕ => multiDot m (ex2Alpha r)) := by
  intro m₁ m₂ h; dsimp only at h
  have hre := congr_arg Complex.re h; have him := congr_arg Complex.im h
  rw [multiDot_eq_sum, multiDot_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two] at hre him
  simp only [ex2Alpha_zero, ex2Alpha_one, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, sub_zero, zero_sub] at hre him
  have hd : (m₁ 1 : ℝ) - (m₁ 0 : ℝ) = (m₂ 1 : ℝ) - (m₂ 0 : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp (show ((m₁ 1 : ℝ) - (m₁ 0 : ℝ) - ((m₂ 1 : ℝ) - (m₂ 0 : ℝ))) *
      (2 * r.im) = 0 by linarith)).resolve_right (mul_ne_zero two_ne_zero hrim))
  have hs : (m₁ 0 : ℝ) + (m₁ 1 : ℝ) = (m₂ 0 : ℝ) + (m₂ 1 : ℝ) := by
    have : 2 * ((m₁ 0 : ℝ) + (m₁ 1 : ℝ)) = 2 * ((m₂ 0 : ℝ) + (m₂ 1 : ℝ)) := by
      linear_combination hre - 2 * r.re * hd
    linarith
  ext i; fin_cases i
  · exact_mod_cast (show (m₁ 0 : ℝ) = m₂ 0 by linarith)
  · exact_mod_cast (show (m₁ 1 : ℝ) = m₂ 1 by linarith)

/-- The leading coefficient of `ex2Phi` at $z^r$ is $c_{0,0}$. -/
theorem ex2Phi_coeff_zero {q c00 r : ℂ} (hc : c00 ≠ 0) (hr : -1 < r.re ∧ r.re < 1)
    (hnores : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd q (ex2Alpha r) m ≠ 1) :
    (ex2Phi q c00 r hc hr hnores).coeff (toExpKey r) = c00 := by
  rw [ex2Phi_def, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, zPow_coeff_self,
    mul_one, zPow_mul_coeff, sub_self, ex2Psi_def, evalMvPowerSeriesExp_coeff_zero,
    ((isReducedSolution_iff ..).mp (ex2ReducedSol_spec q c00 r hc hnores)).1, add_zero]

/-- When $\mathrm{Im}\,r \neq 0$, the coefficient of `ex2Phi` at $z^{r + m_1(2 - 2r) + m_2(2 + 2r)}$
for $(m_1, m_2) \neq (0, 0)$ equals the $(m_1, m_2)$-th coefficient of `ex2ReducedSol`. -/
theorem ex2Phi_coeff_multiDot {q c00 r : ℂ} (hc : c00 ≠ 0) (hr : -1 < r.re ∧ r.re < 1)
    (hrim : r.im ≠ 0) (hnores : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → qProd q (ex2Alpha r) m ≠ 1)
    {m : Fin 2 →₀ ℕ} (hm : m ≠ 0) :
    (ex2Phi q c00 r hc hr hnores).coeff (toExpKey (r + multiDot m (ex2Alpha r))) =
      MvPowerSeries.coeff m (ex2ReducedSol q c00 r hc hnores) := by
  have hre_pos : 0 < (multiDot m (ex2Alpha r)).re := by
    rw [multiDot_eq_sum, Complex.re_sum, Fin.sum_univ_two]
    have h0 := ex2Alpha_re_pos hr 0; have h1 := ex2Alpha_re_pos hr 1
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    by_cases hm0 : m 0 = 0
    · have : (0 : ℝ) < (m 1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h =>
        hm (Finsupp.ext fun i => by fin_cases i <;> assumption))
      nlinarith
    · have : (0 : ℝ) < (m 0 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      nlinarith [Nat.cast_nonneg (α := ℝ) (m 1)]
  have hne : toExpKey (r + multiDot m (ex2Alpha r)) ≠ toExpKey r := fun h => by
    have := congr_arg Complex.re (toExpKey_injective h); rw [Complex.add_re] at this; linarith
  have hfib : multiDotFiber (ex2Alpha r) (ex2Alpha_re_pos hr)
      (toExpKey (multiDot m (ex2Alpha r))) = {m} := by
    ext m'; rw [mem_multiDotFiber, Finset.mem_singleton, ofExpKey_toExpKey]
    exact ⟨fun h => ex2_multiDot_injective hrim h, fun h => h ▸ rfl⟩
  rw [ex2Phi_def, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, zPow_coeff_of_ne hne,
    mul_zero, zero_add, zPow_mul_coeff, toExpKey_add, add_sub_cancel_left, ex2Psi_def,
    evalMvPowerSeriesExp_coeff, hfib, Finset.sum_singleton]

/-! ### Diophantine Condition and Convergence -/

private lemma norm_two_pi_I : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

/-- For $0 < \omega < 1$, the Diophantine condition at $a = q^r$ for Example 2 is equivalent to
$|m_1(2 - 2r)\omega + m_2(2 + 2r)\omega - k| > c |m_1 + m_2|^{-\nu}$. -/
theorem ex2_diophantine_iff {ω : ℝ} (hω : 0 < ω ∧ ω < 1) (r : ℂ) {c ν : ℝ}
    (hc : 0 < c) (hν : 0 < ν) :
    DiophantineCond (ex2Q ω) r (ex2Alpha r) (qPow (ex2Q ω) r) (2 * Real.pi * c) ν ↔
      ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → ∀ k : ℤ, c * (multiDeg m : ℝ) ^ (-ν) <
        ‖((m 0 : ℂ) * (2 - 2 * r) + (m 1 : ℂ) * (2 + 2 * r)) * (ω : ℂ) - (k : ℂ)‖ := by
  have hlog : logBranch (ex2Q ω) = 2 * Real.pi * I * (ω : ℂ) := by
    rw [ex2_logBranch_fract, Int.fract_eq_self.mpr ⟨hω.1.le, hω.2⟩]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp
      (logBranch (qPow (ex2Q ω) r) - r * logBranch (ex2Q ω)) = 1 by
    rw [Complex.exp_sub, exp_logBranch (qPow_ne_zero _ _), ← qPow_def, div_self (qPow_ne_zero _ _)])
  have hnorm_id : ∀ (m : Fin 2 →₀ ℕ) (k : ℤ),
      ‖(r + multiDot m (ex2Alpha r)) * logBranch (ex2Q ω) - logBranch (qPow (ex2Q ω) r) -
          2 * Real.pi * (k : ℂ) * I‖ = (2 * Real.pi) *
        ‖((m 0 : ℂ) * (2 - 2 * r) + (m 1 : ℂ) * (2 + 2 * r)) * (ω : ℂ) - ((k + j : ℤ) : ℂ)‖ :=
    fun m k => by
      have hmd : multiDot m (ex2Alpha r) =
          (m 0 : ℂ) * (2 - 2 * r) + (m 1 : ℂ) * (2 + 2 * r) := by
        rw [multiDot_eq_sum, Fin.sum_univ_two, ex2Alpha_zero, ex2Alpha_one]
      rw [show (r + multiDot m (ex2Alpha r)) * logBranch (ex2Q ω) - logBranch (qPow (ex2Q ω) r) -
            2 * Real.pi * (k : ℂ) * I = (2 * Real.pi * I) * (((m 0 : ℂ) * (2 - 2 * r) +
              (m 1 : ℂ) * (2 + 2 * r)) * (ω : ℂ) - ((k + j : ℤ) : ℂ)) by
          rw [hmd]; push_cast
          linear_combination -hj + ((m 0 : ℂ) * (2 - 2 * r) + (m 1 : ℂ) * (2 + 2 * r)) * hlog,
        norm_mul, norm_two_pi_I]
  rw [diophantineCond_iff]
  refine ⟨fun ⟨_, _, hD⟩ m hm k => ?_, fun hadd => ⟨by positivity, hν, fun m hm k => ?_⟩⟩
  · have h := hD m hm (k - j); rw [hnorm_id m (k - j), sub_add_cancel, mul_assoc] at h
    exact lt_of_mul_lt_mul_left h hpi.le
  · rw [hnorm_id m k, mul_assoc]; exact mul_lt_mul_of_pos_left (hadd m hm (k + j)) hpi

/-- Convergence of Example 2 under the Diophantine condition at $a = q^r$, applying Theorem 1. -/
theorem ex2_converges_of_diophantine {q c00 r : ℂ} {c ν : ℝ}
    (hc : c00 ≠ 0) (hr : -1 < r.re ∧ r.re < 1)
    (hD : DiophantineCond q r (ex2Alpha r) (qPow q r) c ν) :
    HasPolydiscConvergence (ex2ReducedSol q c00 r hc (ex2_nores_of_diophantine hD)) ∧
      HasSectorConvergence (ex2Phi q c00 r hc hr (ex2_nores_of_diophantine hD)) := by
  set hnores := ex2_nores_of_diophantine hD
  have hφ₀_fin : (c00 • zPow r).support.Finite :=
    (Set.finite_singleton (toExpKey r)).subset fun e he => by
      rw [HahnSeries.mem_support, HahnSeries.coeff_smul, smul_eq_mul] at he
      exact HahnSeries.support_single_subset
        (by simpa [zPow_def, HahnSeries.mem_support] using right_ne_zero_of_mul he)
  have hthm1 := theorem_1 (ex2Phi_isFormalSolution hc hr hnores)
    (ex2Phi_hasLeadingLinearPart hc hr hnores) (ex2Phi_def q c00 r hc hr hnores) hφ₀_fin
    (fun e he => ex2Psi_support_re_pos hc hr hnores he) (ex2Alpha_re_pos hr)
    (fun e he => ex2Psi_support_mem_multiDot hc hr hnores he)
    (ex2_taylorExponentsInSemigroup q c00 r) (ex2L_natDegree hc) (ex2L_eval_zero_ne hc)
    (fun a ha => by
      rcases ha with rfl | hroot
      · exact hD
      · rw [(ex2L_root_iff hc a).mp hroot]; exact hD)
  let L' : Polynomial ℂ := (Polynomial.X - Polynomial.C (qPow q r)) ^ 2
  have hL'_deg : L'.natDegree = 2 := by
    rw [show L' = (Polynomial.X - Polynomial.C (qPow q r)) ^ 2 from rfl,
      (Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  obtain ⟨ν₁, _, hce⟩ := corollary_cor1 (L := L') (q := q) (lam := r) (α := ex2Alpha r)
    (n := 2) (c := c) (ν₀ := ν) ((Polynomial.monic_X_sub_C _).pow 2) hL'_deg
    (by simp [L', qPow_ne_zero]) (fun a ha => by
      rcases ha with rfl | hroot; · exact hD
      · simp only [L', Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sq_eq_zero_iff, sub_eq_zero] at hroot; rw [hroot]; exact hD)
  let M' : MvPolynomial (Sum (Fin 2) (Fin 3)) ℂ := MvPolynomial.C c00⁻¹ * ex2ReducedPoly q c00 r
  have hM' : IsAdmissibleReducedPoly M' := (isAdmissibleReducedPoly_iff M').mpr fun d hd =>
    (isAdmissibleReducedPoly_iff _).mp (ex2ReducedPoly_admissible q c00 r) d (by
      rw [MvPolynomial.mem_support_iff] at hd ⊢; rw [MvPolynomial.coeff_C_mul] at hd
      exact right_ne_zero_of_mul hd)
  have hspec := (isReducedSolution_iff ..).mp (ex2ReducedSol_spec q c00 r hc hnores)
  have hred' : IsReducedSolution L' q r (ex2Alpha r) M' (ex2ReducedSol q c00 r hc hnores) := by
    rw [isReducedSolution_iff]; refine ⟨hspec.1, ?_⟩; ext m
    have hcoeff := congr_arg (MvPowerSeries.coeff m) hspec.2
    rw [applyMvLinearOp_coeff, ex2L_def, Polynomial.eval_mul, Polynomial.eval_C] at hcoeff
    rw [applyMvLinearOp_coeff, evalReducedRHS_def, map_mul, MvPolynomial.aeval_C,
      ← evalReducedRHS_def]
    change _ = MvPowerSeries.coeff m (MvPowerSeries.C c00⁻¹ * _)
    rw [MvPowerSeries.coeff_C_mul, ← hcoeff]; dsimp only [L']; field_simp [hc]
  exact ⟨(hasSectorConvergence_of_reducedSolution hM' hred' hce (ex2Alpha_re_pos hr)).1, hthm1.2⟩

/-- Convergence of Example 2 for $0 < \omega < 1$ under the additive small-divisor condition. -/
theorem ex2_converges_of_diophantine_Ioo {ω : ℝ} {c00 r : ℂ} {c ν : ℝ}
    (hω : 0 < ω ∧ ω < 1) (hc0 : c00 ≠ 0) (hr : -1 < r.re ∧ r.re < 1) (hc : 0 < c) (hν : 0 < ν)
    (hD : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 → ∀ k : ℤ, c * (multiDeg m : ℝ) ^ (-ν) <
      ‖((m 0 : ℂ) * (2 - 2 * r) + (m 1 : ℂ) * (2 + 2 * r)) * (ω : ℂ) - (k : ℂ)‖) :
    let hDc := (ex2_diophantine_iff hω r hc hν).mpr hD
    HasPolydiscConvergence (ex2ReducedSol (ex2Q ω) c00 r hc0 (ex2_nores_of_diophantine hDc)) ∧
      HasSectorConvergence (ex2Phi (ex2Q ω) c00 r hc0 hr (ex2_nores_of_diophantine hDc)) :=
  ex2_converges_of_diophantine hc0 hr ((ex2_diophantine_iff hω r hc hν).mpr hD)

private lemma exists_int_poly_of_isAlgebraic {ω : ℝ} (halg : IsAlgebraic ℚ ω) :
    ∃ f : Polynomial ℤ, f ≠ 0 ∧ (f.map (algebraMap ℤ ℝ)).eval ω = 0 := by
  classical
  obtain ⟨p, hp0, hpeval⟩ := halg
  let D : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (p.coeff i).pos
  let f : Polynomial ℤ :=
    ∑ i ∈ p.support, Polynomial.monomial i (((D / (p.coeff i).den : ℕ) : ℤ) * (p.coeff i).num)
  have hf_map : f.map (algebraMap ℤ ℚ) = Polynomial.C (D : ℚ) * p := by
    rw [Polynomial.map_sum]; conv_rhs => rw [p.as_sum_support, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]; congr 1
    have hdiv : ((D / (p.coeff i).den : ℕ) : ℚ) = (D : ℚ) / ((p.coeff i).den : ℚ) :=
      Nat.cast_div (Finset.dvd_prod_of_mem (fun j => (p.coeff j).den) hi)
        (Nat.cast_ne_zero.mpr (p.coeff i).pos.ne')
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, hdiv]
    rw [div_mul_eq_mul_div, mul_div_assoc, Rat.num_div_den]
  refine ⟨f, fun h0 => by
    rw [h0, Polynomial.map_zero] at hf_map
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hD_pos.ne')) hp0 hf_map.symm,
    by rw [show algebraMap ℤ ℝ = (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) from rfl,
      ← Polynomial.map_map, hf_map, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, hpeval, mul_zero]⟩

/-- When $\omega \in \mathbb{R} \setminus \mathbb{Q}$ is algebraic over $\mathbb{Q}$ and
$\mathrm{Im}\,r \neq 0$, the Diophantine condition for Example 2 holds automatically. -/
theorem ex2_diophantine_of_algebraic {ω : ℝ} {r : ℂ}
    (halg : IsAlgebraic ℚ ω) (hω : Irrational ω) (hrim : r.im ≠ 0) :
    ∃ c > 0, ∃ ν > 0, DiophantineCond (ex2Q ω) r (ex2Alpha r) (qPow (ex2Q ω) r) c ν := by
  obtain ⟨f, hf0, hfeval⟩ := exists_int_poly_of_isAlgebraic halg
  obtain ⟨A, hA_pos, hLiouv⟩ := Liouville.exists_pos_real_of_irrational_root hω hf0 hfeval
  set ω' : ℝ := Int.fract ω; have hω'_pos : 0 < ω' := ex2_fract_pos_of_irrational hω
  set d : ℕ := f.natDegree; set ν : ℝ := (d : ℝ) + 1; have hν_pos : 0 < ν := by positivity
  set c₀ : ℝ := min (|r.im| * ω') (1 / (2 * A * (2 : ℝ) ^ d))
  have hc₀_pos : 0 < c₀ := lt_min (mul_pos (abs_pos.mpr hrim) hω'_pos) (by positivity)
  set c : ℝ := 2 * Real.pi * c₀; have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, ν, hν_pos, diophantineCond_of_exp_eq (qPow_ne_zero _ _)
    (qPow_def (ex2Q ω) r).symm hc_pos hν_pos fun m hm k => ?_⟩
  rw [show (r + multiDot m (ex2Alpha r)) * logBranch (ex2Q ω) - r * logBranch (ex2Q ω) -
        2 * Real.pi * (k : ℂ) * I = (2 * Real.pi * I) * (multiDot m (ex2Alpha r) * (ω' : ℂ) -
          (k : ℂ)) by rw [ex2_logBranch_fract]; dsimp only [ω']; ring,
    norm_mul, norm_two_pi_I, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (by positivity : (0 : ℝ) < 2 * Real.pi)
  have hdeg_pos : 0 < multiDeg m := multiDeg_pos_iff.mpr hm
  have hdeg_ge1 : (1 : ℝ) ≤ (multiDeg m : ℝ) := by exact_mod_cast hdeg_pos
  have hrpow_le1 : (multiDeg m : ℝ) ^ (-ν) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hdeg_ge1 (by linarith)
  by_cases hmeq : m 0 = m 1
  · have hm0_pos : 0 < m 0 := Nat.pos_of_ne_zero fun h0 => hm (Finsupp.ext fun i => by
      fin_cases i
      · exact h0
      · exact hmeq.symm.trans h0)
    have hdeg_eq : multiDeg m = 2 * m 0 := by rw [multiDeg_eq_sum, Fin.sum_univ_two, ← hmeq]; omega
    have hdot_eq : multiDot m (ex2Alpha r) = 4 * (m 0 : ℂ) := by
      rw [multiDot_eq_sum, Fin.sum_univ_two, ex2Alpha_zero, ex2Alpha_one, ← hmeq]; ring
    let a : ℤ := k + 4 * (m 0 : ℤ) * ⌊ω⌋
    rw [show multiDot m (ex2Alpha r) * (ω' : ℂ) - (k : ℂ) =
        ((4 * (m 0 : ℝ) * ω - (a : ℝ) : ℝ) : ℂ) by
      rw [hdot_eq]; dsimp only [a, ω']; rw [Int.fract]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    have hL := hLiouv a (4 * m 0 - 1)
    rw [show ((4 * m 0 - 1 : ℕ) : ℝ) + 1 = 4 * (m 0 : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ 4 * m 0)]; push_cast; ring] at hL
    have h4m_pos : (0 : ℝ) < 4 * (m 0 : ℝ) := by positivity
    have habs_eq : |4 * (m 0 : ℝ) * ω - (a : ℝ)| =
        (4 * (m 0 : ℝ)) * |ω - (a : ℝ) / (4 * (m 0 : ℝ))| := by
      rw [show 4 * (m 0 : ℝ) * ω - (a : ℝ) = (4 * (m 0 : ℝ)) * (ω - (a : ℝ) / (4 * (m 0 : ℝ))) by
        field_simp [h4m_pos.ne'], abs_mul, abs_of_pos h4m_pos]
    have hpow_eq : (4 * (m 0 : ℝ)) ^ d = (2 : ℝ) ^ d * (multiDeg m : ℝ) ^ d := by
      rw [show 4 * (m 0 : ℝ) = 2 * (multiDeg m : ℝ) by rw [hdeg_eq]; push_cast; ring, mul_pow]
    have hlb : 1 / (A * (2 : ℝ) ^ d) * (multiDeg m : ℝ) ^ (-(d : ℝ)) ≤
        |4 * (m 0 : ℝ) * ω - (a : ℝ)| := by
      have hmul_ge : (1 : ℝ) ≤ (2 : ℝ) ^ d * (multiDeg m : ℝ) ^ d *
          (|4 * (m 0 : ℝ) * ω - (a : ℝ)| * A) := by
        rw [← hpow_eq, habs_eq]
        have h4m_ge1 : (1 : ℝ) ≤ 4 * (m 0 : ℝ) := by
          have : (1 : ℝ) ≤ (m 0 : ℝ) := by exact_mod_cast hm0_pos
          linarith
        exact hL.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (abs_nonneg _) h4m_ge1) hA_pos.le) (by positivity))
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div, ← mul_inv,
        mul_comm (A * (2 : ℝ) ^ d), inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    have hlt_c : 1 / (2 * A * (2 : ℝ) ^ d) < 1 / (A * (2 : ℝ) ^ d) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) d]
    calc c₀ * (multiDeg m : ℝ) ^ (-ν)
        ≤ 1 / (2 * A * (2 : ℝ) ^ d) * (multiDeg m : ℝ) ^ (-ν) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos (by positivity) _).le
      _ < 1 / (A * (2 : ℝ) ^ d) * (multiDeg m : ℝ) ^ (-ν) :=
          mul_lt_mul_of_pos_right hlt_c (Real.rpow_pos_of_pos (by positivity) _)
      _ ≤ 1 / (A * (2 : ℝ) ^ d) * (multiDeg m : ℝ) ^ (-(d : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hdeg_ge1 (by dsimp only [ν]; linarith))
            (by positivity)
      _ ≤ |4 * (m 0 : ℝ) * ω - (a : ℝ)| := hlb
  · have him_eq : (multiDot m (ex2Alpha r) * (ω' : ℂ) - (k : ℂ)).im =
        2 * ((m 1 : ℝ) - (m 0 : ℝ)) * r.im * ω' := by
      rw [multiDot_eq_sum, Fin.sum_univ_two, ex2Alpha_zero, ex2Alpha_one]
      simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.natCast_re,
        Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat]; ring
    have hdiff_ge1 : (1 : ℝ) ≤ |(m 1 : ℝ) - (m 0 : ℝ)| := by
      exact_mod_cast (Int.one_le_abs (by omega) : (1 : ℤ) ≤ |(m 1 : ℤ) - (m 0 : ℤ)|)
    have him_ge : 2 * |r.im| * ω' ≤ ‖multiDot m (ex2Alpha r) * (ω' : ℂ) - (k : ℂ)‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      rw [him_eq, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hω'_pos]
      calc 2 * |r.im| * ω' = 2 * 1 * |r.im| * ω' := by ring
        _ ≤ 2 * |(m 1 : ℝ) - (m 0 : ℝ)| * |r.im| * ω' := by gcongr
    have hpos_term : 0 < |r.im| * ω' := mul_pos (abs_pos.mpr hrim) hω'_pos
    calc c₀ * (multiDeg m : ℝ) ^ (-ν)
        ≤ (|r.im| * ω') * 1 := mul_le_mul (min_le_left _ _) hrpow_le1 (by positivity) hpos_term.le
      _ < 2 * |r.im| * ω' := by linarith
      _ ≤ ‖multiDot m (ex2Alpha r) * (ω' : ℂ) - (k : ℂ)‖ := him_ge

/-- For any $c_{0,0} \neq 0$, $-1 < \mathrm{Re}\,r < 1$, $\mathrm{Im}\,r \neq 0$, and any
algebraic irrational $\omega$, `ex2ReducedSol` converges on a polydisc and `ex2Phi` converges
uniformly to a holomorphic function on every open sector. -/
theorem ex2_converges_of_algebraic {ω : ℝ} {c00 r : ℂ}
    (hc : c00 ≠ 0) (hr : -1 < r.re ∧ r.re < 1) (hrim : r.im ≠ 0)
    (halg : IsAlgebraic ℚ ω) (hω : Irrational ω) :
    HasPolydiscConvergence (ex2ReducedSol (ex2Q ω) c00 r hc (ex2_nores_of_im_ne_zero hω hrim)) ∧
      HasSectorConvergence (ex2Phi (ex2Q ω) c00 r hc hr (ex2_nores_of_im_ne_zero hω hrim)) := by
  obtain ⟨c, _, ν, _, hD⟩ := ex2_diophantine_of_algebraic halg hω hrim
  exact ex2_converges_of_diophantine hc hr hD

end

end Papers.arxiv_2209_09365
