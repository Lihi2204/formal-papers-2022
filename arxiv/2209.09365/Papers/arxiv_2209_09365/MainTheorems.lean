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
public import Papers.arxiv_2209_09365.SmallDivisors
public import Papers.arxiv_2209_09365.Majorant
public import Papers.arxiv_2209_09365.MainEstimate
public import Papers.arxiv_2209_09365.LiftGFPS
public import Papers.arxiv_2209_09365.Reduction
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fin.VecNotation

/-!
# Main Convergence Theorems, Line $\mathcal{L}$, Theorem 1 bis, and Classical Case

This module proves the main results of R. Gontsov, I. Goryuchkina, and A. Lastra,
*Small divisors in the problem of the convergence of generalized power series solutions of
$q$-difference equations* (`arXiv:2209.09365`):

- `theorem_1`: convergence under the Diophantine small-divisor condition for `q^λ` and all roots
  of `L(ξ)` with `deg L = n` and `L(0) ≠ 0`.
- `slopeLineL` and geometric line-`L` equivalences (`norm_qPow_*_iff_*LineL`).
- `theorem_1_bis_a` through `theorem_1_bis_e` (in both modulus and line-`L` forms).
- `classical_case_norm_qPow`, `classical_case_diophantine_iff`, `classical_case_convergence`.

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2209_09365

open Complex Polynomial MvPolynomial Pointwise

public section
private lemma isGFPS_tail_of_split {φ φ₀ ψ : HahnSeries ExpKey ℂ} {lam : ℂ}
    (hφ_gfps : IsGFPS φ) (hφ : φ = φ₀ + zPow lam * ψ) (hφ₀ : φ₀.support.Finite) : IsGFPS ψ := by
  have hψ : ψ = zPow (-lam) * (φ - φ₀) := by
    rw [hφ, add_sub_cancel_left, ← mul_assoc, ← zPow_add, neg_add_cancel, zPow_zero, one_mul]
  rw [hψ, sub_eq_add_neg]
  exact isGFPS_mul (isGFPS_zPow (-lam)) (isGFPS_add hφ_gfps
    (isGFPS_neg ((isGFPS_iff φ₀).mpr fun _ => hφ₀.subset fun _ he => he.1)))


/-! ### Part 3: Main Convergence Theorems, Line $\mathcal{L}$, Theorem 1 bis, and Classical Case -/

private noncomputable def monicNorm (L : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.C (L.leadingCoeff)⁻¹ * L

private lemma monicNorm_monic {L : Polynomial ℂ} (hL : L ≠ 0) : (monicNorm L).Monic := by
  rw [monicNorm, Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hL)

private lemma monicNorm_natDegree {L : Polynomial ℂ} (hL : L ≠ 0) :
    (monicNorm L).natDegree = L.natDegree :=
  Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hL))

private lemma monicNorm_eval_zero_iff {L : Polynomial ℂ} (hL : L ≠ 0) (x : ℂ) :
    (monicNorm L).eval x = 0 ↔ L.eval x = 0 := by
  rw [monicNorm, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero]
  exact or_iff_right (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hL))

private lemma applyLinearOp_C_mul (c : ℂ) (L : Polynomial ℂ) (q lam : ℂ)
    (ψ : HahnSeries ExpKey ℂ) :
    applyLinearOp (Polynomial.C c * L) q lam ψ = HahnSeries.C c * applyLinearOp L q lam ψ := by
  ext e
  rw [applyLinearOp_coeff, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    applyLinearOp_coeff, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]

section MainTheorems

variable {s n : ℕ} {F : MvPolynomial (Option (Fin (n + 1))) ℂ} {q : ℂ}
  {φ φ₀ ψ : HahnSeries ExpKey ℂ} {lam α₀ : ℂ} {L : Polynomial ℂ} {α : Fin s → ℂ} {c ν : ℝ}
  (hsol : IsFormalSolution F q φ) (hlead : HasLeadingLinearPart F q φ α₀ L)
  (hφ : φ = φ₀ + zPow lam * ψ) (hφ₀ : φ₀.support.Finite)
  (hψ_pos : ∀ e ∈ ψ.support, 0 < (ofExpKey e).re) (hα : ∀ i : Fin s, 0 < (α i).re)

include hsol hlead hφ hφ₀ hψ_pos

/-- Master convergence criterion: given a formal solution `φ = φ₀ + z^λ ψ` with semigroup-supported
Taylor remainder, non-resonance on `ψ.support`, and a chain estimate for the monic normalization
of `L`, the tail `ψ` lifts to a polydisc-convergent multivariate power series and `φ` converges
uniformly to a holomorphic function on every open sector of opening `< 2π`. -/
theorem hasSectorConvergence_of_taylor_and_monic_chain
    (htaylor : TaylorExponentsInSemigroup F q φ₀ lam α₀ L α)
    (hnores_ψ : ∀ e ∈ ψ.support, L.eval (qPow q lam * qPow q (ofExpKey e)) ≠ 0)
    (hchain : ∃ ν > 0, HasChainEstimate (Polynomial.C (L.leadingCoeff)⁻¹ * L) q lam α n ν) :
    (∃ ψm : MvPowerSeries (Fin s) ℂ,
      HasPolydiscConvergence ψm ∧ ψ = evalMvPowerSeriesExp α hα ψm) ∧
      HasSectorConvergence φ := by
  have hsol' := (isFormalSolution_iff F q φ).mp hsol
  have hlead' := (hasLeadingLinearPart_iff F q φ α₀ L).mp hlead
  obtain ⟨ν, _, hce⟩ := hchain
  let L' := monicNorm L
  have hL'_ne : ∀ m : Fin s →₀ ℕ, m ≠ 0 → L'.eval (qPow q lam * qProd q α m) ≠ 0 :=
    ((hasChainEstimate_iff L' q lam α n ν).mp hce).2.1
  obtain ⟨M, hM, hMeval⟩ := lift_taylorRemainder_to_admissible htaylor
  let M' : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ := MvPolynomial.C (L.leadingCoeff)⁻¹ * M
  have hM' : IsAdmissibleReducedPoly M' := (isAdmissibleReducedPoly_iff M').mpr fun d hd =>
    (isAdmissibleReducedPoly_iff M).mp hM d (by
      rw [MvPolynomial.mem_support_iff] at hd ⊢; rw [MvPolynomial.coeff_C_mul] at hd
      exact right_ne_zero_of_mul hd)
  have hψ_eq : applyLinearOp L' q lam ψ = evalGFPSReducedRHS q α M' ψ := by
    dsimp only [L', monicNorm, M']
    rw [applyLinearOp_C_mul, evalGFPSReducedRHS_def, map_mul, MvPolynomial.aeval_C,
      ← evalGFPSReducedRHS_def, hMeval ψ,
      applyLinearOp_eq_eval_taylorRemainder (α₀ := α₀) hlead'.2.1 (hφ ▸ hsol'.2)]; rfl
  have hnores_L' : ∀ e ∈ ψ.support, L'.eval (qPow q lam * qPow q (ofExpKey e)) ≠ 0 := fun e he =>
    fun h0 => hnores_ψ e he ((monicNorm_eval_zero_iff hlead'.1 _).mp h0)
  obtain ⟨ψm, ⟨hred, hψ_eq'⟩, _⟩ := lift_gfps_to_reduced hM' hα hL'_ne
    (isGFPS_tail_of_split hsol'.1 hφ hφ₀) hψ_pos hnores_L' hψ_eq
  obtain ⟨hpoly, _, hsec⟩ := hasSectorConvergence_of_reducedSolution hM' hred hce hα
  have hsec' := hsec φ₀ lam hφ₀; rw [← hψ_eq', ← hφ] at hsec'
  exact ⟨⟨ψm, hpoly, hψ_eq'⟩, hsec'⟩

variable (hψ_supp : ∀ e ∈ ψ.support, ∃ m : Fin s →₀ ℕ, m ≠ 0 ∧ ofExpKey e = multiDot m α)
  (htaylor : TaylorExponentsInSemigroup F q φ₀ lam α₀ L α)

include hψ_supp htaylor

private lemma hasSectorConvergence_of_monic_chain_and_supp
    (hchain : ∃ ν > 0, HasChainEstimate (monicNorm L) q lam α n ν) :
    (∃ ψm : MvPowerSeries (Fin s) ℂ,
      HasPolydiscConvergence ψm ∧ ψ = evalMvPowerSeriesExp α hα ψm) ∧
      HasSectorConvergence φ := by
  obtain ⟨ν₁, hν₁, hce⟩ := hchain
  have hL := ((hasLeadingLinearPart_iff F q φ α₀ L).mp hlead).1
  refine hasSectorConvergence_of_taylor_and_monic_chain hsol hlead hφ hφ₀ hψ_pos hα htaylor
    (fun e he => ?_) ⟨ν₁, hν₁, hce⟩
  obtain ⟨m, hm, hme⟩ := hψ_supp e he
  rw [hme, ← qProd_eq_qPow]
  exact fun h0 => ((hasChainEstimate_iff _ q lam α n ν₁).mp hce).2.1 m hm
    ((monicNorm_eval_zero_iff hL _).mpr h0)

/-- **Theorem 1**: if `φ = φ₀ + z^λ ψ` is a generalized formal power series solution of the
polynomial $q$-difference equation $F(z, y, \sigma y, \dots, \sigma^n y) = 0$ with leading
linearized polynomial $L$ satisfying $\deg L = n$ and $L(0) \neq 0$, and the Diophantine condition
holds for $q^\lambda$ and every root of $L$, then $\psi$ lifts to a polydisc-convergent
multivariate power series and $\varphi$ converges uniformly to a holomorphic function on every open
sector of opening $< 2\pi$ of sufficiently small radius. -/
theorem theorem_1 (hdeg : L.natDegree = n) (hL0 : L.eval 0 ≠ 0)
    (hD : ∀ a, (a = qPow q lam ∨ L.eval a = 0) → DiophantineCond q lam α a c ν) :
    (∃ ψm : MvPowerSeries (Fin s) ℂ,
      HasPolydiscConvergence ψm ∧ ψ = evalMvPowerSeriesExp α hα ψm) ∧
      HasSectorConvergence φ := by
  have hL := ((hasLeadingLinearPart_iff F q φ α₀ L).mp hlead).1
  exact hasSectorConvergence_of_monic_chain_and_supp hsol hlead hφ hφ₀ hψ_pos hα hψ_supp htaylor
    (corollary_cor1 (L := monicNorm L) (q := q) (lam := lam) (α := α) (n := n) (c := c) (ν₀ := ν)
      (monicNorm_monic hL) ((monicNorm_natDegree hL).trans hdeg)
      (fun h0 => hL0 ((monicNorm_eval_zero_iff hL 0).mp h0))
      (fun a ha => hD a (ha.imp_right (monicNorm_eval_zero_iff hL a).mp)))

end MainTheorems

/-! #### Geometric Line $\mathcal{L}$ Equivalences -/

/-- Slope $\ln |q| / \arg q$ of the separating line $\mathcal{L}$ through $0 \in \mathbb{C}$. -/
noncomputable def slopeLineL (q : ℂ) : ℝ := Real.log ‖q‖ / argNonneg q

theorem slopeLineL_def (q : ℂ) : slopeLineL q = Real.log ‖q‖ / argNonneg q := by rfl

private lemma qPow_re_eq (q α : ℂ) :
    (α * logBranch q).re = α.re * Real.log ‖q‖ - α.im * argNonneg q := by
  rw [Complex.mul_re, logBranch_re, logBranch_im]

/-- $|q^\alpha| < 1$ iff $\alpha$ lies strictly above the line $\mathcal{L}$ (for $\arg q > 0$). -/
theorem norm_qPow_lt_one_iff_aboveLineL {q : ℂ} (harg : 0 < argNonneg q) (α : ℂ) :
    ‖qPow q α‖ < 1 ↔ slopeLineL q * α.re < α.im := by
  rw [norm_qPow, Real.exp_lt_one_iff, qPow_re_eq, slopeLineL_def, sub_lt_zero, div_mul_eq_mul_div,
    div_lt_iff₀ harg, mul_comm (Real.log ‖q‖) α.re]

/-- $|q^\alpha| > 1$ iff $\alpha$ lies strictly under the line $\mathcal{L}$ (for $\arg q > 0$). -/
theorem norm_qPow_gt_one_iff_underLineL {q : ℂ} (harg : 0 < argNonneg q) (α : ℂ) :
    1 < ‖qPow q α‖ ↔ α.im < slopeLineL q * α.re := by
  rw [norm_qPow, Real.one_lt_exp_iff, qPow_re_eq, slopeLineL_def, sub_pos, div_mul_eq_mul_div,
    lt_div_iff₀ harg, mul_comm (Real.log ‖q‖) α.re]

/-- $|q^\alpha| = 1$ iff $\alpha$ lies on the line $\mathcal{L}$ (for $\arg q > 0$). -/
theorem norm_qPow_eq_one_iff_onLineL {q : ℂ} (harg : 0 < argNonneg q) (α : ℂ) :
    ‖qPow q α‖ = 1 ↔ α.im = slopeLineL q * α.re := by
  rw [norm_qPow, Real.exp_eq_one_iff, qPow_re_eq, slopeLineL_def, sub_eq_zero, div_mul_eq_mul_div,
    eq_div_iff harg.ne', mul_comm (Real.log ‖q‖) α.re]; exact eq_comm

/-- $|q^\alpha| \le 1$ iff $\alpha$ lies above or on the line $\mathcal{L}$ (for $\arg q > 0$). -/
theorem norm_qPow_le_one_iff_aboveOrOnLineL {q : ℂ} (harg : 0 < argNonneg q) (α : ℂ) :
    ‖qPow q α‖ ≤ 1 ↔ slopeLineL q * α.re ≤ α.im := by
  rw [norm_qPow, Real.exp_le_one_iff, qPow_re_eq, slopeLineL_def, sub_nonpos, div_mul_eq_mul_div,
    div_le_iff₀ harg, mul_comm (Real.log ‖q‖) α.re]

/-- $|q^\alpha| \ge 1$ iff $\alpha$ lies under or on the line $\mathcal{L}$ (for $\arg q > 0$). -/
theorem norm_qPow_ge_one_iff_underOrOnLineL {q : ℂ} (harg : 0 < argNonneg q) (α : ℂ) :
    1 ≤ ‖qPow q α‖ ↔ α.im ≤ slopeLineL q * α.re := by
  rw [norm_qPow, Real.one_le_exp_iff, qPow_re_eq, slopeLineL_def, sub_nonneg, div_mul_eq_mul_div,
    le_div_iff₀ harg, mul_comm (Real.log ‖q‖) α.re]

/-! #### Theorem 1 bis (a)–(e) -/

section Theorem1Bis

variable {s n : ℕ} {F : MvPolynomial (Option (Fin (n + 1))) ℂ} {q : ℂ}
  {φ φ₀ ψ : HahnSeries ExpKey ℂ} {lam α₀ : ℂ} {L : Polynomial ℂ} {α : Fin s → ℂ} {c ν : ℝ}
  (hsol : IsFormalSolution F q φ) (hlead : HasLeadingLinearPart F q φ α₀ L)
  (hφ : φ = φ₀ + zPow lam * ψ) (hφ₀ : φ₀.support.Finite)
  (hψ_pos : ∀ e ∈ ψ.support, 0 < (ofExpKey e).re) (hα : ∀ i : Fin s, 0 < (α i).re)
  (hψ_supp : ∀ e ∈ ψ.support, ∃ m : Fin s →₀ ℕ, m ≠ 0 ∧ ofExpKey e = multiDot m α)
  (htaylor : TaylorExponentsInSemigroup F q φ₀ lam α₀ L α)

include hsol hlead hφ hφ₀ hψ_pos hψ_supp htaylor

/-- **Theorem 1 bis, case (a)**: $L(0) \neq 0$, all $|q^{\alpha_i}| < 1$, and no resonance. -/
theorem theorem_1_bis_a (hL0 : L.eval 0 ≠ 0) (hq : ∀ i : Fin s, ‖qPow q (α i)‖ < 1)
    (hnores : ∀ m : Fin s →₀ ℕ, m ≠ 0 → L.eval (qPow q lam * qProd q α m) ≠ 0) :
    (∃ ψm : MvPowerSeries (Fin s) ℂ,
      HasPolydiscConvergence ψm ∧ ψ = evalMvPowerSeriesExp α hα ψm) ∧ HasSectorConvergence φ := by
  have hlead' := (hasLeadingLinearPart_iff F q φ α₀ L).mp hlead
  exact hasSectorConvergence_of_monic_chain_and_supp hsol hlead hφ hφ₀ hψ_pos hα hψ_supp htaylor
    (hasChainEstimate_bis_a (L := monicNorm L) (q := q) (lam := lam) (α := α) (n := n)
      (monicNorm_monic hlead'.1) ((monicNorm_natDegree hlead'.1).trans_le hlead'.2.1)
      (fun h0 => hL0 ((monicNorm_eval_zero_iff hlead'.1 0).mp h0)) hq
      (fun m hm h0 => hnores m hm ((monicNorm_eval_zero_iff hlead'.1 _).mp h0)))

/-- **Theorem 1 bis, case (b)**: $\deg L = n$, all $|q^{\alpha_i}| > 1$, and no resonance. -/
theorem theorem_1_bis_b (hdeg : L.natDegree = n) (hq : ∀ i : Fin s, 1 < ‖qPow q (α i)‖)
    (hnores : ∀ m : Fin s →₀ ℕ, m ≠ 0 → L.eval (qPow q lam * qProd q α m) ≠ 0) :
    (∃ ψm : MvPowerSeries (Fin s) ℂ,
      HasPolydiscConvergence ψm ∧ ψ = evalMvPowerSeriesExp α hα ψm) ∧ HasSectorConvergence φ := by
  have hL := ((hasLeadingLinearPart_iff F q φ α₀ L).mp hlead).1
  exact hasSectorConvergence_of_monic_chain_and_supp hsol hlead hφ hφ₀ hψ_pos hα hψ_supp htaylor
    (hasChainEstimate_bis_b (L := monicNorm L) (q := q) (lam := lam) (α := α) (n := n)
      (monicNorm_monic hL) ((monicNorm_natDegree hL).trans hdeg) hq
      (fun m hm h0 => hnores m hm ((monicNorm_eval_zero_iff hL _).mp h0)))

/-- **Theorem 1 bis, case (c)**: all $|q^{\alpha_i}| = 1$ and the Diophantine condition holds for
$q^\lambda$ and every root of $L$ on $\{|\xi| = |q^\lambda|\}$. -/
theorem theorem_1_bis_c (hq : ∀ i : Fin s, ‖qPow q (α i)‖ = 1)
    (hD : ∀ a, (a = qPow q lam ∨ (L.eval a = 0 ∧ ‖a‖ = ‖qPow q lam‖)) →
      DiophantineCond q lam α a c ν) :
    (∃ ψm : MvPowerSeries (Fin s) ℂ,
      HasPolydiscConvergence ψm ∧ ψ = evalMvPowerSeriesExp α hα ψm) ∧ HasSectorConvergence φ := by
  have hlead' := (hasLeadingLinearPart_iff F q φ α₀ L).mp hlead
  exact hasSectorConvergence_of_monic_chain_and_supp hsol hlead hφ hφ₀ hψ_pos hα hψ_supp htaylor
    (hasChainEstimate_bis_c (L := monicNorm L) (q := q) (lam := lam) (α := α) (n := n) (c := c)
      (ν₀ := ν) (monicNorm_monic hlead'.1) ((monicNorm_natDegree hlead'.1).trans_le hlead'.2.1) hq
      (fun a ha => hD a (ha.imp_right fun h => ⟨(monicNorm_eval_zero_iff hlead'.1 a).mp h.1, h.2⟩)))

/-- **Theorem 1 bis, case (d)**: $L(0) \neq 0$, all $|q^{\alpha_i}| \le 1$, and the Diophantine
condition holds for $q^\lambda$ and every root of $L$ in $\{|\xi| \le |q^\lambda|\}$. -/
theorem theorem_1_bis_d (hL0 : L.eval 0 ≠ 0) (hq : ∀ i : Fin s, ‖qPow q (α i)‖ ≤ 1)
    (hD : ∀ a, (a = qPow q lam ∨ (L.eval a = 0 ∧ ‖a‖ ≤ ‖qPow q lam‖)) →
      DiophantineCond q lam α a c ν) :
    (∃ ψm : MvPowerSeries (Fin s) ℂ,
      HasPolydiscConvergence ψm ∧ ψ = evalMvPowerSeriesExp α hα ψm) ∧ HasSectorConvergence φ := by
  have hlead' := (hasLeadingLinearPart_iff F q φ α₀ L).mp hlead
  exact hasSectorConvergence_of_monic_chain_and_supp hsol hlead hφ hφ₀ hψ_pos hα hψ_supp htaylor
    (hasChainEstimate_bis_d (L := monicNorm L) (q := q) (lam := lam) (α := α) (n := n) (c := c)
      (ν₀ := ν) (monicNorm_monic hlead'.1) ((monicNorm_natDegree hlead'.1).trans_le hlead'.2.1)
      (fun h0 => hL0 ((monicNorm_eval_zero_iff hlead'.1 0).mp h0)) hq
      (fun a ha => hD a (ha.imp_right fun h => ⟨(monicNorm_eval_zero_iff hlead'.1 a).mp h.1, h.2⟩)))

/-- **Theorem 1 bis, case (e)**: $\deg L = n$, all $|q^{\alpha_i}| \ge 1$, and the Diophantine
condition holds for $q^\lambda$ and every root of $L$ in $\{|\xi| \ge |q^\lambda|\}$. -/
theorem theorem_1_bis_e (hdeg : L.natDegree = n) (hq : ∀ i : Fin s, 1 ≤ ‖qPow q (α i)‖)
    (hD : ∀ a, (a = qPow q lam ∨ (L.eval a = 0 ∧ ‖qPow q lam‖ ≤ ‖a‖)) →
      DiophantineCond q lam α a c ν) :
    (∃ ψm : MvPowerSeries (Fin s) ℂ,
      HasPolydiscConvergence ψm ∧ ψ = evalMvPowerSeriesExp α hα ψm) ∧ HasSectorConvergence φ := by
  have hL := ((hasLeadingLinearPart_iff F q φ α₀ L).mp hlead).1
  exact hasSectorConvergence_of_monic_chain_and_supp hsol hlead hφ hφ₀ hψ_pos hα hψ_supp htaylor
    (hasChainEstimate_bis_e (L := monicNorm L) (q := q) (lam := lam) (α := α) (n := n) (c := c)
      (ν₀ := ν) (monicNorm_monic hL) ((monicNorm_natDegree hL).trans hdeg) hq
      (fun a ha => hD a (ha.imp_right fun h => ⟨(monicNorm_eval_zero_iff hL a).mp h.1, h.2⟩)))

/-- Geometric line-$\mathcal{L}$ form of Theorem 1 bis, case (a). -/
theorem theorem_1_bis_a_lineL (harg : 0 < argNonneg q) (hL0 : L.eval 0 ≠ 0)
    (hL_above : ∀ i : Fin s, slopeLineL q * (α i).re < (α i).im)
    (hnores : ∀ m : Fin s →₀ ℕ, m ≠ 0 → L.eval (qPow q lam * qProd q α m) ≠ 0) :
    (∃ ψm : MvPowerSeries (Fin s) ℂ,
      HasPolydiscConvergence ψm ∧ ψ = evalMvPowerSeriesExp α hα ψm) ∧ HasSectorConvergence φ :=
  theorem_1_bis_a hsol hlead hφ hφ₀ hψ_pos hα hψ_supp htaylor hL0
    (fun i => (norm_qPow_lt_one_iff_aboveLineL harg (α i)).mpr (hL_above i)) hnores

/-- Geometric line-$\mathcal{L}$ form of Theorem 1 bis, case (b). -/
theorem theorem_1_bis_b_lineL (harg : 0 < argNonneg q) (hdeg : L.natDegree = n)
    (hL_under : ∀ i : Fin s, (α i).im < slopeLineL q * (α i).re)
    (hnores : ∀ m : Fin s →₀ ℕ, m ≠ 0 → L.eval (qPow q lam * qProd q α m) ≠ 0) :
    (∃ ψm : MvPowerSeries (Fin s) ℂ,
      HasPolydiscConvergence ψm ∧ ψ = evalMvPowerSeriesExp α hα ψm) ∧ HasSectorConvergence φ :=
  theorem_1_bis_b hsol hlead hφ hφ₀ hψ_pos hα hψ_supp htaylor hdeg
    (fun i => (norm_qPow_gt_one_iff_underLineL harg (α i)).mpr (hL_under i)) hnores

/-- Geometric line-$\mathcal{L}$ form of Theorem 1 bis, case (c). -/
theorem theorem_1_bis_c_lineL (harg : 0 < argNonneg q)
    (hL_on : ∀ i : Fin s, (α i).im = slopeLineL q * (α i).re)
    (hD : ∀ a, (a = qPow q lam ∨ (L.eval a = 0 ∧ ‖a‖ = ‖qPow q lam‖)) →
      DiophantineCond q lam α a c ν) :
    (∃ ψm : MvPowerSeries (Fin s) ℂ,
      HasPolydiscConvergence ψm ∧ ψ = evalMvPowerSeriesExp α hα ψm) ∧ HasSectorConvergence φ :=
  theorem_1_bis_c hsol hlead hφ hφ₀ hψ_pos hα hψ_supp htaylor
    (fun i => (norm_qPow_eq_one_iff_onLineL harg (α i)).mpr (hL_on i)) hD

/-- Geometric line-$\mathcal{L}$ form of Theorem 1 bis, case (d). -/
theorem theorem_1_bis_d_lineL (harg : 0 < argNonneg q) (hL0 : L.eval 0 ≠ 0)
    (hL_ge : ∀ i : Fin s, slopeLineL q * (α i).re ≤ (α i).im)
    (hD : ∀ a, (a = qPow q lam ∨ (L.eval a = 0 ∧ ‖a‖ ≤ ‖qPow q lam‖)) →
      DiophantineCond q lam α a c ν) :
    (∃ ψm : MvPowerSeries (Fin s) ℂ,
      HasPolydiscConvergence ψm ∧ ψ = evalMvPowerSeriesExp α hα ψm) ∧ HasSectorConvergence φ :=
  theorem_1_bis_d hsol hlead hφ hφ₀ hψ_pos hα hψ_supp htaylor hL0
    (fun i => (norm_qPow_le_one_iff_aboveOrOnLineL harg (α i)).mpr (hL_ge i)) hD

/-- Geometric line-$\mathcal{L}$ form of Theorem 1 bis, case (e). -/
theorem theorem_1_bis_e_lineL (harg : 0 < argNonneg q) (hdeg : L.natDegree = n)
    (hL_le : ∀ i : Fin s, (α i).im ≤ slopeLineL q * (α i).re)
    (hD : ∀ a, (a = qPow q lam ∨ (L.eval a = 0 ∧ ‖qPow q lam‖ ≤ ‖a‖)) →
      DiophantineCond q lam α a c ν) :
    (∃ ψm : MvPowerSeries (Fin s) ℂ,
      HasPolydiscConvergence ψm ∧ ψ = evalMvPowerSeriesExp α hα ψm) ∧ HasSectorConvergence φ :=
  theorem_1_bis_e hsol hlead hφ hφ₀ hψ_pos hα hψ_supp htaylor hdeg
    (fun i => (norm_qPow_ge_one_iff_underOrOnLineL harg (α i)).mpr (hL_le i)) hD

end Theorem1Bis

/-! #### Classical Case Remark ($q = e^{2\pi i \omega}$, $\lambda = 0$, $\alpha_1 = 1$) -/

/-- In the classical case $q = e^{2\pi i \omega}$ ($\omega \in \mathbb{R}$), $|q^1| = 1$. -/
theorem classical_case_norm_qPow (ω : ℝ) :
    ‖qPow (Complex.exp (2 * Real.pi * I * (ω : ℂ))) 1‖ = 1 := by
  rw [qPow_one (Complex.exp_ne_zero _),
    show (2 : ℂ) * Real.pi * I * (ω : ℂ) = ((2 * Real.pi * ω : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- In the classical case $q = e^{2\pi i \omega}$, $\lambda = 0$, $s = 1$, $\alpha = ![1]$,
the Diophantine condition with constant $2\pi c$ is equivalent to the classical additive
Diophantine condition $|j\omega - (2\pi i)^{-1}\ln a - m| > c j^{-\nu}$. -/
theorem classical_case_diophantine_iff (ω : ℝ) (a : ℂ) {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) :
    DiophantineCond (Complex.exp (2 * Real.pi * I * (ω : ℂ))) 0 ![1] a (2 * Real.pi * c) ν ↔
      ∀ j : ℕ, j ≠ 0 → ∀ m : ℤ,
        c * (j : ℝ) ^ (-ν) < ‖(j : ℂ) * (ω : ℂ) - logBranch a / (2 * Real.pi * I) - (m : ℂ)‖ := by
  set q : ℂ := Complex.exp (2 * Real.pi * I * (ω : ℂ))
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2piI_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have h2piI_norm : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  obtain ⟨k₀, hk₀⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (exp_logBranch (q := q) (Complex.exp_ne_zero _))
  have hnorm_id : ∀ (j : ℕ) (k : ℤ),
      ‖(0 + (j : ℂ) * 1) * logBranch q - logBranch a - 2 * Real.pi * (k : ℂ) * I‖ =
        (2 * Real.pi) * ‖(j : ℂ) * (ω : ℂ) - logBranch a / (2 * Real.pi * I) -
          ((k - (j : ℤ) * k₀ : ℤ) : ℂ)‖ := fun j k => by
    rw [show (0 + (j : ℂ) * 1) * logBranch q - logBranch a - 2 * Real.pi * (k : ℂ) * I =
        (2 * Real.pi * I) * ((j : ℂ) * (ω : ℂ) - logBranch a / (2 * Real.pi * I) -
          ((k - (j : ℤ) * k₀ : ℤ) : ℂ)) by rw [hk₀]; push_cast; field_simp [h2piI_ne]; ring,
      norm_mul, h2piI_norm]
  rw [diophantineCond_iff]
  refine ⟨fun ⟨_, _, hD⟩ j hj m => ?_, fun hcl => ⟨by positivity, hν, fun m hm k => ?_⟩⟩
  · have h := hD (Finsupp.single 0 j) (Finsupp.single_ne_zero.mpr hj) (m + (j : ℤ) * k₀)
    rw [multiDeg_single, multiDot_single] at h; simp only [Matrix.cons_val_zero] at h
    rw [hnorm_id j (m + (j : ℤ) * k₀), add_sub_cancel_right, mul_assoc] at h
    exact lt_of_mul_lt_mul_left h hpi.le
  · have hm0_ne : m 0 ≠ 0 := fun h0 => hm (Finsupp.ext fun i => by fin_cases i; exact h0)
    have hdeg : multiDeg m = m 0 := by rw [multiDeg_eq_sum, Fin.sum_univ_one]
    have hdot : multiDot m ![1] = (m 0 : ℂ) * 1 := by rw [multiDot_eq_sum, Fin.sum_univ_one]; simp
    rw [hdeg, hdot, hnorm_id (m 0) k, mul_assoc]
    exact mul_lt_mul_of_pos_left (hcl (m 0) hm0_ne (k - (m 0 : ℤ) * k₀)) hpi

/-- **Classical case convergence**: specialization of Theorem 1 bis, case (c), to
$q = e^{2\pi i \omega}$, $\lambda = 0$, $s = 1$, $\alpha_1 = 1$. -/
theorem classical_case_convergence {n : ℕ} {F : MvPolynomial (Option (Fin (n + 1))) ℂ}
    {ω : ℝ} {φ φ₀ ψ : HahnSeries ExpKey ℂ} {α₀ : ℂ} {L : Polynomial ℂ} {c ν : ℝ}
    (hsol : IsFormalSolution F (Complex.exp (2 * Real.pi * I * (ω : ℂ))) φ)
    (hlead : HasLeadingLinearPart F (Complex.exp (2 * Real.pi * I * (ω : ℂ))) φ α₀ L)
    (hφ : φ = φ₀ + ψ) (hφ₀ : φ₀.support.Finite)
    (hψ_nat : ∀ e ∈ ψ.support, ∃ j : ℕ, 0 < j ∧ ofExpKey e = (j : ℂ))
    (htaylor :
      TaylorExponentsInSemigroup F (Complex.exp (2 * Real.pi * I * (ω : ℂ))) φ₀ 0 α₀ L ![1])
    (hc : 0 < c) (hν : 0 < ν)
    (hD : ∀ a, (a = 1 ∨ (L.eval a = 0 ∧ ‖a‖ = 1)) →
      ∀ j : ℕ, j ≠ 0 → ∀ m : ℤ,
        c * (j : ℝ) ^ (-ν) < ‖(j : ℂ) * (ω : ℂ) - logBranch a / (2 * Real.pi * I) - (m : ℂ)‖) :
    (∃ ψm : MvPowerSeries (Fin 1) ℂ, HasPolydiscConvergence ψm ∧
        ψ = evalMvPowerSeriesExp ![1] (fun i => by fin_cases i; simp) ψm) ∧
      HasSectorConvergence φ :=
  theorem_1_bis_c hsol hlead (by simpa [zPow_zero] using hφ) hφ₀
    (fun e he => by
      obtain ⟨j, hj, hje⟩ := hψ_nat e he; rw [hje, Complex.natCast_re]; exact Nat.cast_pos.mpr hj)
    (fun i => by fin_cases i; simp)
    (fun e he => by
      obtain ⟨j, hj, hje⟩ := hψ_nat e he
      exact ⟨Finsupp.single 0 j, Finsupp.single_ne_zero.mpr hj.ne',
        by rw [hje, multiDot_single]; simp⟩)
    htaylor (fun i => by fin_cases i; simpa using classical_case_norm_qPow ω)
    (fun a ha => by
      rw [qPow_zero, norm_one] at ha
      exact (classical_case_diophantine_iff ω a hc hν).mpr (hD a ha))

end

end Papers.arxiv_2209_09365
