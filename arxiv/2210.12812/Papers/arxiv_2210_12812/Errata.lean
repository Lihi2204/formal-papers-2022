module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarath Pattathil, Kaiqing Zhang, Asuman
   Ozdaglar, "Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with
   Parameter Convergence", arXiv:2210.12812v2, https://arxiv.org/abs/2210.12812. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12812.Background
public import Papers.arxiv_2210_12812.MarkovGamesCore
public import Papers.arxiv_2210_12812.MonotoneGamesExt
public import Papers.arxiv_2210_12812.TabularMatrixMWU

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

Machine-checked counterexamples for every verified statement discrepancy in the compiled source of
Pattathil, Zhang, and Ozdaglar, *Symmetric (Optimistic) Natural Policy Gradient for Multi-agent
Learning with Parameter Convergence* (`arXiv:2210.12812v2`), together with intended-domain
non-vacuity witnesses exercising the main theorems on non-degenerate `2 × 2` games.

## Main declarations

* `erratum_ncnc_midpoint_softmax`: midpoint softmax evaluation in `NPG_background.tex` line 49.
* `erratum_vanilla_npg_nu_sign`: partition-function sign in `Formulation.tex` Eq. (2.6) (line 74).
* `erratum_mwu_entropy_grad_sign`: entropy-gradient sign in `Appendix.tex` lines 100–115.
* `erratum_l2_maxNorm_missing_dim`: missing action-dimension factor in the `ℓ²` max-norm bound of
  `Appendix.tex` lines 239 and 414.
* `erratum_fa_matrix_missing_feature_scale`: missing feature left-inverse scaling in
  `FA_Matrix.tex` lines 166–173.
* `erratum_monotone_V0_theta_t_typo`: iterate-index typo `θ^t` in `V_0` of `General_Monotone.tex`
  line 133 and `Appendix.tex` lines 1040, 1187.
* `erratum_unreg_boundary_no_finite_param_NE`: non-existence of exact finite-parameter equilibria
  at `τ = 0` for boundary equilibria (`Markov.tex` line 143 Lemma 6.2, `Appendix.tex` lines 1265
  Lemma D.8 and 1780 Lemma E.7).
* `erratum_markov_def_para_eps_NE_unsat`: unsatisfiability of the printed inequality direction in
  `Markov.tex` line 119.
* `erratum_markov_param_sensitivity_tau_sq`: missing `1 / τ²` exponent in `Appendix.tex`
  lines 1470–1474.
* `erratum_monotone_entropy_not_lipschitz`: non-Lipschitzness of Shannon entropy on the simplex
  and independence of `IsLipschitzCosts` from Assumption 5.1 (`Appendix.tex` lines 992–994).
* `erratum_markov_sign_inconsistency`: sign inconsistencies in `Markov.tex` lines 24, 52, 173, 189,
  249 and `Appendix.tex` lines 1602, 1684, 1727, 1741–1767.
* `nonvacuous_tabular_matrix_game`, `nonvacuous_fa_matrix_game`, `nonvacuous_monotone_game`,
  `nonvacuous_markov_game`: joint intended-domain non-vacuity witnesses on non-degenerate `2 × 2`
  games across all four settings.

## Source correspondence

Every discrepancy witness corresponds 1-to-1 with the numbered items in
`README.md#formalization-notes` and the compiled LaTeX sources in
`arXiv:2210.12812v2` (`NPG_background.tex`, `Formulation.tex`, `FA_Matrix.tex`,
`General_Monotone.tex`, `Markov.tex`, `Appendix.tex`).

## Formalization Notes

This module provides the compiling witnesses referenced throughout
`README.md#formalization-notes`.
-/

public section

open Filter Set Topology ProbabilityTheory InformationTheory GameTheory
open scoped BigOperators ENNReal Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_12812

/-! ### Private utility lemmas -/

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) hexp
    _ = 1 := Real.log_exp 1

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right h1 hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) h2

private lemma isProbDist_fin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbDist (![a, b] : Fin 2 → ℝ) := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_two, hab]⟩
  fin_cases i <;> simpa

private lemma psiMatrix_fin1_eq_one :
    psiMatrix (Fin 1) (Fin 1) = (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
  ext a b
  have hv : (psiMatrix (Fin 1) (Fin 1) *ᵥ Pi.single b (1 : ℝ)) a =
      ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *ᵥ Pi.single b (1 : ℝ)) a := by
    rw [Matrix.one_mulVec]
    cases a with
    | inl i => rw [psiMatrix_mulVec_inl]
    | inr r =>
      rw [psiMatrix_mulVec_inr, Fin.sum_univ_one]
      have hr : r = 0 := Subsingleton.elim r 0
      subst hr; simp
  simpa [Matrix.mulVec_single, Matrix.col_apply] using hv

private lemma softmax_two_inl_strictMono {u₁ u₂ : Fin 1 ⊕ Fin 1 → ℝ}
    (hinr₁ : u₁ (Sum.inr 0) = 0) (hinr₂ : u₂ (Sum.inr 0) = 0)
    (hlt : u₁ (Sum.inl 0) < u₂ (Sum.inl 0)) :
    softmax u₁ (Sum.inl 0) < softmax u₂ (Sum.inl 0) := by
  rw [softmax_apply, softmax_apply]
  have hsum : ∀ u : Fin 1 ⊕ Fin 1 → ℝ, u (Sum.inr 0) = 0 →
      ∑ b : Fin 1 ⊕ Fin 1, Real.exp (u b) = Real.exp (u (Sum.inl 0)) + 1 := fun u hu ↦ by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one, hu, Real.exp_zero]
  rw [hsum u₁ hinr₁, hsum u₂ hinr₂]
  have he : Real.exp (u₁ (Sum.inl 0)) < Real.exp (u₂ (Sum.inl 0)) := Real.exp_lt_exp.mpr hlt
  have hp1 : 0 < Real.exp (u₁ (Sum.inl 0)) + 1 := by linarith [Real.exp_pos (u₁ (Sum.inl 0))]
  have hp2 : 0 < Real.exp (u₂ (Sum.inl 0)) + 1 := by linarith [Real.exp_pos (u₂ (Sum.inl 0))]
  rw [div_lt_div_iff₀ hp1 hp2]; nlinarith

private lemma matchingPennies_norm :
    ‖(Matrix.of fun a b : Fin 2 ↦ if a = b then (1 : ℝ) else -1)‖ = 1 := by
  set Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = b then (1 : ℝ) else -1
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a ↦
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b ↦ ?_
    fin_cases a <;> fin_cases b <;> simp [Q]
  · simpa [Q] using abs_matrix_entry_le_norm Q 0 0

private lemma matchingPennies_frobSq :
    matrixFrobSq (Matrix.of fun a b : Fin 2 ↦ if a = b then (1 : ℝ) else -1) = 4 := by
  rw [matrixFrobSq_def, Fin.sum_univ_two]
  simp; norm_num

/-! ### Part 1: Compiling Counterexamples for Verified Compiled-Source Discrepancies -/

/-- **Erratum 1 (`NPG_background.tex` line 49, proof of Lemma 2.2)**:
for `θ₁ = (0, 0)` and `θ₂ = (log 4, log 9)`, the midpoint softmax `g_{(θ₁ + θ₂)/2}` equals
`(2/5, 3/5)`, not `(1/3, 2/3)`. -/
theorem erratum_ncnc_midpoint_softmax :
    let θ₁ : Fin 2 → ℝ := ![0, 0]
    let θ₂ : Fin 2 → ℝ := ![Real.log 4, Real.log 9]
    softmax ((1 / 2 : ℝ) • (θ₁ + θ₂)) = ![2 / 5, 3 / 5] ∧
      softmax ((1 / 2 : ℝ) • (θ₁ + θ₂)) ≠ ![1 / 3, 2 / 3] := by
  intro θ₁ θ₂
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hexp0 : Real.exp (((1 / 2 : ℝ) • (θ₁ + θ₂)) 0) = 2 := by
    simp only [θ₁, θ₂, Pi.smul_apply, Pi.add_apply, Matrix.cons_val_zero, smul_eq_mul, zero_add,
      hlog4]
    rw [show (1 / 2 : ℝ) * (2 * Real.log 2) = Real.log 2 by ring, Real.exp_log (by norm_num)]
  have hexp1 : Real.exp (((1 / 2 : ℝ) • (θ₁ + θ₂)) 1) = 3 := by
    simp only [θ₁, θ₂, Pi.smul_apply, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      smul_eq_mul, zero_add, hlog9]
    rw [show (1 / 2 : ℝ) * (2 * Real.log 3) = Real.log 3 by ring, Real.exp_log (by norm_num)]
  have heq : softmax ((1 / 2 : ℝ) • (θ₁ + θ₂)) = ![2 / 5, 3 / 5] := by
    ext i
    rw [softmax_apply, Fin.sum_univ_two, hexp0, hexp1]
    fin_cases i
    · change Real.exp (((1 / 2 : ℝ) • (θ₁ + θ₂)) 0) / (2 + 3) = 2 / 5
      rw [hexp0]; norm_num
    · change Real.exp (((1 / 2 : ℝ) • (θ₁ + θ₂)) 1) / (2 + 3) = 3 / 5
      rw [hexp1]; norm_num
  refine ⟨heq, fun hne ↦ ?_⟩
  rw [heq] at hne
  have h0 := congrFun hne 0
  norm_num at h0

/-- **Erratum 2 (`Formulation.tex`, Eq. (2.6), line 74)**:
for `Q = 0`, `τ = 1`, `η = 1`, `θ = 0`, `ν = 0`, the printed right-hand side of
Eq. (2.6) (with `-η τ (log ∑ e^{ν(b')} - 1)`) evaluates to `1 - log 2`,
whereas the Fisher-NPG update `vanillaNPGStepNu` evaluates to `log 2 - 1 ≠ 1 - log 2`. -/
theorem erratum_vanilla_npg_nu_sign :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (0 : ℝ)
    let τ : ℝ := 1
    let η : ℝ := 1
    let θ : Fin 2 → ℝ := 0
    let ν : Fin 2 → ℝ := 0
    let printedRHS : ℝ := (1 - η * τ) * ν 0 + η * (Qᵀ *ᵥ softmax θ) 0 -
      η * τ * (Real.log (∑ b' : Fin 2, Real.exp (ν b')) - 1)
    printedRHS = 1 - Real.log 2 ∧
      vanillaNPGStepNu Q τ η θ ν 0 = Real.log 2 - 1 ∧
      printedRHS ≠ vanillaNPGStepNu Q τ η θ ν 0 := by
  intro Q τ η θ ν printedRHS
  have hQ0 : Q = 0 := by ext a b; simp [Q]
  have hprint : printedRHS = 1 - Real.log 2 := by
    simp only [printedRHS, τ, η, θ, ν, hQ0, Matrix.transpose_zero, Matrix.zero_mulVec,
      Pi.zero_apply, Fin.sum_univ_two, Real.exp_zero]
    norm_num
  have htrue : vanillaNPGStepNu Q τ η θ ν 0 = Real.log 2 - 1 := by
    have hgrad := congrFun (vanillaNPGStepNu_eq_grad_form Q τ η θ ν) 0
    rw [hgrad]
    simp only [hQ0, τ, η, θ, ν, Matrix.transpose_zero, Matrix.zero_mulVec, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, softmax_zero, Fintype.card_fin,
      Nat.cast_ofNat, Real.log_inv]
    ring
  refine ⟨hprint, htrue, ?_⟩
  rw [hprint, htrue]
  linarith [log_two_lt_one]

/-- **Erratum 3 (`Appendix.tex` lines 100–115)**:
for `Q = 0`, `τ = 1`, `z* = ((1/2, 1/2), (1/2, 1/2))`, `z = ((1/4, 3/4), (1/2, 1/2))`,
using `+τ ∇H(z) = -τ (1 + log z)` (`-negEntropyGrad`) yields a strictly positive inner product
`⟨(-negEntropyGrad g, -negEntropyGrad h), z* - z⟩ > 0`, violating the printed bound
`≤ -τ (KL(z* ‖ z) + KL(z ‖ z*)) ≤ 0`. -/
theorem erratum_mwu_entropy_grad_sign :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (0 : ℝ)
    let τ : ℝ := 1
    let gStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let hStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let g : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let h : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    IsProbDist gStar ∧ IsProbDist hStar ∧ IsProbDist g ∧ IsProbDist h ∧
      entrRegMatrixSaddle Q τ = (gStar, hStar) ∧
      0 < vecInner (-negEntropyGrad g) (gStar - g) + vecInner (-negEntropyGrad h) (hStar - h) ∧
      ¬ (vecInner (-negEntropyGrad g) (gStar - g) + vecInner (-negEntropyGrad h) (hStar - h) ≤
        -τ * (pairKL (gStar, hStar) (g, h) + pairKL (g, h) (gStar, hStar))) := by
  intro Q τ gStar hStar g h
  have hQ0 : Q = 0 := by ext a b; simp [Q]
  have hgS : IsProbDist gStar := isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hhS : IsProbDist hStar := isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hg : IsProbDist g := isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hh : IsProbDist h := isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hg_pos : ∀ a : Fin 2, 0 < g a := fun a ↦ by fin_cases a <;> norm_num [g]
  have hh_pos : ∀ b : Fin 2, 0 < h b := fun b ↦ by fin_cases b <;> norm_num [h]
  have hgS_pos : ∀ a : Fin 2, 0 < gStar a := fun a ↦ by fin_cases a <;> norm_num [gStar]
  have hs_gh : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (entrRegMatrixPayoff Q τ) gStar hStar := by
    rw [entrRegMatrixPayoff_saddle_iff_softmax Q one_pos hgS hhS]
    constructor <;> ext i <;>
      simp only [hQ0, Matrix.transpose_zero, Matrix.zero_mulVec, Pi.zero_apply, neg_zero,
        zero_div] <;>
      have h0 : (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := rfl <;>
      rw [h0, softmax_zero] <;> fin_cases i <;> norm_num [gStar, hStar]
  have hsaddle : entrRegMatrixSaddle Q τ = (gStar, hStar) := by
    obtain ⟨z, _, huniq⟩ := existsUnique_entrRegMatrixSaddle Q one_pos
    exact (huniq _ (entrRegMatrixSaddle_spec Q zero_le_one)).trans
      (huniq (gStar, hStar) ⟨hgS, hhS, hs_gh⟩).symm
  have hmwu := lemma_MWU_b_eq Q one_pos 1 (z := (g, h)) hg hh hg_pos hh_pos
  rw [hsaddle] at hmwu
  have hinner_eq :
      pairInner (regGameOperator Q τ (g, h)) ((gStar, hStar) - (g, h)) =
        vecInner (negEntropyGrad g) (gStar - g) + vecInner (negEntropyGrad h) (hStar - h) := by
    change vecInner (Q *ᵥ h + τ • negEntropyGrad g) (gStar - g) +
      vecInner (-(Qᵀ *ᵥ g) + τ • negEntropyGrad h) (hStar - h) = _
    simp [hQ0, τ]
  have hneg_eq :
      vecInner (-negEntropyGrad g) (gStar - g) + vecInner (-negEntropyGrad h) (hStar - h) =
        pairKL (g, h) (gStar, hStar) + pairKL (gStar, hStar) (g, h) := by
    have hneg1 : vecInner (-negEntropyGrad g) (gStar - g) =
        -vecInner (negEntropyGrad g) (gStar - g) := by
      simp [vecInner_apply, Finset.sum_neg_distrib]
    have hneg2 : vecInner (-negEntropyGrad h) (hStar - h) =
        -vecInner (negEntropyGrad h) (hStar - h) := by
      simp [vecInner_apply, Finset.sum_neg_distrib]
    rw [hinner_eq] at hmwu; linarith
  have hg_ne : g ≠ gStar := fun heq ↦ by have h0 := congrFun heq 0; norm_num [g, gStar] at h0
  have hkl1_pos : 0 < discreteKLDiv g gStar := by
    have hnn := discreteKLDiv_nonneg hg.nonneg hgS.nonneg hg.sum_eq_one hgS.sum_eq_one
      fun a ha ↦ absurd ha (hgS_pos a).ne'
    exact lt_of_le_of_ne hnn fun h0 ↦ hg_ne ((discreteKLDiv_eq_zero_iff hg hgS hgS_pos).mp h0.symm)
  have hkl2_nn : 0 ≤ pairKL (gStar, hStar) (g, h) :=
    pairKL_nonneg hgS hhS hg hh (fun a ha ↦ absurd ha (hg_pos a).ne')
      (fun b hb ↦ absurd hb (hh_pos b).ne')
  have hkl1_pair : 0 < pairKL (g, h) (gStar, hStar) := by
    rw [pairKL_def, discreteKLDiv_self]; linarith
  exact ⟨hgS, hhS, hg, hh, hsaddle, by linarith, by linarith⟩

/-- **Erratum 4 (`Appendix.tex` lines 239 and 414, proofs of Theorem B.6 and
Theorem 3.4)**:
for `Q = [[1, -1], [1, -1]]` (`‖Q‖ = 1`) and valid probability distributions `h₁ = (1, 0)`,
`h₂ = (0, 1)`, `‖Q (h₁ - h₂)‖₂² = 8 > 4 = ‖Q‖² ‖h₁ - h₂‖₁²`. -/
theorem erratum_l2_maxNorm_missing_dim :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ b ↦ if b = 0 then (1 : ℝ) else -1
    let h₁ : Fin 2 → ℝ := ![1, 0]
    let h₂ : Fin 2 → ℝ := ![0, 1]
    IsProbDist h₁ ∧ IsProbDist h₂ ∧ ‖Q‖ = 1 ∧
      l2NormSq (Q *ᵥ (h₁ - h₂)) = 8 ∧
      ‖Q‖ ^ 2 * GameTheory.l1NormVec (h₁ - h₂) ^ 2 = 4 ∧
      ‖Q‖ ^ 2 * GameTheory.l1NormVec (h₁ - h₂) ^ 2 < l2NormSq (Q *ᵥ (h₁ - h₂)) := by
  intro Q h₁ h₂
  have hh₁ : IsProbDist h₁ := isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hh₂ : IsProbDist h₂ := isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hQnorm : ‖Q‖ = 1 := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a ↦
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b ↦ ?_
      fin_cases a <;> fin_cases b <;> simp [Q]
    · simpa [Q] using abs_matrix_entry_le_norm Q 0 0
  have hl2 : l2NormSq (Q *ᵥ (h₁ - h₂)) = 8 := by
    rw [l2NormSq_apply, Fin.sum_univ_two]
    simp [Q, h₁, h₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hl1 : GameTheory.l1NormVec (h₁ - h₂) = 2 := by
    rw [GameTheory.l1NormVec_apply, Fin.sum_univ_two]; simp [h₁, h₂]; norm_num
  refine ⟨hh₁, hh₂, hQnorm, hl2, ?_, ?_⟩
  · rw [hQnorm, hl1]; norm_num
  · rw [hQnorm, hl1, hl2]; norm_num

/-- **Erratum 5 (`FA_Matrix.tex` lines 166–173)**:
under Assumption 4.1 (`Φ = [M | 0]` with invertible `M`), rescaling `M₁ = c · I₁` (`c > 0`) leaves
the initial policy `z₀` and saddle point `z*` invariant while scaling `‖θ₁ - θ*‖₂²` by `c⁻²`, so
for sufficiently small `c > 0` the first iterate strictly violates the unscaled Theorem 3.4 bound.
-/
theorem erratum_fa_matrix_missing_feature_scale :
    let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun a b ↦
      match a, b with
      | Sum.inl _, Sum.inl _ => 1
      | _, _ => 0
    let M₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let τ : ℝ := 1
    let η : ℝ := 1 / 8
    let ν₀ : Fin 1 → ℝ := ![1]
    let Qtilde := (psiMatrix (Fin 1) (Fin 1))ᵀ * Q * psiMatrix (Fin 1) (Fin 1)
    let zStar := entrRegMatrixSaddle Qtilde τ
    let νStar := onpgFALimitNu (R₁ := Fin 1) (R₂ := Fin 1) M₂ Q τ zStar.1
    ∃ c : ℝ, 0 < c ∧
      let M₁ : Matrix (Fin 1) (Fin 1) ℝ := c • (1 : Matrix (Fin 1) (Fin 1) ℝ)
      let θStar := onpgFALimitTheta (R₁ := Fin 1) (R₂ := Fin 1) M₁ Q τ zStar.2
      let θ₀ := θStar
      let s1 := onpgFAIter (R₁ := Fin 1) (R₂ := Fin 1) M₁ M₂ Q η τ θ₀ ν₀ 1
      let z0 := onpgFAPolicy (R₁ := Fin 1) (R₂ := Fin 1) M₁ M₂
        (onpgFAIter (R₁ := Fin 1) (R₂ := Fin 1) M₁ M₂ Q η τ θ₀ ν₀ 0)
      let V0_unscaled := l2NormSq (θ₀ - θStar) + l2NormSq (ν₀ - νStar) +
        (2 / (η * τ)) * ((1 + (1 - η * τ) ^ 2 / (η * τ)) *
          (4 * η ^ 2 * ‖Q‖ ^ 2 * pairKL zStar z0))
      IsUnit M₁.det ∧ IsUnit M₂.det ∧ ‖Q‖ = 1 ∧ matrixFrobSq Q = 1 ∧
        2 * η * (τ + ‖Q‖) ≤ 1 ∧ 4 * η * ‖Q‖ ≤ 1 ∧
        V0_unscaled < l2NormSq (s1.θ - θStar) + l2NormSq (s1.ν - νStar) := by
  intro Q M₂ τ η ν₀ Qtilde zStar νStar
  have hQtilde : Qtilde = Q := by
    simp only [Qtilde, psiMatrix_fin1_eq_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hQnorm : ‖Q‖ = 1 := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a ↦
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b ↦ ?_
      rcases a with i | i <;> rcases b with j | j <;> simp [Q]
    · simpa [Q] using abs_matrix_entry_le_norm Q (Sum.inl 0) (Sum.inl 0)
  have hQfrob : matrixFrobSq Q = 1 := by
    rw [matrixFrobSq_def, Fintype.sum_sum_type]; simp [Q, Fintype.sum_sum_type]
  have hQT : Qᵀ = Q := by ext a b; rcases a with i | i <;> rcases b with j | j <;> simp [Q]
  have hQ_inl : ∀ v : Fin 1 ⊕ Fin 1 → ℝ, (Q *ᵥ v) (Sum.inl 0) = v (Sum.inl 0) := fun v ↦ by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Q]
  have hQ_inr : ∀ v : Fin 1 ⊕ Fin 1 → ℝ, (Q *ᵥ v) (Sum.inr 0) = 0 := fun v ↦ by
    simp [Matrix.mulVec, dotProduct, Q]
  have hM₂ : IsUnit M₂.det := by simp [M₂]
  obtain ⟨hgS, hhS, hsS⟩ := entrRegMatrixSaddle_spec Qtilde zero_le_one
  obtain ⟨hgS_sm, hhS_sm⟩ := (entrRegMatrixPayoff_saddle_iff_softmax Qtilde one_pos hgS hhS).mp hsS
  have hgS_lt_one : zStar.1 (Sum.inl 0) < 1 := by
    have hsum : zStar.1 (Sum.inl 0) + zStar.1 (Sum.inr 0) = 1 := by
      have h1 := hgS.sum_eq_one
      rwa [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one] at h1
    have hpos : 0 < zStar.1 (Sum.inr 0) := by rw [hgS_sm]; exact softmax_pos _ _
    linarith
  let νBar1 : Fin 1 ⊕ Fin 1 → ℝ :=
    (1 - η * τ) • ((featureMatrix (R := Fin 1) M₂)ᵀ *ᵥ ν₀) + η • (Qtildeᵀ *ᵥ zStar.1)
  have hνBar1_inl : νBar1 (Sum.inl 0) = (1 - η * τ) * 1 + η * zStar.1 (Sum.inl 0) := by
    simp only [νBar1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, featureMatrix_transpose_mulVec_inl,
      hQtilde, hQT, hQ_inl, M₂, Matrix.transpose_one, Matrix.one_mulVec, ν₀, Matrix.cons_val_zero]
  have hνBar1_inr : νBar1 (Sum.inr 0) = 0 := by
    simp only [νBar1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, featureMatrix_transpose_mulVec_inr,
      hQtilde, hQT, hQ_inr, mul_zero, add_zero]
  have hδ_pos : 0 < softmax νBar1 (Sum.inl 0) - zStar.2 (Sum.inl 0) := by
    rw [sub_pos, hhS_sm]
    refine softmax_two_inl_strictMono ?_ hνBar1_inr ?_
    · simp only [hQtilde, hQT, hQ_inr, zero_div]
    · have hlt : (Qtildeᵀ *ᵥ zStar.1) (Sum.inl 0) = zStar.1 (Sum.inl 0) := by
        rw [hQtilde, hQT, hQ_inl]
      change (Qtildeᵀ *ᵥ zStar.1) (Sum.inl 0) / τ < νBar1 (Sum.inl 0)
      rw [hlt, hνBar1_inl]; dsimp only [η, τ]; linarith
  set δ : ℝ := softmax νBar1 (Sum.inl 0) - zStar.2 (Sum.inl 0)
  set z0_fixed : (Fin 1 ⊕ Fin 1 → ℝ) × (Fin 1 ⊕ Fin 1 → ℝ) :=
    (zStar.1, logLinearPolicy (R := Fin 1) M₂ ν₀)
  set B : ℝ := l2NormSq (ν₀ - νStar) +
    (2 / (η * τ)) * ((1 + (1 - η * τ) ^ 2 / (η * τ)) *
      (4 * η ^ 2 * ‖Q‖ ^ 2 * pairKL zStar z0_fixed))
  have hB_nn : 0 ≤ B := by
    have hkl_nn : 0 ≤ pairKL zStar z0_fixed :=
      pairKL_nonneg hgS hhS hgS
        (by dsimp only [z0_fixed]; rw [logLinearPolicy_def]; exact isProbDist_softmax _)
        (fun a ha ↦ absurd ha (by rw [hgS_sm]; exact (softmax_pos _ a).ne'))
        (fun b hb ↦ absurd hb
          (by dsimp only [z0_fixed]; rw [logLinearPolicy_def]; exact (softmax_pos _ b).ne'))
    have h1 : 0 ≤ l2NormSq (ν₀ - νStar) := l2NormSq_nonneg _
    have h2 : 0 ≤ (2 / (η * τ)) * ((1 + (1 - η * τ) ^ 2 / (η * τ)) *
        (4 * η ^ 2 * ‖Q‖ ^ 2 * pairKL zStar z0_fixed)) := by dsimp only [η, τ]; positivity
    dsimp only [B]; linarith
  set c : ℝ := (η * δ) / (Real.sqrt (B + 1) + 1)
  have hc_pos : 0 < c := by dsimp only [c, η]; positivity
  refine ⟨c, hc_pos, ?_⟩
  intro M₁ θStar θ₀ s1 z0 V0_unscaled
  have hM₁_det : M₁.det = c := by simp [M₁]
  have hM₁ : IsUnit M₁.det := hM₁_det.symm ▸ IsUnit.mk0 c hc_pos.ne'
  have hlim := logLinearPolicy_onpgFALimit_eq (R₁ := Fin 1) (R₂ := Fin 1) hM₁ hM₂ Q one_pos
  have hz0_eq : z0 = z0_fixed :=
    Prod.ext (show logLinearPolicy (R := Fin 1) M₁ θStar = zStar.1 from hlim.1) rfl
  have hV0_eq : V0_unscaled = B := by
    simp only [V0_unscaled, θ₀, sub_self, l2NormSq_zero, zero_add, hz0_eq, B]
  have hνBar_pol : logLinearPolicy (R := Fin 1) M₂ s1.νBar = softmax νBar1 := by
    have hsnd := congrArg Prod.snd
      (onpgFA_policy_eq_tabular_psi (R₁ := Fin 1) (R₂ := Fin 1) hM₁ hM₂ Q η τ θ₀ ν₀ 1).2
    change logLinearPolicy (R := Fin 1) M₂ s1.νBar =
      softmax (onpgIter Qtilde η τ ((featureMatrix (R := Fin 1) M₁)ᵀ *ᵥ θ₀)
        ((featureMatrix (R := Fin 1) M₂)ᵀ *ᵥ ν₀) 1).νBar at hsnd
    rw [hsnd, onpgIter_nuBar_succ, onpgIter_zero]
    have hsm_θ0 : softmax ((featureMatrix (R := Fin 1) M₁)ᵀ *ᵥ θ₀) = zStar.1 := by
      rw [← logLinearPolicy_def]; exact hlim.1
    rw [hsm_θ0]
  have hrec := (onpgFA_param_error_recursion (R₁ := Fin 1) (R₂ := Fin 1) M₁ M₂ Q one_ne_zero η
    θ₀ ν₀ zStar.1 zStar.2 0).1
  rw [onpgFAIter_zero] at hrec
  set w : Fin 1 → ℝ :=
    (leftInvBlock (R := Fin 1) M₁ * pTildeMatrix (Fin 1) (Fin 1) * Q) *ᵥ (zStar.2 - softmax νBar1)
  have hθ_diff : s1.θ - θStar = η • w := by
    change (onpgFAIter (R₁ := Fin 1) (R₂ := Fin 1) M₁ M₂ Q η 1 θ₀ ν₀ (0 + 1)).θ -
      onpgFALimitTheta (R₁ := Fin 1) (R₂ := Fin 1) M₁ Q 1 zStar.2 = η • w
    rw [hrec]
    change (1 - η * 1) • (θStar - θStar) +
      η • ((leftInvBlock (R := Fin 1) M₁ * pTildeMatrix (Fin 1) (Fin 1) * Q) *ᵥ
        (zStar.2 - logLinearPolicy (R := Fin 1) M₂ s1.νBar)) = η • w
    rw [sub_self, smul_zero, zero_add, hνBar_pol]
  have hcw : c * w 0 = -δ := by
    have hlift := featureMatrix_transpose_mulVec_leftInvBlock_pTilde (R := Fin 1) hM₁
      (Q *ᵥ (zStar.2 - softmax νBar1)) (Sum.inl 0)
    rw [featureMatrix_transpose_mulVec_inl, psiMatrix_transpose, psiMatrix_mulVec_inl,
      Fin.sum_univ_one] at hlift
    have hw_eq : leftInvBlock (R := Fin 1) M₁ *ᵥ
        (pTildeMatrix (Fin 1) (Fin 1) *ᵥ (Q *ᵥ (zStar.2 - softmax νBar1))) = w := by
      simp only [w, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hw_eq, hQ_inl, hQ_inr] at hlift
    have hM1w : (M₁ᵀ *ᵥ w) 0 = c * w 0 := by simp [M₁, Matrix.transpose_smul, Matrix.smul_mulVec]
    rw [hM1w] at hlift
    simp only [Pi.sub_apply, Fintype.card_fin, Nat.cast_one, inv_one, one_mul, sub_zero] at hlift
    linarith
  have hw0 : w 0 = -δ / c := by rw [eq_div_iff hc_pos.ne', mul_comm]; exact hcw
  have hθ_sq : l2NormSq (s1.θ - θStar) = (Real.sqrt (B + 1) + 1) ^ 2 := by
    rw [l2NormSq_apply, Fin.sum_univ_one, hθ_diff, Pi.smul_apply, smul_eq_mul, hw0]
    have hratio : η * (-δ / c) = -(Real.sqrt (B + 1) + 1) := by
      dsimp only [c]
      have hη_ne : η ≠ 0 := by norm_num [η]
      have hden : Real.sqrt (B + 1) + 1 ≠ 0 := by positivity
      field_simp [hη_ne, hδ_pos.ne', hden]
    rw [hratio, neg_sq]
  have hgt : B < (Real.sqrt (B + 1) + 1) ^ 2 := by
    have hsq : Real.sqrt (B + 1) ^ 2 = B + 1 := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (B + 1)]
  refine ⟨hM₁, hM₂, hQnorm, hQfrob, ?_, ?_, ?_⟩
  · rw [hQnorm]; dsimp only [η, τ]; norm_num
  · rw [hQnorm]; dsimp only [η]; norm_num
  · rw [hV0_eq, hθ_sq]; linarith [l2NormSq_nonneg (s1.ν - νStar)]

/-- **Erratum 6 (`General_Monotone.tex` line 133, Theorem 5.3; `Appendix.tex`
lines 1040, Theorem D.6, and 1187, Theorem D.7)**:
for `ι = Fin 1`, `A = Fin 2`, constant zero cost `f = 0`, `F = 0` (`L = 0`), `τ = 1`, `η = 1/4`,
and `θ₀ = (1, 0)`, at `t = 5` the printed `V₀(t)` using `θ^t` instead of `θ^0` is strictly
violated by Optimistic NPG, Extragradient NPG, and Proximal Point NPG. -/
theorem erratum_monotone_V0_theta_t_typo :
    let f : Fin 1 → (Fin 1 → Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
    let F : (Fin 1 → Fin 2 → ℝ) → (Fin 1 → Fin 2 → ℝ) := fun _ _ _ ↦ 0
    let τ : ℝ := 1
    let η : ℝ := 1 / 4
    let θ₀ : Fin 1 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then (1 : ℝ) else 0
    let θStar : Fin 1 → Fin 2 → ℝ := 0
    let ppTheta : ℕ → Fin 1 → Fin 2 → ℝ := fun k _ a ↦ (3 / 4 : ℝ) ^ k * θ₀ 0 a
    IsPseudoGradientOn f F ∧ IsMonotonePseudoGrad F ∧ IsSmoothPseudoGrad 0 F ∧
      0 < η ∧ η < 1 / (2 * ((Fintype.card (Fin 1) : ℝ) + 4) * 0 + 2 * τ) ∧
      ppTheta 0 = θ₀ ∧ IsPPMonotoneTrajectory F η τ ppTheta ∧
      (1 - η * τ / 2) ^ 5 * profileL2NormSq (ogdaMonotoneTheta F η τ θ₀ θ₀ 5 - θStar) <
        profileL2NormSq (ogdaMonotoneTheta F η τ θ₀ θ₀ 6 - θStar) ∧
      (1 - η * τ / 2) ^ 5 * profileL2NormSq (egMonotoneTheta F η τ θ₀ 5 - θStar) <
        profileL2NormSq (egMonotoneTheta F η τ θ₀ 6 - θStar) ∧
      (1 - η * τ / 2) ^ 5 * profileL2NormSq (ppTheta 5 - θStar) <
        profileL2NormSq (ppTheta 6 - θStar) := by
  intro f F τ η θ₀ θStar ppTheta
  have hgrad : IsPseudoGradientOn f F := fun z _ i ↦ by
    have hclm : monoVecInnerCLM (F z i) = 0 := by
      ext v; simp [F, monoVecInnerCLM_apply, vecInner_apply]
    rw [hclm]; exact hasFDerivAt_const (0 : ℝ) (z i)
  have hmono : IsMonotonePseudoGrad F := fun _ _ _ _ ↦ by simp [F, profileInner_def, vecInner_apply]
  have hsmooth : IsSmoothPseudoGrad 0 F := fun _ _ _ _ ↦ by
    simp [F, profileL2NormSq_def, l2NormSq_apply]
  have hpp0 : ppTheta 0 = θ₀ := by ext i a; simp [ppTheta, θ₀]
  have hpp : IsPPMonotoneTrajectory F η τ ppTheta := fun t i ↦ by
    ext a
    simp only [ppTheta, F, η, τ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_zero, sub_zero,
      pow_succ']; ring
  have hogda_eq : ∀ k : ℕ, ogdaMonotoneTheta F η τ θ₀ θ₀ k = ppTheta k := by
    intro k; induction k with
    | zero => rw [ogdaMonotoneTheta_zero, hpp0]
    | succ k ih =>
      ext i a; rw [ogdaMonotoneTheta_succ, ih]
      simp only [ppTheta, F, η, τ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_zero, sub_zero,
        pow_succ']; ring
  have heg_eq : ∀ k : ℕ, egMonotoneTheta F η τ θ₀ k = ppTheta k := by
    intro k; induction k with
    | zero => rw [egMonotoneTheta_zero, hpp0]
    | succ k ih =>
      ext i a; rw [egMonotoneTheta_succ, ih]
      simp only [ppTheta, F, η, τ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_zero, sub_zero,
        pow_succ']; ring
  have hnorm : ∀ k : ℕ, profileL2NormSq (ppTheta k - θStar) = ((3 / 4 : ℝ) ^ k) ^ 2 := fun k ↦ by
    rw [profileL2NormSq_def, Fin.sum_univ_one, l2NormSq_apply, Fin.sum_univ_two]
    simp [ppTheta, θStar, θ₀]
  have hineq : (1 - η * τ / 2) ^ 5 * profileL2NormSq (ppTheta 5 - θStar) <
      profileL2NormSq (ppTheta 6 - θStar) := by
    rw [hnorm 5, hnorm 6]; dsimp only [η, τ]; norm_num
  refine ⟨hgrad, hmono, hsmooth, by norm_num [η], by norm_num [η, τ], hpp0, hpp, ?_, ?_, hineq⟩
  · rwa [hogda_eq 5, hogda_eq 6]
  · rwa [heg_eq 5, heg_eq 6]

/-- **Erratum 7 (`Markov.tex` line 143, Lemma 6.2; `Appendix.tex` lines 1265,
Lemma D.8, and 1780, Lemma E.7)**:
at `τ = 0`, an exact (`ε = 0`) finite-parameter softmax equilibrium need not exist when the unique
equilibrium lies on the boundary of the simplex, across tabular Markov games, linear-FA Markov
games, and linear-FA monotone games. -/
theorem erratum_unreg_boundary_no_finite_param_NE :
    let G_tab : ZeroSumMarkovGame (Fin 1) (Fin 2) (Fin 2) :=
      { reward := fun _ a _ ↦ if a = 0 then (0 : ℝ) else 1
        reward_nonneg := fun _ a _ ↦ by split_ifs <;> norm_num
        reward_le_one := fun _ a _ ↦ by split_ifs <;> norm_num
        trans := fun _ _ _ ↦ PMF.pure 0
        γ := 0
        hγ_nonneg := le_rfl
        hγ_lt_one := zero_lt_one }
    let G_fa : ZeroSumMarkovGame (Fin 1) (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) :=
      { reward := fun _ a _ ↦ match a with | Sum.inl _ => (0 : ℝ) | Sum.inr _ => 1
        reward_nonneg := fun _ a _ ↦ by cases a <;> norm_num
        reward_le_one := fun _ a _ ↦ by cases a <;> norm_num
        trans := fun _ _ _ ↦ PMF.pure 0
        γ := 0
        hγ_nonneg := le_rfl
        hγ_lt_one := zero_lt_one }
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f_mono : Fin 1 → (Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ) → ℝ := fun _ z ↦ z 0 (Sum.inr 0)
    let F_mono : (Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ) → (Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ) :=
      fun _ _ a ↦ match a with | Sum.inl _ => (0 : ℝ) | Sum.inr _ => 1
    (¬ ∃ θ ν, IsParamNashMG G_tab 0 θ ν) ∧
      (¬ ∃ θ ν, IsFAInClassNashMG (R₁ := Fin 1) (R₂ := Fin 1)
        (fun _ ↦ M) (fun _ ↦ M) G_fa 0 θ ν) ∧
      (IsUnit M.det ∧ IsPseudoGradientOn f_mono F_mono ∧ IsMonotonePseudoGrad F_mono ∧
        IsSmoothPseudoGrad 0 F_mono ∧
        ¬ ∃ θ : Fin 1 → Fin 1 → ℝ, IsInClassNE f_mono (fun _ ↦ faPolicy (R := Fin 1) M) θ) := by
  intro G_tab G_fa M f_mono F_mono
  have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
  have hval_tab : ∀ (g h : Fin 1 → Fin 2 → ℝ), IsMGPolicy g → IsMGPolicy h →
      mgValue G_tab 0 g h 0 = g 0 1 := fun g h hg hh ↦ by
    rw [mgValue_eq G_tab 0 hg hh 0, entrRegMatrixPayoff_def, matrixPayoff_def]
    change (∑ a : Fin 2, ∑ b : Fin 2, g 0 a * mgQMat G_tab (mgValue G_tab 0 g h) 0 a b * h 0 b) -
      0 * shannonEntropy (g 0) + 0 * shannonEntropy (h 0) = g 0 1
    simp only [mgQMat_apply, G_tab, zero_mul, add_zero, sub_zero, Fin.sum_univ_two, ↓reduceIte,
      h1ne0, mul_zero, zero_add, mul_one]
    have hsum : h 0 0 + h 0 1 = 1 := by simpa [Fin.sum_univ_two] using (hh 0).sum_eq_one
    rw [← mul_add, hsum, mul_one]
  have hval_fa : ∀ (g h : Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ), IsMGPolicy g → IsMGPolicy h →
      mgValue G_fa 0 g h 0 = g 0 (Sum.inr 0) := fun g h hg hh ↦ by
    rw [mgValue_eq G_fa 0 hg hh 0, entrRegMatrixPayoff_def, matrixPayoff_def]
    change (∑ a : Fin 1 ⊕ Fin 1, ∑ b : Fin 1 ⊕ Fin 1,
      g 0 a * mgQMat G_fa (mgValue G_fa 0 g h) 0 a b * h 0 b) -
      0 * shannonEntropy (g 0) + 0 * shannonEntropy (h 0) = g 0 (Sum.inr 0)
    simp only [mgQMat_apply, G_fa, zero_mul, add_zero, sub_zero, Fintype.sum_sum_type,
      Fin.sum_univ_one, mul_zero, zero_add, mul_one]
    have hsum : h 0 (Sum.inl 0) + h 0 (Sum.inr 0) = 1 := by
      have h1 := (hh 0).sum_eq_one
      rwa [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one] at h1
    rw [← mul_add, hsum, mul_one]
  have htab : ¬ ∃ θ ν, IsParamNashMG G_tab 0 θ ν := by
    rintro ⟨θ, ν, hne⟩
    set p : ℝ := softmax (θ 0) 1
    have hp : 0 < p := softmax_pos (θ 0) 1
    let θ' : Fin 1 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then Real.log (2 / p) else 0
    have hle := (hne 0).2 θ'
    rw [add_zero, hval_tab _ _ (isMGPolicy_softmax θ) (isMGPolicy_softmax ν),
      hval_tab _ _ (isMGPolicy_softmax θ') (isMGPolicy_softmax ν)] at hle
    have hsm : softmax (θ' 0) 1 = p / (2 + p) := by
      rw [softmax_apply, Fin.sum_univ_two]
      simp only [θ', ↓reduceIte, h1ne0, Real.exp_zero, Real.exp_log (div_pos two_pos hp)]
      field_simp [hp.ne']
    rw [hsm] at hle
    have hlt : p / (2 + p) < p := by rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  have hloglin_eval : ∀ v : Fin 1 → ℝ,
      logLinearPolicy (R := Fin 1) M v (Sum.inr 0) = 1 / (Real.exp (v 0) + 1) := fun v ↦ by
    rw [logLinearPolicy_def, softmax_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
      Fin.sum_univ_one, featureMatrix_transpose_mulVec_inl, featureMatrix_transpose_mulVec_inr]
    simp [M]
  have hfa : ¬ ∃ θ ν, IsFAInClassNashMG (R₁ := Fin 1) (R₂ := Fin 1)
      (fun _ ↦ M) (fun _ ↦ M) G_fa 0 θ ν := by
    rintro ⟨θ, ν, hne⟩
    set p : ℝ := logLinearPolicy (R := Fin 1) M (θ 0) (Sum.inr 0)
    have hp : 0 < p := by dsimp only [p]; rw [logLinearPolicy_def]; exact softmax_pos _ _
    let θ' : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ Real.log (2 / p)
    have hle := (hne 0).2 θ'
    have hpol : ∀ ψ : Fin 1 → Fin 1 → ℝ,
        IsMGPolicy (fun s' ↦ logLinearPolicy (R := Fin 1) M (ψ s')) := fun ψ s' ↦ by
      dsimp only; rw [logLinearPolicy_def]; exact isProbDist_softmax _
    rw [add_zero, hval_fa _ _ (hpol θ) (hpol ν), hval_fa _ _ (hpol θ') (hpol ν)] at hle
    have hsm : logLinearPolicy (R := Fin 1) M (θ' 0) (Sum.inr 0) = p / (2 + p) := by
      rw [hloglin_eval]; simp only [θ', Real.exp_log (div_pos two_pos hp)]; field_simp [hp.ne']
    rw [hsm] at hle
    have hlt : p / (2 + p) < p := by rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  have hmono_grad : IsPseudoGradientOn f_mono F_mono := fun z _ i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hfun : (fun g : (Fin 1 ⊕ Fin 1) → ℝ ↦ f_mono 0 (Function.update z 0 g)) =
        fun g ↦ monoVecInnerCLM (F_mono z 0) g := by
      ext g; simp [f_mono, F_mono, monoVecInnerCLM_apply, vecInner_apply, Fintype.sum_sum_type]
    rw [hfun]; exact (monoVecInnerCLM (F_mono z 0)).hasFDerivAt
  have hmono_mon : IsMonotonePseudoGrad F_mono := fun _ _ _ _ ↦ by
    simp [F_mono, profileInner_def, vecInner_apply]
  have hmono_sm : IsSmoothPseudoGrad 0 F_mono := fun _ _ _ _ ↦ by
    simp [F_mono, profileL2NormSq_def, l2NormSq_apply]
  have hmono_noNE : ¬ ∃ θ : Fin 1 → Fin 1 → ℝ,
      IsInClassNE f_mono (fun _ ↦ faPolicy (R := Fin 1) M) θ := by
    rintro ⟨θ, hne⟩
    have hpol_eq : ∀ v : Fin 1 → ℝ,
        faPolicy (R := Fin 1) M v = logLinearPolicy (R := Fin 1) M v := fun _ ↦ rfl
    set p : ℝ := logLinearPolicy (R := Fin 1) M (θ 0) (Sum.inr 0)
    have hp : 0 < p := by dsimp only [p]; rw [logLinearPolicy_def]; exact softmax_pos _ _
    have hle := (isInClassNE_iff.mp hne) 0 (fun _ ↦ Real.log (2 / p))
    simp only [f_mono, Function.update_self, hpol_eq] at hle
    have hsm : logLinearPolicy (R := Fin 1) M (fun _ ↦ Real.log (2 / p)) (Sum.inr 0) =
        p / (2 + p) := by
      rw [hloglin_eval, Real.exp_log (div_pos two_pos hp)]; field_simp [hp.ne']
    rw [hsm] at hle
    have hlt : p / (2 + p) < p := by rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  exact ⟨htab, hfa, by simp [M], hmono_grad, hmono_mon, hmono_sm, hmono_noNE⟩

/-- **Erratum 8 (`Markov.tex` line 119)**:
the printed inequality direction
`V^{θ̃, ν}(s) - ε ≥ V^{θ̃, ν̃}(s) ≥ V^{θ, ν̃}(s) + ε` is unsatisfiable for every Markov game,
every `τ`, every `ε > 0`, and every `(θ̃, ν̃)` (take `ν = ν̃`). -/
theorem erratum_markov_def_para_eps_NE_unsat {S A B : Type*}
    [Fintype S] [Nonempty S] [Fintype A] [Fintype B]
    (G : ZeroSumMarkovGame S A B) (τ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (θTilde : S → A → ℝ) (νTilde : S → B → ℝ) :
    ¬ (∀ (s : S) (θ : S → A → ℝ) (ν : S → B → ℝ),
      mgValue G τ (fun s' ↦ softmax (θTilde s')) (fun s' ↦ softmax (ν s')) s - ε ≥
        mgValue G τ (fun s' ↦ softmax (θTilde s')) (fun s' ↦ softmax (νTilde s')) s ∧
      mgValue G τ (fun s' ↦ softmax (θTilde s')) (fun s' ↦ softmax (νTilde s')) s ≥
        mgValue G τ (fun s' ↦ softmax (θ s')) (fun s' ↦ softmax (νTilde s')) s + ε) := by
  intro h
  obtain ⟨s⟩ := ‹Nonempty S›
  have h1 := (h s θTilde νTilde).1
  linarith

/-- **Erratum 9 (`Appendix.tex` lines 1470–1474, proof of Theorem 6.3)**:
for `1 × 1` matrices `Q₁ = [1]`, `Q₂ = [0]` and `τ = 1/4`,
`‖θ*_{Q₁} - θ*_{Q₂}‖₂² = 16`, strictly exceeding both printed `1 / τ` bounds (`4` and `8`). -/
theorem erratum_markov_param_sensitivity_tau_sq :
    let Q₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let Q₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let τ : ℝ := 1 / 4
    l2NormSq (mgMatrixOptTheta Q₁ τ - mgMatrixOptTheta Q₂ τ) = 16 ∧
      (1 / τ) * l2NormSq (Q₁ *ᵥ (entrRegMatrixSaddle Q₁ τ).2 -
        Q₂ *ᵥ (entrRegMatrixSaddle Q₂ τ).2) = 4 ∧
      (1 / τ) * l2NormSq (Q₁ *ᵥ (entrRegMatrixSaddle Q₁ τ).2 -
        Q₂ *ᵥ (entrRegMatrixSaddle Q₂ τ).2) <
        l2NormSq (mgMatrixOptTheta Q₁ τ - mgMatrixOptTheta Q₂ τ) ∧
      ∀ C : ℝ, (2 / τ) * (1 + C ^ 2 * matrixFrobSq Q₂) * matrixFrobSq (Q₁ - Q₂) = 8 ∧
        (2 / τ) * (1 + C ^ 2 * matrixFrobSq Q₂) * matrixFrobSq (Q₁ - Q₂) <
          l2NormSq (mgMatrixOptTheta Q₁ τ - mgMatrixOptTheta Q₂ τ) := by
  intro Q₁ Q₂ τ
  have hτ_ne : τ ≠ 0 := by norm_num [τ]
  have hopt_eval : ∀ Q : Matrix (Fin 1) (Fin 1) ℝ,
      mgMatrixOptTheta Q τ = -(τ⁻¹ • (Q *ᵥ (entrRegMatrixSaddle Q τ).2)) := fun Q ↦ by
    rw [mgMatrixOptTheta_eq_onpgLimit]
    have hcon := (onpg_single_player_contraction Q hτ_ne τ⁻¹ 0 (entrRegMatrixSaddle Q τ).2).1
    have h1 : (1 - τ⁻¹ * τ) = 0 := by rw [inv_mul_cancel₀ hτ_ne, sub_self]
    rw [h1, zero_smul, zero_smul, zero_sub, sub_eq_zero] at hcon
    exact hcon.symm
  have hh1 : (entrRegMatrixSaddle Q₁ τ).2 0 = 1 := by
    simpa [Fin.sum_univ_one] using (entrRegMatrixSaddle_spec Q₁ (by norm_num [τ])).2.1.sum_eq_one
  have hQ1v : (Q₁ *ᵥ (entrRegMatrixSaddle Q₁ τ).2) 0 = 1 := by
    simp [Matrix.mulVec, dotProduct, Q₁, hh1]
  have hQ2v : (Q₂ *ᵥ (entrRegMatrixSaddle Q₂ τ).2) 0 = 0 := by simp [Q₂]
  have hl2_param : l2NormSq (mgMatrixOptTheta Q₁ τ - mgMatrixOptTheta Q₂ τ) = 16 := by
    rw [hopt_eval Q₁, hopt_eval Q₂, l2NormSq_apply, Fin.sum_univ_one]
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hQ1v, hQ2v, τ]; norm_num
  have hl2_rhs : (1 / τ) * l2NormSq (Q₁ *ᵥ (entrRegMatrixSaddle Q₁ τ).2 -
      Q₂ *ᵥ (entrRegMatrixSaddle Q₂ τ).2) = 4 := by
    rw [l2NormSq_apply, Fin.sum_univ_one]; simp only [Pi.sub_apply, hQ1v, hQ2v, τ]; norm_num
  have hfrob2 : matrixFrobSq Q₂ = 0 := by
    rw [matrixFrobSq_def, Fin.sum_univ_one, Fin.sum_univ_one]; simp [Q₂]
  have hfrob12 : matrixFrobSq (Q₁ - Q₂) = 1 := by
    rw [matrixFrobSq_def, Fin.sum_univ_one, Fin.sum_univ_one]; simp [Q₁, Q₂]
  refine ⟨hl2_param, hl2_rhs, by linarith, fun C ↦ ?_⟩
  rw [hfrob2, hfrob12, hl2_param]
  constructor <;> dsimp only [τ] <;> norm_num

/-- **Erratum 10 (`Appendix.tex` lines 992–994, proof of Corollary 5.5)**:
1. Shannon entropy `shannonEntropy` is not globally Lipschitz on the probability simplex (`Fin 2`),
   so `f_i^τ(g) = f_i(g) - τ H(g_i)` is not Lipschitz on `Δ^N` despite being continuous on a
   compact domain.
2. Assumption 5.1 (`IsPseudoGradientOn f F`, `IsMonotonePseudoGrad F`, `IsSmoothPseudoGrad 0 F`)
   does not imply `IsLipschitzCosts M f` for any `M : ℝ`, because `IsPseudoGradientOn` only
   constrains `∂f_i/∂g_i`. -/
theorem erratum_monotone_entropy_not_lipschitz :
    (¬ ∃ M : ℝ, ∀ p q : Fin 2 → ℝ, IsProbDist p → IsProbDist q →
      |shannonEntropy p - shannonEntropy q| ≤ M * l2Dist p q) ∧
    (¬ ∀ (f : Fin 2 → (Fin 2 → Fin 2 → ℝ) → ℝ) (F : (Fin 2 → Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ)),
      IsPseudoGradientOn f F → IsMonotonePseudoGrad F → IsSmoothPseudoGrad 0 F →
        ∃ M : ℝ, IsLipschitzCosts M f) := by
  constructor
  · rintro ⟨M, hM⟩
    set K : ℝ := |M| + 2
    have hK : 2 ≤ K := by dsimp only [K]; linarith [abs_nonneg M]
    set δ : ℝ := (Real.exp (2 * K))⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr (Real.exp_pos _)
    have hexp_gt : (2 : ℝ) < Real.exp (2 * K) := by
      have h1 := Real.add_one_le_exp (2 * K)
      linarith
    have hδ_lt : δ < 1 / 2 := by
      dsimp only [δ]
      rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
      linarith
    have hp : IsProbDist (![1, 0] : Fin 2 → ℝ) := isProbDist_fin2 zero_le_one le_rfl (by norm_num)
    have hq : IsProbDist (![1 - δ, δ] : Fin 2 → ℝ) :=
      isProbDist_fin2 (by linarith) hδ_pos.le (by ring)
    have hHp : shannonEntropy (![1, 0] : Fin 2 → ℝ) = 0 := by
      rw [shannonEntropy_eq_neg_sum_mul_log, Fin.sum_univ_two]
      simp
    have hHq_ge : 2 * K * δ ≤ shannonEntropy (![1 - δ, δ] : Fin 2 → ℝ) := by
      rw [shannonEntropy_eq_neg_sum_mul_log, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hlog1 : Real.log (1 - δ) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have hterm1 : 0 ≤ -((1 - δ) * Real.log (1 - δ)) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog1)
      have hlogδ : Real.log δ = -(2 * K) := by
        dsimp only [δ]; rw [Real.log_inv, Real.log_exp]
      have heq : -( (1 - δ) * Real.log (1 - δ) + δ * Real.log δ ) =
          -((1 - δ) * Real.log (1 - δ)) + 2 * K * δ := by
        rw [hlogδ]; ring
      linarith
    have hdist_le : l2Dist (![1 - δ, δ] : Fin 2 → ℝ) ![1, 0] ≤ 2 * δ := by
      have hsq : l2Dist (![1 - δ, δ] : Fin 2 → ℝ) ![1, 0] ^ 2 ≤ (2 * δ) ^ 2 := by
        rw [← l2NormSq_sub_eq_l2Dist_sq, l2NormSq_apply, Fin.sum_univ_two]
        simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [sq_nonneg δ]
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (l2Dist_nonneg _ _), Real.sqrt_sq (by linarith)] at hrt
      exact hrt
    have hbd := hM ![1 - δ, δ] ![1, 0] hq hp
    have hM_le : M * l2Dist (![1 - δ, δ] : Fin 2 → ℝ) ![1, 0] ≤ |M| * (2 * δ) := by
      calc M * l2Dist (![1 - δ, δ] : Fin 2 → ℝ) ![1, 0]
          ≤ |M| * l2Dist (![1 - δ, δ] : Fin 2 → ℝ) ![1, 0] :=
            mul_le_mul_of_nonneg_right (le_abs_self M) (l2Dist_nonneg _ _)
        _ ≤ |M| * (2 * δ) := mul_le_mul_of_nonneg_left hdist_le (abs_nonneg M)
    have habs : shannonEntropy (![1 - δ, δ] : Fin 2 → ℝ) ≤
        |shannonEntropy (![1 - δ, δ] : Fin 2 → ℝ) - shannonEntropy (![1, 0] : Fin 2 → ℝ)| := by
      rw [hHp, sub_zero]
      exact le_abs_self _
    have hcontra : 2 * K * δ ≤ |M| * (2 * δ) := hHq_ge.trans (habs.trans (hbd.trans hM_le))
    have : K ≤ |M| := by nlinarith
    dsimp only [K] at this
    linarith
  · intro h
    let f : Fin 2 → (Fin 2 → Fin 2 → ℝ) → ℝ := fun i z ↦
      if i = 0 then (if z 1 0 = 0 then 0 else 1) else 0
    let F : (Fin 2 → Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) := 0
    have hgrad : IsPseudoGradientOn f F := fun z _ i ↦ by
      fin_cases i
      · dsimp
        have hconst : (fun g : Fin 2 → ℝ ↦ f 0 (Function.update z 0 g)) =
            fun _ ↦ if z 1 0 = 0 then (0 : ℝ) else 1 := by
          ext g; simp [f]
        have hzero : monoVecInnerCLM (F z 0) = 0 := by
          ext v; simp [F, vecInner_apply]
        rw [hconst, hzero]
        exact hasFDerivAt_const _ _
      · dsimp
        have hconst : (fun g : Fin 2 → ℝ ↦ f 1 (Function.update z 1 g)) = fun _ ↦ (0 : ℝ) := by
          ext g; simp [f]
        have hzero : monoVecInnerCLM (F z 1) = 0 := by
          ext v; simp [F, vecInner_apply]
        rw [hconst, hzero]
        exact hasFDerivAt_const _ _
    have hmono : IsMonotonePseudoGrad F := fun z z' _ _ ↦ by
      simp [F, profileInner_def, vecInner_apply]
    have hsmooth : IsSmoothPseudoGrad 0 F := fun z z' _ _ ↦ by
      simp [F, profileL2NormSq_def, l2NormSq_apply]
    obtain ⟨M, hM⟩ := h f F hgrad hmono hsmooth
    let δ : ℝ := (2 * (|M| + 1))⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
    have hδ_lt : δ < 1 := by
      dsimp only [δ]
      rw [inv_lt_one_iff₀]; right; linarith [abs_nonneg M]
    let z : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
    let z' : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![δ, 1 - δ] ]
    have hz : IsProfileProbDist z := fun i ↦ by
      fin_cases i
      · exact isProbDist_fin2 zero_le_one le_rfl (by norm_num)
      · exact isProbDist_fin2 le_rfl zero_le_one (by norm_num)
    have hz' : IsProfileProbDist z' := fun i ↦ by
      fin_cases i
      · exact isProbDist_fin2 zero_le_one le_rfl (by norm_num)
      · exact isProbDist_fin2 hδ_pos.le (by linarith) (by ring)
    have hf_diff : |f 0 z' - f 0 z| = 1 := by
      have hz10 : z 1 0 = 0 := by simp [z]
      have hz'10 : z' 1 0 = δ := by simp [z']
      simp [f, hz10, hz'10, hδ_pos.ne']
    have hdist_le : Real.sqrt (profileL2NormSq (z' - z)) ≤ 2 * δ := by
      have hsq : profileL2NormSq (z' - z) ≤ (2 * δ) ^ 2 := by
        rw [profileL2NormSq_def, Fin.sum_univ_two, l2NormSq_apply, l2NormSq_apply,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Pi.sub_apply, z', z, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [sq_nonneg δ]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hbd := hM 0 z' z hz' hz
    rw [hf_diff] at hbd
    have hM_lt : M * Real.sqrt (profileL2NormSq (z' - z)) < 1 := by
      calc M * Real.sqrt (profileL2NormSq (z' - z))
          ≤ |M| * Real.sqrt (profileL2NormSq (z' - z)) :=
            mul_le_mul_of_nonneg_right (le_abs_self M) (Real.sqrt_nonneg _)
        _ ≤ |M| * (2 * δ) := mul_le_mul_of_nonneg_left hdist_le (abs_nonneg M)
        _ = |M| / (|M| + 1) := by
            dsimp only [δ]
            have hne : |M| + 1 ≠ 0 := by linarith [abs_nonneg M]
            field_simp [hne]
        _ < 1 := by
            rw [div_lt_one (by linarith [abs_nonneg M])]
            linarith
    linarith

/-- **Erratum 11 (`Markov.tex` lines 24, 52, 173, 189, 249 and `Appendix.tex` lines 1602, 1684,
1727, 1741–1767)**:
1. Under the literal Eq. (6.4) integrand `r_t - τ log g + τ log h` (`Markov.tex` line 173), whose
   expectation is `gᵀ Q h + τ H(g) - τ H(h)`, for `Q = 0`, `τ = 1/2` (`0 < τ < 1` per
   `Markov.tex` line 176), and `h = (1/2, 1/2)`, the boundary policy `(1, 0)` gives strictly lower
   Player 1 objective than the interior uniform policy `(1/2, 1/2)` (`-(1/2) log 2 < 0`), whereas
   under `entrRegMatrixPayoff` (`gᵀ Q h - τ H(g) + τ H(h)`), `(1/2, 1/2)` is the unique saddle
   point.
2. Under Eq. (6.6) `f_τ(Q; g, h) := -gᵀ Q h - τ H(g) + τ H(h)` (`Markov.tex` line 189) used
   unnegated in `Q_{t+1} = r + γ E[f_τ]` (`Markov.tex` line 249), for `r ≡ 1`, `γ = 1/2`, `τ = 0`,
   and `Q_0 ≡ 1`, one step yields `1/2 < 1` rather than advancing toward `Q* = 2`. -/
theorem erratum_markov_sign_inconsistency :
    let Q0 : Matrix (Fin 2) (Fin 2) ℝ := 0
    let u : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let e0 : Fin 2 → ℝ := ![1, 0]
    (matrixPayoff Q0 e0 u + (1 / 2 : ℝ) * shannonEntropy e0 - (1 / 2 : ℝ) * shannonEntropy u <
      matrixPayoff Q0 u u + (1 / 2 : ℝ) * shannonEntropy u - (1 / 2 : ℝ) * shannonEntropy u) ∧
      entrRegMatrixSaddle Q0 (1 / 2) = (u, u) ∧
      (let f_lit : Matrix (Fin 1) (Fin 1) ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
        fun Q g h ↦ -matrixPayoff Q g h
      1 + (1 / 2 : ℝ) * f_lit (Matrix.of fun _ _ ↦ (1 : ℝ)) ![1] ![1] = (1 / 2 : ℝ)) := by
  intro Q0 u e0
  have he0_ent : shannonEntropy e0 = 0 := by
    rw [shannonEntropy_eq_neg_sum_mul_log, Fin.sum_univ_two]
    simp [e0]
  have hu_ent : shannonEntropy u = Real.log 2 := by
    have hu_eq : u = fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ := by
      ext a; fin_cases a <;> norm_num [u]
    rw [hu_eq, shannonEntropy_uniform, Fintype.card_fin]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hQ : ∀ g h, matrixPayoff Q0 g h = 0 := fun g h ↦ by simp [matrixPayoff_def, Q0]
    rw [hQ, hQ, he0_ent, hu_ent]
    linarith
  · have hu_prob : IsProbDist u := isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num)
    have hu_eq : u = softmax (0 : Fin 2 → ℝ) := by
      ext a; fin_cases a <;> norm_num [u]
    have hsp : IsSaddlePointOn {p : Fin 2 → ℝ | IsProbDist p} {q : Fin 2 → ℝ | IsProbDist q}
        (entrRegMatrixPayoff Q0 (1 / 2)) u u := by
      rw [entrRegMatrixPayoff_saddle_iff_softmax Q0 (by norm_num) hu_prob hu_prob]
      constructor
      · rw [hu_eq]; congr 1; ext a; simp [Q0]
      · rw [hu_eq]; congr 1; ext b; simp [Q0]
    obtain ⟨_, h⟩ := existsUnique_entrRegMatrixSaddle Q0 (by norm_num : (0 : ℝ) < 1 / 2)
    have hspec := entrRegMatrixSaddle_spec Q0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact (h.2 _ ⟨hspec.1, hspec.2.1, hspec.2.2⟩).trans
      (h.2 (u, u) ⟨hu_prob, hu_prob, hsp⟩).symm
  · intro f_lit
    simp [f_lit, matrixPayoff_def]
    norm_num

/-! ### Part 2: Joint Intended-Domain Non-Vacuity Witnesses (`2 × 2` Non-Degenerate Games) -/

/-- **Non-vacuity witness 1 (Tabular Matrix Games)**:
the non-degenerate `2 × 2` matching-pennies game with `τ = 1/2`, `η = 1/16` jointly satisfies all
hypotheses of `thm_param_con_frob`, `thm_param_con_linf`, and `thm_con_MWU`. -/
theorem nonvacuous_tabular_matrix_game :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = b then (1 : ℝ) else -1
    let τ : ℝ := 1 / 2
    let η : ℝ := 1 / 16
    let θ₀ : Fin 2 → ℝ := ![1, 0]
    let ν₀ : Fin 2 → ℝ := ![0, 1]
    let zStar := entrRegMatrixSaddle Q τ
    let θStar := onpgLimitTheta Q τ zStar.2
    let νStar := onpgLimitNu Q τ zStar.1
    let z0 := onpgPolicy (onpgIter Q η τ θ₀ ν₀ 0)
    let C_frob := (1 + (1 - η * τ) ^ 2 / (η * τ)) *
      (4 * η ^ 2 * matrixFrobSq Q * pairKL zStar z0)
    let C_linf := (1 + (1 - η * τ) ^ 2 / (η * τ)) *
      (4 * η ^ 2 * ‖Q‖ ^ 2 * pairKL zStar z0)
    let δ := regNPGDelta Q τ θ₀ ν₀
    let L := matrixFrobNorm Q + τ / δ
    let η_mwu := τ / L ^ 2
    0 < τ ∧ 0 < η ∧ 2 * η * (τ + ‖Q‖) ≤ 1 ∧ 4 * η * ‖Q‖ ≤ 1 ∧
      (∀ t : ℕ,
        l2NormSq ((onpgIter Q η τ θ₀ ν₀ (t + 1)).θ - θStar) +
          l2NormSq ((onpgIter Q η τ θ₀ ν₀ (t + 1)).ν - νStar) ≤
        (1 - η * τ / 2) ^ t *
          (l2NormSq (θ₀ - θStar) + l2NormSq (ν₀ - νStar) + 2 * C_frob / (η * τ))) ∧
      (∀ t : ℕ,
        ‖(onpgIter Q η τ θ₀ ν₀ (t + 1)).θ - θStar‖ ^ 2 +
          ‖(onpgIter Q η τ θ₀ ν₀ (t + 1)).ν - νStar‖ ^ 2 ≤
        (1 - η * τ / 2) ^ t *
          (‖θ₀ - θStar‖ ^ 2 + ‖ν₀ - νStar‖ ^ 2 + 2 * C_linf / (η * τ))) ∧
      (∀ t : ℕ,
        l2NormSq ((regNPGSeq Q τ η_mwu θ₀ ν₀ (t + 1)).1 - regNPGStarTheta Q τ) +
          l2NormSq ((regNPGSeq Q τ η_mwu θ₀ ν₀ (t + 1)).2 - regNPGStarNu Q τ) ≤
        (1 - η_mwu * τ / 4) ^ t *
          (l2NormSq (θ₀ - regNPGStarTheta Q τ) + l2NormSq (ν₀ - regNPGStarNu Q τ) +
            4 * mwuLyapConst τ η_mwu (matrixFrobSq Q)
              (pairKL zStar (regNPGPolicy Q τ η_mwu θ₀ ν₀ 0)) / (η_mwu * τ))) := by
  intro Q τ η θ₀ ν₀ zStar θStar νStar z0 C_frob C_linf δ L η_mwu
  have hτ : 0 < τ := by norm_num [τ]
  have hη : 0 < η := by norm_num [η]
  have hQnorm : ‖Q‖ = 1 := matchingPennies_norm
  have hstep1 : 2 * η * (τ + ‖Q‖) ≤ 1 := by rw [hQnorm]; dsimp only [η, τ]; norm_num
  have hstep2 : 4 * η * ‖Q‖ ≤ 1 := by rw [hQnorm]; dsimp only [η]; norm_num
  obtain ⟨hgS, hhS, hsS⟩ := entrRegMatrixSaddle_spec Q hτ.le
  have hδ : 0 < δ := regNPGDelta_pos Q τ θ₀ ν₀
  have hL_lip : IsRegGameOperatorLip Q τ δ L := isRegGameOperatorLip_frob_add_div Q hτ hδ
  have hL_pos : 0 < L := by
    have h1 := matrixFrobNorm_nonneg Q
    have h2 := div_pos hτ hδ
    linarith
  have hη_mwu_pos : 0 < η_mwu := div_pos hτ (sq_pos_of_pos hL_pos)
  have hmwu := thm_con_MWU Q hτ θ₀ ν₀ hL_lip hη_mwu_pos le_rfl
  exact ⟨hτ, hη, hstep1, hstep2,
    fun t ↦ thm_param_con_frob Q hτ hη hstep1 hstep2 θ₀ ν₀ hgS hhS hsS t,
    fun t ↦ thm_param_con_linf Q hτ hη hstep1 hstep2 θ₀ ν₀ hgS hhS hsS t,
    hmwu.2.2.2.1⟩

/-- **Non-vacuity witness 2 (Matrix Games with Linear Function Approximation)**:
a non-degenerate `2 × 2` matching-pennies matrix on `Fin 1 ⊕ Fin 1` with non-identity invertible
feature blocks `M₁ = [2]`, `M₂ = [3]`, `τ = 1/2`, `η = 1/16` jointly satisfies all hypotheses of
`thm_Nash_char_func_approx` and `prop_algo_lin_func_approx_frob`. -/
theorem nonvacuous_fa_matrix_game :
    let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun a b ↦
      match a, b with
      | Sum.inl _, Sum.inl _ => 1
      | Sum.inl _, Sum.inr _ => -1
      | Sum.inr _, Sum.inl _ => -1
      | Sum.inr _, Sum.inr _ => 1
    let M₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ)
    let M₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (3 : ℝ)
    let τ : ℝ := 1 / 2
    let η : ℝ := 1 / 16
    let θ₀ : Fin 1 → ℝ := ![1]
    let ν₀ : Fin 1 → ℝ := ![-1]
    let Qtilde := (psiMatrix (Fin 1) (Fin 1))ᵀ * Q * psiMatrix (Fin 1) (Fin 1)
    let zStar := entrRegMatrixSaddle Qtilde τ
    let θStar := onpgFALimitTheta (R₁ := Fin 1) (R₂ := Fin 1) M₁ Q τ zStar.2
    let νStar := onpgFALimitNu (R₁ := Fin 1) (R₂ := Fin 1) M₂ Q τ zStar.1
    let z0 := onpgFAPolicy (R₁ := Fin 1) (R₂ := Fin 1) M₁ M₂
      (onpgFAIter (R₁ := Fin 1) (R₂ := Fin 1) M₁ M₂ Q η τ θ₀ ν₀ 0)
    let K_F := max (matrixFrobSq (leftInvBlock (R := Fin 1) M₁ * pTildeMatrix (Fin 1) (Fin 1) * Q))
      (matrixFrobSq (leftInvBlock (R := Fin 1) M₂ * pTildeMatrix (Fin 1) (Fin 1) * Qᵀ))
    let C := (1 + (1 - η * τ) ^ 2 / (η * τ)) * (4 * η ^ 2 * K_F * pairKL zStar z0)
    IsUnit M₁.det ∧ IsUnit M₂.det ∧ 2 * η * (τ + ‖Q‖) ≤ 1 ∧ 4 * η * ‖Q‖ ≤ 1 ∧
      (∃ θ_ne ν_ne, IsRegInClassMatrixNE (R₁ := Fin 1) (R₂ := Fin 1) M₁ M₂ Q τ θ_ne ν_ne) ∧
      (∀ t : ℕ,
        l2NormSq ((onpgFAIter (R₁ := Fin 1) (R₂ := Fin 1) M₁ M₂ Q η τ θ₀ ν₀ (t + 1)).θ - θStar) +
          l2NormSq ((onpgFAIter (R₁ := Fin 1) (R₂ := Fin 1) M₁ M₂ Q η τ θ₀ ν₀ (t + 1)).ν - νStar) ≤
        (1 - η * τ / 2) ^ t *
          (l2NormSq (θ₀ - θStar) + l2NormSq (ν₀ - νStar) + 2 * C / (η * τ))) := by
  intro Q M₁ M₂ τ η θ₀ ν₀ Qtilde zStar θStar νStar z0 K_F C
  have hM₁ : IsUnit M₁.det := (show M₁.det = 2 by simp [M₁]).symm ▸ IsUnit.mk0 (2 : ℝ) (by norm_num)
  have hM₂ : IsUnit M₂.det := (show M₂.det = 3 by simp [M₂]).symm ▸ IsUnit.mk0 (3 : ℝ) (by norm_num)
  have hQnorm : ‖Q‖ = 1 := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a ↦
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b ↦ ?_
      rcases a with i | i <;> rcases b with j | j <;> simp [Q]
    · simpa [Q] using abs_matrix_entry_le_norm Q (Sum.inl 0) (Sum.inl 0)
  have hτ : 0 < τ := by norm_num [τ]
  have hη : 0 < η := by norm_num [η]
  have hstep1 : 2 * η * (τ + ‖Q‖) ≤ 1 := by rw [hQnorm]; dsimp only [η, τ]; norm_num
  have hstep2 : 4 * η * ‖Q‖ ≤ 1 := by rw [hQnorm]; dsimp only [η]; norm_num
  have hchar := thm_Nash_char_func_approx (R₁ := Fin 1) (R₂ := Fin 1) hM₁ hM₂ Q hτ
  exact ⟨hM₁, hM₂, hstep1, hstep2, hchar.2.1,
    fun t ↦ prop_algo_lin_func_approx_frob (R₁ := Fin 1) (R₂ := Fin 1)
      hM₁ hM₂ Q hτ hη hstep1 hstep2 θ₀ ν₀ t⟩

/-- **Non-vacuity witness 3 (Multi-Player Smooth Monotone Games)**:
the 2-player 2-action matching-pennies game jointly satisfies `IsPseudoGradientOn`,
`IsMonotonePseudoGrad`, `IsSmoothPseudoGrad 2`, `IsLipschitzCosts 4`, and invokes
`lemma_optimal_solution_N_player`, `thm_eg_og_conv_mono`, `prop_pp_conv_mono`, `thm_eg_conv_mono`,
and `cor_small_tau_N_player`. -/
theorem nonvacuous_monotone_game :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = b then (1 : ℝ) else -1
    let f : Fin 2 → (Fin 2 → Fin 2 → ℝ) → ℝ :=
      fun i z ↦ if i = 0 then matrixPayoff Q (z 0) (z 1) else -matrixPayoff Q (z 0) (z 1)
    let F : (Fin 2 → Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) :=
      fun z i ↦ if i = 0 then Q *ᵥ z 1 else -(Qᵀ *ᵥ z 0)
    let τ : ℝ := 1 / 2
    let η : ℝ := 1 / 32
    let θ₀ : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then (1 : ℝ) else 0
    IsPseudoGradientOn f F ∧ IsMonotonePseudoGrad F ∧ IsSmoothPseudoGrad 2 F ∧
      IsLipschitzCosts 4 f ∧
      (∃ zStar : Fin 2 → Fin 2 → ℝ,
        IsMonotoneGameNE (entrRegCost f τ) zStar ∧
        (∀ t : ℕ,
          profileL2NormSq (ogdaMonotoneTheta F η τ θ₀ θ₀ (t + 1) -
            (fun i a ↦ -F zStar i a / τ)) ≤
          (1 - η * τ / 2) ^ t *
            (profileL2NormSq (θ₀ - (fun i a ↦ -F zStar i a / τ)) +
              2 * (Fintype.card (Fin 2) : ℝ) *
                (4 * η ^ 2 * (2 : ℝ) ^ 2 * (1 + (1 - η * τ) ^ 2 / (η * τ)) *
                  profileKL zStar (ogdaMonotonePolicy F η τ θ₀ θ₀ 0)) / (η * τ))) ∧
        (∃ θ_pp : ℕ → Fin 2 → Fin 2 → ℝ, θ_pp 0 = θ₀ ∧ IsPPMonotoneTrajectory F η τ θ_pp ∧
          ∀ t : ℕ, profileKL zStar (fun i ↦ softmax (θ_pp (t + 1) i)) ≤
            (1 - η * τ) ^ t * profileKL zStar (fun i ↦ softmax (θ_pp 0 i))) ∧
        (∀ t : ℕ,
          max (profileKL zStar (egMonotonePolicy F η τ θ₀ t))
            (profileKL zStar (egMonotonePolicyBar F η τ θ₀ (t + 1))) ≤
          (1 - η * τ) ^ t * (2 * profileKL zStar (egMonotonePolicy F η τ θ₀ 0)))) ∧
      (∃ T : ℕ,
        let τ_eps := (1 : ℝ) / (4 * (Fintype.card (Fin 2) : ℝ) * Real.log (Fintype.card (Fin 2)))
        IsMonotoneGameEpsNE f 1 (ogdaMonotonePolicy F η τ_eps 0 0 T) ∧
          IsInClassEpsNE f (fun _ ↦ softmax) 1 (ogdaMonotoneTheta F η τ_eps 0 0 T)) := by
  intro Q f F τ η θ₀
  have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
  have h0ne1 : (0 : Fin 2) ≠ 1 := by decide
  have hQ_frob : matrixFrobSq Q = 4 := matchingPennies_frobSq
  have hgrad : IsPseudoGradientOn f F := fun z _ i ↦ by
    fin_cases i
    · dsimp
      have hfun : (fun g : Fin 2 → ℝ ↦ f 0 (Function.update z 0 g)) =
          fun g ↦ monoVecInnerCLM (F z 0) g := by
        ext g
        simp only [f, F, ↓reduceIte, Function.update_self, Function.update_of_ne h1ne0,
          matrixPayoff_eq_vecInner_mulVec, monoVecInnerCLM_apply]
        exact vecInner_comm g (Q *ᵥ z 1)
      rw [hfun]; exact (monoVecInnerCLM (F z 0)).hasFDerivAt
    · dsimp
      have hfun : (fun g : Fin 2 → ℝ ↦ f 1 (Function.update z 1 g)) =
          fun g ↦ monoVecInnerCLM (F z 1) g := by
        ext g
        simp only [f, F, h1ne0, ↓reduceIte, Function.update_self, Function.update_of_ne h0ne1,
          matrixPayoff_eq_vecInner_transpose_mulVec, monoVecInnerCLM_apply, vecInner_apply,
          Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      rw [hfun]; exact (monoVecInnerCLM (F z 1)).hasFDerivAt
  have hmono : IsMonotonePseudoGrad F := fun z z' _ _ ↦ by
    rw [profileInner_def, Fin.sum_univ_two]
    simp only [F, Pi.sub_apply, ↓reduceIte, h1ne0]
    have h0 : vecInner (Q *ᵥ z 1 - Q *ᵥ z' 1) (z 0 - z' 0) =
        matrixPayoff Q (z 0 - z' 0) (z 1 - z' 1) := by
      rw [← Matrix.mulVec_sub, vecInner_comm, ← matrixPayoff_eq_vecInner_mulVec]
    have h1 : vecInner (-(Qᵀ *ᵥ z 0) - -(Qᵀ *ᵥ z' 0)) (z 1 - z' 1) =
        -matrixPayoff Q (z 0 - z' 0) (z 1 - z' 1) := by
      rw [show -(Qᵀ *ᵥ z 0) - -(Qᵀ *ᵥ z' 0) = -(Qᵀ *ᵥ (z 0 - z' 0)) by
          ext b; simp [Matrix.mulVec_sub]; ring,
        show vecInner (-(Qᵀ *ᵥ (z 0 - z' 0))) (z 1 - z' 1) =
            -vecInner (Qᵀ *ᵥ (z 0 - z' 0)) (z 1 - z' 1) by
          simp [vecInner_apply, Finset.sum_neg_distrib],
        ← matrixPayoff_eq_vecInner_transpose_mulVec]
    linarith
  have hsmooth : IsSmoothPseudoGrad 2 F := fun z z' _ _ ↦ by
    rw [profileL2NormSq_def, profileL2NormSq_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [F, Pi.sub_apply, ↓reduceIte, h1ne0]
    have h0 : l2NormSq (Q *ᵥ z 1 - Q *ᵥ z' 1) ≤ 4 * l2NormSq (z 1 - z' 1) := by
      rw [← Matrix.mulVec_sub, ← hQ_frob]; exact l2NormSq_mulVec_le_frobSq Q _
    have h1 : l2NormSq (-(Qᵀ *ᵥ z 0) - -(Qᵀ *ᵥ z' 0)) ≤ 4 * l2NormSq (z 0 - z' 0) := by
      rw [show -(Qᵀ *ᵥ z 0) - -(Qᵀ *ᵥ z' 0) = -(Qᵀ *ᵥ (z 0 - z' 0)) by
          ext b; simp [Matrix.mulVec_sub]; ring,
        show l2NormSq (-(Qᵀ *ᵥ (z 0 - z' 0))) = l2NormSq (Qᵀ *ᵥ (z 0 - z' 0)) by
          simp [l2NormSq_apply],
        ← hQ_frob, ← matrixFrobSq_transpose Q]
      exact l2NormSq_mulVec_le_frobSq Qᵀ _
    linarith
  have hlip : IsLipschitzCosts 4 f := fun i z z' hz hz' ↦ by
    have hpayoff_diff : |matrixPayoff Q (z 0) (z 1) - matrixPayoff Q (z' 0) (z' 1)| ≤
        4 * Real.sqrt (profileL2NormSq (z - z')) := by
      have hdecomp : matrixPayoff Q (z 0) (z 1) - matrixPayoff Q (z' 0) (z' 1) =
          vecInner (z 0 - z' 0) (Q *ᵥ z 1) + vecInner (Qᵀ *ᵥ z' 0) (z 1 - z' 1) := by
        rw [← matrixPayoff_eq_vecInner_mulVec, ← matrixPayoff_eq_vecInner_transpose_mulVec]
        simp only [matrixPayoff_def, Pi.sub_apply, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      have hl1_eq : ∀ p : Fin 2 → ℝ, IsProbDist p → GameTheory.l1NormVec p = 1 := fun p hp ↦ by
        rw [GameTheory.l1NormVec_apply]
        exact (Finset.sum_congr rfl fun a _ ↦ abs_of_nonneg (hp.nonneg a)).trans hp.sum_eq_one
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hb1 : Real.sqrt (l2NormSq (Q *ᵥ z 1)) ≤ 2 := by
        have hsq : l2NormSq (Q *ᵥ z 1) ≤ 4 :=
          (l2NormSq_mulVec_le_frobSq_mul_l1 Q (z 1)).trans_eq
            (by rw [hQ_frob, hl1_eq _ (hz 1)]; norm_num)
        exact (Real.sqrt_le_sqrt hsq).trans_eq hsqrt4
      have hb2 : Real.sqrt (l2NormSq (Qᵀ *ᵥ z' 0)) ≤ 2 := by
        have hsq : l2NormSq (Qᵀ *ᵥ z' 0) ≤ 4 :=
          (l2NormSq_mulVec_le_frobSq_mul_l1 Qᵀ (z' 0)).trans_eq
            (by rw [matrixFrobSq_transpose, hQ_frob, hl1_eq _ (hz' 0)]; norm_num)
        exact (Real.sqrt_le_sqrt hsq).trans_eq hsqrt4
      have hd0 : Real.sqrt (l2NormSq (z 0 - z' 0)) ≤ Real.sqrt (profileL2NormSq (z - z')) := by
        refine Real.sqrt_le_sqrt ?_
        rw [profileL2NormSq_def, Fin.sum_univ_two]
        simp only [Pi.sub_apply]; linarith [l2NormSq_nonneg (z 1 - z' 1)]
      have hd1 : Real.sqrt (l2NormSq (z 1 - z' 1)) ≤ Real.sqrt (profileL2NormSq (z - z')) := by
        refine Real.sqrt_le_sqrt ?_
        rw [profileL2NormSq_def, Fin.sum_univ_two]
        simp only [Pi.sub_apply]; linarith [l2NormSq_nonneg (z 0 - z' 0)]
      rw [hdecomp]
      calc |vecInner (z 0 - z' 0) (Q *ᵥ z 1) + vecInner (Qᵀ *ᵥ z' 0) (z 1 - z' 1)|
          ≤ |vecInner (z 0 - z' 0) (Q *ᵥ z 1)| + |vecInner (Qᵀ *ᵥ z' 0) (z 1 - z' 1)| :=
            abs_add_le _ _
        _ ≤ Real.sqrt (l2NormSq (z 0 - z' 0)) * Real.sqrt (l2NormSq (Q *ᵥ z 1)) +
              Real.sqrt (l2NormSq (Qᵀ *ᵥ z' 0)) * Real.sqrt (l2NormSq (z 1 - z' 1)) :=
            add_le_add (abs_vecInner_le_sqrt_l2NormSq _ _) (abs_vecInner_le_sqrt_l2NormSq _ _)
        _ ≤ Real.sqrt (profileL2NormSq (z - z')) * 2 +
              2 * Real.sqrt (profileL2NormSq (z - z')) :=
            add_le_add (mul_le_mul hd0 hb1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              (mul_le_mul hb2 hd1 (Real.sqrt_nonneg _) (by norm_num))
        _ = 4 * Real.sqrt (profileL2NormSq (z - z')) := by ring
    fin_cases i
    · simpa [f] using hpayoff_diff
    · change |-matrixPayoff Q (z 0) (z 1) - -matrixPayoff Q (z' 0) (z' 1)| ≤ _
      rw [show -matrixPayoff Q (z 0) (z 1) - -matrixPayoff Q (z' 0) (z' 1) =
          -(matrixPayoff Q (z 0) (z 1) - matrixPayoff Q (z' 0) (z' 1)) by ring, abs_neg]
      exact hpayoff_diff
  have hτ : 0 < τ := by norm_num [τ]
  have hη : 0 < η := by norm_num [η]
  obtain ⟨zStar, hne_reg, hsm, -, -⟩ :=
    lemma_optimal_solution_N_player (L := 2) (by norm_num) hτ hgrad hmono hsmooth
  have hzStar : IsProfileProbDist zStar := (isMonotoneGameNE_iff.mp hne_reg).1
  have hstep_ogda : η < 1 / (2 * ((Fintype.card (Fin 2) : ℝ) + 4) * 2 + 2 * τ) := by
    dsimp only [η, τ]; norm_num
  have hstep_eg : η < 1 / (2 * (Fintype.card (Fin 2) : ℝ) * 2 + τ) := by dsimp only [η, τ]; norm_num
  obtain ⟨θ_pp, hpp0, hpp⟩ :=
    exists_isPPMonotoneTrajectory (L := 2) τ (by norm_num) hη.le hmono hsmooth θ₀
  have hstep_small : η < 1 / (2 * ((Fintype.card (Fin 2) : ℝ) + 4) * 2 +
      2 * (1 / (4 * (Fintype.card (Fin 2) : ℝ) * Real.log (Fintype.card (Fin 2))))) := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
    have hlog_pos : 0 < Real.log 2 := by linarith
    have hterm : 2 * (1 / (4 * 2 * Real.log 2)) < 1 / 2 := by
      rw [show (2 : ℝ) * (1 / (4 * 2 * Real.log 2)) = 1 / (4 * Real.log 2) by ring,
        div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hdenom_pos : 0 < 2 * ((2 : ℝ) + 4) * 2 + 2 * (1 / (4 * 2 * Real.log 2)) := by positivity
    rw [lt_div_iff₀ hdenom_pos]; dsimp only [η]; linarith
  obtain ⟨T, hT⟩ := exists_nat_ge
    ((1 / (η * (1 / (4 * (Fintype.card (Fin 2) : ℝ) * Real.log (Fintype.card (Fin 2)))))) *
      Real.log (8 * (monotoneGradBound F 2) ^ 2 * (Fintype.card (Fin 2) : ℝ) *
        Real.log (Fintype.card (Fin 2)) / (1 : ℝ) ^ 2))
  exact ⟨hgrad, hmono, hsmooth, hlip,
    ⟨zStar, hne_reg,
      fun t ↦ (thm_eg_og_conv_mono (L := 2) (by norm_num) hτ hη hstep_ogda hmono hsmooth
        hzStar hsm θ₀ t).2,
      ⟨θ_pp, hpp0, hpp, fun t ↦ (prop_pp_conv_mono (L := 2) hτ hη (by norm_num [η, τ]) hmono
        hsmooth hzStar hsm hpp t).1⟩,
      fun t ↦ (thm_eg_conv_mono (L := 2) (by norm_num) hτ hη hstep_eg hmono hsmooth
        hzStar hsm θ₀ t).1⟩,
    ⟨T, cor_small_tau_N_player (L := 2) (ε := 1) (by norm_num) one_pos
      hgrad hmono hsmooth hη hstep_small hT⟩⟩

/-- **Non-vacuity witness 4 (Discounted Two-Player Zero-Sum Markov Games)**:
a non-degenerate 2-state 2-action discounted Markov game (`γ = 1/2`, state-dependent rewards in
`[0, 1]`, non-trivial stochastic `PMF (Fin 2)` transitions) and its linear-FA counterpart with
state-dependent non-identity feature blocks jointly instantiate `ZeroSumMarkovGame`,
`lemma_exist_para_NE`, `lemma_smooth_wrtQ_l2`, and `lemma_exist_para_NE_FA`. -/
theorem nonvacuous_markov_game :
    let pStay : PMF (Fin 2) :=
      PMF.ofFintype ![(3 / 4 : ℝ≥0∞), 1 / 4] (by
        rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          ← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
        exact ENNReal.div_self (by norm_num) (by norm_num))
    let pSwitch : PMF (Fin 2) :=
      PMF.ofFintype ![(1 / 4 : ℝ≥0∞), 3 / 4] (by
        rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          ← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num]
        exact ENNReal.div_self (by norm_num) (by norm_num))
    let G : ZeroSumMarkovGame (Fin 2) (Fin 2) (Fin 2) :=
      { reward := fun s a b ↦
          if s = 0 then (if a = b then (1 : ℝ) else 0) else (if a = b then 1 / 4 else 3 / 4)
        reward_nonneg := fun s a b ↦ by split_ifs <;> norm_num
        reward_le_one := fun s a b ↦ by split_ifs <;> norm_num
        trans := fun s a b ↦ if s = 0 ∧ a = b then pStay else pSwitch
        γ := 1 / 2
        hγ_nonneg := by norm_num
        hγ_lt_one := by norm_num }
    let G_fa : ZeroSumMarkovGame (Fin 2) (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) :=
      { reward := fun s a b ↦
          if s = 0 then (if a = b then (1 : ℝ) else 0) else (if a = b then 1 / 4 else 3 / 4)
        reward_nonneg := fun s a b ↦ by split_ifs <;> norm_num
        reward_le_one := fun s a b ↦ by split_ifs <;> norm_num
        trans := fun s a b ↦ if s = 0 ∧ a = b then pStay else pSwitch
        γ := 1 / 2
        hγ_nonneg := by norm_num
        hγ_lt_one := by norm_num }
    let M₁ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun s ↦ Matrix.of fun _ _ ↦ if s = 0 then (2 : ℝ) else 3
    let M₂ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun s ↦ Matrix.of fun _ _ ↦ if s = 0 then (3 : ℝ) else 5
    let τ : ℝ := 1 / 2
    IsParamNashMG G τ (mgOptTheta G τ) (mgOptNu G τ) ∧
      max (l2Dist (entrRegMatrixSaddle (mgOptQ G τ 0) τ).1
            (entrRegMatrixSaddle (mgOptQ G τ 1) τ).1)
          (l2Dist (entrRegMatrixSaddle (mgOptQ G τ 0) τ).2
            (entrRegMatrixSaddle (mgOptQ G τ 1) τ).2) ≤
        (2 / τ) * matrixFrobNorm (mgOptQ G τ 0 - mgOptQ G τ 1) ∧
      IsFAInClassNashMG (R₁ := Fin 1) (R₂ := Fin 1) M₁ M₂ G_fa τ
        (mgFAOptTheta (R₁ := Fin 1) (R₂ := Fin 1) M₁ G_fa τ)
        (mgFAOptNu (R₁ := Fin 1) (R₂ := Fin 1) M₂ G_fa τ) := by
  intro pStay pSwitch G G_fa M₁ M₂ τ
  have hτ : 0 < τ := by norm_num [τ]
  have hM₁ : ∀ s : Fin 2, IsUnit (M₁ s).det := fun s ↦ by
    fin_cases s
    · exact (show (M₁ 0).det = 2 by simp [M₁]).symm ▸ IsUnit.mk0 (2 : ℝ) (by norm_num)
    · exact (show (M₁ 1).det = 3 by simp [M₁]).symm ▸ IsUnit.mk0 (3 : ℝ) (by norm_num)
  have hM₂ : ∀ s : Fin 2, IsUnit (M₂ s).det := fun s ↦ by
    fin_cases s
    · exact (show (M₂ 0).det = 3 by simp [M₂]).symm ▸ IsUnit.mk0 (3 : ℝ) (by norm_num)
    · exact (show (M₂ 1).det = 5 by simp [M₂]).symm ▸ IsUnit.mk0 (5 : ℝ) (by norm_num)
  exact ⟨(lemma_exist_para_NE G hτ).1,
    (lemma_smooth_wrtQ_l2 (mgOptQ G τ 0) (mgOptQ G τ 1) hτ).2,
    (lemma_exist_para_NE_FA (R₁ := Fin 1) (R₂ := Fin 1) hM₁ hM₂ G_fa hτ).1⟩

end Papers.arxiv_2210_12812
