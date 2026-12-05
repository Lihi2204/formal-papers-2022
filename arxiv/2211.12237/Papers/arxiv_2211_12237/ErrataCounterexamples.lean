module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kritzer, Onyekachi Osisiogu, "On a
   reduced digit-by-digit component-by-component construction of lattice point sets",
   arXiv:2211.12237, https://arxiv.org/abs/2211.12237v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12237.ErrorConvergence
public import Papers.arxiv_2211_12237.FastImplementation

import PaperLib.NumericalAnalysis.QuasiMonteCarlo.DyadicTrigBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Counterexamples for Statement Discrepancies (`arXiv:2211.12237`, `v1`)

Compiling Lean counterexamples on canonical carriers satisfying all standing assumptions of
Peter Kritzer and Onyekachi Osisiogu, *"On a reduced digit-by-digit component-by-component
construction of lattice point sets"* (`arXiv:2211.12237`, `v1`, 2022-11-22), supporting each entry
in `README.md#formalization-notes`.

## Main declarations

- `decayWeightLiteral`, `worstCaseErrorLiteral`, `truncQualityTAlphaLiteral`,
  `erratum_decayWeightLiteral_prop_trunc_error`: disproof of Proposition 1 under the literal
  `+1` exponent on `γ_j` in `\eqref{eq:decay_func}`
  (line 361).
- `erratum_thm_target_mem_interval_unsatisfiable`, `erratum_redCBCDBD_not_lt_N`: proof that the
  `{1, ..., N - 1}^d` containment hypothesis in Theorem 1 (`\label{thm:T_target_CBCDBD}`,
  line 662) cannot be inhabited when `d > d*` (and fails on Algorithm 1's output).
- `corPart2LiteralF1`, `erratum_cor_part2_literal_F1_fails`: disproof of the truncation bound for
  the printed constant `F_1(γ) = ∏_{j=1}^∞ (1 + γ_j 4 ζ(α) 2^{w_j})` (missing `α` in `2^{α w_j}`)
  in the proof of Corollary 1 Part 2 (line 1423).
- `erratum_alg2_rhs_index_oob`, `erratum_alg2_rhs_index_mismatch`: proof that the literal RHS
  array index `k 2^{m - w_{s-1} - v}` in Algorithm 2 (`\label{alg:fast-redcbcdbd}`, line 1516)
  both overflows `2^m` and reads the wrong cached kernel `r(s - 1, v, k)` even when in bounds.

## Source correspondence

- `arXiv:2211.12237` `\eqref{eq:decay_func}` (line 361) & `\label{prop:trunc_error}` (line 488).
- `arXiv:2211.12237` `\label{thm:T_target_CBCDBD}` (line 662).
- `arXiv:2211.12237` `\label{cor:main-result-red_dbd}` proof (line 1423).
- `arXiv:2211.12237` `\label{alg:fast-redcbcdbd}` (lines 1506–1521).

## Formalization Notes

See `README.md#formalization-notes` for full explanations and repaired statements.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2211_12237

private lemma riemannZeta_two_re_lt_eight_thirds : (riemannZeta 2).re < 8 / 3 := by
  have hz : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two
  have hre : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
    rw [hz]
    norm_cast
  rw [hre]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  nlinarith

/-! ### 1. Literal Decay Weight (`\eqref{eq:decay_func}`, L361) Violates Proposition 1 -/

/-- Literal formula from `\eqref{eq:decay_func}` (line 361) with exponent `+1` on `γ_j`:
`∏_{j ∈ supp(ℓ)} γ_j |ℓ_j|^α`. -/
noncomputable def decayWeightLiteral (α : ℝ) (γ : ℕ → ℝ) {d : ℕ} (ℓ : Fin d → ℤ) : ℝ :=
  ∏ j ∈ ellSupp ℓ, γ j.1 * |(ℓ j : ℝ)| ^ α

lemma decayWeightLiteral_def (α : ℝ) (γ : ℕ → ℝ) {d : ℕ} (ℓ : Fin d → ℤ) :
    decayWeightLiteral α γ ℓ = ∏ j ∈ ellSupp ℓ, γ j.1 * |(ℓ j : ℝ)| ^ α := rfl

/-- Worst-case error formula `\eqref{eq:wce-infty}` evaluated with `decayWeightLiteral`. -/
noncomputable def worstCaseErrorLiteral (N d : ℕ) (α : ℝ) (γ : ℕ → ℝ)
    (z : Fin d → ℤ) : ℝ :=
  ∑' ℓ : Fin d → ℤ,
    if ℓ ≠ 0 then charInd N (∑ j, ℓ j * z j) / decayWeightLiteral α γ ℓ else 0

lemma worstCaseErrorLiteral_def (N d : ℕ) (α : ℝ) (γ : ℕ → ℝ) (z : Fin d → ℤ) :
    worstCaseErrorLiteral N d α γ z =
      ∑' ℓ : Fin d → ℤ,
        if ℓ ≠ 0 then charInd N (∑ j, ℓ j * z j) / decayWeightLiteral α γ ℓ else 0 := rfl

/-- Truncated quality measure `T_{α, γ}` evaluated with `decayWeightLiteral`. -/
noncomputable def truncQualityTAlphaLiteral (N d m : ℕ) (α : ℝ) (γ : ℕ → ℝ) (w : ℕ → ℕ)
    (z : Fin d → ℤ) : ℝ :=
  ∑ ℓ ∈ (truncBox (d := d) m w).erase 0,
    charInd N (∑ j, ℓ j * z j) / decayWeightLiteral α γ ℓ

lemma truncQualityTAlphaLiteral_def (N d m : ℕ) (α : ℝ) (γ : ℕ → ℝ) (w : ℕ → ℕ)
    (z : Fin d → ℤ) :
    truncQualityTAlphaLiteral N d m α γ w z =
      ∑ ℓ ∈ (truncBox (d := d) m w).erase 0,
        charInd N (∑ j, ℓ j * z j) / decayWeightLiteral α γ ℓ := rfl

/-- Counterexample showing that Proposition 1 (`\label{prop:trunc_error}`, line 488) fails under
the literal `+1` exponent on `γ_j` printed in `\eqref{eq:decay_func}` (line 361), even when all
standing assumptions (`α > 1`, `γ_j > 0`, `w_1 = 0 ≤ ...`, odd `z_j ∈ {1, ..., 2^{m - w_j} - 1}`)
hold. -/
theorem erratum_decayWeightLiteral_prop_trunc_error :
    let d := 1
    let m := 1
    let α : ℝ := 2
    let γ : ℕ → ℝ := fun _ ↦ 1 / 10
    let w : ℕ → ℕ := fun _ ↦ 0
    let z : Fin d → ℤ := fun _ ↦ 1
    (1 < α ∧ (∀ j, 0 < γ j) ∧ w 0 = 0 ∧ Monotone w ∧
      (∀ j : Fin d, Odd (z j) ∧ 1 ≤ z j ∧ z j < 2 ^ (m - w j.1))) ∧
      ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
        productWeight γ u * (4 * (riemannZeta α).re) ^ u.card /
          (2 : ℝ) ^ (α * ((m - u.sup (fun j ↦ w j.1) : ℕ) : ℝ)) <
        worstCaseErrorLiteral (2 ^ m) d α γ (fun j ↦ (2 ^ w j.1 : ℤ) * z j) -
          truncQualityTAlphaLiteral (2 ^ m) d m α γ w (fun j ↦ (2 ^ w j.1 : ℤ) * z j) := by
  dsimp only
  refine ⟨⟨by norm_num, fun _ ↦ by norm_num, rfl, fun _ _ _ ↦ le_rfl,
    fun _ ↦ ⟨by norm_num, by norm_num, by norm_num⟩⟩, ?_⟩
  let γ : ℕ → ℝ := fun _ ↦ 1 / 10
  let w : ℕ → ℕ := fun _ ↦ 0
  let Z : Fin 1 → ℤ := fun j ↦ (2 ^ w j.1 : ℤ) * 1
  have hZ0 : Z 0 = 1 := by simp [Z, w]
  have hrhs :
      (∑ u ∈ (Finset.univ : Finset (Fin 1)).powerset.erase ∅,
        productWeight γ u * (4 * (riemannZeta (2 : ℝ)).re) ^ u.card /
          (2 : ℝ) ^ ((2 : ℝ) * ((1 - u.sup (fun j ↦ w j.1) : ℕ) : ℝ))) < 4 / 15 := by
    have hpow : ((Finset.univ : Finset (Fin 1)).powerset.erase ∅) = {Finset.univ} := by
      ext u
      simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, _⟩
        rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨j, hj⟩
        exact Finset.eq_univ_iff_forall.mpr fun i ↦ by rwa [Subsingleton.elim i j]
      · rintro rfl
        exact ⟨Finset.univ_nonempty.ne_empty, Finset.Subset.refl _⟩
    rw [hpow, Finset.sum_singleton]
    have hpw : productWeight γ (Finset.univ : Finset (Fin 1)) = 1 / 10 := by
      rw [productWeight_def]; simp [γ]
    have hsup : (Finset.univ : Finset (Fin 1)).sup (fun j ↦ w j.1) = 0 := by
      rw [Finset.univ_unique, Finset.sup_singleton]
    rw [hpw, hsup]
    simp only [Finset.card_univ, Fintype.card_fin, pow_one, Nat.sub_zero, Nat.cast_one, mul_one]
    norm_cast
    linarith [riemannZeta_two_re_lt_eight_thirds]
  have hT0 : truncQualityTAlphaLiteral (2 ^ 1) 1 1 2 γ w Z = 0 := by
    rw [truncQualityTAlphaLiteral_def]
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    rw [Finset.mem_erase, mem_truncBox] at hℓ
    have hℓ0 : ℓ 0 ≠ 0 := fun h0 ↦ hℓ.1 (funext fun j ↦ by rw [Fin.eq_zero j, h0]; rfl)
    have hbox0 := hℓ.2 0
    rw [mem_truncCoordBox] at hbox0
    simp only [w, Nat.sub_zero, pow_one] at hbox0
    have hsum : ∑ j : Fin 1, ℓ j * Z j = ℓ 0 := by simp [hZ0]
    have hndvd : ¬ ((2 ^ 1 : ℕ) : ℤ) ∣ ℓ 0 := by omega
    rw [hsum, charInd_of_not_dvd hndvd, zero_div]
  let f : (Fin 1 → ℤ) → ℝ :=
    fun ℓ ↦ if ℓ ≠ 0 then charInd (2 ^ 1) (∑ j, ℓ j * Z j) / decayWeightLiteral 2 γ ℓ else 0
  have hf_nn : ∀ ℓ, 0 ≤ f ℓ := fun ℓ ↦ by
    dsimp only [f]
    split_ifs
    · have hdec : 0 ≤ decayWeightLiteral 2 γ ℓ := by
        rw [decayWeightLiteral_def]
        exact Finset.prod_nonneg fun _ _ ↦ mul_nonneg (by norm_num) (by positivity)
      exact div_nonneg (charInd_nonneg _ _) hdec
    · exact le_rfl
  have hf_summ : Summable f := by
    let γ_inv : ℕ → ℝ := fun _ ↦ 10
    have hγ_inv : ∀ j, 0 < γ_inv j := fun _ ↦ by norm_num
    refine Summable.of_nonneg_of_le hf_nn (fun ℓ ↦ ?_)
      (summable_inv_decayWeight (d := 1) (α := 2) (by norm_num) hγ_inv)
    dsimp only [f]
    split_ifs with h0
    · have hdec_eq : (decayWeightLiteral 2 γ ℓ)⁻¹ = (decayWeight 2 γ_inv ℓ)⁻¹ := by
        rw [decayWeightLiteral_def, decayWeight_def]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [γ, γ_inv]
        rw [show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num]
      rw [div_eq_mul_inv, hdec_eq]
      exact mul_le_of_le_one_left (inv_pos.mpr (decayWeight_pos 2 hγ_inv ℓ)).le
        (charInd_le_one _ _)
    · exact (inv_pos.mpr (decayWeight_pos 2 hγ_inv ℓ)).le
  let ℓ_star : Fin 1 → ℤ := fun _ ↦ 2
  have hℓ_ne : ℓ_star ≠ 0 := fun h ↦ by
    have := congrFun h 0
    simp [ℓ_star] at this
  have hℓ_term : f ℓ_star = 5 / 2 := by
    have hsupp : ellSupp ℓ_star = Finset.univ := by
      ext j
      rw [mem_ellSupp]
      simp [ℓ_star, Fin.eq_zero j]
    have hdec : decayWeightLiteral 2 γ ℓ_star = 2 / 5 := by
      rw [decayWeightLiteral_def, hsupp, Fin.prod_univ_one]
      norm_num [γ, ℓ_star]
    have hsum : ∑ j : Fin 1, ℓ_star j * Z j = 2 := by simp [ℓ_star, hZ0]
    have hdvd : ((2 ^ 1 : ℕ) : ℤ) ∣ 2 := by norm_num
    dsimp only [f]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hℓ_ne h, hsum, charInd_of_dvd hdvd, hdec]
    norm_num
  have hW_ge : (5 / 2 : ℝ) ≤ worstCaseErrorLiteral (2 ^ 1) 1 2 γ Z := by
    rw [worstCaseErrorLiteral_def]
    calc (5 / 2 : ℝ) = f ℓ_star := hℓ_term.symm
      _ ≤ ∑' ℓ : Fin 1 → ℤ, f ℓ := hf_summ.le_tsum ℓ_star fun ℓ _ ↦ hf_nn ℓ
  calc ∑ u ∈ (Finset.univ : Finset (Fin 1)).powerset.erase ∅,
          productWeight (fun _ ↦ (1 / 10 : ℝ)) u * (4 * (riemannZeta (2 : ℝ)).re) ^ u.card /
            (2 : ℝ) ^ ((2 : ℝ) * ((1 - u.sup (fun _ ↦ (0 : ℕ)) : ℕ) : ℝ))
      = ∑ u ∈ (Finset.univ : Finset (Fin 1)).powerset.erase ∅,
          productWeight γ u * (4 * (riemannZeta (2 : ℝ)).re) ^ u.card /
            (2 : ℝ) ^ ((2 : ℝ) * ((1 - u.sup (fun j ↦ w j.1) : ℕ) : ℝ)) := rfl
    _ < 4 / 15 := hrhs
    _ < 5 / 2 - 0 := by norm_num
    _ ≤ worstCaseErrorLiteral (2 ^ 1) 1 2 γ Z -
          truncQualityTAlphaLiteral (2 ^ 1) 1 1 2 γ w Z := by
      rw [hT0]; exact sub_le_sub_right hW_ge 0
    _ = _ := rfl

/-! ### 2. Contradictory `{1, ..., N - 1}^d` Membership in Theorem 1 (L662) -/

/-- When `d > d*` (so `w j ≥ m` for `j ≥ d*`), no vector of the form `(2^{w_j} z_j)` with all
`z_j` odd can lie in `{1, ..., N - 1}^d`, rendering the printed `{1, ..., N - 1}^d` assumption in
Theorem 1 (`\label{thm:T_target_CBCDBD}`, line 662) uninhabitable. -/
theorem erratum_thm_target_mem_interval_unsatisfiable :
    let d := 2
    let m := 4
    let w : ℕ → ℕ := fun j ↦ if j = 0 then 0 else 4
    (3 < m ∧ w 0 = 0 ∧ Monotone w ∧ effectiveDim d m w = 1 ∧ effectiveDim d m w < d) ∧
      ¬ ∃ z : Fin d → ℤ,
        (∀ j, Odd (z j)) ∧
          (∀ j, 1 ≤ (2 ^ w j.1 : ℤ) * z j ∧ (2 ^ w j.1 : ℤ) * z j ≤ (2 ^ m : ℤ) - 1) := by
  dsimp only
  let w : ℕ → ℕ := fun j ↦ if j = 0 then 0 else 4
  have hw_mono : Monotone w := by
    intro a b hab
    dsimp only [w]
    split_ifs <;> omega
  have heff : effectiveDim 2 4 w = 1 := by
    refine effectiveDim_eq_min (d := 2) (m := 4) (dStar := 1) hw_mono ?_ ?_ |>.trans (by norm_num)
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [w]
    · simp [w]
  refine ⟨⟨by norm_num, rfl, hw_mono, heff, by rw [heff]; norm_num⟩, ?_⟩
  rintro ⟨z, -, hz_bd⟩
  have h1 := hz_bd ⟨1, by omega⟩
  simp only [one_ne_zero, ↓reduceIte] at h1
  omega

/-- Algorithm 1 outputs `(2^{w_j} z_j)_{j}` with coordinate `j ≥ d*`
equal to `2^{w_j} ≥ N = 2^m`. -/
theorem erratum_redCBCDBD_not_lt_N (γ : ℕ → ℝ) :
    let d := 2
    let m := 4
    let w : ℕ → ℕ := fun j ↦ if j = 0 then 0 else 4
    (redCBCDBD d m γ w) ⟨1, by omega⟩ = (2 ^ m : ℤ) := by
  dsimp only
  rw [redCBCDBD_apply, redCBCDBDCoeff_of_le (m := 4) (s := 1) γ _ (by simp)]
  simp

/-! ### 3. Printed `F_1(γ)` Formula in Corollary 1 Part 2 Proof (L1423) -/

/-- Literal formula for `F_1(γ)` printed at line 1423 of `Manuscript_Kritzer_Osisiogu.tex`,
omitting the smoothness factor `α` in the exponent of `2^{α w_j}`. -/
noncomputable def corPart2LiteralF1 (α : ℝ) (γ : ℕ → ℝ) (w : ℕ → ℕ) : ℝ :=
  ∏' j : ℕ, (1 + γ j * (4 * (riemannZeta α).re) * (2 : ℝ) ^ w j)

lemma corPart2LiteralF1_def (α : ℝ) (γ : ℕ → ℝ) (w : ℕ → ℕ) :
    corPart2LiteralF1 α γ w =
      ∏' j : ℕ, (1 + γ j * (4 * (riemannZeta α).re) * (2 : ℝ) ^ w j) := rfl

private lemma cor_part2_diff_ge (w : ℕ → ℕ) (hw1 : w 1 = 10) (γ : ℕ → ℝ) (hγ : ∀ j, 0 < γ j)
    (hγ1 : γ 1 = (1 / 2 : ℝ) ^ 12) (z_tilde : Fin 2 → ℤ) (hz1 : z_tilde (1 : Fin 2) = 2 ^ 10) :
    (2 : ℝ) ^ (-12 : ℤ) ≤
      worstCaseError (2 ^ 10) 2 2 γ z_tilde -
        truncQualityTAlpha (2 ^ 10) 2 10 2 γ w z_tilde := by
  let g : (Fin 2 → ℤ) → ℝ := fun ℓ ↦
    if ℓ ≠ 0 then charInd (2 ^ 10) (∑ j, ℓ j * z_tilde j) / decayWeight 2 γ ℓ else 0
  have hg_nn : ∀ ℓ, 0 ≤ g ℓ := fun ℓ ↦ by
    dsimp only [g]
    split_ifs
    · exact div_nonneg (charInd_nonneg _ _) (decayWeight_pos 2 hγ ℓ).le
    · exact le_rfl
  have hg_summ : Summable g := summable_worstCaseError (2 ^ 10) 2 (by norm_num) hγ z_tilde
  let ℓ_star : Fin 2 → ℤ := fun j ↦ if j.1 = 1 then 1 else 0
  have hℓ_not_mem : ℓ_star ∉ (truncBox (d := 2) 10 w).erase 0 := by
    intro hmem
    rw [Finset.mem_erase] at hmem
    have hbox := (mem_truncBox.mp hmem.2) ⟨1, by omega⟩
    rw [mem_truncCoordBox, hw1, Nat.sub_self, pow_zero, sub_self, neg_zero] at hbox
    simp only [ℓ_star, ↓reduceIte] at hbox
    omega
  have hℓ_ne : ℓ_star ≠ 0 := fun h0 ↦ by
    have := congrFun h0 ⟨1, by omega⟩
    simp [ℓ_star] at this
  have hsum_ins :
      ∑ ℓ ∈ insert ℓ_star ((truncBox (d := 2) 10 w).erase 0), g ℓ ≤
        worstCaseError (2 ^ 10) 2 2 γ z_tilde := by
    rw [worstCaseError_def]
    exact hg_summ.sum_le_tsum _ fun ℓ _ ↦ hg_nn ℓ
  have hT_eq :
      truncQualityTAlpha (2 ^ 10) 2 10 2 γ w z_tilde =
        ∑ ℓ ∈ (truncBox (d := 2) 10 w).erase 0, g ℓ := by
    rw [truncQualityTAlpha_def]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hne : ℓ ≠ 0 := (Finset.mem_erase.mp hℓ).1
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hne h).symm
  have hg_star : g ℓ_star = (2 : ℝ) ^ (-12 : ℤ) := by
    have hdot : (∑ j : Fin 2, ℓ_star j * z_tilde j) = 2 ^ 10 := by
      rw [Fin.sum_univ_two]
      simp [ℓ_star, hz1]
    have hdvd : ((2 ^ 10 : ℕ) : ℤ) ∣ ∑ j : Fin 2, ℓ_star j * z_tilde j := by
      rw [hdot]; norm_num
    have hsupp : ellSupp ℓ_star = {1} := by
      ext j
      rw [mem_ellSupp, Finset.mem_singleton]
      fin_cases j <;> simp [ℓ_star]
    have hdec : decayWeight 2 γ ℓ_star = 2 ^ 12 := by
      rw [decayWeight_def, hsupp, Finset.prod_singleton, Fin.val_one, hγ1]
      simp only [ℓ_star, Fin.val_one, ↓reduceIte, Int.cast_one, abs_one, Real.one_rpow, mul_one]
      norm_num
    dsimp only [g]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hℓ_ne h, charInd_of_dvd hdvd, hdec]
    norm_num
  rw [Finset.sum_insert hℓ_not_mem, ← hT_eq, hg_star] at hsum_ins
  linarith

/-- Counterexample showing that for valid weights satisfying all hypotheses of Corollary 1 Part 2
(`∑ γ_j^{1/α} 2^{w_j} < ∞`), the literal formula `F_1^{lit}(γ) = ∏ (1 + γ_j 4 ζ(α) 2^{w_j})`
(line 1423) is strictly smaller than `N^α (e_{N,d,α,γ}(\tilde{z}) - T_{α,γ}(N,\tilde{z},w))`,
so it cannot serve as the truncation bound from Proposition 1. -/
theorem erratum_cor_part2_literal_F1_fails :
    let d := 2
    let m := 10
    let α : ℝ := 2
    let w : ℕ → ℕ := fun j ↦ if j = 0 then 0 else 10
    let γ : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (2 * j + 10)
    let z_tilde := redCBCDBD d m (fun j ↦ (γ j) ^ (1 / α)) w
    ((∀ j, 0 < γ j) ∧ w 0 = 0 ∧ Monotone w ∧ 1 < α ∧
      Summable (fun j ↦ (γ j) ^ (1 / α) * (2 : ℝ) ^ w j)) ∧
      corPart2LiteralF1 α γ w <
        (2 ^ m : ℝ) ^ α *
          (worstCaseError (2 ^ m) d α γ z_tilde -
            truncQualityTAlpha (2 ^ m) d m α γ w z_tilde) := by
  dsimp only
  let w : ℕ → ℕ := fun j ↦ if j = 0 then 0 else 10
  let γ : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (2 * j + 10)
  let z_tilde := redCBCDBD 2 10 (fun j ↦ (γ j) ^ (1 / (2 : ℝ))) w
  have hγ : ∀ j, 0 < γ j := fun j ↦ by dsimp only [γ]; positivity
  have hw_mono : Monotone w := by
    intro a b hab
    dsimp only [w]
    split_ifs <;> omega
  have hsumm_half : Summable (fun j ↦ (γ j) ^ (1 / (2 : ℝ)) * (2 : ℝ) ^ w j) := by
    have hgeom : Summable (fun j : ℕ ↦ (32 : ℝ) * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 32
    refine hgeom.of_nonneg_of_le (fun j ↦ mul_nonneg (Real.rpow_nonneg (hγ j).le _)
      (by positivity)) fun j ↦ ?_
    have hpow : (γ j) ^ (1 / (2 : ℝ)) = (1 / 2 : ℝ) ^ (j + 5) := by
      dsimp only [γ]
      rw [← Real.rpow_natCast (1 / 2 : ℝ) (2 * j + 10), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (1 / 2 : ℝ) (j + 5)]
      congr 1
      push_cast; ring
    rw [hpow]
    dsimp only [w]
    split_ifs with hj0
    · subst hj0; norm_num
    · have heq : (1 / 2 : ℝ) ^ (j + 5) * (2 : ℝ) ^ 10 = 32 * (1 / 2 : ℝ) ^ j := by
        rw [pow_add]
        norm_num
        ring
      exact heq.le
  refine ⟨⟨hγ, rfl, hw_mono, by norm_num, hsumm_half⟩, ?_⟩
  let a : ℕ → ℝ := fun j ↦ γ j * (4 * (riemannZeta 2).re) * (2 : ℝ) ^ w j
  have hzeta_pos : 0 < (riemannZeta 2).re := riemannZeta_re_pos_of_one_lt (by norm_num)
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ by dsimp only [a]; positivity
  have ha_shift : (fun n : ℕ ↦ a (n + 1)) = fun n : ℕ ↦ (riemannZeta 2).re * (1 / 4 : ℝ) ^ n := by
    ext n
    dsimp only [a, γ, w]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have h1 : (1 / 2 : ℝ) ^ (2 * (n + 1) + 10) = (1 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ 12 := by
      rw [show 2 * (n + 1) + 10 = 2 * n + 12 by ring, pow_add, pow_mul]
      norm_num
    rw [h1]
    norm_num
    ring
  have ha_summ_succ : Summable (fun n : ℕ ↦ a (n + 1)) := by
    rw [ha_shift]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have ha_summ : Summable a := (summable_nat_add_iff 1).mp ha_summ_succ
  have htsum_a : ∑' j : ℕ, a j < 4 := by
    have hsplit : ∑' j : ℕ, a j = a 0 + ∑' n : ℕ, a (n + 1) := ha_summ.tsum_eq_zero_add
    have hsucc : ∑' n : ℕ, a (n + 1) = (riemannZeta 2).re * (4 / 3) := by
      rw [ha_shift, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have ha0_eq : a 0 = (riemannZeta 2).re * (1 / 256) := by
      dsimp only [a, γ, w]
      norm_num
      ring
    rw [hsplit, hsucc, ha0_eq]
    nlinarith [riemannZeta_two_re_lt_eight_thirds]
  have hF1_lt : corPart2LiteralF1 2 γ w < 65 := by
    rw [corPart2LiteralF1_def]
    have hexp_le : ∏' j : ℕ, (1 + a j) ≤ Real.exp (∑' j : ℕ, a j) :=
      QMC.tprod_one_add_le_exp_tsum ha_nn ha_summ
    have hexp4 : Real.exp 4 < 65 := by
      have h1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h4]
      calc (Real.exp 1) ^ 4 < (2.8 : ℝ) ^ 4 :=
            pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
        _ < 65 := by norm_num
    exact hexp_le.trans_lt ((Real.exp_lt_exp.mpr htsum_a).trans hexp4)
  have hz1 : z_tilde (1 : Fin 2) = 2 ^ 10 := by
    dsimp only [z_tilde]
    rw [redCBCDBD_apply, Fin.val_one, redCBCDBDCoeff_of_le (m := 10) (s := 1) _ _ (by simp [w])]
    simp [w]
  have hdiff_ge : (2 : ℝ) ^ (-12 : ℤ) ≤
      worstCaseError (2 ^ 10) 2 2 γ z_tilde - truncQualityTAlpha (2 ^ 10) 2 10 2 γ w z_tilde :=
    cor_part2_diff_ge w (by simp [w]) γ hγ (by norm_num [γ]) z_tilde hz1
  have hlhs_ge : (256 : ℝ) ≤ (2 ^ 10 : ℝ) ^ (2 : ℝ) *
      (worstCaseError (2 ^ 10) 2 2 γ z_tilde - truncQualityTAlpha (2 ^ 10) 2 10 2 γ w z_tilde) := by
    have h256 : (2 ^ 10 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (-12 : ℤ) = 256 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [← h256]
    exact mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
  calc corPart2LiteralF1 (2 : ℝ) (fun j ↦ (1 / 2 : ℝ) ^ (2 * j + 10))
        (fun j ↦ if j = 0 then 0 else 10)
      = corPart2LiteralF1 2 γ w := rfl
    _ < 65 := hF1_lt
    _ ≤ 256 := by norm_num
    _ ≤ (2 ^ 10 : ℝ) ^ (2 : ℝ) *
          (worstCaseError (2 ^ 10) 2 2 γ z_tilde -
            truncQualityTAlpha (2 ^ 10) 2 10 2 γ w z_tilde) := hlhs_ge
    _ = _ := rfl

/-! ### 4. Literal Array Indexing in Algorithm 2 (`\label{alg:fast-redcbcdbd}`, L1516) -/

/-- Counterexample showing that the literal RHS vector index `k * 2 ^ (m - w_{s-1} - v)` printed on
line 1516 of Algorithm 2 exceeds the vector bound `2^m` when
`w_s > w_{s-1}`, whereas the repaired index `k * 2 ^ (m - w_s - v)` stays strictly below `2^m`. -/
theorem erratum_alg2_rhs_index_oob :
    let d := 2; let m := 4; let s := 1; let v := 2; let ℓ := 1; let k := 5
    let w : ℕ → ℕ := fun j ↦ if j = 0 then 0 else 1
    (w 0 = 0 ∧ Monotone w ∧ effectiveDim d m w = 2 ∧ 2 ≤ v ∧ v ≤ m - w s ∧
      ℓ < 2 ^ w s ∧ k ∈ Finset.Icc (ℓ * 2 ^ v + 1) ((ℓ + 1) * 2 ^ v - 1) ∧ Odd k) ∧
      ¬ (k * 2 ^ (m - w (s - 1) - v) < 2 ^ m) ∧
      k * 2 ^ (m - w s - v) < 2 ^ m := by
  dsimp only
  let w : ℕ → ℕ := fun j ↦ if j = 0 then 0 else 1
  have hw_mono : Monotone w := fun a b hab ↦ by dsimp only [w]; split_ifs <;> omega
  have heff : effectiveDim 2 4 w = 2 :=
    effectiveDim_eq_of_forall_lt fun j hj ↦ by dsimp only [w]; split_ifs <;> omega
  refine ⟨⟨rfl, hw_mono, heff, by norm_num, by simp, by simp,
    by norm_num, ⟨2, by norm_num⟩⟩, ?_, ?_⟩
  · simp
  · simp

/-- Counterexample showing that even when the literal RHS index `k * 2 ^ (m - w_{s-1} - v)` from
line 1516 of Algorithm 2 falls inside `[1, 2^m - 1]`, it points to `r(s - 1, v, k)` instead of the
required `r(s - 1, v + w_s - w_{s-1}, k)` from `\eqref{eq:fast-eval-h_sw}`. -/
theorem erratum_alg2_rhs_index_mismatch {γ : ℕ → ℝ} (hγ0 : 0 < γ 0) :
    let d := 2; let m := 4; let s := 1; let v := 2; let ℓ := 0; let k := 1
    let w : ℕ → ℕ := fun j ↦ if j = 0 then 0 else 1
    let z := redCBCDBDCoeff m γ w
    (w 0 = 0 ∧ Monotone w ∧ effectiveDim d m w = 2 ∧ 2 ≤ v ∧ v ≤ m - w s ∧
      ℓ < 2 ^ w s ∧ k ∈ Finset.Icc (ℓ * 2 ^ v + 1) ((ℓ + 1) * 2 ^ v - 1) ∧ Odd k ∧
      k * 2 ^ (m - w (s - 1) - v) < 2 ^ m ∧ k * 2 ^ (m - w s - v) < 2 ^ m) ∧
      fastKernelR m γ w z (s - 1) v k ≠
        fastKernelR m γ w z (s - 1) (v + w s - w (s - 1)) k := by
  dsimp only
  let w : ℕ → ℕ := fun j ↦ if j = 0 then 0 else 1
  let z := redCBCDBDCoeff 4 γ w
  have hw_mono : Monotone w := fun a b hab ↦ by dsimp only [w]; split_ifs <;> omega
  have heff : effectiveDim 2 4 w = 2 :=
    effectiveDim_eq_of_forall_lt fun j hj ↦ by dsimp only [w]; split_ifs <;> omega
  refine ⟨⟨rfl, hw_mono, heff, by norm_num, by simp, by simp,
    by norm_num, ⟨0, by norm_num⟩, by simp, by simp⟩, ?_⟩
  have h1 : fastKernelR 4 γ w z 0 2 1 =
      1 + γ 0 * Real.log ((Real.sin (Real.pi / 4)) ^ 2)⁻¹ := by
    rw [fastKernelR_zero 4 γ w (redCBCDBDCoeff_zero 4 γ w)]
    congr 4; norm_num
  have h2 : fastKernelR 4 γ w z 0 3 1 =
      1 + γ 0 * Real.log ((Real.sin (Real.pi / 8)) ^ 2)⁻¹ := by
    rw [fastKernelR_zero 4 γ w (redCBCDBDCoeff_zero 4 γ w)]
    congr 4; norm_num
  have hsin8_pos : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin8_lt : Real.sin (Real.pi / 8) < 1 / 2 := by
    have hle := Real.sin_le (by positivity : 0 ≤ Real.pi / 8)
    linarith [Real.pi_lt_four]
  have hsq8_lt : (Real.sin (Real.pi / 8)) ^ 2 < 1 / 4 := by
    nlinarith
  have hsq4_eq : (Real.sin (Real.pi / 4)) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlog_lt : Real.log ((Real.sin (Real.pi / 4)) ^ 2)⁻¹ <
      Real.log ((Real.sin (Real.pi / 8)) ^ 2)⁻¹ := by
    refine Real.log_lt_log (by rw [hsq4_eq]; norm_num) ?_
    rw [hsq4_eq]
    have hsq8_pos : 0 < (Real.sin (Real.pi / 8)) ^ 2 := sq_pos_of_pos hsin8_pos
    rw [inv_lt_inv₀ (by positivity) hsq8_pos]
    linarith
  have hlt : fastKernelR 4 γ w z 0 2 1 < fastKernelR 4 γ w z 0 (2 + w 1 - w 0) 1 := by
    rw [h1, show 2 + w 1 - w 0 = 3 by simp [w], h2]
    nlinarith
  exact ne_of_lt hlt

end Papers.arxiv_2211_12237
