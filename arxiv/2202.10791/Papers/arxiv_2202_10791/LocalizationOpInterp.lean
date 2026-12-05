module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10791.LocalizationOpMp

import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Hadamard Interpolation and Compactness of Localization Operators

This module completes Section 4.1 of `arXiv:2202.10791` (`main.tex:362-397`):
1. `locOp_hadamard_interp_le` and Theorem 4.4 (`th1`, `thm4_4_locOp`): Hadamard three-lines
   interpolation between $M^1$ and $M^\infty$ plus density of finitely supported modes gives
   unique bounded extension and $\Vert \mathfrak{L}^{g_1, g_2}_\varsigma \Vert_{\mathcal{B}(\ell^2)}
   \le \Vert \varsigma \Vert_{M^p} \Vert g_1 \Vert_{M^1} \Vert g_2 \Vert_{M^1}$ for
   $1 < p < \infty$.
2. Theorem 4.5 (`th2`, `thm4_5_isCompactOperator`): compactness of
   $\mathfrak{L}^{g_1, g_2}_\varsigma$ on $\ell^2(\mathbb{Z}^n)$ for all $1 \le p < \infty$ via
   trace-class membership on $M^1$ and operator-norm approximation.

## Main declarations

* `Papers.arxiv_2202_10791.locOp_hadamard_interp_le`: finite-support $M^p$ interpolation bound.
* `Papers.arxiv_2202_10791.thm4_4_locOp`: Theorem 4.4 (`th1`).
* `Papers.arxiv_2202_10791.thm4_5_isCompactOperator`: Theorem 4.5 (`th2`).

## Source correspondence

* `main.tex` (`arXiv:2202.10791`):
  * Theorem 4.4 (`main.tex:362-379`, label `th1`).
  * Theorem 4.5 (`main.tex:381-397`, label `th2`).

## Formalization Notes

None (in the proof of Theorem 4.5, `main.tex:386-393` writes the $S_1$ trace estimate directly for
general $\varsigma \in M^1$; trace-class membership is proved rigorously via
`locOp_gauge_traceClass_le`).
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

/-- **Hadamard three-lines interpolation bound for localization operators** (`main.tex:367-368`):
for any finitely supported mode symbol $\eta \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ and
$1 < p < \infty$, Hadamard's three-lines theorem interpolating Proposition 4.2 ($p = 1$) and
Proposition 4.3 ($p = \infty$) yields
$\Vert \mathfrak{L}^{g_1, g_2}_\eta \Vert_{\mathcal{B}(\ell^2)} \le
\Vert \eta \Vert_{M^p} \Vert g_1 \Vert_{M^1} \Vert g_2 \Vert_{M^1}$. -/
theorem locOp_hadamard_interp_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (s : Finset (Lat n × Lat n)) (η : ModPhase n 1)
    (hs : ∀ q ∉ s, ModPhase.toEllP n 1 η q = 0) (g₁ g₂ : ModSpace n 1) :
    ‖locOp (ModPhase.mono Fact.out η : ModPhase n p) g₁ g₂‖ ≤
      ‖(ModPhase.mono Fact.out η : ModPhase n p)‖ * ‖g₁‖ * ‖g₂‖ := by
  let ς : ModPhase n p := ModPhase.mono Fact.out η
  rcases eq_or_ne ς 0 with h0 | hne
  · rw [show (ModPhase.mono Fact.out η : ModPhase n p) = ς from rfl, h0, locOp_zero_symbol,
      norm_zero]
    positivity
  have hς_pos : 0 < ‖ς‖ := norm_pos_iff.mpr hne
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1
  have hpr_pos : 0 < p.toReal := zero_lt_one.trans hpr
  let a : Lat n × Lat n → ℂ := ModPhase.toEllP n 1 η
  have hς_norm_pow : ‖ς‖ ^ p.toReal = ∑ q ∈ s, ‖a q‖ ^ p.toReal := by
    rw [← (ModPhase.toEllP n p).norm_map ς, lp.norm_eq_tsum_rpow hpr_pos, one_div,
      Real.rpow_inv_rpow (tsum_nonneg fun _ ↦ by positivity) hpr_pos.ne', tsum_eq_sum]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [ς, a]
    · intro q hq
      have hq0 : ModPhase.toEllP n p ς q = 0 := by
        simpa [ς, ModPhase.mono_toEllP] using hs q hq
      simp [hq0, hpr_pos.ne']
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  refine norm_le_of_norm_inner_le _ (by positivity) fun h ↦ ?_
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have : Fact (1 ≤ ENNReal.conjExponent (1 : ℝ≥0∞)) := fact_one_le_conjExponent
  have : (2 : ℝ≥0∞).HolderConjugate 2 :=
    ENNReal.HolderConjugate.of_toReal (by simp [Real.holderConjugate_iff]; norm_num)
  let f₂ := (ModSpace.toEllP n 2).symm f
  let h₂ := (ModSpace.toEllP n 2).symm h
  let prod_c : Lat n × Lat n → ℂ := fun q ↦ conj (stftProdCoeff g₂ g₁ h₂ f₂ q)
  let az : ℂ → Lat n × Lat n → ℂ := fun z q ↦
    if q ∈ s ∧ a q ≠ 0 then
      (a q / (‖a q‖ : ℂ)) *
        Complex.exp ((p.toReal : ℂ) * (1 - z) * (Real.log (‖a q‖ / ‖ς‖) : ℂ))
    else 0
  let Φ : ℂ → ℂ := fun z ↦ ∑ q ∈ s, az z q * prod_c q
  have hΦ_diff : Differentiable ℂ Φ := by
    refine Differentiable.fun_sum fun q _ ↦ Differentiable.mul_const ?_ (prod_c q)
    by_cases hq : q ∈ s ∧ a q ≠ 0
    · have heq : (fun z : ℂ ↦ az z q) = fun z : ℂ ↦
          (a q / (‖a q‖ : ℂ)) *
            Complex.exp ((p.toReal : ℂ) * (1 - z) * (Real.log (‖a q‖ / ‖ς‖) : ℂ)) := by
        funext z; dsimp only [az]; rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]
      rw [heq]; fun_prop
    · have heq : (fun z : ℂ ↦ az z q) = fun _ ↦ 0 := by
        funext z; dsimp only [az]; rw [ite_eq_right_of_eq_false _ _ (eq_false hq)]
      rw [heq]; exact differentiable_const 0
  have haz_re : ∀ z q, ‖az z q‖ = ‖az (z.re : ℂ) q‖ := fun z q ↦ by
    by_cases hq : q ∈ s ∧ a q ≠ 0
    · dsimp only [az]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hq), ite_eq_left_of_eq_true _ _ (eq_true hq)]
      simp only [norm_mul, Complex.norm_exp]
      congr 2
      simp [Complex.mul_re]
    · dsimp only [az]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hq), ite_eq_right_of_eq_false _ _ (eq_false hq)]
  let ψ : ℝ → ℝ := fun t ↦ ∑ q ∈ s, ‖az (t : ℂ) q‖ * ‖prod_c q‖
  have hψ_cont : Continuous ψ := by
    have hsum_cont : ∀ t : Finset (Lat n × Lat n),
        Continuous fun x : ℝ ↦ ∑ q ∈ t, ‖az (x : ℂ) q‖ * ‖prod_c q‖ := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert q t hqt ih =>
        simp_rw [Finset.sum_insert hqt]
        refine Continuous.add ?_ ih
        by_cases hqa : q ∈ s ∧ a q ≠ 0
        · have heq : (fun x : ℝ ↦ ‖az (x : ℂ) q‖ * ‖prod_c q‖) = fun x : ℝ ↦
              ‖(a q / (‖a q‖ : ℂ)) * Complex.exp ((p.toReal : ℂ) * (1 - (x : ℂ)) *
                (Real.log (‖a q‖ / ‖ς‖) : ℂ))‖ * ‖prod_c q‖ := by
            funext x; dsimp only [az]; rw [ite_eq_left_of_eq_true _ _ (eq_true hqa)]
          rw [heq]; fun_prop
        · have heq : (fun x : ℝ ↦ ‖az (x : ℂ) q‖ * ‖prod_c q‖) = fun _ ↦ 0 := by
            funext x; dsimp only [az]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hqa), norm_zero, zero_mul]
          rw [heq]; exact continuous_const
    exact hsum_cont s
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc (0 : ℝ) 1) hψ_cont.continuousOn
  have hΦ_bdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine le_trans (norm_sum_le s fun q ↦ az z q * prod_c q) ?_
    refine le_trans (Finset.sum_le_sum fun q _ ↦ ?_) (hM ⟨z.re, ⟨hz.1, hz.2⟩, rfl⟩)
    rw [norm_mul, haz_re]
  let Bbound : ℝ := ‖g₁‖ * ‖g₂‖ * ‖f‖ * ‖h‖
  have hB_nn : 0 ≤ Bbound := by positivity
  have haz_eval : ∀ (z : ℂ) (q : Lat n × Lat n), q ∈ s → a q ≠ 0 →
      ‖az z q‖ = (‖a q‖ / ‖ς‖) ^ (p.toReal * (1 - z.re)) := fun z q hqs haq ↦ by
    have hpos : 0 < ‖a q‖ / ‖ς‖ := div_pos (norm_pos_iff.mpr haq) hς_pos
    dsimp only [az]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hqs, haq⟩), norm_mul, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr haq), one_mul, Complex.norm_exp]
    have hre : ((p.toReal : ℂ) * (1 - z) * (Real.log (‖a q‖ / ‖ς‖) : ℂ)).re =
        Real.log (‖a q‖ / ‖ς‖) * (p.toReal * (1 - z.re)) := by
      simp [Complex.mul_re]; ring
    rw [hre, ← Real.rpow_def_of_pos hpos]
  have haz_mem : ∀ z : ℂ, Memℓp (az z) 1 := fun z ↦ by
    rw [memℓp_gen_iff one_pos]
    refine summable_of_ne_finset_zero (s := s) fun q hq ↦ ?_
    have hz0 : az z q = 0 := by
      dsimp only [az]; split_ifs with h <;> [exact absurd h.1 hq; rfl]
    rw [hz0, norm_zero, ENNReal.toReal_one, Real.rpow_one]
  have hΦ_eq_M1 : ∀ z : ℂ, Φ z =
      ⟪h, locOp ((ModPhase.toEllP n 1).symm ⟨az z, haz_mem z⟩) g₁ g₂ f⟫_ℂ := fun z ↦ by
    rw [locOp_inner_pairing, ModPhase.pairing_def, tsum_eq_sum (s := s)]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [ModPhase.mono_toEllP, ModPhase.toEllP_symm_apply, stftProdModPhase_toEllP]
    · intro q hq
      have h0 : az z q = 0 := by
        dsimp only [az]; split_ifs with h <;> [exact absurd h.1 hq; rfl]
      rw [ModPhase.toEllP_symm_apply]
      change az z q * _ = 0
      rw [h0, zero_mul]
  have hΦ_re0 : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖Φ z‖ ≤ Bbound := fun z hz ↦ by
    have hz0 : z.re = 0 := hz
    let ηz : ModPhase n 1 := (ModPhase.toEllP n 1).symm ⟨az z, haz_mem z⟩
    have hnorm_ηz : ‖ηz‖ ≤ 1 := by
      rw [← (ModPhase.toEllP n 1).norm_map, lp.norm_eq_tsum_rpow one_pos]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
      rw [tsum_eq_sum (s := s) fun q hq ↦ by
        have h0 : az z q = 0 := by
          dsimp only [az]; split_ifs with h <;> [exact absurd h.1 hq; rfl]
        rw [ModPhase.toEllP_symm_apply]
        change ‖az z q‖ = 0
        rw [h0, norm_zero]]
      have hsum_eq : (∑ q ∈ s, ‖ModPhase.toEllP n 1 ηz q‖) ≤
          ∑ q ∈ s, ‖a q‖ ^ p.toReal / ‖ς‖ ^ p.toReal := by
        refine Finset.sum_le_sum fun q hqs ↦ ?_
        rw [ModPhase.toEllP_symm_apply]
        by_cases haq : a q = 0
        · have hz_q : az z q = 0 := by
            dsimp only [az]; split_ifs with h <;> [exact absurd haq h.2; rfl]
          change ‖az z q‖ ≤ _
          rw [hz_q, norm_zero]
          positivity
        · change ‖az z q‖ ≤ _
          rw [haz_eval z q hqs haq, hz0, sub_zero, mul_one,
            Real.div_rpow (norm_nonneg _) hς_pos.le]
      rw [← Finset.sum_div, ← hς_norm_pow, div_self (Real.rpow_pos_of_pos hς_pos _).ne']
        at hsum_eq
      exact hsum_eq
    have hop := prop4_2_locOp_M1 ηz g₁ g₂
    rw [hΦ_eq_M1 z]
    calc ‖⟪h, locOp ηz g₁ g₂ f⟫_ℂ‖ ≤ ‖h‖ * ‖locOp ηz g₁ g₂ f‖ := norm_inner_le_norm _ _
      _ ≤ ‖h‖ * (‖locOp ηz g₁ g₂‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg h)
      _ ≤ ‖h‖ * ((1 * ‖g₁‖ * ‖g₂‖) * ‖f‖) := by
          gcongr
          exact hop.trans (by gcongr)
      _ = Bbound := by simp [Bbound]; ring
  have hΦ_re1 : ∀ z ∈ Complex.re ⁻¹' ({1} : Set ℝ), ‖Φ z‖ ≤ Bbound := fun z hz ↦ by
    have hz1 : z.re = 1 := hz
    let ηz1 : ModPhase n 1 := (ModPhase.toEllP n 1).symm ⟨az z, haz_mem z⟩
    let ηzInf : ModPhase n ∞ := ModPhase.mono le_top ηz1
    have hnorm_inf : ‖ηzInf‖ ≤ 1 := by
      rw [← (ModPhase.toEllP n ∞).norm_map, lp.norm_eq_ciSup]
      refine ciSup_le fun q ↦ ?_
      rw [ModPhase.mono_toEllP, ModPhase.toEllP_symm_apply]
      by_cases hq : q ∈ s ∧ a q ≠ 0
      · change ‖az z q‖ ≤ 1
        rw [haz_eval z q hq.1 hq.2, hz1, sub_self, mul_zero, Real.rpow_zero]
      · have h0 : az z q = 0 := by
          dsimp only [az]; rw [ite_eq_right_of_eq_false _ _ (eq_false hq)]
        change ‖az z q‖ ≤ 1
        rw [h0, norm_zero]
        norm_num
    have hΦ_inf : Φ z = ⟪h, locOp ηzInf g₁ g₂ f⟫_ℂ := by
      rw [hΦ_eq_M1 z, ← locOp_mono (p := 1) (q := ∞) le_top ηz1 g₁ g₂]
    have hop := prop4_3_locOp_MInf ηzInf g₁ g₂
    rw [hΦ_inf]
    calc ‖⟪h, locOp ηzInf g₁ g₂ f⟫_ℂ‖ ≤ ‖h‖ * ‖locOp ηzInf g₁ g₂ f‖ := norm_inner_le_norm _ _
      _ ≤ ‖h‖ * (‖locOp ηzInf g₁ g₂‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg h)
      _ ≤ ‖h‖ * ((1 * ‖g₁‖ * ‖g₂‖) * ‖f‖) := by
          gcongr
          exact hop.trans (by gcongr)
      _ = Bbound := by simp [Bbound]; ring
  let θ : ℝ := 1 / p.toReal
  let z₀ : ℂ := ((1 - θ : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    refine ⟨?_, ?_⟩
    · simp only [z₀, θ, Complex.ofReal_re, sub_nonneg, one_div]
      exact inv_le_one_of_one_le₀ hpr.le
    · simp only [z₀, θ, Complex.ofReal_re, sub_le_self_iff]
      positivity
  have hΦ_z₀ : Φ z₀ = (‖ς‖⁻¹ : ℂ) * ⟪h, locOp ς g₁ g₂ f⟫_ℂ := by
    have haz_z₀ : ∀ q ∈ s, az z₀ q = (‖ς‖⁻¹ : ℂ) * a q := fun q hqs ↦ by
      by_cases haq : a q = 0
      · have h0 : az z₀ q = 0 := by
          dsimp only [az]; split_ifs with h <;> [exact absurd haq h.2; rfl]
        rw [h0, haq, mul_zero]
      · have hpos : 0 < ‖a q‖ / ‖ς‖ := div_pos (norm_pos_iff.mpr haq) hς_pos
        have hexp1 : (p.toReal : ℂ) * (1 - z₀) = 1 := by
          have hr : p.toReal * (1 - (1 - θ)) = 1 := by
            simp only [θ, sub_sub_cancel, one_div]
            exact mul_inv_cancel₀ hpr_pos.ne'
          have := congrArg (fun x : ℝ ↦ (x : ℂ)) hr
          simpa [z₀] using this
        dsimp only [az]
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hqs, haq⟩), hexp1, one_mul, ← Complex.ofReal_exp,
          Real.exp_log hpos]
        push_cast
        have hn : (‖a q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr haq)
        field_simp [hn, Complex.ofReal_ne_zero.mpr hς_pos.ne']
    rw [locOp_inner_pairing, ModPhase.pairing_def, tsum_eq_sum (s := s), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun q hqs ↦ ?_
      rw [haz_z₀ q hqs, ModPhase.mono_toEllP, ModPhase.mono_toEllP, stftProdModPhase_toEllP]
      change _ = (‖ς‖⁻¹ : ℂ) * (a q * prod_c q)
      ring
    · intro q hq
      have h0 : ModPhase.toEllP n p ς q = 0 := by
        simpa [ς, ModPhase.mono_toEllP] using hs q hq
      rw [h0, zero_mul]
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    Φ hz₀_mem hΦ_diff.diffContOnCl hΦ_bdd hΦ_re0 hΦ_re1
  have hrhs_eq : Bbound ^ (1 - z₀.re) * Bbound ^ z₀.re = Bbound := by
    rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
    · rw [← hB0]
      have hz1 : z₀.re ≠ 0 := by
        simp only [z₀, θ, Complex.ofReal_re, one_div]
        exact sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ hpr))
      simp [Real.zero_rpow hz1]
    · rw [← Real.rpow_add hBpos, sub_add_cancel, Real.rpow_one]
  have hinv_norm : ‖((‖ς‖ : ℂ)⁻¹)‖ = ‖ς‖⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  rw [hrhs_eq, hΦ_z₀, norm_mul] at hhad
  have hhad' : ‖ς‖⁻¹ * ‖⟪h, locOp ς g₁ g₂ f⟫_ℂ‖ ≤ Bbound := by
    rwa [← hinv_norm]
  rw [inv_mul_le_iff₀ hς_pos] at hhad'
  calc ‖⟪h, locOp ς g₁ g₂ f⟫_ℂ‖ ≤ ‖ς‖ * Bbound := hhad'
    _ = ‖ς‖ * ‖g₁‖ * ‖g₂‖ * ‖f‖ * ‖h‖ := by simp [Bbound]; ring

/-- **Theorem 4.4** (`th1`, `main.tex:362-379`): for $1 < p < \infty$ and $g_1, g_2 \in
M^1(\mathbb{Z}^n)$, the localization operator $\varsigma \mapsto \mathfrak{L}^{g_1, g_2}_\varsigma$
is a bounded linear map $M^p(\mathbb{Z}^n \times \mathbb{T}^n) \to
\mathcal{B}(\ell^2(\mathbb{Z}^n))$
with $\Vert \mathfrak{L}^{g_1, g_2}_\varsigma \Vert_{\mathcal{B}(\ell^2)} \le
\Vert \varsigma \Vert_{M^p} \Vert g_1 \Vert_{M^1} \Vert g_2 \Vert_{M^1}$, and it is the unique
bounded linear extension from $M^1(\mathbb{Z}^n \times \mathbb{T}^n) \cap
M^\infty(\mathbb{Z}^n \times \mathbb{T}^n)$. -/
theorem thm4_4_locOp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (g₁ g₂ : ModSpace n 1) :
    (∀ ς : ModPhase n p, ‖locOp ς g₁ g₂‖ ≤ ‖ς‖ * ‖g₁‖ * ‖g₂‖) ∧
      (∀ Φ : ModPhase n p →L[ℂ] (ell2 n →L[ℂ] ell2 n),
        (∀ η : ModPhase n 1, Φ (ModPhase.mono Fact.out η) = locOp η g₁ g₂) →
        ∀ ς : ModPhase n p, Φ ς = locOp ς g₁ g₂) := by
  refine ⟨fun ς ↦ ?_, fun Φ hΦ ς ↦ ?_⟩
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hg_pos : 0 < ‖g₁‖ * ‖g₂‖ + 1 := by positivity
    let ε : ℝ := δ / (2 * (‖g₁‖ * ‖g₂‖ + 1))
    obtain ⟨s, η, hs, hlt⟩ := ModPhase.exists_finset_approx hp_top ς (by positivity : 0 < ε)
    let ς' : ModPhase n p := ModPhase.mono Fact.out η
    have hsplit : locOp ς g₁ g₂ = locOp (ς - ς') g₁ g₂ + locOp ς' g₁ g₂ := by
      rw [← locOp_add_symbol, sub_add_cancel]
    have hdiff : ‖locOp (ς - ς') g₁ g₂‖ ≤ ε * ‖g₁‖ * ‖g₂‖ := by
      calc ‖locOp (ς - ς') g₁ g₂‖ ≤ ‖ς - ς'‖ * ‖g₁‖ * ‖g₂‖ := locOp_norm_le _ _ _
        _ ≤ ε * ‖g₁‖ * ‖g₂‖ := by gcongr
    have hnorm_ς' : ‖ς'‖ ≤ ‖ς‖ + ε := by
      calc ‖ς'‖ = ‖ς - (ς - ς')‖ := by simp
        _ ≤ ‖ς‖ + ‖ς - ς'‖ := norm_sub_le _ _
        _ ≤ ‖ς‖ + ε := by gcongr
    have hmain : ‖locOp ς' g₁ g₂‖ ≤ (‖ς‖ + ε) * ‖g₁‖ * ‖g₂‖ :=
      (locOp_hadamard_interp_le hp1 hp_top s η hs g₁ g₂).trans (by gcongr)
    calc ‖locOp ς g₁ g₂‖ = ‖locOp (ς - ς') g₁ g₂ + locOp ς' g₁ g₂‖ := by rw [hsplit]
      _ ≤ ‖locOp (ς - ς') g₁ g₂‖ + ‖locOp ς' g₁ g₂‖ := norm_add_le _ _
      _ ≤ ε * ‖g₁‖ * ‖g₂‖ + (‖ς‖ + ε) * ‖g₁‖ * ‖g₂‖ := add_le_add hdiff hmain
      _ = ‖ς‖ * ‖g₁‖ * ‖g₂‖ + 2 * ε * (‖g₁‖ * ‖g₂‖) := by ring
      _ ≤ ‖ς‖ * ‖g₁‖ * ‖g₂‖ + 2 * ε * (‖g₁‖ * ‖g₂‖ + 1) := by
          gcongr; linarith
      _ = ‖ς‖ * ‖g₁‖ * ‖g₂‖ + δ := by
          dsimp only [ε]; field_simp [hg_pos.ne']
  · refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)))
    have hden : 0 < ‖Φ‖ + ‖g₁‖ * ‖g₂‖ + 1 := by positivity
    let δ : ℝ := ε / (‖Φ‖ + ‖g₁‖ * ‖g₂‖ + 1)
    obtain ⟨_, η, _, hlt⟩ := ModPhase.exists_finset_approx hp_top ς (by positivity : 0 < δ)
    let ς' : ModPhase n p := ModPhase.mono Fact.out η
    have hsub : Φ ς - locOp ς g₁ g₂ = Φ (ς - ς') - locOp (ς - ς') g₁ g₂ := by
      have hΦη : Φ ς' = locOp ς' g₁ g₂ := (hΦ η).trans (locOp_mono Fact.out η g₁ g₂).symm
      have hΦeq : Φ ς = Φ (ς - ς') + Φ ς' := by
        rw [← map_add, sub_add_cancel]
      have hloc : locOp ς g₁ g₂ = locOp (ς - ς') g₁ g₂ + locOp ς' g₁ g₂ := by
        rw [← locOp_add_symbol, sub_add_cancel]
      rw [hΦeq, hloc, hΦη]
      abel
    rw [hsub]
    calc ‖Φ (ς - ς') - locOp (ς - ς') g₁ g₂‖
        ≤ ‖Φ (ς - ς')‖ + ‖locOp (ς - ς') g₁ g₂‖ := norm_sub_le _ _
      _ ≤ ‖Φ‖ * ‖ς - ς'‖ + ‖ς - ς'‖ * ‖g₁‖ * ‖g₂‖ :=
          add_le_add (Φ.le_opNorm _) (locOp_norm_le _ _ _)
      _ = (‖Φ‖ + ‖g₁‖ * ‖g₂‖) * ‖ς - ς'‖ := by ring
      _ ≤ (‖Φ‖ + ‖g₁‖ * ‖g₂‖ + 1) * δ :=
          mul_le_mul (by linarith) hlt.le (norm_nonneg _) hden.le
      _ = 0 + ε := by dsimp only [δ]; field_simp [hden.ne']; ring

/-- **Theorem 4.5** (`th2`, `main.tex:381-397`): for $1 \le p < \infty$,
$\varsigma \in M^p(\mathbb{Z}^n \times \mathbb{T}^n)$, and $g_1, g_2 \in M^1(\mathbb{Z}^n)$, the
localization operator $\mathfrak{L}^{g_1, g_2}_\varsigma : \ell^2(\mathbb{Z}^n) \to
\ell^2(\mathbb{Z}^n)$ is compact. -/
theorem thm4_5_isCompactOperator {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (ς : ModPhase n p) (g₁ g₂ : ModSpace n 1) :
    IsCompactOperator (locOp ς g₁ g₂) := by
  have hM1 : ∀ η : ModPhase n 1, IsCompactOperator (locOp η g₁ g₂) := fun η ↦
    TauCeti.isCompactOperator_of_gauge_schatten_lt_top le_rfl
      ((locOp_gauge_traceClass_le η g₁ g₂).trans_lt ENNReal.ofReal_lt_top)
  let seq : ℕ → ModPhase n 1 := fun k ↦
    (ModPhase.exists_finset_approx hp_top ς (by positivity : 0 < (k + 1 : ℝ)⁻¹)).choose_spec.choose
  have hseq_lt : ∀ k : ℕ, ‖ς - ModPhase.mono Fact.out (seq k)‖ < (k + 1 : ℝ)⁻¹ := fun k ↦
    (ModPhase.exists_finset_approx hp_top ς
      (by positivity : 0 < (k + 1 : ℝ)⁻¹)).choose_spec.choose_spec.2
  have htend : Tendsto (fun k : ℕ ↦ locOp (seq k) g₁ g₂) atTop (𝓝 (locOp ς g₁ g₂)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹ * (‖g₁‖ * ‖g₂‖)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖g₁‖ * ‖g₂‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hzero
    have hsub : locOp (seq k) g₁ g₂ - locOp ς g₁ g₂ =
        -locOp (ς - ModPhase.mono Fact.out (seq k)) g₁ g₂ := by
      rw [← locOp_mono (q := p) Fact.out (seq k) g₁ g₂]
      have hadd : locOp (ς - ModPhase.mono Fact.out (seq k)) g₁ g₂ +
          locOp (ModPhase.mono (q := p) Fact.out (seq k)) g₁ g₂ = locOp ς g₁ g₂ := by
        rw [← locOp_add_symbol, sub_add_cancel]
      exact eq_neg_of_add_eq_zero_left (by
        calc locOp (ModPhase.mono (q := p) Fact.out (seq k)) g₁ g₂ - locOp ς g₁ g₂ +
              locOp (ς - ModPhase.mono Fact.out (seq k)) g₁ g₂
            = (locOp (ς - ModPhase.mono Fact.out (seq k)) g₁ g₂ +
                locOp (ModPhase.mono (q := p) Fact.out (seq k)) g₁ g₂) - locOp ς g₁ g₂ := by abel
          _ = 0 := sub_eq_zero.mpr hadd)
    rw [hsub, norm_neg]
    calc ‖locOp (ς - ModPhase.mono Fact.out (seq k)) g₁ g₂‖
        ≤ ‖ς - ModPhase.mono Fact.out (seq k)‖ * ‖g₁‖ * ‖g₂‖ := locOp_norm_le _ _ _
      _ ≤ (k + 1 : ℝ)⁻¹ * (‖g₁‖ * ‖g₂‖) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (hseq_lt k).le
            (mul_nonneg (norm_nonneg g₁) (norm_nonneg g₂))
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall fun k ↦ hM1 (seq k))

end Papers.arxiv_2202_10791

end
