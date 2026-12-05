module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, "A simplified
   counterexample to the integral representation of the relaxation of double integrals",
   arXiv:2212.11200, https://arxiv.org/abs/2212.11200, DOI: https://doi.org/10.5802/crmath.558.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11200.ApproxPartition

/-!
# Coercive finite-integrand approximation and eventual non-representability

This module formalizes the positive approximation remark at lines 70 and 196–205 of
`main.tex` (`arXiv:2212.11200`). Whereas pure monotone truncation
without coercivity fails (`MonotoneTruncation.lean`), combining monotone pointwise convergence
`f n ↑ braidesIntegrand` with lower semicontinuity of each `f n` and a uniform superlinear
coercivity bound `Φ ‖z‖ ≤ f n₀ z` yields pointwise convergence of both the topological and
sequential weak-$L^1$ lower-semicontinuous envelopes to `weakLscEnvelope braidesEnergy`
(equivalently `braidesCharacFormula`). We construct an explicit continuous, quadratic-coercive,
everywhere-finite approximating sequence `coerciveApprox` satisfying these hypotheses, and prove
eventual non-representability (`∀ᶠ n, ¬ ...`) for any sequence of functionals whose relaxed
energies converge to `weakLscEnvelope braidesEnergy` on constants and step functions (without
convexity, measurability, or evenness hypotheses on the candidate representers `g_n`).

## Main declarations

* Superlinear coercivity and weak-$L^1$ envelope convergence:
  `tendsto_weakLscEnvelope_of_monotone_lsc_coercive`,
  `tendsto_weakSeqLscEnvelope_of_monotone_lsc_coercive`.
* Continuous quadratic-coercive witness:
  `coerciveApprox`, `coerciveApprox_def`, `monotone_coerciveApprox`,
  `tendsto_coerciveApprox`, `continuous_coerciveApprox`,
  `lowerSemicontinuous_coerciveApprox`, `coerciveApprox_lt_top`,
  `exists_superlinear_coercive_coerciveApprox_one`, `tendsto_weakLscEnvelope_coerciveApprox`,
  `tendsto_weakSeqLscEnvelope_coerciveApprox`.
* Eventual non-representability for approximating relaxations:
  `not_eventually_doubleIntegral_eq_of_tendsto`,
  `not_eventually_doubleIntegral_eq_coerciveApprox`,
  `not_eventually_doubleIntegral_eq_weakSeq_coerciveApprox`.
* Non-constant two-valued self-recovery witness:
  `weakLscEnvelope_braidesEnergy_eq_self_stepIndicator_half`.

## Source correspondence

* Source paper: `main.tex` (`arXiv:2212.11200`):
  - Lines 70 and 196–200 (finite-integrand approximation):
    `tendsto_weakLscEnvelope_of_monotone_lsc_coercive`,
    `tendsto_weakSeqLscEnvelope_of_monotone_lsc_coercive`, `coerciveApprox`,
    `tendsto_weakLscEnvelope_coerciveApprox`, `tendsto_weakSeqLscEnvelope_coerciveApprox`.
  - Lines 200–204 (eventual non-representability of approximating relaxations):
    `not_eventually_doubleIntegral_eq_of_tendsto`,
    `not_eventually_doubleIntegral_eq_coerciveApprox`,
    `not_eventually_doubleIntegral_eq_weakSeq_coerciveApprox`.
* Non-constant two-valued self-recovery witness:
  `weakLscEnvelope_braidesEnergy_eq_self_stepIndicator_half`.

## Formalization Notes

None (see `MonotoneTruncation.lean` and `README.md#formalization-notes` for why superlinear
coercivity at infinity
is required in addition to monotone convergence `f_n ↑ braidesIntegrand`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11200

open MeasureTheory Filter Set Topology
open scoped ENNReal


private lemma ereal_le_of_forall_coe_lt {a b : EReal}
    (h : ∀ r : ℝ, b < (r : EReal) → a ≤ (r : EReal)) : a ≤ b := by
  induction b with
  | top => exact le_top
  | bot =>
    induction a with
    | bot => exact le_rfl
    | top => exact False.elim ((EReal.coe_lt_top (0 : ℝ)).not_ge (h 0 (EReal.bot_lt_coe 0)))
    | coe x =>
      have hx := h (x - 1) (EReal.bot_lt_coe (x - 1))
      rw [EReal.coe_le_coe_iff] at hx
      linarith
  | coe y =>
    induction a with
    | bot => exact bot_le
    | top =>
      exact False.elim ((EReal.coe_lt_top (y + 1)).not_ge
        (h (y + 1) (EReal.coe_lt_coe_iff.mpr (by linarith))))
    | coe x =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hx := h (y + ε) (EReal.coe_lt_coe_iff.mpr (by linarith))
      rw [EReal.coe_le_coe_iff] at hx
      exact hx

/-! ### Convergence of relaxed functionals for monotone LSC coercive approximations -/

/-- If `f n ↑ braidesIntegrand` pointwise with each `f n` lower semicontinuous and `f n₀`
uniformly superlinearly coercive (`ENNReal.ofReal (Φ |z|) ≤ f n₀ z` with `Φ t / t → ∞`), then the
topological weak-$L^1$ lower-semicontinuous envelopes converge pointwise to
`weakLscEnvelope braidesEnergy u`. -/
theorem tendsto_weakLscEnvelope_of_monotone_lsc_coercive {f : ℕ → ℝ → ℝ≥0∞}
    (hf_mono : ∀ z, Monotone (fun n ↦ f n z))
    (hf_lim : ∀ z, Tendsto (fun n ↦ f n z) atTop (𝓝 (braidesIntegrand z)))
    (hf_lsc : ∀ n, LowerSemicontinuous (f n))
    {Φ : ℝ → ℝ} (hΦ : Tendsto (fun t ↦ Φ t / t) atTop atTop)
    {n₀ : ℕ} (hcoerc : ∀ z : ℝ, ENNReal.ofReal (Φ |z|) ≤ f n₀ z)
    (u : Lp ℝ 1 unitLebesgue) :
    Tendsto (fun n ↦ weakLscEnvelope (doubleIntegral (f n)) u)
      atTop (𝓝 (weakLscEnvelope braidesEnergy u)) := by
  have hfn_le (n : ℕ) (z : ℝ) : f n z ≤ braidesIntegrand z :=
    ge_of_tendsto (hf_lim z) (eventually_atTop.mpr ⟨n, fun _ hnm ↦ hf_mono z hnm⟩)
  have hF_mono : Monotone (fun n ↦ weakLscEnvelope (doubleIntegral (f n)) u) := fun m n hmn ↦
    weakLscEnvelope_mono (fun v ↦ doubleIntegral_mono (fun z ↦ hf_mono z hmn) v) u
  have hF_le (n : ℕ) : weakLscEnvelope (doubleIntegral (f n)) u ≤
      weakLscEnvelope braidesEnergy u := by
    rw [braidesEnergy_def]
    exact weakLscEnvelope_mono (fun v ↦ doubleIntegral_mono (hfn_le n) v) u
  have hiSup_le : (⨆ n : ℕ, weakLscEnvelope (doubleIntegral (f n)) u) ≤
      weakLscEnvelope braidesEnergy u := iSup_le hF_le
  have hle_iSup : weakLscEnvelope braidesEnergy u ≤
      ⨆ n : ℕ, weakLscEnvelope (doubleIntegral (f n)) u := by
    rw [weakLscEnvelope_braidesEnergy_eq]
    refine ereal_le_of_forall_coe_lt fun r hr ↦ ?_
    exact braidesCharacFormula_le_of_forall_weakLscEnvelope_lt hf_mono hf_lim hf_lsc hΦ hcoerc u
      fun n ↦ (le_iSup (fun m ↦ weakLscEnvelope (doubleIntegral (f m)) u) n).trans_lt hr
  simpa only [le_antisymm hle_iSup hiSup_le] using tendsto_atTop_iSup hF_mono

/-- Sequential weak-$L^1$ analogue of `tendsto_weakLscEnvelope_of_monotone_lsc_coercive`. -/
theorem tendsto_weakSeqLscEnvelope_of_monotone_lsc_coercive {f : ℕ → ℝ → ℝ≥0∞}
    (hf_mono : ∀ z, Monotone (fun n ↦ f n z))
    (hf_lim : ∀ z, Tendsto (fun n ↦ f n z) atTop (𝓝 (braidesIntegrand z)))
    (hf_lsc : ∀ n, LowerSemicontinuous (f n))
    {Φ : ℝ → ℝ} (hΦ : Tendsto (fun t ↦ Φ t / t) atTop atTop)
    {n₀ : ℕ} (hcoerc : ∀ z : ℝ, ENNReal.ofReal (Φ |z|) ≤ f n₀ z)
    (u : Lp ℝ 1 unitLebesgue) :
    Tendsto (fun n ↦ weakSeqLscEnvelope (doubleIntegral (f n)) u)
      atTop (𝓝 (weakSeqLscEnvelope braidesEnergy u)) := by
  have hfn_le (n : ℕ) (z : ℝ) : f n z ≤ braidesIntegrand z :=
    ge_of_tendsto (hf_lim z) (eventually_atTop.mpr ⟨n, fun _ hnm ↦ hf_mono z hnm⟩)
  have htop_lim : Tendsto (fun n ↦ weakLscEnvelope (doubleIntegral (f n)) u)
      atTop (𝓝 (weakSeqLscEnvelope braidesEnergy u)) := by
    rw [weakSeqLscEnvelope_braidesEnergy_eq, ← weakLscEnvelope_braidesEnergy_eq]
    exact tendsto_weakLscEnvelope_of_monotone_lsc_coercive hf_mono hf_lim hf_lsc hΦ hcoerc u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le htop_lim tendsto_const_nhds
    (fun n ↦ weakLscEnvelope_le_weakSeqLscEnvelope _ u) (fun n ↦ ?_)
  rw [braidesEnergy_def]
  exact weakSeqLscEnvelope_mono (fun v ↦ doubleIntegral_mono (hfn_le n) v) u

/-! ### Continuous quadratic-coercive approximating sequence -/

/-- Explicit continuous, monotone, quadratic-coercive, everywhere-finite approximation to
`braidesIntegrand`:
`coerciveApprox n z = min ((n + 1) z² + 1, min ((n + 1)(z - 1)², (n + 1)(z + 1)²))`. -/
def coerciveApprox (n : ℕ) (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (min (((n : ℝ) + 1) * z ^ 2 + 1)
    (min (((n : ℝ) + 1) * (z - 1) ^ 2) (((n : ℝ) + 1) * (z + 1) ^ 2)))

/-- Definitional unfolding of `coerciveApprox`. -/
theorem coerciveApprox_def (n : ℕ) (z : ℝ) :
    coerciveApprox n z = ENNReal.ofReal (min (((n : ℝ) + 1) * z ^ 2 + 1)
      (min (((n : ℝ) + 1) * (z - 1) ^ 2) (((n : ℝ) + 1) * (z + 1) ^ 2))) := by
  rfl

/-- `coerciveApprox n z` is monotone increasing in `n` for every `z : ℝ`. -/
theorem monotone_coerciveApprox (z : ℝ) : Monotone (fun n ↦ coerciveApprox n z) := by
  intro m n hmn
  have hcast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  refine ENNReal.ofReal_le_ofReal (min_le_min ?_ (min_le_min ?_ ?_))
  · gcongr
  · gcongr
  · gcongr

/-- `coerciveApprox n z` converges pointwise to `braidesIntegrand z` for every `z : ℝ`. -/
theorem tendsto_coerciveApprox (z : ℝ) :
    Tendsto (fun n ↦ coerciveApprox n z) atTop (𝓝 (braidesIntegrand z)) := by
  by_cases hz0 : z = 0
  · subst hz0
    have hconst (n : ℕ) : coerciveApprox n 0 = 1 := by
      rw [coerciveApprox_def]
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      simp
    simp_rw [hconst, braidesIntegrand_zero]
    exact tendsto_const_nhds
  · by_cases hz1 : z = 1
    · subst hz1
      have hconst (n : ℕ) : coerciveApprox n 1 = 0 := by
        rw [coerciveApprox_def]
        have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
        have hmin1 : min (0 : ℝ) (((n : ℝ) + 1) * ((1 : ℝ) + 1) ^ 2) = 0 :=
          min_eq_left (by positivity)
        simp [hmin1]
      simp_rw [hconst, braidesIntegrand_one]
      exact tendsto_const_nhds
    · by_cases hzn1 : z = -1
      · subst hzn1
        have hconst (n : ℕ) : coerciveApprox n (-1) = 0 := by
          rw [coerciveApprox_def]
          have hmin1 : min (((n : ℝ) + 1) * ((-1 : ℝ) - 1) ^ 2) (0 : ℝ) = 0 :=
            min_eq_right (by positivity)
          simp [hmin1]
        simp_rw [hconst, braidesIntegrand_neg_one]
        exact tendsto_const_nhds
      · rw [braidesIntegrand_of_ne hz0 hz1 hzn1]
        let c : ℝ := min (z ^ 2) (min ((z - 1) ^ 2) ((z + 1) ^ 2))
        have hc_pos : 0 < c := lt_min (sq_pos_of_ne_zero hz0)
          (lt_min (sq_pos_of_ne_zero (sub_ne_zero.mpr hz1))
            (sq_pos_of_ne_zero (add_eq_zero_iff_eq_neg.not.mpr hzn1)))
        have hlow (n : ℕ) : ENNReal.ofReal (((n : ℝ) + 1) * c) ≤ coerciveApprox n z := by
          rw [coerciveApprox_def]
          refine ENNReal.ofReal_le_ofReal (le_min ?_ (le_min ?_ ?_))
          · have h1 : c ≤ z ^ 2 := min_le_left _ _
            have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
            nlinarith
          · have h1 : c ≤ (z - 1) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
            have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
            nlinarith
          · have h1 : c ≤ (z + 1) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
            have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
            nlinarith
        refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun K ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ) / c)
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have hn_gt : (K : ℝ) / c < (n : ℝ) + 1 :=
          hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
        have hK_lt : (K : ℝ) < ((n : ℝ) + 1) * c := (div_lt_iff₀ hc_pos).mp hn_gt
        exact (ENNReal.coe_lt_coe.mpr (Real.lt_toNNReal_iff_coe_lt.mpr hK_lt)).trans_le
          (by simpa only [ENNReal.ofReal] using hlow n)

/-- Each `coerciveApprox n` is continuous on `ℝ`. -/
theorem continuous_coerciveApprox (n : ℕ) : Continuous (coerciveApprox n) := by
  have hreal : Continuous (fun z : ℝ ↦ min (((n : ℝ) + 1) * z ^ 2 + 1)
      (min (((n : ℝ) + 1) * (z - 1) ^ 2) (((n : ℝ) + 1) * (z + 1) ^ 2))) :=
    ((continuous_const.mul (continuous_pow 2)).add continuous_const).min
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).min
        (continuous_const.mul ((continuous_id.add continuous_const).pow 2)))
  exact ENNReal.continuous_ofReal.comp hreal

/-- Each `coerciveApprox n` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_coerciveApprox (n : ℕ) : LowerSemicontinuous (coerciveApprox n) :=
  (continuous_coerciveApprox n).lowerSemicontinuous

/-- Every `coerciveApprox n z` is finite (`< ⊤`). -/
theorem coerciveApprox_lt_top (n : ℕ) (z : ℝ) : coerciveApprox n z < ⊤ :=
  ENNReal.ofReal_lt_top

/-- `coerciveApprox 1` (and in fact every `coerciveApprox n`) satisfies the quadratic superlinear
coercivity bound `ENNReal.ofReal ((max (|z| - 1) 0) ^ 2) ≤ coerciveApprox 1 z`. -/
theorem exists_superlinear_coercive_coerciveApprox_one :
    ∃ Φ : ℝ → ℝ, Tendsto (fun t ↦ Φ t / t) atTop atTop ∧
      ∀ z : ℝ, ENNReal.ofReal (Φ |z|) ≤ coerciveApprox 1 z := by
  let Φ : ℝ → ℝ := fun t ↦ (max (t - 1) 0) ^ 2
  refine ⟨Φ, ?_, fun z ↦ ?_⟩
  · have hlin : Tendsto (fun t : ℝ ↦ t - 2) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩) hlin
    have hmax : max (t - 1) 0 = t - 1 := max_eq_left (by linarith)
    dsimp only [Φ]
    rw [hmax, le_div_iff₀ (by linarith : (0 : ℝ) < t)]
    nlinarith
  · rw [coerciveApprox_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle_branch (c : ℝ) (hc : |c| ≤ 1) : Φ |z| ≤ (z - c) ^ 2 := by
      rcases le_or_gt |z| 1 with hz | hz
      · dsimp only [Φ]
        rw [max_eq_right (by linarith)]
        simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using sq_nonneg (z - c)
      · dsimp only [Φ]
        rw [max_eq_left (by linarith)]
        have hsub : |z| - 1 ≤ |z - c| := by
          have h1 : |z| - |c| ≤ |z - c| := abs_sub_abs_le_abs_sub z c
          linarith
        calc (|z| - 1) ^ 2 ≤ |z - c| ^ 2 := by
              nlinarith [show 0 ≤ |z| - 1 by linarith]
          _ = (z - c) ^ 2 := sq_abs _
    have h0 : Φ |z| ≤ (((1 : ℕ) : ℝ) + 1) * z ^ 2 + 1 := by
      have hb := hle_branch 0 (by norm_num)
      rw [sub_zero] at hb
      nlinarith [sq_nonneg z]
    have h1 : Φ |z| ≤ (((1 : ℕ) : ℝ) + 1) * (z - 1) ^ 2 := by
      have hb := hle_branch 1 (by norm_num)
      nlinarith [sq_nonneg (z - 1)]
    have hn1 : Φ |z| ≤ (((1 : ℕ) : ℝ) + 1) * (z + 1) ^ 2 := by
      have hb := hle_branch (-1) (by norm_num)
      rw [sub_neg_eq_add] at hb
      nlinarith [sq_nonneg (z + 1)]
    exact le_min h0 (le_min h1 hn1)

/-- Convergence of the topological weak-$L^1$ lower-semicontinuous envelopes along
`coerciveApprox`. -/
theorem tendsto_weakLscEnvelope_coerciveApprox (u : Lp ℝ 1 unitLebesgue) :
    Tendsto (fun n ↦ weakLscEnvelope (doubleIntegral (coerciveApprox n)) u)
      atTop (𝓝 (weakLscEnvelope braidesEnergy u)) := by
  obtain ⟨Φ, hΦ, hcoerc⟩ := exists_superlinear_coercive_coerciveApprox_one
  exact tendsto_weakLscEnvelope_of_monotone_lsc_coercive monotone_coerciveApprox
    tendsto_coerciveApprox lowerSemicontinuous_coerciveApprox hΦ hcoerc u

/-- Convergence of the sequential weak-$L^1$ lower-semicontinuous envelopes along
`coerciveApprox`. -/
theorem tendsto_weakSeqLscEnvelope_coerciveApprox (u : Lp ℝ 1 unitLebesgue) :
    Tendsto (fun n ↦ weakSeqLscEnvelope (doubleIntegral (coerciveApprox n)) u)
      atTop (𝓝 (weakSeqLscEnvelope braidesEnergy u)) := by
  obtain ⟨Φ, hΦ, hcoerc⟩ := exists_superlinear_coercive_coerciveApprox_one
  exact tendsto_weakSeqLscEnvelope_of_monotone_lsc_coercive monotone_coerciveApprox
    tendsto_coerciveApprox lowerSemicontinuous_coerciveApprox hΦ hcoerc u

/-! ### Eventual non-representability for approximating relaxations -/

/-- Any sequence of functionals `H n : Lp ℝ 1 unitLebesgue → EReal` converging pointwise on
`Lp.const 1 unitLebesgue 0`, `stepIndicatorLp 1 (1 / 2)`, and `stepIndicatorLp 1 (1 / 3)` to
`weakLscEnvelope braidesEnergy` eventually admits no double-integral representation
`u ↦ ∫_{(0,1)×(0,1)} g(u(x) - u(y)) dx dy`, without convexity, measurability, or evenness
hypotheses on `g`. -/
theorem not_eventually_doubleIntegral_eq_of_tendsto
    {H : ℕ → Lp ℝ 1 unitLebesgue → EReal}
    (h0 : Tendsto (fun n ↦ H n (Lp.const 1 unitLebesgue 0))
      atTop (𝓝 (weakLscEnvelope braidesEnergy (Lp.const 1 unitLebesgue 0))))
    (h2 : Tendsto (fun n ↦ H n (stepIndicatorLp 1 (1 / 2)))
      atTop (𝓝 (weakLscEnvelope braidesEnergy (stepIndicatorLp 1 (1 / 2)))))
    (h3 : Tendsto (fun n ↦ H n (stepIndicatorLp 1 (1 / 3)))
      atTop (𝓝 (weakLscEnvelope braidesEnergy (stepIndicatorLp 1 (1 / 3))))) :
    ∀ᶠ n in atTop, ¬ ∃ g : ℝ → ℝ≥0∞, ∀ u : Lp ℝ 1 unitLebesgue, H n u = doubleIntegral g u := by
  rw [weakLscEnvelope_braidesEnergy_lpConst] at h0
  rw [weakLscEnvelope_braidesEnergy_stepIndicatorLp (t := 1 / 2) (by norm_num)] at h2
  rw [weakLscEnvelope_braidesEnergy_stepIndicatorLp (t := 1 / 3) (by norm_num)] at h3
  have hv0 : ((1 / 2 : ℝ) : EReal) ∈ Set.Ioo ((1 / 2 - 1 / 100 : ℝ) : EReal)
      ((1 / 2 + 1 / 100 : ℝ) : EReal) := by
    rw [Set.mem_Ioo, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    norm_num
  have hv2 : ((2 * (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2) + 1 : ℝ) : EReal) ∈
      Set.Ioo ((1 / 2 - 1 / 100 : ℝ) : EReal) ((1 / 2 + 1 / 100 : ℝ) : EReal) := by
    rw [Set.mem_Ioo, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    norm_num
  have hv3 : ((2 * (1 / 3 : ℝ) ^ 2 - 2 * (1 / 3) + 1 : ℝ) : EReal) ∈
      Set.Ioo ((5 / 9 - 1 / 100 : ℝ) : EReal) ((5 / 9 + 1 / 100 : ℝ) : EReal) := by
    rw [Set.mem_Ioo, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    norm_num
  have hev0 := h0.eventually (Ioo_mem_nhds hv0.1 hv0.2)
  have hev2 := h2.eventually (Ioo_mem_nhds hv2.1 hv2.2)
  have hev3 := h3.eventually (Ioo_mem_nhds hv3.1 hv3.2)
  refine (hev0.and (hev2.and hev3)).mono fun n ⟨hn0, hn2, hn3⟩ ⟨g, hg⟩ ↦ ?_
  have hg0_eq := hg (Lp.const 1 unitLebesgue 0)
  have hg2_eq := hg (stepIndicatorLp 1 (1 / 2))
  have hg3_eq := hg (stepIndicatorLp 1 (1 / 3))
  rw [doubleIntegral_lpConst] at hg0_eq
  rw [doubleIntegral_stepIndicatorLp g (t := 1 / 2) (by norm_num)] at hg2_eq
  rw [doubleIntegral_stepIndicatorLp g (t := 1 / 3) (by norm_num)] at hg3_eq
  have hg0_lt_top : g 0 ≠ ⊤ := by
    intro htop
    have hlt := hg0_eq.symm.trans_lt hn0.2
    rw [htop, EReal.coe_ennreal_top] at hlt
    exact (EReal.coe_lt_top _).not_ge hlt.le
  have hfin2 : ENNReal.ofReal ((1 / 2 : ℝ) ^ 2 + (1 - 1 / 2) ^ 2) * g 0 +
      ENNReal.ofReal ((1 / 2 : ℝ) * (1 - 1 / 2)) * g 1 +
      ENNReal.ofReal ((1 / 2 : ℝ) * (1 - 1 / 2)) * g (-1) ≠ ⊤ := by
    intro htop
    have hlt := hg2_eq.symm.trans_lt hn2.2
    rw [htop, EReal.coe_ennreal_top] at hlt
    exact (EReal.coe_lt_top _).not_ge hlt.le
  have hcross_pos : ENNReal.ofReal ((1 / 2 : ℝ) * (1 - 1 / 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hg1_ne_top : g 1 ≠ ⊤ := fun htop ↦
    hfin2 (by rw [htop, ENNReal.mul_top hcross_pos, add_top, top_add])
  have hgn1_ne_top : g (-1) ≠ ⊤ := fun htop ↦
    hfin2 (by rw [htop, ENNReal.mul_top hcross_pos, add_top])
  let x₀ : ℝ := (g 0).toReal
  let x₁ : ℝ := (g 1).toReal
  let xn1 : ℝ := (g (-1)).toReal
  let m : ℝ := (x₁ + xn1) / 2
  have hx₀_range : 1 / 2 - 1 / 100 < x₀ ∧ x₀ < 1 / 2 + 1 / 100 := by
    have h := hn0
    rw [hg0_eq, ← EReal.coe_ennreal_toReal hg0_lt_top, EReal.coe_lt_coe_iff,
      EReal.coe_lt_coe_iff] at h
    exact h
  have hreal2 : (1 / 2 : ℝ) * x₀ + (1 / 2 : ℝ) * m < 1 / 2 + 1 / 100 := by
    have h := hn2.2
    rw [hg2_eq, ← EReal.coe_ennreal_toReal hfin2, EReal.coe_lt_coe_iff] at h
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        hg0_lt_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg1_ne_top⟩)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgn1_ne_top),
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg0_lt_top)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg1_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at h
    have hnorm : ((1 / 2 : ℝ) ^ 2 + (1 - 1 / 2) ^ 2) = 1 / 2 ∧
        (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by constructor <;> norm_num
    dsimp only [x₀, x₁, xn1, m] at h ⊢
    linarith
  have hfin3 : ENNReal.ofReal ((1 / 3 : ℝ) ^ 2 + (1 - 1 / 3) ^ 2) * g 0 +
      ENNReal.ofReal ((1 / 3 : ℝ) * (1 - 1 / 3)) * g 1 +
      ENNReal.ofReal ((1 / 3 : ℝ) * (1 - 1 / 3)) * g (-1) ≠ ⊤ := by
    intro htop
    have hlt := hg3_eq.symm.trans_lt hn3.2
    rw [htop, EReal.coe_ennreal_top] at hlt
    exact (EReal.coe_lt_top _).not_ge hlt.le
  have hreal3 : 5 / 9 - 1 / 100 < (5 / 9 : ℝ) * x₀ + (4 / 9 : ℝ) * m := by
    have h := hn3.1
    rw [hg3_eq, ← EReal.coe_ennreal_toReal hfin3, EReal.coe_lt_coe_iff] at h
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        hg0_lt_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg1_ne_top⟩)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgn1_ne_top),
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg0_lt_top)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg1_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at h
    dsimp only [x₀, x₁, xn1, m] at h ⊢
    linarith
  linarith

/-- Eventual non-representability for the topological weak-$L^1$ envelopes along
`coerciveApprox`. -/
theorem not_eventually_doubleIntegral_eq_coerciveApprox :
    ∀ᶠ n in atTop, ¬ ∃ g : ℝ → ℝ≥0∞, ∀ u : Lp ℝ 1 unitLebesgue,
      weakLscEnvelope (doubleIntegral (coerciveApprox n)) u = doubleIntegral g u :=
  not_eventually_doubleIntegral_eq_of_tendsto
    (tendsto_weakLscEnvelope_coerciveApprox (Lp.const 1 unitLebesgue 0))
    (tendsto_weakLscEnvelope_coerciveApprox (stepIndicatorLp 1 (1 / 2)))
    (tendsto_weakLscEnvelope_coerciveApprox (stepIndicatorLp 1 (1 / 3)))

/-- Eventual non-representability for the sequential weak-$L^1$ envelopes along
`coerciveApprox`. -/
theorem not_eventually_doubleIntegral_eq_weakSeq_coerciveApprox :
    ∀ᶠ n in atTop, ¬ ∃ g : ℝ → ℝ≥0∞, ∀ u : Lp ℝ 1 unitLebesgue,
      weakSeqLscEnvelope (doubleIntegral (coerciveApprox n)) u = doubleIntegral g u := by
  refine not_eventually_doubleIntegral_eq_of_tendsto ?_ ?_ ?_
  · simpa only [weakSeqLscEnvelope_braidesEnergy_eq, ← weakLscEnvelope_braidesEnergy_eq] using
      tendsto_weakSeqLscEnvelope_coerciveApprox (Lp.const 1 unitLebesgue 0)
  · simpa only [weakSeqLscEnvelope_braidesEnergy_eq, ← weakLscEnvelope_braidesEnergy_eq] using
      tendsto_weakSeqLscEnvelope_coerciveApprox (stepIndicatorLp 1 (1 / 2))
  · simpa only [weakSeqLscEnvelope_braidesEnergy_eq, ← weakLscEnvelope_braidesEnergy_eq] using
      tendsto_weakSeqLscEnvelope_coerciveApprox (stepIndicatorLp 1 (1 / 3))


/-- Non-constant two-valued self-recovery witness (`stepIndicatorLp 1 (1 / 2)` with `z = 0`): all
hypotheses of `weakLscEnvelope_braidesEnergy_eq_self_of_ae_mem_pair` hold jointly on a genuine
non-constant `L¹(0, 1)` step function. -/
theorem weakLscEnvelope_braidesEnergy_eq_self_stepIndicator_half :
    weakLscEnvelope braidesEnergy (stepIndicatorLp 1 (1 / 2)) =
      braidesEnergy (stepIndicatorLp 1 (1 / 2)) := by
  refine weakLscEnvelope_braidesEnergy_eq_self_of_ae_mem_pair (z := 0) ?_ ?_ ?_
  · refine (coeFn_stepIndicatorLp 1 (1 / 2)).mono fun x hx ↦ ?_
    rw [hx, stepIndicatorFun_apply]
    split_ifs <;> simp
  · have hpos : 0 < unitLebesgue (Set.Ioo (1 / 2 : ℝ) 1) := by
      rw [unitLebesgue_apply]
      have hsub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioo (1 / 2 : ℝ) 1 ∩ unitIntervalOpen :=
        fun x hx ↦ ⟨hx, mem_unitIntervalOpen_iff.mpr ⟨by linarith [hx.1], hx.2⟩⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      norm_num
    refine hpos.trans_le (measure_mono_ae ?_)
    filter_upwards [coeFn_stepIndicatorLp 1 (1 / 2)] with x hx hxIoo
    rw [hx, stepIndicatorFun_apply, ite_eq_right (fun h ↦ by linarith [hxIoo.1, h.2])]
  · have hpos : 0 < unitLebesgue (Set.Ioc (0 : ℝ) (1 / 2)) := by
      rw [unitLebesgue_Ioc_of_mem_Icc le_rfl (by norm_num), sub_zero, ENNReal.ofReal_pos]
      norm_num
    refine hpos.trans_le (measure_mono_ae ?_)
    filter_upwards [coeFn_stepIndicatorLp 1 (1 / 2)] with x hx hxIoc
    rw [hx, stepIndicatorFun_apply]
    split_ifs with h
    · norm_num
    · exact False.elim (h hxIoc)

end Papers.arxiv_2212_11200
end
end
