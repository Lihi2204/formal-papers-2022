module

/- Source paper attribution (adapted work):
   Adapted from: Mumtaz Hussain, Bixuan Li, and Nikita Shulga, "A Hausdorff dimension analysis
   of sets with the product of consecutive vs single partial quotients in continued fractions",
   arXiv:2208.09091 (v1), https://arxiv.org/abs/2208.09091. Copyright (c) 2022 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import Papers.arxiv_2208_09091.CriticalExponents.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.PSeries
import Papers.arxiv_2208_09091.Preliminaries

/-!
# Convergence, Comparison Identities, Continuity, and Boundary Limits of Critical Exponents

Asymptotic convergence, geometric stage-sum decay, strict interior bounds, fixed-point and
comparison identities, continuity, and boundary limits for the critical dimensional exponents of
`arXiv:2208.09091v1` (Sections 1, 2.3, 3, and 4):

1. **Additive pressure shift, geometric stage-sum decay, and truncation convergence**:
   exact shift law `gaussSubsystemPressure A (gaussGeomPotential s c) =
   gaussSubsystemPressure A (gaussGeomPotential s 0) + c`, geometric decay of `singleStageSum`,
   `prodStageSum`, and `mixedStageSum` above their critical exponents, and convergence of
   truncated critical exponents as $n \to \infty$ and $M \to \infty$ for all $M \ge 1$.
2. **Full-system geometric pressure, strict $(1 / 2, 1)$ bounds, fixed-point and comparison
   identities, continuity, and boundary limits**: convexity and strict decrease of
   $s \mapsto \mathsf{P}(T, -s \log |T'|)$ on $(1 / 2, \infty)$, strict interior bounds
   $1 / 2 < s_B < 1$ and $1 / 2 < s_0(B) < 1$, fixed-point law $s_{B^{s_0(B)}} = s_0(B)$,
   comparison identities for $g_{B_1, B_2}$, continuity on $(1, \infty)$ and $(1, \infty)^2$, and
   boundary limits at $1^+$ and $+\infty$.

## Main declarations

- Geometric decay above critical exponents:
  `exists_lt_one_singleStageSum_le_pow_of_gt`,
  `exists_lt_one_prodStageSum_le_pow_of_gt`,
  `exists_lt_one_mixedStageSum_le_pow_of_gt`.
- Truncation convergence (`\label{cor2.1}`):
  `tendsto_singleTruncStageExp`, `tendsto_singleTruncExp`,
  `tendsto_mixedTruncStageExp`, `tendsto_mixedTruncExp`.
- Interior bounds, fixed-point, and comparison identities:
  `half_lt_singleCritExp_and_lt_one`, `half_lt_prodCritExp_and_lt_one`,
  `singleCritExp_rpow_prodCritExp`, `mixedCritExp_rpow_prodCritExp`,
  `prodCritExp_le_mixedCritExp_of_le`,
  `mixedCritExp_le_singleCritExp_of_le`.
- Continuity and boundary limits (`\label{cor2.1}`):
  `continuousOn_singleCritExp`, `continuousOn_prodCritExp`,
  `continuousOn_mixedCritExp`, `tendsto_singleCritExp_nhdsGT_one`,
  `tendsto_singleCritExp_atTop`, `tendsto_prodCritExp_nhdsGT_one`,
  `tendsto_prodCritExp_atTop`.

## Source correspondence

- `arXiv:2208.09091v1`, `\label{cor2.1}`, Section 3, and Section 4 (lines 1012–1022, 1466, 1519).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_09091

open GenContFract

/-! ### Section 1: Pressure Shift, Geometric Decay, and Truncation Limits -/

section TruncationLimits

private lemma gaussContinuantSum_eq_exp_mul_singleStageSum (A : Set ℕ) (s c : ℝ) (n : ℕ) :
    gaussContinuantSum A s c n =
      ENNReal.ofReal (Real.exp ((n : ℝ) * c)) * singleStageSum A 1 n s := by
  rw [gaussContinuantSum_def, singleStageSum_def, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w ↦ ?_
  rw [one_pow, one_mul, ENNReal.ofReal_mul (Real.exp_pos _).le]

private lemma pnatSet_nonempty : ({k : ℕ | 1 ≤ k}).Nonempty := ⟨1, by simp⟩

private lemma singleStageSum_one_pos {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) (hne : A.Nonempty)
    (n : ℕ) (s : ℝ) : 0 < singleStageSum A 1 n s := by
  obtain ⟨a₀, ha₀⟩ := hne
  let w₀ : {u : Fin n → ℕ // ∀ i, u i ∈ A} := ⟨fun _ ↦ a₀, fun _ ↦ ha₀⟩
  have hq : (0 : ℝ) < cfDenSeq (gaussWordSeq w₀.1) n :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq (fun _ ↦ hA ha₀) j)
  rw [singleStageSum_def]
  have hpos : 0 < ((1 : ℝ) ^ n * (cfDenSeq (gaussWordSeq w₀.1) n : ℝ) ^ 2) ^ (-s) := by
    rw [one_pow, one_mul]; exact Real.rpow_pos_of_pos (sq_pos_of_pos hq) _
  exact (ENNReal.ofReal_pos.mpr hpos).trans_le
    (le_tsum (fun w : {u : Fin n → ℕ // ∀ i, u i ∈ A} ↦
      ENNReal.ofReal (((1 ^ n * (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2) ^ (-s)))) w₀)

/-- Additive constant shift formula for `gaussSubsystemPressure` on `gaussGeomPotential`
(`A ⊆ {k | 1 ≤ k}`, `A.Nonempty`, `0 ≤ s`):
`gaussSubsystemPressure A (gaussGeomPotential s c) =
  gaussSubsystemPressure A (gaussGeomPotential s 0) + (c : EReal)`. -/
theorem gaussSubsystemPressure_gaussGeomPotential_eq_add {A : Set ℕ}
    (hA : A ⊆ {k : ℕ | 1 ≤ k}) (hne : A.Nonempty) {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    gaussSubsystemPressure A (gaussGeomPotential s c) =
      gaussSubsystemPressure A (gaussGeomPotential s 0) + (c : EReal) := by
  have htend_c := tendsto_gaussContinuantSum hA hne hs c
  have htend_0 := tendsto_gaussContinuantSum hA hne hs 0
  have htend_add : Tendsto
      (fun n : ℕ ↦ gaussPressureRatio (gaussContinuantSum A s 0 n) n + (c : EReal))
      atTop (𝓝 (gaussSubsystemPressure A (gaussGeomPotential s 0) + (c : EReal))) :=
    (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot c))
      (Or.inr (EReal.coe_ne_top c))).tendsto.comp (htend_0.prodMk_nhds tendsto_const_nhds)
  refine tendsto_nhds_unique htend_c (htend_add.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0_eq : gaussContinuantSum A s 0 n = singleStageSum A 1 n s := by
    rw [gaussContinuantSum_eq_exp_mul_singleStageSum, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
      one_mul]
  rw [h0_eq, gaussContinuantSum_eq_exp_mul_singleStageSum A s c n]
  have hp : 0 < singleStageSum A 1 n s := singleStageSum_one_pos hA hne n s
  have hexp_pos : 0 < ENNReal.ofReal (Real.exp ((n : ℝ) * c)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  by_cases htop : singleStageSum A 1 n s = ⊤
  · rw [htop, ENNReal.mul_top hexp_pos.ne', gaussPressureRatio_top,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)]
  · have hm_top : ENNReal.ofReal (Real.exp ((n : ℝ) * c)) * singleStageSum A 1 n s ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
    have hm_zero : ENNReal.ofReal (Real.exp ((n : ℝ) * c)) * singleStageSum A 1 n s ≠ 0 :=
      (ENNReal.mul_pos hexp_pos.ne' hp.ne').ne'
    rw [gaussPressureRatio_def, gaussPressureRatio_def]
    simp only [htop, hp.ne', hm_top, hm_zero, ↓reduceIte, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne' (ENNReal.toReal_pos hp.ne' htop).ne', Real.log_exp]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]; ring

/-- Full-system additive shift formula for `gaussPressure (gaussGeomPotential s c)` (`0 ≤ s`). -/
theorem gaussPressure_gaussGeomPotential_eq_add {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    gaussPressure (gaussGeomPotential s c) =
      gaussPressure (gaussGeomPotential s 0) + (c : EReal) := by
  rw [gaussPressure_def, gaussPressure_def]
  exact gaussSubsystemPressure_gaussGeomPotential_eq_add Subset.rfl pnatSet_nonempty hs c

private lemma singleStageSum_mul_le_pow {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) {B : ℝ}
    (hB : 0 < B) (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    singleStageSum A B (k * m) s ≤ (singleStageSum A B m s) ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (singleStageSum_add_le hA hB (j * m) m hs).trans (mul_le_mul_left ih _)

private lemma pow_le_singleStageSum_mul {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) {B : ℝ}
    (hB : 0 < B) (m : ℕ) {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (hk : 1 ≤ k) :
    (ENNReal.ofReal ((4 : ℝ) ^ (-s)) * singleStageSum A B m s) ^ k ≤
      singleStageSum A B (k * m) s := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction j with
  | zero =>
    simp only [Nat.zero_add, pow_one, one_mul]
    have hle1 : ENNReal.ofReal ((4 : ℝ) ^ (-s)) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
    exact (mul_le_mul_left hle1 _).trans_eq (one_mul _)
  | succ j ih =>
    have hih := ih (by omega)
    rw [show (j + 1 + 1) * m = (j + 1) * m + m by ring, pow_succ]
    calc (ENNReal.ofReal ((4 : ℝ) ^ (-s)) * singleStageSum A B m s) ^ (j + 1) *
            (ENNReal.ofReal ((4 : ℝ) ^ (-s)) * singleStageSum A B m s)
        = ENNReal.ofReal ((4 : ℝ) ^ (-s)) *
            (ENNReal.ofReal ((4 : ℝ) ^ (-s)) * singleStageSum A B m s) ^ (j + 1) *
            singleStageSum A B m s := by ring
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (-s)) * singleStageSum A B ((j + 1) * m) s *
            singleStageSum A B m s :=
          mul_le_mul_left (mul_le_mul_right hih _) _
      _ ≤ singleStageSum A B ((j + 1) * m + m) s :=
          le_singleStageSum_add hA hB ((j + 1) * m) m hs

private lemma gaussSubsystemPressure_le_of_singleStageSum_one_ne_top {A : Set ℕ}
    (hA : A ⊆ {k : ℕ | 1 ≤ k}) (hne : A.Nonempty) {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s)
    (hfin : singleStageSum A 1 m s ≠ ⊤) :
    gaussSubsystemPressure A (gaussGeomPotential s 0) ≤
      ((Real.log (singleStageSum A 1 m s).toReal / (m : ℝ) : ℝ) : EReal) := by
  have htend0 : Tendsto (fun n : ℕ ↦ gaussPressureRatio (singleStageSum A 1 n s) n)
      atTop (𝓝 (gaussSubsystemPressure A (gaussGeomPotential s 0))) := by
    have h := tendsto_singleStageSum_gaussSubsystemPressure hA hne zero_lt_one hs
    simpa [singlePotential_eq_gaussGeomPotential] using h
  have hsub := htend0.comp (tendsto_atTop_atTop_of_monotone
    (fun _ _ hij ↦ Nat.mul_le_mul_right m hij) fun b ↦ ⟨b, Nat.le_mul_of_pos_right b hm⟩)
  refine le_of_tendsto hsub ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  dsimp only [Function.comp_apply]
  have hle := singleStageSum_mul_le_pow hA zero_lt_one m hs k
  have hp_km := singleStageSum_one_pos hA hne (k * m) s
  have hp_m := singleStageSum_one_pos hA hne m s
  have htop_km : singleStageSum A 1 (k * m) s ≠ ⊤ :=
    (hle.trans_lt (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr hfin))).ne
  rw [gaussPressureRatio_def]
  simp only [htop_km, hp_km.ne', ↓reduceIte, EReal.coe_le_coe_iff]
  have htr := ENNReal.toReal_mono (ENNReal.pow_ne_top hfin) hle
  rw [ENNReal.toReal_pow] at htr
  have hlog := Real.log_le_log (ENNReal.toReal_pos hp_km.ne' htop_km) htr
  rw [Real.log_pow] at hlog
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hk_pos hm_pos) hm_pos]; nlinarith

private lemma le_gaussSubsystemPressure_of_singleStageSum_one {A : Set ℕ}
    (hA : A ⊆ {k : ℕ | 1 ≤ k}) (hne : A.Nonempty) {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s) :
    (if singleStageSum A 1 m s = ⊤ then (⊤ : EReal)
      else (((Real.log (singleStageSum A 1 m s).toReal - s * Real.log 4) / (m : ℝ) : ℝ) : EReal)) ≤
      gaussSubsystemPressure A (gaussGeomPotential s 0) := by
  have htend0 : Tendsto (fun n : ℕ ↦ gaussPressureRatio (singleStageSum A 1 n s) n)
      atTop (𝓝 (gaussSubsystemPressure A (gaussGeomPotential s 0))) := by
    have h := tendsto_singleStageSum_gaussSubsystemPressure hA hne zero_lt_one hs
    simpa [singlePotential_eq_gaussGeomPotential] using h
  have hsub := htend0.comp (tendsto_atTop_atTop_of_monotone
    (fun _ _ hij ↦ Nat.mul_le_mul_right m hij) fun b ↦ ⟨b, Nat.le_mul_of_pos_right b hm⟩)
  refine ge_of_tendsto hsub ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  dsimp only [Function.comp_apply]
  have hge := pow_le_singleStageSum_mul hA zero_lt_one m hs hk
  have hc_pos : 0 < ENNReal.ofReal ((4 : ℝ) ^ (-s)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  by_cases htop_m : singleStageSum A 1 m s = ⊤
  · simp only [htop_m, ↓reduceIte]
    rw [htop_m, ENNReal.mul_top hc_pos.ne', ENNReal.top_pow (by omega : k ≠ 0), top_le_iff] at hge
    rw [hge, gaussPressureRatio_top]
  · simp only [htop_m, ↓reduceIte]
    by_cases htop_km : singleStageSum A 1 (k * m) s = ⊤
    · rw [htop_km, gaussPressureRatio_top]; exact le_top
    · have hp_km := singleStageSum_one_pos hA hne (k * m) s
      have hp_m := ENNReal.toReal_pos (singleStageSum_one_pos hA hne m s).ne' htop_m
      rw [gaussPressureRatio_def]
      simp only [htop_km, hp_km.ne', ↓reduceIte, EReal.coe_le_coe_iff]
      have htr := ENNReal.toReal_mono htop_km hge
      rw [ENNReal.toReal_pow, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _)] at htr
      have hc_real : 0 < (4 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by norm_num) _
      have hlog := Real.log_le_log (pow_pos (mul_pos hc_real hp_m) k) htr
      rw [Real.log_pow, Real.log_mul hc_real.ne' hp_m.ne',
        Real.log_rpow (by norm_num : (0 : ℝ) < 4)] at hlog
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      rw [Nat.cast_mul, div_le_div_iff₀ hm_pos (mul_pos hk_pos hm_pos)]; nlinarith

private lemma gaussSubsystemPressure_gaussGeomPotential_ne_bot {A : Set ℕ}
    (hA : A ⊆ {k : ℕ | 1 ≤ k}) (hne : A.Nonempty) {s : ℝ} (hs : 0 ≤ s) :
    gaussSubsystemPressure A (gaussGeomPotential s 0) ≠ ⊥ := by
  intro hbot
  have hle := le_gaussSubsystemPressure_of_singleStageSum_one hA hne le_rfl hs
  rw [hbot, le_bot_iff] at hle
  split_ifs at hle with htop
  · exact top_ne_bot hle
  · exact EReal.coe_ne_bot _ hle

private lemma gaussSubsystemPressure_gaussGeomPotential_anti_s {A : Set ℕ}
    (hA : A ⊆ {k : ℕ | 1 ≤ k}) (hne : A.Nonempty) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    gaussSubsystemPressure A (gaussGeomPotential s₂ 0) ≤
      gaussSubsystemPressure A (gaussGeomPotential s₁ 0) := by
  have ht1 : Tendsto (fun n : ℕ ↦ gaussPressureRatio (singleStageSum A 1 n s₁) n)
      atTop (𝓝 (gaussSubsystemPressure A (gaussGeomPotential s₁ 0))) := by
    simpa [singlePotential_eq_gaussGeomPotential] using
      tendsto_singleStageSum_gaussSubsystemPressure hA hne zero_lt_one hs₁
  have ht2 : Tendsto (fun n : ℕ ↦ gaussPressureRatio (singleStageSum A 1 n s₂) n)
      atTop (𝓝 (gaussSubsystemPressure A (gaussGeomPotential s₂ 0))) := by
    simpa [singlePotential_eq_gaussGeomPotential] using
      tendsto_singleStageSum_gaussSubsystemPressure hA hne zero_lt_one (hs₁.trans hs)
  refine le_of_tendsto_of_tendsto ht2 ht1 (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  have hle := singleStageSum_anti_s hA le_rfl n hs
  have hp2 := singleStageSum_one_pos hA hne n s₂
  have hp1 := singleStageSum_one_pos hA hne n s₁
  rw [gaussPressureRatio_def, gaussPressureRatio_def]
  by_cases h1top : singleStageSum A 1 n s₁ = ⊤
  · simp [h1top]
  · have h2top : singleStageSum A 1 n s₂ ≠ ⊤ := (hle.trans_lt (lt_top_iff_ne_top.mpr h1top)).ne
    simp only [h1top, h2top, hp1.ne', hp2.ne', ↓reduceIte, EReal.coe_le_coe_iff]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (ENNReal.toReal_pos hp2.ne' h2top) (ENNReal.toReal_mono h1top hle))
      (Nat.cast_nonneg n)

private lemma gaussSubsystemPressure_lt_zero_of_le_zero_of_lt {A : Set ℕ}
    (hA : A ⊆ {k : ℕ | 1 ≤ k}) (hne : A.Nonempty) {s₁ s₂ c₁ c₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hc : c₂ < c₁)
    (hle0 : gaussSubsystemPressure A (gaussGeomPotential s₁ c₁) ≤ 0) :
    gaussSubsystemPressure A (gaussGeomPotential s₂ c₂) < 0 := by
  rw [gaussSubsystemPressure_gaussGeomPotential_eq_add hA hne hs₁ c₁] at hle0
  rw [gaussSubsystemPressure_gaussGeomPotential_eq_add hA hne (hs₁.trans hs) c₂]
  have hne_bot1 := gaussSubsystemPressure_gaussGeomPotential_anti_s hA hne hs₁ hs
  have hbot2 := gaussSubsystemPressure_gaussGeomPotential_ne_bot hA hne (hs₁.trans hs)
  have htop1 : gaussSubsystemPressure A (gaussGeomPotential s₁ 0) ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot c₁), top_le_iff] at hle0
    exact EReal.zero_ne_top hle0
  have htop2 : gaussSubsystemPressure A (gaussGeomPotential s₂ 0) ≠ ⊤ :=
    (hne_bot1.trans_lt (lt_top_iff_ne_top.mpr htop1)).ne
  lift gaussSubsystemPressure A (gaussGeomPotential s₁ 0) to ℝ using
    ⟨htop1, gaussSubsystemPressure_gaussGeomPotential_ne_bot hA hne hs₁⟩ with p₁
  lift gaussSubsystemPressure A (gaussGeomPotential s₂ 0) to ℝ using ⟨htop2, hbot2⟩ with p₂
  rw [← EReal.coe_add, EReal.coe_nonpos] at hle0
  rw [EReal.coe_le_coe_iff] at hne_bot1
  rw [← EReal.coe_add, EReal.coe_neg']
  linarith

private lemma exists_lt_one_continuantSum_le_pow_of_pressure_lt_zero {A : Set ℕ}
    (hA : A ⊆ {k : ℕ | 1 ≤ k}) (hne : A.Nonempty) {s c : ℝ} (hs : 0 ≤ s)
    (hlt : gaussSubsystemPressure A (gaussGeomPotential s c) < 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop,
      gaussContinuantSum A s c n ≤ ENNReal.ofReal r ^ n := by
  have hbot := gaussSubsystemPressure_gaussGeomPotential_ne_bot hA hne hs
  rw [gaussSubsystemPressure_gaussGeomPotential_eq_add hA hne hs c] at hlt
  have htop : gaussSubsystemPressure A (gaussGeomPotential s 0) ≠ ⊤ := by
    intro ht; rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)] at hlt
    exact not_top_lt hlt
  lift gaussSubsystemPressure A (gaussGeomPotential s 0) to ℝ using ⟨htop, hbot⟩ with p₀ hp₀
  have hp_lt : p₀ + c < 0 := by rwa [← EReal.coe_add, EReal.coe_neg'] at hlt
  let γ : ℝ := (p₀ + c) / 2
  have hγ_neg : γ < 0 := by dsimp [γ]; linarith
  have hlt_γ : gaussSubsystemPressure A (gaussGeomPotential s c) < (γ : EReal) := by
    rw [gaussSubsystemPressure_gaussGeomPotential_eq_add hA hne hs c, ← hp₀, ← EReal.coe_add,
      EReal.coe_lt_coe_iff]
    dsimp [γ]; linarith
  refine ⟨Real.exp γ, Real.exp_pos γ, Real.exp_lt_one_iff.mpr hγ_neg, ?_⟩
  have htend := tendsto_gaussContinuantSum hA hne hs c
  filter_upwards [htend.eventually (gt_mem_nhds hlt_γ), eventually_ge_atTop 1] with n hn hn1
  have hp_Q : 0 < gaussContinuantSum A s c n := by
    rw [gaussContinuantSum_eq_exp_mul_singleStageSum]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      (singleStageSum_one_pos hA hne n s).ne'
  have htop_Q : gaussContinuantSum A s c n ≠ ⊤ := by
    intro ht; rw [ht, gaussPressureRatio_top] at hn; exact not_top_lt hn
  rw [gaussPressureRatio_def] at hn
  simp only [htop_Q, hp_Q.ne', ↓reduceIte, EReal.coe_lt_coe_iff] at hn
  have hlog : Real.log (gaussContinuantSum A s c n).toReal < (n : ℝ) * γ := by
    have := (div_lt_iff₀ (Nat.cast_pos.mpr hn1)).mp hn; linarith
  have hexp : (gaussContinuantSum A s c n).toReal ≤ (Real.exp γ) ^ n := by
    rw [← Real.exp_log (ENNReal.toReal_pos hp_Q.ne' htop_Q), ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr hlog.le
  rw [← ENNReal.ofReal_pow (Real.exp_pos γ).le, ← ENNReal.ofReal_toReal htop_Q]
  exact ENNReal.ofReal_le_ofReal hexp

/-- Strict negativity `gaussPressure (singlePotential B s) < 0` whenever `1 < B` and
`singleCritExp B < s`. -/
theorem gaussPressure_singlePotential_lt_zero_of_gt {B s : ℝ} (hB : 1 < B)
    (hs : singleCritExp B < s) : gaussPressure (singlePotential B s) < 0 := by
  rw [singleCritExp_def] at hs
  obtain ⟨s₁, ⟨hs₁0, hs₁P⟩, hs₁s⟩ := exists_lt_of_csInf_lt (nonempty_singleCritExpSet hB) hs
  rw [gaussPressure_def, singlePotential_eq_gaussGeomPotential] at hs₁P ⊢
  exact gaussSubsystemPressure_lt_zero_of_le_zero_of_lt Subset.rfl pnatSet_nonempty hs₁0 hs₁s.le
    (by nlinarith [Real.log_pos hB]) hs₁P

/-- Strict negativity `gaussPressure (prodPotential B s) < 0` whenever `1 < B` and
`prodCritExp B < s`. -/
theorem gaussPressure_prodPotential_lt_zero_of_gt {B s : ℝ} (hB : 1 < B)
    (hs : prodCritExp B < s) : gaussPressure (prodPotential B s) < 0 := by
  rw [prodCritExp_def] at hs
  obtain ⟨s₁, ⟨hs₁0, hs₁P⟩, hs₁s⟩ := exists_lt_of_csInf_lt (nonempty_prodCritExpSet hB) hs
  rw [gaussPressure_def, prodPotential_eq_gaussGeomPotential] at hs₁P ⊢
  have hsq : s₁ ^ 2 < s ^ 2 := by nlinarith
  exact gaussSubsystemPressure_lt_zero_of_le_zero_of_lt Subset.rfl pnatSet_nonempty hs₁0 hs₁s.le
    (by nlinarith [Real.log_pos hB]) hs₁P

/-- Strict negativity `gaussPressure (mixedPotential B₁ B₂ s) < 0` whenever `1 < B₁`,
`0 < B₂`, `1 < B₁ * B₂` (in particular whenever `1 < B₁` and `1 < B₂`), and
`mixedCritExp B₁ B₂ < s`. -/
theorem gaussPressure_mixedPotential_lt_zero_of_gt {B₁ B₂ s : ℝ} (hB₁ : 1 < B₁)
    (hB₂ : 0 < B₂) (hB₁₂ : 1 < B₁ * B₂) (hs : mixedCritExp B₁ B₂ < s) :
    gaussPressure (mixedPotential B₁ B₂ s) < 0 := by
  rw [mixedCritExp_def] at hs
  obtain ⟨s₁, ⟨hs₁0, hs₁P⟩, hs₁s⟩ := exists_lt_of_csInf_lt (nonempty_mixedCritExpSet hB₁ B₂) hs
  rw [gaussPressure_def, mixedPotential_eq_gaussGeomPotential] at hs₁P ⊢
  have hlog : 0 < Real.log B₁ + Real.log B₂ := by
    rw [← Real.log_mul (zero_lt_one.trans hB₁).ne' hB₂.ne']; exact Real.log_pos hB₁₂
  exact gaussSubsystemPressure_lt_zero_of_le_zero_of_lt Subset.rfl pnatSet_nonempty hs₁0 hs₁s.le
    (by nlinarith) hs₁P

/-- Geometric stage-sum decay for `singleStageSum` above `singleCritExp B` (`1 < B`). -/
theorem exists_lt_one_singleStageSum_le_pow_of_gt {B s : ℝ} (hB : 1 < B)
    (hs : singleCritExp B < s) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop,
      singleStageSum {k : ℕ | 1 ≤ k} B n s ≤ ENNReal.ofReal r ^ n := by
  have hs0 : 0 ≤ s := (singleCritExp_nonneg B).trans hs.le
  have hP := gaussPressure_singlePotential_lt_zero_of_gt hB hs
  rw [gaussPressure_def, singlePotential_eq_gaussGeomPotential] at hP
  obtain ⟨r, hr0, hr1, hev⟩ :=
    exists_lt_one_continuantSum_le_pow_of_pressure_lt_zero Subset.rfl pnatSet_nonempty hs0 hP
  refine ⟨r, hr0, hr1, hev.mono fun n hn ↦ ?_⟩
  rwa [singleStageSum_eq_gaussContinuantSum _ (zero_lt_one.trans hB)]

/-- Geometric stage-sum decay for `prodStageSum` above `prodCritExp B` (`1 < B`). -/
theorem exists_lt_one_prodStageSum_le_pow_of_gt {B s : ℝ} (hB : 1 < B)
    (hs : prodCritExp B < s) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop,
      prodStageSum {k : ℕ | 1 ≤ k} B n s ≤ ENNReal.ofReal r ^ n := by
  have hs0 : 0 ≤ s := (prodCritExp_nonneg B).trans hs.le
  have hP := gaussPressure_prodPotential_lt_zero_of_gt hB hs
  rw [gaussPressure_def, prodPotential_eq_gaussGeomPotential] at hP
  obtain ⟨r, hr0, hr1, hev⟩ :=
    exists_lt_one_continuantSum_le_pow_of_pressure_lt_zero Subset.rfl pnatSet_nonempty hs0 hP
  refine ⟨r, hr0, hr1, hev.mono fun n hn ↦ ?_⟩
  rwa [prodStageSum_eq_gaussContinuantSum _ (zero_lt_one.trans hB)]

/-- Geometric stage-sum decay for `mixedStageSum` above `mixedCritExp B₁ B₂` (`1 < B₁`, `0 < B₂`,
`1 < B₁ * B₂` — in particular whenever `1 < B₁` and `1 < B₂`). -/
theorem exists_lt_one_mixedStageSum_le_pow_of_gt {B₁ B₂ s : ℝ} (hB₁ : 1 < B₁) (hB₂ : 0 < B₂)
    (hB₁₂ : 1 < B₁ * B₂) (hs : mixedCritExp B₁ B₂ < s) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop,
      mixedStageSum {k : ℕ | 1 ≤ k} B₁ B₂ n s ≤ ENNReal.ofReal r ^ n := by
  have hs0 : 0 ≤ s := (mixedCritExp_nonneg B₁ B₂).trans hs.le
  have hP := gaussPressure_mixedPotential_lt_zero_of_gt hB₁ hB₂ hB₁₂ hs
  rw [gaussPressure_def, mixedPotential_eq_gaussGeomPotential] at hP
  obtain ⟨r, hr0, hr1, hev⟩ :=
    exists_lt_one_continuantSum_le_pow_of_pressure_lt_zero Subset.rfl pnatSet_nonempty hs0 hP
  refine ⟨r, hr0, hr1, hev.mono fun n hn ↦ ?_⟩
  rwa [mixedStageSum_eq_gaussContinuantSum _ (zero_lt_one.trans hB₁) hB₂]

/-- Convergence of stage critical exponents `singleStageExp A n B → singleSubExp A B` as
`n → ∞` for any nonempty `A ⊆ {k | 1 ≤ k}` and `1 < B`. -/
theorem tendsto_singleStageExp {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) (hne : A.Nonempty)
    {B : ℝ} (hB : 1 < B) :
    Tendsto (fun n : ℕ ↦ singleStageExp A n B) atTop (𝓝 (singleSubExp A B)) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  rw [tendsto_order]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rcases lt_or_ge r 0 with hr0 | hr0
    · exact Eventually.of_forall fun n ↦ hr0.trans_le (singleStageExp_nonneg A n B)
    · let r' := (r + singleSubExp A B) / 2
      have hr'0 : 0 ≤ r' := by dsimp [r']; linarith
      have hr'_lt : r' < singleSubExp A B := by dsimp [r']; linarith
      have hP_pos : 0 < gaussSubsystemPressure A (singlePotential B r') := by
        by_contra hle
        exact not_le_of_gt hr'_lt
          (csInf_le (bddBelow_singleSubExpSet A B) ⟨hr'0, not_lt.mp hle⟩)
      have htend := tendsto_singleStageSum_gaussSubsystemPressure hA hne hB0 hr'0
      filter_upwards [htend.eventually (lt_mem_nhds hP_pos), eventually_ge_atTop 1] with n hn hn1
      have hgt1 : 1 < singleStageSum A B n r' := by
        by_contra hle1
        have hp : 0 < singleStageSum A B n r' := by
          rw [singleStageSum_eq_mul_one A hB0]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hB0 _)).ne'
            (singleStageSum_one_pos hA hne n r').ne'
        have htop : singleStageSum A B n r' ≠ ⊤ :=
          ((not_lt.mp hle1).trans_lt ENNReal.one_lt_top).ne
        rw [gaussPressureRatio_def] at hn
        simp only [htop, hp.ne', ↓reduceIte, EReal.coe_pos] at hn
        have htr : (singleStageSum A B n r').toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top (not_lt.mp hle1)
        have hlog := Real.log_nonpos (ENNReal.toReal_pos hp.ne' htop).le htr
        linarith [(div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn1)).mp hn]
      have hr'_le : r' ≤ singleStageExp A n B := by
        rw [singleStageExp_def]
        refine le_csInf (nonempty_singleStageExpSet hA n hB) fun s hs ↦ ?_
        by_contra hlt
        exact not_lt_of_ge ((singleStageSum_anti_s hA hB.le n (not_le.mp hlt).le).trans hs.2) hgt1
      exact (by dsimp [r']; linarith : r < r').trans_le hr'_le
  · let r' := (singleSubExp A B + r) / 2
    have hlt_s : singleSubExp A B < r' := by dsimp [r']; linarith
    rw [singleSubExp_def] at hlt_s
    obtain ⟨s₁, ⟨hs₁0, hs₁P⟩, hs₁r'⟩ :=
      exists_lt_of_csInf_lt (nonempty_singleSubExpSet hA hB) hlt_s
    rw [singlePotential_eq_gaussGeomPotential] at hs₁P
    have hP_neg : gaussSubsystemPressure A (singlePotential B r') < 0 := by
      rw [singlePotential_eq_gaussGeomPotential]
      exact gaussSubsystemPressure_lt_zero_of_le_zero_of_lt hA hne hs₁0 hs₁r'.le
        (by nlinarith [Real.log_pos hB]) hs₁P
    have hr'0 : 0 ≤ r' := hs₁0.trans hs₁r'.le
    rw [singlePotential_eq_gaussGeomPotential] at hP_neg
    obtain ⟨q, _, hq1, hev⟩ :=
      exists_lt_one_continuantSum_le_pow_of_pressure_lt_zero hA hne hr'0 hP_neg
    filter_upwards [hev] with n hn
    rw [← singleStageSum_eq_gaussContinuantSum A hB0] at hn
    have hle1 : singleStageSum A B n r' ≤ 1 :=
      hn.trans (pow_le_one' (ENNReal.ofReal_le_one.mpr hq1.le) n)
    have hle_r' : singleStageExp A n B ≤ r' :=
      csInf_le (bddBelow_singleStageExpSet A n B) ⟨hr'0, hle1⟩
    exact hle_r'.trans_lt (by dsimp [r']; linarith)

/-- Stage-to-subsystem convergence for truncated single-quotient critical exponents: for all
`1 ≤ M` and `1 < B`, `singleTruncStageExp n M B → singleTruncExp M B` as `n → ∞`. -/
theorem tendsto_singleTruncStageExp {M : ℕ} (hM : 1 ≤ M) {B : ℝ} (hB : 1 < B) :
    Tendsto (fun n : ℕ ↦ singleTruncStageExp n M B) atTop (𝓝 (singleTruncExp M B)) := by
  simp_rw [singleTruncStageExp_def, singleTruncExp_def]
  exact tendsto_singleStageExp (fun _ hk ↦ (Set.mem_Icc.mp hk).1) ⟨1, le_rfl, hM⟩ hB

/-- Convergence of mixed stage critical exponents
`mixedStageExp A n B₁ B₂ → mixedSubExp A B₁ B₂` as `n → ∞` for any nonempty
`A ⊆ {k | 1 ≤ k}`, `1 < B₁`, `0 < B₂`, and `1 < B₁ * B₂` (in particular whenever `1 < B₁` and
`1 < B₂`). -/
theorem tendsto_mixedStageExp {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) (hne : A.Nonempty)
    {B₁ B₂ : ℝ} (hB₁ : 1 < B₁) (hB₂ : 0 < B₂) (hB₁₂ : 1 < B₁ * B₂) :
    Tendsto (fun n : ℕ ↦ mixedStageExp A n B₁ B₂) atTop (𝓝 (mixedSubExp A B₁ B₂)) := by
  have hB₁0 : 0 < B₁ := zero_lt_one.trans hB₁
  rw [tendsto_order]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rcases lt_or_ge r 0 with hr0 | hr0
    · exact Eventually.of_forall fun n ↦ hr0.trans_le (mixedStageExp_nonneg A n B₁ B₂)
    · let r' := (r + mixedSubExp A B₁ B₂) / 2
      have hr'0 : 0 ≤ r' := by dsimp [r']; linarith
      have hr'_lt : r' < mixedSubExp A B₁ B₂ := by dsimp [r']; linarith
      have hP_pos : 0 < gaussSubsystemPressure A (mixedPotential B₁ B₂ r') := by
        by_contra hle
        exact not_le_of_gt hr'_lt
          (csInf_le (bddBelow_mixedSubExpSet A B₁ B₂) ⟨hr'0, not_lt.mp hle⟩)
      have htend := tendsto_mixedStageSum_gaussSubsystemPressure hA hne hB₁0 hB₂ hr'0
      filter_upwards [htend.eventually (lt_mem_nhds hP_pos), eventually_ge_atTop 1] with n hn hn1
      have hgt1 : 1 < mixedStageSum A B₁ B₂ n r' := by
        by_contra hle1
        have hp : 0 < mixedStageSum A B₁ B₂ n r' := by
          rw [mixedStageSum_eq_mul_one A hB₁0 hB₂]
          exact ENNReal.mul_pos
            (ENNReal.ofReal_pos.mpr
              (mul_pos (Real.rpow_pos_of_pos hB₁0 _) (Real.rpow_pos_of_pos hB₂ _))).ne'
            (singleStageSum_one_pos hA hne n r').ne'
        have htop : mixedStageSum A B₁ B₂ n r' ≠ ⊤ :=
          ((not_lt.mp hle1).trans_lt ENNReal.one_lt_top).ne
        rw [gaussPressureRatio_def] at hn
        simp only [htop, hp.ne', ↓reduceIte, EReal.coe_pos] at hn
        have htr : (mixedStageSum A B₁ B₂ n r').toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top (not_lt.mp hle1)
        have hlog := Real.log_nonpos (ENNReal.toReal_pos hp.ne' htop).le htr
        linarith [(div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn1)).mp hn]
      have hr'_le : r' ≤ mixedStageExp A n B₁ B₂ := by
        rw [mixedStageExp_def]
        refine le_csInf (nonempty_mixedStageExpSet hA n hB₁0 hB₂ hB₁₂) fun s hs ↦ ?_
        by_contra hlt
        exact not_lt_of_ge
          ((mixedStageSum_anti_s hA hB₁0 hB₂ hB₁₂.le n (not_le.mp hlt).le).trans hs.2) hgt1
      exact (by dsimp [r']; linarith : r < r').trans_le hr'_le
  · let r' := (mixedSubExp A B₁ B₂ + r) / 2
    have hlt_s : mixedSubExp A B₁ B₂ < r' := by dsimp [r']; linarith
    rw [mixedSubExp_def] at hlt_s
    obtain ⟨s₁, ⟨hs₁0, hs₁P⟩, hs₁r'⟩ :=
      exists_lt_of_csInf_lt (nonempty_mixedSubExpSet hA hB₁ B₂) hlt_s
    rw [mixedPotential_eq_gaussGeomPotential] at hs₁P
    have hlog : 0 < Real.log B₁ + Real.log B₂ := by
      rw [← Real.log_mul hB₁0.ne' hB₂.ne']; exact Real.log_pos hB₁₂
    have hP_neg : gaussSubsystemPressure A (mixedPotential B₁ B₂ r') < 0 := by
      rw [mixedPotential_eq_gaussGeomPotential]
      exact gaussSubsystemPressure_lt_zero_of_le_zero_of_lt hA hne hs₁0 hs₁r'.le
        (by nlinarith) hs₁P
    have hr'0 : 0 ≤ r' := hs₁0.trans hs₁r'.le
    rw [mixedPotential_eq_gaussGeomPotential] at hP_neg
    obtain ⟨q, _, hq1, hev⟩ :=
      exists_lt_one_continuantSum_le_pow_of_pressure_lt_zero hA hne hr'0 hP_neg
    filter_upwards [hev] with n hn
    rw [← mixedStageSum_eq_gaussContinuantSum A hB₁0 hB₂] at hn
    have hle1 : mixedStageSum A B₁ B₂ n r' ≤ 1 :=
      hn.trans (pow_le_one' (ENNReal.ofReal_le_one.mpr hq1.le) n)
    have hle_r' : mixedStageExp A n B₁ B₂ ≤ r' :=
      csInf_le (bddBelow_mixedStageExpSet A n B₁ B₂) ⟨hr'0, hle1⟩
    exact hle_r'.trans_lt (by dsimp [r']; linarith)

/-- Stage-to-subsystem convergence for truncated mixed critical exponents: for all `1 ≤ M`,
`1 < B₁`, and `1 < B₂`, `mixedTruncStageExp n M B₁ B₂ → mixedTruncExp M B₁ B₂` as `n → ∞`. -/
theorem tendsto_mixedTruncStageExp {M : ℕ} (hM : 1 ≤ M) {B₁ B₂ : ℝ} (hB₁ : 1 < B₁)
    (hB₂ : 1 < B₂) :
    Tendsto (fun n : ℕ ↦ mixedTruncStageExp n M B₁ B₂) atTop (𝓝 (mixedTruncExp M B₁ B₂)) := by
  simp_rw [mixedTruncStageExp_def, mixedTruncExp_def]
  exact tendsto_mixedStageExp (fun _ hk ↦ (Set.mem_Icc.mp hk).1) ⟨1, le_rfl, hM⟩ hB₁
    (zero_lt_one.trans hB₂) (one_lt_mul_of_lt_of_le hB₁ hB₂.le)

/-- Finite-alphabet exhaustion limit for single-quotient critical exponents: for `1 < B`,
`singleTruncExp M B → singleCritExp B` as `M → ∞`. -/
theorem tendsto_singleTruncExp {B : ℝ} (hB : 1 < B) :
    Tendsto (fun M : ℕ ↦ singleTruncExp M B) atTop (𝓝 (singleCritExp B)) := by
  have hle_crit : ∀ M : ℕ, singleTruncExp M B ≤ singleCritExp B := fun M ↦ by
    rw [singleTruncExp_def, singleSubExp_def, singleCritExp_def]
    refine le_csInf (nonempty_singleCritExpSet hB) ?_
    rintro s ⟨hs0, hsP⟩
    refine csInf_le (bddBelow_singleSubExpSet _ B) ⟨hs0, ?_⟩
    rw [gaussPressure_def] at hsP
    exact (gaussSubsystemPressure_mono (fun _ hk ↦ (Set.mem_Icc.mp hk).1) _).trans hsP
  rw [tendsto_order]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ Eventually.of_forall fun M ↦ (hle_crit M).trans_lt hr⟩
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact Eventually.of_forall fun M ↦ hr0.trans_le (singleTruncExp_nonneg M B)
  · let r' := (r + singleCritExp B) / 2
    have hr'0 : 0 ≤ r' := by dsimp [r']; linarith
    have hr'_lt : r' < singleCritExp B := by dsimp [r']; linarith
    have hP_pos : 0 < gaussPressure (singlePotential B r') := by
      by_contra hle
      exact not_le_of_gt hr'_lt
        (csInf_le (bddBelow_singleCritExpSet B) ⟨hr'0, not_lt.mp hle⟩)
    rw [gaussPressure_eq_iSup_Icc (gaussCylinderVar_singlePotential_one_lt_top B r')
      (tendsto_gaussCylinderVar_singlePotential B r'), lt_iSup_iff] at hP_pos
    obtain ⟨M₀, hM₀_raw⟩ := hP_pos
    rw [lt_iSup_iff] at hM₀_raw
    obtain ⟨hM₀1, hPM₀⟩ := hM₀_raw
    filter_upwards [eventually_ge_atTop M₀] with M hM
    have hM1 : 1 ≤ M := hM₀1.trans hM
    have hPM : 0 < gaussSubsystemPressure (Set.Icc 1 M) (singlePotential B r') :=
      hPM₀.trans_le (gaussSubsystemPressure_mono (Set.Icc_subset_Icc_right hM) _)
    have hr'_le : r' ≤ singleTruncExp M B := by
      rw [singleTruncExp_def, singleSubExp_def]
      refine le_csInf (nonempty_singleSubExpSet (fun _ hk ↦ (Set.mem_Icc.mp hk).1) hB) ?_
      rintro s ⟨hs0, hsP⟩
      by_contra hlt
      have hs_lt : s < r' := not_le.mp hlt
      rw [singlePotential_eq_gaussGeomPotential] at hsP hPM
      have hneg : gaussSubsystemPressure (Set.Icc 1 M)
          (gaussGeomPotential r' (-r' * Real.log B)) < 0 :=
        gaussSubsystemPressure_lt_zero_of_le_zero_of_lt
          (fun _ hk ↦ (Set.mem_Icc.mp hk).1) ⟨1, le_rfl, hM1⟩ hs0 hs_lt.le
          (by nlinarith [Real.log_pos hB]) hsP
      exact lt_asymm hPM hneg
    exact (by dsimp [r']; linarith : r < r').trans_le hr'_le

/-- Finite-alphabet exhaustion limit for mixed critical exponents: for `1 < B₁` and `1 < B₂`,
`mixedTruncExp M B₁ B₂ → mixedCritExp B₁ B₂` as `M → ∞`. -/
theorem tendsto_mixedTruncExp {B₁ B₂ : ℝ} (hB₁ : 1 < B₁) (hB₂ : 1 < B₂) :
    Tendsto (fun M : ℕ ↦ mixedTruncExp M B₁ B₂) atTop (𝓝 (mixedCritExp B₁ B₂)) := by
  have hB₁0 : 0 < B₁ := zero_lt_one.trans hB₁
  have hB₂0 : 0 < B₂ := zero_lt_one.trans hB₂
  have hB₁₂ : 1 < B₁ * B₂ := one_lt_mul_of_lt_of_le hB₁ hB₂.le
  have hle_crit : ∀ M : ℕ, mixedTruncExp M B₁ B₂ ≤ mixedCritExp B₁ B₂ := fun M ↦ by
    rw [mixedTruncExp_def, mixedSubExp_def, mixedCritExp_def]
    refine le_csInf (nonempty_mixedCritExpSet hB₁ B₂) ?_
    rintro s ⟨hs0, hsP⟩
    refine csInf_le (bddBelow_mixedSubExpSet _ B₁ B₂) ⟨hs0, ?_⟩
    rw [gaussPressure_def] at hsP
    exact (gaussSubsystemPressure_mono (fun _ hk ↦ (Set.mem_Icc.mp hk).1) _).trans hsP
  rw [tendsto_order]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ Eventually.of_forall fun M ↦ (hle_crit M).trans_lt hr⟩
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact Eventually.of_forall fun M ↦ hr0.trans_le (mixedTruncExp_nonneg M B₁ B₂)
  · let r' := (r + mixedCritExp B₁ B₂) / 2
    have hr'0 : 0 ≤ r' := by dsimp [r']; linarith
    have hr'_lt : r' < mixedCritExp B₁ B₂ := by dsimp [r']; linarith
    have hP_pos : 0 < gaussPressure (mixedPotential B₁ B₂ r') := by
      by_contra hle
      exact not_le_of_gt hr'_lt
        (csInf_le (bddBelow_mixedCritExpSet B₁ B₂) ⟨hr'0, not_lt.mp hle⟩)
    rw [gaussPressure_eq_iSup_Icc (gaussCylinderVar_mixedPotential_one_lt_top B₁ B₂ r')
      (tendsto_gaussCylinderVar_mixedPotential B₁ B₂ r'), lt_iSup_iff] at hP_pos
    obtain ⟨M₀, hM₀_raw⟩ := hP_pos
    rw [lt_iSup_iff] at hM₀_raw
    obtain ⟨hM₀1, hPM₀⟩ := hM₀_raw
    filter_upwards [eventually_ge_atTop M₀] with M hM
    have hM1 : 1 ≤ M := hM₀1.trans hM
    have hPM : 0 < gaussSubsystemPressure (Set.Icc 1 M) (mixedPotential B₁ B₂ r') :=
      hPM₀.trans_le (gaussSubsystemPressure_mono (Set.Icc_subset_Icc_right hM) _)
    have hr'_le : r' ≤ mixedTruncExp M B₁ B₂ := by
      rw [mixedTruncExp_def, mixedSubExp_def]
      refine le_csInf (nonempty_mixedSubExpSet (fun _ hk ↦ (Set.mem_Icc.mp hk).1) hB₁ B₂) ?_
      rintro s ⟨hs0, hsP⟩
      by_contra hlt
      have hs_lt : s < r' := not_le.mp hlt
      have hlog : 0 < Real.log B₁ + Real.log B₂ := by
        rw [← Real.log_mul hB₁0.ne' hB₂0.ne']; exact Real.log_pos hB₁₂
      rw [mixedPotential_eq_gaussGeomPotential] at hsP hPM
      have hneg : gaussSubsystemPressure (Set.Icc 1 M)
          (gaussGeomPotential r' (-r' * Real.log B₁ + (1 - r') * Real.log B₂)) < 0 :=
        gaussSubsystemPressure_lt_zero_of_le_zero_of_lt
          (fun _ hk ↦ (Set.mem_Icc.mp hk).1) ⟨1, le_rfl, hM1⟩ hs0 hs_lt.le (by nlinarith) hsP
      exact lt_asymm hPM hneg
    exact (by dsimp [r']; linarith : r < r').trans_le hr'_le

end TruncationLimits

/-! ### Section 2: Full-System Pressure, Comparison Identities, Continuity, and Boundary Limits -/

section FullCritExponents

private lemma singleStageSum_one_one_half_eq_top :
    singleStageSum {k : ℕ | 1 ≤ k} 1 1 (1 / 2) = ⊤ := by
  rw [singleStageSum_def, tsum_eq_iSup_sum, eq_top_iff]
  refine le_of_tendsto
    (ENNReal.tendsto_ofReal_atTop.comp Real.tendsto_sum_range_one_div_nat_succ_atTop)
    (Eventually.of_forall fun N ↦ ?_)
  let emb : ℕ ↪ {u : Fin 1 → ℕ // ∀ i, u i ∈ {k : ℕ | 1 ≤ k}} :=
    ⟨fun m ↦ ⟨fun _ ↦ m + 1, fun _ ↦ by dsimp; omega⟩, fun m₁ m₂ h ↦ by
      have := congr_fun (congrArg Subtype.val h) 0; dsimp at this; omega⟩
  refine le_trans ?_ (le_iSup (fun t : Finset {u : Fin 1 → ℕ // ∀ i, u i ∈ {k : ℕ | 1 ≤ k}} ↦
    ∑ w ∈ t, ENNReal.ofReal (((1 ^ 1 * (cfDenSeq (gaussWordSeq w.1) 1 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)))))
    ((Finset.range N).map emb))
  dsimp only [Function.comp_apply]
  rw [Finset.sum_map, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  refine le_of_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
  congr 1
  have hden : cfDenSeq (gaussWordSeq (emb m).1) 1 = m + 1 := by
    rw [cfDenSeq_one]; exact gaussWordSeq_succ (emb m).1 0
  rw [one_pow, one_mul, hden]
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  rw [← Real.rpow_two ((m + 1 : ℕ) : ℝ), ← Real.rpow_mul hm_pos.le,
    show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one, one_div]; push_cast; rfl

private lemma gaussPressure_gaussGeomPotential_eq_top_of_le_half {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 2) : gaussPressure (gaussGeomPotential s 0) = ⊤ := by
  have hhalf : gaussPressure (gaussGeomPotential (1 / 2) 0) = ⊤ := by
    rw [gaussPressure_def, ← top_le_iff]
    have hle := le_gaussSubsystemPressure_of_singleStageSum_one Subset.rfl pnatSet_nonempty le_rfl
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simp only [singleStageSum_one_one_half_eq_top, ↓reduceIte] at hle; exact hle
  rw [gaussPressure_def, ← top_le_iff]
  rw [gaussPressure_def] at hhalf
  exact hhalf ▸ gaussSubsystemPressure_gaussGeomPotential_anti_s Subset.rfl pnatSet_nonempty hs0 hs

private lemma singleStageSum_one_ne_top_of_half_lt (n : ℕ) {s : ℝ} (hs : 1 / 2 < s) :
    singleStageSum {k : ℕ | 1 ≤ k} 1 n s ≠ ⊤ := by
  have h1 : singleStageSum {k : ℕ | 1 ≤ k} 1 1 s ≠ ⊤ := by
    have hsum : Summable fun m : ℕ ↦ 1 / (m : ℝ) ^ (2 * s) :=
      Real.summable_one_div_nat_rpow.mpr (by linarith)
    let ι : {u : Fin 1 → ℕ // ∀ i, u i ∈ {k : ℕ | 1 ≤ k}} → ℕ := fun w ↦ w.1 0
    have hinj : Injective ι := fun w₁ w₂ h ↦
      Subtype.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h)
    have hle : singleStageSum {k : ℕ | 1 ≤ k} 1 1 s ≤
        ∑' m : ℕ, ENNReal.ofReal (1 / (m : ℝ) ^ (2 * s)) := by
      rw [singleStageSum_def]
      refine (tsum_le_tsum fun w ↦ ?_).trans
        (tsum_comp_le_tsum_of_injective (f := ι) hinj
          fun m : ℕ ↦ ENNReal.ofReal (1 / (m : ℝ) ^ (2 * s)))
      dsimp only [Function.comp_apply, ι]
      have hden : cfDenSeq (gaussWordSeq w.1) 1 = w.1 0 := by
        rw [cfDenSeq_one]; exact gaussWordSeq_succ w.1 0
      have hw_pos : (0 : ℝ) < w.1 0 := Nat.cast_pos.mpr (w.2 0)
      rw [one_pow, one_mul, hden, ← Real.rpow_two (w.1 0 : ℝ), ← Real.rpow_mul hw_pos.le,
        show (2 : ℝ) * -s = -(2 * s) by ring, Real.rpow_neg hw_pos.le, one_div]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum] at hle
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hn := singleStageSum_mul_le_pow Subset.rfl zero_lt_one 1 (by linarith : 0 ≤ s) n
  rw [mul_one] at hn
  exact (hn.trans_lt (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr h1))).ne

private noncomputable def basePressure (s : ℝ) : ℝ :=
  (gaussPressure (gaussGeomPotential s 0)).toReal

private lemma coe_basePressure_eq {s : ℝ} (hs : 1 / 2 < s) :
    (basePressure s : EReal) = gaussPressure (gaussGeomPotential s 0) := by
  have hs0 : 0 ≤ s := by linarith
  have htop : gaussPressure (gaussGeomPotential s 0) ≠ ⊤ := by
    rw [gaussPressure_def]
    exact ((gaussSubsystemPressure_le_of_singleStageSum_one_ne_top Subset.rfl pnatSet_nonempty
      le_rfl hs0 (singleStageSum_one_ne_top_of_half_lt 1 hs)).trans_lt (EReal.coe_lt_top _)).ne
  have hbot : gaussPressure (gaussGeomPotential s 0) ≠ ⊥ := by
    rw [gaussPressure_def]
    exact gaussSubsystemPressure_gaussGeomPotential_ne_bot Subset.rfl pnatSet_nonempty hs0
  exact EReal.coe_toReal htop hbot

private lemma tendsto_log_singleStageSum_div_basePressure {s : ℝ} (hs : 1 / 2 < s) :
    Tendsto (fun n : ℕ ↦ Real.log (singleStageSum {k : ℕ | 1 ≤ k} 1 n s).toReal / (n : ℝ))
      atTop (𝓝 (basePressure s)) := by
  have hs0 : 0 ≤ s := by linarith
  have htend : Tendsto (fun n : ℕ ↦ gaussPressureRatio (singleStageSum {k : ℕ | 1 ≤ k} 1 n s) n)
      atTop (𝓝 (basePressure s : EReal)) := by
    rw [coe_basePressure_eq hs, gaussPressure_def]
    simpa [singlePotential_eq_gaussGeomPotential] using
      tendsto_singleStageSum_gaussSubsystemPressure Subset.rfl pnatSet_nonempty zero_lt_one hs0
  rw [tendsto_order] at htend ⊢
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · filter_upwards [htend.1 (r : EReal) (EReal.coe_lt_coe_iff.mpr hr),
      eventually_ge_atTop 1] with n hn _
    have hp := singleStageSum_one_pos Subset.rfl pnatSet_nonempty n s
    have htop := singleStageSum_one_ne_top_of_half_lt n hs
    rw [gaussPressureRatio_def] at hn
    simpa [hp.ne', htop] using hn
  · filter_upwards [htend.2 (r : EReal) (EReal.coe_lt_coe_iff.mpr hr),
      eventually_ge_atTop 1] with n hn _
    have hp := singleStageSum_one_pos Subset.rfl pnatSet_nonempty n s
    have htop := singleStageSum_one_ne_top_of_half_lt n hs
    rw [gaussPressureRatio_def] at hn
    simpa [hp.ne', htop] using hn

private lemma basePressure_one : basePressure 1 = 0 := by
  have htend := tendsto_log_singleStageSum_div_basePressure (by norm_num : (1 / 2 : ℝ) < 1)
  have hhi : Tendsto (fun n : ℕ ↦ Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique htend (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hhi ?_ ?_)
  · filter_upwards [eventually_ge_atTop 1] with n _
    have htop := singleStageSum_one_ne_top_of_half_lt n (by norm_num : (1 / 2 : ℝ) < 1)
    have htr : 1 ≤ (singleStageSum {k : ℕ | 1 ≤ k} 1 n 1).toReal := by
      simpa using ENNReal.toReal_mono htop (one_le_singleStageSum_one_one n)
    exact div_nonneg (Real.log_nonneg htr) (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hp := singleStageSum_one_pos Subset.rfl pnatSet_nonempty n 1
    have htop := singleStageSum_one_ne_top_of_half_lt n (by norm_num : (1 / 2 : ℝ) < 1)
    have htr : (singleStageSum {k : ℕ | 1 ≤ k} 1 n 1).toReal ≤ 2 := by
      simpa using ENNReal.toReal_mono (by norm_num) (singleStageSum_one_one_le_two n)
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (ENNReal.toReal_pos hp.ne' htop) htr) (Nat.cast_nonneg n)

private lemma strictAntiOn_basePressure : StrictAntiOn basePressure (Set.Ioi (1 / 2)) := by
  intro s₁ hs₁ s₂ hs₂ hs
  let ε := s₂ - s₁
  have hε : 0 < ε := sub_pos.mpr hs
  have hbound : ∀ n : ℕ, 1 ≤ n →
      singleStageSum {k : ℕ | 1 ≤ k} 1 n s₂ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-ε * ((n : ℝ) - 1))) *
          singleStageSum {k : ℕ | 1 ≤ k} 1 n s₁ := fun n _ ↦ by
    rw [singleStageSum_def, singleStageSum_def, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun w ↦ ?_
    simp only [one_pow, one_mul]
    have hq_ge : (2 : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ cfDenSeq (gaussWordSeq w.1) n :=
      two_rpow_sub_one_div_two_le_cfDenSeq fun k _ _ ↦ one_le_gaussWordSeq w.2 k
    have hq_pos : (0 : ℝ) < cfDenSeq (gaussWordSeq w.1) n :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hq_ge
    have hq2_ge : (2 : ℝ) ^ ((n : ℝ) - 1) ≤ (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2 := by
      calc (2 : ℝ) ^ ((n : ℝ) - 1)
          = ((2 : ℝ) ^ (((n : ℝ) - 1) / 2)) ^ (2 : ℝ) := by
            rw [← Real.rpow_mul two_pos.le]; congr 1; ring
        _ = ((2 : ℝ) ^ (((n : ℝ) - 1) / 2)) ^ 2 := Real.rpow_two _
        _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg two_pos.le _) hq_ge 2
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : -s₂ = -ε + -s₁ := by dsimp [ε]; ring
    rw [hexp, Real.rpow_add (sq_pos_of_pos hq_pos)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sq_nonneg _) _)
    rw [show -ε * ((n : ℝ) - 1) = (((n : ℝ) - 1) * -ε) by ring, Real.rpow_mul two_pos.le,
      Real.rpow_neg (sq_pos_of_pos hq_pos).le, Real.rpow_neg (Real.rpow_nonneg two_pos.le _)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos two_pos _) ε)
      (Real.rpow_le_rpow (Real.rpow_nonneg two_pos.le _) hq2_ge hε.le)
  have ht2 := tendsto_log_singleStageSum_div_basePressure hs₂
  have ht1 : Tendsto (fun n : ℕ ↦
      (-ε * (((n : ℝ) - 1) / (n : ℝ))) * Real.log 2 +
        Real.log (singleStageSum {k : ℕ | 1 ≤ k} 1 n s₁).toReal / (n : ℝ))
      atTop (𝓝 (-ε * Real.log 2 + basePressure s₁)) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have hmul := ((tendsto_const_nhds (x := -ε)).mul h1).mul (tendsto_const_nhds (x := Real.log 2))
    rw [mul_one] at hmul
    exact hmul.add (tendsto_log_singleStageSum_div_basePressure hs₁)
  have hle : basePressure s₂ ≤ -ε * Real.log 2 + basePressure s₁ := by
    refine le_of_tendsto_of_tendsto ht2 ht1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp2 := singleStageSum_one_pos Subset.rfl pnatSet_nonempty n s₂
    have htop2 := singleStageSum_one_ne_top_of_half_lt n hs₂
    have hp1 := singleStageSum_one_pos Subset.rfl pnatSet_nonempty n s₁
    have htop1 := singleStageSum_one_ne_top_of_half_lt n hs₁
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop1) (hbound n hn)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg two_pos.le _)] at htr
    have hlog := Real.log_le_log (ENNReal.toReal_pos hp2.ne' htop2) htr
    rw [Real.log_mul (Real.rpow_pos_of_pos two_pos _).ne' (ENNReal.toReal_pos hp1.ne' htop1).ne',
      Real.log_rpow two_pos] at hlog
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
    rw [add_div] at hdiv
    have hrew : -ε * ((n : ℝ) - 1) * Real.log 2 / (n : ℝ) =
        (-ε * (((n : ℝ) - 1) / (n : ℝ))) * Real.log 2 := by ring
    linarith
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

private lemma convexOn_basePressure : ConvexOn ℝ (Set.Ioi (1 / 2)) basePressure := by
  refine ⟨convex_Ioi (1 / 2), fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
  have hs_comb : 1 / 2 < a * s₁ + b * s₂ := by
    have h1 : 1 / 2 = a * (1 / 2) + b * (1 / 2) := by linear_combination -(1 / 2) * hab
    rw [h1]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hs₂' : 1 / 2 < s₂ := hs₂; nlinarith
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hs₁ ha_pos)
        (mul_le_mul_of_nonneg_left hs₂.le hb)
  have ht_comb := tendsto_log_singleStageSum_div_basePressure hs_comb
  have ht_rhs := ((tendsto_log_singleStageSum_div_basePressure hs₁).const_mul a).add
    ((tendsto_log_singleStageSum_div_basePressure hs₂).const_mul b)
  refine le_of_tendsto_of_tendsto ht_comb ht_rhs ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp1 := singleStageSum_one_pos Subset.rfl pnatSet_nonempty n s₁
  have htop1 := singleStageSum_one_ne_top_of_half_lt n hs₁
  have hp2 := singleStageSum_one_pos Subset.rfl pnatSet_nonempty n s₂
  have htop2 := singleStageSum_one_ne_top_of_half_lt n hs₂
  have hp_c := singleStageSum_one_pos Subset.rfl pnatSet_nonempty n (a * s₁ + b * s₂)
  have htop_c := singleStageSum_one_ne_top_of_half_lt n hs_comb
  let X := (singleStageSum {k : ℕ | 1 ≤ k} 1 n s₁).toReal
  let Y := (singleStageSum {k : ℕ | 1 ≤ k} 1 n s₂).toReal
  have hX : 0 < X := ENNReal.toReal_pos hp1.ne' htop1
  have hY : 0 < Y := ENNReal.toReal_pos hp2.ne' htop2
  have hsum_le : singleStageSum {k : ℕ | 1 ≤ k} 1 n (a * s₁ + b * s₂) ≤
      ENNReal.ofReal (X ^ a * Y ^ b) := by
    have hpt : singleStageSum {k : ℕ | 1 ≤ k} 1 n (a * s₁ + b * s₂) ≤
        ENNReal.ofReal (X ^ a * Y ^ b) *
          (ENNReal.ofReal (a / X) * singleStageSum {k : ℕ | 1 ≤ k} 1 n s₁ +
            ENNReal.ofReal (b / Y) * singleStageSum {k : ℕ | 1 ≤ k} 1 n s₂) := by
      rw [singleStageSum_def, singleStageSum_def, singleStageSum_def,
        ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add,
        ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun w ↦ ?_
      simp only [one_pow, one_mul]
      let q2 := (cfDenSeq (gaussWordSeq w.1) n : ℝ) ^ 2
      have hq2 : 0 < q2 := sq_pos_of_pos
        (Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq w.2 j))
      have hamgm := Real.geom_mean_le_arith_mean2_weighted ha hb
        (div_nonneg (Real.rpow_nonneg hq2.le (-s₁)) hX.le)
        (div_nonneg (Real.rpow_nonneg hq2.le (-s₂)) hY.le) hab
      rw [Real.div_rpow (Real.rpow_nonneg hq2.le _) hX.le,
        Real.div_rpow (Real.rpow_nonneg hq2.le _) hY.le,
        ← Real.rpow_mul hq2.le, ← Real.rpow_mul hq2.le] at hamgm
      have hmul := mul_le_mul_of_nonneg_left hamgm
        (mul_nonneg (Real.rpow_nonneg hX.le a) (Real.rpow_nonneg hY.le b))
      have hlhs : X ^ a * Y ^ b * (q2 ^ (-s₁ * a) / X ^ a * (q2 ^ (-s₂ * b) / Y ^ b)) =
          q2 ^ (-(a * s₁ + b * s₂)) := by
        have hX0 : X ^ a ≠ 0 := (Real.rpow_pos_of_pos hX a).ne'
        have hY0 : Y ^ b ≠ 0 := (Real.rpow_pos_of_pos hY b).ne'
        have h1 : X ^ a * Y ^ b * (q2 ^ (-s₁ * a) / X ^ a * (q2 ^ (-s₂ * b) / Y ^ b)) =
            q2 ^ (-s₁ * a) * q2 ^ (-s₂ * b) := by field_simp [hX0, hY0]
        rw [h1, ← Real.rpow_add hq2]; congr 1; ring
      rw [hlhs] at hmul
      rw [← ENNReal.ofReal_mul (div_nonneg ha hX.le),
        ← ENNReal.ofReal_mul (div_nonneg hb hY.le),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (hmul.trans_eq ?_)
      ring
    refine hpt.trans_eq ?_
    have hX_eq : singleStageSum {k : ℕ | 1 ≤ k} 1 n s₁ = ENNReal.ofReal X :=
      (ENNReal.ofReal_toReal htop1).symm
    have hY_eq : singleStageSum {k : ℕ | 1 ≤ k} 1 n s₂ = ENNReal.ofReal Y :=
      (ENNReal.ofReal_toReal htop2).symm
    rw [hX_eq, hY_eq, ← ENNReal.ofReal_mul (div_nonneg ha hX.le),
      ← ENNReal.ofReal_mul (div_nonneg hb hY.le), div_mul_cancel₀ a hX.ne',
      div_mul_cancel₀ b hY.ne', ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, mul_one]
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le
  rw [ENNReal.toReal_ofReal (by positivity)] at htr
  have hlog := Real.log_le_log (ENNReal.toReal_pos hp_c.ne' htop_c) htr
  rw [Real.log_mul (Real.rpow_pos_of_pos hX a).ne' (Real.rpow_pos_of_pos hY b).ne',
    Real.log_rpow hX, Real.log_rpow hY] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
  dsimp only [X, Y] at hdiv
  linarith [show (a * Real.log (singleStageSum {k : ℕ | 1 ≤ k} 1 n s₁).toReal +
      b * Real.log (singleStageSum {k : ℕ | 1 ≤ k} 1 n s₂).toReal) / (n : ℝ) =
      a * (Real.log (singleStageSum {k : ℕ | 1 ≤ k} 1 n s₁).toReal / (n : ℝ)) +
      b * (Real.log (singleStageSum {k : ℕ | 1 ≤ k} 1 n s₂).toReal / (n : ℝ)) by ring]

private lemma continuousOn_basePressure : ContinuousOn basePressure (Set.Ioi (1 / 2)) :=
  convexOn_basePressure.continuousOn isOpen_Ioi

private lemma tendsto_basePressure_nhdsGT_half :
    Tendsto basePressure (𝓝[>] (1 / 2)) atTop := by
  rw [Filter.tendsto_atTop]
  intro R
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((Filter.tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop)
      (Real.exp (R + Real.log 4 + 1)))
  have hM0 := hM M le_rfl
  let F : ℝ → ℝ := fun s ↦ ∑ m ∈ Finset.range M, (((m + 1 : ℕ) : ℝ) ^ 2) ^ (-s)
  have hF_cont : Continuous F :=
    continuous_finsetSum _ fun m _ ↦
      (Real.continuous_const_rpow (by positivity)).comp continuous_neg
  have hF_half : F (1 / 2) = ∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    rw [← Real.rpow_two ((m + 1 : ℕ) : ℝ), ← Real.rpow_mul hm_pos.le,
      show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one, one_div]; push_cast; rfl
  have hF_gt : Real.exp (R + Real.log 4) < F (1 / 2) := by
    have hexp : Real.exp (R + Real.log 4) < Real.exp (R + Real.log 4 + 1) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith [hF_half, hM0]
  have hev_F : ∀ᶠ s : ℝ in 𝓝 (1 / 2), Real.exp (R + Real.log 4) < F s :=
    hF_cont.continuousAt.eventually (lt_mem_nhds hF_gt)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1),
    nhdsWithin_le_nhds hev_F] with s ⟨hs_gt, hs_lt1⟩ hFs
  have hs0 : 0 ≤ s := by linarith
  have hF_le : ENNReal.ofReal (F s) ≤ singleStageSum {k : ℕ | 1 ≤ k} 1 1 s := by
    let emb : ℕ ↪ {u : Fin 1 → ℕ // ∀ i, u i ∈ {k : ℕ | 1 ≤ k}} :=
      ⟨fun m ↦ ⟨fun _ ↦ m + 1, fun _ ↦ by dsimp; omega⟩, fun m₁ m₂ h ↦ by
        have := congr_fun (congrArg Subtype.val h) 0; dsimp at this; omega⟩
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, singleStageSum_def]
    calc ∑ m ∈ Finset.range M, ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) ^ 2) ^ (-s))
        = ∑ w ∈ (Finset.range M).map emb,
            ENNReal.ofReal (((1 ^ 1 * (cfDenSeq (gaussWordSeq w.1) 1 : ℝ) ^ 2) ^ (-s))) := by
          rw [Finset.sum_map]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hden : cfDenSeq (gaussWordSeq (emb m).1) 1 = m + 1 := by
            rw [cfDenSeq_one]; exact gaussWordSeq_succ (emb m).1 0
          rw [one_pow, one_mul, hden]
      _ ≤ _ := sum_le_tsum _
  have htop := singleStageSum_one_ne_top_of_half_lt 1 hs_gt
  have htr := ENNReal.toReal_mono htop hF_le
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity)] at htr
  have hlog := Real.log_le_log (Real.exp_pos _) (hFs.le.trans htr)
  rw [Real.log_exp] at hlog
  have hbase := le_gaussSubsystemPressure_of_singleStageSum_one Subset.rfl pnatSet_nonempty
    le_rfl hs0
  simp only [htop, ↓reduceIte, Nat.cast_one, div_one] at hbase
  rw [← gaussPressure_def, ← coe_basePressure_eq hs_gt, EReal.coe_le_coe_iff] at hbase
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  nlinarith

private lemma geomCritRoot_spec {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi (1 / 2)))
    (hmono : MonotoneOn f (Set.Ioi (1 / 2))) (hf1 : 0 < f 1) :
    let r := sInf {s : ℝ | 0 ≤ s ∧ gaussPressure (gaussGeomPotential s (-f s)) ≤ 0}
    (1 / 2 < r ∧ r < 1) ∧ basePressure r = f r ∧
      gaussPressure (gaussGeomPotential r (-f r)) = 0 ∧
      (∀ {s : ℝ}, 1 / 2 < s → (r ≤ s ↔ basePressure s ≤ f s)) ∧
      (∀ {s : ℝ}, 1 / 2 < s → (s ≤ r ↔ f s ≤ basePressure s)) ∧
      (∀ {s : ℝ}, 1 / 2 < s → (r = s ↔ basePressure s = f s)) := by
  intro r
  let S := {s : ℝ | 0 ≤ s ∧ gaussPressure (gaussGeomPotential s (-f s)) ≤ 0}
  have hmem_iff : ∀ {s : ℝ}, s ∈ S ↔ 1 / 2 < s ∧ basePressure s ≤ f s := fun {s} ↦
    ⟨fun ⟨hs0, hsP⟩ ↦ by
      have hgt : 1 / 2 < s := by
        by_contra hle
        rw [gaussPressure_gaussGeomPotential_eq_add hs0 (-f s),
          gaussPressure_gaussGeomPotential_eq_top_of_le_half hs0 (not_lt.mp hle),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hsP
        exact EReal.zero_ne_top hsP
      rw [gaussPressure_gaussGeomPotential_eq_add hs0 (-f s), ← coe_basePressure_eq hgt,
        ← EReal.coe_add, EReal.coe_nonpos] at hsP
      exact ⟨hgt, by linarith⟩,
     fun ⟨hgt, hle⟩ ↦ ⟨by linarith, by
      rw [gaussPressure_gaussGeomPotential_eq_add (by linarith) (-f s), ← coe_basePressure_eq hgt,
        ← EReal.coe_add, EReal.coe_nonpos]; linarith⟩⟩
  have hstrict : StrictAntiOn (fun s ↦ basePressure s - f s) (Set.Ioi (1 / 2)) :=
    fun x hx y hy hxy ↦ by
      have := strictAntiOn_basePressure hx hy hxy; have := hmono hx hy hxy.le; linarith
  have hev_gt : ∀ᶠ s : ℝ in 𝓝[>] (1 / 2), f 1 + 1 ≤ basePressure s :=
    (Filter.tendsto_atTop.mp tendsto_basePressure_nhdsGT_half) (f 1 + 1)
  have hev_Ioo : ∀ᶠ s : ℝ in 𝓝[>] (1 / 2), s ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨a, ⟨ha_gt, ha_lt1⟩, ha_P⟩ := (hev_Ioo.and hev_gt).exists
  have hfa_le : f a ≤ f 1 := hmono ha_gt (by norm_num : (1 / 2 : ℝ) < 1) ha_lt1.le
  have hcont_diff : ContinuousOn (fun s ↦ basePressure s - f s) (Set.Icc a 1) :=
    (continuousOn_basePressure.sub hcont).mono fun _ hx ↦ ha_gt.trans_le hx.1
  have h0_mem : (0 : ℝ) ∈ Set.Icc (basePressure 1 - f 1) (basePressure a - f a) :=
    ⟨by rw [basePressure_one]; linarith, by linarith⟩
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc' ha_lt1.le hcont_diff h0_mem
  dsimp only at hs₀_eq
  have hs₀_gt : 1 / 2 < s₀ := ha_gt.trans_le hs₀_mem.1
  have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀_mem.2 fun h1 ↦ by
    subst h1; rw [basePressure_one] at hs₀_eq; linarith
  have hs₀_S : s₀ ∈ S := hmem_iff.mpr ⟨hs₀_gt, by linarith⟩
  have hr_eq : r = s₀ := le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ hs₀_S)
    (le_csInf ⟨s₀, hs₀_S⟩ fun s hs ↦ by
      obtain ⟨hs_gt, _⟩ := hmem_iff.mp hs; by_contra hlt
      have hlt' := hstrict hs_gt hs₀_gt (not_le.mp hlt); dsimp only at hlt'; linarith)
  rw [hr_eq]
  have hP0 : gaussPressure (gaussGeomPotential s₀ (-f s₀)) = 0 := by
    rw [gaussPressure_gaussGeomPotential_eq_add (by linarith) (-f s₀),
      ← coe_basePressure_eq hs₀_gt, ← EReal.coe_add, show basePressure s₀ + -f s₀ = 0 by linarith,
      EReal.coe_zero]
  refine ⟨⟨hs₀_gt, hs₀_lt1⟩, by linarith, hP0, fun hs ↦ ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩,
    fun hs ↦ ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩, fun hs ↦ ⟨?_, fun heq ↦ ?_⟩⟩
  · have := hstrict.antitoneOn hs₀_gt hs hle; linarith
  · by_contra hlt; have := hstrict hs hs₀_gt (not_le.mp hlt); linarith
  · have := hstrict.antitoneOn hs hs₀_gt hle; linarith
  · by_contra hlt; have := hstrict hs₀_gt hs (not_le.mp hlt); linarith
  · rintro rfl; linarith
  · exact hstrict.injOn hs₀_gt hs (by linarith)

private lemma singleCritExp_root_spec {B : ℝ} (hB : 1 < B) :
    (1 / 2 < singleCritExp B ∧ singleCritExp B < 1) ∧
      basePressure (singleCritExp B) = singleCritExp B * Real.log B ∧
      gaussPressure (singlePotential B (singleCritExp B)) = 0 ∧
      (∀ {s : ℝ}, 1 / 2 < s → (singleCritExp B ≤ s ↔ basePressure s ≤ s * Real.log B)) ∧
      (∀ {s : ℝ}, 1 / 2 < s → (s ≤ singleCritExp B ↔ s * Real.log B ≤ basePressure s)) ∧
      (∀ {s : ℝ}, 1 / 2 < s → (singleCritExp B = s ↔ basePressure s = s * Real.log B)) := by
  have hspec := geomCritRoot_spec (f := fun s ↦ s * Real.log B)
    (continuous_id.mul continuous_const).continuousOn
    (fun _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_right hxy (Real.log_pos hB).le)
    (by rw [one_mul]; exact Real.log_pos hB)
  have heq : singleCritExp B =
      sInf {s : ℝ | 0 ≤ s ∧ gaussPressure (gaussGeomPotential s (-(s * Real.log B))) ≤ 0} := by
    rw [singleCritExp_def]; congr 1; ext s; dsimp only [Set.mem_ofPred_eq]
    rw [singlePotential_eq_gaussGeomPotential, neg_mul]
  dsimp only at hspec
  rw [← heq] at hspec
  simpa only [← neg_mul, ← singlePotential_eq_gaussGeomPotential] using hspec

private lemma prodCritExp_root_spec {B : ℝ} (hB : 1 < B) :
    (1 / 2 < prodCritExp B ∧ prodCritExp B < 1) ∧
      basePressure (prodCritExp B) = (prodCritExp B) ^ 2 * Real.log B ∧
      gaussPressure (prodPotential B (prodCritExp B)) = 0 ∧
      (∀ {s : ℝ}, 1 / 2 < s → (prodCritExp B ≤ s ↔ basePressure s ≤ s ^ 2 * Real.log B)) ∧
      (∀ {s : ℝ}, 1 / 2 < s → (s ≤ prodCritExp B ↔ s ^ 2 * Real.log B ≤ basePressure s)) ∧
      (∀ {s : ℝ}, 1 / 2 < s → (prodCritExp B = s ↔ basePressure s = s ^ 2 * Real.log B)) := by
  have hspec := geomCritRoot_spec (f := fun s ↦ s ^ 2 * Real.log B)
    ((continuous_id.pow 2).mul continuous_const).continuousOn
    (fun x hx y _ hxy ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [Set.mem_Ioi.mp hx]) hxy 2) (Real.log_pos hB).le)
    (by rw [one_pow, one_mul]; exact Real.log_pos hB)
  have heq : prodCritExp B =
      sInf {s : ℝ | 0 ≤ s ∧ gaussPressure (gaussGeomPotential s (-(s ^ 2 * Real.log B))) ≤ 0} := by
    rw [prodCritExp_def]; congr 1; ext s; dsimp only [Set.mem_ofPred_eq]
    rw [prodPotential_eq_gaussGeomPotential, neg_mul]
  dsimp only at hspec
  rw [← heq] at hspec
  simpa only [← neg_mul, ← prodPotential_eq_gaussGeomPotential] using hspec

private lemma mixedCritExp_root_spec {B₁ B₂ : ℝ} (hB₁ : 1 < B₁) (hB₂ : 0 < B₂)
    (hB₁₂ : 1 ≤ B₁ * B₂) :
    (1 / 2 < mixedCritExp B₁ B₂ ∧ mixedCritExp B₁ B₂ < 1) ∧
      basePressure (mixedCritExp B₁ B₂) =
        mixedCritExp B₁ B₂ * Real.log B₁ - (1 - mixedCritExp B₁ B₂) * Real.log B₂ ∧
      gaussPressure (mixedPotential B₁ B₂ (mixedCritExp B₁ B₂)) = 0 ∧
      (∀ {s : ℝ}, 1 / 2 < s →
        (mixedCritExp B₁ B₂ ≤ s ↔ basePressure s ≤ s * Real.log B₁ - (1 - s) * Real.log B₂)) ∧
      (∀ {s : ℝ}, 1 / 2 < s →
        (s ≤ mixedCritExp B₁ B₂ ↔ s * Real.log B₁ - (1 - s) * Real.log B₂ ≤ basePressure s)) ∧
      (∀ {s : ℝ}, 1 / 2 < s →
        (mixedCritExp B₁ B₂ = s ↔ basePressure s = s * Real.log B₁ - (1 - s) * Real.log B₂)) := by
  have hlog : 0 ≤ Real.log B₁ + Real.log B₂ := by
    rw [← Real.log_mul (zero_lt_one.trans hB₁).ne' hB₂.ne']; exact Real.log_nonneg hB₁₂
  have hspec := geomCritRoot_spec
    (f := fun s ↦ s * Real.log B₁ - (1 - s) * Real.log B₂)
    ((continuous_id.mul continuous_const).sub
      ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
    (fun x _ y _ hxy ↦ by nlinarith)
    (by simp [Real.log_pos hB₁])
  have hneg : ∀ s : ℝ, -(s * Real.log B₁ - (1 - s) * Real.log B₂) =
      -s * Real.log B₁ + (1 - s) * Real.log B₂ := fun _ ↦ by ring
  have heq : mixedCritExp B₁ B₂ = sInf {s : ℝ | 0 ≤ s ∧ gaussPressure
      (gaussGeomPotential s (-(s * Real.log B₁ - (1 - s) * Real.log B₂))) ≤ 0} := by
    rw [mixedCritExp_def]; congr 1; ext s; dsimp only [Set.mem_ofPred_eq]
    rw [mixedPotential_eq_gaussGeomPotential, hneg]
  dsimp only at hspec
  rw [← heq] at hspec
  simpa only [hneg, ← mixedPotential_eq_gaussGeomPotential] using hspec

/-- Strict interior bounds `1 / 2 < singleCritExp B ∧ singleCritExp B < 1` for `1 < B`. -/
theorem half_lt_singleCritExp_and_lt_one {B : ℝ} (hB : 1 < B) :
    1 / 2 < singleCritExp B ∧ singleCritExp B < 1 :=
  (singleCritExp_root_spec hB).1

/-- Strict lower bound `1 / 2 < singleCritExp B` for `1 < B`. -/
theorem half_lt_singleCritExp {B : ℝ} (hB : 1 < B) : 1 / 2 < singleCritExp B :=
  (half_lt_singleCritExp_and_lt_one hB).1

/-- Strict upper bound `singleCritExp B < 1` for `1 < B`. -/
theorem singleCritExp_lt_one {B : ℝ} (hB : 1 < B) : singleCritExp B < 1 :=
  (half_lt_singleCritExp_and_lt_one hB).2

/-- Exact pressure root `gaussPressure (singlePotential B (singleCritExp B)) = 0` (`1 < B`). -/
theorem gaussPressure_singlePotential_singleCritExp {B : ℝ} (hB : 1 < B) :
    gaussPressure (singlePotential B (singleCritExp B)) = 0 :=
  (singleCritExp_root_spec hB).2.2.1

/-- Strict interior bounds `1 / 2 < prodCritExp B ∧ prodCritExp B < 1` for `1 < B`. -/
theorem half_lt_prodCritExp_and_lt_one {B : ℝ} (hB : 1 < B) :
    1 / 2 < prodCritExp B ∧ prodCritExp B < 1 :=
  (prodCritExp_root_spec hB).1

/-- Strict lower bound `1 / 2 < prodCritExp B` for `1 < B`. -/
theorem half_lt_prodCritExp {B : ℝ} (hB : 1 < B) : 1 / 2 < prodCritExp B :=
  (half_lt_prodCritExp_and_lt_one hB).1

/-- Strict upper bound `prodCritExp B < 1` for `1 < B`. -/
theorem prodCritExp_lt_one {B : ℝ} (hB : 1 < B) : prodCritExp B < 1 :=
  (half_lt_prodCritExp_and_lt_one hB).2

/-- Exact pressure root `gaussPressure (prodPotential B (prodCritExp B)) = 0` (`1 < B`). -/
theorem gaussPressure_prodPotential_prodCritExp {B : ℝ} (hB : 1 < B) :
    gaussPressure (prodPotential B (prodCritExp B)) = 0 :=
  (prodCritExp_root_spec hB).2.2.1

/-- Strict interior bounds `1 / 2 < mixedCritExp B₁ B₂ ∧ mixedCritExp B₁ B₂ < 1` for `1 < B₁`,
`0 < B₂`, and `1 ≤ B₁ * B₂` (in particular whenever `1 < B₁` and `1 < B₂`). -/
theorem half_lt_mixedCritExp_and_lt_one {B₁ B₂ : ℝ} (hB₁ : 1 < B₁) (hB₂ : 0 < B₂)
    (hB₁₂ : 1 ≤ B₁ * B₂) :
    1 / 2 < mixedCritExp B₁ B₂ ∧ mixedCritExp B₁ B₂ < 1 :=
  (mixedCritExp_root_spec hB₁ hB₂ hB₁₂).1

/-- Exact pressure root `gaussPressure (mixedPotential B₁ B₂ (mixedCritExp B₁ B₂)) = 0` for
`1 < B₁`, `0 < B₂`, and `1 ≤ B₁ * B₂`. -/
theorem gaussPressure_mixedPotential_mixedCritExp {B₁ B₂ : ℝ} (hB₁ : 1 < B₁) (hB₂ : 0 < B₂)
    (hB₁₂ : 1 ≤ B₁ * B₂) :
    gaussPressure (mixedPotential B₁ B₂ (mixedCritExp B₁ B₂)) = 0 :=
  (mixedCritExp_root_spec hB₁ hB₂ hB₁₂).2.2.1

/-- Antitonicity of `singleCritExp` on `(1, ∞)`. -/
theorem singleCritExp_anti {B₁ B₂ : ℝ} (hB₁ : 1 < B₁) (hB : B₁ ≤ B₂) :
    singleCritExp B₂ ≤ singleCritExp B₁ := by
  have hB₂ : 1 < B₂ := hB₁.trans_le hB
  obtain ⟨⟨hs₁_gt, _⟩, hs₁_eq, _, _, _, _⟩ := singleCritExp_root_spec hB₁
  rw [(singleCritExp_root_spec hB₂).2.2.2.1 hs₁_gt, hs₁_eq]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans hB₁) hB) (by linarith)

/-- Fixed-point identity `singleCritExp (B ^ (prodCritExp B)) = prodCritExp B` for `1 < B`. -/
theorem singleCritExp_rpow_prodCritExp {B : ℝ} (hB : 1 < B) :
    singleCritExp (B ^ (prodCritExp B)) = prodCritExp B := by
  obtain ⟨⟨hs₀_gt, _⟩, hs₀_eq, _, _, _, _⟩ := prodCritExp_root_spec hB
  have hBs₀ : 1 < B ^ (prodCritExp B) := Real.one_lt_rpow hB (by linarith)
  rw [(singleCritExp_root_spec hBs₀).2.2.2.2.2 hs₀_gt, Real.log_rpow (zero_lt_one.trans hB)]
  linarith [show prodCritExp B * (prodCritExp B * Real.log B) =
    (prodCritExp B) ^ 2 * Real.log B by ring]

/-- Comparison identity `mixedCritExp B₁ (B₁ ^ (prodCritExp B₁)) = prodCritExp B₁` (`1 < B₁`). -/
theorem mixedCritExp_rpow_prodCritExp {B₁ : ℝ} (hB₁ : 1 < B₁) :
    mixedCritExp B₁ (B₁ ^ (prodCritExp B₁)) = prodCritExp B₁ := by
  obtain ⟨⟨hs₀_gt, _⟩, hs₀_eq, _, _, _, _⟩ := prodCritExp_root_spec hB₁
  have hBs₀ : 1 < B₁ ^ (prodCritExp B₁) := Real.one_lt_rpow hB₁ (by linarith)
  have hspec := mixedCritExp_root_spec hB₁ (zero_lt_one.trans hBs₀)
    (one_le_mul_of_one_le_of_one_le hB₁.le hBs₀.le)
  rw [hspec.2.2.2.2.2 hs₀_gt, Real.log_rpow (zero_lt_one.trans hB₁), hs₀_eq]; ring

/-- Comparison bounds when `1 < B₁` and `B₁ ^ (prodCritExp B₁) ≤ B₂`:
`singleCritExp B₂ ≤ prodCritExp B₁` and `prodCritExp B₁ ≤ mixedCritExp B₁ B₂`, and at
`B₂ = B₁ ^ (prodCritExp B₁)` their minimum equals `prodCritExp B₁`. -/
theorem prodCritExp_le_mixedCritExp_of_le {B₁ B₂ : ℝ} (hB₁ : 1 < B₁)
    (hB₂_ge : B₁ ^ (prodCritExp B₁) ≤ B₂) :
    singleCritExp B₂ ≤ prodCritExp B₁ ∧
      prodCritExp B₁ ≤ mixedCritExp B₁ B₂ ∧
      min (singleCritExp (B₁ ^ (prodCritExp B₁))) (mixedCritExp B₁ (B₁ ^ (prodCritExp B₁))) =
        prodCritExp B₁ := by
  obtain ⟨⟨hs₀_gt, hs₀_lt1⟩, hs₀_eq, _, _, _, _⟩ := prodCritExp_root_spec hB₁
  have hBs₀ : 1 < B₁ ^ (prodCritExp B₁) := Real.one_lt_rpow hB₁ (by linarith)
  have hB₂ : 1 < B₂ := hBs₀.trans_le hB₂_ge
  have hle1 : singleCritExp B₂ ≤ prodCritExp B₁ :=
    (singleCritExp_anti hBs₀ hB₂_ge).trans_eq (singleCritExp_rpow_prodCritExp hB₁)
  have hspec := mixedCritExp_root_spec hB₁ (zero_lt_one.trans hB₂)
    (one_le_mul_of_one_le_of_one_le hB₁.le hB₂.le)
  have hle2 : prodCritExp B₁ ≤ mixedCritExp B₁ B₂ := by
    rw [hspec.2.2.2.2.1 hs₀_gt, hs₀_eq]
    have hlog_ge : prodCritExp B₁ * Real.log B₁ ≤ Real.log B₂ := by
      have := Real.log_le_log (zero_lt_one.trans hBs₀) hB₂_ge
      rwa [Real.log_rpow (zero_lt_one.trans hB₁)] at this
    nlinarith
  refine ⟨hle1, hle2, ?_⟩
  rw [singleCritExp_rpow_prodCritExp hB₁, mixedCritExp_rpow_prodCritExp hB₁, min_self]

/-- Comparison bounds when `1 < B₁`, `1 < B₂`, and `B₂ ≤ B₁ ^ (prodCritExp B₁)`:
`mixedCritExp B₁ B₂ ≤ prodCritExp B₁`, `prodCritExp B₁ ≤ singleCritExp B₂`,
`min (singleCritExp B₂) (mixedCritExp B₁ B₂) = mixedCritExp B₁ B₂`, and
`mixedCritExp B₁ B₂ < 1`. -/
theorem mixedCritExp_le_singleCritExp_of_le {B₁ B₂ : ℝ} (hB₁ : 1 < B₁) (hB₂ : 1 < B₂)
    (hB₂_le : B₂ ≤ B₁ ^ (prodCritExp B₁)) :
    mixedCritExp B₁ B₂ ≤ prodCritExp B₁ ∧
      prodCritExp B₁ ≤ singleCritExp B₂ ∧
      min (singleCritExp B₂) (mixedCritExp B₁ B₂) = mixedCritExp B₁ B₂ ∧
      mixedCritExp B₁ B₂ < 1 := by
  obtain ⟨⟨hs₀_gt, hs₀_lt1⟩, hs₀_eq, _, _, _, _⟩ := prodCritExp_root_spec hB₁
  have hge1 : prodCritExp B₁ ≤ singleCritExp B₂ :=
    (singleCritExp_rpow_prodCritExp hB₁).symm.trans_le (singleCritExp_anti hB₂ hB₂_le)
  have hspec := mixedCritExp_root_spec hB₁ (zero_lt_one.trans hB₂)
    (one_le_mul_of_one_le_of_one_le hB₁.le hB₂.le)
  have hle2 : mixedCritExp B₁ B₂ ≤ prodCritExp B₁ := by
    rw [hspec.2.2.2.1 hs₀_gt, hs₀_eq]
    have hlog_le : Real.log B₂ ≤ prodCritExp B₁ * Real.log B₁ := by
      have := Real.log_le_log (zero_lt_one.trans hB₂) hB₂_le
      rwa [Real.log_rpow (zero_lt_one.trans hB₁)] at this
    nlinarith
  exact ⟨hle2, hge1, min_eq_right (hle2.trans hge1), hle2.trans_lt hs₀_lt1⟩

/-- Continuity of `singleCritExp` on `(1, ∞)`. -/
theorem continuousOn_singleCritExp : ContinuousOn singleCritExp (Set.Ioi 1) := by
  intro B₀ hB₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_order]
  obtain ⟨⟨hs₀_gt, _⟩, hs₀_eq, _, _, _, _⟩ := singleCritExp_root_spec hB₀
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · let r' := max ((1 / 2 + singleCritExp B₀) / 2) ((r + singleCritExp B₀) / 2)
    have hr'_gt : 1 / 2 < r' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hr'_lt : r' < singleCritExp B₀ := max_lt (by linarith) (by linarith)
    have hgap : r' * Real.log B₀ < basePressure r' := by
      have h1 := strictAntiOn_basePressure hr'_gt hs₀_gt hr'_lt
      have h2 : r' * Real.log B₀ < singleCritExp B₀ * Real.log B₀ :=
        mul_lt_mul_of_pos_right hr'_lt (Real.log_pos hB₀)
      linarith
    have hcont : ContinuousAt (fun B : ℝ ↦ r' * Real.log B) B₀ :=
      continuousAt_const.mul (Real.continuousAt_log (zero_lt_one.trans hB₀).ne')
    filter_upwards [Ioi_mem_nhds hB₀, hcont.eventually (gt_mem_nhds hgap)] with B hB hlt
    have hle := (singleCritExp_root_spec hB).2.2.2.2.1 hr'_gt |>.mpr hlt.le
    exact (lt_of_lt_of_le
      (by linarith : r < (r + singleCritExp B₀) / 2) (le_max_right _ _)).trans_le hle
  · let r' := (singleCritExp B₀ + r) / 2
    have hr'_gt : 1 / 2 < r' := by dsimp [r']; linarith
    have hr'_gt0 : singleCritExp B₀ < r' := by dsimp [r']; linarith
    have hgap : basePressure r' < r' * Real.log B₀ := by
      have h1 := strictAntiOn_basePressure hs₀_gt hr'_gt hr'_gt0
      have h2 : singleCritExp B₀ * Real.log B₀ < r' * Real.log B₀ :=
        mul_lt_mul_of_pos_right hr'_gt0 (Real.log_pos hB₀)
      linarith
    have hcont : ContinuousAt (fun B : ℝ ↦ r' * Real.log B) B₀ :=
      continuousAt_const.mul (Real.continuousAt_log (zero_lt_one.trans hB₀).ne')
    filter_upwards [Ioi_mem_nhds hB₀, hcont.eventually (lt_mem_nhds hgap)] with B hB hlt
    have hle := (singleCritExp_root_spec hB).2.2.2.1 hr'_gt |>.mpr hlt.le
    exact hle.trans_lt (by dsimp [r']; linarith)

/-- Continuity of `prodCritExp` on `(1, ∞)`. -/
theorem continuousOn_prodCritExp : ContinuousOn prodCritExp (Set.Ioi 1) := by
  intro B₀ hB₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_order]
  obtain ⟨⟨hs₀_gt, _⟩, hs₀_eq, _, _, _, _⟩ := prodCritExp_root_spec hB₀
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · let r' := max ((1 / 2 + prodCritExp B₀) / 2) ((r + prodCritExp B₀) / 2)
    have hr'_gt : 1 / 2 < r' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hr'_lt : r' < prodCritExp B₀ := max_lt (by linarith) (by linarith)
    have hgap : r' ^ 2 * Real.log B₀ < basePressure r' := by
      have h1 := strictAntiOn_basePressure hr'_gt hs₀_gt hr'_lt
      have hsq : r' ^ 2 < (prodCritExp B₀) ^ 2 := by nlinarith
      nlinarith [Real.log_pos hB₀]
    have hcont : ContinuousAt (fun B : ℝ ↦ r' ^ 2 * Real.log B) B₀ :=
      continuousAt_const.mul (Real.continuousAt_log (zero_lt_one.trans hB₀).ne')
    filter_upwards [Ioi_mem_nhds hB₀, hcont.eventually (gt_mem_nhds hgap)] with B hB hlt
    have hle := (prodCritExp_root_spec hB).2.2.2.2.1 hr'_gt |>.mpr hlt.le
    exact (lt_of_lt_of_le
      (by linarith : r < (r + prodCritExp B₀) / 2) (le_max_right _ _)).trans_le hle
  · let r' := (prodCritExp B₀ + r) / 2
    have hr'_gt : 1 / 2 < r' := by dsimp [r']; linarith
    have hr'_gt0 : prodCritExp B₀ < r' := by dsimp [r']; linarith
    have hgap : basePressure r' < r' ^ 2 * Real.log B₀ := by
      have h1 := strictAntiOn_basePressure hs₀_gt hr'_gt hr'_gt0
      have hsq : (prodCritExp B₀) ^ 2 < r' ^ 2 := by nlinarith
      nlinarith [Real.log_pos hB₀]
    have hcont : ContinuousAt (fun B : ℝ ↦ r' ^ 2 * Real.log B) B₀ :=
      continuousAt_const.mul (Real.continuousAt_log (zero_lt_one.trans hB₀).ne')
    filter_upwards [Ioi_mem_nhds hB₀, hcont.eventually (lt_mem_nhds hgap)] with B hB hlt
    have hle := (prodCritExp_root_spec hB).2.2.2.1 hr'_gt |>.mpr hlt.le
    exact hle.trans_lt (by dsimp [r']; linarith)

/-- Continuity of `(B₁, B₂) ↦ mixedCritExp B₁ B₂` on `(1, ∞) × (1, ∞)`. -/
theorem continuousOn_mixedCritExp :
    ContinuousOn (fun p : ℝ × ℝ ↦ mixedCritExp p.1 p.2) (Set.Ioi 1 ×ˢ Set.Ioi 1) := by
  rintro ⟨B₁0, B₂0⟩ ⟨hB₁0, hB₂0⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_order]
  have hspec0 := mixedCritExp_root_spec hB₁0 (zero_lt_one.trans hB₂0)
    (one_le_mul_of_one_le_of_one_le hB₁0.le hB₂0.le)
  obtain ⟨⟨hs₀_gt, _⟩, hs₀_eq, _, _, _, _⟩ := hspec0
  have hlog0 : 0 < Real.log B₁0 + Real.log B₂0 :=
    add_pos (Real.log_pos hB₁0) (Real.log_pos hB₂0)
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · let r' := max ((1 / 2 + mixedCritExp B₁0 B₂0) / 2) ((r + mixedCritExp B₁0 B₂0) / 2)
    have hr'_gt : 1 / 2 < r' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hr'_lt : r' < mixedCritExp B₁0 B₂0 := max_lt (by linarith) (by linarith)
    have hgap : r' * Real.log B₁0 - (1 - r') * Real.log B₂0 < basePressure r' := by
      have h1 := strictAntiOn_basePressure hr'_gt hs₀_gt hr'_lt
      nlinarith
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ r' * Real.log p.1 - (1 - r') * Real.log p.2)
        (B₁0, B₂0) :=
      (continuousAt_const.mul
        ((Real.continuousAt_log (zero_lt_one.trans hB₁0).ne').comp continuousAt_fst)).sub
        (continuousAt_const.mul
          ((Real.continuousAt_log (zero_lt_one.trans hB₂0).ne').comp continuousAt_snd))
    filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hB₁0, hB₂0⟩,
      hcont.eventually (gt_mem_nhds hgap)] with p ⟨hB₁, hB₂⟩ hlt
    have hspec := mixedCritExp_root_spec hB₁ (zero_lt_one.trans hB₂)
      (one_le_mul_of_one_le_of_one_le hB₁.le hB₂.le)
    have hle := hspec.2.2.2.2.1 hr'_gt |>.mpr hlt.le
    exact (lt_of_lt_of_le
      (by linarith : r < (r + mixedCritExp B₁0 B₂0) / 2) (le_max_right _ _)).trans_le hle
  · let r' := (mixedCritExp B₁0 B₂0 + r) / 2
    have hr'_gt : 1 / 2 < r' := by dsimp [r']; linarith
    have hr'_gt0 : mixedCritExp B₁0 B₂0 < r' := by dsimp [r']; linarith
    have hgap : basePressure r' < r' * Real.log B₁0 - (1 - r') * Real.log B₂0 := by
      have h1 := strictAntiOn_basePressure hs₀_gt hr'_gt hr'_gt0
      nlinarith
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ r' * Real.log p.1 - (1 - r') * Real.log p.2)
        (B₁0, B₂0) :=
      (continuousAt_const.mul
        ((Real.continuousAt_log (zero_lt_one.trans hB₁0).ne').comp continuousAt_fst)).sub
        (continuousAt_const.mul
          ((Real.continuousAt_log (zero_lt_one.trans hB₂0).ne').comp continuousAt_snd))
    filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hB₁0, hB₂0⟩,
      hcont.eventually (lt_mem_nhds hgap)] with p ⟨hB₁, hB₂⟩ hlt
    have hspec := mixedCritExp_root_spec hB₁ (zero_lt_one.trans hB₂)
      (one_le_mul_of_one_le_of_one_le hB₁.le hB₂.le)
    have hle := hspec.2.2.2.1 hr'_gt |>.mpr hlt.le
    exact hle.trans_lt (by dsimp [r']; linarith)

/-- Right-hand boundary limit `singleCritExp B → 1` as `B → 1⁺`. -/
theorem tendsto_singleCritExp_nhdsGT_one : Tendsto singleCritExp (𝓝[>] 1) (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · let r' := max (3 / 4) ((r + 1) / 2)
    have hr'_gt : 1 / 2 < r' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr'_lt1 : r' < 1 := max_lt (by norm_num) (by linarith)
    have hpos : 0 < basePressure r' := by
      have h := strictAntiOn_basePressure hr'_gt (by norm_num : (1 / 2 : ℝ) < 1) hr'_lt1
      rwa [basePressure_one] at h
    have hcont : ContinuousAt (fun B : ℝ ↦ r' * Real.log B) 1 :=
      continuousAt_const.mul (Real.continuousAt_log one_ne_zero)
    have h0 : r' * Real.log 1 < basePressure r' := by simpa using hpos
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hcont.eventually (gt_mem_nhds h0))] with B hB hlt
    have hle := (singleCritExp_root_spec hB).2.2.2.2.1 hr'_gt |>.mpr hlt.le
    exact (lt_of_lt_of_le (by linarith : r < (r + 1) / 2) (le_max_right _ _)).trans_le hle
  · filter_upwards [self_mem_nhdsWithin] with B hB
    exact (singleCritExp_lt_one hB).trans hr

/-- Asymptotic boundary limit `singleCritExp B → 1 / 2` as `B → ∞`. -/
theorem tendsto_singleCritExp_atTop : Tendsto singleCritExp atTop (𝓝 (1 / 2)) := by
  rw [tendsto_order]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    exact hr.trans (half_lt_singleCritExp hB)
  · let r' := (1 / 2 + r) / 2
    have hr'_gt : 1 / 2 < r' := by dsimp [r']; linarith
    have hr'_pos : 0 < r' := by linarith
    have htend : Tendsto (fun B : ℝ ↦ r' * Real.log B) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop hr'_pos
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (Filter.tendsto_atTop.mp htend) (basePressure r')] with B hB hge
    have hle := (singleCritExp_root_spec hB).2.2.2.1 hr'_gt |>.mpr hge
    exact hle.trans_lt (by dsimp [r']; linarith)

/-- Boundary limit `prodCritExp B → 1` as `B → 1⁺`. -/
theorem tendsto_prodCritExp_nhdsGT_one : Tendsto prodCritExp (𝓝[>] 1) (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      (tendsto_order.mp tendsto_singleCritExp_nhdsGT_one).1 r hr] with B hB hgt
    have hs₀ := half_lt_prodCritExp_and_lt_one hB
    have hBs₀_gt : 1 < B ^ (prodCritExp B) := Real.one_lt_rpow hB (by linarith)
    have hBs₀_le : B ^ (prodCritExp B) ≤ B :=
      (Real.rpow_le_rpow_of_exponent_le hB.le hs₀.2.le).trans_eq (Real.rpow_one B)
    exact hgt.trans_le ((singleCritExp_anti hBs₀_gt hBs₀_le).trans_eq
      (singleCritExp_rpow_prodCritExp hB))
  · filter_upwards [self_mem_nhdsWithin] with B hB
    exact (prodCritExp_lt_one hB).trans hr

/-- Boundary limit `prodCritExp B → 1 / 2` as `B → ∞`. -/
theorem tendsto_prodCritExp_atTop : Tendsto prodCritExp atTop (𝓝 (1 / 2)) := by
  rw [tendsto_order]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    exact hr.trans (half_lt_prodCritExp hB)
  · let r' := (1 / 2 + r) / 2
    have hr'_gt : 1 / 2 < r' := by dsimp [r']; linarith
    have hr'_pos : 0 < r' ^ 2 := sq_pos_of_pos (by linarith)
    have htend : Tendsto (fun B : ℝ ↦ r' ^ 2 * Real.log B) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop hr'_pos
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (Filter.tendsto_atTop.mp htend) (basePressure r')] with B hB hge
    have hle := (prodCritExp_root_spec hB).2.2.2.1 hr'_gt |>.mpr hge
    exact hle.trans_lt (by dsimp [r']; linarith)

end FullCritExponents

end Papers.arxiv_2208_09091
