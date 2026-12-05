module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2209_00100.ClassicalExistence
public import Papers.arxiv_2209_00100.FullSystemLpCompactness

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Jump-Time Threshold, 1D Jump Integration, and Initial-Data Witness for Theorem 2

Helper lemmas for the singular limit theorem (`\label{th:diff}`, Section 3, lines 496--532 of
`arXiv:2209.00100`):

- `exists_jumpTime_of_shift_mono_integral`: 1D Lebesgue differentiation + convexity argument showing
  that a measurable $\{0, 1\}$-valued function on $(0, \infty)$ whose interval integrals are
  non-decreasing under positive time shifts jumps once from $0$ to $1$ at a threshold $\tau \in
  [0, \infty]$.
- `fullLimitJumpTime`, `measurable_fullLimitJumpTime`: definition and measurability of the
  space-dependent jump time $\tau(x) = \sup\{t > 0 : \int_0^t |\ln v^0(x) - w(s, x)|\,ds = 0\}$.
- `integral_jump_deriv_eq`: 1D integration by parts against $\partial_t \chi(t, x)$ across $t =
  \tau(x)$, producing the Dirac amplitude $(\ln v^0(x) - \ln v^0_-(x))\,\chi(\tau(x), x)$.
- `exists_fullSystemLimitWitness`: explicit smooth $L^1(\mathbb{R})$ crossing-regime initial-data
  family ($\mu = 2$, $C_0 = 8$, `witnessV0` crossing $\mu = 2$ at $x = 0$) satisfying
  `IsFullInitAssump`, $L^1_{\mathrm{loc}}$ convergence, and global `IsDiffSol` existence.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`),
Section 3 (`\label{th:diff}`, lines 305--312, and `Convergence as \varepsilon \to 0`, lines
521--530).

## Formalization notes

None (uses the time-decreasing jump direction $w = w^0$ for $t < \tau(x)$ and $w = w^0_-$ for
$t > \tau(x)$).
-/

public section

namespace Papers.arxiv_2209_00100

open Filter Function IsUnifLocDoublingMeasure MeasureTheory Metric Set Topology
open scoped ENNReal Interval NNReal Topology

noncomputable section

/-! ### 1D jump-threshold lemma via Vitali differentiation and convexity -/

private lemma integral_shift_mono_convex_slope {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bin : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), g s = 0 ∨ g s = 1)
    (hg_mono : ∀ (a b h : ℚ), 0 ≤ a → a < b → 0 < h →
      ∫ s in (a : ℝ)..(b : ℝ), g s ≤ ∫ s in ((a : ℝ) + (h : ℝ))..((b : ℝ) + (h : ℝ)), g s) :
    let g₀ : ℝ → ℝ := fun s ↦ if 0 < s then g s else 0
    let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g₀ s
    Measurable g₀ ∧
    (∀ᵐ s ∂volume, 0 ≤ g₀ s ∧ g₀ s ≤ 1) ∧
    LocallyIntegrable g₀ volume ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → ∫ s in a..b, g₀ s = ∫ s in a..b, g s) ∧
    F 0 = 0 ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → F b - F a = ∫ s in a..b, g₀ s) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → F a ≤ F b) ∧
    (∀ a b c : ℝ, 0 ≤ a → a < b → b < c →
      (F b - F a) / (b - a) ≤ (F c - F b) / (c - b)) := by
  intro g₀ F
  have hg₀_meas : Measurable g₀ := Measurable.ite measurableSet_Ioi hg_meas measurable_const
  have hg₀_ae_bd : ∀ᵐ s ∂volume, 0 ≤ g₀ s ∧ g₀ s ≤ 1 := by
    rw [ae_iff] at hg_bin ⊢
    rw [Measure.restrict_apply' measurableSet_Ioi] at hg_bin
    refine measure_mono_null (fun s hs ↦ ?_) hg_bin
    simp only [Set.mem_ofPred_eq, not_and_or, not_le, mem_inter_iff, mem_Ioi] at hs ⊢
    by_cases hs0 : 0 < s
    · refine ⟨fun hbin ↦ ?_, hs0⟩
      rcases hbin with h0 | h1
      · simp [g₀, hs0, h0] at hs; linarith
      · simp [g₀, hs0, h1] at hs; linarith
    · exfalso; simp [g₀, hs0] at hs; linarith
  have hg₀_loc : LocallyIntegrable g₀ volume := by
    intro x
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
    exact IntegrableOn.of_bound (isCompact_closedBall x 1).measure_lt_top
      hg₀_meas.aestronglyMeasurable 1 (ae_restrict_of_ae (hg₀_ae_bd.mono fun s hs ↦
        (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)))
  have hg₀_int_Ioc : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∫ s in a..b, g₀ s = ∫ s in a..b, g s := by
    intro a b ha hab
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [g₀, ha.trans_lt hs.1]
  have hF_zero : F 0 = 0 := intervalIntegral.integral_same
  have hF_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → F b - F a = ∫ s in a..b, g₀ s := by
    intro a b ha hab
    dsimp only [F]
    have hi1 : IntervalIntegrable g₀ volume 0 a :=
      (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top hg₀_meas.aestronglyMeasurable 1
        (ae_restrict_of_ae (hg₀_ae_bd.mono fun s hs ↦
          (Real.norm_eq_abs _).trans_le
            (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)))).intervalIntegrable
    have hi2 : IntervalIntegrable g₀ volume a b :=
      (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top hg₀_meas.aestronglyMeasurable 1
        (ae_restrict_of_ae (hg₀_ae_bd.mono fun s hs ↦
          (Real.norm_eq_abs _).trans_le
            (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)))).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    ring
  have hF_mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → F a ≤ F b := by
    intro a b ha hab
    rw [← sub_nonneg, hF_sub a b ha hab, intervalIntegral.integral_of_le hab]
    exact setIntegral_nonneg_ae measurableSet_Ioc (hg₀_ae_bd.mono fun s hs _ ↦ hs.1)
  have hF_lip : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |F y - F x| ≤ |y - x| := by
    intro x y hx hy
    wlog hxy : x ≤ y generalizing x y
    · rw [abs_sub_comm (F y), abs_sub_comm y]
      exact this y x hy hx (not_le.mp hxy).le
    rw [hF_sub x y hx hxy, intervalIntegral.integral_of_le hxy, abs_of_nonneg (sub_nonneg.mpr hxy)]
    have hi : IntegrableOn g₀ (Ioc x y) volume :=
      IntegrableOn.of_bound measure_Ioc_lt_top hg₀_meas.aestronglyMeasurable 1
        (ae_restrict_of_ae (hg₀_ae_bd.mono fun s hs ↦
          (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)))
    calc |∫ s in Ioc x y, g₀ s| ≤ ∫ s in Ioc x y, ‖g₀ s‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ _ in Ioc x y, (1 : ℝ) := setIntegral_mono_ae hi.norm
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hg₀_ae_bd.mono fun s hs ↦
            (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩))
      _ = y - x := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hxy]
  have hF_shift_real : ∀ a b h : ℝ, 0 ≤ a → a ≤ b → 0 ≤ h →
      F b - F a ≤ F (b + h) - F (a + h) := by
    intro a b h ha hab hh
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp
    rcases eq_or_lt_of_le hh with rfl | hh_pos
    · simp
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (ε / 8) (min ((b - a) / 3) (h / 2))
    have hδ : 0 < δ := by positivity
    obtain ⟨qa, hqa_ge, hqa_lt⟩ := exists_rat_btwn (show a < a + δ by linarith)
    obtain ⟨qb, hqb_gt, hqb_le⟩ := exists_rat_btwn (show b - δ < b by linarith)
    obtain ⟨qh, hqh_gt, hqh_le⟩ := exists_rat_btwn (show h - δ < h by linarith)
    have hqa_nn : (0 : ℚ) ≤ qa := by exact_mod_cast ha.trans hqa_ge.le
    have hqab : qa < qb := by
      have h1 : (qa : ℝ) < (qb : ℝ) := by
        have : δ ≤ (b - a) / 3 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      exact_mod_cast h1
    have hqh_pos : (0 : ℚ) < qh := by
      have h1 : (0 : ℝ) < (qh : ℝ) := by
        have : δ ≤ h / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      exact_mod_cast h1
    have hrat := hg_mono qa qb qh hqa_nn hqab hqh_pos
    have hqa0 : (0 : ℝ) ≤ (qa : ℝ) := by exact_mod_cast hqa_nn
    have hqb0 : (0 : ℝ) ≤ (qb : ℝ) := hqa0.trans (by exact_mod_cast hqab.le)
    have hqh0 : (0 : ℝ) ≤ (qh : ℝ) := by exact_mod_cast hqh_pos.le
    have hqab_r : (qa : ℝ) ≤ (qb : ℝ) := by exact_mod_cast hqab.le
    have hqabh : (qa : ℝ) + (qh : ℝ) ≤ (qb : ℝ) + (qh : ℝ) := by linarith only [hqab_r]
    rw [← hg₀_int_Ioc _ _ hqa0 hqab_r,
      ← hg₀_int_Ioc _ _ (add_nonneg hqa0 hqh0) hqabh,
      ← hF_sub _ _ hqa0 hqab_r,
      ← hF_sub _ _ (add_nonneg hqa0 hqh0) hqabh] at hrat
    have hd1 : |F b - F (qb : ℝ)| ≤ δ :=
      (hF_lip (qb : ℝ) b hqb0 (ha.trans hab)).trans
        (by rw [abs_of_nonneg (by linarith only [hqb_le])]; linarith only [hqb_gt])
    have hd2 : |F (qa : ℝ) - F a| ≤ δ :=
      (hF_lip a (qa : ℝ) ha hqa0).trans
        (by rw [abs_of_nonneg (by linarith only [hqa_ge])]; linarith only [hqa_lt])
    have hd3 : |F ((qb : ℝ) + (qh : ℝ)) - F (b + h)| ≤ 2 * δ :=
      (hF_lip (b + h) ((qb : ℝ) + (qh : ℝ)) (by linarith) (by linarith)).trans
        (by rw [abs_sub_comm, abs_of_nonneg (by linarith only [hqb_le, hqh_le])]
            linarith only [hqb_gt, hqh_gt])
    have hd4 : |F (a + h) - F ((qa : ℝ) + (qh : ℝ))| ≤ 2 * δ :=
      (hF_lip ((qa : ℝ) + (qh : ℝ)) (a + h) (by linarith) (by linarith)).trans
        (abs_le.mpr ⟨by linarith only [hqa_lt, hqh_le, hδ], by linarith only [hqa_ge, hqh_gt, hδ]⟩)
    have hδ_eps : δ ≤ ε / 8 := min_le_left _ _
    linarith [(abs_le.mp hd1).2, (abs_le.mp hd2).2, (abs_le.mp hd3).2, (abs_le.mp hd4).2]
  have hrat_slope : ∀ (qa qb qc : ℚ), 0 ≤ qa → qa < qb → qb < qc →
      (F (qb : ℝ) - F (qa : ℝ)) / ((qb : ℝ) - (qa : ℝ)) ≤
        (F (qc : ℝ) - F (qb : ℝ)) / ((qc : ℝ) - (qb : ℝ)) := by
    intro qa qb qc hqa hqab hqbc
    let D : ℕ := qa.den * qb.den * qc.den
    have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos qa.pos qb.pos) qc.pos
    let δ : ℝ := 1 / (D : ℝ)
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hqa_repr : (qa : ℝ) = ((qa.num * (qb.den * qc.den : ℕ) : ℤ) : ℝ) * δ := by
      rw [Rat.cast_def]; dsimp only [δ, D]; push_cast
      have h1 : (qa.den : ℝ) ≠ 0 := by positivity
      have h2 : (qb.den : ℝ) ≠ 0 := by positivity
      have h3 : (qc.den : ℝ) ≠ 0 := by positivity
      field_simp
    have hqb_repr : (qb : ℝ) = ((qb.num * (qa.den * qc.den : ℕ) : ℤ) : ℝ) * δ := by
      rw [Rat.cast_def]; dsimp only [δ, D]; push_cast
      have h1 : (qa.den : ℝ) ≠ 0 := by positivity
      have h2 : (qb.den : ℝ) ≠ 0 := by positivity
      have h3 : (qc.den : ℝ) ≠ 0 := by positivity
      field_simp
    have hqc_repr : (qc : ℝ) = ((qc.num * (qa.den * qb.den : ℕ) : ℤ) : ℝ) * δ := by
      rw [Rat.cast_def]; dsimp only [δ, D]; push_cast
      have h1 : (qa.den : ℝ) ≠ 0 := by positivity
      have h2 : (qb.den : ℝ) ≠ 0 := by positivity
      have h3 : (qc.den : ℝ) ≠ 0 := by positivity
      field_simp
    let m_int : ℤ := qb.num * (qa.den * qc.den : ℕ) - qa.num * (qb.den * qc.den : ℕ)
    let n_int : ℤ := qc.num * (qa.den * qb.den : ℕ) - qb.num * (qa.den * qc.den : ℕ)
    have hm_pos : (0 : ℤ) < m_int := by
      have hlt : (qa : ℝ) < (qb : ℝ) := by exact_mod_cast hqab
      rw [hqa_repr, hqb_repr] at hlt
      push_cast at hlt
      have hm_r : (0 : ℝ) < (m_int : ℝ) := by
        have hsub : (0 : ℝ) < (m_int : ℝ) * δ := by
          have hm_cast : (m_int : ℝ) = (qb.num : ℝ) * ((qa.den : ℝ) * (qc.den : ℝ)) -
              (qa.num : ℝ) * ((qb.den : ℝ) * (qc.den : ℝ)) := by
            dsimp only [m_int]; push_cast; ring
          rw [hm_cast, sub_mul]; linarith only [hlt]
        exact pos_of_mul_pos_left hsub hδ_pos.le
      exact_mod_cast hm_r
    have hn_pos : (0 : ℤ) < n_int := by
      have hlt : (qb : ℝ) < (qc : ℝ) := by exact_mod_cast hqbc
      rw [hqb_repr, hqc_repr] at hlt
      push_cast at hlt
      have hn_r : (0 : ℝ) < (n_int : ℝ) := by
        have hsub : (0 : ℝ) < (n_int : ℝ) * δ := by
          have hn_cast : (n_int : ℝ) = (qc.num : ℝ) * ((qa.den : ℝ) * (qb.den : ℝ)) -
              (qb.num : ℝ) * ((qa.den : ℝ) * (qc.den : ℝ)) := by
            dsimp only [n_int]; push_cast; ring
          rw [hn_cast, sub_mul]; linarith only [hlt]
        exact pos_of_mul_pos_left hsub hδ_pos.le
      exact_mod_cast hn_r
    let m : ℕ := m_int.toNat
    let n : ℕ := n_int.toNat
    have hm0 : 0 < m := Int.pos_iff_toNat_pos.mp hm_pos
    have hn0 : 0 < n := Int.pos_iff_toNat_pos.mp hn_pos
    have hqb_eq : (qb : ℝ) = (qa : ℝ) + (m : ℝ) * δ := by
      have hm_cast : (m : ℝ) = (m_int : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_pos.le
      rw [hm_cast, hqa_repr, hqb_repr]; dsimp only [m_int]; push_cast; ring
    have hqc_eq : (qc : ℝ) = (qa : ℝ) + ((m + n : ℕ) : ℝ) * δ := by
      have hn_cast : (n : ℝ) = (n_int : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn_pos.le
      push_cast; rw [add_mul, ← add_assoc, ← hqb_eq, hn_cast, hqb_repr, hqc_repr]
      dsimp only [n_int]; push_cast; ring
    let d : ℕ → ℝ := fun k ↦
      F ((qa : ℝ) + ((k + 1 : ℕ) : ℝ) * δ) - F ((qa : ℝ) + (k : ℝ) * δ)
    have hd_mono : Monotone d := by
      intro i j hij
      induction hij with
      | refl => exact le_rfl
      | @step m' hle ih =>
        refine ih.trans ?_
        dsimp only [d]
        have hqa_r : (0 : ℝ) ≤ (qa : ℝ) := by exact_mod_cast hqa
        have h1 := hF_shift_real ((qa : ℝ) + (m' : ℝ) * δ)
          ((qa : ℝ) + ((m' + 1 : ℕ) : ℝ) * δ) δ
          (by positivity)
          (by push_cast; nlinarith) hδ_pos.le
        convert h1 using 2 <;> (push_cast; ring)
    have hsum1 : F (qb : ℝ) - F (qa : ℝ) = ∑ k ∈ Finset.range m, d k := by
      rw [hqb_eq]
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]; dsimp only [d]; push_cast; ring
    have hsum2 : F (qc : ℝ) - F (qb : ℝ) = ∑ j ∈ Finset.range n, d (m + j) := by
      rw [hqc_eq, hqb_eq]
      induction n with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, ← ih]; dsimp only [d]; push_cast; ring
    have hle_m : F (qb : ℝ) - F (qa : ℝ) ≤ (m : ℝ) * d m := by
      rw [hsum1]
      calc ∑ k ∈ Finset.range m, d k ≤ ∑ _ ∈ Finset.range m, d m :=
            Finset.sum_le_sum fun k hk ↦ hd_mono (Finset.mem_range.mp hk).le
        _ = (m : ℝ) * d m := by simp [nsmul_eq_mul]
    have hge_n : (n : ℝ) * d m ≤ F (qc : ℝ) - F (qb : ℝ) := by
      rw [hsum2]
      calc (n : ℝ) * d m = ∑ _ ∈ Finset.range n, d m := by simp [nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range n, d (m + j) :=
            Finset.sum_le_sum fun j _ ↦ hd_mono (Nat.le_add_right m j)
    have hcross : (n : ℝ) * (F (qb : ℝ) - F (qa : ℝ)) ≤ (m : ℝ) * (F (qc : ℝ) - F (qb : ℝ)) := by
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity, show (0 : ℝ) ≤ (n : ℝ) by positivity]
    have hba_eq : (qb : ℝ) - (qa : ℝ) = (m : ℝ) * δ := by linarith
    have hcb_eq : (qc : ℝ) - (qb : ℝ) = (n : ℝ) * δ := by
      rw [hqc_eq, hqb_eq]; push_cast; ring
    rw [hba_eq, hcb_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hcross, hδ_pos]
  have hF_slope : ∀ a b c : ℝ, 0 ≤ a → a < b → b < c →
      (F b - F a) / (b - a) ≤ (F c - F b) / (c - b) := by
    intro a b c ha hab hbc
    rw [div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let M : ℝ := (c - a) + 2
    have hM_pos : 0 < M := by dsimp only [M]; linarith
    let η : ℝ := min (ε / (12 * M)) (min ((b - a) / 3) ((c - b) / 3))
    have hη : 0 < η := by positivity
    obtain ⟨qa, hqa_ge, hqa_lt⟩ := exists_rat_btwn (show a < a + η by linarith)
    obtain ⟨qb, hqb_gt, hqb_lt⟩ := exists_rat_btwn (show b - η < b by linarith)
    obtain ⟨qc, hqc_gt, hqc_lt⟩ := exists_rat_btwn (show c - η < c by linarith)
    have hqa_nn : (0 : ℚ) ≤ qa := by exact_mod_cast ha.trans hqa_ge.le
    have hη1 : η ≤ (b - a) / 3 := (min_le_right _ _).trans (min_le_left _ _)
    have hη2 : η ≤ (c - b) / 3 := (min_le_right _ _).trans (min_le_right _ _)
    have hqab : qa < qb := by
      have : (qa : ℝ) < (qb : ℝ) := by linarith
      exact_mod_cast this
    have hqbc : qb < qc := by
      have : (qb : ℝ) < (qc : ℝ) := by linarith
      exact_mod_cast this
    have hqa0 : (0 : ℝ) ≤ (qa : ℝ) := by exact_mod_cast hqa_nn
    have hqb0 : (0 : ℝ) ≤ (qb : ℝ) := hqa0.trans (by exact_mod_cast hqab.le)
    have hqc0 : (0 : ℝ) ≤ (qc : ℝ) := hqb0.trans (by exact_mod_cast hqbc.le)
    have hcross_q : (F (qb : ℝ) - F (qa : ℝ)) * ((qc : ℝ) - (qb : ℝ)) ≤
        (F (qc : ℝ) - F (qb : ℝ)) * ((qb : ℝ) - (qa : ℝ)) := by
      have hq := hrat_slope qa qb qc hqa_nn hqab hqbc
      rwa [div_le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hqab))
        (sub_pos.mpr (by exact_mod_cast hqbc))] at hq
    have hFba_nn : 0 ≤ F b - F a := sub_nonneg.mpr (hF_mono a b ha hab.le)
    have hFba_le : F b - F a ≤ M := by
      have h1 := (abs_le.mp (hF_lip a b ha (ha.trans hab.le))).2
      rw [abs_of_nonneg (sub_nonneg.mpr hab.le)] at h1
      dsimp only [M]; linarith
    have hFqcb_nn : 0 ≤ F (qc : ℝ) - F (qb : ℝ) :=
      sub_nonneg.mpr (hF_mono (qb : ℝ) (qc : ℝ) hqb0 (by exact_mod_cast hqbc.le))
    have hFqcb_le : F (qc : ℝ) - F (qb : ℝ) ≤ M := by
      have h1 := (abs_le.mp (hF_lip (qb : ℝ) (qc : ℝ) hqb0 hqc0)).2
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hqbc.le))] at h1
      dsimp only [M]; linarith
    have hd_Fb : |F b - F (qb : ℝ)| ≤ η :=
      (hF_lip (qb : ℝ) b hqb0 (ha.trans hab.le)).trans
        (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hd_Fa : |F (qa : ℝ) - F a| ≤ η :=
      (hF_lip a (qa : ℝ) ha hqa0).trans (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hd_Fc : |F (qc : ℝ) - F c| ≤ η :=
      (hF_lip c (qc : ℝ) (ha.trans (hab.trans hbc).le) hqc0).trans
        (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
    have h1 : (F b - F a) * (c - b) ≤ (F b - F a) * ((qc : ℝ) - (qb : ℝ)) + 2 * M * η := by
      nlinarith [show c - b ≤ ((qc : ℝ) - (qb : ℝ)) + 2 * η by linarith]
    have h2 : (F b - F a) * ((qc : ℝ) - (qb : ℝ)) ≤
        (F (qb : ℝ) - F (qa : ℝ)) * ((qc : ℝ) - (qb : ℝ)) + 2 * M * η := by
      have hdiff : F b - F a ≤ (F (qb : ℝ) - F (qa : ℝ)) + 2 * η := by
        linarith [(abs_le.mp hd_Fb).2, (abs_le.mp hd_Fa).2]
      have hqcb_pos : 0 ≤ (qc : ℝ) - (qb : ℝ) := by linarith
      have hqcb_le : (qc : ℝ) - (qb : ℝ) ≤ M := by dsimp only [M]; linarith
      nlinarith
    have h3 : (F (qc : ℝ) - F (qb : ℝ)) * ((qb : ℝ) - (qa : ℝ)) ≤
        (F (qc : ℝ) - F (qb : ℝ)) * (b - a) + 2 * M * η := by
      nlinarith [show (qb : ℝ) - (qa : ℝ) ≤ (b - a) + 2 * η by linarith]
    have h4 : (F (qc : ℝ) - F (qb : ℝ)) * (b - a) ≤
        (F c - F b) * (b - a) + 2 * M * η := by
      have hdiff : F (qc : ℝ) - F (qb : ℝ) ≤ (F c - F b) + 2 * η := by
        linarith [(abs_le.mp hd_Fc).2, (abs_le.mp hd_Fb).2]
      have hba_pos : 0 ≤ b - a := by linarith
      have hba_le : b - a ≤ M := by dsimp only [M]; linarith
      nlinarith
    have hη_eps : η ≤ ε / (12 * M) := min_le_left _ _
    have h8M : 8 * M * η ≤ ε := by
      rw [le_div_iff₀ (by positivity)] at hη_eps
      have h4M : 0 ≤ 4 * M * η := by positivity
      linarith only [hη_eps, h4M]
    linarith only [hcross_q, h1, h2, h3, h4, h8M]
  exact ⟨hg₀_meas, hg₀_ae_bd, hg₀_loc, hg₀_int_Ioc, hF_zero, hF_sub, hF_mono, hF_slope⟩

/-- A measurable $\{0, 1\}$-valued function `g` on $(0, \infty)$ whose rational interval integrals
are non-decreasing under positive shifts jumps once from `0` to `1` at the threshold
`τ = sSup { ENNReal.ofReal t | t > 0 ∧ ∫ s in (0 : ℝ)..t, g s = 0 }`. -/
lemma exists_jumpTime_of_shift_mono_integral {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bin : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), g s = 0 ∨ g s = 1)
    (hg_mono : ∀ (a b h : ℚ), 0 ≤ a → a < b → 0 < h →
      ∫ s in (a : ℝ)..(b : ℝ), g s ≤ ∫ s in ((a : ℝ) + (h : ℝ))..((b : ℝ) + (h : ℝ)), g s) :
    let τ : ℝ≥0∞ :=
      sSup { z : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ z = ENNReal.ofReal t ∧ ∫ s in (0 : ℝ)..t, g s = 0 }
    (∀ t : ℝ, 0 < t → ENNReal.ofReal t < τ → ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), g s = 0) ∧
    (∀ t : ℝ, τ < ENNReal.ofReal t → ∀ᵐ s ∂(volume.restrict (Ioo τ.toReal t)), g s = 1) := by
  intro τ
  let g₀ : ℝ → ℝ := fun s ↦ if 0 < s then g s else 0
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g₀ s
  obtain ⟨hg₀_meas, hg₀_ae_bd, hg₀_loc, hg₀_int_Ioc, hF_zero, hF_sub, hF_mono, hF_slope⟩ :=
    integral_shift_mono_convex_slope hg_meas hg_bin hg_mono
  -- Lebesgue differentiation points of g₀ on (0, ∞)
  have hleb := (vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average hg₀_loc
  have hgood_ae : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      (g s = 0 ∨ g s = 1) ∧
      Tendsto (fun y ↦ (y - s)⁻¹ * (F y - F s)) (𝓝[>] s) (𝓝 (g s)) := by
    have hleb_ioi : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
        Tendsto (fun a ↦ ⨍ r in a, g₀ r ∂volume)
          ((vitaliFamily (volume : Measure ℝ) 1).filterAt s) (𝓝 (g₀ s)) :=
      ae_mono Measure.restrict_le_self hleb
    filter_upwards [hg_bin, hleb_ioi, ae_restrict_mem measurableSet_Ioi] with s hs_bin hs_leb hs0
    refine ⟨hs_bin, ?_⟩
    have hcomp := hs_leb.comp (Real.tendsto_Icc_vitaliFamily_right s)
    have hg₀_s : g₀ s = g s := by simp [g₀, show 0 < s from hs0]
    rw [hg₀_s] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : s < y)
    dsimp only [Function.comp_apply]
    rw [setAverage_eq, Real.volume_real_Icc_of_le hy.le, smul_eq_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.le,
      ← hF_sub s y hs0.le hy.le]
  refine ⟨?_, ?_⟩
  · intro t ht hlt
    rw [lt_sSup_iff] at hlt
    obtain ⟨z, ⟨t', ht', rfl, hint_t'⟩, hlt'⟩ := hlt
    have htt' : t < t' := (ENNReal.ofReal_lt_ofReal_iff ht').mp hlt'
    have hFt' : F t' = 0 := by
      dsimp only [F]; rwa [hg₀_int_Ioc 0 t' le_rfl ht'.le]
    have hFt : F t = 0 := le_antisymm (hFt' ▸ hF_mono t t' ht.le htt'.le)
      (hF_zero ▸ hF_mono 0 t le_rfl ht.le)
    have hint_ioo : ∫ s in Ioo 0 t, g₀ s = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
      exact hFt
    have h0_ae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_ae (hg₀_ae_bd.mono fun s hs ↦ hs.1))
      (hg₀_loc.integrableOn_isCompact isCompact_Icc |>.mono_set Ioo_subset_Icc_self)).mp hint_ioo
    filter_upwards [h0_ae, ae_restrict_mem measurableSet_Ioo] with s hs0 hs_mem
    simp only [Pi.zero_apply, hs_mem.1, ↓reduceIte] at hs0
    exact hs0
  · intro t hlt
    have ht : 0 < t := by
      by_contra hle
      rw [ENNReal.ofReal_of_nonpos (not_lt.mp hle)] at hlt
      exact not_lt_zero hlt
    have hτ_ne_top : τ ≠ ⊤ := ne_top_of_lt hlt
    have hτ_lt_t : τ.toReal < t := by
      have h1 : ENNReal.ofReal τ.toReal < ENNReal.ofReal t := by
        rwa [ENNReal.ofReal_toReal hτ_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff ht).mp h1
    have hsub_ae : ∀ t₁ : ℝ, τ.toReal < t₁ → t₁ < t →
        ∀ᵐ s ∂(volume.restrict (Ioo t₁ t)), g s = 1 := by
      intro t₁ ht₁_gt ht₁_lt
      have ht₁_pos : 0 < t₁ := ENNReal.toReal_nonneg.trans_lt ht₁_gt
      have hFt₁_pos : 0 < F t₁ := by
        refine lt_of_le_of_ne (hF_zero ▸ hF_mono 0 t₁ le_rfl ht₁_pos.le) fun heq ↦ ?_
        have hle_τ : ENNReal.ofReal t₁ ≤ τ := le_sSup ⟨t₁, ht₁_pos, rfl, by
          rw [← hg₀_int_Ioc 0 t₁ le_rfl ht₁_pos.le]; exact heq.symm⟩
        have hlt_τ : τ < ENNReal.ofReal t₁ := by
          rw [← ENNReal.ofReal_toReal hτ_ne_top]
          exact (ENNReal.ofReal_lt_ofReal_iff ht₁_pos).mpr ht₁_gt
        exact not_lt.mpr hle_τ hlt_τ
      have hex_s₀ : ∃ s₀ ∈ Ioo 0 t₁,
          g s₀ = 1 ∧ Tendsto (fun y ↦ (y - s₀)⁻¹ * (F y - F s₀)) (𝓝[>] s₀) (𝓝 1) := by
        by_contra hall
        push Not at hall
        have hzero : ∀ᵐ s ∂(volume.restrict (Ioo 0 t₁)), g₀ s = 0 := by
          filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hgood_ae,
            ae_restrict_mem measurableSet_Ioo] with s hs_good hs_mem
          have hne1 : g s ≠ 1 := fun h1 ↦ hall s hs_mem h1 (h1 ▸ hs_good.2)
          have h0 : g s = 0 := hs_good.1.resolve_right hne1
          simp [g₀, hs_mem.1, h0]
        have hint0 : ∫ s in Ioo 0 t₁, g₀ s = 0 := integral_eq_zero_of_ae hzero
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht₁_pos.le] at hint0
        exact hFt₁_pos.ne' hint0
      obtain ⟨s₀, hs₀_mem, _, hs₀_lim⟩ := hex_s₀
      have hev_half : ∀ᶠ y in 𝓝[>] s₀, (1 / 2 : ℝ) < (y - s₀)⁻¹ * (F y - F s₀) :=
        hs₀_lim (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      have hev_int : ∀ᶠ y in 𝓝[>] s₀, y ∈ Ioo s₀ t₁ :=
        Ioo_mem_nhdsGT hs₀_mem.2
      obtain ⟨y₀, hy₀_half, hy₀_mem⟩ := (hev_half.and hev_int).exists
      have hsub_ioi : Ioo t₁ t ⊆ Ioi (0 : ℝ) := fun _ hx ↦ ht₁_pos.trans hx.1
      filter_upwards [ae_mono (Measure.restrict_mono hsub_ioi le_rfl) hgood_ae,
        ae_restrict_mem measurableSet_Ioo] with s hs_good hs_mem
      have hs_gt_y₀ : y₀ < s := hy₀_mem.2.trans hs_mem.1
      have hslope_le : (y₀ - s₀)⁻¹ * (F y₀ - F s₀) ≤ g s := by
        refine ge_of_tendsto hs_good.2 ?_
        filter_upwards [self_mem_nhdsWithin] with y (hy : s < y)
        have h1 := hF_slope s₀ y₀ s hs₀_mem.1.le hy₀_mem.1 hs_gt_y₀
        have h2 := hF_slope y₀ s y (hs₀_mem.1.le.trans hy₀_mem.1.le) hs_gt_y₀ hy
        rw [div_eq_inv_mul, div_eq_inv_mul] at h1 h2
        exact h1.trans h2
      rcases hs_good.1 with h0 | h1
      · linarith only [hy₀_half, hslope_le, h0]
      · exact h1
    let seq : ℕ → ℝ := fun k ↦ τ.toReal + (t - τ.toReal) / ((k : ℝ) + 2)
    have hunion : Ioo τ.toReal t = ⋃ k : ℕ, Ioo (seq k) t := by
      ext s
      simp only [mem_Ioo, mem_iUnion]
      refine ⟨fun ⟨hs_gt, hs_lt⟩ ↦ ?_, fun ⟨k, hk_gt, hk_lt⟩ ↦ ?_⟩
      · obtain ⟨k, hk⟩ := exists_nat_gt ((t - τ.toReal) / (s - τ.toReal))
        refine ⟨k, ?_, hs_lt⟩
        have hs_pos : 0 < s - τ.toReal := sub_pos.mpr hs_gt
        have hdiv : (t - τ.toReal) / ((k : ℝ) + 2) < s - τ.toReal := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 := (div_lt_iff₀ hs_pos).mp hk
          have hk2 : (s - τ.toReal) * (k : ℝ) < (s - τ.toReal) * ((k : ℝ) + 2) :=
            mul_lt_mul_of_pos_left (by linarith) hs_pos
          linarith only [h1, hk2]
        dsimp only [seq]; linarith only [hdiv]
      · refine ⟨?_, hk_lt⟩
        have hpos : 0 < (t - τ.toReal) / ((k : ℝ) + 2) := by
          have : 0 < t - τ.toReal := sub_pos.mpr hτ_lt_t
          positivity
        dsimp only [seq] at hk_gt; linarith only [hk_gt, hpos]
    rw [hunion, ae_restrict_iUnion_iff]
    intro k
    have hseq_gt : τ.toReal < seq k := by
      have hpos : 0 < (t - τ.toReal) / ((k : ℝ) + 2) := by
        have : 0 < t - τ.toReal := sub_pos.mpr hτ_lt_t
        positivity
      dsimp only [seq]; linarith only [hpos]
    have hseq_lt : seq k < t := by
      have hpos : 0 < t - τ.toReal := sub_pos.mpr hτ_lt_t
      have hdiv : (t - τ.toReal) / ((k : ℝ) + 2) < t - τ.toReal := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      dsimp only [seq]; linarith
    exact hsub_ae (seq k) hseq_gt hseq_lt

/-! ### Space-dependent jump time $\tau(x)$ and 1D jump-integral identity -/

/-- Jump time
$\tau(x) = \sup \{ t > 0 : \int_0^t |\ln v^0_{\mathrm{lim}}(x) - w_{\mathrm{lim}}(s, x)|\,ds = 0 \}$
in $[0, \infty]$ (`arXiv:2209.00100`, Theorem 2 `\label{th:diff}`). -/
@[expose]
def fullLimitJumpTime (v₀_lim : ℝ → ℝ) (w_lim : ℝ → ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  sSup { z : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ z = ENNReal.ofReal t ∧
    ∫ s in (0 : ℝ)..t, |Real.log (v₀_lim x) - w_lim s x| = 0 }

/-- Definitional unfolding of `Papers.arxiv_2209_00100.fullLimitJumpTime`. -/
lemma fullLimitJumpTime_def (v₀_lim : ℝ → ℝ) (w_lim : ℝ → ℝ → ℝ) (x : ℝ) :
    fullLimitJumpTime v₀_lim w_lim x =
      sSup { z : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ z = ENNReal.ofReal t ∧
        ∫ s in (0 : ℝ)..t, |Real.log (v₀_lim x) - w_lim s x| = 0 } := rfl

/-- Measurability of `fullLimitJumpTime v₀_lim w_lim` when `v₀_lim` is measurable and `w_lim` is
jointly measurable and bounded. -/
lemma measurable_fullLimitJumpTime {M₁ : ℝ} {v₀_lim : ℝ → ℝ} {w_lim : ℝ → ℝ → ℝ}
    (hv₀_meas : Measurable v₀_lim) (hw_meas : Measurable (Function.uncurry w_lim))
    (hw_bd : ∀ t x, |w_lim t x| ≤ M₁) :
    Measurable (fullLimitJumpTime v₀_lim w_lim) := by
  let f : ℝ → ℝ → ℝ := fun x s ↦ |Real.log (v₀_lim x) - w_lim s x|
  have hf_meas : Measurable (Function.uncurry f) :=
    ((Real.measurable_log.comp (hv₀_meas.comp measurable_fst)).sub
      (hw_meas.comp (measurable_snd.prodMk measurable_fst))).norm
  have hIq_meas : ∀ q : ℚ, Measurable (fun x : ℝ ↦ ∫ s in (0 : ℝ)..(q : ℝ), f x s) := by
    intro q
    by_cases hq : 0 ≤ (q : ℝ)
    · have h1 : (fun x : ℝ ↦ ∫ s in (0 : ℝ)..(q : ℝ), f x s) =
          fun x : ℝ ↦ ∫ s : ℝ, (Set.Ioc (0 : ℝ) (q : ℝ)).indicator (f x) s := by
        ext x
        rw [intervalIntegral.integral_of_le hq, integral_indicator measurableSet_Ioc]
      rw [h1]
      have h2 : Measurable (Function.uncurry fun x s : ℝ ↦
          (Set.Ioc (0 : ℝ) (q : ℝ)).indicator (f x) s) := by
        have h_eq : (Function.uncurry fun x s : ℝ ↦
            (Set.Ioc (0 : ℝ) (q : ℝ)).indicator (f x) s) =
            (Set.univ ×ˢ Set.Ioc (0 : ℝ) (q : ℝ)).indicator (Function.uncurry f) := by
          ext ⟨x, s⟩
          simp [Set.indicator_apply]
        rw [h_eq]
        exact Measurable.indicator hf_meas (MeasurableSet.univ.prod measurableSet_Ioc)
      exact h2.stronglyMeasurable.integral_prod_right'.measurable
    · have h1 : (fun x : ℝ ↦ ∫ s in (0 : ℝ)..(q : ℝ), f x s) =
          fun x : ℝ ↦ -(∫ s : ℝ, (Set.Ioc (q : ℝ) (0 : ℝ)).indicator (f x) s) := by
        ext x
        rw [intervalIntegral.integral_of_ge (not_le.mp hq).le, integral_indicator measurableSet_Ioc]
      rw [h1]
      have h2 : Measurable (Function.uncurry fun x s : ℝ ↦
          (Set.Ioc (q : ℝ) (0 : ℝ)).indicator (f x) s) := by
        have h_eq : (Function.uncurry fun x s : ℝ ↦
            (Set.Ioc (q : ℝ) (0 : ℝ)).indicator (f x) s) =
            (Set.univ ×ˢ Set.Ioc (q : ℝ) (0 : ℝ)).indicator (Function.uncurry f) := by
          ext ⟨x, s⟩
          simp [Set.indicator_apply]
        rw [h_eq]
        exact Measurable.indicator hf_meas (MeasurableSet.univ.prod measurableSet_Ioc)
      exact h2.stronglyMeasurable.integral_prod_right'.measurable.neg
  have hI_mono : ∀ (x : ℝ) {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      ∫ s in (0 : ℝ)..t₁, f x s ≤ ∫ s in (0 : ℝ)..t₂, f x s := by
    intro x t₁ t₂ ht₁ ht₁₂
    have hint : IntervalIntegrable (f x) volume 0 t₂ := by
      have hm : Measurable (f x) :=
        (measurable_const.sub (hw_meas.comp (measurable_id.prodMk measurable_const))).norm
      have hb : ∀ s, |f x s| ≤ |Real.log (v₀_lim x)| + M₁ := fun s ↦ by
        dsimp only [f]
        have htri := abs_sub (Real.log (v₀_lim x)) (w_lim s x)
        linarith [hw_bd s x, abs_abs (Real.log (v₀_lim x) - w_lim s x)]
      exact (IntegrableOn.of_bound (isCompact_uIcc (a := (0 : ℝ)) (b := t₂)).measure_lt_top
        hm.aestronglyMeasurable (|Real.log (v₀_lim x)| + M₁)
        (ae_of_all _ fun s ↦ (Real.norm_eq_abs _).trans_le (hb s))).intervalIntegrable
    exact intervalIntegral.integral_mono_interval le_rfl ht₁ ht₁₂
      (ae_of_all _ fun _ ↦ abs_nonneg _) hint
  refine measurable_of_Ioi fun c ↦ ?_
  let Q_c : Set ℚ := {q : ℚ | 0 < (q : ℝ) ∧ c < ENNReal.ofReal (q : ℝ)}
  have hpre : fullLimitJumpTime v₀_lim w_lim ⁻¹' Ioi c =
      ⋃ q : Q_c, {x : ℝ | ∫ s in (0 : ℝ)..(q.1 : ℝ), f x s = 0} := by
    ext x
    simp only [mem_preimage, mem_Ioi, fullLimitJumpTime_def, lt_sSup_iff, Set.mem_ofPred_eq,
      mem_iUnion, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨t, ht_pos, rfl, hIt0⟩, hct⟩
      rcases eq_or_ne c 0 with rfl | hc0
      · obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn ht_pos
        have hq_r : 0 < (q : ℝ) := by exact_mod_cast hq_pos
        refine ⟨q, ⟨hq_r, ENNReal.ofReal_pos.mpr hq_r⟩, ?_⟩
        exact le_antisymm ((hI_mono x hq_r.le hq_lt.le).trans_eq hIt0)
          (intervalIntegral.integral_nonneg hq_r.le fun _ _ ↦ abs_nonneg _)
      · have hc_ne_top : c ≠ ⊤ := ne_top_of_lt hct
        have hc_lt_t : c.toReal < t := by
          have h1 : ENNReal.ofReal c.toReal < ENNReal.ofReal t := by
            rwa [ENNReal.ofReal_toReal hc_ne_top]
          exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mp h1
        obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hc_lt_t
        have hq_r : 0 < (q : ℝ) := ENNReal.toReal_nonneg.trans_lt hq_gt
        have hcq : c < ENNReal.ofReal (q : ℝ) := by
          rw [← ENNReal.ofReal_toReal hc_ne_top]
          exact (ENNReal.ofReal_lt_ofReal_iff hq_r).mpr hq_gt
        refine ⟨q, ⟨hq_r, hcq⟩, ?_⟩
        exact le_antisymm ((hI_mono x hq_r.le hq_lt.le).trans_eq hIt0)
          (intervalIntegral.integral_nonneg hq_r.le fun _ _ ↦ abs_nonneg _)
    · rintro ⟨q, ⟨hq_r, hcq⟩, hIq0⟩
      exact ⟨ENNReal.ofReal (q : ℝ), ⟨(q : ℝ), hq_r, rfl, hIq0⟩, hcq⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun q ↦ (hIq_meas q.1) (measurableSet_singleton 0)

/-- 1D integration by parts for a single-jump profile taking `w_hi` before `τ` and `w_lo` after `τ`
against `deriv ψ` for `ψ ∈ C^1` vanishing outside `(0, T)`. -/
lemma integral_jump_deriv_eq {T w_hi w_lo : ℝ} (hT : 0 < T) {w_slice : ℝ → ℝ}
    (hw_meas : Measurable w_slice) (hw_bd : ∀ t, |w_slice t| ≤ max |w_hi| |w_lo| + 1)
    {τ : ℝ≥0∞} {ψ : ℝ → ℝ} (hψ_c1 : ContDiff ℝ 1 ψ)
    (hψ_out : ∀ t, t ∉ Ioo 0 T → ψ t = 0)
    (hw_le : ENNReal.ofReal T ≤ τ → ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), w_slice t = w_hi)
    (hw_lt : τ < ENNReal.ofReal T →
      (∀ᵐ t ∂(volume.restrict (Ioo 0 τ.toReal)), w_slice t = w_hi) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo τ.toReal T)), w_slice t = w_lo)) :
    ∫ t in (0 : ℝ)..T, w_slice t * deriv ψ t = (w_hi - w_lo) * ψ τ.toReal := by
  have hdψ_cont : Continuous (deriv ψ) := hψ_c1.continuous_deriv le_rfl
  have hψ0 : ψ 0 = 0 := hψ_out 0 fun hm ↦ lt_irrefl 0 hm.1
  have hψT : ψ T = 0 := hψ_out T fun hm ↦ lt_irrefl T hm.2
  have hconst_int : ∀ a b c : ℝ, a ≤ b →
      ∫ t in a..b, c * deriv ψ t = c * (ψ b - ψ a) := by
    intro a b c hab
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_deriv_eq_sub' ψ rfl
        (fun t _ ↦ (hψ_c1.differentiable one_ne_zero).differentiableAt) hdψ_cont.continuousOn]
  rcases le_or_gt (ENNReal.ofReal T) τ with hle | hlt
  · have hτ_out : τ.toReal ∉ Ioo 0 T := by
      rintro ⟨h1, h2⟩
      have hτ_ne : τ ≠ ⊤ := by intro htop; simp [htop] at h1
      have h3 : ENNReal.ofReal T ≤ ENNReal.ofReal τ.toReal := by
        rwa [ENNReal.ofReal_toReal hτ_ne]
      linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h3]
    rw [hψ_out τ.toReal hτ_out, mul_zero]
    have hcongr : ∫ t in (0 : ℝ)..T, w_slice t * deriv ψ t =
        ∫ t in (0 : ℝ)..T, w_hi * deriv ψ t := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_ae measurableSet_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).mp ((hw_le hle).mono fun t ht ↦ by rw [ht]))
    rw [hcongr, hconst_int 0 T w_hi hT.le, hψT, hψ0, sub_self, mul_zero]
  · have hτ_ne : τ ≠ ⊤ := ne_top_of_lt hlt
    have hτ_lt : τ.toReal < T :=
      (ENNReal.ofReal_lt_ofReal_iff hT).mp (by rwa [ENNReal.ofReal_toReal hτ_ne])
    have hτ_nn : 0 ≤ τ.toReal := ENNReal.toReal_nonneg
    obtain ⟨h1_ae, h2_ae⟩ := hw_lt hlt
    have hint_all : IntervalIntegrable (fun t ↦ w_slice t * deriv ψ t) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      refine (IntegrableOn.of_bound (μ := volume) (f := fun t ↦ w_slice t * deriv ψ t)
        (isCompact_Icc (a := (0 : ℝ)) (b := T)).measure_lt_top
        (hw_meas.mul hdψ_cont.measurable).aestronglyMeasurable
        ((max |w_hi| |w_lo| + 1) * (sSup ((fun t ↦ |deriv ψ t|) '' Icc 0 T) + 1)) ?_).mono_set
        Ioc_subset_Icc_self
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hbd_d : |deriv ψ t| ≤ sSup ((fun s ↦ |deriv ψ s|) '' Icc 0 T) + 1 := by
        have hle := le_csSup (isCompact_Icc.bddAbove_image hdψ_cont.abs.continuousOn)
          (mem_image_of_mem _ ht)
        linarith
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hw_bd t) hbd_d (abs_nonneg _) (by positivity)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (by
        rw [uIcc_of_le hτ_nn, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hτ_lt.le))
      (hint_all.mono_set (by
        rw [uIcc_of_le hτ_lt.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_left hτ_nn))]
    have hp1 : ∫ t in (0 : ℝ)..τ.toReal, w_slice t * deriv ψ t =
        w_hi * (ψ τ.toReal - ψ 0) := by
      rw [← hconst_int 0 τ.toReal w_hi hτ_nn,
        intervalIntegral.integral_of_le hτ_nn, intervalIntegral.integral_of_le hτ_nn,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_ae measurableSet_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).mp (h1_ae.mono fun t ht ↦ by rw [ht]))
    have hp2 : ∫ t in τ.toReal..T, w_slice t * deriv ψ t =
        w_lo * (ψ T - ψ τ.toReal) := by
      rw [← hconst_int τ.toReal T w_lo hτ_lt.le,
        intervalIntegral.integral_of_le hτ_lt.le, intervalIntegral.integral_of_le hτ_lt.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_ae measurableSet_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).mp (h2_ae.mono fun t ht ↦ by rw [ht]))
    rw [hp1, hp2, hψ0, hψT]
    ring

/-! ### Concrete intended-domain non-vacuity witness for Theorem 2 -/

/-- Witness viscosity sequence $\varepsilon_n = 1 / (n + 1) \to 0^+$. -/
@[expose]
def limitWitnessEps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.limitWitnessEps`. -/
lemma limitWitnessEps_def (n : ℕ) : limitWitnessEps n = 1 / ((n : ℝ) + 1) := rfl

/-- Witness initial cell density
$u^0_n(x) = \exp(-\sqrt{1 + x^2} / \varepsilon_n) \in C^2 \cap L^1(\mathbb{R})$. -/
@[expose]
def limitWitnessU0 (n : ℕ) (x : ℝ) : ℝ := witnessU0 (limitWitnessEps n) x

/-- Definitional unfolding of `Papers.arxiv_2209_00100.limitWitnessU0`. -/
lemma limitWitnessU0_def (n : ℕ) (x : ℝ) :
    limitWitnessU0 n x = witnessU0 (limitWitnessEps n) x := rfl

/-- Witness initial nutrient profile $v^0_n(x) = 2 + x / \sqrt{1 + x^2}$ crossing $\mu = 2$ at
$x = 0$. -/
@[expose]
def limitWitnessV0 (_ : ℕ) (x : ℝ) : ℝ := witnessV0 x

/-- Definitional unfolding of `Papers.arxiv_2209_00100.limitWitnessV0`. -/
lemma limitWitnessV0_def (n : ℕ) (x : ℝ) : limitWitnessV0 n x = witnessV0 x := rfl

/-- Limiting initial nutrient profile $v^0_{\mathrm{lim}}(x) = 2 + x / \sqrt{1 + x^2}$ crossing
$\mu = 2$ at $x = 0$. -/
@[expose]
def limitWitnessV0Lim (x : ℝ) : ℝ := witnessV0 x

/-- Definitional unfolding of `Papers.arxiv_2209_00100.limitWitnessV0Lim`. -/
lemma limitWitnessV0Lim_def (x : ℝ) : limitWitnessV0Lim x = witnessV0 x := rfl

private lemma hasDerivAt_sqrt_one_add_sq_w (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have h2 := h1.sqrt (by positivity)
  refine h2.congr_deriv ?_
  have hpos : (0 : ℝ) < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp

private lemma hasDerivAt_witnessV0_w (x : ℝ) :
    HasDerivAt witnessV0 (1 / Real.sqrt (1 + x ^ 2) ^ 3) x := by
  have hq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdiv := (hasDerivAt_id x).div (hasDerivAt_sqrt_one_add_sq_w x) hq_pos.ne'
  have hadd := (hasDerivAt_const x 2).add hdiv
  refine (hadd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    simp [witnessV0_def])).congr_deriv ?_
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  simp only [id_eq]
  field_simp [hq_pos.ne']
  nlinarith [hsq]

private lemma deriv_log_witnessV0_w (x : ℝ) :
    deriv (fun y ↦ Real.log (witnessV0 y)) x =
      (Real.sqrt (1 + x ^ 2) ^ 3 * witnessV0 x)⁻¹ := by
  have hv_pos : 0 < witnessV0 x := witnessV0_pos x
  have hd := (hasDerivAt_witnessV0_w x).log hv_pos.ne'
  rw [hd.deriv]
  ring

private lemma abs_deriv_log_witnessV0_w_le (x : ℝ) :
    |deriv (fun y ↦ Real.log (witnessV0 y)) x| ≤ 1 := by
  have hq_ge1 : 1 ≤ Real.sqrt (1 + x ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
  have hq3 : 1 ≤ Real.sqrt (1 + x ^ 2) ^ 3 := one_le_pow₀ hq_ge1
  have hv1 : 1 ≤ witnessV0 x := (witnessV0_mem_Ioo x).1.le
  have hprod : 1 ≤ Real.sqrt (1 + x ^ 2) ^ 3 * witnessV0 x := by nlinarith
  rw [deriv_log_witnessV0_w x, abs_of_pos (inv_pos.mpr (by linarith [hprod]))]
  exact inv_le_one_of_one_le₀ hprod

private lemma abs_deriv2_log_witnessV0_w_le (x : ℝ) :
    |deriv (deriv (fun y ↦ Real.log (witnessV0 y))) x| ≤ 4 := by
  have heq : deriv (fun y ↦ Real.log (witnessV0 y)) =
      fun y ↦ (Real.sqrt (1 + y ^ 2) ^ 3 * witnessV0 y)⁻¹ :=
    funext deriv_log_witnessV0_w
  rw [heq]
  set qx : ℝ := Real.sqrt (1 + x ^ 2)
  set vx : ℝ := witnessV0 x
  have hq_pos : 0 < qx := Real.sqrt_pos.mpr (by positivity)
  have hq_ge1 : 1 ≤ qx :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
  have hv_pos : 0 < vx := witnessV0_pos x
  have hv_ge1 : 1 ≤ vx := (witnessV0_mem_Ioo x).1.le
  have hq3_d : HasDerivAt (fun y ↦ Real.sqrt (1 + y ^ 2) ^ 3) (3 * x * qx) x := by
    refine ((hasDerivAt_sqrt_one_add_sq_w x).pow 3).congr_deriv ?_
    dsimp only [qx]
    norm_num
    field_simp [hq_pos.ne']
  have hmul_d : HasDerivAt (fun y ↦ Real.sqrt (1 + y ^ 2) ^ 3 * witnessV0 y)
      (3 * x * qx * vx + 1) x := by
    refine (hq3_d.mul (hasDerivAt_witnessV0_w x)).congr_deriv ?_
    dsimp only [qx, vx]
    field_simp [hq_pos.ne']
  have hden_pos : 0 < qx ^ 3 * vx := by positivity
  have hinv_d : HasDerivAt (fun y ↦ (Real.sqrt (1 + y ^ 2) ^ 3 * witnessV0 y)⁻¹)
      (-(3 * x * qx * vx + 1) / (qx ^ 3 * vx) ^ 2) x :=
    hmul_d.inv hden_pos.ne'
  rw [hinv_d.deriv, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hden_pos)]
  have hx_le : |x| ≤ qx := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hnum : |3 * x * qx * vx + 1| ≤ 3 * |x| * qx * vx + 1 := by
    calc |3 * x * qx * vx + 1| ≤ |3 * x * qx * vx| + |1| := abs_add_le _ _
      _ = 3 * |x| * qx * vx + 1 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos hq_pos, abs_of_pos hv_pos, abs_one]
  have hq_pow : qx ^ 2 ≤ qx ^ 6 := by nlinarith [one_le_pow₀ hq_ge1 (n := 4), sq_nonneg qx]
  have hv_pow : vx ≤ vx ^ 2 := by nlinarith
  have hprod_le : qx ^ 2 * vx ≤ (qx ^ 3 * vx) ^ 2 := by
    have h1 := mul_le_mul hq_pow hv_pow hv_pos.le (by positivity)
    linarith [show (qx ^ 3 * vx) ^ 2 = qx ^ 6 * vx ^ 2 by ring]
  have h1_le : 1 ≤ (qx ^ 3 * vx) ^ 2 := by
    have h1 : 1 ≤ qx ^ 3 * vx := by nlinarith [one_le_pow₀ hq_ge1 (n := 3)]
    nlinarith
  have hterm1 : 3 * |x| * qx * vx ≤ 3 * (qx ^ 3 * vx) ^ 2 := by
    have h1 : 3 * |x| * qx * vx ≤ 3 * qx * qx * vx :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_le (by norm_num)) hq_pos.le)
        hv_pos.le
    linarith [show 3 * qx * qx * vx = 3 * (qx ^ 2 * vx) by ring]
  rw [div_le_iff₀ (sq_pos_of_pos hden_pos)]
  linarith

/-- **Concrete intended-domain non-vacuity witness (`exists_fullSystemLimitWitness`)**:
for $\mu = 2$, $C_0 = 8$, $\varepsilon_n = 1/(n+1) \to 0^+$,
$u^0_n(x) = e^{-\sqrt{1+x^2}/\varepsilon_n}$, and the smooth non-constant crossing profile
$v^0_n(x) = v^0_{\mathrm{lim}}(x) = 2 + x / \sqrt{1 + x^2}$ (satisfying $v^0_{\mathrm{lim}}(x)
< 2$ for $x < 0$ and $2 < v^0_{\mathrm{lim}}(x)$ for $x > 0$), every assumption of Theorem 2
(`IsFullInitAssump`, $L^1_{\mathrm{loc}}$ convergence to $v^0_{\mathrm{lim}}$, crossing across
$\mu = 2$, and global `IsDiffSol` existence) is jointly satisfied uniformly in
$n \in \mathbb{N}$. -/
theorem exists_fullSystemLimitWitness :
    (∀ n, 0 < limitWitnessEps n ∧ limitWitnessEps n ≤ 1) ∧
    Tendsto limitWitnessEps atTop (𝓝 0) ∧
    (∀ n, IsFullInitAssump (limitWitnessEps n) 2 8 (limitWitnessU0 n) (limitWitnessV0 n)) ∧
    Measurable limitWitnessV0Lim ∧
    (∀ x, Real.exp (-8) ≤ limitWitnessV0Lim x ∧ limitWitnessV0Lim x ≤ Real.exp 8) ∧
    (∀ R > 0, Tendsto (fun n ↦ ∫ x in (-R)..R, |limitWitnessV0 n x - limitWitnessV0Lim x|)
      atTop (𝓝 0)) ∧
    (∀ x < 0, limitWitnessV0Lim x < 2) ∧
    (∀ x > 0, 2 < limitWitnessV0Lim x) ∧
    (∃ u v : ℕ → ℝ → ℝ → ℝ, ∀ n,
      IsDiffSol (limitWitnessEps n) 2 (limitWitnessU0 n) (limitWitnessV0 n) (u n) (v n)) := by
  have hε_pos : ∀ n, 0 < limitWitnessEps n := fun n ↦ by
    rw [limitWitnessEps_def]; positivity
  have hε_le1 : ∀ n, limitWitnessEps n ≤ 1 := fun n ↦ by
    rw [limitWitnessEps_def, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε0 : Tendsto limitWitnessEps atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hAssump : ∀ n, IsFullInitAssump (limitWitnessEps n) 2 8
      (limitWitnessU0 n) (limitWitnessV0 n) := by
    intro n
    have hε := hε_pos n
    have hε1 := hε_le1 n
    have hlog_u0 : (fun y ↦ limitWitnessEps n * Real.log (limitWitnessU0 n y)) =
        fun y ↦ -Real.sqrt (1 + y ^ 2) := by
      ext y
      rw [limitWitnessU0_def, witnessU0_def, Real.log_exp]
      field_simp [hε.ne']
    have hd1_u0 : ∀ x, deriv (fun y ↦ limitWitnessEps n * Real.log (limitWitnessU0 n y)) x =
        -(x / Real.sqrt (1 + x ^ 2)) := by
      intro x
      rw [hlog_u0]
      exact (hasDerivAt_sqrt_one_add_sq_w x).neg.deriv
    have hd2_u0 : ∀ x, deriv (deriv (fun y ↦ limitWitnessEps n * Real.log (limitWitnessU0 n y))) x =
        -(1 / Real.sqrt (1 + x ^ 2) ^ 3) := by
      intro x
      have heq : deriv (fun y ↦ limitWitnessEps n * Real.log (limitWitnessU0 n y)) =
          fun y ↦ -(y / Real.sqrt (1 + y ^ 2)) := funext hd1_u0
      rw [heq]
      have hq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hdiv := ((hasDerivAt_id x).div (hasDerivAt_sqrt_one_add_sq_w x) hq_pos.ne').neg
      change deriv (-(id / fun y ↦ Real.sqrt (1 + y ^ 2))) x = _
      rw [hdiv.deriv]
      have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
      simp only [id_eq]
      field_simp [hq_pos.ne']
      nlinarith [hsq]
    have hint_u0_le : ∫ x, limitWitnessU0 n x ≤ 8 := by
      have hpt : ∀ x, limitWitnessU0 n x ≤ 2 * (limitWitnessEps n) ^ 2 * (1 + x ^ 2)⁻¹ := by
        intro x
        rw [limitWitnessU0_def]
        set y : ℝ := Real.sqrt (1 + x ^ 2) / limitWitnessEps n
        have hy0 : 0 ≤ y := div_nonneg (Real.sqrt_nonneg _) hε.le
        have hexp_sum := Real.sum_le_exp_of_nonneg hy0 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
          Nat.cast_ofNat] at hexp_sum
        have hsq : 1 + x ^ 2 = (limitWitnessEps n) ^ 2 * y ^ 2 := by
          dsimp only [y]
          rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2)]
          field_simp [hε.ne']
        have hlow : 1 + x ^ 2 ≤ 2 * (limitWitnessEps n) ^ 2 * Real.exp y := by
          have h1 : y ^ 2 ≤ 2 * Real.exp y := by linarith
          rw [hsq]
          nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (limitWitnessEps n) ^ 2)]
        have harg : -Real.sqrt (1 + x ^ 2) / limitWitnessEps n = -y := by dsimp only [y]; ring
        rw [witnessU0_def, harg, Real.exp_neg]
        calc (Real.exp y)⁻¹ ≤ (1 + x ^ 2)⁻¹ * (2 * (limitWitnessEps n) ^ 2) := by
              rw [inv_le_iff_one_le_mul₀ (Real.exp_pos y)]
              have hpos : 0 < 1 + x ^ 2 := by positivity
              rw [mul_assoc, inv_mul_eq_div, one_le_div hpos]
              linarith
          _ = 2 * (limitWitnessEps n) ^ 2 * (1 + x ^ 2)⁻¹ := by ring
      calc ∫ x, limitWitnessU0 n x
          ≤ ∫ x, 2 * (limitWitnessEps n) ^ 2 * (1 + x ^ 2)⁻¹ :=
            integral_mono (integrable_witnessU0 hε)
              (integrable_inv_one_add_sq.const_mul _) hpt
        _ = 2 * (limitWitnessEps n) ^ 2 * Real.pi := by
            rw [integral_const_mul, integral_univ_inv_one_add_sq]
        _ ≤ 2 * 1 * 4 := by
            have hpi : Real.pi ≤ 4 := Real.pi_le_four
            have he2 : (limitWitnessEps n) ^ 2 ≤ 1 := by nlinarith
            nlinarith [Real.pi_pos]
        _ = 8 := by norm_num
    refine ⟨hε, by norm_num, by norm_num, contDiff_witnessU0 _,
      by rw [show limitWitnessV0 n = witnessV0 from rfl]; exact contDiff_witnessV0,
      fun x ↦ ⟨witnessU0_pos _ x, by
        rw [limitWitnessU0_def]
        nlinarith [witnessU0_le_one hε x, hε1, witnessU0_pos (limitWitnessEps n) x]⟩,
      integrable_witnessU0 hε, hint_u0_le,
      fun x ↦ by rw [limitWitnessV0_def]; exact witnessV0_pos x,
      fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [hd2_u0 x]
      have hnonpos : limitWitnessEps n * -(1 / Real.sqrt (1 + x ^ 2) ^ 3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hε.le (neg_nonpos.mpr (by positivity))
      linarith
    · rw [hd1_u0 x, abs_neg]
      have hq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos]
      have hx_le : |x| ≤ Real.sqrt (1 + x ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    · rw [congrFun hlog_u0 x]
      have hq_le : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by
        calc Real.sqrt (1 + x ^ 2) ≤ Real.sqrt ((1 + |x|) ^ 2) := by
              refine Real.sqrt_le_sqrt ?_
              have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
              nlinarith [abs_nonneg x]
          _ = 1 + |x| := Real.sqrt_sq (by positivity)
      nlinarith [abs_nonneg x]
    · rw [show (fun y ↦ Real.log (limitWitnessV0 n y)) = fun y ↦ Real.log (witnessV0 y) from rfl]
      exact (mul_le_mul hε1 (abs_deriv2_log_witnessV0_w_le x) (abs_nonneg _) zero_le_one).trans
        (by norm_num)
    · rw [show (fun y ↦ Real.log (limitWitnessV0 n y)) = fun y ↦ Real.log (witnessV0 y) from rfl,
        limitWitnessV0_def]
      have hmem : witnessV0 x ∈ Ioo 1 3 := witnessV0_mem_Ioo x
      have hlog_pos : 0 < Real.log (witnessV0 x) := Real.log_pos hmem.1
      have hlog_sub : Real.log (witnessV0 x) ≤ witnessV0 x - 1 :=
        Real.log_le_sub_one_of_pos (witnessV0_pos x)
      rw [abs_of_pos hlog_pos]
      linarith [abs_deriv_log_witnessV0_w_le x, hmem.2]
  refine ⟨fun n ↦ ⟨hε_pos n, hε_le1 n⟩, hε0, hAssump,
    by
      rw [show limitWitnessV0Lim = witnessV0 from rfl]
      exact contDiff_witnessV0.continuous.measurable,
    fun x ↦ by
      rw [limitWitnessV0Lim_def]
      exact ⟨(Real.exp_le_one_iff.mpr (by norm_num)).trans (witnessV0_mem_Ioo x).1.le,
        (by linarith [(witnessV0_mem_Ioo x).2] : witnessV0 x ≤ 8 + 1).trans
          (Real.add_one_le_exp 8)⟩,
    fun R _ ↦ by
      simp only [limitWitnessV0_def, limitWitnessV0Lim_def, sub_self, abs_zero,
        intervalIntegral.integral_zero, tendsto_const_nhds],
    fun x hx ↦ by
      rw [limitWitnessV0Lim_def, witnessV0_def]
      have hq : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
      linarith [div_neg_of_neg_of_pos hx hq],
    fun x hx ↦ by
      rw [limitWitnessV0Lim_def, witnessV0_def]
      have hq : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
      linarith [div_pos hx hq],
    ?_⟩
  choose u v hSol using fun n ↦
    exists_isDiffSol_of_bound_deriv (u₀ := limitWitnessU0 n) (v₀ := limitWitnessV0 n)
      (Cu := max 1 (limitWitnessEps n)⁻¹) (Cv := 3) (hε_pos n) 2
      (by rw [show limitWitnessU0 n = witnessU0 (limitWitnessEps n) from rfl]
          exact contDiff_witnessU0 _)
      (fun x ↦ (witnessU0_pos _ x).le)
      (fun x ↦ by
        rw [limitWitnessU0_def, abs_of_pos (witnessU0_pos _ x)]
        exact (witnessU0_le_one (hε_pos n) x).trans (le_max_left _ _))
      (fun x ↦ (abs_deriv_witnessU0_le (hε_pos n) x).trans (le_max_right _ _))
      (by rw [show limitWitnessV0 n = witnessV0 from rfl]; exact contDiff_witnessV0)
      (fun x ↦ by rw [limitWitnessV0_def]; exact witnessV0_pos x)
      (fun x ↦ by rw [limitWitnessV0_def]; exact abs_witnessV0_le x)
      (fun x ↦ by
        rw [show limitWitnessV0 n = witnessV0 from rfl]
        exact (abs_deriv_witnessV0_le x).trans (by norm_num))
  exact ⟨u, v, fun n ↦ (hSol n).1⟩

end

end Papers.arxiv_2209_00100
