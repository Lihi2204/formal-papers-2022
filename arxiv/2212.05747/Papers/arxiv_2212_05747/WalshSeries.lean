module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "Optimal periodic
   $L_2$-discrepancy and diaphony bounds for higher order digital sequences",
   arXiv:2212.05747 (v1), https://arxiv.org/abs/2212.05747. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05747.WalshCoefficients

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Walsh-Series Expansion of Periodic $L_2$-Discrepancy

Formalization of the analytic Walsh-series expansion for periodic $L_2$-discrepancy in
Pillichshammer (`arXiv:2212.05747v1`), re-exporting `WalshKernel`, `WalshAntideriv`, and
`WalshCoefficients`.

## Main declarations

- `Papers.«arxiv-2212.05747».kernel1D_eq_tsum_walsh2`: pointwise Walsh--Fourier series expansion
  of the 1D periodic discrepancy kernel $K_1(x, y)$ on $[0, 1)^2$.
- `summable_rhoMulti_mul_walsh2_sums`: summability of the multivariate Walsh series.
- `l2PeriodicDiscrepancySq_eq_tsum_walsh2`, `periodicL2Discrepancy_sq_eq_tsum_walsh2`:
  exact Walsh-series formula for the squared periodic $L_2$-discrepancy (`\label{fo:perL2wal}`).

## Source correspondence

- `main.tex` (`arXiv:2212.05747v1`):
  - Section 3 (lines 335--378, `\label{lem_r}`, `\label{fo:perL2wal}`):
    `kernel1D_eq_tsum_walsh2`, `summable_rhoMulti_mul_walsh2_sums`,
    `l2PeriodicDiscrepancySq_eq_tsum_walsh2`, `periodicL2Discrepancy_sq_eq_tsum_walsh2`.

## Formalization notes

No discrepancies in Lemma 11 (`lem_r`) itself (with $\rho(k, l)$ given by `rho1D` / `rho1D_eq`; see
`WalshCoefficients` and `README.md#formalization-notes` for the constant-factor corrections in
Lemma 10 (`le:rho`) and
line 484, proved under standard Lean axioms).
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Set

namespace Papers.arxiv_2212_05747

/-! ### 5. Kernel Walsh Expansion and Periodic $L_2$-Discrepancy Series -/

private lemma sum_walsh2_dirichletKernel (M : ℕ) (x u : ℝ) :
    ∑ k ∈ Finset.range (2 ^ M), walsh2 k x * walsh2 k u =
      if ∀ a < M, QMC.realDigit 2 x a = QMC.realDigit 2 u a then (2 : ℝ) ^ M else 0 := by
  have h := QMC.sum_walsh_dirichletKernel (b := 2) (by norm_num) M x u
  have hre := congrArg Complex.re h
  rw [Complex.re_sum] at hre
  have hl : ∑ k ∈ Finset.range (2 ^ M), (QMC.walsh 2 k x * star (QMC.walsh 2 k u)).re =
      ∑ k ∈ Finset.range (2 ^ M), walsh2 k x * walsh2 k u := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [walsh_two_eq_ofReal, walsh_two_eq_ofReal, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hl] at hre
  rw [hre]; split_ifs
  · exact_mod_cast Complex.natCast_re (2 ^ M)
  · simp

private lemma floor_mul_two_pow_mem_cell (M : ℕ) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    let c := Nat.floor (t * (2 : ℝ) ^ M)
    c < 2 ^ M ∧ (c : ℝ) / (2 : ℝ) ^ M ≤ t ∧ t < ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M := by
  intro c
  have hM : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hc_lt : c < 2 ^ M := by
    rw [← Nat.cast_lt (α := ℝ)]
    calc (c : ℝ) ≤ t * (2 : ℝ) ^ M := Nat.floor_le (mul_nonneg ht.1 hM.le)
      _ < 1 * (2 : ℝ) ^ M := mul_lt_mul_of_pos_right ht.2 hM
      _ = ((2 ^ M : ℕ) : ℝ) := by push_cast; ring
  have hlo : (c : ℝ) / (2 : ℝ) ^ M ≤ t := by
    rw [div_le_iff₀ hM]; exact Nat.floor_le (mul_nonneg ht.1 hM.le)
  have hhi : t < ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M := by
    rw [lt_div_iff₀ hM]; push_cast; exact Nat.lt_floor_add_one (t * (2 : ℝ) ^ M)
  exact ⟨hc_lt, hlo, hhi⟩

private lemma realDigit_eq_iff_mem_cell (M : ℕ) {x u : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    (∀ a < M, QMC.realDigit 2 x a = QMC.realDigit 2 u a) ↔
      u ∈ Set.Ico ((Nat.floor (x * (2 : ℝ) ^ M) : ℝ) / (2 : ℝ) ^ M)
        (((Nat.floor (x * (2 : ℝ) ^ M) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) := by
  set cx := Nat.floor (x * (2 : ℝ) ^ M)
  set cu := Nat.floor (u * (2 : ℝ) ^ M)
  obtain ⟨hcx_lt, hx_lo, hx_hi⟩ := floor_mul_two_pow_mem_cell M hx
  obtain ⟨hcu_lt, hu_lo, hu_hi⟩ := floor_mul_two_pow_mem_cell M hu
  constructor
  · intro heq
    have hdig : ∀ j, QMC.digit 2 cx j = QMC.digit 2 cu j := fun j ↦ by
      by_cases hj : j < M
      · have hdx := QMC.realDigit_of_mem_cell (b := 2) (by norm_num) (a := M - 1 - j) (by omega)
          hx_lo hx_hi
        have hdu := QMC.realDigit_of_mem_cell (b := 2) (by norm_num) (a := M - 1 - j) (by omega)
          hu_lo hu_hi
        have hidx : M - 1 - (M - 1 - j) = j := by omega
        rw [hidx] at hdx hdu
        rw [← hdx, ← hdu, heq (M - 1 - j) (by omega)]
      · push Not at hj
        rw [QMC.digit_eq_zero_of_lt (hcx_lt.trans_le (Nat.pow_le_pow_right (by norm_num) hj)),
          QMC.digit_eq_zero_of_lt (hcu_lt.trans_le (Nat.pow_le_pow_right (by norm_num) hj))]
    have heq_c : cx = cu := QMC.nat_eq_of_digit_eq (by norm_num) hdig
    rw [heq_c]
    exact ⟨hu_lo, hu_hi⟩
  · intro humem a ha
    rw [QMC.realDigit_of_mem_cell (b := 2) (by norm_num) ha hx_lo hx_hi,
      QMC.realDigit_of_mem_cell (b := 2) (by norm_num) ha humem.1 humem.2]

private lemma continuousOn_integral_kernel1D_mul (g : ℝ → ℝ) (C : ℝ)
    (hg_int : ∀ u ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable (fun v ↦ kernel1D u v * g v) volume 0 1)
    (hg_bd : ∀ v ∈ Set.Icc (0 : ℝ) 1, |g v| ≤ C) (hC : 0 ≤ C) :
    ContinuousOn (fun u ↦ ∫ v in (0 : ℝ)..1, kernel1D u v * g v) (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  refine ⟨ε / (9 * C + 1), div_pos hε (by positivity), fun w hw huw ↦ ?_⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hg_int w hw) (hg_int u hu),
    ← Real.norm_eq_abs]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 9 * C * |w - u|) (f := fun v ↦ kernel1D w v * g v - kernel1D u v * g v)
    fun v hv ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hv
      have hv' : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      calc |kernel1D w v - kernel1D u v| * |g v|
          ≤ (9 * (|w - u| + |v - v|)) * C :=
            mul_le_mul (kernel1D_abs_sub_le hw hv' hu hv') (hg_bd v hv') (abs_nonneg _)
              (by positivity)
        _ = 9 * C * |w - u| := by simp; ring
  rw [sub_zero, abs_one, mul_one] at hbd
  rw [Real.dist_eq] at huw
  calc ‖∫ v in (0 : ℝ)..1, kernel1D w v * g v - kernel1D u v * g v‖
      ≤ 9 * C * |w - u| := hbd
    _ ≤ (9 * C + 1) * |w - u| := by nlinarith [abs_nonneg (w - u)]
    _ < (9 * C + 1) * (ε / (9 * C + 1)) := mul_lt_mul_of_pos_left huw (by positivity)
    _ = ε := by field_simp

private lemma continuousOn_kernel1D_right {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (kernel1D u) (Set.Icc (0 : ℝ) 1) := by
  have hcongr : Set.EqOn (kernel1D u) (fun v ↦ 3 * (1 / 2 - |u - v| + (u - v) ^ 2))
      (Set.Icc (0 : ℝ) 1) := fun v hv ↦ kernel1D_eq hu hv
  exact ContinuousOn.congr (Continuous.continuousOn (by fun_prop)) hcongr

/-- Exact Walsh–Fourier series expansion of the 1D periodic discrepancy kernel $K_1(x, y)$
for all $x, y \in [0, 1)$. -/
theorem kernel1D_eq_tsum_walsh2 {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    kernel1D x y = ∑' p : ℕ × ℕ, rho1D p.1 p.2 * walsh2 p.1 x * walsh2 p.2 y := by
  let f : ℕ × ℕ → ℝ := fun p ↦ rho1D p.1 p.2 * walsh2 p.1 x * walsh2 p.2 y
  have hsumm : Summable f :=
    summable_abs_rho1D.of_norm_bounded fun p ↦ by
      simp [f, Real.norm_eq_abs, walsh2_abs_eq_one]
  let S : ℕ → ℝ := fun M ↦
    ∑ k ∈ Finset.range (2 ^ M), ∑ l ∈ Finset.range (2 ^ M), f (k, l)
  have hexh : Filter.Tendsto (fun M : ℕ ↦ Finset.range (2 ^ M) ×ˢ Finset.range (2 ^ M))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun p ↦ max p.1 p.2) + 1, fun M hM ↦ ?_⟩
    intro ⟨a, b⟩ hab
    have hle : max a b ≤ s.sup (fun p ↦ max p.1 p.2) :=
      Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2) hab
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have ha_lt : a < M := by omega
    have hb_lt : b < M := by omega
    exact ⟨ha_lt.trans (Nat.lt_pow_self one_lt_two), hb_lt.trans (Nat.lt_pow_self one_lt_two)⟩
  have hS_tsum : Filter.Tendsto S Filter.atTop (nhds (∑' p : ℕ × ℕ, f p)) := by
    have hcomp := hsumm.hasSum.comp hexh
    refine hcomp.congr fun M ↦ ?_
    dsimp only [Function.comp_apply, S]
    exact Finset.sum_product' (Finset.range (2 ^ M)) (Finset.range (2 ^ M)) (fun k l ↦ f (k, l))
  have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
  have hy_icc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.le⟩
  have hS_cell (M : ℕ) :
      let cx := Nat.floor (x * (2 : ℝ) ^ M)
      let cy := Nat.floor (y * (2 : ℝ) ^ M)
      S M = (2 : ℝ) ^ (2 * M) *
        ∫ u in ((cx : ℝ) / (2 : ℝ) ^ M)..(((cx + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M),
          ∫ v in ((cy : ℝ) / (2 : ℝ) ^ M)..(((cy + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M),
            kernel1D u v := by
    intro cx cy
    have hk_int (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (l : ℕ) :
        IntervalIntegrable (fun v ↦ kernel1D u v * (walsh2 l y * walsh2 l v)) volume 0 1 := by
      have hc : IntervalIntegrable (fun v ↦ kernel1D u v * walsh2 l v) volume 0 1 :=
        (intervalIntegrable_walsh2 l).continuousOn_mul
          (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ continuousOn_kernel1D_right hu)
      exact (hc.const_mul (walsh2 l y)).congr fun v _ ↦ by ring
    have hsum_v_int (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        IntervalIntegrable (fun v ↦ kernel1D u v *
          ∑ l ∈ Finset.range (2 ^ M), walsh2 l y * walsh2 l v) volume 0 1 := by
      have hc : IntervalIntegrable
          (∑ l ∈ Finset.range (2 ^ M), fun v ↦ kernel1D u v * (walsh2 l y * walsh2 l v))
          volume 0 1 :=
        IntervalIntegrable.sum _ fun l _ ↦ hk_int u hu l
      exact hc.congr fun v _ ↦ by simp only [Finset.sum_apply, Finset.mul_sum]
    have hcont_l (l : ℕ) :
        ContinuousOn (fun u ↦ ∫ v in (0 : ℝ)..1, kernel1D u v * (walsh2 l y * walsh2 l v))
          (Set.Icc (0 : ℝ) 1) :=
      continuousOn_integral_kernel1D_mul (fun v ↦ walsh2 l y * walsh2 l v) 1
        (fun u hu ↦ hk_int u hu l)
        (fun v _ ↦ by rw [abs_mul, walsh2_abs_eq_one, walsh2_abs_eq_one, mul_one]) zero_le_one
    have hu_int (k l : ℕ) :
        IntervalIntegrable (fun u ↦ (walsh2 k x * walsh2 k u) *
          ∫ v in (0 : ℝ)..1, kernel1D u v * (walsh2 l y * walsh2 l v)) volume 0 1 := by
      have hi := (intervalIntegrable_walsh2 k).mul_continuousOn
        (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcont_l l)
      exact (hi.const_mul (walsh2 k x)).congr fun u _ ↦ by ring
    have hcont_sum :
        ContinuousOn (fun u ↦ ∫ v in (0 : ℝ)..1, kernel1D u v *
          ∑ l ∈ Finset.range (2 ^ M), walsh2 l y * walsh2 l v) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_integral_kernel1D_mul _ ((2 : ℝ) ^ M)
        (fun u hu ↦ hsum_v_int u hu)
        (fun v _ ↦ by
          calc |∑ l ∈ Finset.range (2 ^ M), walsh2 l y * walsh2 l v|
              ≤ ∑ l ∈ Finset.range (2 ^ M), |walsh2 l y * walsh2 l v| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = (2 : ℝ) ^ M := by
                simp only [abs_mul, walsh2_abs_eq_one, mul_one, Finset.sum_const,
                  Finset.card_range, nsmul_eq_mul]; push_cast; ring)
        (by positivity)
    have hstep1 : S M = ∫ u in (0 : ℝ)..1,
        (∑ k ∈ Finset.range (2 ^ M), walsh2 k x * walsh2 k u) *
          ∫ v in (0 : ℝ)..1, kernel1D u v *
            (∑ l ∈ Finset.range (2 ^ M), walsh2 l y * walsh2 l v) := by
      have hterm (k l : ℕ) :
          f (k, l) = ∫ u in (0 : ℝ)..1, (walsh2 k x * walsh2 k u) *
            ∫ v in (0 : ℝ)..1, kernel1D u v * (walsh2 l y * walsh2 l v) := by
        dsimp only [f]
        rw [rho1D_def, ← intervalIntegral.integral_mul_const,
          ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
          ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun v _ ↦ by ring
      simp_rw [S, hterm]
      have hinner (k : ℕ) :
          ∑ l ∈ Finset.range (2 ^ M), ∫ u in (0 : ℝ)..1, (walsh2 k x * walsh2 k u) *
              ∫ v in (0 : ℝ)..1, kernel1D u v * (walsh2 l y * walsh2 l v) =
            ∫ u in (0 : ℝ)..1, (walsh2 k x * walsh2 k u) *
              ∫ v in (0 : ℝ)..1, kernel1D u v *
                ∑ l ∈ Finset.range (2 ^ M), walsh2 l y * walsh2 l v := by
        rw [← intervalIntegral.integral_finsetSum fun l _ ↦ hu_int k l]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hu
        rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun l _ ↦ hk_int u hu l]
        congr 1; refine intervalIntegral.integral_congr fun v _ ↦ ?_
        rw [Finset.mul_sum]
      simp_rw [hinner]
      have houter_int (k : ℕ) :
          IntervalIntegrable (fun u ↦ (walsh2 k x * walsh2 k u) *
            ∫ v in (0 : ℝ)..1, kernel1D u v *
              ∑ l ∈ Finset.range (2 ^ M), walsh2 l y * walsh2 l v) volume 0 1 :=
        (((intervalIntegrable_walsh2 k).mul_continuousOn
          (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcont_sum)).const_mul
            (walsh2 k x)).congr fun u _ ↦ by ring
      rw [← intervalIntegral.integral_finsetSum fun k _ ↦ houter_int k]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hstep1]
    have hax : (0 : ℝ) ≤ (cx : ℝ) / (2 : ℝ) ^ M := by positivity
    have hbx : ((cx + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M ≤ 1 := by
      rw [div_le_one (by positivity)]
      dsimp [cx]
      exact_mod_cast Nat.succ_le_of_lt (floor_mul_two_pow_mem_cell M hx).1
    have hcx_le : (cx : ℝ) / (2 : ℝ) ^ M ≤ ((cx + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M := by
      gcongr; exact_mod_cast Nat.le_succ cx
    have hay : (0 : ℝ) ≤ (cy : ℝ) / (2 : ℝ) ^ M := by positivity
    have hby : ((cy + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M ≤ 1 := by
      rw [div_le_one (by positivity)]
      dsimp [cy]
      exact_mod_cast Nat.succ_le_of_lt (floor_mul_two_pow_mem_cell M hy).1
    have hcy_le : (cy : ℝ) / (2 : ℝ) ^ M ≤ ((cy + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M := by
      gcongr; exact_mod_cast Nat.le_succ cy
    let Ix : Set ℝ := Set.Ico ((cx : ℝ) / (2 : ℝ) ^ M) (((cx + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)
    let Iy : Set ℝ := Set.Ico ((cy : ℝ) / (2 : ℝ) ^ M) (((cy + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)
    have hIx_sub : Ix ⊆ Set.Ico (0 : ℝ) 1 := fun _ ht ↦ ⟨hax.trans ht.1, ht.2.trans_le hbx⟩
    have hIy_sub : Iy ⊆ Set.Ico (0 : ℝ) 1 := fun _ ht ↦ ⟨hay.trans ht.1, ht.2.trans_le hby⟩
    have hae_out :
        ∀ᵐ u : ℝ, u ∈ Set.uIoc (0 : ℝ) 1 →
          (∑ k ∈ Finset.range (2 ^ M), walsh2 k x * walsh2 k u) *
            (∫ v in (0 : ℝ)..1, kernel1D u v *
              ∑ l ∈ Finset.range (2 ^ M), walsh2 l y * walsh2 l v) =
          Ix.indicator (fun u ↦ (2 : ℝ) ^ M * ((2 : ℝ) ^ M *
            ∫ v in ((cy : ℝ) / (2 : ℝ) ^ M)..(((cy + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M),
              kernel1D u v)) u := by
      filter_upwards [ae_ne_real 1] with u hu1 hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu0 : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu.1.le, lt_of_le_of_ne hu.2 hu1⟩
      have hv_ae :
          ∀ᵐ v : ℝ, v ∈ Set.uIoc (0 : ℝ) 1 →
            kernel1D u v * ∑ l ∈ Finset.range (2 ^ M), walsh2 l y * walsh2 l v =
              Iy.indicator (fun v ↦ (2 : ℝ) ^ M * kernel1D u v) v := by
        filter_upwards [ae_ne_real 1] with v hv1 hv
        rw [Set.uIoc_of_le zero_le_one] at hv
        have hv0 : v ∈ Set.Ico (0 : ℝ) 1 := ⟨hv.1.le, lt_of_le_of_ne hv.2 hv1⟩
        rw [sum_walsh2_dirichletKernel]
        have hiff := realDigit_eq_iff_mem_cell M hy hv0
        by_cases hvy : v ∈ Iy
        · have hy_dig : ∀ a < M, QMC.realDigit 2 y a = QMC.realDigit 2 v a := hiff.mpr hvy
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy_dig h), Set.indicator_of_mem hvy]; ring
        · have hy_dig : ¬ ∀ a < M, QMC.realDigit 2 y a = QMC.realDigit 2 v a :=
            fun h ↦ hvy (hiff.mp h)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy_dig), mul_zero, Set.indicator_of_notMem hvy]
      have hv_int : ∫ v in (0 : ℝ)..1,
          kernel1D u v * ∑ l ∈ Finset.range (2 ^ M), walsh2 l y * walsh2 l v =
          (2 : ℝ) ^ M * ∫ v in ((cy : ℝ) / (2 : ℝ) ^ M)..(((cy + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M),
            kernel1D u v := by
        rw [intervalIntegral.integral_congr_ae hv_ae,
          intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
          setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hIy_sub,
          integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcy_le,
          intervalIntegral.integral_const_mul]
      rw [hv_int, sum_walsh2_dirichletKernel]
      have hiff := realDigit_eq_iff_mem_cell M hx hu0
      by_cases hux : u ∈ Ix
      · have hx_dig : ∀ a < M, QMC.realDigit 2 x a = QMC.realDigit 2 u a := hiff.mpr hux
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx_dig h), Set.indicator_of_mem hux]
      · have hx_dig : ¬ ∀ a < M, QMC.realDigit 2 x a = QMC.realDigit 2 u a :=
          fun h ↦ hux (hiff.mp h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx_dig), zero_mul, Set.indicator_of_notMem hux]
    rw [intervalIntegral.integral_congr_ae hae_out,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hIx_sub,
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcx_le,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      show (2 : ℝ) ^ (2 * M) = (2 : ℝ) ^ M * (2 : ℝ) ^ M by rw [two_mul, pow_add]]
    ring
  have hS_lim : Filter.Tendsto S Filter.atTop (nhds (kernel1D x y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ M : ℕ, ‖S M - kernel1D x y‖ ≤ 18 / (2 : ℝ) ^ M := fun M ↦ by
      set cx := Nat.floor (x * (2 : ℝ) ^ M)
      set cy := Nat.floor (y * (2 : ℝ) ^ M)
      obtain ⟨hcx_lt, hx_lo, hx_hi⟩ := floor_mul_two_pow_mem_cell M hx
      obtain ⟨hcy_lt, hy_lo, hy_hi⟩ := floor_mul_two_pow_mem_cell M hy
      let ax : ℝ := (cx : ℝ) / (2 : ℝ) ^ M
      let bx : ℝ := ((cx + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M
      let ay : ℝ := (cy : ℝ) / (2 : ℝ) ^ M
      let byy : ℝ := ((cy + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M
      have hax : 0 ≤ ax := by positivity
      have hbx : bx ≤ 1 := by
        dsimp [bx]; rw [div_le_one (by positivity)]
        dsimp [cx]; exact_mod_cast Nat.succ_le_of_lt hcx_lt
      have hay : 0 ≤ ay := by positivity
      have hby : byy ≤ 1 := by
        dsimp [byy]; rw [div_le_one (by positivity)]
        dsimp [cy]; exact_mod_cast Nat.succ_le_of_lt hcy_lt
      have habx : ax ≤ bx := by dsimp [ax, bx]; gcongr; exact_mod_cast Nat.le_succ cx
      have haby : ay ≤ byy := by dsimp [ay, byy]; gcongr; exact_mod_cast Nat.le_succ cy
      have hlenx : bx - ax = 1 / (2 : ℝ) ^ M := by dsimp [ax, bx]; push_cast; ring
      have hleny : byy - ay = 1 / (2 : ℝ) ^ M := by dsimp [ay, byy]; push_cast; ring
      have h2M : (2 : ℝ) ^ (2 * M) = (2 : ℝ) ^ M * (2 : ℝ) ^ M := by rw [two_mul, pow_add]
      have hkxy : kernel1D x y =
          (2 : ℝ) ^ (2 * M) * ∫ u in ax..bx, ∫ v in ay..byy, kernel1D x y := by
        simp only [intervalIntegral.integral_const, smul_eq_mul, hlenx, hleny, h2M]
        have hpos : (2 : ℝ) ^ M ≠ 0 := by positivity
        field_simp [hpos]
      have hint1 (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
          IntervalIntegrable (fun v ↦ kernel1D u v) volume ay byy :=
        ((continuousOn_kernel1D_right hu).mono fun v hv ↦ by
          rw [Set.uIcc_of_le haby] at hv
          exact ⟨hay.trans hv.1, hv.2.trans hby⟩).intervalIntegrable
      have hcont_outer : ContinuousOn (fun u ↦ ∫ v in ay..byy, kernel1D u v) (Set.Icc ax bx) := by
        have hm : ContinuousOn (fun u ↦ ∫ v in ay..byy, kernel1D u v) (Set.Icc (0 : ℝ) 1) := by
          rw [Metric.continuousOn_iff]
          intro u hu ε hε
          refine ⟨ε / 10, div_pos hε (by norm_num), fun w hw huw ↦ ?_⟩
          rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint1 w hw) (hint1 u hu),
            ← Real.norm_eq_abs]
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := ay) (b := byy)
            (C := 9 * |w - u|) (f := fun v ↦ kernel1D w v - kernel1D u v) fun v hv ↦ by
              rw [Set.uIoc_of_le haby] at hv
              have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hay.trans hv.1.le, hv.2.trans hby⟩
              have hsub := kernel1D_abs_sub_le hw hv01 hu hv01
              simp only [sub_self, abs_zero, add_zero] at hsub
              simpa [Real.norm_eq_abs] using hsub
          have hlen_le : |byy - ay| ≤ 1 := by
            rw [abs_of_nonneg (sub_nonneg.mpr haby), hleny]
            exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
          rw [Real.dist_eq] at huw
          calc ‖∫ v in ay..byy, kernel1D w v - kernel1D u v‖
              ≤ 9 * |w - u| * |byy - ay| := hbd
            _ ≤ 9 * |w - u| * 1 := mul_le_mul_of_nonneg_left hlen_le (by positivity)
            _ < 10 * (ε / 10) := by nlinarith [abs_nonneg (w - u)]
            _ = ε := by ring
        exact hm.mono fun u hu ↦ ⟨hax.trans hu.1, hu.2.trans hbx⟩
      have hint2 : IntervalIntegrable (fun u ↦ ∫ v in ay..byy, kernel1D u v) volume ax bx :=
        (Set.uIcc_of_le habx ▸ hcont_outer).intervalIntegrable
      rw [hS_cell M, hkxy, ← mul_sub,
        ← intervalIntegral.integral_sub hint2 intervalIntegrable_const]
      have hcongr :
          ∫ u in ax..bx, ((∫ v in ay..byy, kernel1D u v) - ∫ _ in ay..byy, kernel1D x y) =
            ∫ u in ax..bx, ∫ v in ay..byy, (kernel1D u v - kernel1D x y) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le habx] at hu
        have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hax.trans hu.1, hu.2.trans hbx⟩
        exact (intervalIntegral.integral_sub (hint1 u hu01) intervalIntegrable_const).symm
      rw [hcongr, norm_mul, Real.norm_of_nonneg (by positivity)]
      have hbd_outer := intervalIntegral.norm_integral_le_of_norm_le_const (a := ax) (b := bx)
        (C := (18 / (2 : ℝ) ^ M) * (1 / (2 : ℝ) ^ M))
        (f := fun u ↦ ∫ v in ay..byy, (kernel1D u v - kernel1D x y)) fun u hu ↦ by
          rw [Set.uIoc_of_le habx] at hu
          have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hax.trans hu.1.le, hu.2.trans hbx⟩
          have hux : |u - x| ≤ 1 / (2 : ℝ) ^ M := by
            rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hx_lo, hx_hi.le, hlenx]
          have hbd_inner := intervalIntegral.norm_integral_le_of_norm_le_const (a := ay) (b := byy)
            (C := 18 / (2 : ℝ) ^ M) (f := fun v ↦ kernel1D u v - kernel1D x y) fun v hv ↦ by
              rw [Set.uIoc_of_le haby] at hv
              have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hay.trans hv.1.le, hv.2.trans hby⟩
              have hvy : |v - y| ≤ 1 / (2 : ℝ) ^ M := by
                rw [abs_le]; constructor <;> linarith [hv.1, hv.2, hy_lo, hy_hi.le, hleny]
              rw [Real.norm_eq_abs]
              calc |kernel1D u v - kernel1D x y|
                  ≤ 9 * (|u - x| + |v - y|) := kernel1D_abs_sub_le hu01 hv01 hx_icc hy_icc
                _ ≤ 9 * (1 / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ M) := by gcongr
                _ = 18 / (2 : ℝ) ^ M := by ring
          rw [abs_of_nonneg (sub_nonneg.mpr haby), hleny] at hbd_inner
          exact hbd_inner
      rw [abs_of_nonneg (sub_nonneg.mpr habx), hlenx] at hbd_outer
      calc (2 : ℝ) ^ (2 * M) * ‖∫ u in ax..bx, ∫ v in ay..byy, (kernel1D u v - kernel1D x y)‖
          ≤ (2 : ℝ) ^ (2 * M) * ((18 / (2 : ℝ) ^ M) * (1 / (2 : ℝ) ^ M) * (1 / (2 : ℝ) ^ M)) :=
            mul_le_mul_of_nonneg_left hbd_outer (by positivity)
        _ = 18 / (2 : ℝ) ^ M := by
            rw [h2M]; have hpos : (2 : ℝ) ^ M ≠ 0 := by positivity
            field_simp [hpos]
    have hzero : Filter.Tendsto (fun M : ℕ ↦ 18 / (2 : ℝ) ^ M) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero
  exact tendsto_nhds_unique hS_lim hS_tsum

/-- Summability of the Walsh–Fourier series for the squared periodic $L_2$-discrepancy of any
point configuration in $[0, 1)^d$. -/
theorem summable_rhoMulti_mul_walsh2_sums {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    Summable fun p : {p : (Fin d → ℕ) × (Fin d → ℕ) // p.1 ≠ 0 ∧ p.2 ≠ 0} ↦
      rhoMulti p.1.1 p.1.2 *
        (∑ n : Fin N, walsh2Multi p.1.1 (P n)) *
        (∑ q : Fin N, walsh2Multi p.1.2 (P q)) := by
  have hall : Summable fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
      rhoMulti p.1 p.2 *
        (∑ n : Fin N, walsh2Multi p.1 (P n)) *
        (∑ q : Fin N, walsh2Multi p.2 (P q)) := by
    refine ((summable_abs_rhoMulti d).mul_right ((N : ℝ) ^ 2)).of_norm_bounded fun p ↦ ?_
    have hbd (k : Fin d → ℕ) : |∑ n : Fin N, walsh2Multi k (P n)| ≤ (N : ℝ) := by
      calc |∑ n : Fin N, walsh2Multi k (P n)|
          ≤ ∑ n : Fin N, |walsh2Multi k (P n)| := Finset.abs_sum_le_sum_abs _ _
        _ = (N : ℝ) := by simp [walsh2Multi_abs_eq_one]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |rhoMulti p.1 p.2| * |∑ n : Fin N, walsh2Multi p.1 (P n)| *
          |∑ q : Fin N, walsh2Multi p.2 (P q)|
        ≤ |rhoMulti p.1 p.2| * (N : ℝ) * (N : ℝ) := by
          gcongr
          · exact hbd p.1
          · exact hbd p.2
      _ = |rhoMulti p.1 p.2| * (N : ℝ) ^ 2 := by ring
  exact hall.subtype _

/-- Walsh-series expansion of the squared unnormalized periodic $L_2$-discrepancy for every
point configuration in $[0, 1)^d$. -/
theorem l2PeriodicDiscrepancySq_eq_tsum_walsh2 {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ h, P h ∈ unitCube d) :
    NumberTheory.Discrepancy.l2PeriodicDiscrepancySq P =
      (1 / (3 : ℝ) ^ d) *
        ∑' p : {p : (Fin d → ℕ) × (Fin d → ℕ) // p.1 ≠ 0 ∧ p.2 ≠ 0},
          rhoMulti p.1.1 p.1.2 *
            (∑ n : Fin N, walsh2Multi p.1.1 (P n)) *
            (∑ q : Fin N, walsh2Multi p.1.2 (P q)) := by
  let g : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun p ↦
    rhoMulti p.1 p.2 *
      (∑ n : Fin N, walsh2Multi p.1 (P n)) *
      (∑ q : Fin N, walsh2Multi p.2 (P q))
  have hpair (n q : Fin N) :
      HasSum (fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
          rhoMulti p.1 p.2 * walsh2Multi p.1 (P n) * walsh2Multi p.2 (P q))
        ((3 : ℝ) ^ d * ∏ i : Fin d, (1 / 2 - |P n i - P q i| + (P n i - P q i) ^ 2)) := by
    have h1 (i : Fin d) :
        HasSum (fun a : ℕ × ℕ ↦ rho1D a.1 a.2 * walsh2 a.1 (P n i) * walsh2 a.2 (P q i))
          (kernel1D (P n i) (P q i)) := by
      have hsumm : Summable fun a : ℕ × ℕ ↦
          rho1D a.1 a.2 * walsh2 a.1 (P n i) * walsh2 a.2 (P q i) :=
        summable_abs_rho1D.of_norm_bounded fun a ↦ by
          simp [Real.norm_eq_abs, walsh2_abs_eq_one]
      rw [kernel1D_eq_tsum_walsh2 (mem_unitCube.mp (hP n) i)
        (mem_unitCube.mp (hP q) i)]
      exact hsumm.hasSum
    have h1n (i : Fin d) :
        Summable fun a : ℕ × ℕ ↦ ‖rho1D a.1 a.2 * walsh2 a.1 (P n i) * walsh2 a.2 (P q i)‖ :=
      summable_abs_rho1D.congr fun a ↦ by
        simp [Real.norm_eq_abs, walsh2_abs_eq_one]
    have hprod := (hasSum_fin_prod_real _ _ h1 h1n).1
    convert hprod using 1
    · ext p
      simp only [rhoMulti_def, walsh2Multi_def, ← Finset.prod_mul_distrib]
    · have hK : ∀ i : Fin d, kernel1D (P n i) (P q i) =
          3 * (1 / 2 - |P n i - P q i| + (P n i - P q i) ^ 2) := fun i ↦ by
        have hn := mem_unitCube.mp (hP n) i
        have hq := mem_unitCube.mp (hP q) i
        exact kernel1D_eq ⟨hn.1, hn.2.le⟩ ⟨hq.1, hq.2.le⟩
      simp_rw [hK, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_all :
      HasSum g ((3 : ℝ) ^ d * ∑ n : Fin N, ∑ q : Fin N,
        ∏ i : Fin d, (1 / 2 - |P n i - P q i| + (P n i - P q i) ^ 2)) := by
    convert hasSum_sum (s := Finset.univ) fun n _ ↦
      hasSum_sum (s := Finset.univ) fun q _ ↦ hpair n q using 1
    · ext ⟨k, l⟩
      simp only [g, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    · simp_rw [Finset.mul_sum]
  have htsum_eq := hsum_all.tsum_eq
  have htsum_split : ∑' p : (Fin d → ℕ) × (Fin d → ℕ), g p =
      g (0, 0) + ∑' p : {p : (Fin d → ℕ) × (Fin d → ℕ) // p.1 ≠ 0 ∧ p.2 ≠ 0}, g p.1 := by
    rw [hsum_all.summable.tsum_eq_add_tsum_ite (0 : (Fin d → ℕ) × (Fin d → ℕ))]
    congr 1
    have hsupp : Function.support
        (fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦ if p = 0 then 0 else g p) ⊆
        {p : (Fin d → ℕ) × (Fin d → ℕ) | p.1 ≠ 0 ∧ p.2 ≠ 0} := by
      rintro ⟨k, l⟩ hk
      by_contra hnot
      apply hk
      by_cases hkl0 : (k, l) = 0
      · simp [hkl0]
      · simp only [hkl0, ↓reduceIte, g]
        rcases eq_or_ne k 0 with rfl | hk_ne
        · have hl_ne : l ≠ 0 := fun h ↦ hkl0 (Prod.ext rfl h)
          simp [hl_ne]
        · have hl_eq : l = 0 := by
            by_contra hl_ne
            exact hnot ⟨hk_ne, hl_ne⟩
          subst hl_eq
          simp [hk_ne]
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    refine tsum_congr fun p ↦ ?_
    have hp0 : p.1 ≠ 0 := fun h ↦ p.2.1 (by rw [h]; rfl)
    simp [ite_eq_right_iff.mpr fun h ↦ absurd h hp0]
  have hg0 : g (0, 0) = (N : ℝ) ^ 2 := by
    simp [g]; ring
  rw [htsum_split, hg0] at htsum_eq
  rw [NumberTheory.Discrepancy.l2PeriodicDiscrepancySq_eq_warnock
    (by simpa [mem_unitCube] using hP)]
  have h3pos : (3 : ℝ) ^ d ≠ 0 := by positivity
  set S : ℝ := ∑ n : Fin N, ∑ q : Fin N,
    ∏ i : Fin d, (1 / 2 - |P n i - P q i| + (P n i - P q i) ^ 2)
  rw [show S = ((N : ℝ) ^ 2 +
      ∑' p : {p : (Fin d → ℕ) × (Fin d → ℕ) // p.1 ≠ 0 ∧ p.2 ≠ 0}, g p.1) / (3 : ℝ) ^ d by
    rw [eq_div_iff h3pos]; linarith]
  ring

/-- Exact Walsh-series representation of the squared normalized periodic $L_2$-discrepancy
for any point configuration in $[0, 1)^d$. -/
theorem periodicL2Discrepancy_sq_eq_tsum_walsh2 {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ h, P h ∈ unitCube d) :
    (periodicL2Discrepancy P) ^ 2 =
      (1 / ((3 : ℝ) ^ d * (N : ℝ) ^ 2)) *
        ∑' p : {p : (Fin d → ℕ) × (Fin d → ℕ) // p.1 ≠ 0 ∧ p.2 ≠ 0},
          rhoMulti p.1.1 p.1.2 *
            (∑ n : Fin N, walsh2Multi p.1.1 (P n)) *
            (∑ q : Fin N, walsh2Multi p.1.2 (P q)) := by
  rw [periodicL2Discrepancy_sq, l2PeriodicDiscrepancySq_eq_tsum_walsh2 hP]
  ring

end Papers.arxiv_2212_05747
