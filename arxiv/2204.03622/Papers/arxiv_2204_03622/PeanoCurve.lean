module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, and
Saurabh Verma, "Fractal dimension for a class of complex-valued fractal interpolation
functions", arXiv:2204.03622 (v1), https://arxiv.org/abs/2204.03622. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2204_03622.GraphDimension

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate

/-!
# Peano's `1/2`-Hölder Space-Filling Curve and Coordinate Graph Dimensions

Formalizes Peano's continuous space-filling curve `g = (g₁, g₂) : [0, 1] → [0, 1] × [0, 1]` and
its complex counterpart `f = g₁ + i g₂ : [0, 1] → ℂ` from Remark 3.6 of Verma, Priyadarshi, and
Verma (`arXiv:2204.03622v1`, `main.tex`, lines 336–338), proving:
- `1/2`-Hölder continuity of `g₁`, `g₂`, `g`, and `f` on `[0, 1]`;
- space-filling surjectivity `g '' [0, 1] = [0, 1] × [0, 1]`;
- exact Hausdorff, box-counting, and packing dimensions `dimH(G(g₁)) = dimH(G(g₂)) = 3 / 2` for
  each real coordinate graph via Lebesgue measure preservation and the mass-distribution principle;
- `2 ≤ dimH(G(g))` and `2 ≤ dimH(G(f))` via Lemma 3.5 (`Complex.dimH_graphOn_eq_prod`).

## Main declarations

- `Real.peanoFst`, `Real.peanoSnd`, `Real.continuous_peanoFst`, `Real.continuous_peanoSnd`,
  `Real.peanoFst_mem_Icc`, `Real.peanoSnd_mem_Icc`, `Real.holderOnWith_peanoFst`,
  `Real.holderOnWith_peanoSnd`: the two real-valued coordinate functions of Peano's curve on
  `[0, 1]`, constructed via `Dynamics.univariateFIF` and shown to be `1/2`-Hölder continuous.
- `Real.dimH_graphOn_peanoFst`, `Real.dimH_graphOn_peanoSnd`, `Real.hasBoxDim_graphOn_peanoFst`,
  `Real.hasBoxDim_graphOn_peanoSnd`, `Real.packingDim_graphOn_peanoFst`,
  `Real.packingDim_graphOn_peanoSnd`: exact `3 / 2` Hausdorff, box-counting, and packing dimensions
  of both coordinate graphs over `[0, 1]`.
- `Complex.peanoPairCurve`, `Complex.peanoComplexCurve`, `Complex.image_peanoPairCurve_Icc`,
  `Complex.holderOnWith_peanoPairCurve`, `Complex.holderOnWith_peanoComplexCurve`,
  `Complex.two_le_dimH_graphOn_peanoPairCurve`, `Complex.two_le_dimH_graphOn_peanoComplexCurve`,
  `Complex.exists_peano_halfHolder_remark`: Peano's space-filling curve and complete formalization
  of Remark 3.6.

## Source correspondence

Formalizes `arXiv:2204.03622v1` (`main.tex`, Section 3, Remark 3.6, lines 336–338):
- `Real.peanoFst`, `Real.peanoSnd`, `Real.dimH_graphOn_peanoFst`, `Real.dimH_graphOn_peanoSnd`,
  `Complex.peanoPairCurve`, `Complex.image_peanoPairCurve_Icc`,
  `Complex.holderOnWith_peanoPairCurve`, `Complex.two_le_dimH_graphOn_peanoPairCurve`,
  `Complex.peanoComplexCurve`, `Complex.two_le_dimH_graphOn_peanoComplexCurve`,
  `Complex.exists_peano_halfHolder_remark`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2204_03622

/-! ### 1. General Nonary Self-Affine Coordinate Engine -/

section NonaryCoordinateEngine

private lemma nonary_unit_interval_bound {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 1))
    {α c : Fin 9 → ℝ} (habs : ∀ k : Fin 9, |α k| = 1 / 3)
    (himg : ∀ k : Fin 9, ∀ y ∈ Icc (0 : ℝ) 1, α k * y + c k ∈ Icc (0 : ℝ) 1)
    (hfunc : ∀ k : Fin 9, ∀ t ∈ Icc (0 : ℝ) 1, g ((t + (k : ℝ)) / 9) = α k * g t + c k) :
    ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (0 : ℝ) 1 := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont
  obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg_cont
  let D : ℝ := max (g t_max - 1) (-g t_min)
  have hD_le : ∀ t ∈ Icc (0 : ℝ) 1, g t - 1 ≤ D / 3 ∧ -g t ≤ D / 3 := by
    intro t ht
    have ht_cov : t ∈ ⋃ k : Fin 9, Icc ((k : ℝ) / 9) (((k : ℝ) + 1) / 9) := by
      have h0 : (0 : ℝ) = ((0 : Fin 10) : ℝ) / 9 := by norm_num
      have h1 : (1 : ℝ) = ((Fin.last 9 : Fin 10) : ℝ) / 9 := by norm_num [Fin.last]
      have hmono : Monotone (fun n : Fin 10 ↦ (n : ℝ) / 9) := fun i j hij ↦
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num)
      have hu := _root_.Dynamics.iUnion_Icc_eq_Icc hmono
      rw [← h0, ← h1] at hu
      have ht' := hu.symm ▸ ht
      simp only [mem_iUnion, mem_Icc, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
        Nat.cast_one] at ht' ⊢
      exact ht'
    obtain ⟨k, hk⟩ := mem_iUnion.mp ht_cov
    let u : ℝ := 9 * t - (k : ℝ)
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have htu : (u + (k : ℝ)) / 9 = t := by dsimp [u]; ring
    have hg_eq : g t = α k * g u + c k := by rw [← htu, hfunc k u hu]
    have hg_u_max : g u ≤ g t_max := hmax hu
    have hg_u_min : g t_min ≤ g u := hmin hu
    have hDu1 : g u - 1 ≤ D := by linarith [hg_u_max, le_max_left (g t_max - 1) (-g t_min)]
    have hDu0 : -g u ≤ D := by linarith [hg_u_min, le_max_right (g t_max - 1) (-g t_min)]
    have h0_mem := himg k 0 ⟨le_rfl, zero_le_one⟩
    have h1_mem := himg k 1 ⟨zero_le_one, le_rfl⟩
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 3)).mp (habs k) with hpos | hneg
    · rw [hg_eq, hpos]
      have hc1 : c k ≤ 2 / 3 := by linarith [h1_mem.2]
      have hc0 : 0 ≤ c k := by linarith [h0_mem.1]
      exact ⟨by linarith, by linarith⟩
    · rw [hg_eq, hneg]
      have hc1 : c k ≤ 1 := by linarith [h0_mem.2]
      have hc0 : 1 / 3 ≤ c k := by linarith [h1_mem.1]
      exact ⟨by linarith, by linarith⟩
  have hD_le_third : D ≤ D / 3 := max_le (hD_le t_max ht_max).1 (hD_le t_min ht_min).2
  have hD_nonpos : D ≤ 0 := by linarith
  intro t ht
  exact ⟨by linarith [(hD_le t ht).2], by linarith [(hD_le t ht).1]⟩

private lemma nonary_affine_on_grid {g : ℝ → ℝ} {α c : Fin 9 → ℝ}
    (habs : ∀ k : Fin 9, |α k| = 1 / 3)
    (hfunc : ∀ k : Fin 9, ∀ t ∈ Icc (0 : ℝ) 1, g ((t + (k : ℝ)) / 9) = α k * g t + c k) :
    ∀ n : ℕ, ∀ k : ℕ, k < 9 ^ n → ∃ sgn : ℝ, ∃ c₀ : ℝ, |sgn| = 1 ∧
      ∀ t ∈ Icc ((k : ℝ) / 9 ^ n) (((k : ℝ) + 1) / 9 ^ n),
        g t = sgn * (1 / 3 : ℝ) ^ n * g ((9 : ℝ) ^ n * t - (k : ℝ)) + c₀ := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    exact ⟨1, 0, by simp, fun t _ ↦ by simp⟩
  | succ n ih =>
    intro k hk
    have h9n_pos : (0 : ℝ) < (9 : ℝ) ^ n := by positivity
    have hq_lt : k / 9 ^ n < 9 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rwa [pow_succ'] at hk
    let q : Fin 9 := ⟨k / 9 ^ n, hq_lt⟩
    let r : ℕ := k % 9 ^ n
    have hr_lt : r < 9 ^ n := Nat.mod_lt k (by positivity)
    have hk_decomp : (k : ℝ) = (q : ℝ) * (9 : ℝ) ^ n + (r : ℝ) := by
      have hk_nat : k = q.1 * 9 ^ n + r := by dsimp [q, r]; rw [mul_comm, Nat.div_add_mod]
      exact_mod_cast hk_nat
    obtain ⟨sgn_r, c_r, hsgn_r, hgrid_r⟩ := ih r hr_lt
    let sgn_q : ℝ := 3 * α q
    have hsgn_q : |sgn_q| = 1 := by
      dsimp [sgn_q]; rw [abs_mul, abs_of_pos (by norm_num), habs q]; norm_num
    refine ⟨sgn_q * sgn_r, α q * c_r + c q, ?_, fun t ht ↦ ?_⟩
    · rw [abs_mul, hsgn_q, hsgn_r, mul_one]
    · let t' : ℝ := 9 * t - (q : ℝ)
      have ht'_grid : t' ∈ Icc ((r : ℝ) / 9 ^ n) (((r : ℝ) + 1) / 9 ^ n) := by
        rw [pow_succ'] at ht
        refine ⟨?_, ?_⟩
        · dsimp [t']; rw [div_le_iff₀ h9n_pos]
          have := ht.1; rw [hk_decomp] at this
          nlinarith [div_mul_cancel₀ ((q : ℝ) * 9 ^ n + r) (show (9 : ℝ) * 9 ^ n ≠ 0 by positivity)]
        · dsimp [t']; rw [le_div_iff₀ h9n_pos]
          have := ht.2; rw [hk_decomp] at this
          nlinarith [div_mul_cancel₀ ((q : ℝ) * 9 ^ n + r + 1)
            (show (9 : ℝ) * 9 ^ n ≠ 0 by positivity)]
      have ht'_unit : t' ∈ Icc (0 : ℝ) 1 :=
        ⟨(div_nonneg (Nat.cast_nonneg r) h9n_pos.le).trans ht'_grid.1,
          ht'_grid.2.trans ((div_le_one h9n_pos).mpr
            (by exact_mod_cast (by omega : r + 1 ≤ 9 ^ n)))⟩
      have hgt : g t = α q * g t' + c q := by
        have h := hfunc q t' ht'_unit
        rwa [show (t' + (q : ℝ)) / 9 = t by dsimp [t']; ring] at h
      have hgt' := hgrid_r t' ht'_grid
      have harg : (9 : ℝ) ^ n * t' - (r : ℝ) = (9 : ℝ) ^ (n + 1) * t - (k : ℝ) := by
        dsimp [t']; rw [hk_decomp, pow_succ']; ring
      rw [hgt, hgt', harg]
      have hα_eq : α q = sgn_q * (1 / 3 : ℝ) := by dsimp [sgn_q]; ring
      rw [hα_eq, pow_succ']
      ring

private lemma nonary_grid_oscillation {g : ℝ → ℝ}
    (hg_mem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (0 : ℝ) 1)
    {α c : Fin 9 → ℝ} (habs : ∀ k : Fin 9, |α k| = 1 / 3)
    (hfunc : ∀ k : Fin 9, ∀ t ∈ Icc (0 : ℝ) 1, g ((t + (k : ℝ)) / 9) = α k * g t + c k) :
    ∀ n : ℕ, ∀ k : ℕ, k < 9 ^ n →
      ∀ s ∈ Icc ((k : ℝ) / 9 ^ n) (((k : ℝ) + 1) / 9 ^ n),
      ∀ t ∈ Icc ((k : ℝ) / 9 ^ n) (((k : ℝ) + 1) / 9 ^ n),
        |g s - g t| ≤ (1 / 3 : ℝ) ^ n := by
  intro n k hk s hs t ht
  obtain ⟨sgn, c₀, hsgn, hgrid⟩ := nonary_affine_on_grid habs hfunc n k hk
  have h9n_pos : (0 : ℝ) < (9 : ℝ) ^ n := by positivity
  have hs_u : (9 : ℝ) ^ n * s - (k : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(div_le_iff₀ h9n_pos).mp hs.1],
      by linarith [(le_div_iff₀ h9n_pos).mp hs.2]⟩
  have ht_u : (9 : ℝ) ^ n * t - (k : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(div_le_iff₀ h9n_pos).mp ht.1],
      by linarith [(le_div_iff₀ h9n_pos).mp ht.2]⟩
  rw [hgrid s hs, hgrid t ht]
  rw [show sgn * (1 / 3 : ℝ) ^ n * g ((9 : ℝ) ^ n * s - (k : ℝ)) + c₀ -
      (sgn * (1 / 3 : ℝ) ^ n * g ((9 : ℝ) ^ n * t - (k : ℝ)) + c₀) =
      sgn * ((1 / 3 : ℝ) ^ n *
        (g ((9 : ℝ) ^ n * s - (k : ℝ)) - g ((9 : ℝ) ^ n * t - (k : ℝ)))) by ring]
  rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_nonneg (by positivity)]
  have hgs := hg_mem _ hs_u
  have hgt := hg_mem _ ht_u
  have hdiff : |g ((9 : ℝ) ^ n * s - (k : ℝ)) - g ((9 : ℝ) ^ n * t - (k : ℝ))| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hgs.1, hgt.2], by linarith [hgs.2, hgt.1]⟩
  exact mul_le_of_le_one_right (by positivity) hdiff

private lemma nonary_holderOnWith_half {g : ℝ → ℝ}
    (hg_mem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (0 : ℝ) 1)
    {α c : Fin 9 → ℝ} (habs : ∀ k : Fin 9, |α k| = 1 / 3)
    (hfunc : ∀ k : Fin 9, ∀ t ∈ Icc (0 : ℝ) 1, g ((t + (k : ℝ)) / 9) = α k * g t + c k) :
    HolderOnWith 6 (1 / 2 : ℝ≥0) g (Icc 0 1) := by
  have hgrid := nonary_grid_oscillation hg_mem habs hfunc
  have hpow_le : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      s ≤ t → t - s ≤ (1 / 9 : ℝ) ^ n → |g s - g t| ≤ 2 * (1 / 3 : ℝ) ^ n := by
    intro n s hs t ht hst hdist
    have h9n_pos : (0 : ℝ) < (9 : ℝ) ^ n := by positivity
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · have : t = 1 := le_antisymm ht.2 hst
      subst this; simp
    · let k : ℕ := ⌊(9 : ℝ) ^ n * s⌋₊
      have hk_lt : k < 9 ^ n := by
        have hlt : (9 : ℝ) ^ n * s < (9 ^ n : ℕ) := by push_cast; nlinarith
        exact (Nat.floor_lt' (by positivity)).mpr hlt
      have hs_k : s ∈ Icc ((k : ℝ) / 9 ^ n) (((k : ℝ) + 1) / 9 ^ n) :=
        ⟨(div_le_iff₀ h9n_pos).mpr (by
            rw [mul_comm]; exact Nat.floor_le (mul_nonneg h9n_pos.le hs.1)),
          (le_div_iff₀ h9n_pos).mpr
            (by rw [mul_comm]; exact (Nat.lt_floor_add_one ((9 : ℝ) ^ n * s)).le)⟩
      rcases le_or_gt t (((k : ℝ) + 1) / 9 ^ n) with htk | hkt
      · have ht_k : t ∈ Icc ((k : ℝ) / 9 ^ n) (((k : ℝ) + 1) / 9 ^ n) :=
          ⟨hs_k.1.trans hst, htk⟩
        linarith [hgrid n k hk_lt s hs_k t ht_k,
          show (0 : ℝ) ≤ (1 / 3 : ℝ) ^ n by positivity]
      · have hk1_lt : k + 1 < 9 ^ n := by
          by_contra hge
          have hk1_eq : k + 1 = 9 ^ n := by omega
          have hm1 : ((k : ℝ) + 1) / 9 ^ n = 1 := by
            have : (k : ℝ) + 1 = (9 : ℝ) ^ n := by exact_mod_cast hk1_eq
            rw [this, div_self h9n_pos.ne']
          linarith [ht.2]
        let m : ℝ := ((k : ℝ) + 1) / 9 ^ n
        have hm_k : m ∈ Icc ((k : ℝ) / 9 ^ n) (((k : ℝ) + 1) / 9 ^ n) :=
          ⟨div_le_div_of_nonneg_right (by linarith) h9n_pos.le, le_rfl⟩
        have hm_k1 : m ∈ Icc (((k + 1 : ℕ) : ℝ) / 9 ^ n) ((((k + 1 : ℕ) : ℝ) + 1) / 9 ^ n) := by
          push_cast; exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) h9n_pos.le⟩
        have ht_k1 : t ∈ Icc (((k + 1 : ℕ) : ℝ) / 9 ^ n) ((((k + 1 : ℕ) : ℝ) + 1) / 9 ^ n) := by
          push_cast; refine ⟨hkt.le, (le_div_iff₀ h9n_pos).mpr ?_⟩
          have h1 : (9 : ℝ) ^ n * (t - s) ≤ 1 := by
            have hinv : (1 / 9 : ℝ) ^ n = ((9 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
            rw [hinv] at hdist
            calc (9 : ℝ) ^ n * (t - s) ≤ (9 : ℝ) ^ n * ((9 : ℝ) ^ n)⁻¹ :=
                  mul_le_mul_of_nonneg_left hdist h9n_pos.le
              _ = 1 := mul_inv_cancel₀ h9n_pos.ne'
          linarith [(le_div_iff₀ h9n_pos).mp hs_k.2]
        have h1 := hgrid n k hk_lt s hs_k m hm_k
        have h2 := hgrid n (k + 1) hk1_lt m hm_k1 t ht_k1
        have htri : |g s - g t| ≤ |g s - g m| + |g m - g t| := by
          simpa only [sub_add_sub_cancel] using abs_add_le (g s - g m) (g m - g t)
        linarith
  have hdist_bound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (g s) (g t) ≤ 6 * dist s t ^ (1 / 2 : ℝ) := by
    intro s hs t ht
    rcases eq_or_ne s t with rfl | hne
    · simp
    · classical
      let d := dist s t
      have hd_pos : 0 < d := dist_pos.mpr hne
      have hex : ∃ N : ℕ, (1 / 9 : ℝ) ^ N < d := exists_pow_lt_of_lt_one hd_pos (by norm_num)
      have hN_lt : (1 / 9 : ℝ) ^ Nat.find hex < d := Nat.find_spec hex
      have hN_ne : Nat.find hex ≠ 0 := fun h0 ↦ by
        rw [h0, pow_zero] at hN_lt
        have hd_le_one : d ≤ 1 := by
          dsimp [d]; rw [Real.dist_eq]
          exact abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
        linarith
      let n := Nat.find hex - 1
      have hN_eq : Nat.find hex = n + 1 := (Nat.succ_pred_eq_of_ne_zero hN_ne).symm
      have hn_ge : d ≤ (1 / 9 : ℝ) ^ n := by
        by_contra hlt; push Not at hlt; exact Nat.find_min hex (by omega) hlt
      have hg_le : dist (g s) (g t) ≤ 2 * (1 / 3 : ℝ) ^ n := by
        rw [Real.dist_eq]
        rcases le_total s t with hst | hts
        · have habs : t - s = d := by
            dsimp [d]; rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
          exact hpow_le n s hs t ht hst (habs.trans_le hn_ge)
        · rw [abs_sub_comm]
          have habs : s - t = d := by
            dsimp [d]; rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
          exact hpow_le n t ht s hs hts (habs.trans_le hn_ge)
      have hrpow_eq : ((1 / 9 : ℝ) ^ (n + 1)) ^ (1 / 2 : ℝ) = (1 / 3 : ℝ) ^ (n + 1) := by
        have hsq : (1 / 9 : ℝ) ^ (n + 1) = ((1 / 3 : ℝ) ^ (n + 1)) ^ (2 : ℝ) := by
          norm_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [hsq, ← Real.rpow_mul (by positivity)]; norm_num
      have hrpow_le : (1 / 3 : ℝ) ^ (n + 1) ≤ d ^ (1 / 2 : ℝ) :=
        hrpow_eq ▸ Real.rpow_le_rpow (by positivity) (hN_eq ▸ hN_lt.le) (by positivity)
      calc
        dist (g s) (g t) ≤ 2 * (1 / 3 : ℝ) ^ n := hg_le
        _ = 6 * (1 / 3 : ℝ) ^ (n + 1) := by rw [pow_succ']; ring
        _ ≤ 6 * d ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
  intro s hs t ht
  calc
    edist (g s) (g t) = ENNReal.ofReal (dist (g s) (g t)) := edist_dist _ _
    _ ≤ ENNReal.ofReal (6 * dist s t ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_le_ofReal (hdist_bound s hs t ht)
    _ = ENNReal.ofReal 6 * ENNReal.ofReal (dist s t ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_mul (by norm_num)
    _ = (6 : ℝ≥0∞) * ENNReal.ofReal (dist s t) ^ ((1 / 2 : ℝ≥0) : ℝ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]; norm_num
    _ = (6 : ℝ≥0∞) * edist s t ^ ((1 / 2 : ℝ≥0) : ℝ) := by rw [edist_dist]

private noncomputable def nonaryTransfer {α c : Fin 9 → ℝ} (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1 / 9 : ℝ) * ∑ k : Fin 9, φ (α k * y + c k)

private lemma lipschitzWith_nonaryTransfer {α c : Fin 9 → ℝ} (habs : ∀ k : Fin 9, |α k| = 1 / 3)
    {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    LipschitzWith ((1 / 3 : ℝ≥0) * K) (nonaryTransfer (α := α) (c := c) φ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  dsimp [nonaryTransfer]
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 9),
    ← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin 9, |φ (α k * x + c k) - φ (α k * y + c k)| ≤
      ((1 / 3 : ℝ) * (K : ℝ)) * |x - y| := fun k ↦ by
    have hlip := hφ.dist_le_mul (α k * x + c k) (α k * y + c k)
    rw [Real.dist_eq, Real.dist_eq, show α k * x + c k - (α k * y + c k) = α k * (x - y) by ring,
      abs_mul, habs k] at hlip
    linarith
  have hsum : |∑ k : Fin 9, (φ (α k * x + c k) - φ (α k * y + c k))| ≤
      9 * ((1 / 3 : ℝ) * (K : ℝ) * |x - y|) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun k _ ↦ hterm k).trans (by simp)
  push_cast [Real.dist_eq]
  linarith

private lemma intervalIntegral_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      rw [show (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, f j from
        funext fun x ↦ (Finset.sum_apply x s f).symm]
      exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma intervalIntegral_nonaryTransfer_comp {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 1))
    {α c : Fin 9 → ℝ}
    (hfunc : ∀ k : Fin 9, ∀ t ∈ Icc (0 : ℝ) 1, g ((t + (k : ℝ)) / 9) = α k * g t + c k)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ t in (0 : ℝ)..1, φ (g t) =
      ∫ t in (0 : ℝ)..1, nonaryTransfer (α := α) (c := c) φ (g t) := by
  have hint_g : IntervalIntegrable (fun t ↦ φ (g t)) volume 0 1 :=
    (hφ.comp_continuousOn hg_cont).intervalIntegrable_of_Icc zero_le_one
  have hmem_uIcc : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ∈ uIcc (0 : ℝ) 1 := fun x hx0 hx1 ↦ by
    rw [uIcc_of_le zero_le_one]; exact ⟨hx0, hx1⟩
  have hadj : ∀ k : Fin 9, IntervalIntegrable (fun t ↦ φ (g t)) volume
      ((k : ℝ) / 9) (((k : ℝ) + 1) / 9) := fun k ↦
    hint_g.mono_set (uIcc_subset_uIcc
      (hmem_uIcc ((k : ℝ) / 9) (by positivity)
        ((div_le_one (by norm_num)).mpr (by exact_mod_cast (by omega : k.1 ≤ 9))))
      (hmem_uIcc (((k : ℝ) + 1) / 9) (by positivity)
        ((div_le_one (by norm_num)).mpr (by exact_mod_cast (by omega : k.1 + 1 ≤ 9)))))
  have hsplit : (∑ k : Fin 9, ∫ t in ((k : ℝ) / 9)..(((k : ℝ) + 1) / 9), φ (g t)) =
      ∫ t in (0 : ℝ)..1, φ (g t) := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ) / 9)
      (n := 9) (μ := volume) (f := fun t ↦ φ (g t)) fun k hk ↦ by simpa using hadj ⟨k, hk⟩
    rw [← Fin.sum_univ_eq_sum_range] at hsum
    simpa [show ((9 : ℕ) : ℝ) / 9 = 1 by norm_num] using hsum
  have hterm : ∀ k : Fin 9, ∫ t in ((k : ℝ) / 9)..(((k : ℝ) + 1) / 9), φ (g t) =
      (1 / 9 : ℝ) * ∫ u in (0 : ℝ)..1, φ (α k * g u + c k) := fun k ↦ by
    have hsub := intervalIntegral.integral_comp_div_add (f := fun t ↦ φ (g t))
      (a := (0 : ℝ)) (b := 1) (c := (9 : ℝ)) (d := (k : ℝ) / 9) (by norm_num)
    simp only [zero_div, zero_add, smul_eq_mul] at hsub
    have harg : (fun u : ℝ ↦ φ (g (u / 9 + (k : ℝ) / 9))) =
        fun u : ℝ ↦ φ (g ((u + (k : ℝ)) / 9)) := by ext u; congr 2; ring
    rw [harg, show (1 : ℝ) / 9 + (k : ℝ) / 9 = ((k : ℝ) + 1) / 9 by ring] at hsub
    have hcongr : ∫ u in (0 : ℝ)..1, φ (g ((u + (k : ℝ)) / 9)) =
        ∫ u in (0 : ℝ)..1, φ (α k * g u + c k) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le zero_le_one] at hu
      rw [hfunc k u hu]
    linarith
  have hint_k : ∀ k : Fin 9, IntervalIntegrable (fun u ↦ φ (α k * g u + c k)) volume 0 1 :=
    fun k ↦ ((hφ.comp ((continuous_const.mul continuous_id).add continuous_const)).comp_continuousOn
      hg_cont).intervalIntegrable_of_Icc zero_le_one
  rw [← hsplit]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← intervalIntegral_finset_sum fun k _ ↦ hint_k k,
    ← intervalIntegral.integral_const_mul]
  rfl

private lemma integral_nonary_eq {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 1))
    (hg_mem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (0 : ℝ) 1)
    {α c : Fin 9 → ℝ} (habs : ∀ k : Fin 9, |α k| = 1 / 3)
    (hfunc : ∀ k : Fin 9, ∀ t ∈ Icc (0 : ℝ) 1, g ((t + (k : ℝ)) / 9) = α k * g t + c k)
    (havg : ∀ φ : ℝ → ℝ, Continuous φ →
      ∫ y in (0 : ℝ)..1, nonaryTransfer (α := α) (c := c) φ y = ∫ y in (0 : ℝ)..1, φ y)
    {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    ∫ t in (0 : ℝ)..1, φ (g t) = ∫ y in (0 : ℝ)..1, φ y := by
  let P := nonaryTransfer (α := α) (c := c)
  have hP_lip : ∀ n : ℕ, LipschitzWith ((1 / 3 : ℝ≥0) ^ n * K) (P^[n] φ) := fun n ↦ by
    induction n with
    | zero => simpa using hφ
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simpa [pow_succ', mul_assoc] using lipschitzWith_nonaryTransfer habs ih
  have hP_g : ∀ n : ℕ, ∫ t in (0 : ℝ)..1, φ (g t) = ∫ t in (0 : ℝ)..1, (P^[n] φ) (g t) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Function.iterate_succ_apply']
      exact intervalIntegral_nonaryTransfer_comp hg_cont hfunc (hP_lip n).continuous
  have hP_id : ∀ n : ℕ, ∫ y in (0 : ℝ)..1, φ y = ∫ y in (0 : ℝ)..1, (P^[n] φ) y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Function.iterate_succ_apply']
      exact (havg (P^[n] φ) (hP_lip n).continuous).symm
  have hdiff_le : ∀ n : ℕ, |(∫ t in (0 : ℝ)..1, φ (g t)) - ∫ y in (0 : ℝ)..1, φ y| ≤
      2 * ((1 / 3 : ℝ) ^ n * (K : ℝ)) := by
    intro n
    have hint1 : IntervalIntegrable (fun t ↦ (P^[n] φ) (g t)) volume 0 1 :=
      ((hP_lip n).continuous.comp_continuousOn hg_cont).intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable (fun y ↦ (P^[n] φ) y) volume 0 1 :=
      (hP_lip n).continuous.intervalIntegrable 0 1
    have hintc : IntervalIntegrable (fun _ : ℝ ↦ (P^[n] φ) 0) volume 0 1 :=
      intervalIntegrable_const
    have hconst : ∫ _ in (0 : ℝ)..1, (P^[n] φ) 0 = (P^[n] φ) 0 := by
      simp [intervalIntegral.integral_const]
    have h_g_bd : |∫ t in (0 : ℝ)..1, ((P^[n] φ) (g t) - (P^[n] φ) 0)| ≤
        (1 / 3 : ℝ) ^ n * (K : ℝ) := by
      have hle : ‖∫ t in (0 : ℝ)..1, ((P^[n] φ) (g t) - (P^[n] φ) 0)‖ ≤
          ((1 / 3 : ℝ) ^ n * (K : ℝ)) * |(1 : ℝ) - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [uIoc_of_le zero_le_one] at ht
        have hlip := (hP_lip n).dist_le_mul (g t) 0
        rw [Real.dist_eq, Real.dist_eq, sub_zero] at hlip
        have hgt := hg_mem t ⟨ht.1.le, ht.2⟩
        have habs_gt : |g t| ≤ 1 := abs_le.mpr ⟨by linarith [hgt.1], by linarith [hgt.2]⟩
        rw [Real.norm_eq_abs]
        push_cast at hlip
        exact hlip.trans (mul_le_of_le_one_right (by positivity) habs_gt)
      simpa [Real.norm_eq_abs] using hle
    have h_y_bd : |∫ y in (0 : ℝ)..1, ((P^[n] φ) y - (P^[n] φ) 0)| ≤
        (1 / 3 : ℝ) ^ n * (K : ℝ) := by
      have hle : ‖∫ y in (0 : ℝ)..1, ((P^[n] φ) y - (P^[n] φ) 0)‖ ≤
          ((1 / 3 : ℝ) ^ n * (K : ℝ)) * |(1 : ℝ) - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
        rw [uIoc_of_le zero_le_one] at hy
        have hlip := (hP_lip n).dist_le_mul y 0
        rw [Real.dist_eq, Real.dist_eq, sub_zero] at hlip
        have habs_y : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rw [Real.norm_eq_abs]
        push_cast at hlip
        exact hlip.trans (mul_le_of_le_one_right (by positivity) habs_y)
      simpa [Real.norm_eq_abs] using hle
    rw [hP_g n, hP_id n]
    have hrew : (∫ t in (0 : ℝ)..1, (P^[n] φ) (g t)) - ∫ y in (0 : ℝ)..1, (P^[n] φ) y =
        (∫ t in (0 : ℝ)..1, ((P^[n] φ) (g t) - (P^[n] φ) 0)) -
          (∫ y in (0 : ℝ)..1, ((P^[n] φ) y - (P^[n] φ) 0)) := by
      rw [intervalIntegral.integral_sub hint1 hintc, intervalIntegral.integral_sub hint2 hintc,
        hconst]
      ring
    rw [hrew]
    exact (abs_sub _ _).trans (by linarith)
  have htend : Tendsto (fun n : ℕ ↦ 2 * ((1 / 3 : ℝ) ^ n * (K : ℝ))) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num)).mul_const (K : ℝ)
    simpa using h0.const_mul 2
  have hle0 : |(∫ t in (0 : ℝ)..1, φ (g t)) - ∫ y in (0 : ℝ)..1, φ y| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend hdiff_le
  have hzero : |(∫ t in (0 : ℝ)..1, φ (g t)) - ∫ y in (0 : ℝ)..1, φ y| = 0 :=
    le_antisymm hle0 (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

private lemma volume_inter_preimage_Icc_le {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 1))
    (hg_mem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (0 : ℝ) 1)
    {α c : Fin 9 → ℝ} (habs : ∀ k : Fin 9, |α k| = 1 / 3)
    (hfunc : ∀ k : Fin 9, ∀ t ∈ Icc (0 : ℝ) 1, g ((t + (k : ℝ)) / 9) = α k * g t + c k)
    (havg : ∀ φ : ℝ → ℝ, Continuous φ →
      ∫ y in (0 : ℝ)..1, nonaryTransfer (α := α) (c := c) φ y = ∫ y in (0 : ℝ)..1, φ y)
    {a b : ℝ} (hab : a ≤ b) :
    volume (Icc (0 : ℝ) 1 ∩ g ⁻¹' Icc a b) ≤ ENNReal.ofReal (b - a) := by
  have hmeas_set : MeasurableSet (Icc (0 : ℝ) 1 ∩ g ⁻¹' Icc a b) :=
    (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc).measurableSet
  have hreal_le : volume.real (Icc (0 : ℝ) 1 ∩ g ⁻¹' Icc a b) ≤ b - a := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ : ℝ := ε / 3
    have hδ : 0 < δ := by positivity
    let ramp : ℝ → ℝ := fun y ↦ min 1 (max 0 (1 - max (a - y) (y - b) / δ))
    have hlip_ramp : LipschitzWith (Real.toNNReal δ⁻¹) ramp := by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      rw [Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)]
      have hmax_lip : |max (a - y₁) (y₁ - b) - max (a - y₂) (y₂ - b)| ≤ |y₁ - y₂| := by
        have h1 : |a - y₁ - (a - y₂)| ≤ |y₁ - y₂| := by
          rw [show a - y₁ - (a - y₂) = -(y₁ - y₂) by ring, abs_neg]
        have h2 : |y₁ - b - (y₂ - b)| ≤ |y₁ - y₂| := by
          rw [show y₁ - b - (y₂ - b) = y₁ - y₂ by ring]
        exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le h1 h2)
      have hdiv_lip : |1 - max (a - y₁) (y₁ - b) / δ - (1 - max (a - y₂) (y₂ - b) / δ)| ≤
          δ⁻¹ * |y₁ - y₂| := by
        rw [show 1 - max (a - y₁) (y₁ - b) / δ - (1 - max (a - y₂) (y₂ - b) / δ) =
            -(max (a - y₁) (y₁ - b) - max (a - y₂) (y₂ - b)) / δ by ring,
          abs_div, abs_neg, abs_of_pos hδ, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hmax_lip (inv_nonneg.mpr hδ.le)
      have h0_lip : |max 0 (1 - max (a - y₁) (y₁ - b) / δ) -
          max 0 (1 - max (a - y₂) (y₂ - b) / δ)| ≤ δ⁻¹ * |y₁ - y₂| :=
        (abs_max_sub_max_le_max 0 _ 0 _).trans (by simpa using hdiv_lip)
      rw [Real.dist_eq]
      exact (abs_min_sub_min_le_max 1 _ 1 _).trans (by simpa [Real.dist_eq] using h0_lip)
    have hramp_nonneg : ∀ y, 0 ≤ ramp y := fun y ↦ le_min zero_le_one (le_max_left _ _)
    have hramp_le_one : ∀ y, ramp y ≤ 1 := fun y ↦ min_le_left _ _
    have hramp_Icc : ∀ y ∈ Icc a b, ramp y = 1 := fun y hy ↦ by
      dsimp [ramp]
      have hmax_le : max (a - y) (y - b) ≤ 0 := max_le (by linarith [hy.1]) (by linarith [hy.2])
      have hdiv_nonpos : max (a - y) (y - b) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hmax_le hδ.le
      rw [min_eq_left (le_max_of_le_right (by linarith))]
    have hramp_supp : ∀ y, y ∉ Icc (a - δ) (b + δ) → ramp y = 0 := fun y hy ↦ by
      dsimp [ramp]
      simp only [mem_Icc, not_and, not_le] at hy
      have hgt : δ < max (a - y) (y - b) := by
        rcases lt_or_ge y (a - δ) with hlt | hge
        · exact lt_max_of_lt_left (by linarith)
        · exact lt_max_of_lt_right (by linarith [hy hge])
      have h1 : 1 < max (a - y) (y - b) / δ := (one_lt_div hδ).mpr hgt
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    have h_ind_le : ∀ t, (Icc (0 : ℝ) 1 ∩ g ⁻¹' Icc a b).indicator (1 : ℝ → ℝ) t ≤
        (Icc (0 : ℝ) 1).indicator (fun t ↦ ramp (g t)) t := by
      intro t
      by_cases ht : t ∈ Icc (0 : ℝ) 1 ∩ g ⁻¹' Icc a b
      · rw [indicator_of_mem ht, indicator_of_mem ht.1, Pi.one_apply, hramp_Icc (g t) ht.2]
      · rw [indicator_of_notMem ht]
        exact indicator_nonneg (fun _ _ ↦ hramp_nonneg _) t
    have hint_ind : Integrable ((Icc (0 : ℝ) 1 ∩ g ⁻¹' Icc a b).indicator (1 : ℝ → ℝ)) :=
      (integrable_indicator_iff hmeas_set).mpr
        ((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.mono_set inter_subset_left)
    have hint_ramp_g : Integrable ((Icc (0 : ℝ) 1).indicator (fun t ↦ ramp (g t))) := by
      have hg_on : ContinuousOn (fun t ↦ ramp (g t)) (Icc 0 1) :=
        hlip_ramp.continuous.comp_continuousOn hg_cont
      exact (integrable_indicator_iff measurableSet_Icc).mpr hg_on.integrableOn_Icc
    have hint_g_val : ∫ t, (Icc (0 : ℝ) 1).indicator (fun t ↦ ramp (g t)) t =
        ∫ t in (0 : ℝ)..1, ramp (g t) := by
      rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le zero_le_one,
        integral_Icc_eq_integral_Ioc]
    have hint_y_val : ∫ y in (0 : ℝ)..1, ramp y ≤ volume.real (Icc (a - δ) (b + δ)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc]
      have h_le_ind : ∀ y, (Icc (0 : ℝ) 1).indicator ramp y ≤
          (Icc (a - δ) (b + δ)).indicator (1 : ℝ → ℝ) y := by
        intro y
        by_cases hy : y ∈ Icc (a - δ) (b + δ)
        · rw [indicator_of_mem hy, Pi.one_apply]
          by_cases hy0 : y ∈ Icc (0 : ℝ) 1
          · rw [indicator_of_mem hy0]; exact hramp_le_one y
          · rw [indicator_of_notMem hy0]; exact zero_le_one
        · rw [indicator_of_notMem hy]
          by_cases hy0 : y ∈ Icc (0 : ℝ) 1
          · rw [indicator_of_mem hy0, hramp_supp y hy]
          · rw [indicator_of_notMem hy0]
      have hi1 : Integrable ((Icc (0 : ℝ) 1).indicator ramp) :=
        (integrable_indicator_iff measurableSet_Icc).mpr
          hlip_ramp.continuous.continuousOn.integrableOn_Icc
      have hi2 : Integrable ((Icc (a - δ) (b + δ)).indicator (1 : ℝ → ℝ)) :=
        (integrable_indicator_iff measurableSet_Icc).mpr
          (continuousOn_const (c := (1 : ℝ))).integrableOn_Icc
      refine (integral_mono hi1 hi2 h_le_ind).trans ?_
      rw [integral_indicator_one measurableSet_Icc]
    have hvol_rhs : volume.real (Icc (a - δ) (b + δ)) = b - a + 2 * δ := by
      rw [Real.volume_real_Icc, max_eq_left (by linarith)]; ring
    calc
      volume.real (Icc (0 : ℝ) 1 ∩ g ⁻¹' Icc a b)
          = ∫ t, (Icc (0 : ℝ) 1 ∩ g ⁻¹' Icc a b).indicator (1 : ℝ → ℝ) t := by
              rw [integral_indicator_one hmeas_set]
      _ ≤ ∫ t, (Icc (0 : ℝ) 1).indicator (fun t ↦ ramp (g t)) t :=
              integral_mono hint_ind hint_ramp_g h_ind_le
      _ = ∫ t in (0 : ℝ)..1, ramp (g t) := hint_g_val
      _ = ∫ y in (0 : ℝ)..1, ramp y :=
              integral_nonary_eq hg_cont hg_mem habs hfunc havg hlip_ramp
      _ ≤ volume.real (Icc (a - δ) (b + δ)) := hint_y_val
      _ = b - a + 2 * δ := hvol_rhs
      _ < b - a + ε := by dsimp [δ]; linarith
  have hfin : volume (Icc (0 : ℝ) 1 ∩ g ⁻¹' Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_left)
  calc
    volume (Icc (0 : ℝ) 1 ∩ g ⁻¹' Icc a b)
        = ENNReal.ofReal (volume.real (Icc (0 : ℝ) 1 ∩ g ⁻¹' Icc a b)) := by
          rw [Measure.real_def, ENNReal.ofReal_toReal hfin]
    _ ≤ ENNReal.ofReal (b - a) := ENNReal.ofReal_le_ofReal hreal_le

private lemma volume_grid_inter_preimage_Icc_le {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 1))
    (hg_mem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (0 : ℝ) 1)
    {α c : Fin 9 → ℝ} (habs : ∀ k : Fin 9, |α k| = 1 / 3)
    (hfunc : ∀ k : Fin 9, ∀ t ∈ Icc (0 : ℝ) 1, g ((t + (k : ℝ)) / 9) = α k * g t + c k)
    (havg : ∀ φ : ℝ → ℝ, Continuous φ →
      ∫ y in (0 : ℝ)..1, nonaryTransfer (α := α) (c := c) φ y = ∫ y in (0 : ℝ)..1, φ y)
    {n k : ℕ} (hk : k < 9 ^ n) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    volume (Icc ((k : ℝ) / 9 ^ n) (((k : ℝ) + 1) / 9 ^ n) ∩ g ⁻¹' Icc y₁ y₂) ≤
      (1 / 9 : ℝ≥0∞) ^ n * ENNReal.ofReal ((3 : ℝ) ^ n * (y₂ - y₁)) := by
  obtain ⟨sgn, c₀, hsgn, hgrid⟩ := nonary_affine_on_grid habs hfunc n k hk
  have h9n_pos : (0 : ℝ) < (9 : ℝ) ^ n := by positivity
  have h3n_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hpow_mul : (3 : ℝ) ^ n * (1 / 3 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hpre_eq : ∀ y'₁ y'₂ : ℝ,
      volume ((fun t : ℝ ↦ (9 : ℝ) ^ n * t - (k : ℝ)) ⁻¹' (Icc 0 1 ∩ g ⁻¹' Icc y'₁ y'₂)) =
        (1 / 9 : ℝ≥0∞) ^ n * volume (Icc 0 1 ∩ g ⁻¹' Icc y'₁ y'₂) := fun y'₁ y'₂ ↦ by
    have heq : (fun t : ℝ ↦ (9 : ℝ) ^ n * t - (k : ℝ)) ⁻¹' (Icc 0 1 ∩ g ⁻¹' Icc y'₁ y'₂) =
        ((9 : ℝ) ^ n * ·) ⁻¹' ((· + (-(k : ℝ))) ⁻¹' (Icc 0 1 ∩ g ⁻¹' Icc y'₁ y'₂)) := by
      ext t; simp only [mem_preimage, sub_eq_add_neg]
    rw [heq, Real.volume_preimage_mul_left h9n_pos.ne', measure_preimage_add_right,
      abs_inv, abs_of_pos h9n_pos, ← inv_pow, ENNReal.ofReal_pow (by positivity),
      show ENNReal.ofReal (9 : ℝ)⁻¹ = (1 / 9 : ℝ≥0∞) by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]]
  rcases (abs_eq zero_le_one).mp hsgn with rfl | rfl
  · let y'₁ : ℝ := (3 : ℝ) ^ n * (y₁ - c₀)
    let y'₂ : ℝ := (3 : ℝ) ^ n * (y₂ - c₀)
    have hy' : y'₁ ≤ y'₂ := mul_le_mul_of_nonneg_left (by linarith) h3n_pos.le
    have hsub : Icc ((k : ℝ) / 9 ^ n) (((k : ℝ) + 1) / 9 ^ n) ∩ g ⁻¹' Icc y₁ y₂ ⊆
        (fun t : ℝ ↦ (9 : ℝ) ^ n * t - (k : ℝ)) ⁻¹' (Icc 0 1 ∩ g ⁻¹' Icc y'₁ y'₂) := by
      rintro t ⟨ht, hgt⟩
      refine ⟨⟨by linarith [(div_le_iff₀ h9n_pos).mp ht.1],
          by linarith [(le_div_iff₀ h9n_pos).mp ht.2]⟩, ?_⟩
      dsimp only [mem_preimage, mem_Icc] at hgt ⊢
      have hgt' := hgrid t ht
      rw [one_mul] at hgt'
      have hmul : (3 : ℝ) ^ n * g t = g ((9 : ℝ) ^ n * t - (k : ℝ)) + (3 : ℝ) ^ n * c₀ := by
        rw [hgt', mul_add, ← mul_assoc, hpow_mul, one_mul]
      exact ⟨by dsimp [y'₁]; nlinarith [hgt.1, hmul, h3n_pos],
        by dsimp [y'₂]; nlinarith [hgt.2, hmul, h3n_pos]⟩
    refine (measure_mono hsub).trans ?_
    rw [hpre_eq y'₁ y'₂]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (volume_inter_preimage_Icc_le hg_cont hg_mem habs hfunc havg hy').trans ?_
    rw [show y'₂ - y'₁ = (3 : ℝ) ^ n * (y₂ - y₁) by dsimp [y'₁, y'₂]; ring]
  · let y'₁ : ℝ := (3 : ℝ) ^ n * (c₀ - y₂)
    let y'₂ : ℝ := (3 : ℝ) ^ n * (c₀ - y₁)
    have hy' : y'₁ ≤ y'₂ := mul_le_mul_of_nonneg_left (by linarith) h3n_pos.le
    have hsub : Icc ((k : ℝ) / 9 ^ n) (((k : ℝ) + 1) / 9 ^ n) ∩ g ⁻¹' Icc y₁ y₂ ⊆
        (fun t : ℝ ↦ (9 : ℝ) ^ n * t - (k : ℝ)) ⁻¹' (Icc 0 1 ∩ g ⁻¹' Icc y'₁ y'₂) := by
      rintro t ⟨ht, hgt⟩
      refine ⟨⟨by linarith [(div_le_iff₀ h9n_pos).mp ht.1],
          by linarith [(le_div_iff₀ h9n_pos).mp ht.2]⟩, ?_⟩
      dsimp only [mem_preimage, mem_Icc] at hgt ⊢
      have hgt' := hgrid t ht
      have hmul : (3 : ℝ) ^ n * g t = -g ((9 : ℝ) ^ n * t - (k : ℝ)) + (3 : ℝ) ^ n * c₀ := by
        rw [hgt', mul_add, show (3 : ℝ) ^ n * (-1 * (1 / 3 : ℝ) ^ n * g ((9 : ℝ) ^ n * t - k)) =
          -((3 : ℝ) ^ n * (1 / 3 : ℝ) ^ n) * g ((9 : ℝ) ^ n * t - k) by ring, hpow_mul, neg_one_mul]
      exact ⟨by dsimp [y'₁]; nlinarith [hgt.2, hmul, h3n_pos],
        by dsimp [y'₂]; nlinarith [hgt.1, hmul, h3n_pos]⟩
    refine (measure_mono hsub).trans ?_
    rw [hpre_eq y'₁ y'₂]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (volume_inter_preimage_Icc_le hg_cont hg_mem habs hfunc havg hy').trans ?_
    rw [show y'₂ - y'₁ = (3 : ℝ) ^ n * (y₂ - y₁) by dsimp [y'₁, y'₂]; ring]

private lemma dimH_graphOn_nonary_eq_three_halves {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_mem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (0 : ℝ) 1)
    (hg_hold : HolderOnWith 6 (1 / 2 : ℝ≥0) g (Icc 0 1))
    {α c : Fin 9 → ℝ} (habs : ∀ k : Fin 9, |α k| = 1 / 3)
    (hfunc : ∀ k : Fin 9, ∀ t ∈ Icc (0 : ℝ) 1, g ((t + (k : ℝ)) / 9) = α k * g t + c k)
    (havg : ∀ φ : ℝ → ℝ, Continuous φ →
      ∫ y in (0 : ℝ)..1, nonaryTransfer (α := α) (c := c) φ y = ∫ y in (0 : ℝ)..1, φ y) :
    dimH (Set.graphOn g (Icc 0 1)) = ENNReal.ofReal (3 / 2) ∧
      Metric.HasBoxDim (Set.graphOn g (Icc 0 1)) (ENNReal.ofReal (3 / 2)) ∧
      Metric.packingDim (Set.graphOn g (Icc 0 1)) = ENNReal.ofReal (3 / 2) := by
  have hg_contOn : ContinuousOn g (Icc 0 1) := hg_cont.continuousOn
  let Φ : ℝ → ℝ × ℝ := fun t ↦ (t, g t)
  have hΦ_cont : Continuous Φ := continuous_id.prodMk hg_cont
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Icc (0 : ℝ) 1)).map Φ
  have hgraph_eq : Set.graphOn g (Icc 0 1) = Φ '' Icc 0 1 := by
    ext ⟨x, y⟩; simp [Φ, Set.graphOn, eq_comm]
  have hgraph_meas : MeasurableSet (Set.graphOn g (Icc 0 1)) := by
    rw [hgraph_eq]; exact (isCompact_Icc.image hΦ_cont).isClosed.measurableSet
  have hμ_graph : μ (Set.graphOn g (Icc 0 1)) = 1 := by
    rw [Measure.map_apply hΦ_cont.measurable hgraph_meas,
      Measure.restrict_apply (hgraph_meas.preimage hΦ_cont.measurable)]
    have hpre : Φ ⁻¹' Set.graphOn g (Icc 0 1) ∩ Icc 0 1 = Icc 0 1 := by
      ext t; simp [Φ, Set.graphOn]
    rw [hpre, Real.volume_Icc]; norm_num
  have hμ_ediam : ∀ s : Set (ℝ × ℝ), Metric.ediam s ≤ 1 →
      ((216 : ℝ≥0∞)⁻¹ • μ) s ≤ Metric.ediam s ^ (3 / 2 : ℝ) := by
    intro s hs_diam
    rcases eq_or_ne (Metric.ediam s) 0 with h0 | hpos
    · have hs_sub : s.Subsingleton := Metric.ediam_eq_zero_iff.mp h0
      rcases hs_sub.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
      · simp
      · have hpre_sub : Φ ⁻¹' {p} ⊆ {p.1} := fun t ht ↦ congrArg Prod.fst ht
        have hμp : μ {p} = 0 := by
          rw [Measure.map_apply hΦ_cont.measurable (measurableSet_singleton p)]
          refine le_antisymm ?_ bot_le
          calc (volume.restrict (Icc (0 : ℝ) 1)) (Φ ⁻¹' {p})
              ≤ (volume.restrict (Icc (0 : ℝ) 1)) {p.1} := measure_mono hpre_sub
            _ ≤ volume {p.1} := Measure.restrict_le_self {p.1}
            _ = 0 := Real.volume_singleton
        simp [hμp]
    · rcases s.eq_empty_or_nonempty with rfl | ⟨⟨x₀, y₀⟩, hp₀⟩
      · simp
      · have hd_pos : 0 < (Metric.ediam s).toReal :=
          ENNReal.toReal_pos hpos (ne_top_of_le_ne_top ENNReal.one_ne_top hs_diam)
        let d : ℝ := (Metric.ediam s).toReal
        have hediam_eq : Metric.ediam s = ENNReal.ofReal d :=
          (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hs_diam)).symm
        classical
        have hex : ∃ N : ℕ, (1 / 9 : ℝ) ^ N < d := exists_pow_lt_of_lt_one hd_pos (by norm_num)
        have hN_lt : (1 / 9 : ℝ) ^ Nat.find hex < d := Nat.find_spec hex
        have hN_ne : Nat.find hex ≠ 0 := fun h0' ↦ by
          have hd_le_one : d ≤ 1 :=
            ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hs_diam)
          rw [h0', pow_zero] at hN_lt; linarith
        let n : ℕ := Nat.find hex - 1
        have hN_eq : Nat.find hex = n + 1 := (Nat.succ_pred_eq_of_ne_zero hN_ne).symm
        have hn_ge : d ≤ (1 / 9 : ℝ) ^ n := by
          by_contra hlt; push Not at hlt; exact Nat.find_min hex (by omega) hlt
        let B : Set (ℝ × ℝ) :=
          Icc (x₀ - (1 / 9 : ℝ) ^ n) (x₀ + (1 / 9 : ℝ) ^ n) ×ˢ
            Icc (y₀ - (1 / 9 : ℝ) ^ n) (y₀ + (1 / 9 : ℝ) ^ n)
        have hs_sub_B : s ⊆ B := by
          intro q hq
          have hdist_le : dist q (x₀, y₀) ≤ d := by
            rw [← ENNReal.ofReal_le_ofReal_iff hd_pos.le, ← hediam_eq, ← edist_dist]
            exact Metric.edist_le_ediam_of_mem hq hp₀
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist_le
          have hqx : |q.1 - x₀| ≤ (1 / 9 : ℝ) ^ n :=
            (le_max_left _ _ |>.trans hdist_le).trans hn_ge
          have hqy : |q.2 - y₀| ≤ (1 / 9 : ℝ) ^ n :=
            (le_max_right _ _ |>.trans hdist_le).trans hn_ge
          exact ⟨⟨by linarith [(abs_le.mp hqx).1], by linarith [(abs_le.mp hqx).2]⟩,
            ⟨by linarith [(abs_le.mp hqy).1], by linarith [(abs_le.mp hqy).2]⟩⟩
        let m₀ : ℤ := ⌊(9 : ℝ) ^ n * x₀⌋
        let Kset : Finset ℤ :=
          (Finset.Icc (m₀ - 2) (m₀ + 1)).filter (fun k : ℤ ↦ 0 ≤ k ∧ k < (9 : ℤ) ^ n)
        have hK_card : Kset.card ≤ 4 := by
          refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
          rw [Int.card_Icc]; omega
        have hpre_cov : Φ ⁻¹' B ∩ Icc 0 1 ⊆
            ⋃ k ∈ Kset,
              (Icc ((k.toNat : ℝ) / 9 ^ n) (((k.toNat : ℝ) + 1) / 9 ^ n) ∩
                g ⁻¹' Icc (y₀ - (1 / 9 : ℝ) ^ n) (y₀ + (1 / 9 : ℝ) ^ n)) := by
          rintro t ⟨⟨htx_mem, hty_mem⟩, ht01⟩
          have h9n_pos : (0 : ℝ) < (9 : ℝ) ^ n := by positivity
          have hinv9 : (1 / 9 : ℝ) ^ n = ((9 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
          have htx : |t - x₀| ≤ (1 / 9 : ℝ) ^ n :=
            abs_le.mpr ⟨by linarith [htx_mem.1], by linarith [htx_mem.2]⟩
          have htx_scaled : |(9 : ℝ) ^ n * t - (9 : ℝ) ^ n * x₀| ≤ 1 := by
            rw [← mul_sub, abs_mul, abs_of_pos h9n_pos]
            calc (9 : ℝ) ^ n * |t - x₀| ≤ (9 : ℝ) ^ n * ((9 : ℝ) ^ n)⁻¹ :=
                  mul_le_mul_of_nonneg_left (hinv9 ▸ htx) h9n_pos.le
              _ = 1 := mul_inv_cancel₀ h9n_pos.ne'
          rcases eq_or_lt_of_le ht01.2 with rfl | ht_lt_one
          · let k : ℤ := (9 : ℤ) ^ n - 1
            have hk0 : 0 ≤ k := by have : (1 : ℤ) ≤ 9 ^ n := one_le_pow₀ (by norm_num); omega
            have hk_lt : k < (9 : ℤ) ^ n := by omega
            have hk_lo : m₀ - 2 ≤ k := by
              have hle : (9 : ℝ) ^ n * x₀ ≤ (9 : ℝ) ^ n + 1 :=
                by linarith [(abs_le.mp htx_scaled).1]
              have hm_lt_r : (m₀ : ℝ) < (((9 : ℤ) ^ n + 2 : ℤ) : ℝ) := by
                push_cast; linarith [Int.floor_le ((9 : ℝ) ^ n * x₀)]
              have hm_lt : m₀ < (9 : ℤ) ^ n + 2 := by exact_mod_cast hm_lt_r
              omega
            have hk_hi : k ≤ m₀ + 1 := by
              have hge : (9 : ℝ) ^ n - 1 ≤ (9 : ℝ) ^ n * x₀ :=
                by linarith [(abs_le.mp htx_scaled).2]
              have hm_ge : (9 : ℤ) ^ n - 1 ≤ m₀ := Int.le_floor.mpr (by push_cast; linarith)
              omega
            have hk_mem : k ∈ Kset := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩, hk0, hk_lt⟩
            refine mem_biUnion hk_mem ⟨?_, hty_mem⟩
            have hkn : (k.toNat : ℝ) = (9 : ℝ) ^ n - 1 := by
              have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
              exact_mod_cast this
            rw [hkn]
            refine ⟨(div_le_one h9n_pos).mpr (by linarith), ?_⟩
            rw [le_div_iff₀ h9n_pos]; linarith
          · let k : ℤ := ⌊(9 : ℝ) ^ n * t⌋
            have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (by positivity [ht01.1])
            have hk_lt : k < (9 : ℤ) ^ n := by rw [Int.floor_lt]; push_cast; nlinarith
            have hk_lo : m₀ - 2 ≤ k := by
              have hm_lt : m₀ - 1 ≤ k := Int.le_floor.mpr (by
                push_cast; linarith [Int.floor_le ((9 : ℝ) ^ n * x₀), (abs_le.mp htx_scaled).1])
              omega
            have hk_hi : k ≤ m₀ + 1 := by
              have hk_lt2 : k < m₀ + 2 := Int.floor_lt.mpr (by
                push_cast; linarith [Int.lt_floor_add_one ((9 : ℝ) ^ n * x₀),
                  (abs_le.mp htx_scaled).2])
              omega
            have hk_mem : k ∈ Kset := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩, hk0, hk_lt⟩
            refine mem_biUnion hk_mem ⟨?_, hty_mem⟩
            have hkn : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
            rw [hkn]
            exact ⟨(div_le_iff₀ h9n_pos).mpr
                (by rw [mul_comm]; exact Int.floor_le ((9 : ℝ) ^ n * t)),
              (le_div_iff₀ h9n_pos).mpr (by
                rw [mul_comm]
                have hlt := (Int.lt_floor_add_one ((9 : ℝ) ^ n * t)).le
                dsimp only [k]; exact hlt)⟩
        have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
        have hterm_le : ∀ k ∈ Kset,
            volume (Icc ((k.toNat : ℝ) / 9 ^ n) (((k.toNat : ℝ) + 1) / 9 ^ n) ∩
              g ⁻¹' Icc (y₀ - (1 / 9 : ℝ) ^ n) (y₀ + (1 / 9 : ℝ) ^ n)) ≤
              2 * ENNReal.ofReal ((1 / 3 : ℝ) ^ (3 * n)) := by
          intro k hk
          have hk_prop := (Finset.mem_filter.mp hk).2
          have hk_nat : k.toNat < 9 ^ n := by
            have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_prop.1
            exact_mod_cast (this.symm ▸ hk_prop.2)
          have hvol := volume_grid_inter_preimage_Icc_le hg_contOn hg_mem habs hfunc havg hk_nat
            (y₁ := y₀ - (1 / 9 : ℝ) ^ n) (y₂ := y₀ + (1 / 9 : ℝ) ^ n)
            (by linarith [show (0 : ℝ) ≤ (1 / 9 : ℝ) ^ n by positivity])
          refine hvol.trans_eq ?_
          have hpow9 : (1 / 9 : ℝ≥0∞) ^ n = ENNReal.ofReal ((1 / 3 : ℝ) ^ (2 * n)) := by
            rw [show (1 / 9 : ℝ≥0∞) = ENNReal.ofReal ((1 / 3 : ℝ) ^ 2) by
                rw [show (1 / 3 : ℝ) ^ 2 = (9 : ℝ)⁻¹ by norm_num,
                  ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div],
              ← ENNReal.ofReal_pow (by positivity), ← pow_mul]
          have hdiff_eq : (3 : ℝ) ^ n * (y₀ + (1 / 9 : ℝ) ^ n - (y₀ - (1 / 9 : ℝ) ^ n)) =
              2 * (1 / 3 : ℝ) ^ n := by
            have h9 : (1 / 9 : ℝ) ^ n = (1 / 3 : ℝ) ^ n * (1 / 3 : ℝ) ^ n := by
              rw [← pow_add, show (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num, ← pow_mul, two_mul]
            have h31 : (3 : ℝ) ^ n * (1 / 3 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
            calc (3 : ℝ) ^ n * (y₀ + (1 / 9 : ℝ) ^ n - (y₀ - (1 / 9 : ℝ) ^ n))
                = 2 * ((3 : ℝ) ^ n * (1 / 3 : ℝ) ^ n) * (1 / 3 : ℝ) ^ n := by rw [h9]; ring
              _ = 2 * (1 / 3 : ℝ) ^ n := by rw [h31, mul_one]
          rw [hpow9, hdiff_eq, ENNReal.ofReal_mul (by norm_num), ← mul_assoc,
            mul_comm _ (ENNReal.ofReal 2), mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← pow_add, show 2 * n + n = 3 * n by omega]
          norm_num
        have hμ_le : μ s ≤ 8 * ENNReal.ofReal ((1 / 3 : ℝ) ^ (3 * n)) := by
          calc μ s ≤ μ B := measure_mono hs_sub_B
            _ = volume (Φ ⁻¹' B ∩ Icc 0 1) := by
                  rw [Measure.map_apply hΦ_cont.measurable hB_meas,
                    Measure.restrict_apply (hB_meas.preimage hΦ_cont.measurable)]
            _ ≤ volume (⋃ k ∈ Kset,
                  (Icc ((k.toNat : ℝ) / 9 ^ n) (((k.toNat : ℝ) + 1) / 9 ^ n) ∩
                    g ⁻¹' Icc (y₀ - (1 / 9 : ℝ) ^ n) (y₀ + (1 / 9 : ℝ) ^ n))) :=
                  measure_mono hpre_cov
            _ ≤ ∑ k ∈ Kset, volume (Icc ((k.toNat : ℝ) / 9 ^ n) (((k.toNat : ℝ) + 1) / 9 ^ n) ∩
                  g ⁻¹' Icc (y₀ - (1 / 9 : ℝ) ^ n) (y₀ + (1 / 9 : ℝ) ^ n)) :=
                  measure_biUnion_finset_le _ _
            _ ≤ ∑ _k ∈ Kset, (2 * ENNReal.ofReal ((1 / 3 : ℝ) ^ (3 * n))) :=
                  Finset.sum_le_sum hterm_le
            _ = (Kset.card : ℝ≥0∞) * (2 * ENNReal.ofReal ((1 / 3 : ℝ) ^ (3 * n))) := by
                  simp
            _ ≤ 4 * (2 * ENNReal.ofReal ((1 / 3 : ℝ) ^ (3 * n))) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hK_card) (by positivity)
            _ = 8 * ENNReal.ofReal ((1 / 3 : ℝ) ^ (3 * n)) := by ring
        have hrpow_bound : ENNReal.ofReal ((1 / 3 : ℝ) ^ (3 * n)) ≤
            27 * Metric.ediam s ^ (3 / 2 : ℝ) := by
          have h19_eq : (1 / 3 : ℝ) ^ (3 * n) = 27 * ((1 / 9 : ℝ) ^ (n + 1)) ^ (3 / 2 : ℝ) := by
            have h9 : (1 / 9 : ℝ) ^ (n + 1) = ((1 / 3 : ℝ) ^ (n + 1)) ^ (2 : ℝ) := by
              norm_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [h9, ← Real.rpow_mul (by positivity),
              show (2 : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              ← pow_mul, show (n + 1) * 3 = 3 * n + 3 by ring, pow_add]
            norm_num; ring
          have hle_d : ((1 / 9 : ℝ) ^ (n + 1)) ^ (3 / 2 : ℝ) ≤ d ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (hN_eq ▸ hN_lt.le) (by positivity)
          have hpow_d : ENNReal.ofReal (d ^ (3 / 2 : ℝ)) = Metric.ediam s ^ (3 / 2 : ℝ) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg hd_pos.le (by positivity), ← hediam_eq]
          calc ENNReal.ofReal ((1 / 3 : ℝ) ^ (3 * n))
              = ENNReal.ofReal (27 * ((1 / 9 : ℝ) ^ (n + 1)) ^ (3 / 2 : ℝ)) := by rw [h19_eq]
            _ ≤ ENNReal.ofReal (27 * d ^ (3 / 2 : ℝ)) :=
                ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle_d (by norm_num))
            _ = 27 * Metric.ediam s ^ (3 / 2 : ℝ) := by
                rw [ENNReal.ofReal_mul (by norm_num), hpow_d]; norm_num
        calc ((216 : ℝ≥0∞)⁻¹ • μ) s = (216 : ℝ≥0∞)⁻¹ * μ s := rfl
          _ ≤ (216 : ℝ≥0∞)⁻¹ * (8 * ENNReal.ofReal ((1 / 3 : ℝ) ^ (3 * n))) :=
                mul_le_mul_of_nonneg_left hμ_le (by positivity)
          _ ≤ (216 : ℝ≥0∞)⁻¹ * (8 * (27 * Metric.ediam s ^ (3 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hrpow_bound (by positivity)) (by positivity)
          _ = Metric.ediam s ^ (3 / 2 : ℝ) := by
                rw [← mul_assoc, ← mul_assoc,
                  show (216 : ℝ≥0∞)⁻¹ * 8 * 27 = 1 by
                    rw [mul_assoc, show (8 : ℝ≥0∞) * 27 = 216 by norm_num]
                    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
                  one_mul]
  have hle_haus : ((216 : ℝ≥0∞)⁻¹ • μ) ≤ μH[(3 / 2 : ℝ)] :=
    MeasureTheory.Measure.le_hausdorffMeasure (3 / 2) ((216 : ℝ≥0∞)⁻¹ • μ) 1 one_pos hμ_ediam
  have hhaus_pos : 0 < μH[((3 / 2 : ℝ≥0) : ℝ)] (Set.graphOn g (Icc 0 1)) := by
    have h1 : (0 : ℝ≥0∞) < (216 : ℝ≥0∞)⁻¹ := by norm_num
    have h2 : ((216 : ℝ≥0∞)⁻¹ • μ) (Set.graphOn g (Icc 0 1)) = (216 : ℝ≥0∞)⁻¹ := by
      rw [smul_apply, smul_eq_mul, hμ_graph, mul_one]
    calc (0 : ℝ≥0∞) < ((216 : ℝ≥0∞)⁻¹ • μ) (Set.graphOn g (Icc 0 1)) := by rw [h2]; exact h1
      _ ≤ μH[((3 / 2 : ℝ≥0) : ℝ)] (Set.graphOn g (Icc 0 1)) := by
          simpa using hle_haus (Set.graphOn g (Icc 0 1))
  have hdim_ge : ENNReal.ofReal (3 / 2) ≤ dimH (Set.graphOn g (Icc 0 1)) := by
    rw [show ENNReal.ofReal (3 / 2) = ((3 / 2 : ℝ≥0) : ℝ≥0∞) by
      rw [show (3 / 2 : ℝ) = ((3 / 2 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]]
    exact le_dimH_of_hausdorffMeasure_ne_zero hhaus_pos.ne'
  have hupper_le : Metric.upperBoxDim (Set.graphOn g (Icc 0 1)) ≤ ENNReal.ofReal (3 / 2) := by
    convert Metric.upperBoxDim_graphOn_Icc_zero_one_le_two_sub (f := g) (σ := 1 / 2)
      ⟨by norm_num, by norm_num⟩ ⟨6, hg_hold⟩
    norm_num
  have hdimH_eq : dimH (Set.graphOn g (Icc 0 1)) = ENNReal.ofReal (3 / 2) :=
    le_antisymm ((Metric.dimH_le_upperBoxDim (Set.graphOn g (Icc 0 1))).trans hupper_le) hdim_ge
  have hlower_eq : Metric.lowerBoxDim (Set.graphOn g (Icc 0 1)) = ENNReal.ofReal (3 / 2) :=
    le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim (Set.graphOn g (Icc 0 1))).trans hupper_le)
      (hdim_ge.trans (Metric.dimH_le_lowerBoxDim (Set.graphOn g (Icc 0 1))))
  have hupper_eq : Metric.upperBoxDim (Set.graphOn g (Icc 0 1)) = ENNReal.ofReal (3 / 2) :=
    le_antisymm hupper_le (hdim_ge.trans (Metric.dimH_le_upperBoxDim (Set.graphOn g (Icc 0 1))))
  have hpack_eq : Metric.packingDim (Set.graphOn g (Icc 0 1)) = ENNReal.ofReal (3 / 2) :=
    le_antisymm ((Metric.packingDim_le_upperBoxDim (Set.graphOn g (Icc 0 1))).trans hupper_le)
      (hdim_ge.trans (Metric.dimH_le_packingDim (Set.graphOn g (Icc 0 1))))
  exact ⟨hdimH_eq, ⟨hlower_eq, hupper_eq⟩, hpack_eq⟩

end NonaryCoordinateEngine

/-! ### 2. Peano's Coordinate Functions `Real.peanoFst` and `Real.peanoSnd` -/

namespace Real

open _root_.Real

private noncomputable def peanoNode : Fin 10 → ℝ := fun n ↦ (n : ℝ) / 9

private lemma strictMono_peanoNode : StrictMono peanoNode := fun i j hij ↦ by
  dsimp [peanoNode]; linarith [show (i : ℝ) < (j : ℝ) from Nat.cast_lt.mpr hij]

private lemma peanoSubMap_eq (k : Fin 9) (t : ℝ) :
    _root_.Dynamics.fifSubMap peanoNode k t = (t + (k : ℝ)) / 9 := by
  rw [_root_.Dynamics.fifSubMap_apply, _root_.Dynamics.fifShiftCoeff_apply,
    _root_.Dynamics.fifScaleCoeff_apply]
  dsimp [peanoNode, Fin.last]; push_cast; ring

private noncomputable def peanoFstNodeVal : Fin 10 → ℝ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 / 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1 / 3 | ⟨4, _⟩ => 2 / 3
  | ⟨5, _⟩ => 1 / 3 | ⟨6, _⟩ => 2 / 3 | ⟨7, _⟩ => 1 | ⟨8, _⟩ => 2 / 3 | ⟨9, _⟩ => 1

private noncomputable def peanoFstScale : Fin 9 → ℝ
  | ⟨0, _⟩ => 1 / 3 | ⟨1, _⟩ => -1 / 3 | ⟨2, _⟩ => 1 / 3
  | ⟨3, _⟩ => 1 / 3 | ⟨4, _⟩ => -1 / 3 | ⟨5, _⟩ => 1 / 3
  | ⟨6, _⟩ => 1 / 3 | ⟨7, _⟩ => -1 / 3 | ⟨8, _⟩ => 1 / 3

private noncomputable def peanoFstShift (k : Fin 9) (_ : ℝ) : ℝ :=
  match k with
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 / 3 | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1 / 3 | ⟨4, _⟩ => 2 / 3 | ⟨5, _⟩ => 1 / 3
  | ⟨6, _⟩ => 2 / 3 | ⟨7, _⟩ => 1 | ⟨8, _⟩ => 2 / 3

private lemma peanoFst_contractive : _root_.Dynamics.IsRBVerticallyContractive peanoFstScale := by
  intro k; fin_cases k <;> norm_num [peanoFstScale]

private lemma peanoFst_cont :
    ∀ k : Fin 9, ContinuousOn (peanoFstShift k) (Icc (peanoNode 0) (peanoNode (Fin.last 9))) :=
  fun _ ↦ continuousOn_const

private lemma peanoFst_joined :
    _root_.Dynamics.IsFIFEndpointJoined peanoNode peanoFstNodeVal peanoFstScale peanoFstShift := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    fin_cases k <;> norm_num [peanoNode, peanoFstNodeVal, peanoFstScale, peanoFstShift, Fin.last]

private noncomputable def peanoSndNodeVal : Fin 10 → ℝ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 / 3 | ⟨2, _⟩ => 2 / 3 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 2 / 3
  | ⟨5, _⟩ => 1 / 3 | ⟨6, _⟩ => 0 | ⟨7, _⟩ => 1 / 3 | ⟨8, _⟩ => 2 / 3 | ⟨9, _⟩ => 1

private noncomputable def peanoSndScale : Fin 9 → ℝ
  | ⟨0, _⟩ => 1 / 3 | ⟨1, _⟩ => 1 / 3 | ⟨2, _⟩ => 1 / 3
  | ⟨3, _⟩ => -1 / 3 | ⟨4, _⟩ => -1 / 3 | ⟨5, _⟩ => -1 / 3
  | ⟨6, _⟩ => 1 / 3 | ⟨7, _⟩ => 1 / 3 | ⟨8, _⟩ => 1 / 3

private noncomputable def peanoSndShift (k : Fin 9) (_ : ℝ) : ℝ :=
  match k with
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 / 3 | ⟨2, _⟩ => 2 / 3
  | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 2 / 3 | ⟨5, _⟩ => 1 / 3
  | ⟨6, _⟩ => 0 | ⟨7, _⟩ => 1 / 3 | ⟨8, _⟩ => 2 / 3

private lemma peanoSnd_contractive : _root_.Dynamics.IsRBVerticallyContractive peanoSndScale := by
  intro k; fin_cases k <;> norm_num [peanoSndScale]

private lemma peanoSnd_cont :
    ∀ k : Fin 9, ContinuousOn (peanoSndShift k) (Icc (peanoNode 0) (peanoNode (Fin.last 9))) :=
  fun _ ↦ continuousOn_const

private lemma peanoSnd_joined :
    _root_.Dynamics.IsFIFEndpointJoined peanoNode peanoSndNodeVal peanoSndScale peanoSndShift := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    fin_cases k <;> norm_num [peanoNode, peanoSndNodeVal, peanoSndScale, peanoSndShift, Fin.last]

/-- First coordinate function `g₁ : ℝ → ℝ` of Peano's space-filling curve on `[0, 1]`. -/
noncomputable def peanoFst (t : ℝ) : ℝ :=
  _root_.Dynamics.univariateFIF strictMono_peanoNode peanoFst_contractive peanoFst_cont
    peanoFst_joined t

/-- Second coordinate function `g₂ : ℝ → ℝ` of Peano's space-filling curve on `[0, 1]`. -/
noncomputable def peanoSnd (t : ℝ) : ℝ :=
  _root_.Dynamics.univariateFIF strictMono_peanoNode peanoSnd_contractive peanoSnd_cont
    peanoSnd_joined t

/-- Global continuity of `Real.peanoFst` on `ℝ`. -/
@[fun_prop] theorem continuous_peanoFst : Continuous peanoFst :=
  _root_.Dynamics.continuous_univariateFIF strictMono_peanoNode peanoFst_contractive peanoFst_cont
    peanoFst_joined

/-- Global continuity of `Real.peanoSnd` on `ℝ`. -/
@[fun_prop] theorem continuous_peanoSnd : Continuous peanoSnd :=
  _root_.Dynamics.continuous_univariateFIF strictMono_peanoNode peanoSnd_contractive peanoSnd_cont
    peanoSnd_joined

/-- Left endpoint evaluation `peanoFst 0 = 0`. -/
@[simp] theorem peanoFst_zero : peanoFst 0 = 0 := by
  have h := _root_.Dynamics.univariateFIF_node strictMono_peanoNode peanoFst_contractive
    peanoFst_cont peanoFst_joined 0
  rw [peanoFst]
  simpa [peanoNode, peanoFstNodeVal] using h

/-- Right endpoint evaluation `peanoFst 1 = 1`. -/
@[simp] theorem peanoFst_one : peanoFst 1 = 1 := by
  have h := _root_.Dynamics.univariateFIF_node strictMono_peanoNode peanoFst_contractive
    peanoFst_cont peanoFst_joined (Fin.last 9)
  rw [peanoFst]
  simpa [peanoNode, peanoFstNodeVal, Fin.last] using h

/-- Left endpoint evaluation `peanoSnd 0 = 0`. -/
@[simp] theorem peanoSnd_zero : peanoSnd 0 = 0 := by
  have h := _root_.Dynamics.univariateFIF_node strictMono_peanoNode peanoSnd_contractive
    peanoSnd_cont peanoSnd_joined 0
  rw [peanoSnd]
  simpa [peanoNode, peanoSndNodeVal] using h

/-- Right endpoint evaluation `peanoSnd 1 = 1`. -/
@[simp] theorem peanoSnd_one : peanoSnd 1 = 1 := by
  have h := _root_.Dynamics.univariateFIF_node strictMono_peanoNode peanoSnd_contractive
    peanoSnd_cont peanoSnd_joined (Fin.last 9)
  rw [peanoSnd]
  simpa [peanoNode, peanoSndNodeVal, Fin.last] using h

private lemma peanoFst_nonary (k : Fin 9) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    peanoFst ((t + (k : ℝ)) / 9) = peanoFstScale k * peanoFst t + peanoFstShift k 0 := by
  have ht' : t ∈ Icc (peanoNode 0) (peanoNode (Fin.last 9)) := by
    simpa [peanoNode, Fin.last] using ht
  have h := _root_.Dynamics.univariateFIF_fifSubMap_eq strictMono_peanoNode peanoFst_contractive
    peanoFst_cont peanoFst_joined k ht'
  rw [peanoSubMap_eq] at h
  change _ = _ + peanoFstShift k 0 at h
  simpa only [peanoFst] using h

private lemma peanoSnd_nonary (k : Fin 9) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    peanoSnd ((t + (k : ℝ)) / 9) = peanoSndScale k * peanoSnd t + peanoSndShift k 0 := by
  have ht' : t ∈ Icc (peanoNode 0) (peanoNode (Fin.last 9)) := by
    simpa [peanoNode, Fin.last] using ht
  have h := _root_.Dynamics.univariateFIF_fifSubMap_eq strictMono_peanoNode peanoSnd_contractive
    peanoSnd_cont peanoSnd_joined k ht'
  rw [peanoSubMap_eq] at h
  change _ = _ + peanoSndShift k 0 at h
  simpa only [peanoSnd] using h

private lemma peanoFst_abs_scale (k : Fin 9) : |peanoFstScale k| = 1 / 3 := by
  fin_cases k <;> norm_num [peanoFstScale]

private lemma peanoSnd_abs_scale (k : Fin 9) : |peanoSndScale k| = 1 / 3 := by
  fin_cases k <;> norm_num [peanoSndScale]

private lemma peanoFst_mapsTo_Icc (k : Fin 9) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    peanoFstScale k * y + peanoFstShift k 0 ∈ Icc (0 : ℝ) 1 := by
  fin_cases k <;> dsimp [peanoFstScale, peanoFstShift] <;>
    exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩

private lemma peanoSnd_mapsTo_Icc (k : Fin 9) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    peanoSndScale k * y + peanoSndShift k 0 ∈ Icc (0 : ℝ) 1 := by
  fin_cases k <;> dsimp [peanoSndScale, peanoSndShift] <;>
    exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩

/-- Range bound `peanoFst t ∈ [0, 1]` for `t ∈ [0, 1]`. -/
theorem peanoFst_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : peanoFst t ∈ Icc (0 : ℝ) 1 :=
  nonary_unit_interval_bound continuous_peanoFst.continuousOn peanoFst_abs_scale
    (fun k _ hy ↦ peanoFst_mapsTo_Icc k hy) (fun k _ ht' ↦ peanoFst_nonary k ht') t ht

/-- Range bound `peanoSnd t ∈ [0, 1]` for `t ∈ [0, 1]`. -/
theorem peanoSnd_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : peanoSnd t ∈ Icc (0 : ℝ) 1 :=
  nonary_unit_interval_bound continuous_peanoSnd.continuousOn peanoSnd_abs_scale
    (fun k _ hy ↦ peanoSnd_mapsTo_Icc k hy) (fun k _ ht' ↦ peanoSnd_nonary k ht') t ht

/-- `Real.peanoFst` is `(6, 1/2)`-Hölder continuous on `[0, 1]`. -/
theorem holderOnWith_peanoFst : HolderOnWith 6 (1 / 2 : ℝ≥0) peanoFst (Icc 0 1) :=
  nonary_holderOnWith_half (fun _ ht ↦ peanoFst_mem_Icc ht) peanoFst_abs_scale
    fun k _ ht ↦ peanoFst_nonary k ht

/-- `Real.peanoSnd` is `(6, 1/2)`-Hölder continuous on `[0, 1]`. -/
theorem holderOnWith_peanoSnd : HolderOnWith 6 (1 / 2 : ℝ≥0) peanoSnd (Icc 0 1) :=
  nonary_holderOnWith_half (fun _ ht ↦ peanoSnd_mem_Icc ht) peanoSnd_abs_scale
    fun k _ ht ↦ peanoSnd_nonary k ht

private lemma intervalIntegral_third_pos (q : ℝ) {φ : ℝ → ℝ} :
    ∫ y in (0 : ℝ)..1, φ ((1 / 3 : ℝ) * y + q) = 3 * ∫ z in q..(q + 1 / 3), φ z := by
  have h := intervalIntegral.integral_comp_mul_add (f := φ) (a := (0 : ℝ)) (b := 1)
    (c := (1 / 3 : ℝ)) (by norm_num) q
  rw [mul_zero, zero_add, mul_one, show (1 / 3 : ℝ)⁻¹ = 3 by norm_num, smul_eq_mul,
    show (1 / 3 : ℝ) + q = q + 1 / 3 by ring] at h
  exact h

private lemma intervalIntegral_third_neg (q : ℝ) {φ : ℝ → ℝ} :
    ∫ y in (0 : ℝ)..1, φ ((-1 / 3 : ℝ) * y + q) = 3 * ∫ z in (q - 1 / 3)..q, φ z := by
  have h := intervalIntegral.integral_comp_mul_add (f := φ) (a := (0 : ℝ)) (b := 1)
    (c := (-1 / 3 : ℝ)) (by norm_num) q
  rw [mul_zero, zero_add, mul_one, show (-1 / 3 : ℝ)⁻¹ = -3 by norm_num, smul_eq_mul,
    intervalIntegral.integral_symm (-1 / 3 + q) q,
    show (-1 / 3 : ℝ) + q = q - 1 / 3 by ring] at h
  linarith

private lemma peanoFst_transfer_avg (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ y in (0 : ℝ)..1,
        nonaryTransfer (α := peanoFstScale) (c := fun k ↦ peanoFstShift k 0) φ y =
      ∫ y in (0 : ℝ)..1, φ y := by
  have hint : ∀ k : Fin 9, IntervalIntegrable
      (fun y ↦ φ (peanoFstScale k * y + peanoFstShift k 0)) volume 0 1 := fun k ↦
    (hφ.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable 0 1
  dsimp [nonaryTransfer]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum fun k _ ↦ hint k]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]
  dsimp [peanoFstScale, peanoFstShift]
  simp_rw [intervalIntegral_third_pos, intervalIntegral_third_neg]
  have h1 := hφ.intervalIntegrable (μ := volume) (0 : ℝ) (1 / 3)
  have h2 := hφ.intervalIntegrable (μ := volume) (1 / 3 : ℝ) (2 / 3)
  have h3 := hφ.intervalIntegrable (μ := volume) (2 / 3 : ℝ) 1
  have h12 : (∫ z in (0 : ℝ)..(1 / 3), φ z) + ∫ z in (1 / 3 : ℝ)..(2 / 3), φ z =
      ∫ z in (0 : ℝ)..(2 / 3), φ z :=
    intervalIntegral.integral_add_adjacent_intervals h1 h2
  have h123 : (∫ z in (0 : ℝ)..(2 / 3), φ z) + ∫ z in (2 / 3 : ℝ)..1, φ z =
      ∫ z in (0 : ℝ)..1, φ z :=
    intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
  norm_num at *
  linarith

private lemma peanoSnd_transfer_avg (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ y in (0 : ℝ)..1,
        nonaryTransfer (α := peanoSndScale) (c := fun k ↦ peanoSndShift k 0) φ y =
      ∫ y in (0 : ℝ)..1, φ y := by
  have hint : ∀ k : Fin 9, IntervalIntegrable
      (fun y ↦ φ (peanoSndScale k * y + peanoSndShift k 0)) volume 0 1 := fun k ↦
    (hφ.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable 0 1
  dsimp [nonaryTransfer]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum fun k _ ↦ hint k]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]
  dsimp [peanoSndScale, peanoSndShift]
  simp_rw [intervalIntegral_third_pos, intervalIntegral_third_neg]
  have h1 := hφ.intervalIntegrable (μ := volume) (0 : ℝ) (1 / 3)
  have h2 := hφ.intervalIntegrable (μ := volume) (1 / 3 : ℝ) (2 / 3)
  have h3 := hφ.intervalIntegrable (μ := volume) (2 / 3 : ℝ) 1
  have h12 : (∫ z in (0 : ℝ)..(1 / 3), φ z) + ∫ z in (1 / 3 : ℝ)..(2 / 3), φ z =
      ∫ z in (0 : ℝ)..(2 / 3), φ z :=
    intervalIntegral.integral_add_adjacent_intervals h1 h2
  have h123 : (∫ z in (0 : ℝ)..(2 / 3), φ z) + ∫ z in (2 / 3 : ℝ)..1, φ z =
      ∫ z in (0 : ℝ)..1, φ z :=
    intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
  norm_num at *
  linarith

/-- Exact fractal dimensions (`dimH = HasBoxDim = packingDim = 3 / 2`) of the graph of
`Real.peanoFst` over `[0, 1]`. -/
theorem dimensions_graphOn_peanoFst :
    dimH (Set.graphOn peanoFst (Icc 0 1)) = ENNReal.ofReal (3 / 2) ∧
      Metric.HasBoxDim (Set.graphOn peanoFst (Icc 0 1)) (ENNReal.ofReal (3 / 2)) ∧
      Metric.packingDim (Set.graphOn peanoFst (Icc 0 1)) = ENNReal.ofReal (3 / 2) :=
  dimH_graphOn_nonary_eq_three_halves continuous_peanoFst (fun _ ht ↦ peanoFst_mem_Icc ht)
    holderOnWith_peanoFst peanoFst_abs_scale (fun k _ ht ↦ peanoFst_nonary k ht)
    peanoFst_transfer_avg

/-- Exact fractal dimensions (`dimH = HasBoxDim = packingDim = 3 / 2`) of the graph of
`Real.peanoSnd` over `[0, 1]`. -/
theorem dimensions_graphOn_peanoSnd :
    dimH (Set.graphOn peanoSnd (Icc 0 1)) = ENNReal.ofReal (3 / 2) ∧
      Metric.HasBoxDim (Set.graphOn peanoSnd (Icc 0 1)) (ENNReal.ofReal (3 / 2)) ∧
      Metric.packingDim (Set.graphOn peanoSnd (Icc 0 1)) = ENNReal.ofReal (3 / 2) :=
  dimH_graphOn_nonary_eq_three_halves continuous_peanoSnd (fun _ ht ↦ peanoSnd_mem_Icc ht)
    holderOnWith_peanoSnd peanoSnd_abs_scale (fun k _ ht ↦ peanoSnd_nonary k ht)
    peanoSnd_transfer_avg

/-- The graph of `Real.peanoFst` over `[0, 1]` has Hausdorff dimension `3 / 2`. -/
theorem dimH_graphOn_peanoFst :
    dimH (Set.graphOn peanoFst (Icc 0 1)) = ENNReal.ofReal (3 / 2) :=
  dimensions_graphOn_peanoFst.1

/-- The graph of `Real.peanoSnd` over `[0, 1]` has Hausdorff dimension `3 / 2`. -/
theorem dimH_graphOn_peanoSnd :
    dimH (Set.graphOn peanoSnd (Icc 0 1)) = ENNReal.ofReal (3 / 2) :=
  dimensions_graphOn_peanoSnd.1

/-- The graph of `Real.peanoFst` over `[0, 1]` has exact box-counting dimension `3 / 2`. -/
theorem hasBoxDim_graphOn_peanoFst :
    Metric.HasBoxDim (Set.graphOn peanoFst (Icc 0 1)) (ENNReal.ofReal (3 / 2)) :=
  dimensions_graphOn_peanoFst.2.1

/-- The graph of `Real.peanoSnd` over `[0, 1]` has exact box-counting dimension `3 / 2`. -/
theorem hasBoxDim_graphOn_peanoSnd :
    Metric.HasBoxDim (Set.graphOn peanoSnd (Icc 0 1)) (ENNReal.ofReal (3 / 2)) :=
  dimensions_graphOn_peanoSnd.2.1

/-- The graph of `Real.peanoFst` over `[0, 1]` has packing dimension `3 / 2`. -/
theorem packingDim_graphOn_peanoFst :
    Metric.packingDim (Set.graphOn peanoFst (Icc 0 1)) = ENNReal.ofReal (3 / 2) :=
  dimensions_graphOn_peanoFst.2.2

/-- The graph of `Real.peanoSnd` over `[0, 1]` has packing dimension `3 / 2`. -/
theorem packingDim_graphOn_peanoSnd :
    Metric.packingDim (Set.graphOn peanoSnd (Icc 0 1)) = ENNReal.ofReal (3 / 2) :=
  dimensions_graphOn_peanoSnd.2.2

end Real

/-! ### 3. Peano's Space-Filling Curve `Complex.peanoPairCurve` and Remark 3.6 -/

namespace Complex

open _root_.Complex

private noncomputable def peanoSquareMap (k : Fin 9) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.peanoFstScale k * p.1 + Real.peanoFstShift k 0,
    Real.peanoSndScale k * p.2 + Real.peanoSndShift k 0)

private lemma dist_peanoSquareMap (k : Fin 9) (p q : ℝ × ℝ) :
    dist (peanoSquareMap k p) (peanoSquareMap k q) = (1 / 3 : ℝ) * dist p q := by
  dsimp [peanoSquareMap]
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  have h1 : |Real.peanoFstScale k * p.1 + Real.peanoFstShift k 0 -
      (Real.peanoFstScale k * q.1 + Real.peanoFstShift k 0)| = (1 / 3 : ℝ) * |p.1 - q.1| := by
    rw [show Real.peanoFstScale k * p.1 + Real.peanoFstShift k 0 -
        (Real.peanoFstScale k * q.1 + Real.peanoFstShift k 0) =
        Real.peanoFstScale k * (p.1 - q.1) by ring,
      abs_mul, Real.peanoFst_abs_scale k]
  have h2 : |Real.peanoSndScale k * p.2 + Real.peanoSndShift k 0 -
      (Real.peanoSndScale k * q.2 + Real.peanoSndShift k 0)| = (1 / 3 : ℝ) * |p.2 - q.2| := by
    rw [show Real.peanoSndScale k * p.2 + Real.peanoSndShift k 0 -
        (Real.peanoSndScale k * q.2 + Real.peanoSndShift k 0) =
        Real.peanoSndScale k * (p.2 - q.2) by ring,
      abs_mul, Real.peanoSnd_abs_scale k]
  rw [h1, h2, mul_max_of_nonneg _ _ (by norm_num)]

/-- Peano's continuous space-filling curve `g = (peanoFst, peanoSnd) : ℝ → ℝ × ℝ` on `[0, 1]`. -/
@[expose] noncomputable def peanoPairCurve (t : ℝ) : ℝ × ℝ := (Real.peanoFst t, Real.peanoSnd t)

/-- Complex-valued Peano curve `f(t) = peanoFst t + i * peanoSnd t`. -/
@[expose] noncomputable def peanoComplexCurve (t : ℝ) : ℂ :=
  (Real.peanoFst t : ℂ) + (Real.peanoSnd t : ℂ) * Complex.I

theorem peanoPairCurve_def (t : ℝ) :
    peanoPairCurve t = (Real.peanoFst t, Real.peanoSnd t) := rfl

theorem peanoComplexCurve_def (t : ℝ) :
    peanoComplexCurve t = (Real.peanoFst t : ℂ) + (Real.peanoSnd t : ℂ) * Complex.I := rfl

/-- Global continuity of `Complex.peanoPairCurve`. -/
@[fun_prop] theorem continuous_peanoPairCurve : Continuous peanoPairCurve :=
  Real.continuous_peanoFst.prodMk Real.continuous_peanoSnd

/-- Global continuity of `Complex.peanoComplexCurve`. -/
@[fun_prop] theorem continuous_peanoComplexCurve : Continuous peanoComplexCurve :=
  (Complex.continuous_ofReal.comp Real.continuous_peanoFst).add
    ((Complex.continuous_ofReal.comp Real.continuous_peanoSnd).mul continuous_const)

/-- Left endpoint evaluation `peanoPairCurve 0 = (0, 0)`. -/
@[simp] theorem peanoPairCurve_zero : peanoPairCurve 0 = (0, 0) := by
  simp [peanoPairCurve]

/-- Right endpoint evaluation `peanoPairCurve 1 = (1, 1)`. -/
@[simp] theorem peanoPairCurve_one : peanoPairCurve 1 = (1, 1) := by
  simp [peanoPairCurve]

private lemma peanoPairCurve_nonary (k : Fin 9) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    peanoPairCurve ((t + (k : ℝ)) / 9) = peanoSquareMap k (peanoPairCurve t) := by
  ext <;> simp [peanoPairCurve, peanoSquareMap, Real.peanoFst_nonary k ht,
    Real.peanoSnd_nonary k ht]

private lemma unitSquare_subset_iUnion_peanoSquareMap :
    Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆
      ⋃ k : Fin 9, peanoSquareMap k '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  rcases le_total x (1 / 3) with hx_a | hx_bc
  · rcases le_total y (1 / 3) with hy_a | hy_bc
    · exact mem_iUnion.mpr ⟨0, (3 * x, 3 * y),
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        by simp only [peanoSquareMap, Real.peanoFstScale, Real.peanoFstShift,
          Real.peanoSndScale, Real.peanoSndShift]; ext <;> ring⟩
    · rcases le_total y (2 / 3) with hy_b | hy_c
      · exact mem_iUnion.mpr ⟨1, (1 - 3 * x, 3 * y - 1),
          ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
          by simp only [peanoSquareMap, Real.peanoFstScale, Real.peanoFstShift,
            Real.peanoSndScale, Real.peanoSndShift]; ext <;> ring⟩
      · exact mem_iUnion.mpr ⟨2, (3 * x, 3 * y - 2),
          ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
          by simp only [peanoSquareMap, Real.peanoFstScale, Real.peanoFstShift,
            Real.peanoSndScale, Real.peanoSndShift]; ext <;> ring⟩
  · rcases le_total x (2 / 3) with hx_b | hx_c
    · rcases le_total y (1 / 3) with hy_a | hy_bc
      · exact mem_iUnion.mpr ⟨5, (3 * x - 1, 1 - 3 * y),
          ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
          by simp only [peanoSquareMap, Real.peanoFstScale, Real.peanoFstShift,
            Real.peanoSndScale, Real.peanoSndShift]; ext <;> ring⟩
      · rcases le_total y (2 / 3) with hy_b | hy_c
        · exact mem_iUnion.mpr ⟨4, (2 - 3 * x, 2 - 3 * y),
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
            by simp only [peanoSquareMap, Real.peanoFstScale, Real.peanoFstShift,
              Real.peanoSndScale, Real.peanoSndShift]; ext <;> ring⟩
        · exact mem_iUnion.mpr ⟨3, (3 * x - 1, 3 - 3 * y),
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
            by simp only [peanoSquareMap, Real.peanoFstScale, Real.peanoFstShift,
              Real.peanoSndScale, Real.peanoSndShift]; ext <;> ring⟩
    · rcases le_total y (1 / 3) with hy_a | hy_bc
      · exact mem_iUnion.mpr ⟨6, (3 * x - 2, 3 * y),
          ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
          by simp only [peanoSquareMap, Real.peanoFstScale, Real.peanoFstShift,
            Real.peanoSndScale, Real.peanoSndShift]; ext <;> ring⟩
      · rcases le_total y (2 / 3) with hy_b | hy_c
        · exact mem_iUnion.mpr ⟨7, (3 - 3 * x, 3 * y - 1),
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
            by simp only [peanoSquareMap, Real.peanoFstScale, Real.peanoFstShift,
              Real.peanoSndScale, Real.peanoSndShift]; ext <;> ring⟩
        · exact mem_iUnion.mpr ⟨8, (3 * x - 2, 3 * y - 2),
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
            by simp only [peanoSquareMap, Real.peanoFstScale, Real.peanoFstShift,
              Real.peanoSndScale, Real.peanoSndShift]; ext <;> ring⟩

/-- Space-filling surjectivity: `peanoPairCurve` maps `[0, 1]` onto `[0, 1] × [0, 1]`. -/
theorem image_peanoPairCurve_Icc : peanoPairCurve '' Icc 0 1 = Icc 0 1 ×ˢ Icc 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨Real.peanoFst_mem_Icc ht, Real.peanoSnd_mem_Icc ht⟩
  · intro p hp
    have happrox : ∀ n : ℕ, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        ∃ t ∈ Icc (0 : ℝ) 1, dist (peanoPairCurve t) q ≤ (1 / 3 : ℝ) ^ n := by
      intro n
      induction n with
      | zero =>
        intro q hq
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        rw [pow_zero, peanoPairCurve_zero, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_le (abs_le.mpr ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩)
          (abs_le.mpr ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩)
      | succ n ih =>
        intro q hq
        obtain ⟨k, q', hq', rfl⟩ := mem_iUnion.mp (unitSquare_subset_iUnion_peanoSquareMap hq)
        obtain ⟨t', ht', hdist'⟩ := ih q' hq'
        have hk8 : (k : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
        refine ⟨(t' + (k : ℝ)) / 9,
          ⟨div_nonneg (add_nonneg ht'.1 (Nat.cast_nonneg _)) (by norm_num),
            (div_le_one (by norm_num)).mpr (by linarith [ht'.2])⟩, ?_⟩
        rw [peanoPairCurve_nonary k ht', dist_peanoSquareMap, pow_succ']
        exact mul_le_mul_of_nonneg_left hdist' (by norm_num)
    have hclos : p ∈ closure (peanoPairCurve '' Icc 0 1) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
      obtain ⟨t, ht, hdist⟩ := happrox n p hp
      exact ⟨peanoPairCurve t, mem_image_of_mem _ ht, by rw [dist_comm]; linarith⟩
    have hclosed : IsClosed (peanoPairCurve '' Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image continuous_peanoPairCurve).isClosed
    rwa [hclosed.closure_eq] at hclos

/-- `Complex.peanoPairCurve` is `(6, 1/2)`-Hölder continuous on `[0, 1]`. -/
theorem holderOnWith_peanoPairCurve :
    HolderOnWith 6 (1 / 2 : ℝ≥0) peanoPairCurve (Icc 0 1) := by
  intro s hs t ht
  have h1 := Real.holderOnWith_peanoFst s hs t ht
  have h2 := Real.holderOnWith_peanoSnd s hs t ht
  simpa [peanoPairCurve, Prod.edist_eq] using max_le h1 h2

/-- `Complex.peanoComplexCurve` is `(12, 1/2)`-Hölder continuous on `[0, 1]`. -/
theorem holderOnWith_peanoComplexCurve :
    HolderOnWith 12 (1 / 2 : ℝ≥0) peanoComplexCurve (Icc 0 1) := by
  rw [funext peanoComplexCurve_def]
  simpa only [show (6 : ℝ≥0) + 6 = 12 by norm_num] using
    HolderOnWith.complex_add_mul_I Real.holderOnWith_peanoFst Real.holderOnWith_peanoSnd

/-- The graph of `Complex.peanoPairCurve` over `[0, 1]` has Hausdorff dimension `≥ 2`. -/
theorem two_le_dimH_graphOn_peanoPairCurve :
    2 ≤ dimH (Set.graphOn peanoPairCurve (Icc 0 1)) := by
  have hproj :
      Prod.snd '' Set.graphOn peanoPairCurve (Icc 0 1) = peanoPairCurve '' Icc 0 1 := by
    ext p; simp [Set.graphOn]
  have himg_dim : dimH (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 2 := by
    have hint : (interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).Nonempty := by
      rw [interior_prod_eq, interior_Icc]; exact ⟨(1 / 2, 1 / 2), by norm_num, by norm_num⟩
    rw [Real.dimH_of_nonempty_interior hint, Module.finrank_prod, Module.finrank_self]; norm_num
  calc
    (2 : ℝ≥0∞) = dimH (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := himg_dim.symm
    _ = dimH (Prod.snd '' Set.graphOn peanoPairCurve (Icc 0 1)) := by
      rw [hproj, image_peanoPairCurve_Icc]
    _ ≤ dimH (Set.graphOn peanoPairCurve (Icc 0 1)) := LipschitzWith.prod_snd.dimH_image_le _

/-- The graph of `Complex.peanoComplexCurve` over `[0, 1]` has Hausdorff dimension `≥ 2`. -/
theorem two_le_dimH_graphOn_peanoComplexCurve :
    2 ≤ dimH (Set.graphOn peanoComplexCurve (Icc 0 1)) := by
  rw [funext peanoComplexCurve_def, dimH_graphOn_eq_prod Real.peanoFst Real.peanoSnd]
  exact two_le_dimH_graphOn_peanoPairCurve

/-- Complete formalization of Remark 3.6 (`arXiv:2204.03622v1`, `main.tex`, lines 336–338):
Peano's space-filling curve `g = (g₁, g₂) : [0, 1] → [0, 1] × [0, 1]` is `1/2`-Hölder continuous,
its coordinate graphs satisfy `dimH(G(g₁)) = dimH(G(g₂)) = 3 / 2`, while `2 ≤ dimH(G(g))` and for
`f(x) = g₁(x) + i g₂(x)` we have `2 ≤ dimH(G(f))` and `ENNReal.ofReal (2 - 1 / 2) < dimH(G(f))`. -/
theorem exists_peano_halfHolder_remark :
    ∃ (g : ℝ → ℝ × ℝ) (C : ℝ≥0),
      g '' Icc 0 1 = Icc 0 1 ×ˢ Icc 0 1 ∧
      HolderOnWith C (1 / 2 : ℝ≥0) g (Icc 0 1) ∧
      dimH (Set.graphOn (fun t ↦ (g t).1) (Icc 0 1)) = ENNReal.ofReal (3 / 2) ∧
      dimH (Set.graphOn (fun t ↦ (g t).2) (Icc 0 1)) = ENNReal.ofReal (3 / 2) ∧
      2 ≤ dimH (Set.graphOn g (Icc 0 1)) ∧
      2 ≤ dimH (Set.graphOn (fun t ↦ ((g t).1 : ℂ) + ((g t).2 : ℂ) * Complex.I) (Icc 0 1)) ∧
      ENNReal.ofReal (2 - (1 / 2 : ℝ)) <
        dimH (Set.graphOn (fun t ↦ ((g t).1 : ℂ) + ((g t).2 : ℂ) * Complex.I) (Icc 0 1)) := by
  refine ⟨peanoPairCurve, 6, image_peanoPairCurve_Icc, holderOnWith_peanoPairCurve,
    Real.dimH_graphOn_peanoFst, Real.dimH_graphOn_peanoSnd, two_le_dimH_graphOn_peanoPairCurve,
    two_le_dimH_graphOn_peanoComplexCurve, ?_⟩
  have hlt : ENNReal.ofReal (2 - (1 / 2 : ℝ)) < 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr (by norm_num)
  exact hlt.trans_le two_le_dimH_graphOn_peanoComplexCurve

end Complex

end Papers.arxiv_2204_03622

end

