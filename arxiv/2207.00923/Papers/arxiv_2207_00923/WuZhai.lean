module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, "On fractional sums of the
   divisor functions", arXiv:2207.00923, https://arxiv.org/abs/2207.00923, DOI:
   https://doi.org/10.1142/S1793042123500665. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2207_00923/README.md.
-/

public import Papers.arxiv_2207_00923.HyperbolaReduction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Wu--Zhai Fractional Sum Asymptotic (Section 1)

This module formalizes the complex- and real-valued Wu--Zhai fractional sum theorem recalled in
Section 1 (lines 78--91) of Wei Zhang, *On fractional sums of the divisor functions*,
`arXiv:2207.00923v1`: for any fixed $\eta \in (0, 1)$ and arithmetic function $f$ with
$f(n) = O(n^\eta)$,
$$S_f(x) = C_f x + O\!\left(x^{(1 + \eta) / 2}\right).$$

## Main declarations

- `Papers.arxiv_2207_00923.isBigO_fractionalSum_sub_mul_wu_zhai`: complex-valued Wu--Zhai
  asymptotic formula.
- `Papers.arxiv_2207_00923.isBigO_fractionalSum_sub_mul_wu_zhai_real`: real-valued Wu--Zhai
  asymptotic formula.

## Source correspondence

`main.tex` (`arXiv:2207.00923v1`), Section 1 (lines 78--91).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00923

section WuZhai

private lemma sum_Icc_succ_eq_sum_range {M : Type*} [AddCommMonoid M] (K : ℕ) (g : ℕ → M) :
    ∑ d ∈ Finset.Icc 1 K, g d = ∑ j ∈ Finset.range K, g (j + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]

private lemma sum_Icc_rpow_neg_le {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {M₀ : ℕ} (hM₀ : 1 ≤ M₀) :
    ∑ n ∈ Finset.Icc 1 M₀, (n : ℝ) ^ (-η) ≤ (1 / (1 - η)) * (M₀ : ℝ) ^ (1 - η) := by
  have h1_step : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-η) ≤
        (1 / (1 - η)) * (((k + 1 : ℕ) : ℝ) ^ (1 - η) - (k : ℝ) ^ (1 - η)) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_lt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun u : ℝ ↦ u ^ (1 - η)) ((1 - η) * t ^ (-η)) t := fun t ht ↦ by
      have ht_pos : 0 < t := hk_pos.trans ht.1
      exact (Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl ht_pos.ne')).congr_deriv
        (by rw [show (1 - η) - 1 = -η by ring])
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (1 - η))
        (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun t ht ↦
      (Real.continuousAt_rpow_const t (1 - η)
        (Or.inl (hk_pos.trans_le ht.1).ne')).continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (1 - η))
      (fun t ↦ (1 - η) * t ^ (-η)) hk1_lt hcont hderiv
    have hsub1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hc_eq
    have hc_pos : 0 < c := hk_pos.trans hc_mem.1
    have hpow_le : ((k + 1 : ℕ) : ℝ) ^ (-η) ≤ c ^ (-η) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (by linarith)
    have h1η_pos : 0 < 1 - η := sub_pos.mpr hη1
    calc ((k + 1 : ℕ) : ℝ) ^ (-η) ≤ c ^ (-η) := hpow_le
      _ = (1 / (1 - η)) * ((1 - η) * c ^ (-η)) := by field_simp [h1η_pos.ne']
      _ = (1 / (1 - η)) * (((k + 1 : ℕ) : ℝ) ^ (1 - η) - (k : ℝ) ^ (1 - η)) := by rw [hc_eq]
  have hIcc_split : Finset.Icc 1 M₀ = insert 1 ((Finset.Icc 1 (M₀ - 1)).image (· + 1)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    exact ⟨fun ⟨hn1, hnM⟩ ↦ (eq_or_lt_of_le hn1).elim (fun h ↦ Or.inl h.symm)
      (fun _ ↦ Or.inr ⟨n - 1, ⟨by omega, by omega⟩, by omega⟩),
      fun h ↦ by rcases h with rfl | ⟨k, ⟨_, _⟩, rfl⟩ <;> omega⟩
  rw [hIcc_split, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  have htel : ∑ k ∈ Finset.Icc 1 (M₀ - 1), ((k + 1 : ℕ) : ℝ) ^ (-η) ≤
      (1 / (1 - η)) * ((M₀ : ℝ) ^ (1 - η) - 1) := by
    calc ∑ k ∈ Finset.Icc 1 (M₀ - 1), ((k + 1 : ℕ) : ℝ) ^ (-η)
        ≤ ∑ k ∈ Finset.Icc 1 (M₀ - 1),
            (1 / (1 - η)) * (((k + 1 : ℕ) : ℝ) ^ (1 - η) - (k : ℝ) ^ (1 - η)) :=
          Finset.sum_le_sum fun k hk ↦ h1_step k (Finset.mem_Icc.mp hk).1
      _ = (1 / (1 - η)) *
            ∑ k ∈ Finset.Icc 1 (M₀ - 1),
              (((k + 1 : ℕ) : ℝ) ^ (1 - η) - (k : ℝ) ^ (1 - η)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (1 / (1 - η)) * ((M₀ : ℝ) ^ (1 - η) - 1) := by
          congr 1
          rw [sum_Icc_succ_eq_sum_range]
          have hsub_eq := Finset.sum_range_sub (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (1 - η)) (M₀ - 1)
          have hM_sub : M₀ - 1 + 1 = M₀ := by omega
          simpa [hM_sub] using hsub_eq
  rw [Nat.cast_one, Real.one_rpow]
  have h1_le_inv : (1 : ℝ) ≤ 1 / (1 - η) :=
    (le_div_iff₀ (sub_pos.mpr hη1)).mpr (by linarith)
  linarith


/-- **Wu--Zhai Fractional Sum Theorem** (Section 1, lines 78–89, complex-valued form): for any
fixed $\eta \in (0, 1)$ and $f : \mathbb{N} \to \mathbb{C}$ satisfying
$f(n) = O(n^\eta)$ as $n \to \infty$,
$$S_f(x) - C_f x = O\!\left(x^{(1 + \eta) / 2}\right) \qquad (x \to \infty).$$ -/
theorem isBigO_fractionalSum_sub_mul_wu_zhai {f : ℕ → ℂ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hf : f =O[Filter.atTop] (fun n : ℕ ↦ (((n : ℝ) ^ η : ℝ) : ℂ))) :
    (fun x : ℝ ↦ fractionalSum f x - fractionalConst f * (x : ℂ)) =O[Filter.atTop]
      (fun x : ℝ ↦ ((x ^ ((1 + η) / 2) : ℝ) : ℂ)) := by
  obtain ⟨A₀, hA₀_pos, hA₀_ev⟩ := hf.exists_pos
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hA₀_ev
  obtain ⟨N₀, hN₀⟩ := hA₀_ev
  let B : ℝ := max A₀ (∑ m ∈ Finset.Icc 1 N₀, ‖f m‖)
  have hB_pos : 0 < B := lt_of_lt_of_le hA₀_pos (le_max_left _ _)
  have hf_bound : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ B * (n : ℝ) ^ η := fun n hn ↦ by
    rcases le_or_gt n N₀ with hn_le | hn_gt
    · have h1 : ‖f n‖ ≤ ∑ m ∈ Finset.Icc 1 N₀, ‖f m‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_Icc.mpr ⟨hn, hn_le⟩)
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ η := Real.one_le_rpow (by exact_mod_cast hn) hη0.le
      exact (h1.trans (le_max_right _ _)).trans (le_mul_of_one_le_right hB_pos.le h2)
    · have h1 := hN₀ n hn_gt.le
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hsum_const := summable_div_mul_succ_of_le_rpow hη1 hf_bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * B + 10 * B / (1 - η), Filter.eventually_atTop.mpr ⟨16, fun x hx ↦ ?_⟩⟩
  have hx_pos : 0 < x := by linarith
  set N : ℝ := Real.sqrt x
  have hN_sq : N ^ 2 = x := Real.sq_sqrt hx_pos.le
  have hN_ge4 : 4 ≤ N := by
    have h4 : (4 : ℝ) = Real.sqrt ((4 : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    rw [h4]
    exact Real.sqrt_le_sqrt (by linarith)
  have hN_le_x : N ≤ x := by nlinarith
  set M₀ : ℕ := ⌊N⌋₊
  set D₀ : ℕ := ⌊x / ((M₀ + 1 : ℕ) : ℝ)⌋₊
  have hM0_ge4 : 4 ≤ M₀ := Nat.le_floor hN_ge4
  have hM0_le_x : M₀ ≤ ⌊x⌋₊ := Nat.floor_mono hN_le_x
  have hM0_R_le : (M₀ : ℝ) ≤ N := Nat.floor_le (by positivity)
  have hM01_le_2N : ((M₀ + 1 : ℕ) : ℝ) ≤ 2 * N := by push_cast; linarith
  have hx_div_ge : N / 2 ≤ x / ((M₀ + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [hN_sq]
  have hD0_ge2 : 2 ≤ D₀ := Nat.le_floor (by linarith)
  have hD0_ge_third : N / 3 ≤ (D₀ : ℝ) := by
    have h1 : N / 2 < (D₀ : ℝ) + 1 := hx_div_ge.trans_lt (Nat.lt_floor_add_one _)
    have h2 : (2 : ℝ) ≤ D₀ := by exact_mod_cast hD0_ge2
    linarith
  have hD0_le_N : (D₀ : ℝ) ≤ N := by
    have hN_lt_M01 : N < ((M₀ + 1 : ℕ) : ℝ) := by simpa [M₀] using Nat.lt_floor_add_one N
    exact (Nat.floor_le (by positivity)).trans
      ((div_le_iff₀ (by positivity)).mpr (by nlinarith [hN_sq]))
  have hrpow_eq : N * N ^ η = x ^ ((1 + η) / 2) := by
    rw [show N = x ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow x,
      ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
    congr 1; ring
  have hlow : ‖fractionalSumLower f x N‖ ≤ (2 * B / (1 - η)) * x ^ ((1 + η) / 2) := by
    rw [fractionalSumLower_def]
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : ∀ n ∈ Finset.Icc 1 M₀,
        ‖f ⌊x / (n : ℝ)⌋₊‖ ≤ B * x ^ η * (n : ℝ) ^ (-η) := fun n hn ↦ by
      rw [Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1
      have hfl_pos : 1 ≤ ⌊x / (n : ℝ)⌋₊ :=
        Nat.floor_pos.mpr ((one_le_div hn_pos).mpr
          (((by exact_mod_cast hn.2 : (n : ℝ) ≤ M₀).trans hM0_R_le).trans hN_le_x))
      calc ‖f ⌊x / (n : ℝ)⌋₊‖ ≤ B * (⌊x / (n : ℝ)⌋₊ : ℝ) ^ η := hf_bound _ hfl_pos
        _ ≤ B * (x / (n : ℝ)) ^ η :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (Nat.floor_le (by positivity)) hη0.le) hB_pos.le
        _ = B * x ^ η * (n : ℝ) ^ (-η) := by
            rw [Real.div_rpow hx_pos.le hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
            ring
    calc ∑ n ∈ Finset.Icc 1 M₀, ‖f ⌊x / (n : ℝ)⌋₊‖
        ≤ ∑ n ∈ Finset.Icc 1 M₀, B * x ^ η * (n : ℝ) ^ (-η) := Finset.sum_le_sum hterm_le
      _ = B * x ^ η * ∑ n ∈ Finset.Icc 1 M₀, (n : ℝ) ^ (-η) := (Finset.mul_sum _ _ _).symm
      _ ≤ B * x ^ η * ((1 / (1 - η)) * (M₀ : ℝ) ^ (1 - η)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le hη0.le hη1 (by omega)) (by positivity)
      _ ≤ B * x ^ η * ((1 / (1 - η)) * N ^ (1 - η)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hM0_R_le (by linarith)) (by positivity))
            (by positivity)
      _ ≤ (2 * B / (1 - η)) * x ^ ((1 + η) / 2) := by
          have hx_rpow : x ^ η * N ^ (1 - η) = x ^ ((1 + η) / 2) := by
            rw [show N = x ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow x,
              ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
            congr 1; ring
          have h1η_pos : 0 < 1 - η := sub_pos.mpr hη1
          have hcoeff : B * (1 / (1 - η)) ≤ 2 * B / (1 - η) := by
            rw [show B * (1 / (1 - η)) = B / (1 - η) by ring]
            exact div_le_div_of_nonneg_right (by linarith) h1η_pos.le
          calc B * x ^ η * ((1 / (1 - η)) * N ^ (1 - η))
              = (B * (1 / (1 - η))) * (x ^ η * N ^ (1 - η)) := by ring
            _ = (B * (1 / (1 - η))) * x ^ ((1 + η) / 2) := by rw [hx_rpow]
            _ ≤ (2 * B / (1 - η)) * x ^ ((1 + η) / 2) :=
                mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hup_eq := sum_Ioc_natFloor_div_eq_sum_fibers f hx_pos.le hM0_le_x
  have hD0_cond : 1 ≤ D₀ := by omega
  simp only [D₀, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hD0_cond))] at hup_eq
  have hconst_split : fractionalConst f * (x : ℂ) =
      (∑ d ∈ Finset.Icc 1 (D₀ - 1),
          f d * ((x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) +
        (∑' m : ℕ, f (D₀ + m) / (((D₀ + m : ℕ) : ℂ) * ((D₀ + m + 1 : ℕ) : ℂ))) * (x : ℂ) := by
    rw [fractionalConst_def, ← hsum_const.sum_add_tsum_nat_add (D₀ - 1), add_mul, Finset.sum_mul]
    congr 1
    · rw [sum_Icc_succ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have hj2 : ((j + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show j + 1 + 1 = j + 2 by omega]
      push_cast; field_simp [hj1, hj2]
    · congr 1; refine tsum_congr fun m ↦ ?_
      rw [show m + (D₀ - 1) + 1 = D₀ + m by omega, show m + (D₀ - 1) + 2 = D₀ + m + 1 by omega]
  have hmain_diff :
      ‖(∑ d ∈ Finset.Icc 1 (D₀ - 1),
          f d * ((⌊x / (d : ℝ)⌋₊ - ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℂ)) -
        ∑ d ∈ Finset.Icc 1 (D₀ - 1),
          f d * ((x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ)‖ ≤
        B * x ^ ((1 + η) / 2) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ d ∈ Finset.Icc 1 (D₀ - 1),
        ‖f d * ((⌊x / (d : ℝ)⌋₊ - ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℂ) -
          f d * ((x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ)‖ ≤ B * N ^ η := fun d hd ↦ by
      rw [Finset.mem_Icc] at hd
      have hle_fl : ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ ≤ ⌊x / (d : ℝ)⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_left hx_pos.le (Nat.cast_pos.mpr hd.1)
          (by exact_mod_cast Nat.le_succ d))
      rw [← mul_sub,
        show ((⌊x / (d : ℝ)⌋₊ - ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℂ) =
          (((⌊x / (d : ℝ)⌋₊ : ℝ) - (⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ : ℝ) : ℝ) : ℂ) by
          rw [← Nat.cast_sub hle_fl]; push_cast; rfl,
        natFloor_div_sub_natFloor_div_succ_eq hx_pos.le hd.1, ← Complex.ofReal_sub,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsaw_le :
          |(x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) - CircleMethod.sawtooth (x / (d : ℝ)) +
            CircleMethod.sawtooth (x / ((d + 1 : ℕ) : ℝ))) -
            x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))| ≤ 1 := by
        rw [show (x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) - CircleMethod.sawtooth (x / (d : ℝ)) +
            CircleMethod.sawtooth (x / ((d + 1 : ℕ) : ℝ))) - x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) =
            CircleMethod.sawtooth (x / ((d + 1 : ℕ) : ℝ)) -
              CircleMethod.sawtooth (x / (d : ℝ)) by ring]
        exact (abs_sub _ _).trans (by
          linarith [CircleMethod.abs_sawtooth_le_half (x / ((d + 1 : ℕ) : ℝ)),
            CircleMethod.abs_sawtooth_le_half (x / (d : ℝ))])
      have hd_le_N : (d : ℝ) ≤ N :=
        (by exact_mod_cast (by omega : d ≤ D₀) : (d : ℝ) ≤ D₀).trans hD0_le_N
      have hfd_le : ‖f d‖ ≤ B * N ^ η :=
        (hf_bound d hd.1).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd_le_N hη0.le) hB_pos.le)
      exact (mul_le_mul hfd_le hsaw_le (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    calc ∑ d ∈ Finset.Icc 1 (D₀ - 1),
            ‖f d * ((⌊x / (d : ℝ)⌋₊ - ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℂ) -
              f d * ((x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ)‖
        ≤ ∑ _d ∈ Finset.Icc 1 (D₀ - 1), B * N ^ η := Finset.sum_le_sum hterm
      _ = ((D₀ - 1 : ℕ) : ℝ) * (B * N ^ η) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ N * (B * N ^ η) :=
          mul_le_mul_of_nonneg_right
            ((by exact_mod_cast Nat.sub_le D₀ 1 : ((D₀ - 1 : ℕ) : ℝ) ≤ D₀).trans hD0_le_N)
            (by positivity)
      _ = B * x ^ ((1 + η) / 2) := by rw [← hrpow_eq]; ring
  have hbdy :
      ‖f D₀ * ((⌊x / (D₀ : ℝ)⌋₊ - M₀ : ℕ) : ℂ)‖ ≤ 3 * B * x ^ ((1 + η) / 2) := by
    have hx_div_D0 : x / (D₀ : ℝ) ≤ 3 * N :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [hN_sq, hD0_ge_third])
    have hsub_le : ((⌊x / (D₀ : ℝ)⌋₊ - M₀ : ℕ) : ℝ) ≤ 3 * N :=
      (by exact_mod_cast Nat.sub_le ⌊x / (D₀ : ℝ)⌋₊ M₀ :
        ((⌊x / (D₀ : ℝ)⌋₊ - M₀ : ℕ) : ℝ) ≤ ⌊x / (D₀ : ℝ)⌋₊).trans
        ((Nat.floor_le (by positivity)).trans hx_div_D0)
    have hfD0 : ‖f D₀‖ ≤ B * N ^ η :=
      (hf_bound D₀ hD0_cond).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hD0_le_N hη0.le) hB_pos.le)
    rw [norm_mul, Complex.norm_natCast]
    calc ‖f D₀‖ * ((⌊x / (D₀ : ℝ)⌋₊ - M₀ : ℕ) : ℝ)
        ≤ (B * N ^ η) * (3 * N) := mul_le_mul hfD0 hsub_le (Nat.cast_nonneg _) (by positivity)
      _ = 3 * B * x ^ ((1 + η) / 2) := by rw [← hrpow_eq]; ring
  have htail :
      ‖(∑' m : ℕ, f (D₀ + m) / (((D₀ + m : ℕ) : ℂ) * ((D₀ + m + 1 : ℕ) : ℂ))) * (x : ℂ)‖ ≤
        (8 * B / (1 - η)) * x ^ ((1 + η) / 2) := by
    have hsum_tail_norm : Summable (fun m : ℕ ↦
        ‖f (D₀ + m) / (((D₀ + m : ℕ) : ℂ) * ((D₀ + m + 1 : ℕ) : ℂ))‖) := by
      refine ((summable_nat_add_iff (D₀ - 1)).mpr hsum_const.norm).congr fun m ↦ ?_
      rw [show m + (D₀ - 1) + 1 = D₀ + m by omega, show m + (D₀ - 1) + 2 = D₀ + m + 1 by omega]
    have ht1 := (norm_tsum_le_tsum_norm hsum_tail_norm).trans
      (norm_tsum_Ici_div_mul_succ_le hB_pos.le hη0.le hη1 hf_bound hD0_cond)
    have hD0_rpow : (D₀ : ℝ) ^ (η - 1) ≤ 3 * N ^ (η - 1) := by
      have hpow1 := Real.rpow_le_rpow_of_nonpos (by positivity) hD0_ge_third
        (by linarith : η - 1 ≤ 0)
      rw [Real.div_rpow (by positivity) (by positivity)] at hpow1
      have h3_le : (1 : ℝ) / (3 : ℝ) ^ (η - 1) ≤ 3 := by
        rw [div_eq_mul_inv, one_mul, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 3),
          show -(η - 1) = 1 - η by ring]
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq
          (Real.rpow_one 3)
      calc (D₀ : ℝ) ^ (η - 1) ≤ N ^ (η - 1) * ((1 : ℝ) / (3 : ℝ) ^ (η - 1)) := by
            simpa [div_eq_mul_inv] using hpow1
        _ ≤ N ^ (η - 1) * 3 := mul_le_mul_of_nonneg_left h3_le (by positivity)
        _ = 3 * N ^ (η - 1) := by ring
    have hx_rpow2 : N ^ (η - 1) * x = x ^ ((1 + η) / 2) := by
      have hN_pos : 0 < N := by positivity
      calc N ^ (η - 1) * x = N ^ (η - 1) * N ^ (2 : ℝ) := by norm_num [hN_sq]
        _ = N ^ ((η - 1) + 2) := (Real.rpow_add hN_pos (η - 1) 2).symm
        _ = N ^ (1 + η) := by rw [show (η - 1) + 2 = 1 + η by ring]
        _ = (x ^ ((1 : ℝ) / 2)) ^ (1 + η) := by
            rw [show N = x ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow x]
        _ = x ^ (((1 : ℝ) / 2) * (1 + η)) := (Real.rpow_mul hx_pos.le _ _).symm
        _ = x ^ ((1 + η) / 2) := by rw [show ((1 : ℝ) / 2) * (1 + η) = (1 + η) / 2 by ring]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
    have h1η_pos : 0 < 1 - η := sub_pos.mpr hη1
    calc ‖∑' m : ℕ, f (D₀ + m) / (((D₀ + m : ℕ) : ℂ) * ((D₀ + m + 1 : ℕ) : ℂ))‖ * x
        ≤ ((2 * B / (1 - η)) * (D₀ : ℝ) ^ (η - 1)) * x :=
          mul_le_mul_of_nonneg_right ht1 hx_pos.le
      _ ≤ ((2 * B / (1 - η)) * (3 * N ^ (η - 1))) * x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hD0_rpow (div_nonneg (by positivity) h1η_pos.le)) hx_pos.le
      _ = (6 * B / (1 - η)) * (N ^ (η - 1) * x) := by ring
      _ = (6 * B / (1 - η)) * x ^ ((1 + η) / 2) := by rw [hx_rpow2]
      _ ≤ (8 * B / (1 - η)) * x ^ ((1 + η) / 2) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith) h1η_pos.le) (by positivity)
  have htotal_eq : fractionalSum f x - fractionalConst f * (x : ℂ) =
      fractionalSumLower f x N +
        (((∑ d ∈ Finset.Icc 1 (D₀ - 1),
            f d * ((⌊x / (d : ℝ)⌋₊ - ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℂ)) -
          ∑ d ∈ Finset.Icc 1 (D₀ - 1),
            f d * ((x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) +
          f D₀ * ((⌊x / (D₀ : ℝ)⌋₊ - M₀ : ℕ) : ℂ) -
          (∑' m : ℕ, f (D₀ + m) / (((D₀ + m : ℕ) : ℂ) * ((D₀ + m + 1 : ℕ) : ℂ))) * (x : ℂ)) := by
    rw [fractionalSum_eq_lower_add_upper f hN_le_x, fractionalSumUpper_def,
      hup_eq, hconst_split]
    ring
  rw [htotal_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htri1 := norm_add_le (fractionalSumLower f x N)
    (((∑ d ∈ Finset.Icc 1 (D₀ - 1),
        f d * ((⌊x / (d : ℝ)⌋₊ - ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℂ)) -
      ∑ d ∈ Finset.Icc 1 (D₀ - 1),
        f d * ((x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) +
      f D₀ * ((⌊x / (D₀ : ℝ)⌋₊ - M₀ : ℕ) : ℂ) -
      (∑' m : ℕ, f (D₀ + m) / (((D₀ + m : ℕ) : ℂ) * ((D₀ + m + 1 : ℕ) : ℂ))) * (x : ℂ))
  have htri2 := norm_sub_le
    (((∑ d ∈ Finset.Icc 1 (D₀ - 1),
        f d * ((⌊x / (d : ℝ)⌋₊ - ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℂ)) -
      ∑ d ∈ Finset.Icc 1 (D₀ - 1),
        f d * ((x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) +
      f D₀ * ((⌊x / (D₀ : ℝ)⌋₊ - M₀ : ℕ) : ℂ))
    ((∑' m : ℕ, f (D₀ + m) / (((D₀ + m : ℕ) : ℂ) * ((D₀ + m + 1 : ℕ) : ℂ))) * (x : ℂ))
  have htri3 := norm_add_le
    ((∑ d ∈ Finset.Icc 1 (D₀ - 1),
        f d * ((⌊x / (d : ℝ)⌋₊ - ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℂ)) -
      ∑ d ∈ Finset.Icc 1 (D₀ - 1),
        f d * ((x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ))
    (f D₀ * ((⌊x / (D₀ : ℝ)⌋₊ - M₀ : ℕ) : ℂ))
  linarith [show (2 * B / (1 - η)) * x ^ ((1 + η) / 2) + B * x ^ ((1 + η) / 2) +
      3 * B * x ^ ((1 + η) / 2) + (8 * B / (1 - η)) * x ^ ((1 + η) / 2) =
      (4 * B + 10 * B / (1 - η)) * x ^ ((1 + η) / 2) by ring]

/-- Real-valued **Wu--Zhai Fractional Sum Theorem** (Section 1, lines 78–89): for any fixed
$\eta \in (0, 1)$ and $f : \mathbb{N} \to \mathbb{R}$ satisfying $f(n) = O(n^\eta)$ as
$n \to \infty$,
$$S_f(x) - C_f x = O\!\left(x^{(1 + \eta) / 2}\right) \qquad (x \to \infty).$$ -/
theorem isBigO_fractionalSum_sub_mul_wu_zhai_real {f : ℕ → ℝ} {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) (hf : f =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ η)) :
    (fun x : ℝ ↦ fractionalSum f x - fractionalConst f * x) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((1 + η) / 2)) := by
  have hfC : (fun n : ℕ ↦ (f n : ℂ)) =O[Filter.atTop] (fun n : ℕ ↦ (((n : ℝ) ^ η : ℝ) : ℂ)) := by
    rw [Asymptotics.isBigO_iff] at hf ⊢
    obtain ⟨C, hC⟩ := hf
    exact ⟨C, hC.mono fun n hn ↦ by simpa [Complex.norm_real] using hn⟩
  have hC := isBigO_fractionalSum_sub_mul_wu_zhai hη0 hη1 hfC
  have hconst_coe : ((fractionalConst f : ℝ) : ℂ) = fractionalConst (fun n : ℕ ↦ (f n : ℂ)) := by
    rw [fractionalConst_def, fractionalConst_def, Complex.ofReal_tsum]
    exact tsum_congr fun _ ↦ by push_cast; rfl
  rw [Asymptotics.isBigO_iff] at hC ⊢
  obtain ⟨C, hC⟩ := hC
  refine ⟨C, hC.mono fun x hx ↦ ?_⟩
  have hmap : ((fractionalSum f x - fractionalConst f * x : ℝ) : ℂ) =
      fractionalSum (fun n : ℕ ↦ (f n : ℂ)) x -
        fractionalConst (fun n : ℕ ↦ (f n : ℂ)) * (x : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, hconst_coe]
    congr 1
    exact map_fractionalSum Complex.ofRealHom f x
  have hnorm_lhs : ‖fractionalSum f x - fractionalConst f * x‖ =
      ‖fractionalSum (fun n : ℕ ↦ (f n : ℂ)) x -
        fractionalConst (fun n : ℕ ↦ (f n : ℂ)) * (x : ℂ)‖ := by
    rw [← hmap, Complex.norm_real]
  rw [hnorm_lhs]
  simpa [Complex.norm_real] using hx


end WuZhai

end Papers.arxiv_2207_00923
