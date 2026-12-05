module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Papers.arxiv_2202_07961.LandauPageRegion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Papers.arxiv_2202_07961.GallagherLargeSieve
import Papers.arxiv_2202_07961.LinnikDensityDetect

/-!
# Gallagher's Log-Free Zero-Density Estimate (`arXiv:2202.07961`)

This module proves Gallagher's log-free zero-density theorem for Dirichlet `L`-functions at fixed
modulus `N` up to height `T ≥ 2` (`exists_logfree_zero_density`):

`∑_{χ mod N} ∑_{ρ ∈ zeroFinset T, σ ≤ Re ρ} m_ρ ≤ C_ZD * (N * T) ^ (A_ZD * (1 - σ))`

for effective absolute constants `C_ZD, A_ZD > 0`.

## Main results

- `exists_logfree_zero_density`: effective log-free zero-density estimate across all Dirichlet
  characters modulo `N`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex MeasureTheory Filter Topology Real ArithmeticFunction
open scoped BigOperators Interval

namespace Papers.arxiv_2202_07961

/-! ### 3. Disjoint-interval integration and Dirichlet-polynomial derivative helpers -/

/-- Sum of integrals of a nonnegative measurable function over pairwise disjoint subintervals
`[t_j - δ/2, t_j + δ/2] ⊆ [-R, R]` is bounded by the weighted global Gaussian integral. -/
private lemma sum_intervalIntegral_le_gaussian {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hδR : δ ≤ R) {g : ℝ → ℝ} (hg_nn : ∀ u, 0 ≤ g u) (hg_cont : Continuous g)
    (hg_int : Integrable (fun u : ℝ => Real.exp (-u ^ 2 / (4 * (2 * R) ^ 2)) * g u))
    {J : Finset ℕ} (t : ℕ → ℝ) (ht_bd : ∀ j ∈ J, |t j| ≤ R)
    (hsep : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → δ ≤ |t j₁ - t j₂|) :
    ∑ j ∈ J, ∫ u in (t j - δ / 2)..(t j + δ / 2), g u ≤
      2 * ∫ u : ℝ, Real.exp (-u ^ 2 / (4 * (2 * R) ^ 2)) * g u := by
  classical
  have hexp_ge : ∀ u ∈ Set.Icc (-(2 * R)) (2 * R),
      (1 / 2 : ℝ) ≤ Real.exp (-u ^ 2 / (4 * (2 * R) ^ 2)) := by
    intro u hu
    have hu_sq : u ^ 2 ≤ (2 * R) ^ 2 := by
      have h1 : |u| ≤ 2 * R := abs_le.mpr hu
      have h2 := pow_le_pow_left₀ (abs_nonneg u) h1 2
      rwa [sq_abs] at h2
    have hdiv : -(1 / 4 : ℝ) ≤ -u ^ 2 / (4 * (2 * R) ^ 2) := by
      rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      rw [Real.exp_neg, ← one_div, one_div_le_one_div (by norm_num) (Real.exp_pos _)]
      have h1 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      by_contra hgt; push Not at hgt
      have : (2 : ℝ) ^ 4 < Real.exp (1 / 4 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
    exact hhalf.trans (Real.exp_le_exp.mpr hdiv)
  -- Convert each interval integral to a `Set.Ioo` set integral, which are strictly disjoint!
  have hsub_R : ∀ j ∈ J, Set.Ioo (t j - δ / 2) (t j + δ / 2) ⊆ Set.Icc (-(2 * R)) (2 * R) := by
    intro j hj u hu
    have ht := abs_le.mp (ht_bd j hj)
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hdisj : Set.PairwiseDisjoint (J : Set ℕ) fun j => Set.Ioo (t j - δ / 2) (t j + δ / 2) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu₁ hu₂
    have h1 := hsep j₁ hj₁ j₂ hj₂ hne
    rcases le_abs.mp h1 with hpos | hneg
    · linarith [hu₁.1, hu₂.2]
    · linarith [hu₁.2, hu₂.1]
  have hconv : ∀ j ∈ J,
      ∫ u in (t j - δ / 2)..(t j + δ / 2), g u =
        ∫ u in Set.Ioo (t j - δ / 2) (t j + δ / 2), g u := by
    intro j _
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have hint_j : ∀ j ∈ J, IntegrableOn g (Set.Ioo (t j - δ / 2) (t j + δ / 2)) := by
    intro j _
    exact (hg_cont.integrableOn_Icc (a := t j - δ / 2) (b := t j + δ / 2)).mono_set
      Set.Ioo_subset_Icc_self
  have hsum_eq : ∑ j ∈ J, ∫ u in Set.Ioo (t j - δ / 2) (t j + δ / 2), g u =
      ∫ u in ⋃ j ∈ J, Set.Ioo (t j - δ / 2) (t j + δ / 2), g u :=
    (integral_biUnion_finset J (fun _ _ => measurableSet_Ioo) hdisj hint_j).symm
  have hunion_sub : (⋃ j ∈ J, Set.Ioo (t j - δ / 2) (t j + δ / 2)) ⊆ Set.Icc (-(2 * R)) (2 * R) :=
    Set.iUnion₂_subset hsub_R
  have hint_Icc : IntegrableOn g (Set.Icc (-(2 * R)) (2 * R)) := hg_cont.integrableOn_Icc
  calc ∑ j ∈ J, ∫ u in (t j - δ / 2)..(t j + δ / 2), g u
      = ∑ j ∈ J, ∫ u in Set.Ioo (t j - δ / 2) (t j + δ / 2), g u := Finset.sum_congr rfl hconv
    _ = ∫ u in ⋃ j ∈ J, Set.Ioo (t j - δ / 2) (t j + δ / 2), g u := hsum_eq
    _ ≤ ∫ u in Set.Icc (-(2 * R)) (2 * R), g u :=
        setIntegral_mono_set hint_Icc (Eventually.of_forall hg_nn) (Eventually.of_forall hunion_sub)
    _ ≤ ∫ u in Set.Icc (-(2 * R)) (2 * R),
          2 * (Real.exp (-u ^ 2 / (4 * (2 * R) ^ 2)) * g u) := by
        refine setIntegral_mono_on hint_Icc (hg_int.integrableOn.const_mul 2) measurableSet_Icc
          fun u hu => ?_
        have h1 := hexp_ge u hu
        have h2 := hg_nn u
        nlinarith
    _ = 2 * ∫ u in Set.Icc (-(2 * R)) (2 * R), Real.exp (-u ^ 2 / (4 * (2 * R) ^ 2)) * g u :=
        integral_const_mul 2 _
    _ ≤ 2 * ∫ u : ℝ, Real.exp (-u ^ 2 / (4 * (2 * R) ^ 2)) * g u :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hg_int (Eventually.of_forall fun u =>
            mul_nonneg (Real.exp_pos _).le (hg_nn u))) (by norm_num)

/-- Derivative of a finite prime Dirichlet polynomial `t ↦ ∑_{p ∈ S} c p * χ p * p ^ (-i t)`. -/
private lemma hasDerivAt_primeDirPoly {N : ℕ} (χ : DirichletCharacter ℂ N)
    (S : Finset ℕ) (hS_pos : ∀ p ∈ S, 0 < p) (c : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ∑ p ∈ S, c p * χ p * (p : ℂ) ^ (-(u : ℂ) * I))
      (∑ p ∈ S, (-(Real.log (p : ℝ) : ℂ) * I * c p) * χ p * (p : ℂ) ^ (-(t : ℂ) * I)) t := by
  have hterm : ∀ p ∈ S,
      HasDerivAt (fun u : ℝ => c p * χ p * (p : ℂ) ^ (-(u : ℂ) * I))
        ((-(Real.log (p : ℝ) : ℂ) * I * c p) * χ p * (p : ℂ) ^ (-(t : ℂ) * I)) t := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hS_pos p hp)
    have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
    have hfun : (fun u : ℝ => c p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)) =
        fun u : ℝ => c p * χ p * Complex.exp ((-(Real.log (p : ℝ) : ℂ) * I) * (u : ℂ)) := by
      funext u
      rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hp_pos.le]
      congr 2; ring
    rw [hfun]
    have h1 : HasDerivAt (fun u : ℝ => (-(Real.log (p : ℝ) : ℂ) * I) * (u : ℂ))
        (-(Real.log (p : ℝ) : ℂ) * I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(Real.log (p : ℝ) : ℂ) * I)
    have h2 := (h1.cexp).const_mul (c p * χ p)
    convert h2 using 1
    rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hp_pos.le,
      show ((Real.log (p : ℝ) : ℂ) * (-(t : ℂ) * I)) =
        -(Real.log (p : ℝ) : ℂ) * I * (t : ℂ) by ring]
    ring
  have hsum := HasDerivAt.fun_sum hterm
  simpa using hsum

/-- Continuity and Gaussian-weighted integrability of `‖∑_{p ∈ S} c p * χ p * p ^ (-i u)‖ ^ 2`. -/
private lemma continuous_and_integrable_primeDirPoly {N : ℕ} (χ : DirichletCharacter ℂ N)
    (S : Finset ℕ) (hS_pos : ∀ p ∈ S, 0 < p) (c : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    Continuous (fun u : ℝ => ‖∑ p ∈ S, c p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) ∧
    Integrable (fun u : ℝ => Real.exp (-u ^ 2 / (4 * T ^ 2)) *
      ‖∑ p ∈ S, c p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) := by
  have hcont_f : Continuous (fun u : ℝ => ∑ p ∈ S, c p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_primeDirPoly χ S hS_pos c t).continuousAt
  have hcont_sq : Continuous (fun u : ℝ => ‖∑ p ∈ S, c p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) :=
    (hcont_f.norm).pow 2
  refine ⟨hcont_sq, ?_⟩
  set B : ℝ := (∑ p ∈ S, ‖c p‖) ^ 2
  have hdom : Integrable (fun u : ℝ => B * Real.exp (-(1 / (4 * T ^ 2)) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * T ^ 2))).const_mul B
  refine hdom.mono' ((Continuous.mul (by fun_prop) hcont_sq).aestronglyMeasurable)
    (Eventually.of_forall fun u => ?_)
  have hnorm_le : ‖∑ p ∈ S, c p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ≤ ∑ p ∈ S, ‖c p‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hS_pos p hp)
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (hS_pos p hp)]
    have hre : (-(u : ℂ) * I).re = 0 := by simp
    rw [hre, Real.rpow_zero, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ p)
  have hsq_le : ‖∑ p ∈ S, c p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 ≤ B :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
    show -u ^ 2 / (4 * T ^ 2) = -(1 / (4 * T ^ 2)) * u ^ 2 by ring, mul_comm B]
  exact mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos _).le

/-! ### 4. Factored helpers for Gallagher's log-free zero-density estimate -/

/-- Helper: bound the multiplicity of zeros of a Dirichlet `L`-function inside a single `η`-bin. -/
private lemma linnik_bin_mult_le {N : ℕ} [NeZero N] {C_N c₀ T σ η lam ℒ : ℝ}
    [DecidableLE ℝ] [DecidableLT ℝ]
    (hCN_pos : 0 < C_N) (hc₀_pos : 0 < c₀) (hT : 2 ≤ T) (hη_pos : 0 < η) (hη_le50 : η ≤ 1 / 50)
    (hη_eq : η = 10 * (1 - σ)) (hℒ_eq : ℒ = Real.log (N : ℝ) + Real.log T)
    (hlam_ge : c₀ ≤ lam) (hηℒ : η * ℒ = 10 * lam)
    (hCN : ∀ (L : StandardLData) (t r : ℝ), 0 < r → r ≤ 1 / 2 →
      ∑ ρ ∈ (L.zeroFinset (|t| + 1)).filter (fun ρ => ‖ρ - (1 + (t : ℂ) * I)‖ ≤ r),
        (L.zeroOrder ρ : ℝ) ≤
        C_N * (r * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)) +
          (L.data.degree : ℝ)))
    (χ : DirichletCharacter ℂ N) [Decidable (χ = 1)] (j : ℕ) :
    let Zmain : Finset ℂ :=
      (((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => σ ≤ ρ.re)).filter
        (fun ρ => ¬ (χ = 1 ∧ |ρ.im| ≤ 10 * η))
    let Zbin : Finset ℂ :=
      Zmain.filter (fun ρ => -T + (j : ℝ) * η ≤ ρ.im ∧ ρ.im < -T + ((j + 1 : ℕ) : ℝ) * η)
    ∑ ρ ∈ Zbin, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) ≤
      if Zbin.Nonempty then (C_N * (60 + 1 / c₀)) * lam else 0 := by
  intro Zmain Zbin
  classical
  have hN1 : 1 ≤ N := NeZero.one_le
  by_cases hne : Zbin.Nonempty
  · simp only [hne, ↓reduceIte]
    obtain ⟨ρ₀, hρ₀⟩ := hne
    set L := dirichletPrimLData χ
    set t₀ : ℝ := ρ₀.im
    have ht₀_bd : |t₀| ≤ T :=
      (L.mem_zeroFinset_iff T ρ₀).mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hρ₀).1).1).1 |>.2
    have hsub : Zbin ⊆ (L.zeroFinset (|t₀| + 1)).filter
        (fun ρ => ‖ρ - (1 + (t₀ : ℂ) * I)‖ ≤ 2 * η) := by
      intro ρ hρ
      obtain ⟨hρm, hlo, hhi⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hρa, _⟩ := Finset.mem_filter.mp hρm
      obtain ⟨hρZ, hρre⟩ := Finset.mem_filter.mp hρa
      obtain ⟨hρ0, _⟩ := (L.mem_zeroFinset_iff T ρ).mp hρZ
      have hstrip := L.re_mem_Ioo_of_zero hρ0
      have hρ₀_bin := (Finset.mem_filter.mp hρ₀).2
      have him_diff : |ρ.im - t₀| ≤ η := by
        push_cast at hhi hρ₀_bin
        rw [abs_le]; constructor <;> linarith only [hlo, hhi, hρ₀_bin.1, hρ₀_bin.2]
      have hre_diff : |ρ.re - 1| ≤ η / 10 := by
        rw [abs_of_neg (by linarith [hstrip.2])]; linarith [hη_eq]
      have hnorm_le : ‖ρ - (1 + (t₀ : ℂ) * I)‖ ≤ 2 * η := by
        have h1 : ‖ρ - (1 + (t₀ : ℂ) * I)‖ ≤ |(ρ - (1 + (t₀ : ℂ) * I)).re| +
            |(ρ - (1 + (t₀ : ℂ) * I)).im| := Complex.norm_le_abs_re_add_abs_im _
        have hre_eq : (ρ - (1 + (t₀ : ℂ) * I)).re = ρ.re - 1 := by simp
        have him_eq : (ρ - (1 + (t₀ : ℂ) * I)).im = ρ.im - t₀ := by simp
        rw [hre_eq, him_eq] at h1; linarith
      refine Finset.mem_filter.mpr ⟨(L.mem_zeroFinset_iff (|t₀| + 1) ρ).mpr ⟨hρ0, ?_⟩, hnorm_le⟩
      have := abs_sub_abs_le_abs_sub ρ.im t₀
      linarith
    have hcnt := hCN L t₀ (2 * η) (by positivity) (by linarith)
    have hdeg1 : (L.data.degree : ℝ) = 1 := by simp [L, dirichletPrimLData_degree]
    rw [hdeg1, one_mul] at hcnt
    have hlogcond : Real.log (L.data.conductor : ℕ) ≤ Real.log (N : ℝ) := by
      rw [dirichletPrimLData_conductor]
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
        (Nat.cast_le.mpr (Nat.le_of_dvd hN1 χ.conductor_dvd_level))
    have hlogt₀ : Real.log (|t₀| + 2) ≤ 2 * ℒ := by
      have h1 : |t₀| + 2 ≤ 2 * T := by linarith
      have h2 : Real.log (|t₀| + 2) ≤ Real.log 2 + Real.log T := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by positivity) h1
      have h3 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
      linarith [hℒ_eq]
    have h1_le : (1 : ℝ) ≤ (1 / c₀) * lam := by
      rw [one_div_mul_eq_div, one_le_div hc₀_pos]; exact hlam_ge
    have hle_bin : 2 * η * (Real.log (L.data.conductor : ℕ) + Real.log (|t₀| + 2)) + 1 ≤
        (60 + 1 / c₀) * lam := by
      have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      have hsum_log : Real.log (L.data.conductor : ℕ) + Real.log (|t₀| + 2) ≤ 3 * ℒ := by
        linarith only [hlogcond, hlogt₀, hℒ_eq, hlogT_nn]
      have hmul := mul_le_mul_of_nonneg_left hsum_log (by positivity : 0 ≤ 2 * η)
      have h60 : 2 * η * (3 * ℒ) = 60 * lam := by linear_combination 6 * hηℒ
      linarith only [hmul, h60, h1_le]
    have hstep := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _).trans
      hcnt
    have hstep2 := mul_le_mul_of_nonneg_left hle_bin hCN_pos.le
    linarith only [hstep, hstep2]
  · have hemp : Zbin = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hemp]

/-- Helper: `L²` coefficient bound for `densityPrimeCoeff` and its `t`-derivative over `S`. -/
private lemma linnik_coeff_sum_le {c₀ η lam B_M' C_mert X₂ : ℝ} {A_mul M K k : ℕ} {S : Finset ℕ}
    (hc₀_pos : 0 < c₀) (hη_pos : 0 < η) (hlam_ge : c₀ ≤ lam) (hA2000 : 2000 ≤ A_mul)
    (hBM'_ge : 1 / c₀ ≤ B_M') (hM_le_lam : (M : ℝ) ≤ B_M' * lam) (hK_eq : K = A_mul * M)
    (hX₂_eq : X₂ = Real.exp (20 * ((K + M : ℕ) : ℝ) / η))
    (hS_spec : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ X₂)
    (hMert_S : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ C_mert) :
    let c0 : ℕ → ℂ := fun p => densityPrimeCoeff η k p
    let c1 : ℕ → ℂ := fun p => ((η : ℝ) : ℂ) * (-(Real.log (p : ℝ) : ℂ) * I * c0 p)
    (∑ p ∈ S, (p : ℝ) * ‖c0 p‖ ^ 2) + (∑ p ∈ S, (p : ℝ) * ‖c1 p‖ ^ 2) ≤
      2 * (20 * (((A_mul : ℝ) + 1) * B_M') * lam) ^ 4 * C_mert := by
  intro c0 c1
  have hlam_pos : 0 < lam := lt_of_lt_of_le hc₀_pos hlam_ge
  set U : ℝ := 20 * (((A_mul : ℝ) + 1) * B_M') * lam
  have hU_ge1 : (1 : ℝ) ≤ U := by
    have hA1 : (2000 : ℝ) ≤ (A_mul : ℝ) := by exact_mod_cast hA2000
    have hmul : (1 : ℝ) ≤ B_M' * lam := by
      have : (1 : ℝ) ≤ (1 / c₀) * lam := by
        rw [one_div_mul_eq_div, one_le_div hc₀_pos]; exact hlam_ge
      nlinarith
    dsimp only [U]; nlinarith
  have hpt_p : ∀ p ∈ S,
      (p : ℝ) * ‖c0 p‖ ^ 2 + (p : ℝ) * ‖c1 p‖ ^ 2 ≤ 2 * U ^ 4 * (p : ℝ)⁻¹ := by
    intro p hp
    have hp_p := (hS_spec p hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_p.pos
    have hp_le_X2 : (p : ℝ) ≤ X₂ := (hS_spec p hp).2
    set u : ℝ := η * Real.log (p : ℝ)
    have hu_nn : 0 ≤ u :=
      mul_nonneg hη_pos.le (Real.log_nonneg (Nat.one_le_cast.mpr hp_p.one_le))
    have hu_le_U : u ≤ U := by
      have h1 : Real.log (p : ℝ) ≤ 20 * ((K + M : ℕ) : ℝ) / η := by
        calc Real.log (p : ℝ) ≤ Real.log X₂ := Real.log_le_log hp_pos hp_le_X2
          _ = 20 * ((K + M : ℕ) : ℝ) / η := by rw [hX₂_eq, Real.log_exp]
      have h2 := mul_le_mul_of_nonneg_left h1 hη_pos.le
      have h3 : η * (20 * ((K + M : ℕ) : ℝ) / η) = 20 * ((K + M : ℕ) : ℝ) := by
        field_simp [hη_pos.ne']
      have hKM_le : ((K + M : ℕ) : ℝ) ≤ ((A_mul : ℝ) + 1) * B_M' * lam := by
        rw [hK_eq]; push_cast
        have : ((A_mul : ℝ) * (M : ℝ) + (M : ℝ)) = ((A_mul : ℝ) + 1) * (M : ℝ) := by ring
        rw [this]
        exact (mul_le_mul_of_nonneg_left hM_le_lam
          (by positivity : (0 : ℝ) ≤ (A_mul : ℝ) + 1)).trans_eq (by ring)
      dsimp only [u, U]; linarith
    have hfac_le1 : (u ^ k / (k.factorial : ℝ)) * (p : ℝ) ^ (-η) ≤ 1 := by
      have hexp : (p : ℝ) ^ (-η) = Real.exp (-u) := by
        rw [Real.rpow_def_of_pos hp_pos]; congr 1; dsimp only [u]; ring
      rw [hexp, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
      exact Real.pow_div_factorial_le_exp u hu_nn k
    have hc0_le : ‖c0 p‖ ≤ U * (p : ℝ)⁻¹ := by
      dsimp only [c0]
      rw [densityPrimeCoeff_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
        have := Real.log_nonneg (Nat.one_le_cast.mpr hp_p.one_le); positivity)]
      have hpow_sp : (p : ℝ) ^ (-(1 + η)) = (p : ℝ) ^ (-η) * (p : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hp_pos]; congr 1; ring
      have hrew : η ^ (k + 1) * ((Real.log (p : ℝ)) ^ (k + 1) / (k.factorial : ℝ)) *
          (p : ℝ) ^ (-(1 + η)) =
          u * ((u ^ k / (k.factorial : ℝ)) * (p : ℝ) ^ (-η)) * (p : ℝ)⁻¹ := by
        rw [hpow_sp, pow_succ', pow_succ', mul_pow]; dsimp only [u]; ring
      rw [hrew]
      calc u * ((u ^ k / (k.factorial : ℝ)) * (p : ℝ) ^ (-η)) * (p : ℝ)⁻¹
          ≤ u * 1 * (p : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_le1 hu_nn) (by positivity)
        _ = u * (p : ℝ)⁻¹ := by ring
        _ ≤ U * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hu_le_U (by positivity)
    have hc1_le : ‖c1 p‖ ≤ U ^ 2 * (p : ℝ)⁻¹ := by
      dsimp only [c1]
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη_pos,
        abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp_p.one_le)), ← mul_assoc]
      calc u * ‖c0 p‖ ≤ U * (U * (p : ℝ)⁻¹) :=
            mul_le_mul hu_le_U hc0_le (norm_nonneg _) (by positivity)
        _ = U ^ 2 * (p : ℝ)⁻¹ := by ring
    have hterm0 : (p : ℝ) * ‖c0 p‖ ^ 2 ≤ U ^ 4 * (p : ℝ)⁻¹ := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hc0_le 2
      calc (p : ℝ) * ‖c0 p‖ ^ 2 ≤ (p : ℝ) * (U * (p : ℝ)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hp_pos.le
        _ = U ^ 2 * (p : ℝ)⁻¹ := by field_simp [hp_pos.ne']
        _ ≤ U ^ 4 * (p : ℝ)⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc U ^ 2 = U ^ 2 * 1 := (mul_one _).symm
              _ ≤ U ^ 2 * U ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
              _ = U ^ 4 := by ring
    have hterm1 : (p : ℝ) * ‖c1 p‖ ^ 2 ≤ U ^ 4 * (p : ℝ)⁻¹ := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hc1_le 2
      calc (p : ℝ) * ‖c1 p‖ ^ 2 ≤ (p : ℝ) * (U ^ 2 * (p : ℝ)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hp_pos.le
        _ = U ^ 4 * (p : ℝ)⁻¹ := by field_simp [hp_pos.ne']
    linarith
  calc (∑ p ∈ S, (p : ℝ) * ‖c0 p‖ ^ 2) + ∑ p ∈ S, (p : ℝ) * ‖c1 p‖ ^ 2
      = ∑ p ∈ S, ((p : ℝ) * ‖c0 p‖ ^ 2 + (p : ℝ) * ‖c1 p‖ ^ 2) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ p ∈ S, 2 * U ^ 4 * (p : ℝ)⁻¹ := Finset.sum_le_sum hpt_p
    _ = 2 * U ^ 4 * ∑ p ∈ S, (p : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * U ^ 4 * C_mert := mul_le_mul_of_nonneg_left hMert_S (by positivity)

/-- Helper: per-character Sobolev + disjoint-interval lower bound on active bins of parity `par`. -/
private lemma linnik_char_active_bins_int_ge {N : ℕ} [NeZero N] {T σ η B_base : ℝ}
    [DecidableLE ℝ] [DecidableLT ℝ]
    {J_num M K par : ℕ} {S : Finset ℕ}
    (hT : 2 ≤ T) (hη_pos : 0 < η) (hη_le50 : η ≤ 1 / 50) (hBbase_gt2 : 2 < B_base)
    (hS_pos : ∀ p ∈ S, 0 < p) (χ : DirichletCharacter ℂ N) [Decidable (χ = 1)]
    (hDetect_χ : ∀ ρ : ℂ, (dirichletPrimLData χ).data.entireCompletion ρ = 0 →
      |ρ.im| ≤ T → σ ≤ ρ.re → ¬ (χ = 1 ∧ |ρ.im| ≤ 10 * η) →
      ∃ k ∈ Finset.Icc K (K + M - 1),
        (2 * B_base ^ M)⁻¹ ≤
          ‖∑ p ∈ S, densityPrimeCoeff η k p * χ p * (p : ℂ) ^ (-(ρ.im : ℂ) * I)‖) :
    let Zmain : Finset ℂ :=
      (((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => σ ≤ ρ.re)).filter
        (fun ρ => ¬ (χ = 1 ∧ |ρ.im| ≤ 10 * η))
    let Zbin : ℕ → Finset ℂ := fun j =>
      Zmain.filter (fun ρ => -T + (j : ℝ) * η ≤ ρ.im ∧ ρ.im < -T + ((j + 1 : ℕ) : ℝ) * η)
    let active : Finset ℕ := (Finset.range J_num).filter fun j => j % 2 = par ∧ (Zbin j).Nonempty
    let c0 : ℕ → ℕ → ℂ := fun k p => densityPrimeCoeff η k p
    let c1 : ℕ → ℕ → ℂ := fun k p => ((η : ℝ) : ℂ) * (-(Real.log (p : ℝ) : ℂ) * I * c0 k p)
    (active.card : ℝ) * ((2 * B_base ^ M)⁻¹) ^ 2 ≤
      (4 / η) * ∑ k ∈ Finset.Icc K (K + M - 1),
        ((∫ u : ℝ, Real.exp (-u ^ 2 / (4 * (2 * T) ^ 2)) *
            ‖∑ p ∈ S, c0 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) +
          ∫ u : ℝ, Real.exp (-u ^ 2 / (4 * (2 * T) ^ 2)) *
            ‖∑ p ∈ S, c1 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) := by
  intro Zmain Zbin active c0 c1
  classical
  let rep : ℕ → ℂ := fun j => if h : (Zbin j).Nonempty then h.choose else 0
  let tRep : ℕ → ℝ := fun j => (rep j).im
  have hrep_mem : ∀ j ∈ active, rep j ∈ Zbin j := by
    intro j hj
    have hne : (Zbin j).Nonempty := (Finset.mem_filter.mp hj).2.2
    simp [rep, hne, hne.choose_spec]
  have ht_bd : ∀ j ∈ active, |tRep j| ≤ T := by
    intro j hj
    have hm := hrep_mem j hj
    exact ((dirichletPrimLData χ).mem_zeroFinset_iff T (rep j)).mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1 |>.2
  have hsep : ∀ j₁ ∈ active, ∀ j₂ ∈ active, j₁ ≠ j₂ → η ≤ |tRep j₁ - tRep j₂| := by
    intro j₁ hj₁ j₂ hj₂ hne
    have hp1 : j₁ % 2 = par := (Finset.mem_filter.mp hj₁).2.1
    have hp2 : j₂ % 2 = par := (Finset.mem_filter.mp hj₂).2.1
    have hb1 := (Finset.mem_filter.mp (hrep_mem j₁ hj₁)).2
    have hb2 := (Finset.mem_filter.mp (hrep_mem j₂ hj₂)).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hge2 : j₁ + 2 ≤ j₂ := by omega
      have hge2_r : ((j₁ + 1 : ℕ) : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hge2
      have hdiff : η ≤ tRep j₂ - tRep j₁ := by nlinarith [hb1.2, hb2.1]
      rw [abs_sub_comm]; exact hdiff.trans (le_abs_self _)
    · have hge2 : j₂ + 2 ≤ j₁ := by omega
      have hge2_r : ((j₂ + 1 : ℕ) : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hge2
      have hdiff : η ≤ tRep j₁ - tRep j₂ := by nlinarith [hb2.2, hb1.1]
      exact hdiff.trans (le_abs_self _)
  have hpt_j : ∀ j ∈ active,
      ((2 * B_base ^ M)⁻¹) ^ 2 ≤
        ∑ k ∈ Finset.Icc K (K + M - 1),
          ((2 / η) * (∫ u in (tRep j - η / 2)..(tRep j + η / 2),
              ‖∑ p ∈ S, c0 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) +
            (2 / η) * (∫ u in (tRep j - η / 2)..(tRep j + η / 2),
              ‖∑ p ∈ S, c1 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2)) := by
    intro j hj
    have hmem := hrep_mem j hj
    obtain ⟨hrm, _⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hra, hnot_p⟩ := Finset.mem_filter.mp hrm
    obtain ⟨hrZ, hre⟩ := Finset.mem_filter.mp hra
    obtain ⟨hr0, hrim⟩ := ((dirichletPrimLData χ).mem_zeroFinset_iff T (rep j)).mp hrZ
    obtain ⟨k, hk_mem, hk_ge⟩ := hDetect_χ (rep j) hr0 hrim hre hnot_p
    have hsq_k : ((2 * B_base ^ M)⁻¹) ^ 2 ≤
        ‖∑ p ∈ S, c0 k p * χ p * (p : ℂ) ^ (-(tRep j : ℂ) * I)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hk_ge 2
    let f : ℝ → ℂ := fun u => ∑ p ∈ S, c0 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)
    let f' : ℝ → ℂ := fun u =>
      ∑ p ∈ S, (-(Real.log (p : ℝ) : ℂ) * I * c0 k p) * χ p * (p : ℂ) ^ (-(u : ℂ) * I)
    have hsob := sobolev_point_le_integral hη_pos (t₀ := tRep j)
      (fun u _ => hasDerivAt_primeDirPoly χ S hS_pos (c0 k) u)
      ((continuous_iff_continuousAt.mpr fun u =>
        (hasDerivAt_primeDirPoly χ S hS_pos (c0 k) u).continuousAt).continuousOn)
      ((continuous_iff_continuousAt.mpr fun u =>
        (hasDerivAt_primeDirPoly χ S hS_pos
          (fun p => -(Real.log (p : ℝ) : ℂ) * I * c0 k p) u).continuousAt).continuousOn)
    have hscale : 2 * η * ∫ u in (tRep j - η / 2)..(tRep j + η / 2), ‖f' u‖ ^ 2 =
        (2 / η) * ∫ u in (tRep j - η / 2)..(tRep j + η / 2),
          ‖∑ p ∈ S, c1 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 := by
      have hpt_eq : ∀ u : ℝ,
          ‖∑ p ∈ S, c1 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 = η ^ 2 * ‖f' u‖ ^ 2 := by
        intro u
        have hsum_eq : ∑ p ∈ S, c1 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I) =
            ((η : ℝ) : ℂ) * f' u := by
          dsimp only [c1, f']; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos, mul_pow]
      simp_rw [hpt_eq, intervalIntegral.integral_const_mul]
      field_simp [hη_pos.ne']
    rw [hscale] at hsob
    have hsingle := Finset.single_le_sum
      (f := fun r =>
        (2 / η) * (∫ u in (tRep j - η / 2)..(tRep j + η / 2),
          ‖∑ p ∈ S, c0 r p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) +
        (2 / η) * (∫ u in (tRep j - η / 2)..(tRep j + η / 2),
          ‖∑ p ∈ S, c1 r p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2))
      (fun r _ => by
        have hnn0 : 0 ≤ ∫ u in (tRep j - η / 2)..(tRep j + η / 2),
            ‖∑ p ∈ S, c0 r p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
        have hnn1 : 0 ≤ ∫ u in (tRep j - η / 2)..(tRep j + η / 2),
            ‖∑ p ∈ S, c1 r p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
        positivity)
      hk_mem
    exact (hsq_k.trans hsob).trans hsingle
  calc (active.card : ℝ) * ((2 * B_base ^ M)⁻¹) ^ 2
      = ∑ _j ∈ active, ((2 * B_base ^ M)⁻¹) ^ 2 := by simp
    _ ≤ ∑ j ∈ active, ∑ k ∈ Finset.Icc K (K + M - 1),
          ((2 / η) * (∫ u in (tRep j - η / 2)..(tRep j + η / 2),
              ‖∑ p ∈ S, c0 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) +
            (2 / η) * (∫ u in (tRep j - η / 2)..(tRep j + η / 2),
              ‖∑ p ∈ S, c1 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2)) :=
        Finset.sum_le_sum hpt_j
    _ = ∑ k ∈ Finset.Icc K (K + M - 1),
          ((2 / η) * (∑ j ∈ active, ∫ u in (tRep j - η / 2)..(tRep j + η / 2),
              ‖∑ p ∈ S, c0 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) +
            (2 / η) * (∑ j ∈ active, ∫ u in (tRep j - η / 2)..(tRep j + η / 2),
              ‖∑ p ∈ S, c1 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.Icc K (K + M - 1),
          ((2 / η) * (2 * ∫ u : ℝ, Real.exp (-u ^ 2 / (4 * (2 * T) ^ 2)) *
              ‖∑ p ∈ S, c0 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) +
            (2 / η) * (2 * ∫ u : ℝ, Real.exp (-u ^ 2 / (4 * (2 * T) ^ 2)) *
              ‖∑ p ∈ S, c1 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        obtain ⟨hc0, hi0⟩ :=
          continuous_and_integrable_primeDirPoly χ S hS_pos (c0 k) (by linarith : 0 < 2 * T)
        obtain ⟨hc1, hi1⟩ :=
          continuous_and_integrable_primeDirPoly χ S hS_pos (c1 k) (by linarith : 0 < 2 * T)
        have h0 := sum_intervalIntegral_le_gaussian (by linarith : 0 < T) hη_pos
          (by linarith) (fun _ => sq_nonneg _) hc0 hi0 tRep ht_bd hsep
        have h1 := sum_intervalIntegral_le_gaussian (by linarith : 0 < T) hη_pos
          (by linarith) (fun _ => sq_nonneg _) hc1 hi1 tRep ht_bd hsep
        exact add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
          (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = (4 / η) * ∑ k ∈ Finset.Icc K (K + M - 1),
          ((∫ u : ℝ, Real.exp (-u ^ 2 / (4 * (2 * T) ^ 2)) *
              ‖∑ p ∈ S, c0 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) +
            ∫ u : ℝ, Real.exp (-u ^ 2 / (4 * (2 * T) ^ 2)) *
              ‖∑ p ∈ S, c1 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

/-! ### 5. Main theorem: Gallagher's log-free zero-density estimate -/

/-- Parity-slice large-sieve bound on the number of active bins across all Dirichlet characters
modulo `N`. -/
private lemma linnik_parity_active_bins_le {N : ℕ} [NeZero N] {T c₀ C_LS B_M' C_mert
    B_base lam η X₁ : ℝ} {A_mul M K : ℕ} {S : Finset ℕ}
    {activeBins : DirichletCharacter ℂ N → Finset ℕ}
    (hc₀_pos : 0 < c₀) (hCLS_pos : 0 < C_LS) (hBM'_pos : 0 < B_M') (hCmert_nn : 0 ≤ C_mert)
    (hBbase_gt2 : 2 < B_base) (hT : 2 ≤ T) (hNT_ge2 : 2 ≤ (N : ℝ) * T)
    (hlam_ge : c₀ ≤ lam) (hη_pos : 0 < η)
    (hηℒ : η * Real.log ((N : ℝ) * T) = 10 * lam)
    (hM_ge1 : 1 ≤ M) (hM_le_lam : (M : ℝ) ≤ B_M' * lam)
    (hX₁_ge : ((N : ℝ) * (2 * T)) ^ 3 ≤ X₁) (hX₁_pos : 0 < X₁)
    (hS_spec : ∀ p ∈ S, p.Prime ∧ X₁ ≤ (p : ℝ) ∧ Nat.Coprime p N)
    (hLS : ∀ {n : ℕ} [NeZero n] {T' X₁' : ℝ}, 2 ≤ T' → ((n : ℝ) * T') ^ 3 ≤ X₁' →
      ∀ (S' : Finset ℕ), (∀ p ∈ S', p.Prime ∧ X₁' ≤ (p : ℝ) ∧ Nat.Coprime p n) →
      ∀ (b : ℕ → ℂ),
        (∑ χ : DirichletCharacter ℂ n,
          ∫ t : ℝ, Real.exp (-t ^ 2 / (4 * T' ^ 2)) *
            ‖∑ p ∈ S', b p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) ≤
        C_LS * (1 / Real.log ((n : ℝ) * T') + (n : ℝ) * T' / X₁') *
          ∑ p ∈ S', (p : ℝ) * ‖b p‖ ^ 2)
    (c0 c1 : ℕ → ℕ → ℂ)
    (hcoeff_bd : ∀ k ∈ Finset.Icc K (K + M - 1),
      (∑ p ∈ S, (p : ℝ) * ‖c0 k p‖ ^ 2) + (∑ p ∈ S, (p : ℝ) * ‖c1 k p‖ ^ 2) ≤
        2 * (20 * (((A_mul : ℝ) + 1) * B_M') * lam) ^ 4 * C_mert)
    (hchar_int_ge : ∀ χ : DirichletCharacter ℂ N,
      ((activeBins χ).card : ℝ) * ((2 * B_base ^ M)⁻¹) ^ 2 ≤
        (4 / η) * ∑ k ∈ Finset.Icc K (K + M - 1),
          ((∫ u : ℝ, Real.exp (-u ^ 2 / (4 * (2 * T) ^ 2)) *
              ‖∑ p ∈ S, c0 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) +
            ∫ u : ℝ, Real.exp (-u ^ 2 / (4 * (2 * T) ^ 2)) *
              ‖∑ p ∈ S, c1 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2)) :
    (∑ χ : DirichletCharacter ℂ N, ((activeBins χ).card : ℝ)) ≤
      (16 * (1 / c₀) * B_M' * C_LS * (20 * (((A_mul : ℝ) + 1) * B_M')) ^ 4 * C_mert) *
        lam ^ 5 * (4 * B_base ^ (2 * M)) := by
  have hNT_pos : 0 < (N : ℝ) * T := by linarith only [hNT_ge2]
  have hlam_pos : 0 < lam := lt_of_lt_of_le hc₀_pos hlam_ge
  have hℒ_pos : 0 < Real.log ((N : ℝ) * T) := Real.log_pos (by linarith only [hNT_ge2])
  have hls_pref :
      1 / Real.log ((N : ℝ) * (2 * T)) + (N : ℝ) * (2 * T) / X₁ ≤
        2 / Real.log ((N : ℝ) * T) := by
    have h1 : 1 / Real.log ((N : ℝ) * (2 * T)) ≤ 1 / Real.log ((N : ℝ) * T) :=
      one_div_le_one_div_of_le hℒ_pos (Real.log_le_log hNT_pos (by linarith only [hNT_pos]))
    have h2 : (N : ℝ) * (2 * T) / X₁ ≤ 1 / Real.log ((N : ℝ) * T) := by
      have hℒ_le_NT : Real.log ((N : ℝ) * T) ≤ (N : ℝ) * T := by
        linarith only [Real.log_le_sub_one_of_pos hNT_pos]
      have hX1_big : (N : ℝ) * (2 * T) * Real.log ((N : ℝ) * T) ≤ X₁ := by
        have hge2 : (2 : ℝ) ≤ (N : ℝ) * (2 * T) := by linarith only [hNT_ge2]
        calc (N : ℝ) * (2 * T) * Real.log ((N : ℝ) * T)
            ≤ (N : ℝ) * (2 * T) * ((N : ℝ) * T) :=
              mul_le_mul_of_nonneg_left hℒ_le_NT (by linarith only [hNT_pos])
          _ ≤ ((N : ℝ) * (2 * T)) * ((N : ℝ) * (2 * T)) :=
              mul_le_mul_of_nonneg_left (by linarith only [hNT_pos]) (by linarith only [hNT_pos])
          _ = ((N : ℝ) * (2 * T)) ^ 2 := (sq _).symm
          _ ≤ ((N : ℝ) * (2 * T)) ^ 3 := by
              rw [pow_succ]
              exact le_mul_of_one_le_right (sq_nonneg _) (by linarith only [hge2])
          _ ≤ X₁ := hX₁_ge
      rw [div_le_div_iff₀ hX₁_pos hℒ_pos]; linarith only [hX1_big]
    calc 1 / Real.log ((N : ℝ) * (2 * T)) + (N : ℝ) * (2 * T) / X₁
        ≤ 1 / Real.log ((N : ℝ) * T) + 1 / Real.log ((N : ℝ) * T) := add_le_add h1 h2
      _ = 2 / Real.log ((N : ℝ) * T) := by ring
  have hcard_Icc : ((Finset.Icc K (K + M - 1)).card : ℝ) = (M : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : K + M - 1 + 1 - K = M)
  have h4η_nn : 0 ≤ 4 / η := by positivity
  have hterm_nn : 0 ≤ 2 * (20 * (((A_mul : ℝ) + 1) * B_M') * lam) ^ 4 * C_mert := by positivity
  have htot_ls :
      (∑ χ : DirichletCharacter ℂ N, ((activeBins χ).card : ℝ)) * ((2 * B_base ^ M)⁻¹) ^ 2 ≤
        (16 * (1 / c₀) * B_M' * C_LS * (20 * (((A_mul : ℝ) + 1) * B_M')) ^ 4 * C_mert) *
          lam ^ 5 := by
    calc (∑ χ : DirichletCharacter ℂ N, ((activeBins χ).card : ℝ)) * ((2 * B_base ^ M)⁻¹) ^ 2
        = ∑ χ : DirichletCharacter ℂ N, ((activeBins χ).card : ℝ) * ((2 * B_base ^ M)⁻¹) ^ 2 :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ N,
            (4 / η) * ∑ k ∈ Finset.Icc K (K + M - 1),
              ((∫ u : ℝ, Real.exp (-u ^ 2 / (4 * (2 * T) ^ 2)) *
                  ‖∑ p ∈ S, c0 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) +
                ∫ u : ℝ, Real.exp (-u ^ 2 / (4 * (2 * T) ^ 2)) *
                  ‖∑ p ∈ S, c1 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) :=
          Finset.sum_le_sum fun χ _ => hchar_int_ge χ
      _ = (4 / η) * ∑ k ∈ Finset.Icc K (K + M - 1),
            ((∑ χ : DirichletCharacter ℂ N, ∫ u : ℝ, Real.exp (-u ^ 2 / (4 * (2 * T) ^ 2)) *
                ‖∑ p ∈ S, c0 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) +
              ∑ χ : DirichletCharacter ℂ N, ∫ u : ℝ, Real.exp (-u ^ 2 / (4 * (2 * T) ^ 2)) *
                ‖∑ p ∈ S, c1 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib
      _ ≤ (4 / η) * ∑ k ∈ Finset.Icc K (K + M - 1),
            C_LS * (1 / Real.log ((N : ℝ) * (2 * T)) + (N : ℝ) * (2 * T) / X₁) *
              ((∑ p ∈ S, (p : ℝ) * ‖c0 k p‖ ^ 2) + ∑ p ∈ S, (p : ℝ) * ‖c1 k p‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) h4η_nn
          have h0 := hLS (n := N) (T' := 2 * T) (by linarith only [hT]) hX₁_ge S hS_spec (c0 k)
          have h1 := hLS (n := N) (T' := 2 * T) (by linarith only [hT]) hX₁_ge S hS_spec (c1 k)
          linarith only [h0, h1]
      _ ≤ (4 / η) * ∑ _k ∈ Finset.Icc K (K + M - 1),
            C_LS * (2 / Real.log ((N : ℝ) * T)) *
              (2 * (20 * (((A_mul : ℝ) + 1) * B_M') * lam) ^ 4 * C_mert) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) h4η_nn
          have hsum_nn :
              0 ≤ (∑ p ∈ S, (p : ℝ) * ‖c0 k p‖ ^ 2) + ∑ p ∈ S, (p : ℝ) * ‖c1 k p‖ ^ 2 :=
            add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
              (Finset.sum_nonneg fun _ _ => by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hls_pref hCLS_pos.le) (hcoeff_bd k hk)
            hsum_nn (mul_nonneg hCLS_pos.le (by positivity))
      _ = (4 / η) * ((M : ℝ) * (C_LS * (2 / Real.log ((N : ℝ) * T)) *
            (2 * (20 * (((A_mul : ℝ) + 1) * B_M') * lam) ^ 4 * C_mert))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc]
      _ ≤ (4 / η) * ((B_M' * lam) * (C_LS * (2 / Real.log ((N : ℝ) * T)) *
            (2 * (20 * (((A_mul : ℝ) + 1) * B_M') * lam) ^ 4 * C_mert))) := by
          have hr_nn : 0 ≤ C_LS * (2 / Real.log ((N : ℝ) * T)) *
              (2 * (20 * (((A_mul : ℝ) + 1) * B_M') * lam) ^ 4 * C_mert) :=
            mul_nonneg (mul_nonneg hCLS_pos.le (by positivity)) hterm_nn
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_le_lam hr_nn) h4η_nn
      _ = (16 / (η * Real.log ((N : ℝ) * T))) *
            (B_M' * C_LS * (20 * (((A_mul : ℝ) + 1) * B_M')) ^ 4 * C_mert) * lam ^ 5 := by
          field_simp [hη_pos.ne', hℒ_pos.ne']; ring
      _ ≤ (16 * (1 / c₀) * B_M' * C_LS * (20 * (((A_mul : ℝ) + 1) * B_M')) ^ 4 * C_mert) *
            lam ^ 5 := by
          have hinv_le : 16 / (η * Real.log ((N : ℝ) * T)) ≤ 16 * (1 / c₀) := by
            rw [hηℒ, div_le_iff₀ (by positivity)]
            have h1 : (1 : ℝ) ≤ (1 / c₀) * lam := by
              rw [one_div_mul_eq_div, one_le_div hc₀_pos]; exact hlam_ge
            nlinarith only [h1]
          have hrest_nn : 0 ≤ B_M' * C_LS * (20 * (((A_mul : ℝ) + 1) * B_M')) ^ 4 * C_mert := by
            positivity
          have h1 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hinv_le hrest_nn) (pow_nonneg hlam_pos.le 5)
          linarith only [h1]
  have hB_pos : 0 < B_base := by linarith only [hBbase_gt2]
  have hmul := mul_le_mul_of_nonneg_right htot_ls (by positivity : 0 ≤ 4 * B_base ^ (2 * M))
  have hcancel : ((2 * B_base ^ M)⁻¹) ^ 2 * (4 * B_base ^ (2 * M)) = 1 := by
    rw [inv_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_mul', ← pow_mul]
    exact inv_mul_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero _ hB_pos.ne'))
  rw [mul_assoc, hcancel, mul_one] at hmul
  exact hmul

private lemma linnik_assemble_zero_density
    (N : ℕ) [NeZero N] {T σ C_bin C_poly C_nt C_triv C_ZD A_ZD B_M' B_base lam ℒ : ℝ}
    {M J_num : ℕ}
    (Zall Zmain : DirichletCharacter ℂ N → Finset ℂ)
    (Zbin : DirichletCharacter ℂ N → ℕ → Finset ℂ)
    (activeBins : ℕ → DirichletCharacter ℂ N → Finset ℕ)
    (hactive_def : ∀ par χ, activeBins par χ =
      (Finset.range J_num).filter fun j => j % 2 = par ∧ (Zbin χ j).Nonempty)
    (hNT_ge2 : (2 : ℝ) ≤ (N : ℝ) * T)
    (hℒ_eq : ℒ = Real.log ((N : ℝ) * T))
    (hlam_eq : lam = (1 - σ) * ℒ)
    (hlam_pos : 0 < lam)
    (hσ1 : σ ≤ 1)
    (hBbase_gt2 : 2 < B_base)
    (hM_le_lam : (M : ℝ) ≤ 1 + B_M' * lam)
    (hA_ZD_pos : 0 < A_ZD)
    (hA_ZD_ge : 2 * B_M' * Real.log B_base + 1 ≤ A_ZD)
    (hC_ZD_ge : C_triv + C_nt ≤ C_ZD)
    (hC_nt_eq : C_nt = 2 * C_bin * C_poly * (720 : ℝ) * 4 * B_base ^ 2)
    (hCbin_nn : 0 ≤ C_bin)
    (hCpoly_nn : 0 ≤ C_poly)
    (htriv_nn : 0 ≤ C_triv)
    (hsplit_pole :
      ∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ Zall χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) ≤
        C_triv +
          ∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ Zmain χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ))
    (hbin_cover : ∀ χ, Zmain χ ⊆ (Finset.range J_num).biUnion (Zbin χ))
    (hbin_mult : ∀ χ j, ∑ ρ ∈ Zbin χ j, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) ≤
      if (Zbin χ j).Nonempty then C_bin * lam else 0)
    (hpar_bound : ∀ par : ℕ,
      (∑ χ : DirichletCharacter ℂ N, ((activeBins par χ).card : ℝ)) ≤
        C_poly * lam ^ 5 * (4 * B_base ^ (2 * M))) :
    (∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ Zall χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ)) ≤
      C_ZD * ((N : ℝ) * T) ^ (A_ZD * (1 - σ)) := by
  have hNT_pos : 0 < (N : ℝ) * T := by linarith only [hNT_ge2]
  have hmain_sum :
      ∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ Zmain χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) ≤
        (C_bin * lam) *
          ((∑ χ : DirichletCharacter ℂ N, ((activeBins 0 χ).card : ℝ)) +
            ∑ χ : DirichletCharacter ℂ N, ((activeBins 1 χ).card : ℝ)) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun χ _ => ?_
    have hbiU : ∑ ρ ∈ (Finset.range J_num).biUnion (Zbin χ),
          ((dirichletPrimLData χ).zeroOrder ρ : ℝ) ≤
        ∑ j ∈ Finset.range J_num, ∑ ρ ∈ Zbin χ j, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) := by
      have haux : ∀ s : Finset ℕ,
          ∑ ρ ∈ s.biUnion (Zbin χ), ((dirichletPrimLData χ).zeroOrder ρ : ℝ) ≤
            ∑ j ∈ s, ∑ ρ ∈ Zbin χ j, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have h1 := Finset.sum_union_inter (s₁ := Zbin χ a) (s₂ := s.biUnion (Zbin χ))
              (f := fun ρ => ((dirichletPrimLData χ).zeroOrder ρ : ℝ))
            have hnn : 0 ≤ ∑ ρ ∈ Zbin χ a ∩ s.biUnion (Zbin χ),
                ((dirichletPrimLData χ).zeroOrder ρ : ℝ) :=
              Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
            linarith
      exact haux (Finset.range J_num)
    have hsplit_eo :
        ((Finset.range J_num).filter fun j => (Zbin χ j).Nonempty).card =
          (activeBins 0 χ).card + (activeBins 1 χ).card := by
      have hun : (Finset.range J_num).filter (fun j => (Zbin χ j).Nonempty) =
          activeBins 0 χ ∪ activeBins 1 χ := by
        ext j; simp only [hactive_def, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hj, hne⟩
          rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
          · exact Or.inl ⟨hj, h0, hne⟩
          · exact Or.inr ⟨hj, h1, hne⟩
        · rintro (⟨hj, _, hne⟩ | ⟨hj, _, hne⟩) <;> exact ⟨hj, hne⟩
      have hdisj : Disjoint (activeBins 0 χ) (activeBins 1 χ) :=
        Finset.disjoint_left.mpr fun j h0 h1 => by
          rw [hactive_def] at h0 h1
          have := (Finset.mem_filter.mp h0).2.1
          have := (Finset.mem_filter.mp h1).2.1
          omega
      rw [hun, Finset.card_union_of_disjoint hdisj]
    calc ∑ ρ ∈ Zmain χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ)
        ≤ ∑ ρ ∈ (Finset.range J_num).biUnion (Zbin χ),
            ((dirichletPrimLData χ).zeroOrder ρ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (hbin_cover χ) fun _ _ _ => Nat.cast_nonneg _
      _ ≤ ∑ j ∈ Finset.range J_num, ∑ ρ ∈ Zbin χ j, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) := hbiU
      _ ≤ ∑ j ∈ Finset.range J_num, if (Zbin χ j).Nonempty then C_bin * lam else 0 :=
          Finset.sum_le_sum fun j _ => hbin_mult χ j
      _ = (((Finset.range J_num).filter fun j => (Zbin χ j).Nonempty).card : ℝ) * (C_bin * lam)
        := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = C_bin * lam * ((activeBins 0 χ).card : ℝ) +
        C_bin * lam * ((activeBins 1 χ).card : ℝ) := by
          rw [hsplit_eo, Nat.cast_add]; ring
  have hlam6_exp : lam ^ 6 ≤ 720 * Real.exp lam := by
    have h := Real.pow_div_factorial_le_exp lam hlam_pos.le 6
    rw [show (Nat.factorial 6 : ℝ) = 720 by norm_num, div_le_iff₀ (by norm_num)] at h
    linarith only [h]
  have hB_pos : 0 < B_base := by linarith only [hBbase_gt2]
  have hBpow : B_base ^ (2 * M) ≤ B_base ^ 2 * Real.exp (2 * B_M' * Real.log B_base * lam) := by
    have h2M_le : ((2 * M : ℕ) : ℝ) ≤ 2 + 2 * B_M' * lam := by
      push_cast; linarith only [hM_le_lam]
    calc B_base ^ (2 * M) = B_base ^ (((2 * M : ℕ) : ℝ)) := (Real.rpow_natCast B_base _).symm
      _ ≤ B_base ^ (2 + 2 * B_M' * lam) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hBbase_gt2]) h2M_le
      _ = B_base ^ (2 : ℝ) * B_base ^ (2 * B_M' * lam) := Real.rpow_add hB_pos _ _
      _ = B_base ^ 2 * Real.exp (2 * B_M' * Real.log B_base * lam) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            Real.rpow_def_of_pos hB_pos]
          congr 2; ring
  have hexp_le_pow : Real.exp ((2 * B_M' * Real.log B_base + 1) * lam) ≤
      ((N : ℝ) * T) ^ (A_ZD * (1 - σ)) := by
    rw [Real.rpow_def_of_pos hNT_pos, ← hℒ_eq]
    refine Real.exp_le_exp.mpr ?_
    have hrew : ℒ * (A_ZD * (1 - σ)) = A_ZD * lam := by rw [hlam_eq]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hA_ZD_ge hlam_pos.le
  have hpow_ge1 : (1 : ℝ) ≤ ((N : ℝ) * T) ^ (A_ZD * (1 - σ)) :=
    Real.one_le_rpow (by linarith only [hNT_ge2])
      (mul_nonneg hA_ZD_pos.le (by linarith only [hσ1]))
  have hnt_nn : 0 ≤ C_nt := by
    rw [hC_nt_eq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCbin_nn)
      hCpoly_nn) (by norm_num)) (by norm_num)) (sq_nonneg B_base)
  have hmain_final :
      ∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ Zmain χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) ≤
        C_nt * ((N : ℝ) * T) ^ (A_ZD * (1 - σ)) := by
    have h0 := hpar_bound 0
    have h1 := hpar_bound 1
    have hprod_exp : Real.exp lam * Real.exp (2 * B_M' * Real.log B_base * lam) =
        Real.exp ((2 * B_M' * Real.log B_base + 1) * lam) := by
      rw [← Real.exp_add]; congr 1; ring
    have hCbinlam_nn : 0 ≤ C_bin * lam := mul_nonneg hCbin_nn hlam_pos.le
    have h8_nn : 0 ≤ 2 * C_bin * C_poly * 4 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCbin_nn) hCpoly_nn) (by norm_num)
    calc ∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ Zmain χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ)
        ≤ (C_bin * lam) * (2 * (C_poly * lam ^ 5 * (4 * B_base ^ (2 * M)))) :=
          hmain_sum.trans (mul_le_mul_of_nonneg_left (by linarith only [h0, h1]) hCbinlam_nn)
      _ = 2 * C_bin * C_poly * 4 * (lam ^ 6 * B_base ^ (2 * M)) := by ring
      _ ≤ 2 * C_bin * C_poly * 4 *
            ((720 * Real.exp lam) * (B_base ^ 2 * Real.exp (2 * B_M' * Real.log B_base * lam)))
              := by
          refine mul_le_mul_of_nonneg_left ?_ h8_nn
          exact mul_le_mul hlam6_exp hBpow (pow_nonneg hB_pos.le _)
            (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      _ = C_nt * Real.exp ((2 * B_M' * Real.log B_base + 1) * lam) := by
          rw [hC_nt_eq, ← hprod_exp]; ring
      _ ≤ C_nt * ((N : ℝ) * T) ^ (A_ZD * (1 - σ)) :=
          mul_le_mul_of_nonneg_left hexp_le_pow hnt_nn
  have htriv_mul : C_triv ≤ C_triv * ((N : ℝ) * T) ^ (A_ZD * (1 - σ)) :=
    le_mul_of_one_le_right htriv_nn hpow_ge1
  calc ∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ Zall χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ)
      ≤ C_triv + C_nt * ((N : ℝ) * T) ^ (A_ZD * (1 - σ)) :=
        by linarith only [hsplit_pole, hmain_final]
    _ ≤ C_triv * ((N : ℝ) * T) ^ (A_ZD * (1 - σ)) +
          C_nt * ((N : ℝ) * T) ^ (A_ZD * (1 - σ)) :=
        add_le_add htriv_mul le_rfl
    _ = (C_triv + C_nt) * ((N : ℝ) * T) ^ (A_ZD * (1 - σ)) := by ring
    _ ≤ C_ZD * ((N : ℝ) * T) ^ (A_ZD * (1 - σ)) :=
        mul_le_mul_of_nonneg_right hC_ZD_ge (by linarith only [hpow_ge1])

/-- **Gallagher's log-free zero-density theorem**: there exist effective absolute constants
`C_ZD > 0`, `A_ZD > 0` such that for every modulus `N ≥ 1`, height `T ≥ 2`, and `0 ≤ σ ≤ 1`,
`∑_{χ mod N} ∑_{ρ ∈ zeroFinset T, σ ≤ Re ρ} zeroOrder ρ ≤ C_ZD * (N * T) ^ (A_ZD * (1 - σ))`. -/
theorem exists_logfree_zero_density :
    ∃ C_ZD A_ZD : ℝ, 0 < C_ZD ∧ 0 < A_ZD ∧
      ∀ (N : ℕ) [NeZero N] {T σ : ℝ}, 2 ≤ T → 0 ≤ σ → σ ≤ 1 →
        (∑ χ : DirichletCharacter ℂ N,
            ∑ ρ ∈ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => σ ≤ ρ.re),
              ((dirichletPrimLData χ).zeroOrder ρ : ℝ)) ≤
          C_ZD * ((N : ℝ) * T) ^ (A_ZD * (1 - σ)) := by
  classical
  obtain ⟨c₀, hc₀_pos, _, hLP⟩ := exists_landau_page_zero_free
  obtain ⟨C_tot, hCtot_pos, hTot⟩ := exists_total_zero_count_le
  obtain ⟨C_N, hCN_pos, hCN⟩ := StandardLData.exists_local_zero_count_le
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := StandardLData.exists_tsum_zeroOrder_div_one_add_sq_le
  obtain ⟨C_M, hCM_pos, hMertens⟩ := exists_sum_inv_primes_Icc_le
  obtain ⟨C_LS, hCLS_pos, hLS⟩ := exists_prime_hybrid_large_sieve_gaussian
  obtain ⟨B_M, A_mul, B_base, hBM1, hA2000, hBbase_gt2, hDetect⟩ :=
    exists_prime_window_turan_detect hc₀_pos
  -- Choose effective absolute constants `C_ZD, A_ZD`.
  set B_M' : ℝ := B_M + 1 / c₀
  set C_bin : ℝ := C_N * (60 + 1 / c₀)
  set C_mert : ℝ := C_M * (1 + Real.log 1200)
  set C_poly : ℝ := 16 * (1 / c₀) * B_M' * C_LS * (20 * (((A_mul : ℝ) + 1) * B_M')) ^ 4 * C_mert
  set C_nt : ℝ := 2 * C_bin * C_poly * (720 : ℝ) * 4 * B_base ^ 2
  set C_triv : ℝ := 2 * C_Z * Real.log 2
  set C_ZD : ℝ := max (max 1 (4 * C_tot)) (C_triv + C_nt)
  set A_ZD : ℝ := max 1000 (2 * B_M' * Real.log B_base + 1)
  have hlogB_pos : 0 < Real.log B_base := Real.log_pos (by linarith)
  have hC_ZD_pos : 0 < C_ZD := by
    have : (1 : ℝ) ≤ C_ZD := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hA_ZD_pos : 0 < A_ZD := by
    have : (1000 : ℝ) ≤ A_ZD := le_max_left _ _
    linarith
  refine ⟨C_ZD, A_ZD, hC_ZD_pos, hA_ZD_pos, ?_⟩
  intro N _ T σ hT hσ0 hσ1
  have hN1 : 1 ≤ N := NeZero.one_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hNT_ge2 : (2 : ℝ) ≤ (N : ℝ) * T := by
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
    nlinarith
  have hNT_pos : 0 < (N : ℝ) * T := by linarith
  set ℒ : ℝ := Real.log (N : ℝ) + Real.log T
  have hℒ_eq : ℒ = Real.log ((N : ℝ) * T) := (Real.log_mul hN_pos.ne' (by linarith)).symm
  have hℒ_ge : (1 / 2 : ℝ) ≤ ℒ := by
    rw [hℒ_eq]
    linarith [Real.log_le_log (by norm_num) hNT_ge2, Real.log_two_gt_d9]
  have hℒ_pos : 0 < ℒ := by linarith
  have hcard_char : (Finset.univ : Finset (DirichletCharacter ℂ N)).card = N.totient := by
    have h1 := DirichletCharacter.sum_characters_eq (R := ℂ) (1 : ZMod N)
    simp only [map_one, Finset.sum_const, nsmul_eq_mul, mul_one, ↓reduceIte] at h1
    exact_mod_cast h1
  -- Case 1: `1 - σ < c₀ / ℒ` (Landau–Page zero-free region: at most 1 simple zero).
  by_cases hcase1 : 1 - σ < c₀ / ℒ
  · obtain ⟨exc, hexc_spec, hexc_uniq⟩ := hLP N T hT
    have hsum_le1 :
        ∑ χ : DirichletCharacter ℂ N,
            ∑ ρ ∈ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => σ ≤ ρ.re),
              ((dirichletPrimLData χ).zeroOrder ρ : ℝ) ≤ 1 := by
      cases hexc : exc with
      | none =>
          have h0 : ∀ χ : DirichletCharacter ℂ N,
              ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => σ ≤ ρ.re) = ∅ := by
            intro χ; rw [Finset.filter_eq_empty_iff]
            intro ρ hρ hre
            obtain ⟨hρ0, hρim⟩ := ((dirichletPrimLData χ).mem_zeroFinset_iff T ρ).mp hρ
            obtain ⟨β₁, hsome, _⟩ := hexc_uniq χ ρ hρ0 hρim (by linarith)
            rw [hexc] at hsome; cases hsome
          simp [h0]
      | some p =>
          rcases p with ⟨χ₁, β₁⟩
          obtain ⟨_, _, _, _, _, hord1⟩ := hexc_spec χ₁ β₁ hexc
          have hother : ∀ χ : DirichletCharacter ℂ N, χ ≠ χ₁ →
              ∑ ρ ∈ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => σ ≤ ρ.re),
                ((dirichletPrimLData χ).zeroOrder ρ : ℝ) = 0 := by
            intro χ hne
            have hemp : ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => σ ≤ ρ.re) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro ρ hρ hre
              obtain ⟨hρ0, hρim⟩ := ((dirichletPrimLData χ).mem_zeroFinset_iff T ρ).mp hρ
              obtain ⟨β', hsome, _⟩ := hexc_uniq χ ρ hρ0 hρim (by linarith)
              rw [hexc] at hsome
              exact hne (Prod.mk.inj (Option.some.inj hsome)).1.symm
            simp [hemp]
          rw [Finset.sum_eq_single χ₁ (fun χ _ hne => hother χ hne)
            (fun h => absurd (Finset.mem_univ _) h)]
          have hsub : ((dirichletPrimLData χ₁).zeroFinset T).filter (fun ρ => σ ≤ ρ.re) ⊆
              {(β₁ : ℂ)} := by
            intro ρ hρ
            obtain ⟨hρZ, hre⟩ := Finset.mem_filter.mp hρ
            obtain ⟨hρ0, hρim⟩ := ((dirichletPrimLData χ₁).mem_zeroFinset_iff T ρ).mp hρZ
            obtain ⟨β', hsome, hρ_eq⟩ := hexc_uniq χ₁ ρ hρ0 hρim (by linarith)
            rw [hexc] at hsome
            have hβ_eq : β₁ = β' := (Prod.mk.inj (Option.some.inj hsome)).2
            exact Finset.mem_singleton.mpr (by rw [hρ_eq, hβ_eq])
          calc ∑ ρ ∈ ((dirichletPrimLData χ₁).zeroFinset T).filter (fun ρ => σ ≤ ρ.re),
                  ((dirichletPrimLData χ₁).zeroOrder ρ : ℝ)
              ≤ ∑ ρ ∈ ({(β₁ : ℂ)} : Finset ℂ), ((dirichletPrimLData χ₁).zeroOrder ρ : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
            _ = 1 := by simp [hord1]
    have hpow_ge1 : (1 : ℝ) ≤ ((N : ℝ) * T) ^ (A_ZD * (1 - σ)) :=
      Real.one_le_rpow (by linarith) (mul_nonneg hA_ZD_pos.le (by linarith))
    have hC1 : (1 : ℝ) ≤ C_ZD := (le_max_left _ _).trans (le_max_left _ _)
    nlinarith
  -- Case 2: `1 / 500 < 1 - σ` (trivial total zero count `≤ 4 * C_tot * (N * T)^2`).
  by_cases hcase2 : 1 / 500 < 1 - σ
  · have hchar_le : ∀ χ : DirichletCharacter ℂ N,
        ∑ ρ ∈ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => σ ≤ ρ.re),
            ((dirichletPrimLData χ).zeroOrder ρ : ℝ) ≤ 4 * C_tot * T * ℒ := by
      intro χ
      have h1 : ∑ ρ ∈ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => σ ≤ ρ.re),
            ((dirichletPrimLData χ).zeroOrder ρ : ℝ) ≤
          ∑ ρ ∈ (dirichletPrimLData χ).zeroFinset T, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Nat.cast_nonneg _
      have h2 := hTot (dirichletPrimLData χ) hT
      have hdeg : ((dirichletPrimLData χ).data.degree : ℝ) = 1 := by
        simp [dirichletPrimLData_degree]
      have hcond : Real.log ((dirichletPrimLData χ).data.conductor : ℕ) ≤ Real.log (N : ℝ) := by
        rw [dirichletPrimLData_conductor]
        exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
          (Nat.cast_le.mpr (Nat.le_of_dvd hN1 χ.conductor_dvd_level))
      have hlogT2 : Real.log (T + 2) ≤ 2 * Real.log T := by
        have : T + 2 ≤ T ^ 2 := by nlinarith
        calc Real.log (T + 2) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) this
          _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
      rw [hdeg, one_mul] at h2
      have h3 : Real.log ((dirichletPrimLData χ).data.conductor : ℕ) + Real.log (T + 2) ≤
        4 * ℒ := by
        dsimp only [ℒ]
        linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T),
          Real.log_nonneg (Nat.one_le_cast.mpr hN1)]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C_tot * T)
      linarith [h1, h2, h4]
    have hsum_le : ∑ χ : DirichletCharacter ℂ N,
          ∑ ρ ∈ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => σ ≤ ρ.re),
            ((dirichletPrimLData χ).zeroOrder ρ : ℝ) ≤ 4 * C_tot * ((N : ℝ) * T) ^ 2 := by
      have hℒ_le_NT : ℒ ≤ (N : ℝ) * T := by
        rw [hℒ_eq]; linarith [Real.log_le_sub_one_of_pos hNT_pos]
      have htot_le : (N.totient : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.totient_le N)
      calc _ ≤ ∑ _χ : DirichletCharacter ℂ N, 4 * C_tot * T * ℒ :=
            Finset.sum_le_sum fun χ _ => hchar_le χ
        _ = (N.totient : ℝ) * (4 * C_tot * T * ℒ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_char]
        _ ≤ (N : ℝ) * (4 * C_tot * T * ((N : ℝ) * T)) :=
            mul_le_mul htot_le (mul_le_mul_of_nonneg_left hℒ_le_NT (by positivity))
              (by positivity) hN_pos.le
        _ = 4 * C_tot * ((N : ℝ) * T) ^ 2 := by ring
    have hexp_ge2 : (2 : ℝ) ≤ A_ZD * (1 - σ) := by
      have hA1000 : (1000 : ℝ) ≤ A_ZD := le_max_left _ _
      nlinarith
    have hpow : ((N : ℝ) * T) ^ 2 ≤ ((N : ℝ) * T) ^ (A_ZD * (1 - σ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; exact hexp_ge2)
    have hC4 : 4 * C_tot ≤ C_ZD := (le_max_right _ _).trans (le_max_left _ _)
    exact hsum_le.trans (mul_le_mul hC4 hpow (by positivity) hC_ZD_pos.le)
  -- Case 3 (Main regime): `c₀ / ℒ ≤ 1 - σ ≤ 1 / 500`.
  push Not at hcase1 hcase2
  set lam : ℝ := (1 - σ) * ℒ
  set η : ℝ := 10 * (1 - σ)
  set M : ℕ := ⌈B_M * lam⌉₊
  set K : ℕ := A_mul * M
  set X₁ : ℝ := Real.exp ((K : ℝ) / (30 * η))
  set X₂ : ℝ := Real.exp (20 * ((K + M : ℕ) : ℝ) / η)
  set S : Finset ℕ := (Finset.Icc ⌈X₁⌉₊ ⌊X₂⌋₊).filter Nat.Prime
  have hlam_ge : c₀ ≤ lam := (div_le_iff₀ hℒ_pos).mp hcase1
  have hlam_pos : 0 < lam := lt_of_lt_of_le hc₀_pos hlam_ge
  have hη_pos : 0 < η := by dsimp only [η]; nlinarith [div_pos hc₀_pos hℒ_pos]
  have hη_le50 : η ≤ 1 / 50 := by dsimp only [η]; linarith
  have hηℒ : η * ℒ = 10 * lam := by dsimp only [η, lam]; ring
  have hM_ge1 : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
  have hM_le_lam : (M : ℝ) ≤ B_M' * lam := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ B_M * lam)).le
    have h2 : (1 : ℝ) ≤ (1 / c₀) * lam := by
      rw [one_div_mul_eq_div, one_le_div hc₀_pos]; exact hlam_ge
    dsimp only [M, B_M']; linarith
  have hM_ge_lam : lam ≤ (M : ℝ) := (by nlinarith : lam ≤ B_M * lam).trans (Nat.le_ceil _)
  -- Split off the trivial-pole neighborhood (`χ = 1 ∧ |ρ.im| ≤ 10 * η`).
  let Zall : DirichletCharacter ℂ N → Finset ℂ := fun χ =>
    ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => σ ≤ ρ.re)
  let Zmain : DirichletCharacter ℂ N → Finset ℂ := fun χ =>
    (Zall χ).filter (fun ρ => ¬ (χ = 1 ∧ |ρ.im| ≤ 10 * η))
  let Zpole : Finset ℂ := (Zall 1).filter (fun ρ => |ρ.im| ≤ 10 * η)
  have hsplit_pole :
      (∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ Zall χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ)) ≤
        C_triv +
        ∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ Zmain χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) := by
    have hpole_le : ∑ ρ ∈ Zpole,
      ((dirichletPrimLData (1 : DirichletCharacter ℂ N)).zeroOrder ρ : ℝ) ≤
        C_triv := by
      set L₁ := dirichletPrimLData (1 : DirichletCharacter ℂ N)
      obtain ⟨hs, htsum⟩ := hCZ L₁ 0
      have hcond1 : (L₁.data.conductor : ℕ) = 1 := by
        simp [L₁, dirichletPrimLData_conductor, DirichletCharacter.conductor_one]
      have hdeg1 : (L₁.data.degree : ℝ) = 1 := by simp [L₁, dirichletPrimLData_degree]
      rw [hcond1, hdeg1, Nat.cast_one, Real.log_one, zero_add, one_mul, abs_zero, zero_add] at htsum
      let F : Finset (MeromorphicOn.divisor L₁.data.entireCompletion Set.univ).support :=
        Zpole.attach.image fun ⟨ρ, hρ⟩ =>
          ⟨ρ, by
            have h0 := ((L₁.mem_zeroFinset_iff T ρ).mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1).1
            have ho := (L₁.zeroOrder_ne_zero_iff ρ).mpr h0
            rw [Function.mem_support]; intro hd; simp [StandardLData.zeroOrder_eq_toNat, hd] at ho⟩
      have hpt_pole : ∀ ρ ∈ Zpole, (L₁.zeroOrder ρ : ℝ) ≤
          2 * ((L₁.zeroOrder ρ : ℝ) / (1 + (0 - ρ.im) ^ 2)) := by
        intro ρ hρ
        have him : |ρ.im| ≤ 10 * η := (Finset.mem_filter.mp hρ).2
        have hsq : ρ.im ^ 2 ≤ 1 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg ρ.im) (him.trans (by linarith : 10 * η ≤ 1)) 2
          rwa [sq_abs, one_pow] at h1
        rw [zero_sub, neg_sq, mul_div_assoc', le_div_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) (L₁.zeroOrder ρ)]
      calc ∑ ρ ∈ Zpole, (L₁.zeroOrder ρ : ℝ)
          ≤ ∑ ρ ∈ Zpole, 2 * ((L₁.zeroOrder ρ : ℝ) / (1 + (0 - ρ.im) ^ 2)) :=
            Finset.sum_le_sum hpt_pole
        _ = 2 * ∑ ρ ∈ F, (L₁.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2) := by
            rw [← Finset.mul_sum]; congr 1
            dsimp only [F]
            rw [Finset.sum_image (fun a _ b _ h => Subtype.ext (Subtype.mk.inj h))]
            exact (Finset.sum_attach Zpole
              (fun ρ => (L₁.zeroOrder ρ : ℝ) / (1 + (0 - ρ.im) ^ 2))).symm
        _ ≤ 2 * (C_Z * Real.log 2) :=
            mul_le_mul_of_nonneg_left
              ((hs.sum_le_tsum F (fun _ _ => by positivity)).trans htsum) (by norm_num)
        _ = C_triv := by dsimp only [C_triv]; ring
    have hdiff_eq : ∀ χ : DirichletCharacter ℂ N,
        ∑ ρ ∈ Zall χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) =
          (∑ ρ ∈ Zmain χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ)) +
            if χ = 1 then ∑ ρ ∈ Zpole,
              ((dirichletPrimLData (1 : DirichletCharacter ℂ N)).zeroOrder ρ : ℝ)
            else 0 := by
      intro χ
      by_cases hχ1 : χ = 1
      · subst hχ1
        simp only [↓reduceIte]
        have h1 := (Finset.sum_filter_add_sum_filter_not (Zall 1) (fun ρ => |ρ.im| ≤ 10 * η)
          (fun ρ => ((dirichletPrimLData (1 : DirichletCharacter ℂ N)).zeroOrder ρ : ℝ))).symm
        have hmain1 : Zmain 1 = (Zall 1).filter (fun ρ => ¬ |ρ.im| ≤ 10 * η) := by
          ext ρ; simp [Zmain]
        rw [hmain1, add_comm]; exact h1
      · simp only [hχ1, ↓reduceIte, add_zero]
        have hmain_eq : Zmain χ = Zall χ := by
          ext ρ; simp [Zmain, hχ1]
        rw [hmain_eq]
    simp_rw [hdiff_eq]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    linarith
  -- Bin `[-T, T]` into `η`-strips and split into even/odd bin indices.
  set J_num : ℕ := ⌈2 * T / η⌉₊ + 1
  let inBin : ℕ → ℂ → Prop := fun j ρ =>
    -T + (j : ℝ) * η ≤ ρ.im ∧ ρ.im < -T + ((j + 1 : ℕ) : ℝ) * η
  let Zbin : DirichletCharacter ℂ N → ℕ → Finset ℂ := fun χ j =>
    (Zmain χ).filter (fun ρ => inBin j ρ)
  have hbin_cover : ∀ χ : DirichletCharacter ℂ N,
    Zmain χ ⊆ (Finset.range J_num).biUnion (Zbin χ) := by
    intro χ ρ hρ
    have him : |ρ.im| ≤ T :=
      ((dirichletPrimLData χ).mem_zeroFinset_iff T ρ).mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1 |>.2
    have hnn : 0 ≤ (ρ.im + T) / η := div_nonneg (by linarith [(abs_le.mp him).1]) hη_pos.le
    set j : ℕ := ⌊(ρ.im + T) / η⌋₊
    have hj_lt : j < J_num := by
      have h1 : (ρ.im + T) / η ≤ 2 * T / η :=
        div_le_div_of_nonneg_right (by linarith [(abs_le.mp him).2]) hη_pos.le
      have h2 : j ≤ ⌈2 * T / η⌉₊ := (Nat.floor_mono h1).trans (Nat.floor_le_ceil _)
      dsimp only [J_num]; omega
    have hlo : -T + (j : ℝ) * η ≤ ρ.im := by
      have := (le_div_iff₀ hη_pos).mp (Nat.floor_le hnn); linarith
    have hhi : ρ.im < -T + ((j + 1 : ℕ) : ℝ) * η := by
      have := (div_lt_iff₀ hη_pos).mp (Nat.lt_floor_add_one ((ρ.im + T) / η))
      push_cast; linarith
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_filter.mpr ⟨hρ, hlo, hhi⟩⟩
  -- Bound multiplicity inside every nonempty bin by `C_bin * lam`.
  have hbin_mult : ∀ (χ : DirichletCharacter ℂ N) (j : ℕ),
      ∑ ρ ∈ Zbin χ j, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) ≤
        if (Zbin χ j).Nonempty then C_bin * lam else 0 :=
    fun χ j => linnik_bin_mult_le hCN_pos hc₀_pos hT hη_pos hη_le50 rfl rfl hlam_ge hηℒ hCN χ j
  -- Count active even-indexed and odd-indexed bins using Turán + Sobolev + Gaussian Large Sieve!
  let activeBins : ℕ → DirichletCharacter ℂ N → Finset ℕ := fun par χ =>
    (Finset.range J_num).filter fun j => j % 2 = par ∧ (Zbin χ j).Nonempty
  -- Verify Large Sieve preconditions for `S` at height `2 * T`.
  have hX₁_ge : ((N : ℝ) * (2 * T)) ^ 3 ≤ X₁ := by
    have hK_ge : 2000 * lam ≤ (K : ℝ) := by
      have h1 : (2000 : ℝ) ≤ (A_mul : ℝ) := by exact_mod_cast hA2000
      calc 2000 * lam ≤ (A_mul : ℝ) * (M : ℝ) :=
            mul_le_mul h1 hM_ge_lam hlam_pos.le (by positivity)
        _ = (K : ℝ) := by dsimp only [K]; push_cast; rfl
    have hexp_ge : 6 * ℒ ≤ (K : ℝ) / (30 * η) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul : 6 * ℒ * (30 * η) = 1800 * lam := by linear_combination 180 * hηℒ
      linarith only [hmul, hK_ge, hlam_pos]
    have hpow_le : ((N : ℝ) * (2 * T)) ^ 3 ≤ ((N : ℝ) * T) ^ 6 := by
      have h8 : (8 : ℝ) ≤ ((N : ℝ) * T) ^ 3 :=
        (by norm_num : (8 : ℝ) = 2 ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) hNT_ge2 3)
      calc ((N : ℝ) * (2 * T)) ^ 3 = 8 * ((N : ℝ) * T) ^ 3 := by ring
        _ ≤ ((N : ℝ) * T) ^ 3 * ((N : ℝ) * T) ^ 3 := mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = ((N : ℝ) * T) ^ 6 := by ring
    calc ((N : ℝ) * (2 * T)) ^ 3 ≤ ((N : ℝ) * T) ^ 6 := hpow_le
      _ = Real.exp (6 * ℒ) := by
          rw [hℒ_eq, show (6 : ℝ) * Real.log ((N : ℝ) * T) = ((6 : ℕ) : ℝ) * Real.log ((N : ℝ) * T)
            by norm_num, Real.exp_nat_mul, Real.exp_log hNT_pos]
      _ ≤ X₁ := Real.exp_le_exp.mpr hexp_ge
  have hX₁_ge4 : (4 : ℝ) ≤ X₁ := by
    have hge4 : (4 : ℝ) ≤ (N : ℝ) * (2 * T) := by linarith only [hNT_ge2]
    have h1 : (4 : ℝ) ≤ ((N : ℝ) * (2 * T)) ^ 3 :=
      (by norm_num : (4 : ℝ) ≤ 4 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hge4 3)
    linarith only [h1, hX₁_ge]
  have hX₁_le_X₂ : X₁ ≤ X₂ := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ (by positivity) hη_pos]
    push_cast
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith only [hη_pos, hK_nn, hM_nn]
  have hS_spec : ∀ p ∈ S, p.Prime ∧ X₁ ≤ (p : ℝ) ∧ Nat.Coprime p N := by
    intro p hp
    obtain ⟨hpIcc, hp_p⟩ := Finset.mem_filter.mp hp
    have hp_ge : X₁ ≤ (p : ℝ) :=
      (Nat.le_ceil X₁).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hpIcc).1)
    have hp_gt_N : (N : ℝ) < (p : ℝ) := by
      have hNlt : (N : ℝ) < (N : ℝ) * (2 * T) := by
        have h2T : (1 : ℝ) < 2 * T := by linarith only [hT]
        calc (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
          _ < (N : ℝ) * (2 * T) := mul_lt_mul_of_pos_left h2T hN_pos
      have hpow1 : (N : ℝ) * (2 * T) ≤ ((N : ℝ) * (2 * T)) ^ 3 :=
        le_self_pow₀ (by linarith only [hNT_ge2]) (by omega)
      linarith only [hNlt, hpow1, hX₁_ge, hp_ge]
    have hp_cop : Nat.Coprime p N := hp_p.coprime_iff_not_dvd.mpr fun hdvd => by
      have : (p : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hN1 hdvd)
      linarith only [this, hp_gt_N]
    exact ⟨hp_p, hp_ge, hp_cop⟩
  have hS_pos : ∀ p ∈ S, 0 < p := fun p hp => (hS_spec p hp).1.pos
  -- Bound `∑_{p ∈ S} p⁻¹ ≤ C_mert`.
  have hMert_S : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ C_mert := by
    have h1 := hMertens hX₁_ge4 hX₁_le_X₂
    have hratio : Real.log X₂ / Real.log X₁ ≤ 1200 := by
      rw [Real.log_exp, Real.log_exp]
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hM_ge1)
      have hdiv : (20 * ((K + M : ℕ) : ℝ) / η) / ((K : ℝ) / (30 * η)) =
          600 * (((K : ℝ) + (M : ℝ)) / (K : ℝ)) := by
        push_cast; field_simp [hη_pos.ne', hK_pos.ne']; ring
      rw [hdiv]
      have hMK : (M : ℝ) ≤ (K : ℝ) := by
        have hA1 : (1 : ℝ) ≤ (A_mul : ℝ) := by exact_mod_cast (by omega : 1 ≤ A_mul)
        calc (M : ℝ) = 1 * (M : ℝ) := (one_mul _).symm
          _ ≤ (A_mul : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_right hA1 (Nat.cast_nonneg M)
          _ = (K : ℝ) := by dsimp only [K]; push_cast; rfl
      have hrat2 : ((K : ℝ) + (M : ℝ)) / (K : ℝ) ≤ 2 :=
        (div_le_iff₀ hK_pos).mpr (by linarith only [hMK])
      linarith only [hrat2]
    have hlog_le : Real.log (Real.log X₂ / Real.log X₁) ≤ Real.log 1200 :=
      Real.log_le_log (div_pos (Real.log_pos (by linarith only [hX₁_ge4, hX₁_le_X₂]))
        (Real.log_pos (by linarith only [hX₁_ge4]))) hratio
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hlog_le]) hCM_pos.le)
  -- Bound the sum over `χ` of active bins for a fixed parity `par ∈ {0, 1}`.
  have hpar_bound : ∀ par : ℕ,
      (∑ χ : DirichletCharacter ℂ N, ((activeBins par χ).card : ℝ)) ≤
        C_poly * lam ^ 5 * (4 * B_base ^ (2 * M)) := by
    intro par
    let c0 : ℕ → ℕ → ℂ := fun k p => densityPrimeCoeff η k p
    let c1 : ℕ → ℕ → ℂ := fun k p => ((η : ℝ) : ℂ) * (-(Real.log (p : ℝ) : ℂ) * I * c0 k p)
    have hcoeff_bd : ∀ k ∈ Finset.Icc K (K + M - 1),
        (∑ p ∈ S, (p : ℝ) * ‖c0 k p‖ ^ 2) + (∑ p ∈ S, (p : ℝ) * ‖c1 k p‖ ^ 2) ≤
          2 * (20 * (((A_mul : ℝ) + 1) * B_M') * lam) ^ 4 * C_mert :=
      fun _ _ => linnik_coeff_sum_le hc₀_pos hη_pos hlam_ge hA2000 (by dsimp only [B_M']; linarith)
        hM_le_lam rfl rfl
        (fun p hp => ⟨(hS_spec p hp).1,
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans
            (Nat.floor_le (Real.exp_pos _).le)⟩)
        hMert_S
    -- For each `χ` and active bin `j ∈ activeBins par χ`, pick representative `ρ_{χ,j}` and apply
    -- Turán detection + Sobolev + disjoint-interval integration.
    have hchar_int_ge : ∀ χ : DirichletCharacter ℂ N,
        ((activeBins par χ).card : ℝ) * ((2 * B_base ^ M)⁻¹) ^ 2 ≤
          (4 / η) * ∑ k ∈ Finset.Icc K (K + M - 1),
            ((∫ u : ℝ, Real.exp (-u ^ 2 / (4 * (2 * T) ^ 2)) *
                ‖∑ p ∈ S, c0 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) +
              ∫ u : ℝ, Real.exp (-u ^ 2 / (4 * (2 * T) ^ 2)) *
                ‖∑ p ∈ S, c1 k p * χ p * (p : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) :=
      fun χ => linnik_char_active_bins_int_ge hT hη_pos hη_le50 hBbase_gt2 hS_pos χ
        (hDetect hT hcase1 hcase2 χ)
    -- Sum over all `χ : DirichletCharacter ℂ N` and apply
    -- `exists_prime_hybrid_large_sieve_gaussian` via `linnik_parity_active_bins_le`.
    have hBM'_pos : 0 < B_M' := by dsimp only [B_M']; positivity
    have hCmert_nn : 0 ≤ C_mert := by
      dsimp only [C_mert]
      exact mul_nonneg hCM_pos.le (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1200)])
    exact linnik_parity_active_bins_le (A_mul := A_mul) (M := M) (K := K) (S := S)
      (activeBins := activeBins par) hc₀_pos hCLS_pos hBM'_pos hCmert_nn hBbase_gt2 hT hNT_ge2
      hlam_ge hη_pos (by rwa [← hℒ_eq]) hM_ge1 hM_le_lam hX₁_ge (Real.exp_pos _) hS_spec hLS
      c0 c1 hcoeff_bd hchar_int_ge
  -- Assemble even + odd bins and convert `lam^6 * B_base^(2 * M)` into `(N * T)^(A_ZD * (1 - σ))`!
  have hCmert_nn : 0 ≤ C_mert := by
    dsimp only [C_mert]
    exact mul_nonneg hCM_pos.le (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1200)])
  have hBM'_nn : 0 ≤ B_M' := by
    dsimp only [B_M']
    have : 0 < 1 / c₀ := div_pos one_pos hc₀_pos
    linarith only [hBM1, this]
  have hCpoly_nn : 0 ≤ C_poly := by
    dsimp only [C_poly]
    have h1 : 0 ≤ 16 * (1 / c₀) * B_M' * C_LS :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg zero_le_one hc₀_pos.le))
        hBM'_nn) hCLS_pos.le
    have h2 : 0 ≤ (20 * (((A_mul : ℝ) + 1) * B_M')) ^ 4 :=
      pow_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (add_nonneg (Nat.cast_nonneg A_mul) zero_le_one) hBM'_nn)) 4
    exact mul_nonneg (mul_nonneg h1 h2) hCmert_nn
  have hCbin_nn : 0 ≤ C_bin := by
    dsimp only [C_bin]
    exact mul_nonneg hCN_pos.le (by linarith only [div_pos one_pos hc₀_pos])
  have htriv_nn : 0 ≤ C_triv := by
    dsimp only [C_triv]
    exact mul_nonneg (mul_nonneg (by norm_num) hCZ_pos.le) (Real.log_nonneg (by norm_num))
  exact linnik_assemble_zero_density N Zall Zmain Zbin activeBins
    (fun _ _ => rfl) hNT_ge2 hℒ_eq rfl hlam_pos hσ1 hBbase_gt2
    (hM_le_lam.trans (by linarith)) hA_ZD_pos
    (le_max_right _ _) (le_max_right _ _) rfl hCbin_nn hCpoly_nn htriv_nn
    hsplit_pole hbin_cover hbin_mult hpar_bound

end Papers.arxiv_2202_07961

end
