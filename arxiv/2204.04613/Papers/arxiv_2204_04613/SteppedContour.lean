module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, "On an exponential sum related
   to the M\"{o}bius function", arXiv:2204.04613 (v2), https://arxiv.org/abs/2204.04613.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.DensityHypothesis
public import Papers.arxiv_2204_04613.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LFunctions.DirichletReciprocal
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Papers.arxiv_2204_04613.MoebiusPerron

/-!
# Ramachandra–Hoheisel Stepped-Contour Bound for Twisted Möbius Sums (`arXiv:2204.04613v2`)

This module establishes the uniform Ramachandra–Hoheisel stepped-contour upper bound for the
Dirichlet-character-twisted Möbius partial sums `moebiusCharSum (N : ℝ) ψ` (`1 ≤ N ≤ ⌊y_max⌋₊`,
`y_max ≥ 8`) in terms of the critical-strip zero-density finset
`DirichletCharacter.zeroDensityFinset` and multiplicities `DirichletCharacter.zeroDensityOrder`.
Together with finite Abel partial summation and dyadic zero-density integration in
`MaierSankaranarayanan.lean`, this proves Lemma 2.1 of Wei Zhang's paper (`arXiv:2204.04613v2`),
originally due to H. Maier and A. Sankaranarayanan (*Hardy–Ramanujan J.* 28 (2005), 10–29,
Lemma 2.5).

## Main declarations

* `Papers.«arxiv-2204.04613».exists_norm_moebiusCharSum_le_zeroDensityFinset`: uniform
  stepped-contour bound on `‖moebiusCharSum (N : ℝ) ψ‖` for all `1 ≤ N ≤ ⌊y_max⌋₊` (`y_max ≥ 8`),
  with an `N`-independent right-hand side controlled by `DirichletCharacter.zeroDensityFinset ψ θ H`
  at height `H = (⌊y_max ^ 3 / 4⌋₊ : ℝ) + 6`.

## Source correspondence

* `main.tex` (`arXiv:2204.04613v2`, Section 2, Lemma 2.1; H. Maier and A. Sankaranarayanan,
  *Hardy–Ramanujan J.* 28 (2005), 10–29, Lemma 2.5): contour-shifting step reducing twisted
  Möbius partial sums to critical-strip zero counts of Dirichlet $L$-functions.
-/

public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

namespace Papers.arxiv_2204_04613

/-! ### Section 1: Perron contour integrand, holomorphy, and half-plane bound -/

private noncomputable def perronContourIntegrand {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (y : ℝ) (s : ℂ) : ℂ :=
  DirichletCharacter.invLFunction ψ s * (y : ℂ) ^ s / s

private lemma norm_invLFunction_le_one_add_inv {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖DirichletCharacter.invLFunction ψ s‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [DirichletCharacter.invLFunction_eq_inv_of_one_lt_re ψ hs,
    ← LSeries_moebius_mul_dirichletCharacter_eq_inv ψ hs]
  set f : ℕ → ℂ := fun n ↦ (ArithmeticFunction.moebius n : ℂ) * ψ n
  have hsum : Summable (fun n : ℕ ↦ LSeries.term f s n) :=
    LSeriesSummable_moebius_mul_dirichletCharacter ψ hs
  have hshift : Summable (fun n : ℕ ↦ LSeries.term f s (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hle_zeta : ‖LSeries f s‖ ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) := by
    rw [LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
    refine (norm_tsum_le_tsum_norm hshift.norm).trans ?_
    refine hshift.norm.tsum_le_tsum (fun n ↦ ?_)
      (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs).summable
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast, Real.rpow_neg hn.le, ← one_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    dsimp only [f]
    rw [norm_mul, Complex.norm_intCast]
    have hμ : |(ArithmeticFunction.moebius (n + 1) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n + 1)
    exact (mul_le_mul hμ (ψ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hzeta_eq : ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) = (riemannZeta (s.re : ℂ)).re :=
    (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs).tsum_eq
  have hzeta_le : (riemannZeta (s.re : ℂ)).re ≤ 1 + 1 / (s.re - 1) :=
    (Complex.re_le_norm (riemannZeta (s.re : ℂ))).trans
      (RiemannZeta.norm_riemannZeta_le_one_add_inv (by simpa using hs))
  linarith

private lemma differentiableAt_perronContourIntegrand {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) {y : ℝ} (hy : 0 < y) {s : ℂ} (hs_re : 0 < s.re)
    (hzero : (ψ = 1 ∧ s = 1) ∨ ψ.LFunction s ≠ 0) :
    DifferentiableAt ℂ (perronContourIntegrand ψ y) s := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_re
  exact ((DirichletCharacter.differentiableAt_invLFunction ψ hzero).mul
    (differentiableAt_id.const_cpow (Or.inl hy0))).div differentiableAt_id hs0

/-! ### Section 2: Local zero finsets and local zero abscissae -/

private noncomputable def localZeroFinset {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (θ H : ℝ) (k : ℤ) : Finset ℂ :=
  (DirichletCharacter.zeroDensityFinset ψ θ H).filter
    (fun ρ ↦ |ρ.im - ((k : ℝ) + 1 / 2)| ≤ 9 / 2)

private noncomputable def localZeroAbscissa {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (θ H : ℝ) (k : ℤ) : ℝ :=
  if h : (localZeroFinset ψ θ H k).Nonempty then
    (localZeroFinset ψ θ H k).sup' h Complex.re
  else θ

private lemma le_localZeroAbscissa {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (θ H : ℝ) (k : ℤ) :
    θ ≤ localZeroAbscissa ψ θ H k := by
  dsimp only [localZeroAbscissa]
  split_ifs with h
  · obtain ⟨ρ, hρ⟩ := h
    have hθ : θ ≤ ρ.re :=
      (DirichletCharacter.mem_zeroDensityFinset.mp (Finset.mem_filter.mp hρ).1).2.2.2.1
    exact hθ.trans (Finset.le_sup' Complex.re hρ)
  · exact le_rfl

private lemma localZeroAbscissa_lt_one {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {θ : ℝ} (hθ : θ < 1) (H : ℝ) (k : ℤ) :
    localZeroAbscissa ψ θ H k < 1 := by
  dsimp only [localZeroAbscissa]
  split_ifs with h
  · rw [Finset.sup'_lt_iff]
    intro ρ hρ
    exact (DirichletCharacter.mem_zeroDensityFinset.mp (Finset.mem_filter.mp hρ).1).2.2.1
  · exact hθ

private lemma zeroFree_of_dist_midpoint_le_half {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) {θ H t₀ : ℝ} {k : ℤ} (hθ0 : 0 < θ)
    (ht_mid : |t₀ - ((k : ℝ) + 1 / 2)| ≤ 1 / 2) (htH : |t₀| + 4 ≤ H)
    {ρ : ℂ} (hL : ψ.LFunction ρ = 0) (hlo : localZeroAbscissa ψ θ H k < ρ.re)
    (hhi : ρ.re < 1) (him : |ρ.im - t₀| ≤ 4) : False := by
  have hθ_re : θ ≤ ρ.re := (le_localZeroAbscissa ψ θ H k).trans hlo.le
  have him_H : |ρ.im| ≤ H := by linarith [abs_sub_abs_le_abs_sub ρ.im t₀]
  have hmem_zf : ρ ∈ DirichletCharacter.zeroDensityFinset ψ θ H :=
    DirichletCharacter.mem_zeroDensityFinset.mpr ⟨hL, hθ0.trans_le hθ_re, hhi, hθ_re, him_H⟩
  have him_mid : |ρ.im - ((k : ℝ) + 1 / 2)| ≤ 9 / 2 := by
    have htri := abs_add_le (ρ.im - t₀) (t₀ - ((k : ℝ) + 1 / 2))
    rw [sub_add_sub_cancel] at htri
    linarith
  have hmem_loc : ρ ∈ localZeroFinset ψ θ H k := Finset.mem_filter.mpr ⟨hmem_zf, him_mid⟩
  have hne : (localZeroFinset ψ θ H k).Nonempty := ⟨ρ, hmem_loc⟩
  have hle : ρ.re ≤ localZeroAbscissa ψ θ H k := by
    dsimp only [localZeroAbscissa]
    rw [dite_eq_left hne]
    exact Finset.le_sup' Complex.re hmem_loc
  linarith

/-! ### Section 3: Stepped-rectangle Cauchy integral telescoping -/

private lemma uIcc_subset_union_uIcc (a b c : ℝ) :
    Set.uIcc a b ⊆ Set.uIcc a c ∪ Set.uIcc b c := by
  intro x hx
  simp only [Set.uIcc, Set.mem_Icc, Set.mem_union] at hx ⊢
  rcases le_total x c with hxc | hcx
  · rcases min_cases a b with ⟨heq, _⟩ | ⟨heq, _⟩
    · left; rw [heq] at hx
      exact ⟨(min_le_left a c).trans hx.1, hxc.trans (le_max_right a c)⟩
    · right; rw [heq] at hx
      exact ⟨(min_le_left b c).trans hx.1, hxc.trans (le_max_right b c)⟩
  · rcases max_cases a b with ⟨heq, _⟩ | ⟨heq, _⟩
    · left; rw [heq] at hx
      exact ⟨(min_le_right a c).trans hcx, hx.2.trans (le_max_left a c)⟩
    · right; rw [heq] at hx
      exact ⟨(min_le_right b c).trans hcx, hx.2.trans (le_max_left b c)⟩

private lemma stepped_rectangle_telescoping {f : ℂ → ℂ} {c t₀ : ℝ} {σ_seq : ℕ → ℝ} {M : ℕ}
    (hM : 1 ≤ M)
    (hdiff : ∀ j < M, ∀ s ∈ Set.uIcc (σ_seq j) c ×ℂ
      Set.uIcc (t₀ + (j : ℝ)) (t₀ + ((j + 1 : ℕ) : ℝ)), DifferentiableAt ℂ f s) :
    I * (∫ t in t₀..(t₀ + (M : ℝ)), f ((c : ℂ) + (t : ℂ) * I)) =
      (∑ j ∈ Finset.range M,
        I * ∫ t in (t₀ + (j : ℝ))..(t₀ + ((j + 1 : ℕ) : ℝ)),
          f ((σ_seq j : ℂ) + (t : ℂ) * I)) +
      (∑ j ∈ Finset.range (M - 1),
        ∫ x in (σ_seq j)..(σ_seq (j + 1)),
          f ((x : ℂ) + ((t₀ + ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)) +
      (∫ x in (σ_seq (M - 1))..c, f ((x : ℂ) + ((t₀ + (M : ℝ) : ℝ) : ℂ) * I)) -
      (∫ x in (σ_seq 0)..c, f ((x : ℂ) + (t₀ : ℂ) * I)) := by
  have hrect : ∀ j < M,
      I * (∫ t in (t₀ + (j : ℝ))..(t₀ + ((j + 1 : ℕ) : ℝ)), f ((c : ℂ) + (t : ℂ) * I)) =
        I * (∫ t in (t₀ + (j : ℝ))..(t₀ + ((j + 1 : ℕ) : ℝ)),
          f ((σ_seq j : ℂ) + (t : ℂ) * I)) +
        (∫ x in (σ_seq j)..c, f ((x : ℂ) + ((t₀ + ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)) -
        (∫ x in (σ_seq j)..c, f ((x : ℂ) + ((t₀ + (j : ℝ) : ℝ) : ℂ) * I)) := by
    intro j hj
    set z : ℂ := (σ_seq j : ℂ) + ((t₀ + (j : ℝ) : ℝ) : ℂ) * I
    set w : ℂ := (c : ℂ) + ((t₀ + ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I
    have hz_re : z.re = σ_seq j := by simp [z]
    have hz_im : z.im = t₀ + (j : ℝ) := by simp [z]
    have hw_re : w.re = c := by simp [w]
    have hw_im : w.im = t₀ + ((j + 1 : ℕ) : ℝ) := by simp [w]
    have hH : DifferentiableOn ℂ f (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
      rw [hz_re, hw_re, hz_im, hw_im]
      exact fun s hs ↦ (hdiff j hj s hs).differentiableWithinAt
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w hH
    simp only [hz_re, hw_re, hz_im, hw_im, smul_eq_mul] at hcauchy
    linear_combination hcauchy
  have hvert_sum :
      (∑ j ∈ Finset.range M,
        ∫ t in (t₀ + (j : ℝ))..(t₀ + ((j + 1 : ℕ) : ℝ)), f ((c : ℂ) + (t : ℂ) * I)) =
        ∫ t in t₀..(t₀ + (M : ℝ)), f ((c : ℂ) + (t : ℂ) * I) := by
    have ha0 : t₀ + ((0 : ℕ) : ℝ) = t₀ := by simp
    have hpath_cont : Continuous (fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * I) := by fun_prop
    simpa only [ha0] using intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ ↦ t₀ + (j : ℝ)) (n := M)
      (f := fun t : ℝ ↦ f ((c : ℂ) + (t : ℂ) * I)) fun j hj ↦ by
        refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
        have hmem : (c : ℂ) + (t : ℂ) * I ∈
            Set.uIcc (σ_seq j) c ×ℂ Set.uIcc (t₀ + (j : ℝ)) (t₀ + ((j + 1 : ℕ) : ℝ)) :=
          ⟨by simp [Set.right_mem_uIcc], by simpa using ht⟩
        exact ((hdiff j hj _ hmem).continuousAt.comp (x := t)
          hpath_cont.continuousAt).continuousWithinAt
  rw [← hvert_sum, Finset.mul_sum]
  have hsum_tel : ∀ m : ℕ, 1 ≤ m → m ≤ M →
      (∑ j ∈ Finset.range m,
        I * ∫ t in (t₀ + (j : ℝ))..(t₀ + ((j + 1 : ℕ) : ℝ)), f ((c : ℂ) + (t : ℂ) * I)) =
      (∑ j ∈ Finset.range m,
        I * ∫ t in (t₀ + (j : ℝ))..(t₀ + ((j + 1 : ℕ) : ℝ)),
          f ((σ_seq j : ℂ) + (t : ℂ) * I)) +
      (∑ j ∈ Finset.range (m - 1),
        ∫ x in (σ_seq j)..(σ_seq (j + 1)),
          f ((x : ℂ) + ((t₀ + ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)) +
      (∫ x in (σ_seq (m - 1))..c, f ((x : ℂ) + ((t₀ + (m : ℝ) : ℝ) : ℂ) * I)) -
      (∫ x in (σ_seq 0)..c, f ((x : ℂ) + (t₀ : ℂ) * I)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro h1M
      simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, Finset.range_zero,
        Finset.sum_empty, add_zero]
      have h0 := hrect 0 h1M
      simpa only [Nat.cast_zero, add_zero, zero_add, Nat.cast_one] using h0
    | succ k hk ih =>
      intro hkM
      have hk_sub : k + 1 - 1 = k := by omega
      have hk_pred : k - 1 + 1 = k := by omega
      set tm : ℝ := t₀ + (k : ℝ)
      set g : ℝ → ℂ := fun x ↦ f ((x : ℂ) + (tm : ℂ) * I)
      have hlin_cont : Continuous (fun y : ℝ ↦ (y : ℂ) + (tm : ℂ) * I) := by fun_prop
      have hg_cont : ∀ x ∈ Set.uIcc (σ_seq (k - 1)) c ∪ Set.uIcc (σ_seq k) c,
          ContinuousAt g x := by
        rintro x (hx1 | hx2)
        · have hmem : (x : ℂ) + (tm : ℂ) * I ∈
              Set.uIcc (σ_seq (k - 1)) c ×ℂ
                Set.uIcc (t₀ + ((k - 1 : ℕ) : ℝ)) (t₀ + ((k - 1 + 1 : ℕ) : ℝ)) := by
            refine ⟨by simpa using hx1, ?_⟩
            rw [hk_pred]
            change ((x : ℂ) + (tm : ℂ) * I).im ∈ Set.uIcc (t₀ + ((k - 1 : ℕ) : ℝ)) tm
            simp [Set.right_mem_uIcc]
          exact (hdiff (k - 1) (by omega) _ hmem).continuousAt.comp (x := x) hlin_cont.continuousAt
        · have hmem : (x : ℂ) + (tm : ℂ) * I ∈
              Set.uIcc (σ_seq k) c ×ℂ Set.uIcc (t₀ + (k : ℝ)) (t₀ + ((k + 1 : ℕ) : ℝ)) := by
            refine ⟨by simpa using hx2, ?_⟩
            change ((x : ℂ) + (tm : ℂ) * I).im ∈ Set.uIcc tm (t₀ + ((k + 1 : ℕ) : ℝ))
            simp [Set.left_mem_uIcc]
          exact (hdiff k hkM _ hmem).continuousAt.comp (x := x) hlin_cont.continuousAt
      have hint1 : IntervalIntegrable g volume (σ_seq (k - 1)) (σ_seq k) :=
        ContinuousOn.intervalIntegrable fun x hx ↦
          (hg_cont x (uIcc_subset_union_uIcc _ _ _ hx)).continuousWithinAt
      have hint2 : IntervalIntegrable g volume (σ_seq k) c :=
        ContinuousOn.intervalIntegrable fun x hx ↦
          (hg_cont x (Or.inr hx)).continuousWithinAt
      have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have hsum_H : (∑ j ∈ Finset.range k,
          ∫ x in (σ_seq j)..(σ_seq (j + 1)),
            f ((x : ℂ) + ((t₀ + ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)) =
          (∑ j ∈ Finset.range (k - 1),
            ∫ x in (σ_seq j)..(σ_seq (j + 1)),
              f ((x : ℂ) + ((t₀ + ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)) +
          ∫ x in (σ_seq (k - 1))..(σ_seq k), g x := by
        conv_lhs => rw [← hk_pred]
        rw [Finset.sum_range_succ]
        simp only [hk_pred, g, tm]
      rw [Finset.sum_range_succ, ih (by omega), hrect k hkM, Finset.sum_range_succ, hk_sub, hsum_H]
      dsimp only [g, tm] at hadj ⊢
      linear_combination -hadj
  exact hsum_tel M hM le_rfl

/-! ### Section 4: Harmonic, fiberwise, and contour-edge norm bounds -/

private lemma sum_inv_abs_midpoint_le (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K),
        (1 : ℝ) / (|(((-(K : ℤ) + (j : ℤ) : ℤ) : ℝ) + 1 / 2)| + 1) ≤
      2 * (1 + Real.log (K : ℝ)) := by
  have hharm : ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (K : ℝ) := by
    have h := harmonic_le_one_add_log K
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
    exact (Finset.sum_congr rfl fun _ _ ↦ by simp [one_div]).le.trans h
  have h2K : 2 * K = K + K := Nat.two_mul K
  rw [h2K, Finset.sum_range_add]
  have hleft : ∑ j ∈ Finset.range K,
      (1 : ℝ) / (|(((-(K : ℤ) + (j : ℤ) : ℤ) : ℝ) + 1 / 2)| + 1) ≤
      ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) := by
    have hbij : ∑ j ∈ Finset.range K, (1 : ℝ) / ((K - j : ℕ) : ℝ) =
        ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) :=
      Finset.sum_nbij (fun j ↦ K - j)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂; dsimp at h; omega)
        (fun m hm ↦ ⟨K - m, Finset.mem_coe.mpr (Finset.mem_range.mpr
          (by rw [Finset.mem_coe, Finset.mem_Icc] at hm; omega)),
          by rw [Finset.mem_coe, Finset.mem_Icc] at hm; dsimp; omega⟩)
        (fun _ _ ↦ rfl)
    rw [← hbij]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hkj : (((-(K : ℤ) + (j : ℤ) : ℤ) : ℝ) + 1 / 2) = -((K - j : ℕ) : ℝ) + 1 / 2 := by
      rw [Nat.cast_sub hj.le]; push_cast; ring
    have hm1 : (1 : ℝ) ≤ ((K - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K - j)
    rw [hkj, abs_of_neg (by linarith)]
    exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
  have hright : ∑ j ∈ Finset.range K,
      (1 : ℝ) / (|(((-(K : ℤ) + ((K + j : ℕ) : ℤ) : ℤ) : ℝ) + 1 / 2)| + 1) ≤
      ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) := by
    have hbij : ∑ j ∈ Finset.range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) =
        ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) :=
      Finset.sum_nbij (fun j ↦ j + 1)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h ↦ by dsimp at h; omega)
        (fun m hm ↦ ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr
          (by rw [Finset.mem_coe, Finset.mem_Icc] at hm; omega)),
          by rw [Finset.mem_coe, Finset.mem_Icc] at hm; dsimp; omega⟩)
        (fun _ _ ↦ rfl)
    rw [← hbij]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hkj : (((-(K : ℤ) + ((K + j : ℕ) : ℤ) : ℤ) : ℝ) + 1 / 2) = (j : ℝ) + 1 / 2 := by
      push_cast; ring
    rw [hkj, abs_of_nonneg (by positivity)]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    push_cast; linarith
  linarith

private lemma card_indices_near_ordinate_le_ten (K : ℕ) (γ : ℝ) :
    ((Finset.range (2 * K)).filter
      (fun j : ℕ ↦ |γ - (((-(K : ℤ) + (j : ℤ) : ℤ) : ℝ) + 1 / 2)| ≤ 9 / 2)).card ≤ 10 := by
  set z : ℤ := ⌊γ - 5⌋
  set B : Finset ℤ :=
    (Finset.range 10).map ⟨fun i : ℕ ↦ z + (i : ℤ), fun _ _ h ↦ by dsimp at h; omega⟩
  have hB_card : B.card = 10 := by simp [B]
  rw [← hB_card]
  refine Finset.card_le_card_of_injOn (fun j : ℕ ↦ -(K : ℤ) + (j : ℤ)) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ by dsimp at h; omega)
  have habs := (Finset.mem_filter.mp hj).2
  set k : ℤ := -(K : ℤ) + (j : ℤ)
  have hk_lo : γ - 5 ≤ (k : ℝ) := by linarith [(abs_le.mp habs).2]
  have hk_hi : (k : ℝ) ≤ (γ - 5) + 9 := by linarith [(abs_le.mp habs).1]
  have hzk : z ≤ k := by exact_mod_cast (Int.floor_le (γ - 5)).trans hk_lo
  have hkz : k < z + 10 := by
    have hlt : (k : ℝ) < ((z + 10 : ℤ) : ℝ) := by
      have := Int.lt_floor_add_one (γ - 5)
      push_cast; linarith
    exact_mod_cast hlt
  simp only [B, Finset.mem_coe, Finset.mem_map, Finset.mem_range]
  refine ⟨(k - z).toNat, by omega, ?_⟩
  change z + ↑(k - z).toNat = k
  omega

private lemma sum_localZeroAbscissa_le_zeroDensityFinset {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) {θ H y_max η : ℝ} (hy_pos : 0 < y_max) (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K),
        y_max ^ (localZeroAbscissa ψ θ H (-(K : ℤ) + (j : ℤ)) + η) /
          (|(((-(K : ℤ) + (j : ℤ) : ℤ) : ℝ) + 1 / 2)| + 1) ≤
      2 * (1 + Real.log (K : ℝ)) * y_max ^ (θ + η) +
        60 * ∑ ρ ∈ DirichletCharacter.zeroDensityFinset ψ θ H,
          (DirichletCharacter.zeroDensityOrder ψ ρ : ℝ) *
            (y_max ^ (ρ.re + η) / (|ρ.im| + 1)) := by
  classical
  set k_of : ℕ → ℤ := fun j ↦ -(K : ℤ) + (j : ℤ)
  set S_ne : Finset ℕ :=
    (Finset.range (2 * K)).filter (fun j ↦ (localZeroFinset ψ θ H (k_of j)).Nonempty)
  set S_emp : Finset ℕ :=
    (Finset.range (2 * K)).filter (fun j ↦ ¬ (localZeroFinset ψ θ H (k_of j)).Nonempty)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (2 * K))
    (fun j ↦ (localZeroFinset ψ θ H (k_of j)).Nonempty)
    (fun j ↦ y_max ^ (localZeroAbscissa ψ θ H (k_of j) + η) /
      (|((k_of j : ℝ) + 1 / 2)| + 1))
  rw [← hsplit]
  have hemp_bd : ∑ j ∈ S_emp,
      y_max ^ (localZeroAbscissa ψ θ H (k_of j) + η) / (|((k_of j : ℝ) + 1 / 2)| + 1) ≤
      2 * (1 + Real.log (K : ℝ)) * y_max ^ (θ + η) := by
    have heq : ∑ j ∈ S_emp,
        y_max ^ (localZeroAbscissa ψ θ H (k_of j) + η) / (|((k_of j : ℝ) + 1 / 2)| + 1) =
        y_max ^ (θ + η) * ∑ j ∈ S_emp, (1 : ℝ) / (|((k_of j : ℝ) + 1 / 2)| + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hnot := (Finset.mem_filter.mp hj).2
      dsimp only [localZeroAbscissa]
      rw [dite_eq_right hnot, div_eq_mul_one_div]
    rw [heq, mul_comm (2 * (1 + Real.log (K : ℝ)))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hy_pos.le _)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ by positivity).trans (sum_inv_abs_midpoint_le K)
  have hne_bd : ∑ j ∈ S_ne,
      y_max ^ (localZeroAbscissa ψ θ H (k_of j) + η) / (|((k_of j : ℝ) + 1 / 2)| + 1) ≤
      60 * ∑ ρ ∈ DirichletCharacter.zeroDensityFinset ψ θ H,
        (DirichletCharacter.zeroDensityOrder ψ ρ : ℝ) *
          (y_max ^ (ρ.re + η) / (|ρ.im| + 1)) := by
    set Z : Finset ℂ := DirichletCharacter.zeroDensityFinset ψ θ H
    let pick : ℕ → ℂ := fun j ↦
      if hne : (localZeroFinset ψ θ H (k_of j)).Nonempty then
        Classical.choose (Finset.exists_mem_eq_sup' hne Complex.re)
      else 0
    have hpick_spec : ∀ j ∈ S_ne,
        pick j ∈ localZeroFinset ψ θ H (k_of j) ∧
          localZeroAbscissa ψ θ H (k_of j) = (pick j).re := by
      intro j hj
      have hne := (Finset.mem_filter.mp hj).2
      have hp : pick j = Classical.choose (Finset.exists_mem_eq_sup' hne Complex.re) :=
        dite_eq_left hne
      have hspec := Classical.choose_spec (Finset.exists_mem_eq_sup' hne Complex.re)
      refine ⟨hp ▸ hspec.1, ?_⟩
      dsimp only [localZeroAbscissa]
      rw [dite_eq_left hne, hp]
      exact hspec.2
    have hterm : ∀ j ∈ S_ne,
        y_max ^ (localZeroAbscissa ψ θ H (k_of j) + η) / (|((k_of j : ℝ) + 1 / 2)| + 1) ≤
        ∑ ρ ∈ Z, if pick j = ρ then 6 * (y_max ^ (ρ.re + η) / (|ρ.im| + 1)) else 0 := by
      intro j hj
      obtain ⟨hmem_loc, hre_eq⟩ := hpick_spec j hj
      obtain ⟨hmem_Z, him_mid⟩ := Finset.mem_filter.mp hmem_loc
      set ρ₀ : ℂ := pick j
      have hden : |ρ₀.im| + 1 ≤ 6 * (|((k_of j : ℝ) + 1 / 2)| + 1) := by
        have h1 := abs_sub_abs_le_abs_sub ρ₀.im ((k_of j : ℝ) + 1 / 2)
        have h2 : 0 ≤ |((k_of j : ℝ) + 1 / 2)| := abs_nonneg _
        linarith
      have hstep : y_max ^ (localZeroAbscissa ψ θ H (k_of j) + η) /
          (|((k_of j : ℝ) + 1 / 2)| + 1) ≤
          6 * (y_max ^ (ρ₀.re + η) / (|ρ₀.im| + 1)) := by
        rw [hre_eq, show 6 * (y_max ^ (ρ₀.re + η) / (|ρ₀.im| + 1)) =
          y_max ^ (ρ₀.re + η) / ((|ρ₀.im| + 1) / 6) by field_simp]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy_pos.le _)
          (by positivity) (by linarith)
      refine hstep.trans ?_
      have hsingle := Finset.single_le_sum (s := Z) (f := fun ρ ↦
        if pick j = ρ then 6 * (y_max ^ (ρ.re + η) / (|ρ.im| + 1)) else 0)
        (fun ρ _ ↦ by split_ifs <;> positivity) hmem_Z
      simpa [ρ₀] using hsingle
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    have hρ_zf := DirichletCharacter.mem_zeroDensityFinset.mp hρ
    have hord_ge1 : (1 : ℝ) ≤ (DirichletCharacter.zeroDensityOrder ψ ρ : ℝ) := by
      exact_mod_cast DirichletCharacter.zeroDensityOrder_pos_of_eq_zero ψ
        hρ_zf.2.1 hρ_zf.2.2.1 hρ_zf.1
    have hsub : S_ne.filter (fun j ↦ pick j = ρ) ⊆
        (Finset.range (2 * K)).filter
          (fun j ↦ |ρ.im - ((k_of j : ℝ) + 1 / 2)| ≤ 9 / 2) := by
      intro j hj
      obtain ⟨hj_ne, rfl⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj_ne).1,
        (Finset.mem_filter.mp (hpick_spec j hj_ne).1).2⟩
    have hcard_le : (S_ne.filter (fun j ↦ pick j = ρ)).card ≤ 10 :=
      (Finset.card_le_card hsub).trans (card_indices_near_ordinate_le_ten K ρ.im)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_real : ((S_ne.filter (fun j ↦ pick j = ρ)).card : ℝ) ≤ 10 := by
      exact_mod_cast hcard_le
    have hval_nn : 0 ≤ y_max ^ (ρ.re + η) / (|ρ.im| + 1) := by positivity
    nlinarith
  linarith [hemp_bd, hne_bd]

private lemma two_mul_rpow_le_four_mul {y y_max σ : ℝ} (hy1 : 1 ≤ y) (hy_hi : y ≤ 2 * y_max)
    (hy_max : 1 ≤ y_max) (hσ0 : 0 ≤ σ) (hσ2 : σ ≤ 2) :
    y ^ σ ≤ 4 * y_max ^ σ := by
  calc y ^ σ ≤ (2 * y_max) ^ σ := Real.rpow_le_rpow (by linarith) hy_hi hσ0
    _ = (2 : ℝ) ^ σ * y_max ^ σ := Real.mul_rpow zero_le_two (by linarith)
    _ ≤ (2 : ℝ) ^ (2 : ℝ) * y_max ^ σ :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two hσ2)
          (Real.rpow_nonneg (by linarith) _)
    _ = 4 * y_max ^ σ := by norm_num

private lemma abs_midpoint_add_one_le_four_norm {x t m : ℝ} (hx : 1 / 2 ≤ x)
    (htm : |t - m| ≤ 1 / 2) :
    |m| + 1 ≤ 4 * ‖(x : ℂ) + (t : ℂ) * I‖ := by
  have hre : x ≤ ‖(x : ℂ) + (t : ℂ) * I‖ := by
    simpa [abs_of_pos (by linarith : 0 < x)] using Complex.abs_re_le_norm ((x : ℂ) + (t : ℂ) * I)
  have him : |t| ≤ ‖(x : ℂ) + (t : ℂ) * I‖ := by
    simpa using Complex.abs_im_le_norm ((x : ℂ) + (t : ℂ) * I)
  have hmid : |m| ≤ |t| + 1 / 2 := by
    linarith [abs_sub_abs_le_abs_sub m t, abs_sub_comm t m]
  linarith

private lemma norm_outer_horiz_edge_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {y y_max β₀ η ε₁ C_B t₀ : ℝ}
    (hy_lo : 3 / 2 ≤ y) (hy_hi : y ≤ 2 * y_max) (hy_max : 8 ≤ y_max)
    (hβ_lo : 1 / 2 ≤ β₀) (hβ_hi : β₀ ≤ 1) (hη_pos : 0 < η) (hη_hi : η ≤ 1 / 4)
    (hε₁_pos : 0 < ε₁) (hε₁_hi : ε₁ ≤ 1 / 16) (hC_B : 0 < C_B)
    (ht₀_lo : y_max ^ 3 / 8 ≤ |t₀|) (ht₀_hi : |t₀| + 4 ≤ y_max ^ 3)
    (hbox_at : ∀ σ : ℝ, β₀ + η ≤ σ → σ ≤ 2 →
      ‖DirichletCharacter.invLFunction ψ ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤
        C_B * ((q : ℝ) * (|t₀| + 4)) ^ ε₁) :
    let c : ℝ := 1 + 1 / Real.log (2 * y)
    ‖∫ x in (β₀ + η)..c, perronContourIntegrand ψ y ((x : ℂ) + (t₀ : ℂ) * I)‖ ≤
      64 * (C_B + 4) * (q : ℝ) ^ ε₁ := by
  intro c
  have hy1 : 1 ≤ y := by linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have hq_pow : (1 : ℝ) ≤ (q : ℝ) ^ ε₁ := Real.one_le_rpow hq1 hε₁_pos.le
  have hlog2y : 1 < Real.log (2 * y) := by
    simpa only [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos (zero_lt_one.trans hlog2y)]
  have hc_lt2 : c < 2 := by
    dsimp only [c]; linarith [(div_lt_one (zero_lt_one.trans hlog2y)).mpr hlog2y]
  set σ₀ : ℝ := β₀ + η
  have hσ₀_lo : 1 / 2 ≤ σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_hi : σ₀ ≤ 5 / 4 := by dsimp [σ₀]; linarith
  have hpt : ∀ x ∈ Set.uIoc σ₀ c,
      ‖perronContourIntegrand ψ y ((x : ℂ) + (t₀ : ℂ) * I)‖ ≤
        32 * (C_B + 4) * (q : ℝ) ^ ε₁ := by
    intro x hx
    have hx_mem : x ∈ Set.uIcc σ₀ c := Set.uIoc_subset_uIcc hx
    have hx_lo : 1 / 2 ≤ x := (le_min hσ₀_lo (by linarith)).trans hx_mem.1
    have hx_hi : x ≤ 2 := hx_mem.2.trans (max_le (by linarith) hc_lt2.le)
    have hinv : ‖DirichletCharacter.invLFunction ψ ((x : ℂ) + (t₀ : ℂ) * I)‖ ≤
        (C_B + 4) * (q : ℝ) ^ ε₁ * y_max := by
      by_cases hxc : c ≤ x
      · have hs_re : 1 < ((x : ℂ) + (t₀ : ℂ) * I).re := by simp; linarith
        have h1 := norm_invLFunction_le_one_add_inv ψ hs_re
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero] at h1
        have h2 : 1 / (x - 1) ≤ Real.log (2 * y) := by
          have hc_inv : 1 / (c - 1) = Real.log (2 * y) := by
            dsimp only [c]; rw [add_sub_cancel_left, one_div_one_div]
          rw [← hc_inv]
          exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
        have h3 : 1 + Real.log (2 * y) ≤ 4 * y_max := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 2 * y)]
        have h4 : 4 * y_max ≤ (C_B + 4) * 1 * y_max := by nlinarith
        have h5 : (C_B + 4) * 1 * y_max ≤ (C_B + 4) * (q : ℝ) ^ ε₁ * y_max :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_pow (by positivity))
            (by linarith)
        linarith
      · push Not at hxc
        have hσ_le_c : σ₀ ≤ c := by
          by_contra hgt; push Not at hgt
          have : c ≤ x := by simpa [Set.uIcc, min_eq_right hgt.le] using hx_mem.1
          linarith
        have hσ_le_x : σ₀ ≤ x := by simpa [Set.uIcc, min_eq_left hσ_le_c] using hx_mem.1
        have hb := hbox_at x hσ_le_x hx_hi
        have hpow : ((q : ℝ) * (|t₀| + 4)) ^ ε₁ ≤ (q : ℝ) ^ ε₁ * y_max := by
          calc ((q : ℝ) * (|t₀| + 4)) ^ ε₁
              ≤ ((q : ℝ) * y_max ^ 3) ^ ε₁ :=
                Real.rpow_le_rpow (by positivity)
                  (mul_le_mul_of_nonneg_left ht₀_hi (by positivity)) hε₁_pos.le
            _ = (q : ℝ) ^ ε₁ * y_max ^ (3 * ε₁) := by
                rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
                  ← Real.rpow_mul (by linarith)]
                ring_nf
            _ ≤ (q : ℝ) ^ ε₁ * y_max ^ (1 : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
            _ = (q : ℝ) ^ ε₁ * y_max := by rw [Real.rpow_one]
        calc ‖DirichletCharacter.invLFunction ψ ((x : ℂ) + (t₀ : ℂ) * I)‖
            ≤ C_B * ((q : ℝ) * (|t₀| + 4)) ^ ε₁ := hb
          _ ≤ C_B * ((q : ℝ) ^ ε₁ * y_max) := mul_le_mul_of_nonneg_left hpow hC_B.le
          _ ≤ (C_B + 4) * (q : ℝ) ^ ε₁ * y_max := by nlinarith [hq_pow]
    have hyx : y ^ x ≤ 4 * y_max ^ 2 := by
      calc y ^ x ≤ 4 * y_max ^ x :=
            two_mul_rpow_le_four_mul hy1 hy_hi (by linarith) (by linarith) hx_hi
        _ ≤ 4 * y_max ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) hx_hi) zero_le_four
        _ = 4 * y_max ^ 2 := by rw [Real.rpow_two]
    have hden : y_max ^ 3 / 8 ≤ ‖(x : ℂ) + (t₀ : ℂ) * I‖ :=
      ht₀_lo.trans (by simpa using Complex.abs_im_le_norm ((x : ℂ) + (t₀ : ℂ) * I))
    dsimp only [perronContourIntegrand]
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
      show ((x : ℂ) + (t₀ : ℂ) * I).re = x by simp]
    calc ‖DirichletCharacter.invLFunction ψ ((x : ℂ) + (t₀ : ℂ) * I)‖ * y ^ x /
          ‖(x : ℂ) + (t₀ : ℂ) * I‖
        ≤ ((C_B + 4) * (q : ℝ) ^ ε₁ * y_max) * (4 * y_max ^ 2) / (y_max ^ 3 / 8) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hinv hyx (by positivity) (by positivity)) (by positivity) hden
      _ = 32 * (C_B + 4) * (q : ℝ) ^ ε₁ := by
          have hy_ne : y_max ≠ 0 := by linarith
          field_simp [hy_ne]; ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hlen : |c - σ₀| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc ‖∫ x in σ₀..c, perronContourIntegrand ψ y ((x : ℂ) + (t₀ : ℂ) * I)‖
      ≤ (32 * (C_B + 4) * (q : ℝ) ^ ε₁) * |c - σ₀| := hint
    _ ≤ (32 * (C_B + 4) * (q : ℝ) ^ ε₁) * 2 :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = 64 * (C_B + 4) * (q : ℝ) ^ ε₁ := by ring

private lemma norm_vert_edge_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {y y_max β₀ η M_B : ℝ} (k : ℤ)
    (hy1 : 1 ≤ y) (hy_hi : y ≤ 2 * y_max) (hy_max : 1 ≤ y_max)
    (hβ_lo : 1 / 2 ≤ β₀) (hβ_hi : β₀ ≤ 1) (hη_pos : 0 < η) (hη_hi : η ≤ 1 / 4)
    (hM_B : 0 ≤ M_B)
    (hbox_vert : ∀ t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1),
      ‖DirichletCharacter.invLFunction ψ (((β₀ + η : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M_B) :
    ‖I * ∫ t in (k : ℝ)..((k : ℝ) + 1),
        perronContourIntegrand ψ y (((β₀ + η : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      16 * M_B * (y_max ^ (β₀ + η) / (|((k : ℝ) + 1 / 2)| + 1)) := by
  set σ₀ : ℝ := β₀ + η
  have hσ₀_lo : 1 / 2 ≤ σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_hi : σ₀ ≤ 2 := by dsimp [σ₀]; linarith
  have hpt : ∀ t ∈ Set.uIoc (k : ℝ) ((k : ℝ) + 1),
      ‖perronContourIntegrand ψ y ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
        16 * M_B * (y_max ^ σ₀ / (|((k : ℝ) + 1 / 2)| + 1)) := by
    intro t ht
    have ht_mem : t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
      rw [Set.uIoc_of_le (by linarith)] at ht
      exact Set.Ioc_subset_Icc_self ht
    have htm : |t - ((k : ℝ) + 1 / 2)| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
    have hden := abs_midpoint_add_one_le_four_norm hσ₀_lo htm
    have hy_pow : y ^ σ₀ ≤ 4 * y_max ^ σ₀ :=
      two_mul_rpow_le_four_mul hy1 hy_hi hy_max (by linarith) hσ₀_hi
    have hinv := hbox_vert t ht_mem
    have hmid_pos : 0 < |((k : ℝ) + 1 / 2)| + 1 := by positivity
    dsimp only [perronContourIntegrand]
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
      show ((σ₀ : ℂ) + (t : ℂ) * I).re = σ₀ by simp]
    calc ‖DirichletCharacter.invLFunction ψ ((σ₀ : ℂ) + (t : ℂ) * I)‖ * y ^ σ₀ /
          ‖(σ₀ : ℂ) + (t : ℂ) * I‖
        ≤ (M_B * (4 * y_max ^ σ₀)) / ((|((k : ℝ) + 1 / 2)| + 1) / 4) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hinv hy_pow (by positivity) (by positivity))
            (by positivity) (by linarith)
      _ = 16 * M_B * (y_max ^ σ₀ / (|((k : ℝ) + 1 / 2)| + 1)) := by field_simp; ring
  rw [norm_mul, Complex.norm_I, one_mul]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simpa [show |(k : ℝ) + 1 - (k : ℝ)| = 1 by ring_nf; exact abs_one] using hint

private lemma norm_inner_horiz_edge_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {y y_max β₁ β₂ η M_B : ℝ} (k : ℤ)
    (hy1 : 1 ≤ y) (hy_hi : y ≤ 2 * y_max) (hy_max : 1 ≤ y_max)
    (hβ₁_lo : 1 / 2 ≤ β₁) (hβ₁_hi : β₁ ≤ 1)
    (hβ₂_lo : 1 / 2 ≤ β₂) (hβ₂_hi : β₂ ≤ 1)
    (hη_pos : 0 < η) (hη_hi : η ≤ 1 / 4) (hM_B : 0 ≤ M_B)
    (hbox_horiz : ∀ x ∈ Set.uIcc (β₁ + η) (β₂ + η),
      ‖DirichletCharacter.invLFunction ψ ((x : ℂ) + (k : ℂ) * I)‖ ≤ M_B) :
    ‖∫ x in (β₁ + η)..(β₂ + η), perronContourIntegrand ψ y ((x : ℂ) + (k : ℂ) * I)‖ ≤
      16 * M_B * (y_max ^ (β₁ + η) / (|(((k - 1 : ℤ) : ℝ) + 1 / 2)| + 1) +
        y_max ^ (β₂ + η) / (|((k : ℝ) + 1 / 2)| + 1)) := by
  set σ₁ : ℝ := β₁ + η
  set σ₂ : ℝ := β₂ + η
  have hσ₁_lo : 1 / 2 ≤ σ₁ := by dsimp [σ₁]; linarith
  have hσ₂_lo : 1 / 2 ≤ σ₂ := by dsimp [σ₂]; linarith
  have hσ₁_hi : σ₁ ≤ 5 / 4 := by dsimp [σ₁]; linarith
  have hσ₂_hi : σ₂ ≤ 5 / 4 := by dsimp [σ₂]; linarith
  have hpt : ∀ x ∈ Set.uIoc σ₁ σ₂,
      ‖perronContourIntegrand ψ y ((x : ℂ) + (k : ℂ) * I)‖ ≤
        16 * M_B * (y_max ^ σ₁ / (|(((k - 1 : ℤ) : ℝ) + 1 / 2)| + 1) +
          y_max ^ σ₂ / (|((k : ℝ) + 1 / 2)| + 1)) := by
    intro x hx
    have hx_mem : x ∈ Set.uIcc σ₁ σ₂ := Set.uIoc_subset_uIcc hx
    have hx_lo : 1 / 2 ≤ x := (le_min hσ₁_lo hσ₂_lo).trans hx_mem.1
    have hx_hi : x ≤ 2 := hx_mem.2.trans (max_le (by linarith) (by linarith))
    have hinv := hbox_horiz x hx_mem
    have hyx : y ^ x ≤ 4 * y_max ^ x :=
      two_mul_rpow_le_four_mul hy1 hy_hi hy_max (by linarith) hx_hi
    have hden₁ : |(((k - 1 : ℤ) : ℝ) + 1 / 2)| + 1 ≤ 4 * ‖(x : ℂ) + (k : ℂ) * I‖ :=
      abs_midpoint_add_one_le_four_norm hx_lo
        (by push_cast; rw [show (k : ℝ) - ((k : ℝ) - 1 + 1 / 2) = 1 / 2 by ring,
          abs_of_pos (by norm_num)])
    have hden₂ : |((k : ℝ) + 1 / 2)| + 1 ≤ 4 * ‖(x : ℂ) + (k : ℂ) * I‖ :=
      abs_midpoint_add_one_le_four_norm hx_lo
        (by rw [show (k : ℝ) - ((k : ℝ) + 1 / 2) = -(1 / 2) by ring, abs_neg,
          abs_of_pos (by norm_num)])
    have hquot : y_max ^ x / ‖(x : ℂ) + (k : ℂ) * I‖ ≤
        4 * (y_max ^ σ₁ / (|(((k - 1 : ℤ) : ℝ) + 1 / 2)| + 1) +
          y_max ^ σ₂ / (|((k : ℝ) + 1 / 2)| + 1)) := by
      rcases max_cases σ₁ σ₂ with ⟨hmax₁, _⟩ | ⟨hmax₂, _⟩
      · have hx_le₁ : x ≤ σ₁ := by simpa [hmax₁] using hx_mem.2
        have hpow₁ : y_max ^ x ≤ y_max ^ σ₁ :=
          Real.rpow_le_rpow_of_exponent_le hy_max hx_le₁
        have hq₁ : y_max ^ x / ‖(x : ℂ) + (k : ℂ) * I‖ ≤
            4 * (y_max ^ σ₁ / (|(((k - 1 : ℤ) : ℝ) + 1 / 2)| + 1)) := by
          rw [show 4 * (y_max ^ σ₁ / (|(((k - 1 : ℤ) : ℝ) + 1 / 2)| + 1)) =
            y_max ^ σ₁ / ((|(((k - 1 : ℤ) : ℝ) + 1 / 2)| + 1) / 4) by field_simp]
          exact div_le_div₀ (by positivity) hpow₁ (by positivity) (by linarith)
        have hnn₂ : 0 ≤ y_max ^ σ₂ / (|((k : ℝ) + 1 / 2)| + 1) := by positivity
        linarith
      · have hx_le₂ : x ≤ σ₂ := by simpa [hmax₂] using hx_mem.2
        have hpow₂ : y_max ^ x ≤ y_max ^ σ₂ :=
          Real.rpow_le_rpow_of_exponent_le hy_max hx_le₂
        have hq₂ : y_max ^ x / ‖(x : ℂ) + (k : ℂ) * I‖ ≤
            4 * (y_max ^ σ₂ / (|((k : ℝ) + 1 / 2)| + 1)) := by
          rw [show 4 * (y_max ^ σ₂ / (|((k : ℝ) + 1 / 2)| + 1)) =
            y_max ^ σ₂ / ((|((k : ℝ) + 1 / 2)| + 1) / 4) by field_simp]
          exact div_le_div₀ (by positivity) hpow₂ (by positivity) (by linarith)
        have hnn₁ : 0 ≤ y_max ^ σ₁ / (|(((k - 1 : ℤ) : ℝ) + 1 / 2)| + 1) := by positivity
        linarith
    dsimp only [perronContourIntegrand]
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
      show ((x : ℂ) + (k : ℂ) * I).re = x by simp]
    calc ‖DirichletCharacter.invLFunction ψ ((x : ℂ) + (k : ℂ) * I)‖ * y ^ x /
          ‖(x : ℂ) + (k : ℂ) * I‖
        ≤ M_B * (4 * y_max ^ x) / ‖(x : ℂ) + (k : ℂ) * I‖ :=
          div_le_div_of_nonneg_right
            (mul_le_mul hinv hyx (by positivity) hM_B) (norm_nonneg _)
      _ = 4 * M_B * (y_max ^ x / ‖(x : ℂ) + (k : ℂ) * I‖) := by ring
      _ ≤ 4 * M_B * (4 * (y_max ^ σ₁ / (|(((k - 1 : ℤ) : ℝ) + 1 / 2)| + 1) +
            y_max ^ σ₂ / (|((k : ℝ) + 1 / 2)| + 1))) :=
          mul_le_mul_of_nonneg_left hquot (by positivity)
      _ = 16 * M_B * (y_max ^ σ₁ / (|(((k - 1 : ℤ) : ℝ) + 1 / 2)| + 1) +
            y_max ^ σ₂ / (|((k : ℝ) + 1 / 2)| + 1)) := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hlen : |σ₂ - σ₁| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact hint.trans (mul_le_of_le_one_right (by positivity) hlen)

/-! ### Section 5: Main stepped-contour bound on `moebiusCharSum` -/

/-- **Ramachandra–Hoheisel stepped-contour bound** for the character-twisted Möbius partial sums
`moebiusCharSum (N : ℝ) ψ`: for fixed `δ > 0`, `θ ∈ [1 / 2 + δ, 1 - δ]`, and `ε₁ ∈ (0, 1 / 16]`,
with `η = min (δ / 2) (min ε₁ (1 / 4))`, there exists a constant `C > 0` (depending only on `δ`
and `ε₁`) such that for every modulus `q ≥ 1`, every Dirichlet character
`ψ : DirichletCharacter ℂ q`, every `y_max ≥ 8`, and every integer `1 ≤ N ≤ ⌊y_max⌋₊`, setting
`H = (⌊y_max ^ 3 / 4⌋₊ : ℝ) + 6`,
`‖moebiusCharSum (N : ℝ) ψ‖ ≤ C * (q : ℝ) ^ ε₁ * y_max ^ (3 * ε₁) *
  (Real.log y_max * y_max ^ (θ + η) +
    ∑ ρ ∈ DirichletCharacter.zeroDensityFinset ψ θ H,
      (DirichletCharacter.zeroDensityOrder ψ ρ : ℝ) * (y_max ^ (ρ.re + η) / (|ρ.im| + 1)))`. -/
theorem exists_norm_moebiusCharSum_le_zeroDensityFinset {δ θ ε₁ : ℝ}
    (hδ : 0 < δ) (hθ_lo : 1 / 2 + δ ≤ θ) (hθ_hi : θ ≤ 1 - δ)
    (hε₁ : 0 < ε₁) (hε₁_hi : ε₁ ≤ 1 / 16) :
    let η : ℝ := min (δ / 2) (min ε₁ (1 / 4))
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {y_max : ℝ} (N : ℕ),
      8 ≤ y_max → 1 ≤ N → N ≤ ⌊y_max⌋₊ →
      let H : ℝ := (⌊y_max ^ 3 / 4⌋₊ : ℝ) + 6
      ‖moebiusCharSum (N : ℝ) ψ‖ ≤
        C * (q : ℝ) ^ ε₁ * y_max ^ (3 * ε₁) *
          (Real.log y_max * y_max ^ (θ + η) +
            ∑ ρ ∈ DirichletCharacter.zeroDensityFinset ψ θ H,
              (DirichletCharacter.zeroDensityOrder ψ ρ : ℝ) *
                (y_max ^ (ρ.re + η) / (|ρ.im| + 1))) := by
  intro η
  have hη_pos : 0 < η := lt_min (half_pos hδ) (lt_min hε₁ (by norm_num))
  have hη_le_quarter : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hη_le_half : η ≤ 1 / 2 := hη_le_quarter.trans (by norm_num)
  obtain ⟨C_P, hC_P, hperron⟩ := exists_norm_moebius_sum_sub_perron_half_int_le
  obtain ⟨C_B, hC_B, hbox⟩ :=
    DirichletCharacter.exists_norm_invLFunction_le_of_zeroFree_box hη_pos hη_le_half hε₁
  set C_tot : ℝ := 64 * C_P + 128 * (C_B + 4) + 2880 * C_B
  refine ⟨C_tot, by positivity, fun {q} _ ψ {y_max} N hy_max hN1 hN_hi ↦ ?_⟩
  intro H
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have hy_pos : 0 < y_max := by linarith
  have hy_ge1 : 1 ≤ y_max := by linarith
  have hlog_y_gt1 : 1 < Real.log y_max := by
    simpa only [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  have hq_pow_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ ε₁ := Real.one_le_rpow hq1 hε₁.le
  have hy3_pow_ge1 : (1 : ℝ) ≤ y_max ^ (3 * ε₁) := Real.one_le_rpow hy_ge1 (by positivity)
  have hθ_pos : 0 < θ := by linarith
  have hθ_lt1 : θ < 1 := by linarith
  have hy_θη_ge1 : (1 : ℝ) ≤ y_max ^ (θ + η) := Real.one_le_rpow hy_ge1 (by positivity)
  set y : ℝ := (N : ℝ) + 1 / 2
  have hN_le_ymax : (N : ℝ) ≤ y_max := (Nat.le_floor_iff hy_pos.le).mp hN_hi
  have hy_lo : (3 / 2 : ℝ) ≤ y := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    dsimp only [y]; linarith
  have hy_hi : y ≤ 2 * y_max := by dsimp only [y]; linarith
  have hlog2y_gt1 : 1 < Real.log (2 * y) := by
    simpa only [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  set c : ℝ := 1 + 1 / Real.log (2 * y)
  have hc_gt1 : 1 < c :=
    by dsimp only [c]; linarith [div_pos one_pos (zero_lt_one.trans hlog2y_gt1)]
  set K : ℕ := ⌊y_max ^ 3 / 4⌋₊
  have hH_eq : H = (K : ℝ) + 6 := rfl
  have hy3_lo : (512 : ℝ) ≤ y_max ^ 3 :=
    calc (512 : ℝ) = 8 ^ 3 := by norm_num
      _ ≤ y_max ^ 3 := pow_le_pow_left₀ (by norm_num) hy_max 3
  have hK_ge128 : 128 ≤ K := (Nat.le_floor_iff (by positivity)).mpr (by norm_num; linarith)
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK_hi : (K : ℝ) ≤ y_max ^ 3 / 4 := Nat.floor_le (by positivity)
  have hK_lo : y_max ^ 3 / 8 ≤ (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one (y_max ^ 3 / 4)
    change y_max ^ 3 / 4 < (K : ℝ) + 1 at hlt
    linarith
  have hK4_le : (K : ℝ) + 4 ≤ y_max ^ 3 := by linarith
  rw [moebiusCharSum_def, Nat.floor_natCast]
  -- Step 1: Truncated Perron approximation at height `K`.
  have hP := hperron ψ N hN1 hK_pos
  have hint_congr : (∫ t in (-(K : ℝ))..(K : ℝ),
      (ψ.LFunction ((c : ℂ) + (t : ℂ) * I))⁻¹ *
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) =
      ∫ t in (-(K : ℝ))..(K : ℝ), perronContourIntegrand ψ y ((c : ℂ) + (t : ℂ) * I) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [perronContourIntegrand]
    rw [DirichletCharacter.invLFunction_eq_inv_of_one_lt_re ψ (by simp [hc_gt1])]
  dsimp only at hP
  rw [hint_congr] at hP
  have hlog2y_le : Real.log (2 * y) ≤ 4 * y_max :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hP_err : C_P * y * Real.log (2 * y) / (K : ℝ) ≤ 64 * C_P := by
    have hnum : C_P * y * Real.log (2 * y) ≤ C_P * (2 * y_max) * (4 * y_max) := by
      have : 0 ≤ Real.log (2 * y) := by linarith
      gcongr
    calc C_P * y * Real.log (2 * y) / (K : ℝ)
        ≤ (C_P * (2 * y_max) * (4 * y_max)) / (y_max ^ 3 / 8) :=
          div_le_div₀ (by positivity) hnum (by positivity) hK_lo
      _ = 64 * C_P / y_max := by field_simp [hy_pos.ne']; ring
      _ ≤ 64 * C_P := div_le_self (by positivity) hy_ge1
  -- Step 2: Apply stepped-rectangle Cauchy telescoping across `j ∈ range (2 * K)`.
  set k_of : ℕ → ℤ := fun j ↦ -(K : ℤ) + (j : ℤ)
  set β_seq : ℕ → ℝ := fun j ↦ localZeroAbscissa ψ θ H (k_of j)
  set σ_seq : ℕ → ℝ := fun j ↦ β_seq j + η
  have hβ_lo : ∀ j, 1 / 2 ≤ β_seq j := fun j ↦ by
    have := le_localZeroAbscissa ψ θ H (k_of j); linarith
  have hβ_lt1 : ∀ j, β_seq j < 1 := fun j ↦ localZeroAbscissa_lt_one ψ hθ_lt1 H (k_of j)
  have hσ_lo : ∀ j, 1 / 2 ≤ σ_seq j := fun j ↦ by dsimp only [σ_seq]; linarith [hβ_lo j]
  have hdiff_rect : ∀ j < 2 * K, ∀ s ∈ Set.uIcc (σ_seq j) c ×ℂ
      Set.uIcc (-(K : ℝ) + (j : ℝ)) (-(K : ℝ) + ((j + 1 : ℕ) : ℝ)),
      DifferentiableAt ℂ (perronContourIntegrand ψ y) s := by
    intro j hj s ⟨hs_re, hs_im⟩
    have hre_lo : 1 / 2 ≤ s.re := (le_min (hσ_lo j) (by linarith)).trans hs_re.1
    refine differentiableAt_perronContourIntegrand ψ (by linarith) (by linarith) ?_
    by_cases hge1 : 1 ≤ s.re
    · by_cases h1 : ψ = 1 ∧ s = 1
      · exact Or.inl h1
      · exact Or.inr (ψ.LFunction_ne_zero_of_one_le_re (not_and_or.mp h1) hge1)
    · push Not at hge1
      refine Or.inr fun hL0 ↦ ?_
      have hσ_le_c : σ_seq j ≤ c := by
        by_contra hgt; push Not at hgt
        have : c ≤ s.re := by simpa [Set.uIcc, min_eq_right hgt.le] using hs_re.1
        linarith
      have hs_ge_σ : σ_seq j ≤ s.re := by simpa [Set.uIcc, min_eq_left hσ_le_c] using hs_re.1
      have him_eq : Set.uIcc (-(K : ℝ) + (j : ℝ)) (-(K : ℝ) + ((j + 1 : ℕ) : ℝ)) =
          Set.Icc (k_of j : ℝ) ((k_of j : ℝ) + 1) := by
        have h1 : -(K : ℝ) + (j : ℝ) = (k_of j : ℝ) := by dsimp [k_of]; push_cast; ring
        have h2 : -(K : ℝ) + ((j + 1 : ℕ) : ℝ) = (k_of j : ℝ) + 1 := by
          dsimp [k_of]; push_cast; ring
        rw [h1, h2, Set.uIcc_of_le (by linarith)]
      rw [him_eq] at hs_im
      have him_mid : |s.im - ((k_of j : ℝ) + 1 / 2)| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [hs_im.1], by linarith [hs_im.2]⟩
      have him_H : |s.im| + 4 ≤ H := by
        have hk1 : -(K : ℝ) ≤ (k_of j : ℝ) := by
          exact_mod_cast (by dsimp [k_of]; omega : -(K : ℤ) ≤ k_of j)
        have hk2 : (k_of j : ℝ) + 1 ≤ (K : ℝ) := by
          exact_mod_cast (by dsimp [k_of]; omega : k_of j + 1 ≤ (K : ℤ))
        have hsim : |s.im| ≤ (K : ℝ) := abs_le.mpr ⟨by linarith [hs_im.1], by linarith [hs_im.2]⟩
        rw [hH_eq]; linarith
      exact zeroFree_of_dist_midpoint_le_half ψ hθ_pos him_mid him_H hL0
        (by dsimp [σ_seq] at hs_ge_σ; linarith) hge1 (by simp)
  have htel := stepped_rectangle_telescoping (M := 2 * K) (by omega) hdiff_rect
  have htop_t : -(K : ℝ) + ((2 * K : ℕ) : ℝ) = (K : ℝ) := by push_cast; ring
  rw [htop_t] at htel
  -- Step 3: Bound the outer horizontal edges, vertical edges, and interior horizontal edges.
  set B_qK : ℝ := (q : ℝ) ^ ε₁ * y_max ^ (3 * ε₁)
  have hqK4_pow : ∀ t₀ : ℝ, |t₀| ≤ (K : ℝ) → ((q : ℝ) * (|t₀| + 4)) ^ ε₁ ≤ B_qK := by
    intro t₀ ht₀
    calc ((q : ℝ) * (|t₀| + 4)) ^ ε₁
        ≤ ((q : ℝ) * y_max ^ 3) ^ ε₁ :=
          Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hε₁.le
      _ = B_qK := by
          dsimp only [B_qK]
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul hy_pos.le]
          ring_nf
  have htop_bd : ‖∫ x in (σ_seq (2 * K - 1))..c,
      perronContourIntegrand ψ y ((x : ℂ) + ((K : ℝ) : ℂ) * I)‖ ≤
      64 * (C_B + 4) * (q : ℝ) ^ ε₁ := by
    have hk_top : (k_of (2 * K - 1) : ℝ) = (K : ℝ) - 1 := by
      dsimp [k_of]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * K)]; push_cast; ring
    exact norm_outer_horiz_edge_le ψ hy_lo hy_hi hy_max
      (hβ_lo _) (hβ_lt1 _).le hη_pos hη_le_quarter hε₁ hε₁_hi hC_B
      (by rw [abs_of_pos hK_pos]; exact hK_lo) (by rw [abs_of_pos hK_pos]; exact hK4_le)
      fun σ hσ_lo' hσ_hi' ↦ hbox ψ (hβ_lo _) (hβ_lt1 _).le
        (fun ρ h0 hlo hhi him ↦ zeroFree_of_dist_midpoint_le_half ψ hθ_pos
          (by rw [hk_top, show (K : ℝ) - ((K : ℝ) - 1 + 1 / 2) = 1 / 2 by ring,
            abs_of_pos (by norm_num)])
          (by rw [abs_of_pos hK_pos, hH_eq]; linarith) h0 hlo hhi him) σ hσ_lo' hσ_hi'
  have hbot_bd : ‖∫ x in (σ_seq 0)..c,
      perronContourIntegrand ψ y ((x : ℂ) + ((-(K : ℝ) : ℝ) : ℂ) * I)‖ ≤
      64 * (C_B + 4) * (q : ℝ) ^ ε₁ := by
    have hk_bot : (k_of 0 : ℝ) = -(K : ℝ) := by simp [k_of]
    exact norm_outer_horiz_edge_le ψ hy_lo hy_hi hy_max
      (hβ_lo 0) (hβ_lt1 0).le hη_pos hη_le_quarter hε₁ hε₁_hi hC_B
      (by rw [abs_neg, abs_of_pos hK_pos]; exact hK_lo)
      (by rw [abs_neg, abs_of_pos hK_pos]; exact hK4_le)
      fun σ hσ_lo' hσ_hi' ↦ hbox ψ (hβ_lo 0) (hβ_lt1 0).le
        (fun ρ h0 hlo hhi him ↦ zeroFree_of_dist_midpoint_le_half ψ hθ_pos
          (by rw [hk_bot, show -(K : ℝ) - (-(K : ℝ) + 1 / 2) = -(1 / 2) by ring,
            abs_neg, abs_of_pos (by norm_num)])
          (by rw [abs_neg, abs_of_pos hK_pos, hH_eq]; linarith) h0 hlo hhi him) σ hσ_lo' hσ_hi'
  set term_j : ℕ → ℝ := fun j ↦ y_max ^ (β_seq j + η) / (|((k_of j : ℝ) + 1 / 2)| + 1)
  have hvert_bd : ‖∑ j ∈ Finset.range (2 * K),
      I * ∫ t in (-(K : ℝ) + (j : ℝ))..(-(K : ℝ) + ((j + 1 : ℕ) : ℝ)),
        perronContourIntegrand ψ y ((σ_seq j : ℂ) + (t : ℂ) * I)‖ ≤
      16 * C_B * B_qK * ∑ j ∈ Finset.range (2 * K), term_j j := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have ht1 : -(K : ℝ) + (j : ℝ) = (k_of j : ℝ) := by dsimp [k_of]; push_cast; ring
    have ht2 : -(K : ℝ) + ((j + 1 : ℕ) : ℝ) = (k_of j : ℝ) + 1 := by dsimp [k_of]; push_cast; ring
    rw [ht1, ht2]
    refine (norm_vert_edge_le ψ (k_of j) (by linarith) hy_hi hy_ge1 (hβ_lo j) (hβ_lt1 j).le
      hη_pos hη_le_quarter (M_B := C_B * B_qK) (by positivity) fun t ht ↦ ?_).trans_eq
      (by dsimp [term_j]; ring)
    have ht_abs : |t| ≤ (K : ℝ) := by
      have hk1 : -(K : ℝ) ≤ (k_of j : ℝ) := by
        exact_mod_cast (by dsimp [k_of]; omega : -(K : ℤ) ≤ k_of j)
      have hk2 : (k_of j : ℝ) + 1 ≤ (K : ℝ) := by
        exact_mod_cast (by dsimp [k_of]; omega : k_of j + 1 ≤ (K : ℤ))
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htm : |t - ((k_of j : ℝ) + 1 / 2)| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hbox ψ (hβ_lo j) (hβ_lt1 j).le
      (fun ρ h0 hlo hhi him ↦ zeroFree_of_dist_midpoint_le_half ψ hθ_pos htm
        (by rw [hH_eq]; linarith) h0 hlo hhi him)
      (β_seq j + η) le_rfl (by linarith [hβ_lt1 j, hη_le_quarter])).trans
      (mul_le_mul_of_nonneg_left (hqK4_pow t ht_abs) hC_B.le)
  have hhoriz_bd : ‖∑ j ∈ Finset.range (2 * K - 1),
      ∫ x in (σ_seq j)..(σ_seq (j + 1)),
        perronContourIntegrand ψ y ((x : ℂ) + ((-(K : ℝ) + ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)‖ ≤
      32 * C_B * B_qK * ∑ j ∈ Finset.range (2 * K), term_j j := by
    have hpt_j : ∀ j ∈ Finset.range (2 * K - 1),
        ‖∫ x in (σ_seq j)..(σ_seq (j + 1)),
          perronContourIntegrand ψ y ((x : ℂ) + ((-(K : ℝ) + ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)‖ ≤
          16 * C_B * B_qK * (term_j j + term_j (j + 1)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have ht_eq : -(K : ℝ) + ((j + 1 : ℕ) : ℝ) = (k_of (j + 1) : ℝ) := by
        dsimp [k_of]; push_cast; ring
      have hk_pred : k_of (j + 1) - 1 = k_of j := by dsimp [k_of]; omega
      rw [ht_eq]
      have hk_abs : |(k_of (j + 1) : ℝ)| ≤ (K : ℝ) := by
        have hk1 : -(K : ℝ) ≤ (k_of (j + 1) : ℝ) := by
          exact_mod_cast (by dsimp [k_of]; omega : -(K : ℤ) ≤ k_of (j + 1))
        have hk2 : (k_of (j + 1) : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (by dsimp [k_of]; omega : k_of (j + 1) ≤ (K : ℤ))
        exact abs_le.mpr ⟨hk1, hk2⟩
      have hstep := norm_inner_horiz_edge_le ψ (k_of (j + 1)) (by linarith) hy_hi hy_ge1
        (hβ_lo j) (hβ_lt1 j).le (hβ_lo (j + 1)) (hβ_lt1 (j + 1)).le
        hη_pos hη_le_quarter (M_B := C_B * B_qK) (by positivity) fun x hx ↦ by
          set β₀ : ℝ := min (β_seq j) (β_seq (j + 1))
          have hβ₀_lo : 1 / 2 ≤ β₀ := le_min (hβ_lo j) (hβ_lo (j + 1))
          have hβ₀_hi : β₀ ≤ 1 := (min_le_left _ _).trans (hβ_lt1 j).le
          have hx_lo : β₀ + η ≤ x := by
            have : min (β_seq j + η) (β_seq (j + 1) + η) = β₀ + η := by
              dsimp [β₀]; exact min_add_add_right _ _ _
            exact this ▸ hx.1
          have hx_hi : x ≤ 2 :=
            hx.2.trans (max_le (by linarith [hβ_lt1 j, hη_le_quarter])
              (by linarith [hβ_lt1 (j + 1), hη_le_quarter]))
          have hzf : ∀ ρ : ℂ, ψ.LFunction ρ = 0 → β₀ < ρ.re → ρ.re < 1 →
              |ρ.im - (k_of (j + 1) : ℝ)| ≤ 4 → False := by
            intro ρ h0 hlo hhi him
            have hle₁ : ρ.re ≤ β_seq j := by
              by_contra hgt; push Not at hgt
              exact zeroFree_of_dist_midpoint_le_half ψ hθ_pos
                (by rw [← hk_pred]; push_cast
                    rw [show (k_of (j + 1) : ℝ) - ((k_of (j + 1) : ℝ) - 1 + 1 / 2) = 1 / 2 by ring,
                      abs_of_pos (by norm_num)])
                (by rw [hH_eq]; linarith) h0 hgt hhi him
            have hle₂ : ρ.re ≤ β_seq (j + 1) := by
              by_contra hgt; push Not at hgt
              exact zeroFree_of_dist_midpoint_le_half ψ hθ_pos
                (by rw [show (k_of (j + 1) : ℝ) - ((k_of (j + 1) : ℝ) + 1 / 2) = -(1 / 2) by ring,
                  abs_neg, abs_of_pos (by norm_num)])
                (by rw [hH_eq]; linarith) h0 hgt hhi him
            linarith [le_min hle₁ hle₂]
          exact (hbox ψ hβ₀_lo hβ₀_hi hzf x hx_lo hx_hi).trans
            (mul_le_mul_of_nonneg_left (hqK4_pow _ hk_abs) hC_B.le)
      rw [hk_pred] at hstep
      exact hstep.trans_eq (by dsimp [term_j]; ring)
    have hsum1 : ∑ j ∈ Finset.range (2 * K - 1), term_j j ≤
        ∑ j ∈ Finset.range (2 * K), term_j j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) fun _ _ _ ↦ by dsimp [term_j]; positivity
    have hsum2 : ∑ j ∈ Finset.range (2 * K - 1), term_j (j + 1) ≤
        ∑ j ∈ Finset.range (2 * K), term_j j := by
      have hsub : (Finset.range (2 * K - 1)).image (· + 1) ⊆ Finset.range (2 * K) := by
        intro m hm
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_range] at hj ⊢; omega
      rw [← Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by dsimp [term_j]; positivity
    calc ‖∑ j ∈ Finset.range (2 * K - 1), _‖
        ≤ ∑ j ∈ Finset.range (2 * K - 1), ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (2 * K - 1), 16 * C_B * B_qK * (term_j j + term_j (j + 1)) :=
          Finset.sum_le_sum hpt_j
      _ = 16 * C_B * B_qK *
            ((∑ j ∈ Finset.range (2 * K - 1), term_j j) +
              (∑ j ∈ Finset.range (2 * K - 1), term_j (j + 1))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 16 * C_B * B_qK *
            ((∑ j ∈ Finset.range (2 * K), term_j j) +
              (∑ j ∈ Finset.range (2 * K), term_j j)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (by positivity)
      _ = 32 * C_B * B_qK * ∑ j ∈ Finset.range (2 * K), term_j j := by ring
  -- Step 4: Assemble the Perron integral norm and fiberwise zero-density sum.
  have hperron_int_norm :
      ‖(1 / (2 * (Real.pi : ℂ))) * ∫ t in (-(K : ℝ))..(K : ℝ),
        perronContourIntegrand ψ y ((c : ℂ) + (t : ℂ) * I)‖ ≤
      128 * (C_B + 4) * (q : ℝ) ^ ε₁ +
        48 * C_B * B_qK * ∑ j ∈ Finset.range (2 * K), term_j j := by
    have hI_norm : ‖∫ t in (-(K : ℝ))..(K : ℝ),
        perronContourIntegrand ψ y ((c : ℂ) + (t : ℂ) * I)‖ =
        ‖I * ∫ t in (-(K : ℝ))..(K : ℝ),
          perronContourIntegrand ψ y ((c : ℂ) + (t : ℂ) * I)‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    have h2pi_inv : ‖(1 / (2 * (Real.pi : ℂ)))‖ ≤ 1 := by
      rw [one_div, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) h2pi_inv).trans ?_
    rw [hI_norm, htel]
    have htri1 := norm_sub_le
      ((∑ j ∈ Finset.range (2 * K),
          I * ∫ t in (-(K : ℝ) + (j : ℝ))..(-(K : ℝ) + ((j + 1 : ℕ) : ℝ)),
            perronContourIntegrand ψ y ((σ_seq j : ℂ) + (t : ℂ) * I)) +
        (∑ j ∈ Finset.range (2 * K - 1),
          ∫ x in (σ_seq j)..(σ_seq (j + 1)),
            perronContourIntegrand ψ y ((x : ℂ) + ((-(K : ℝ) + ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)) +
        (∫ x in (σ_seq (2 * K - 1))..c,
          perronContourIntegrand ψ y ((x : ℂ) + ((K : ℝ) : ℂ) * I)))
      (∫ x in (σ_seq 0)..c, perronContourIntegrand ψ y ((x : ℂ) + ((-(K : ℝ) : ℝ) : ℂ) * I))
    have htri2 := norm_add_le
      ((∑ j ∈ Finset.range (2 * K),
          I * ∫ t in (-(K : ℝ) + (j : ℝ))..(-(K : ℝ) + ((j + 1 : ℕ) : ℝ)),
            perronContourIntegrand ψ y ((σ_seq j : ℂ) + (t : ℂ) * I)) +
        (∑ j ∈ Finset.range (2 * K - 1),
          ∫ x in (σ_seq j)..(σ_seq (j + 1)),
            perronContourIntegrand ψ y ((x : ℂ) + ((-(K : ℝ) + ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)))
      (∫ x in (σ_seq (2 * K - 1))..c, perronContourIntegrand ψ y ((x : ℂ) + ((K : ℝ) : ℂ) * I))
    have htri3 := norm_add_le
      (∑ j ∈ Finset.range (2 * K),
        I * ∫ t in (-(K : ℝ) + (j : ℝ))..(-(K : ℝ) + ((j + 1 : ℕ) : ℝ)),
          perronContourIntegrand ψ y ((σ_seq j : ℂ) + (t : ℂ) * I))
      (∑ j ∈ Finset.range (2 * K - 1),
        ∫ x in (σ_seq j)..(σ_seq (j + 1)),
          perronContourIntegrand ψ y ((x : ℂ) + ((-(K : ℝ) + ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I))
    linarith [htri1, htri2, htri3, hvert_bd, hhoriz_bd, htop_bd, hbot_bd]
  have h1_logK : 1 + Real.log (K : ℝ) ≤ 4 * Real.log y_max := by
    have hlogK : Real.log (K : ℝ) ≤ Real.log (y_max ^ 3) :=
      Real.log_le_log hK_pos (hK_hi.trans (by linarith))
    have hlog3 : Real.log (y_max ^ 3) = 3 * Real.log y_max := by
      rw [← Real.rpow_natCast, Real.log_rpow hy_pos]; norm_num
    linarith
  have hfib := sum_localZeroAbscissa_le_zeroDensityFinset ψ (θ := θ) (H := H) (η := η) hy_pos K
  set Z_sum : ℝ := ∑ ρ ∈ DirichletCharacter.zeroDensityFinset ψ θ H,
    (DirichletCharacter.zeroDensityOrder ψ ρ : ℝ) * (y_max ^ (ρ.re + η) / (|ρ.im| + 1))
  have hZ_nn : 0 ≤ Z_sum := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hfib' : ∑ j ∈ Finset.range (2 * K), term_j j ≤
      8 * Real.log y_max * y_max ^ (θ + η) + 60 * Z_sum := by
    have h1 : 2 * (1 + Real.log (K : ℝ)) * y_max ^ (θ + η) ≤
        8 * Real.log y_max * y_max ^ (θ + η) := by
      have : 2 * (1 + Real.log (K : ℝ)) ≤ 8 * Real.log y_max := by linarith
      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hy_pos.le _)
    linarith [hfib, h1]
  have htotal_tri :
      ‖∑ m ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius m : ℂ) * ψ m‖ ≤
        64 * C_P + 128 * (C_B + 4) * (q : ℝ) ^ ε₁ +
          48 * C_B * B_qK * (8 * Real.log y_max * y_max ^ (θ + η) + 60 * Z_sum) := by
    set S_N := ∑ m ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius m : ℂ) * ψ m
    set P_N := (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-(K : ℝ))..(K : ℝ),
      perronContourIntegrand ψ y ((c : ℂ) + (t : ℂ) * I)
    have htri : ‖S_N‖ ≤ ‖S_N - P_N‖ + ‖P_N‖ := by
      simpa [sub_add_cancel] using norm_add_le (S_N - P_N) P_N
    have hmul_fib : 48 * C_B * B_qK * ∑ j ∈ Finset.range (2 * K), term_j j ≤
        48 * C_B * B_qK * (8 * Real.log y_max * y_max ^ (θ + η) + 60 * Z_sum) :=
      mul_le_mul_of_nonneg_left hfib' (by positivity)
    linarith [htri, hP, hP_err, hperron_int_norm, hmul_fib]
  -- Dominate every constant/outer error by `B_qK * Real.log y_max * y_max ^ (θ + η)`.
  set L_main : ℝ := Real.log y_max * y_max ^ (θ + η)
  have hL_ge1 : 1 ≤ L_main := one_le_mul_of_one_le_of_one_le hlog_y_gt1.le hy_θη_ge1
  have hB_ge1 : 1 ≤ B_qK := one_le_mul_of_one_le_of_one_le hq_pow_ge1 hy3_pow_ge1
  have hBL_ge1 : 1 ≤ B_qK * L_main := one_le_mul_of_one_le_of_one_le hB_ge1 hL_ge1
  have hq_le_BL : (q : ℝ) ^ ε₁ ≤ B_qK * L_main := by
    calc (q : ℝ) ^ ε₁ = (q : ℝ) ^ ε₁ * 1 := (mul_one _).symm
      _ ≤ (q : ℝ) ^ ε₁ * (y_max ^ (3 * ε₁) * L_main) :=
          mul_le_mul_of_nonneg_left
            (one_le_mul_of_one_le_of_one_le hy3_pow_ge1 hL_ge1) (by positivity)
      _ = B_qK * L_main := by dsimp [B_qK]; ring
  refine htotal_tri.trans ?_
  change _ ≤ C_tot * (q : ℝ) ^ ε₁ * y_max ^ (3 * ε₁) * (L_main + Z_sum)
  rw [show C_tot * (q : ℝ) ^ ε₁ * y_max ^ (3 * ε₁) * (L_main + Z_sum) =
    C_tot * (B_qK * L_main) + C_tot * B_qK * Z_sum by dsimp [B_qK]; ring]
  have h1 : 64 * C_P ≤ 64 * C_P * (B_qK * L_main) :=
    le_mul_of_one_le_right (by positivity) hBL_ge1
  have h2 : 128 * (C_B + 4) * (q : ℝ) ^ ε₁ ≤ 128 * (C_B + 4) * (B_qK * L_main) :=
    mul_le_mul_of_nonneg_left hq_le_BL (by positivity)
  have h3 : 48 * C_B * B_qK * (8 * L_main + 60 * Z_sum) ≤
      2880 * C_B * (B_qK * L_main) + C_tot * B_qK * Z_sum := by
    have hCB_le : 2880 * C_B ≤ C_tot := by dsimp [C_tot]; linarith
    have hZ_part : 2880 * C_B * B_qK * Z_sum ≤ C_tot * B_qK * Z_sum :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB_le (by positivity)) hZ_nn
    have hL_part : 384 * C_B * (B_qK * L_main) ≤ 2880 * C_B * (B_qK * L_main) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  dsimp only [C_tot]
  linarith [h1, h2, h3]

end Papers.arxiv_2204_04613
