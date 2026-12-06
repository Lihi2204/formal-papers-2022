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

public import PaperLib.NumberTheory.RiemannHypothesis.DirichletQuasi
public import Papers.arxiv_2204_04613.Basic

import PaperLib.NumberTheory.LFunctions.DirichletReciprocal
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.RootsOfUnity.Basic
import Papers.arxiv_2204_04613.MoebiusPerron
import Papers.arxiv_2204_04613.OscillatoryKernel

/-!
# Baker–Harman Conditional Möbius Exponential Sum Bound (`arXiv:2204.04613v2`)

This module proves the conditional rational-approximation estimate of Baker and Harman for the
Möbius exponential sum $S(x, \alpha) = \sum_{1 \le n \le x} \mu(n)\,e(\alpha n)$ under the
Generalized Quasi-Riemann Hypothesis `GeneralizedQuasiRiemannHypothesis a`, under standard Lean
axioms:

$$|S(x, \alpha)| \le C\, x^{a + \varepsilon}\, q^{1/2}\, (1 + x |\alpha - r / q|)^{1/2}$$

for every reduced rational $r / q$ ($q \ge 1$, $\gcd(|r|, q) = 1$) and $x \ge 1$.

The proof combines:
1. Lower-bound confinement $1 / 2 \le a$ from `GeneralizedQuasiRiemannHypothesis a` via Hardy's
   critical-line zeros of $\zeta(s)$, and trivial boundary reductions for $a \ge 1$ or
   $x^2 \le q$.
2. Continuous Abel partial summation at half-integers $y = K + 1 / 2$, truncated Perron inversion
   of $\sum_{1 \le m \le u} \mu(m)\,\psi(m)$ from `MoebiusPerron.lean`, Cauchy rectangle contour
   shifting from $c = 1 + 1 / \log(2y)$ to $\sigma_1 = a + \eta$ using uniform reciprocal bounds
   on $L(s, \psi)^{-1}$ from `DirichletReciprocal.lean`, and Fubini / fundamental-theorem-of-
   calculus reduction to the oscillatory Mellin-exponential kernel `oscIntegrand`.
3. Integrated $L^1$ stationary-phase bounds on `oscIntegrand` over $t \in [-T, T]$ from
   `OscillatoryKernel.lean`, followed by Gauss-sum / Dirichlet-character orthogonality assembly
   around $r / q$ and sub-polynomial divisor bounds when $q < x^2$.

## Main declarations

- `Papers.«arxiv-2204.04613».half_le_of_generalizedQuasiRiemannHypothesis`:
  `GeneralizedQuasiRiemannHypothesis a` forces `1 / 2 ≤ a`.
- `Papers.«arxiv-2204.04613».exists_norm_sum_moebius_mul_char_mul_stdExp_le`:
  conditional bound on Dirichlet-character-twisted Möbius exponential sums.
- `Papers.«arxiv-2204.04613».exists_norm_moebiusExpSum_le_bakerHarman`:
  Baker–Harman conditional rational-approximation bound on `moebiusExpSum`.

## Source correspondence

- `main.tex` (`arXiv:2204.04613v2`, Section 2, Lemma 2.2), citing R. C. Baker and G. Harman,
  *Exponential sums formed with the Möbius function*, J. London Math. Soc. (2) 43 (1991),
  193–198:
  `half_le_of_generalizedQuasiRiemannHypothesis`,
  `exists_norm_sum_moebius_mul_char_mul_stdExp_le`, and
  `exists_norm_moebiusExpSum_le_bakerHarman`.
-/

public section

namespace Papers.arxiv_2204_04613

open Complex Real Filter Set Finset MeasureTheory

/-! ### Section 1: Lower-bound confinement and elementary analytic helpers -/

/-- `GeneralizedQuasiRiemannHypothesis a` forces `1 / 2 ≤ a`, witnessed by Hardy's critical-line
zero of `riemannZeta`. -/
theorem half_le_of_generalizedQuasiRiemannHypothesis {a : ℝ}
    (hGQRH : GeneralizedQuasiRiemannHypothesis a) : (1 / 2 : ℝ) ≤ a :=
  le_of_not_gt fun hlt ↦ not_generalizedQuasiRiemannHypothesis_of_lt_half hlt hGQRH

private lemma card_dirichletCharacter_complex (N : ℕ) [NeZero N] :
    Fintype.card (DirichletCharacter ℂ N) = N.totient := by
  have hexp : Monoid.exponent (ZMod N)ˣ ≠ 0 :=
    Monoid.exponent_ne_zero.mpr Monoid.ExponentExists.of_finite
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod N)ˣ) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ hexp⟩, rootsOfUnity.isCyclic ℂ _⟩
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℂ} {a b : ℝ}
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, g i u) = ∑ i ∈ s, ∫ u in a..b, g i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hj_int := hg j (Finset.mem_insert_self j s)
    have hs_int : ∀ i ∈ s, IntervalIntegrable (g i) volume a b :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntervalIntegrable (fun u ↦ ∑ i ∈ s, g i u) volume a b :=
      (IntervalIntegrable.sum s hs_int).congr fun u _ ↦ by simp
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add hj_int hsum_int, ih hs_int]

private lemma hasDerivAt_stdExp_mul (γ u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ CircleMethod.stdExp (γ * x))
      ((2 * (Real.pi : ℂ) * (γ : ℂ) * I) * CircleMethod.stdExp (γ * u)) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ ((γ * x : ℝ) : ℂ)) (γ : ℂ) u := by
    simpa using ((hasDerivAt_id u).const_mul γ).ofReal_comp
  convert (hlin.const_mul (2 * (Real.pi : ℂ) * I)).cexp using 1
  · ext x; exact CircleMethod.stdExp_def (γ * x)
  · rw [CircleMethod.stdExp_def]; ring

private lemma hasDerivAt_ofReal_cpow_mul_stdExp (s : ℂ) (γ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ s * CircleMethod.stdExp (γ * x))
      (s * ((u : ℂ) ^ (s - 1) * CircleMethod.stdExp (γ * u)) +
        (2 * (Real.pi : ℂ) * (γ : ℂ) * I) * ((u : ℂ) ^ s * CircleMethod.stdExp (γ * u))) u := by
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hpow_exp := ((Real.hasDerivAt_log hu.ne').ofReal_comp.mul_const s).cexp
  have hpow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ s) (s * (u : ℂ) ^ (s - 1)) u := by
    refine (hpow_exp.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hu] with x (hx : 0 < x)
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        Complex.ofReal_log hx.le]
    · rw [show Complex.exp ((Real.log u : ℂ) * s) = (u : ℂ) ^ s by
        rw [Complex.cpow_def_of_ne_zero hu0, Complex.ofReal_log hu.le],
        Complex.ofReal_inv, Complex.cpow_sub _ _ hu0, Complex.cpow_one, div_eq_mul_inv]; ring
  convert hpow.mul (hasDerivAt_stdExp_mul γ u) using 1; ring

private lemma integral_inv_norm_add_mul_I_le {σ T : ℝ} (hσ : 1 / 2 ≤ σ) (hT : 2 ≤ T) :
    ∫ t in (-T)..T, ‖(σ : ℂ) + (t : ℂ) * I‖⁻¹ ≤ 4 + 2 * Real.log T := by
  set g : ℝ → ℝ := fun t ↦ ‖(σ : ℂ) + (t : ℂ) * I‖⁻¹
  have hg_pos : ∀ t : ℝ, 0 < ‖(σ : ℂ) + (t : ℂ) * I‖ := fun t ↦ by
    have hle := Complex.abs_re_le_norm ((σ : ℂ) + (t : ℂ) * I)
    rw [show ((σ : ℂ) + (t : ℂ) * I).re = σ by simp, abs_of_pos (by linarith)] at hle; linarith
  have hg_cont : Continuous g := Continuous.inv₀ (by fun_prop) fun t ↦ (hg_pos t).ne'
  have hsplit1 : ∫ t in (-T)..T, g t = (∫ t in (-T)..(-1), g t) + ∫ t in (-1 : ℝ)..T, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have hsplit2 : ∫ t in (-1 : ℝ)..T, g t = (∫ t in (-1 : ℝ)..1, g t) + ∫ t in (1 : ℝ)..T, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have h_even : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
    dsimp only [g]
    rw [← show starRingEnd ℂ ((σ : ℂ) + (t : ℂ) * I) = (σ : ℂ) + ((-t : ℝ) : ℂ) * I by simp,
      Complex.norm_conj]
  have hleft_eq : ∫ t in (-T)..(-1), g t = ∫ t in (1 : ℝ)..T, g t := by
    have hcomp := intervalIntegral.integral_comp_neg (a := 1) (b := T) g
    simp only [h_even] at hcomp; exact hcomp.symm
  have hmid : ∫ t in (-1 : ℝ)..1, g t ≤ 4 := by
    have hle : ∀ t ∈ Set.Icc (-1 : ℝ) 1, g t ≤ 2 := fun t _ ↦ by
      have h1 := Complex.abs_re_le_norm ((σ : ℂ) + (t : ℂ) * I)
      rw [show ((σ : ℂ) + (t : ℂ) * I).re = σ by simp, abs_of_pos (by linarith)] at h1
      exact inv_anti₀ (by norm_num) (hσ.trans h1) |>.trans_eq (by norm_num)
    exact (intervalIntegral.integral_mono_on (by norm_num)
      (hg_cont.intervalIntegrable _ _) intervalIntegrable_const hle).trans_eq (by simp; norm_num)
  have hright : ∫ t in (1 : ℝ)..T, g t ≤ Real.log T := by
    have hinv_int : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 1 T :=
      (continuousOn_id.inv₀ fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht; dsimp; linarith [ht.1]).intervalIntegrable
    have hle : ∀ t ∈ Set.Icc (1 : ℝ) T, g t ≤ t⁻¹ := fun t ht ↦ by
      have h1 := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I)
      rw [show ((σ : ℂ) + (t : ℂ) * I).im = t by simp, abs_of_pos (by linarith [ht.1])] at h1
      exact inv_anti₀ (by linarith [ht.1]) h1
    exact (intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
      hinv_int hle).trans_eq
      ((integral_inv_of_pos zero_lt_one (by linarith)).trans (by rw [div_one]))
  rw [hsplit1, hsplit2, hleft_eq]; linarith

private lemma log_two_mul_sq_le_rpow {y β : ℝ} (hy : 1 ≤ y) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (Real.log (2 * y)) ^ 2 ≤ (4 / β ^ 2) * y ^ (2 * β) := by
  have hy_pos : 0 < y := by linarith
  have h2y_pos : 0 < 2 * y := by linarith
  have hlog_pow : Real.log ((2 * y) ^ β) ≤ (2 * y) ^ β :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2y_pos β)).trans (by linarith)
  rw [Real.log_rpow h2y_pos] at hlog_pow
  have hlog_le : Real.log (2 * y) ≤ (2 / β) * y ^ β := by
    have h1 : Real.log (2 * y) ≤ (2 * y) ^ β / β := (le_div_iff₀' hβ0).mpr hlog_pow
    rw [Real.mul_rpow zero_le_two hy_pos.le] at h1
    have h2β : (2 : ℝ) ^ β ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hβ1).trans_eq (Real.rpow_one 2)
    exact h1.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2β (by positivity)) hβ0.le).trans_eq (by ring))
  calc (Real.log (2 * y)) ^ 2
      ≤ ((2 / β) * y ^ β) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2
    _ = (4 / β ^ 2) * (y ^ β) ^ (2 : ℕ) := by ring
    _ = (4 / β ^ 2) * y ^ (2 * β) := by
        rw [← Real.rpow_natCast (y ^ β) 2, ← Real.rpow_mul hy_pos.le]; ring_nf

private lemma rpow_one_add_inv_log_two_mul_le_three_mul {y : ℝ} (hy : 1 ≤ y) :
    y ^ (1 + 1 / Real.log (2 * y)) ≤ 3 * y := by
  have hy_pos : 0 < y := by linarith
  have hlog2y_pos : 0 < Real.log (2 * y) := Real.log_pos (by linarith)
  rw [Real.rpow_add hy_pos, Real.rpow_one, mul_comm y _]
  refine mul_le_mul_of_nonneg_right ?_ hy_pos.le
  rw [Real.rpow_def_of_pos hy_pos]
  have hexp_le : Real.log y * (1 / Real.log (2 * y)) ≤ 1 := by
    rw [mul_one_div, div_le_one hlog2y_pos]; exact Real.log_le_log hy_pos (by linarith)
  exact (Real.exp_le_exp.mpr hexp_le).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

/-! ### Section 2: Continuous Abel summation and shifted Perron contour identities -/

private noncomputable def perronLineIntegral {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (σ T u : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
    DirichletCharacter.invLFunction ψ ((σ : ℂ) + (t : ℂ) * I) *
      (u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)

private lemma perronLineIntegral_eq_inv_of_one_lt {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {c : ℝ} (hc : 1 < c) (T u : ℝ) :
    perronLineIntegral ψ c T u =
      (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
        (ψ.LFunction ((c : ℂ) + (t : ℂ) * I))⁻¹ *
          (u : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) := by
  dsimp only [perronLineIntegral]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hre : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simp [hc]
  rw [DirichletCharacter.invLFunction_eq_inv_of_one_lt_re ψ hre]

private lemma sum_Icc_mul_stdExp_eq_abel_integral (f : ℕ → ℂ) {K : ℕ} (hK : 1 ≤ K) (γ : ℝ) :
    let y : ℝ := (K : ℝ) + 1 / 2
    IntervalIntegrable
      (fun u : ℝ ↦ (∑ m ∈ Finset.Icc 1 ⌊u⌋₊, f m) * CircleMethod.stdExp (γ * u))
      volume 1 y ∧
    ∑ m ∈ Finset.Icc 1 K, f m * CircleMethod.stdExp (γ * (m : ℝ)) =
      (∑ m ∈ Finset.Icc 1 ⌊y⌋₊, f m) * CircleMethod.stdExp (γ * y) -
        (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
          ∫ u in (1 : ℝ)..y, (∑ m ∈ Finset.Icc 1 ⌊u⌋₊, f m) * CircleMethod.stdExp (γ * u) := by
  intro y
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hy1 : 1 ≤ y := by dsimp only [y]; linarith
  have hfloor_y : ⌊y⌋₊ = K := by
    apply Nat.floor_eq_iff (by linarith) |>.mpr
    dsimp only [y]; constructor <;> linarith
  have hsum_ind : ∀ u ∈ Set.uIcc 1 y,
      (∑ m ∈ Finset.Icc 1 ⌊u⌋₊, f m) * CircleMethod.stdExp (γ * u) =
        ∑ m ∈ Finset.Icc 1 K,
          (Set.Ici (m : ℝ)).indicator (fun x ↦ f m * CircleMethod.stdExp (γ * x)) u := by
    intro u hu
    rw [Set.uIcc_of_le hy1] at hu
    have hu_nn : 0 ≤ u := by linarith [hu.1]
    have hfl_le : ⌊u⌋₊ ≤ K := hfloor_y ▸ Nat.floor_mono hu.2
    have hfilt : Finset.Icc 1 ⌊u⌋₊ = (Finset.Icc 1 K).filter (fun m : ℕ ↦ (m : ℝ) ≤ u) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_filter, Nat.le_floor_iff hu_nn]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (Nat.le_floor_iff hu_nn).mpr h2 |>.trans hfl_le⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hfilt, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_Ici]
  have hcont_exp : ∀ m : ℕ, Continuous (fun x : ℝ ↦ f m * CircleMethod.stdExp (γ * x)) :=
    fun m ↦ continuous_const.mul
      (CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id))
  have hind_int : ∀ m ∈ Finset.Icc 1 K,
      IntervalIntegrable
        ((Set.Ici (m : ℝ)).indicator (fun x ↦ f m * CircleMethod.stdExp (γ * x)))
        volume 1 y := fun m _ ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy1).mpr
      (((hcont_exp m).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
        measurableSet_Ici)
  have hA_int : IntervalIntegrable
      (fun u : ℝ ↦ (∑ m ∈ Finset.Icc 1 ⌊u⌋₊, f m) * CircleMethod.stdExp (γ * u)) volume 1 y := by
    refine (IntervalIntegrable.sum (Finset.Icc 1 K) hind_int).congr fun u hu ↦ ?_
    simp only [Finset.sum_apply]
    exact (hsum_ind u (Set.uIoc_subset_uIcc hu)).symm
  refine ⟨hA_int, ?_⟩
  have hint_eq :
      ∫ u in (1 : ℝ)..y, (∑ m ∈ Finset.Icc 1 ⌊u⌋₊, f m) * CircleMethod.stdExp (γ * u) =
        ∑ m ∈ Finset.Icc 1 K,
          ∫ u in (1 : ℝ)..y,
            (Set.Ici (m : ℝ)).indicator (fun x ↦ f m * CircleMethod.stdExp (γ * x)) u := by
    rw [intervalIntegral.integral_congr hsum_ind,
      intervalIntegral_finset_sum (Finset.Icc 1 K) hind_int]
  have hterm : ∀ m ∈ Finset.Icc 1 K,
      (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
        (∫ u in (1 : ℝ)..y,
          (Set.Ici (m : ℝ)).indicator (fun x ↦ f m * CircleMethod.stdExp (γ * x)) u) =
        f m * CircleMethod.stdExp (γ * y) - f m * CircleMethod.stdExp (γ * (m : ℝ)) := by
    intro m hm
    obtain ⟨hm1, hmK⟩ := Finset.mem_Icc.mp hm
    have hm_lo : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hm_hi : (m : ℝ) ≤ y := by
      have : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast hmK
      dsimp only [y]; linarith
    set gm : ℝ → ℂ := (Set.Ici (m : ℝ)).indicator (fun x ↦ f m * CircleMethod.stdExp (γ * x))
    have hint_left : IntervalIntegrable gm volume 1 (m : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hm_lo).mpr
        (((hcont_exp m).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
          measurableSet_Ici)
    have hint_right : IntervalIntegrable gm volume (m : ℝ) y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hm_hi).mpr
        (((hcont_exp m).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
          measurableSet_Ici)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
    have hzero_left : ∫ u in (1 : ℝ)..(m : ℝ), gm u = 0 := by
      have hne_ae : ∀ᵐ u : ℝ ∂volume, u ≠ (m : ℝ) := ae_iff.mpr (by simp)
      have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc 1 (m : ℝ) → gm u = 0 := by
        filter_upwards [hne_ae] with u hu_ne hu_mem
        rw [Set.uIoc_of_le hm_lo] at hu_mem
        exact Set.indicator_of_notMem (not_le.mpr (lt_of_le_of_ne hu_mem.2 hu_ne)) _
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    have hright_eq : ∫ u in (m : ℝ)..y, gm u =
        f m * ∫ u in (m : ℝ)..y, CircleMethod.stdExp (γ * u) :=
      (intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hm_hi] at hu; exact Set.indicator_of_mem hu.1 _).trans
        (intervalIntegral.integral_const_mul _ _)
    rw [hzero_left, zero_add, hright_eq, ← mul_left_comm (f m),
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ hasDerivAt_stdExp_mul γ u)
        ((continuous_const.mul (CircleMethod.continuous_stdExp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
    ring
  rw [hfloor_y, hint_eq, Finset.mul_sum, Finset.sum_congr rfl hterm,
    Finset.sum_sub_distrib, ← Finset.sum_mul]; ring

private lemma continuous_invLFunction_vertical {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {a σ : ℝ} (hGQRH : GeneralizedQuasiRiemannHypothesis a) (haσ : a < σ) :
    Continuous (fun t : ℝ ↦ DirichletCharacter.invLFunction ψ ((σ : ℂ) + (t : ℂ) * I)) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hre : a < ((σ : ℂ) + (t : ℂ) * I).re := by simp [haσ]
  have hzero : (ψ = 1 ∧ (σ : ℂ) + (t : ℂ) * I = 1) ∨
      ψ.LFunction ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
    by_cases h1 : ψ = 1 ∧ (σ : ℂ) + (t : ℂ) * I = 1
    · exact Or.inl h1
    · exact Or.inr (hGQRH.LFunction_ne_zero ψ hre (not_and_or.mp h1))
  exact ContinuousAt.comp (g := DirichletCharacter.invLFunction ψ)
    (f := fun x : ℝ ↦ (σ : ℂ) + (x : ℂ) * I)
    (DirichletCharacter.differentiableAt_invLFunction ψ hzero).continuousAt
    (by fun_prop : Continuous fun x : ℝ ↦ (σ : ℂ) + (x : ℂ) * I).continuousAt

private lemma continuous_perronLineIntegral {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {a σ T : ℝ} (hGQRH : GeneralizedQuasiRiemannHypothesis a) (hσ0 : 0 < σ) (haσ : a < σ) :
    ContinuousOn (perronLineIntegral ψ σ T) (Set.Ici 1) := by
  have hL_cont := continuous_invLFunction_vertical ψ hGQRH haσ
  have hs_ne : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * I ≠ 0 := fun t h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  set F : ℝ → ℝ → ℂ := fun u t ↦
    DirichletCharacter.invLFunction ψ ((σ : ℂ) + (t : ℂ) * I) *
      ((max (1 / 2 : ℝ) u : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)
  have hpos : ∀ u : ℝ, 0 < max (1 / 2 : ℝ) u := fun u ↦
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hF_cont : Continuous F.uncurry := by
    have hpow_eq : (fun p : ℝ × ℝ ↦
        ((max (1 / 2 : ℝ) p.1 : ℝ) : ℂ) ^ ((σ : ℂ) + (p.2 : ℂ) * I)) =
        fun p : ℝ × ℝ ↦ Complex.exp
          ((Real.log (max (1 / 2 : ℝ) p.1) : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)) := by
      ext p
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hpos p.1).ne'),
        Complex.ofReal_log (hpos p.1).le]
    have hmax : Continuous fun p : ℝ × ℝ ↦ max (1 / 2 : ℝ) p.1 :=
      continuous_const.max continuous_fst
    have hpow_cont : Continuous fun p : ℝ × ℝ ↦
        ((max (1 / 2 : ℝ) p.1 : ℝ) : ℂ) ^ ((σ : ℂ) + (p.2 : ℂ) * I) := by
      rw [hpow_eq]
      refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul (by fun_prop))
      exact hmax.log fun p ↦ (hpos p.1).ne'
    exact ((hL_cont.comp continuous_snd).mul hpow_cont).div (by fun_prop) fun p ↦ hs_ne p.2
  have hparam : Continuous fun u : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T, F u t :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont (-T) T)
  refine hparam.continuousOn.congr fun u (hu : 1 ≤ u) ↦ ?_
  dsimp only [perronLineIntegral, F]
  congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [max_eq_right (by linarith)]

private lemma norm_perronLineIntegral_sub_shifted_le {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) {a σ₁ c T y u δ C_L : ℝ}
    (hGQRH : GeneralizedQuasiRiemannHypothesis a)
    (hσ₁0 : 1 / 2 ≤ σ₁) (haσ₁ : a < σ₁) (hσ₁c : σ₁ ≤ c) (hc2 : c ≤ 2)
    (hT : 0 < T) (hu1 : 1 ≤ u) (huy : u ≤ y)
    (hCL : ∀ s : ℂ, σ₁ ≤ s.re → ‖DirichletCharacter.invLFunction ψ s‖ ≤
      C_L * ((q : ℝ) * (|s.im| + 4)) ^ δ) (hCL_pos : 0 < C_L) :
    ‖perronLineIntegral ψ c T u - perronLineIntegral ψ σ₁ T u‖ ≤
      4 * C_L * ((q : ℝ) * (T + 4)) ^ δ * y ^ c / T := by
  have hy_pos : 0 < y := by linarith
  have hqT_nn : 0 ≤ ((q : ℝ) * (T + 4)) ^ δ :=
    Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg q) (by linarith)) δ
  have hyc_nn : 0 ≤ y ^ c := Real.rpow_nonneg hy_pos.le c
  set g : ℂ → ℂ := fun s ↦ DirichletCharacter.invLFunction ψ s * (u : ℂ) ^ s / s
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hdiff : ∀ s ∈ Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T, DifferentiableAt ℂ g s := by
    intro s hs
    rw [Set.uIcc_of_le hσ₁c] at hs
    have hs_re : a < s.re := lt_of_lt_of_le haσ₁ hs.1.1
    have hs_pos : 0 < s.re := by linarith [hs.1.1]
    have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs_pos
    have hzero : (ψ = 1 ∧ s = 1) ∨ ψ.LFunction s ≠ 0 := by
      by_cases h1 : ψ = 1 ∧ s = 1
      · exact Or.inl h1
      · exact Or.inr (hGQRH.LFunction_ne_zero ψ hs_re (not_and_or.mp h1))
    exact ((DirichletCharacter.differentiableAt_invLFunction ψ hzero).mul
      (differentiableAt_id.const_cpow (Or.inl hu0))).div differentiableAt_id hs0
  set z : ℂ := (σ₁ : ℂ) + ((-T : ℝ) : ℂ) * I
  set w : ℂ := (c : ℂ) + (T : ℂ) * I
  have hz_re : z.re = σ₁ := by simp [z]
  have hz_im : z.im = -T := by simp [z]
  have hw_re : w.re = c := by simp [w]
  have hw_im : w.im = T := by simp [w]
  have hH : DifferentiableOn ℂ g (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    rw [hz_re, hw_re, hz_im, hw_im]; exact fun s hs ↦ (hdiff s hs).differentiableWithinAt
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z w hH
  simp only [hz_re, hw_re, hz_im, hw_im, smul_eq_mul] at hcauchy
  have hdiff_eq : perronLineIntegral ψ c T u - perronLineIntegral ψ σ₁ T u =
      (-I / (2 * (Real.pi : ℂ))) *
        ((∫ x in σ₁..c, g ((x : ℂ) + (T : ℂ) * I)) -
          ∫ x in σ₁..c, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
    dsimp only [perronLineIntegral, g]
    have hI_vert : I * (∫ t in (-T)..T, g ((c : ℂ) + (t : ℂ) * I)) -
          I * (∫ t in (-T)..T, g ((σ₁ : ℂ) + (t : ℂ) * I)) =
        (∫ x in σ₁..c, g ((x : ℂ) + (T : ℂ) * I)) -
          ∫ x in σ₁..c, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I) := by linear_combination hcauchy
    have hII : (-I / (2 * (Real.pi : ℂ))) * I = 1 / (2 * (Real.pi : ℂ)) := by
      rw [div_mul_eq_mul_div, neg_mul, I_mul_I, neg_neg]
    rw [← hI_vert, mul_sub, ← mul_assoc, ← mul_assoc, hII]
  have hseg_bound : ∀ t₀ : ℝ, |t₀| = T →
      ‖∫ x in σ₁..c, g ((x : ℂ) + (t₀ : ℂ) * I)‖ ≤
        2 * C_L * ((q : ℝ) * (T + 4)) ^ δ * y ^ c / T := by
    intro t₀ ht₀
    set B : ℝ := C_L * ((q : ℝ) * (T + 4)) ^ δ * y ^ c / T
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hpt : ∀ x ∈ Set.Ioc σ₁ c, ‖g ((x : ℂ) + (t₀ : ℂ) * I)‖ ≤ B := by
      intro x hx
      dsimp only [g, B]; rw [norm_div, norm_mul]
      have hre : ((x : ℂ) + (t₀ : ℂ) * I).re = x := by simp
      have him : ((x : ℂ) + (t₀ : ℂ) * I).im = t₀ := by simp
      have hL_le : ‖DirichletCharacter.invLFunction ψ ((x : ℂ) + (t₀ : ℂ) * I)‖ ≤
          C_L * ((q : ℝ) * (T + 4)) ^ δ := by
        have := hCL ((x : ℂ) + (t₀ : ℂ) * I) (by rw [hre]; exact hx.1.le)
        rwa [him, ht₀] at this
      have hpow_le : ‖(u : ℂ) ^ ((x : ℂ) + (t₀ : ℂ) * I)‖ ≤ y ^ c := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hre]
        exact (Real.rpow_le_rpow (by linarith) huy (by linarith [hx.1])).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hx.2)
      have hnorm_s : T ≤ ‖(x : ℂ) + (t₀ : ℂ) * I‖ := by
        have := Complex.abs_im_le_norm ((x : ℂ) + (t₀ : ℂ) * I); rwa [him, ht₀] at this
      exact (div_le_div_of_nonneg_right
        (mul_le_mul hL_le hpow_le (norm_nonneg _) (by positivity)) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) hT hnorm_s)
    calc ‖∫ x in σ₁..c, g ((x : ℂ) + (t₀ : ℂ) * I)‖
        ≤ ∫ _x in σ₁..c, B := intervalIntegral.norm_integral_le_of_norm_le hσ₁c
            (Filter.Eventually.of_forall hpt) intervalIntegrable_const
      _ = (c - σ₁) * B := by simp [smul_eq_mul]
      _ ≤ 2 * B := mul_le_mul_of_nonneg_right (by linarith) hB_nn
      _ = 2 * C_L * ((q : ℝ) * (T + 4)) ^ δ * y ^ c / T := by dsimp only [B]; ring
  rw [hdiff_eq, norm_mul]
  have hpi_inv : ‖-I / (2 * (Real.pi : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_neg, norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) (by positivity)
  have hsub_le : ‖(∫ x in σ₁..c, g ((x : ℂ) + (T : ℂ) * I)) -
      ∫ x in σ₁..c, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
      4 * C_L * ((q : ℝ) * (T + 4)) ^ δ * y ^ c / T :=
    (norm_sub_le _ _).trans ((add_le_add (hseg_bound T (abs_of_pos hT))
      (hseg_bound (-T) (by rw [abs_neg, abs_of_pos hT]))).trans_eq (by ring))
  exact (mul_le_mul hpi_inv hsub_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma perron_integrand_sub_eq (L A B C D s : ℂ) :
    L * A / s * B - C * ((L / s) * D) = L * ((A * B - C * D) / s) := by
  ring

private lemma shifted_perron_abel_eq_oscIntegrand {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) {a σ₁ T y : ℝ} (γ : ℝ)
    (hGQRH : GeneralizedQuasiRiemannHypothesis a)
    (hσ₁0 : 1 / 2 ≤ σ₁) (haσ₁ : a < σ₁) (hy : 1 ≤ y) :
    perronLineIntegral ψ σ₁ T y * CircleMethod.stdExp (γ * y) -
        (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
          ∫ u in (1 : ℝ)..y, perronLineIntegral ψ σ₁ T u * CircleMethod.stdExp (γ * u) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
        DirichletCharacter.invLFunction ψ ((σ₁ : ℂ) + (t : ℂ) * I) *
          (CircleMethod.stdExp γ / ((σ₁ : ℂ) + (t : ℂ) * I) +
            ∫ u in (1 : ℝ)..y, oscIntegrand σ₁ t γ u) := by
  have hL_cont := continuous_invLFunction_vertical ψ hGQRH haσ₁
  have hs_ne : ∀ t : ℝ, (σ₁ : ℂ) + (t : ℂ) * I ≠ 0 := fun t h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  set F : ℝ → ℝ → ℂ := fun u t ↦
    DirichletCharacter.invLFunction ψ ((σ₁ : ℂ) + (t : ℂ) * I) / ((σ₁ : ℂ) + (t : ℂ) * I) *
      ((u : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I) * CircleMethod.stdExp (γ * u))
  have hF_contOn : ContinuousOn F.uncurry (Set.uIcc 1 y ×ˢ Set.uIcc (-T) T) := by
    have hu_pos : ∀ p ∈ Set.uIcc 1 y ×ˢ Set.uIcc (-T) T, 0 < p.1 := fun p hp ↦ by
      rw [Set.uIcc_of_le hy] at hp; linarith [hp.1.1]
    have hpow_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ ((σ₁ : ℂ) + (p.2 : ℂ) * I))
        (Set.uIcc 1 y ×ˢ Set.uIcc (-T) T) := by
      refine ContinuousOn.congr (f := fun p : ℝ × ℝ ↦
          Complex.exp ((Real.log p.1 : ℂ) * ((σ₁ : ℂ) + (p.2 : ℂ) * I))) ?_ fun p hp ↦ ?_
      · refine Complex.continuous_exp.comp_continuousOn ?_
        refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul (by fun_prop)
        exact continuousOn_fst.log fun p hp ↦ (hu_pos p hp).ne'
      · dsimp only
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hu_pos p hp).ne'),
          ← Complex.ofReal_log (hu_pos p hp).le]
    refine (((hL_cont.comp continuous_snd).continuousOn.div (by fun_prop) fun p _ ↦
      hs_ne p.2)).mul (hpow_cont.mul ?_)
    exact (CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_fst)).continuousOn
  have hF_int : IntegrableOn F.uncurry (Set.uIoc 1 y ×ˢ Set.uIoc (-T) T) :=
    (hF_contOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hswap : ∫ u in (1 : ℝ)..y, perronLineIntegral ψ σ₁ T u * CircleMethod.stdExp (γ * u) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
        (DirichletCharacter.invLFunction ψ ((σ₁ : ℂ) + (t : ℂ) * I) /
          ((σ₁ : ℂ) + (t : ℂ) * I)) *
          ∫ u in (1 : ℝ)..y,
            (u : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I) * CircleMethod.stdExp (γ * u) := by
    have h1 : ∀ u : ℝ, perronLineIntegral ψ σ₁ T u * CircleMethod.stdExp (γ * u) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T, F u t := fun u ↦ by
      dsimp only [perronLineIntegral, F]
      rw [mul_assoc, ← intervalIntegral.integral_mul_const]
      congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by ring
    simp_rw [h1, intervalIntegral.integral_const_mul]
    congr 1
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hF_int]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [F]; rw [intervalIntegral.integral_const_mul]
  have hu_mul_osc : ∀ (t : ℝ), EqOn
      (fun u : ℝ ↦ (u : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I) * CircleMethod.stdExp (γ * u))
      (fun u : ℝ ↦ (u : ℂ) * oscIntegrand σ₁ t γ u) (Set.uIcc 1 y) := by
    intro t u hu
    rw [Set.uIcc_of_le hy] at hu
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hu.1])
    have hs_sub : ((σ₁ : ℂ) + (t : ℂ) * I) - 1 = ((σ₁ - 1 : ℝ) : ℂ) + (t : ℂ) * I := by
      push_cast; ring
    dsimp only
    rw [oscIntegrand_def, ← hs_sub, Complex.cpow_sub _ _ hu0, Complex.cpow_one]
    field_simp [hu0]
  have hftc_t : ∀ t : ℝ,
      ((y : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I) * CircleMethod.stdExp (γ * y) -
        (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
          ∫ u in (1 : ℝ)..y, (u : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I) * CircleMethod.stdExp (γ * u)) /
        ((σ₁ : ℂ) + (t : ℂ) * I) =
      CircleMethod.stdExp γ / ((σ₁ : ℂ) + (t : ℂ) * I) +
        ∫ u in (1 : ℝ)..y, oscIntegrand σ₁ t γ u := by
    intro t
    set s : ℂ := (σ₁ : ℂ) + (t : ℂ) * I
    have hs0 : s ≠ 0 := hs_ne t
    have hs_sub : s - 1 = ((σ₁ - 1 : ℝ) : ℂ) + (t : ℂ) * I := by
      dsimp only [s]; push_cast; ring
    have hosc_int : IntervalIntegrable (oscIntegrand σ₁ t γ) volume 1 y :=
      (continuousOn_oscIntegrand σ₁ t γ fun u hu ↦ by
        rw [Set.uIcc_of_le hy] at hu; linarith [hu.1]).intervalIntegrable
    have hu_pow_int : IntervalIntegrable
        (fun u : ℝ ↦ (u : ℂ) ^ s * CircleMethod.stdExp (γ * u)) volume 1 y := by
      refine (ContinuousOn.congr (f := fun u : ℝ ↦ (u : ℂ) * oscIntegrand σ₁ t γ u) ?_
        (hu_mul_osc t)).intervalIntegrable
      exact Complex.continuous_ofReal.continuousOn.mul (continuousOn_oscIntegrand σ₁ t γ
        fun u hu ↦ by rw [Set.uIcc_of_le hy] at hu; linarith [hu.1])
    have hderiv_int : ∫ u in (1 : ℝ)..y,
        (s * oscIntegrand σ₁ t γ u +
          (2 * (Real.pi : ℂ) * (γ : ℂ) * I) * ((u : ℂ) ^ s * CircleMethod.stdExp (γ * u))) =
        (y : ℂ) ^ s * CircleMethod.stdExp (γ * y) - CircleMethod.stdExp γ := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ (u : ℂ) ^ s * CircleMethod.stdExp (γ * u))
        (f' := fun u : ℝ ↦ s * oscIntegrand σ₁ t γ u +
          (2 * (Real.pi : ℂ) * (γ : ℂ) * I) * ((u : ℂ) ^ s * CircleMethod.stdExp (γ * u)))
        (fun u hu ↦ by
          rw [Set.uIcc_of_le hy] at hu
          have hd := hasDerivAt_ofReal_cpow_mul_stdExp s γ (show 0 < u by linarith [hu.1])
          rwa [hs_sub, ← oscIntegrand_def] at hd)
        ((hosc_int.const_mul s).add (hu_pow_int.const_mul _))
      simpa using hftc
    rw [intervalIntegral.integral_add (hosc_int.const_mul s) (hu_pow_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hderiv_int
    have hnum_eq :
        (y : ℂ) ^ s * CircleMethod.stdExp (γ * y) -
          (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
            (∫ u in (1 : ℝ)..y, (u : ℂ) ^ s * CircleMethod.stdExp (γ * u)) =
        CircleMethod.stdExp γ + s * ∫ u in (1 : ℝ)..y, oscIntegrand σ₁ t γ u := by
      linear_combination -hderiv_int
    rw [hnum_eq, add_div, mul_div_cancel_left₀ _ hs0]
  have hInt1 : IntervalIntegrable
      (fun t : ℝ ↦ DirichletCharacter.invLFunction ψ ((σ₁ : ℂ) + (t : ℂ) * I) *
        (y : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I) / ((σ₁ : ℂ) + (t : ℂ) * I) *
        CircleMethod.stdExp (γ * y)) volume (-T) T := by
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hpow_t : Continuous (fun t : ℝ ↦ (y : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I)) := by
      have heq : (fun t : ℝ ↦ (y : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I)) =
          fun t : ℝ ↦ Complex.exp (Complex.log (y : ℂ) * ((σ₁ : ℂ) + (t : ℂ) * I)) :=
        funext fun t ↦ Complex.cpow_def_of_ne_zero hy0 _
      rw [heq]; fun_prop
    exact (((hL_cont.mul hpow_t).div (by fun_prop) hs_ne).mul continuous_const).intervalIntegrable
      _ _
  have hInt2 : IntervalIntegrable
      (fun t : ℝ ↦ (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
        ((DirichletCharacter.invLFunction ψ ((σ₁ : ℂ) + (t : ℂ) * I) /
          ((σ₁ : ℂ) + (t : ℂ) * I)) *
          ∫ u in (1 : ℝ)..y, (u : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I) * CircleMethod.stdExp (γ * u)))
      volume (-T) T := by
    have hparam_u : Continuous fun t : ℝ ↦
        ∫ u in (1 : ℝ)..y, (u : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I) * CircleMethod.stdExp (γ * u) := by
      set H : ℝ → ℝ → ℂ := fun t u ↦
        ((max (1 / 2 : ℝ) u : ℝ) : ℂ) * oscIntegrand σ₁ t γ (max (1 / 2 : ℝ) u)
      have hpos : ∀ u : ℝ, 0 < max (1 / 2 : ℝ) u := fun u ↦
        lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hH_cont : Continuous H.uncurry := by
        have hmax : Continuous fun p : ℝ × ℝ ↦ max (1 / 2 : ℝ) p.2 :=
          continuous_const.max continuous_snd
        have hpow_eq : (fun p : ℝ × ℝ ↦ oscIntegrand σ₁ p.1 γ (max (1 / 2 : ℝ) p.2)) =
            fun p : ℝ × ℝ ↦
              Complex.exp ((Real.log (max (1 / 2 : ℝ) p.2) : ℂ) *
                (((σ₁ - 1 : ℝ) : ℂ) + (p.1 : ℂ) * I)) *
                CircleMethod.stdExp (γ * max (1 / 2 : ℝ) p.2) := by
          ext p
          rw [oscIntegrand_def,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hpos p.2).ne'),
            Complex.ofReal_log (hpos p.2).le]
        refine (Complex.continuous_ofReal.comp hmax).mul ?_
        rw [hpow_eq]
        refine (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul
          (by fun_prop))).mul
          (CircleMethod.continuous_stdExp.comp (continuous_const.mul hmax))
        exact hmax.log fun p ↦ (hpos p.2).ne'
      refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hH_cont 1 y).congr fun t ↦ intervalIntegral.integral_congr fun u hu ↦ ?_
      have hu_eq := hu_mul_osc t hu
      rw [Set.uIcc_of_le hy] at hu
      dsimp only [H]
      rw [max_eq_right (by linarith [hu.1])]
      exact hu_eq.symm
    exact (continuous_const.mul
      (((hL_cont.div (by fun_prop) hs_ne).mul hparam_u))).intervalIntegrable _ _
  rw [hswap]
  dsimp only [perronLineIntegral]
  set c₁ : ℂ := 1 / (2 * (Real.pi : ℂ))
  set c₂ : ℂ := 2 * (Real.pi : ℂ) * (γ : ℂ) * I
  have hpull1 : c₁ * (∫ t in (-T)..T,
        DirichletCharacter.invLFunction ψ ((σ₁ : ℂ) + (t : ℂ) * I) *
          (y : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I) / ((σ₁ : ℂ) + (t : ℂ) * I)) *
        CircleMethod.stdExp (γ * y) =
      c₁ * ∫ t in (-T)..T,
        DirichletCharacter.invLFunction ψ ((σ₁ : ℂ) + (t : ℂ) * I) *
          (y : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I) / ((σ₁ : ℂ) + (t : ℂ) * I) *
          CircleMethod.stdExp (γ * y) := by
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
  have hpull2 : c₂ * (c₁ * ∫ t in (-T)..T,
        (DirichletCharacter.invLFunction ψ ((σ₁ : ℂ) + (t : ℂ) * I) /
          ((σ₁ : ℂ) + (t : ℂ) * I)) *
          ∫ u in (1 : ℝ)..y, (u : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I) * CircleMethod.stdExp (γ * u)) =
      c₁ * ∫ t in (-T)..T,
        c₂ * ((DirichletCharacter.invLFunction ψ ((σ₁ : ℂ) + (t : ℂ) * I) /
          ((σ₁ : ℂ) + (t : ℂ) * I)) *
          ∫ u in (1 : ℝ)..y,
            (u : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I) * CircleMethod.stdExp (γ * u)) := by
    rw [← mul_assoc c₂ c₁, mul_comm c₂ c₁, mul_assoc c₁ c₂,
      ← intervalIntegral.integral_const_mul c₂]
  rw [hpull1, hpull2, ← mul_sub, ← intervalIntegral.integral_sub hInt1 hInt2]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [perron_integrand_sub_eq, hftc_t t]

/-! ### Section 3: Conditional Dirichlet-character-twisted Möbius exponential sum bound -/

private lemma four_mul_two_mul_three_div_pow_four {a b y : ℝ} (hy : y ≠ 0) :
    4 * a * (2 * b * y) * (3 * y) / y ^ 4 = 24 * a * b / y ^ 2 := by
  field_simp [hy]
  ring

private lemma norm_2pi_mul_gamma_mul_I (γ : ℝ) :
    ‖2 * (Real.pi : ℂ) * (γ : ℂ) * I‖ = 2 * Real.pi * |γ| := by
  rw [norm_mul, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_perron_truncation_error_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {K : ℕ} {γ C_P1 C_P2 : ℝ} (hK4 : 4 ≤ K) (hγK : |γ| ≤ (K : ℝ))
    (hC_P1 : 0 < C_P1) (hC_P2 : 0 < C_P2)
    (hP1 : ∀ (N : ℕ) {T : ℝ}, 1 ≤ N → 0 < T →
      let y : ℝ := (N : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log (2 * y)
      ‖(∑ m ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius m : ℂ) * ψ m) -
          (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
            (ψ.LFunction ((c : ℂ) + (t : ℂ) * I))⁻¹ *
              (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
        C_P1 * y * Real.log (2 * y) / T)
    (hP2 : ∀ {y T : ℝ}, 2 ≤ y → 2 ≤ T →
      let c : ℝ := 1 + 1 / Real.log (2 * y)
      ∫ u in (1 : ℝ)..y,
        ‖(∑ m ∈ Finset.Icc 1 ⌊u⌋₊, (ArithmeticFunction.moebius m : ℂ) * ψ m) -
          (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
            (ψ.LFunction ((c : ℂ) + (t : ℂ) * I))⁻¹ *
              (u : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
        C_P2 * y ^ 2 * (Real.log (2 * y * T)) ^ 2 / T) :
    let y : ℝ := (K : ℝ) + 1 / 2
    let c : ℝ := 1 + 1 / Real.log (2 * y)
    let T : ℝ := y ^ 4
    let E : ℝ → ℂ := fun u ↦
      (∑ m ∈ Finset.Icc 1 ⌊u⌋₊, (ArithmeticFunction.moebius m : ℂ) * ψ m) -
        perronLineIntegral ψ c T u
    ‖E y * CircleMethod.stdExp (γ * y) -
        (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
          ∫ u in (1 : ℝ)..y, E u * CircleMethod.stdExp (γ * u)‖ ≤
      2 * C_P1 + 3200 * Real.pi * C_P2 := by
  intro y c T E
  have hK1 : 1 ≤ K := by omega
  have hK4_r : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
  have hy4 : 9 / 2 ≤ y := by dsimp only [y]; linarith
  have hy1 : 1 ≤ y := by linarith
  have hy2 : 2 ≤ y := by linarith
  have hy_pos : 0 < y := by linarith
  have hγ_le_y : |γ| ≤ y := hγK.trans (by dsimp only [y]; linarith)
  have hlog2y_gt1 : 1 < Real.log (2 * y) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hc_gt1 : 1 < c := by
    dsimp only [c]; linarith [show 0 < 1 / Real.log (2 * y) by positivity]
  have hy_sq_ge : 16 ≤ y ^ 2 := by nlinarith
  have hT_ge : 256 ≤ T := by
    have : y ^ 4 = y ^ 2 * y ^ 2 := by ring
    dsimp only [T]; nlinarith
  have hT2 : 2 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hfloor_y : ⌊y⌋₊ = K := (Nat.floor_eq_iff (by linarith)).mpr
    ⟨by dsimp only [y]; linarith, by dsimp only [y]; linarith⟩
  have hE_raw : ∀ u : ℝ, E u =
      (∑ m ∈ Finset.Icc 1 ⌊u⌋₊, (ArithmeticFunction.moebius m : ℂ) * ψ m) -
        (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
          (ψ.LFunction ((c : ℂ) + (t : ℂ) * I))⁻¹ *
            (u : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) := fun u ↦ by
    dsimp only [E]; rw [perronLineIntegral_eq_inv_of_one_lt ψ hc_gt1]
  have hE_norm_int : IntervalIntegrable (fun u : ℝ ↦ ‖E u‖) volume 1 y := by
    simp_rw [hE_raw]
    exact (intervalIntegrable_moebius_sum_sub_perron ψ hy1 hc_gt1 hT_pos.le).norm
  have hEy_bd : ‖E y * CircleMethod.stdExp (γ * y)‖ ≤ 2 * C_P1 := by
    rw [norm_mul, CircleMethod.norm_stdExp, mul_one, hE_raw y, hfloor_y]
    have h1 := hP1 K hK1 hT_pos
    dsimp only at h1
    have hlog_le : Real.log (2 * y) ≤ 2 * y :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hnum_le : C_P1 * y * Real.log (2 * y) / T ≤ C_P1 * y * (2 * y) / y ^ 4 := by
      dsimp only [T]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (by positivity)
    have hsimp : C_P1 * y * (2 * y) / y ^ 4 = 2 * C_P1 / y ^ 2 := by
      have hy2_ne : y ^ 2 ≠ 0 := by positivity
      rw [show y ^ 4 = y ^ 2 * y ^ 2 by ring, show C_P1 * y * (2 * y) = 2 * C_P1 * y ^ 2 by ring,
        mul_div_mul_right _ _ hy2_ne]
    exact h1.trans (hnum_le.trans (hsimp.trans_le
      ((div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith)).trans_eq
        (div_one _))))
  have hEint_bd : ‖(2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
      ∫ u in (1 : ℝ)..y, E u * CircleMethod.stdExp (γ * u)‖ ≤ 3200 * Real.pi * C_P2 := by
    rw [norm_mul, norm_2pi_mul_gamma_mul_I]
    have hint_le : ‖∫ u in (1 : ℝ)..y, E u * CircleMethod.stdExp (γ * u)‖ ≤
        ∫ u in (1 : ℝ)..y, ‖E u‖ :=
      intervalIntegral.norm_integral_le_of_norm_le hy1
        (Filter.Eventually.of_forall fun u _ ↦ by
          rw [norm_mul, CircleMethod.norm_stdExp, mul_one])
        hE_norm_int
    have h2 : ∫ u in (1 : ℝ)..y, ‖E u‖ ≤ C_P2 * y ^ 2 * (Real.log (2 * y * T)) ^ 2 / T := by
      simpa only [hE_raw] using hP2 hy2 hT2
    have hlog2yT : (Real.log (2 * y * T)) ^ 2 ≤ 1600 * y ^ (1 / 2 : ℝ) := by
      have h2yT_le : 2 * y * T ≤ (2 * y) ^ 5 := by
        have : 0 < y ^ 5 := by positivity
        rw [show 2 * y * T = 2 * y ^ 5 by dsimp [T]; ring, show (2 * y) ^ 5 = 32 * y ^ 5 by ring]
        linarith
      have hlog1 : Real.log (2 * y * T) ≤ 5 * Real.log (2 * y) :=
        (Real.log_le_log (by positivity) h2yT_le).trans_eq (by rw [Real.log_pow]; norm_num)
      have hsq := log_two_mul_sq_le_rpow hy1 (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
      calc (Real.log (2 * y * T)) ^ 2
          ≤ (5 * Real.log (2 * y)) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg (by nlinarith)) hlog1 2
        _ = 25 * (Real.log (2 * y)) ^ 2 := by ring
        _ ≤ 25 * ((4 / (1 / 4 : ℝ) ^ 2) * y ^ (2 * (1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = 1600 * y ^ (1 / 2 : ℝ) := by norm_num; ring_nf
    have hstep1 : 2 * Real.pi * |γ| * ‖∫ u in (1 : ℝ)..y, E u * CircleMethod.stdExp (γ * u)‖ ≤
        2 * Real.pi * y * (C_P2 * y ^ 2 * (Real.log (2 * y * T)) ^ 2 / T) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hγ_le_y (by positivity))
        (hint_le.trans h2) (norm_nonneg _) (by positivity)
    have hstep2 : 2 * Real.pi * y * (C_P2 * y ^ 2 * (Real.log (2 * y * T)) ^ 2 / T) ≤
        2 * Real.pi * y * (C_P2 * y ^ 2 * (1600 * y ^ (1 / 2 : ℝ)) / y ^ 4) := by
      dsimp only [T]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog2yT (by positivity)) (by positivity)) (by positivity)
    have hstep3 : 2 * Real.pi * y * (C_P2 * y ^ 2 * (1600 * y ^ (1 / 2 : ℝ)) / y ^ 4) =
        3200 * Real.pi * C_P2 * (y ^ (1 / 2 : ℝ) / y) := by
      have hy3_ne : y ^ 3 ≠ 0 := by positivity
      rw [show 2 * Real.pi * y * (C_P2 * y ^ 2 * (1600 * y ^ (1 / 2 : ℝ)) / y ^ 4) =
            (3200 * Real.pi * C_P2 * y ^ (1 / 2 : ℝ) * y ^ 3) / (y * y ^ 3) by ring,
        mul_div_mul_right _ _ hy3_ne, mul_div_assoc]
    have hy_div_le1 : y ^ (1 / 2 : ℝ) / y ≤ 1 := (div_le_one hy_pos).mpr
      ((Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one y))
    exact hstep1.trans (hstep2.trans (hstep3.trans_le
      ((mul_le_mul_of_nonneg_left hy_div_le1 (by positivity)).trans_eq (mul_one _))))
  exact (norm_sub_le _ _).trans (add_le_add hEy_bd hEint_bd)

private lemma norm_shifted_perron_main_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {a ε ε₀ σ₁ C_L : ℝ} {K : ℕ} (γ : ℝ)
    (hGQRH : GeneralizedQuasiRiemannHypothesis a)
    (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1) (hε₀_le : ε₀ ≤ ε)
    (hσ₁0 : 1 / 2 ≤ σ₁) (hσ₁1 : σ₁ < 1) (haσ₁ : a < σ₁) (hσ₁_le : σ₁ ≤ a + ε₀ / 8)
    (hC_L : 0 < C_L) (hK4 : 4 ≤ K)
    (hL_vert : ∀ t : ℝ, |t| ≤ ((K : ℝ) + 1 / 2) ^ 4 →
      ‖DirichletCharacter.invLFunction ψ ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
        2 * C_L * (q : ℝ) ^ (ε / 2) * ((K : ℝ) + 1 / 2) ^ (ε₀ / 8)) :
    let y : ℝ := (K : ℝ) + 1 / 2
    let T : ℝ := y ^ 4
    let β : ℝ := ε₀ / 16
    ‖perronLineIntegral ψ σ₁ T y * CircleMethod.stdExp (γ * y) -
        (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
          ∫ u in (1 : ℝ)..y, perronLineIntegral ψ σ₁ T u * CircleMethod.stdExp (γ * u)‖ ≤
      160000 * C_L * (4 / β ^ 2) * (q : ℝ) ^ (ε / 2) * (K : ℝ) ^ (a + ε / 2) *
        (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) := by
  intro y T β
  have hK4_r : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by linarith
  have hy4 : 9 / 2 ≤ y := by dsimp only [y]; linarith
  have hy1 : 1 ≤ y := by linarith
  have hy_pos : 0 < y := by linarith
  have hy_le_2K : y ≤ 2 * (K : ℝ) := by dsimp only [y]; linarith
  have hlog2y_gt1 : 1 < Real.log (2 * y) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hy_sq_ge : 16 ≤ y ^ 2 := by nlinarith
  have hT_ge : 256 ≤ T := by
    have : y ^ 4 = y ^ 2 * y ^ 2 := by ring
    dsimp only [T]; nlinarith
  have hT2 : 2 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hβ_le1 : β ≤ 1 := by dsimp only [β]; linarith
  rw [shifted_perron_abel_eq_oscIntegrand ψ γ hGQRH hσ₁0 haσ₁ hy1, norm_mul]
  have hpi_inv : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) (by positivity)
  set M_L : ℝ := 2 * C_L * (q : ℝ) ^ (ε / 2) * y ^ (ε₀ / 8)
  have hM_L_nn : 0 ≤ M_L := by dsimp only [M_L]; positivity
  have hinv_int : IntervalIntegrable
      (fun t : ℝ ↦ ‖(σ₁ : ℂ) + (t : ℂ) * I‖⁻¹) volume (-T) T := by
    refine (Continuous.inv₀ (by fun_prop) fun t h0 ↦ ?_).intervalIntegrable _ _
    have h1 := Complex.abs_re_le_norm ((σ₁ : ℂ) + (t : ℂ) * I)
    rw [h0, show ((σ₁ : ℂ) + (t : ℂ) * I).re = σ₁ by simp, abs_of_pos (by linarith)] at h1
    linarith
  have hosc_norm_int : IntervalIntegrable
      (fun t : ℝ ↦ ‖∫ u in (1 : ℝ)..y, oscIntegrand σ₁ t γ u‖) volume (-T) T :=
    ((continuous_integral_oscIntegrand σ₁ γ hy1).norm).intervalIntegrable _ _
  have hpt_t : ∀ t ∈ Set.Ioc (-T) T,
      ‖DirichletCharacter.invLFunction ψ ((σ₁ : ℂ) + (t : ℂ) * I) *
          (CircleMethod.stdExp γ / ((σ₁ : ℂ) + (t : ℂ) * I) +
            ∫ u in (1 : ℝ)..y, oscIntegrand σ₁ t γ u)‖ ≤
        M_L * (‖(σ₁ : ℂ) + (t : ℂ) * I‖⁻¹ + ‖∫ u in (1 : ℝ)..y, oscIntegrand σ₁ t γ u‖) := by
    intro t ht; rw [norm_mul]
    have hsum_t : ‖CircleMethod.stdExp γ / ((σ₁ : ℂ) + (t : ℂ) * I) +
          ∫ u in (1 : ℝ)..y, oscIntegrand σ₁ t γ u‖ ≤
        ‖(σ₁ : ℂ) + (t : ℂ) * I‖⁻¹ + ‖∫ u in (1 : ℝ)..y, oscIntegrand σ₁ t γ u‖ := by
      refine (norm_add_le _ _).trans ?_; rw [norm_div, CircleMethod.norm_stdExp, one_div]
    exact mul_le_mul (hL_vert t (abs_le.mpr ⟨ht.1.le, ht.2⟩)) hsum_t (norm_nonneg _) hM_L_nn
  have hint_t : ‖∫ t in (-T)..T,
      DirichletCharacter.invLFunction ψ ((σ₁ : ℂ) + (t : ℂ) * I) *
        (CircleMethod.stdExp γ / ((σ₁ : ℂ) + (t : ℂ) * I) +
          ∫ u in (1 : ℝ)..y, oscIntegrand σ₁ t γ u)‖ ≤
      M_L * ((4 + 2 * Real.log T) +
        2000 * Real.log (2 * y) * Real.log (2 * T) * y ^ σ₁ *
          (1 + y * |γ|) ^ (1 / 2 : ℝ)) := by
    calc ‖∫ t in (-T)..T, _‖
        ≤ ∫ t in (-T)..T, M_L *
            (‖(σ₁ : ℂ) + (t : ℂ) * I‖⁻¹ + ‖∫ u in (1 : ℝ)..y, oscIntegrand σ₁ t γ u‖) :=
          intervalIntegral.norm_integral_le_of_norm_le (by linarith)
            (Filter.Eventually.of_forall hpt_t) ((hinv_int.add hosc_norm_int).const_mul M_L)
      _ = M_L * ((∫ t in (-T)..T, ‖(σ₁ : ℂ) + (t : ℂ) * I‖⁻¹) +
            ∫ t in (-T)..T, ‖∫ u in (1 : ℝ)..y, oscIntegrand σ₁ t γ u‖) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add hinv_int hosc_norm_int]
      _ ≤ M_L * ((4 + 2 * Real.log T) +
            2000 * Real.log (2 * y) * Real.log (2 * T) * y ^ σ₁ *
              (1 + y * |γ|) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (integral_inv_norm_add_mul_I_le hσ₁0 hT2)
            (norm_integral_oscIntegrand_l1_le hσ₁0 hσ₁1 hy1 hT2 γ)) hM_L_nn
  have hlog2T_gt1 : 1 ≤ Real.log (2 * T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hlogT_le : 4 + 2 * Real.log T ≤
      6 * Real.log (2 * y) * Real.log (2 * T) * y ^ σ₁ * (1 + y * |γ|) ^ (1 / 2 : ℝ) := by
    have h1 : 4 + 2 * Real.log T ≤ 6 * Real.log (2 * T) := by
      linarith [Real.log_le_log hT_pos (by linarith : T ≤ 2 * T)]
    have h2 : 1 ≤ Real.log (2 * y) * y ^ σ₁ * (1 + y * |γ|) ^ (1 / 2 : ℝ) := by
      have hyσ_ge1 : 1 ≤ y ^ σ₁ := Real.one_le_rpow hy1 (by linarith)
      have hγ_y : 1 ≤ (1 + y * |γ|) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num)
      simpa using mul_le_mul (mul_le_mul hlog2y_gt1.le hyσ_ge1 zero_le_one (by linarith))
        hγ_y zero_le_one (by positivity)
    exact (by linarith : 4 + 2 * Real.log T ≤ 6 * Real.log (2 * T) * 1).trans
      ((mul_le_mul_of_nonneg_left h2 (by linarith)).trans_eq (by ring))
  have hlog2T_le : Real.log (2 * T) ≤ 4 * Real.log (2 * y) := by
    have h2T_le : 2 * T ≤ (2 * y) ^ 4 := by
      rw [show (2 * y) ^ 4 = 16 * T by dsimp [T]; ring]; linarith
    exact (Real.log_le_log (by positivity) h2T_le).trans_eq (by rw [Real.log_pow]; norm_num)
  have hlogs_le : Real.log (2 * y) * Real.log (2 * T) ≤ (16 / β ^ 2) * y ^ (ε₀ / 8) := by
    have hsq := log_two_mul_sq_le_rpow hy1 hβ_pos hβ_le1
    rw [show 2 * β = ε₀ / 8 by dsimp only [β]; ring] at hsq
    calc Real.log (2 * y) * Real.log (2 * T)
        ≤ Real.log (2 * y) * (4 * Real.log (2 * y)) :=
          mul_le_mul_of_nonneg_left hlog2T_le (by linarith)
      _ = 4 * (Real.log (2 * y)) ^ 2 := by ring
      _ ≤ 4 * ((4 / β ^ 2) * y ^ (ε₀ / 8)) := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = (16 / β ^ 2) * y ^ (ε₀ / 8) := by ring
  have hy_comb : y ^ (ε₀ / 8) * y ^ (ε₀ / 8) * y ^ σ₁ ≤ 4 * (K : ℝ) ^ (a + ε / 2) := by
    have hexp_sum : y ^ (ε₀ / 8) * y ^ (ε₀ / 8) * y ^ σ₁ = y ^ (ε₀ / 4 + σ₁) := by
      rw [← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]; ring_nf
    have h2_pow : (2 : ℝ) ^ (a + ε₀ / 2) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (z := 2) (by linarith)).trans_eq (by norm_num)
    calc y ^ (ε₀ / 8) * y ^ (ε₀ / 8) * y ^ σ₁
        = y ^ (ε₀ / 4 + σ₁) := hexp_sum
      _ ≤ y ^ (a + ε₀ / 2) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
      _ ≤ (2 * (K : ℝ)) ^ (a + ε₀ / 2) := Real.rpow_le_rpow hy_pos.le hy_le_2K (by linarith)
      _ = (2 : ℝ) ^ (a + ε₀ / 2) * (K : ℝ) ^ (a + ε₀ / 2) :=
          Real.mul_rpow zero_le_two (by positivity)
      _ ≤ 4 * (K : ℝ) ^ (a + ε / 2) :=
          mul_le_mul h2_pow (Real.rpow_le_rpow_of_exponent_le hK1 (by linarith))
            (by positivity) (by norm_num)
  have hγ_y_le : (1 + y * |γ|) ^ (1 / 2 : ℝ) ≤ 2 * (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) := by
    have h1 : 1 + y * |γ| ≤ 2 * (1 + (K : ℝ) * |γ|) := by nlinarith [abs_nonneg γ]
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
    calc (1 + y * |γ|) ^ (1 / 2 : ℝ)
        ≤ (2 * (1 + (K : ℝ) * |γ|)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow zero_le_two (by positivity)
      _ ≤ 2 * (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  have hprod_le :
      M_L * ((4 + 2 * Real.log T) +
        2000 * Real.log (2 * y) * Real.log (2 * T) * y ^ σ₁ *
          (1 + y * |γ|) ^ (1 / 2 : ℝ)) ≤
      160000 * C_L * (4 / β ^ 2) * (q : ℝ) ^ (ε / 2) * (K : ℝ) ^ (a + ε / 2) *
        (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) := by
    calc M_L * ((4 + 2 * Real.log T) +
            2000 * Real.log (2 * y) * Real.log (2 * T) * y ^ σ₁ *
              (1 + y * |γ|) ^ (1 / 2 : ℝ))
        ≤ M_L * (2006 * (Real.log (2 * y) * Real.log (2 * T)) * y ^ σ₁ *
            (1 + y * |γ|) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hM_L_nn
      _ ≤ M_L * (2500 * ((16 / β ^ 2) * y ^ (ε₀ / 8)) * y ^ σ₁ *
            (2 * (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hM_L_nn
          have hly_nn : 0 ≤ Real.log (2 * y) * Real.log (2 * T) :=
            mul_nonneg (by linarith) (by linarith)
          exact mul_le_mul
            (mul_le_mul (mul_le_mul (by norm_num : (2006 : ℝ) ≤ 2500) hlogs_le hly_nn
              (by positivity)) le_rfl (by positivity) (by positivity))
            hγ_y_le (by positivity) (by positivity)
      _ = 40000 * C_L * (4 / β ^ 2) * (q : ℝ) ^ (ε / 2) *
            (y ^ (ε₀ / 8) * y ^ (ε₀ / 8) * y ^ σ₁) *
            (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) := by dsimp only [M_L]; ring
      _ ≤ 40000 * C_L * (4 / β ^ 2) * (q : ℝ) ^ (ε / 2) *
            (4 * (K : ℝ) ^ (a + ε / 2)) * (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hy_comb (by positivity)) (by positivity)
      _ = 160000 * C_L * (4 / β ^ 2) * (q : ℝ) ^ (ε / 2) * (K : ℝ) ^ (a + ε / 2) *
            (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) := by ring
  exact (mul_le_mul hpi_inv (hint_t.trans hprod_le) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)

private lemma exists_norm_sum_moebius_mul_char_mul_stdExp_le_of_lt_one {a ε : ℝ}
    (hGQRH : GeneralizedQuasiRiemannHypothesis a) (ha0 : (1 / 2 : ℝ) ≤ a) (ha1 : a < 1)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (K : ℕ) (γ : ℝ),
      1 ≤ K →
      ‖∑ m ∈ Finset.Icc 1 K,
          (ArithmeticFunction.moebius m : ℂ) * ψ m * CircleMethod.stdExp (γ * (m : ℝ))‖ ≤
        C * (q : ℝ) ^ (ε / 2) * (K : ℝ) ^ (a + ε / 2) * (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) := by
  set ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le1 : ε₀ ≤ 1 := min_le_right _ _
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  set η : ℝ := min ((1 - a) / 4) (ε₀ / 8)
  have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
  have hη_le_eps : η ≤ ε₀ / 8 := min_le_right _ _
  set σ₁ : ℝ := a + η
  have hσ₁0 : 1 / 2 ≤ σ₁ := by dsimp only [σ₁]; linarith
  have hσ₁1 : σ₁ < 1 := by
    have : η ≤ (1 - a) / 4 := min_le_left _ _
    dsimp only [σ₁]; linarith
  have haσ₁ : a < σ₁ := by dsimp only [σ₁]; linarith
  have hσ₁_le : σ₁ ≤ a + ε₀ / 8 := by dsimp only [σ₁]; linarith
  set δ : ℝ := ε₀ / 32
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 32 := by dsimp only [δ]; linarith
  obtain ⟨C_P1, hC_P1, hP1⟩ := exists_norm_moebius_sum_sub_perron_half_int_le
  obtain ⟨C_P2, hC_P2, hP2⟩ := exists_integral_norm_moebius_sum_sub_perron_le
  obtain ⟨C_L, hC_L, hL_bd⟩ :=
    DirichletCharacter.exists_norm_invLFunction_le_of_generalizedQuasiRiemannHypothesis
      ha0 (show 0 < η / 2 by positivity) hδ_pos hGQRH
  set β : ℝ := ε₀ / 16
  set C_rem : ℝ := 2 * C_P1 + 3200 * Real.pi * C_P2 +
    (24 + 48 * Real.pi) * C_L + 160000 * C_L * (4 / β ^ 2)
  have hC_rem_pos : 0 < C_rem := by dsimp only [C_rem, β]; positivity
  set C_main : ℝ := 4 + C_rem
  have hC_main_pos : 0 < C_main := by dsimp only [C_main]; linarith
  refine ⟨C_main, hC_main_pos, fun {q} _ ψ K γ hK ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hq_ge1 : 1 ≤ (q : ℝ) ^ (ε / 2) := Real.one_le_rpow hq1 (by positivity)
  have hK_ge1 : 1 ≤ (K : ℝ) ^ (a + ε / 2) := Real.one_le_rpow hK1 (by linarith)
  have hγ_ge1 : 1 ≤ (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num)
  have hKγ_ge1 : 1 ≤ (K : ℝ) ^ (a + ε / 2) * (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) := by
    simpa using mul_le_mul hK_ge1 hγ_ge1 zero_le_one (by positivity)
  have hRHS_ge1 : 1 ≤ (q : ℝ) ^ (ε / 2) * (K : ℝ) ^ (a + ε / 2) *
      (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (q : ℝ) ^ (ε / 2) * ((K : ℝ) ^ (a + ε / 2) * (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hq_ge1 hKγ_ge1 zero_le_one (by positivity)
      _ = (q : ℝ) ^ (ε / 2) * (K : ℝ) ^ (a + ε / 2) * (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) := by ring
  have htriv_K : ‖∑ m ∈ Finset.Icc 1 K,
      (ArithmeticFunction.moebius m : ℂ) * ψ m *
        CircleMethod.stdExp (γ * (m : ℝ))‖ ≤ (K : ℝ) := by
    calc ‖∑ m ∈ Finset.Icc 1 K,
            (ArithmeticFunction.moebius m : ℂ) * ψ m * CircleMethod.stdExp (γ * (m : ℝ))‖
        ≤ ∑ m ∈ Finset.Icc 1 K,
            ‖(ArithmeticFunction.moebius m : ℂ) * ψ m * CircleMethod.stdExp (γ * (m : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 K, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
          rw [norm_mul, norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_intCast]
          have hμ : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
          exact (mul_le_mul hμ (ψ.norm_le_one m) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      _ = (K : ℝ) := by simp
  by_cases hK4 : K < 4
  · have hK_le4 : (K : ℝ) ≤ 4 := by exact_mod_cast hK4.le
    have h4_le : (4 : ℝ) ≤ C_main := by dsimp only [C_main]; linarith
    calc ‖∑ m ∈ Finset.Icc 1 K,
            (ArithmeticFunction.moebius m : ℂ) * ψ m * CircleMethod.stdExp (γ * (m : ℝ))‖
        ≤ 4 := htriv_K.trans hK_le4
      _ = 4 * 1 := (mul_one 4).symm
      _ ≤ C_main * ((q : ℝ) ^ (ε / 2) * (K : ℝ) ^ (a + ε / 2) *
            (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ)) :=
          mul_le_mul h4_le hRHS_ge1 zero_le_one hC_main_pos.le
      _ = C_main * (q : ℝ) ^ (ε / 2) * (K : ℝ) ^ (a + ε / 2) *
            (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) := by ring
  push Not at hK4
  by_cases hγK : (K : ℝ) < |γ|
  · have hK_sq : (K : ℝ) ^ (2 : ℕ) ≤ 1 + (K : ℝ) * |γ| := by nlinarith
    have hK_le_rpow : (K : ℝ) ≤ (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hK_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul (by positivity)] at h1
      simpa using h1
    have h1_le_C : (1 : ℝ) ≤ C_main := by dsimp only [C_main]; linarith
    calc ‖∑ m ∈ Finset.Icc 1 K,
            (ArithmeticFunction.moebius m : ℂ) * ψ m * CircleMethod.stdExp (γ * (m : ℝ))‖
        ≤ 1 * 1 * 1 * (K : ℝ) := by linarith
      _ ≤ C_main * (q : ℝ) ^ (ε / 2) * (K : ℝ) ^ (a + ε / 2) *
            (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) :=
          mul_le_mul (mul_le_mul (mul_le_mul h1_le_C hq_ge1 zero_le_one hC_main_pos.le)
            hK_ge1 zero_le_one (by positivity)) hK_le_rpow (by positivity) (by positivity)
  push Not at hγK
  set y : ℝ := (K : ℝ) + 1 / 2
  have hK4_r : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
  have hy4 : 9 / 2 ≤ y := by dsimp only [y]; linarith
  have hy1 : 1 ≤ y := by linarith
  have hy_pos : 0 < y := by linarith
  have hγ_le_y : |γ| ≤ y := hγK.trans (by dsimp only [y]; linarith)
  set c : ℝ := 1 + 1 / Real.log (2 * y)
  have hlog2y_gt1 : 1 < Real.log (2 * y) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hc_gt1 : 1 < c := by
    dsimp only [c]; linarith [show 0 < 1 / Real.log (2 * y) by positivity]
  have hc_le2 : c ≤ 2 := by
    dsimp only [c]
    linarith [div_le_one_of_le₀ hlog2y_gt1.le (by positivity : 0 ≤ Real.log (2 * y))]
  have hσ₁c : σ₁ ≤ c := by linarith
  set T : ℝ := y ^ 4
  have hy_sq_ge : 16 ≤ y ^ 2 := by nlinarith
  have hT_ge : 256 ≤ T := by
    have : y ^ 4 = y ^ 2 * y ^ 2 := by ring
    dsimp only [T]; nlinarith
  have hT_pos : 0 < T := by linarith
  set f : ℕ → ℂ := fun m ↦ (ArithmeticFunction.moebius m : ℂ) * ψ m
  set A : ℝ → ℂ := fun u ↦ ∑ m ∈ Finset.Icc 1 ⌊u⌋₊, f m
  set E : ℝ → ℂ := fun u ↦ A u - perronLineIntegral ψ c T u
  set H : ℝ → ℂ := fun u ↦ perronLineIntegral ψ c T u - perronLineIntegral ψ σ₁ T u
  obtain ⟨hA_int, habel⟩ := sum_Icc_mul_stdExp_eq_abel_integral f hK γ
  have hPc_cont : ContinuousOn (perronLineIntegral ψ c T) (Set.Ici 1) :=
    continuous_perronLineIntegral ψ hGQRH (by linarith) (by linarith)
  have hPσ_cont : ContinuousOn (perronLineIntegral ψ σ₁ T) (Set.Ici 1) :=
    continuous_perronLineIntegral ψ hGQRH (by linarith) haσ₁
  have hstd_cont : Continuous (fun u : ℝ ↦ CircleMethod.stdExp (γ * u)) :=
    CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id)
  have hPc_int : IntervalIntegrable
      (fun u : ℝ ↦ perronLineIntegral ψ c T u * CircleMethod.stdExp (γ * u)) volume 1 y :=
    ((hPc_cont.mono fun u hu ↦ by rw [Set.uIcc_of_le hy1] at hu; exact hu.1).mul
      hstd_cont.continuousOn).intervalIntegrable
  have hPσ_int : IntervalIntegrable
      (fun u : ℝ ↦ perronLineIntegral ψ σ₁ T u * CircleMethod.stdExp (γ * u)) volume 1 y :=
    ((hPσ_cont.mono fun u hu ↦ by rw [Set.uIcc_of_le hy1] at hu; exact hu.1).mul
      hstd_cont.continuousOn).intervalIntegrable
  have hE_int : IntervalIntegrable
      (fun u : ℝ ↦ E u * CircleMethod.stdExp (γ * u)) volume 1 y :=
    (hA_int.sub hPc_int).congr fun u _ ↦ by dsimp only [E]; ring
  have hH_int : IntervalIntegrable
      (fun u : ℝ ↦ H u * CircleMethod.stdExp (γ * u)) volume 1 y :=
    (hPc_int.sub hPσ_int).congr fun u _ ↦ by dsimp only [H]; ring
  have hdecomp :
      ∑ m ∈ Finset.Icc 1 K, f m * CircleMethod.stdExp (γ * (m : ℝ)) =
        (perronLineIntegral ψ σ₁ T y * CircleMethod.stdExp (γ * y) -
          (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
            ∫ u in (1 : ℝ)..y, perronLineIntegral ψ σ₁ T u * CircleMethod.stdExp (γ * u)) +
        (H y * CircleMethod.stdExp (γ * y) -
          (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
            ∫ u in (1 : ℝ)..y, H u * CircleMethod.stdExp (γ * u)) +
        (E y * CircleMethod.stdExp (γ * y) -
          (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
            ∫ u in (1 : ℝ)..y, E u * CircleMethod.stdExp (γ * u)) := by
    have hA_split : ∀ u : ℝ, A u * CircleMethod.stdExp (γ * u) =
        (perronLineIntegral ψ σ₁ T u * CircleMethod.stdExp (γ * u) +
          H u * CircleMethod.stdExp (γ * u)) +
        E u * CircleMethod.stdExp (γ * u) := fun u ↦ by dsimp only [E, H]; ring
    have hy_def : (K : ℝ) + 1 / 2 = y := rfl
    rw [hy_def] at habel
    rw [habel]
    have hint_split : ∫ u in (1 : ℝ)..y, A u * CircleMethod.stdExp (γ * u) =
        (∫ u in (1 : ℝ)..y, perronLineIntegral ψ σ₁ T u * CircleMethod.stdExp (γ * u)) +
        (∫ u in (1 : ℝ)..y, H u * CircleMethod.stdExp (γ * u)) +
        (∫ u in (1 : ℝ)..y, E u * CircleMethod.stdExp (γ * u)) := by
      simp_rw [hA_split]
      rw [intervalIntegral.integral_add (hPσ_int.add hH_int) hE_int,
        intervalIntegral.integral_add hPσ_int hH_int]
    rw [hint_split]; dsimp only [E, H]; ring
  have htriE : ‖E y * CircleMethod.stdExp (γ * y) -
      (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
        ∫ u in (1 : ℝ)..y, E u * CircleMethod.stdExp (γ * u)‖ ≤
      2 * C_P1 + 3200 * Real.pi * C_P2 :=
    norm_perron_truncation_error_le ψ hK4 hγK hC_P1 hC_P2 (fun N {_} ↦ hP1 ψ N) (hP2 ψ)
  have hL_on_σ₁ : ∀ s : ℂ, σ₁ ≤ s.re →
      ‖DirichletCharacter.invLFunction ψ s‖ ≤ C_L * ((q : ℝ) * (|s.im| + 4)) ^ δ :=
    fun s hs ↦ hL_bd ψ s (by dsimp only [σ₁] at hs; linarith)
  have hqT_rpow : ((q : ℝ) * (T + 4)) ^ δ ≤ 2 * (q : ℝ) ^ (ε / 2) * y ^ (ε₀ / 8) := by
    have hT4_le : T + 4 ≤ 2 * y ^ 4 := by dsimp only [T]; linarith
    have h2δ : (2 : ℝ) ^ δ ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
    have hq_exp : (q : ℝ) ^ δ ≤ (q : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by dsimp only [δ]; linarith)
    calc ((q : ℝ) * (T + 4)) ^ δ
        ≤ ((q : ℝ) * (2 * y ^ 4)) ^ δ :=
          Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left hT4_le (by positivity)) hδ_pos.le
      _ = (q : ℝ) ^ δ * (2 : ℝ) ^ δ * (y ^ (4 : ℕ)) ^ δ := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow zero_le_two (by positivity), mul_assoc]
      _ = (2 : ℝ) ^ δ * (q : ℝ) ^ δ * y ^ (ε₀ / 8) := by
          rw [← Real.rpow_natCast y 4, ← Real.rpow_mul hy_pos.le]; dsimp only [δ]; ring_nf
      _ ≤ 2 * (q : ℝ) ^ (ε / 2) * y ^ (ε₀ / 8) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h2δ hq_exp (by positivity) zero_le_two) (by positivity)
  have hH_pt : ∀ u ∈ Set.Icc 1 y, ‖H u‖ ≤ 24 * C_L * (q : ℝ) ^ (ε / 2) / y ^ 2 := by
    intro u hu
    have hraw := norm_perronLineIntegral_sub_shifted_le ψ hGQRH hσ₁0 haσ₁ hσ₁c hc_le2 hT_pos
      hu.1 hu.2 hL_on_σ₁ hC_L
    have hyc : y ^ c ≤ 3 * y := rpow_one_add_inv_log_two_mul_le_three_mul hy1
    have hy_e8_le_y : y ^ (ε₀ / 8) ≤ y :=
      (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)).trans_eq (Real.rpow_one y)
    have h1 : 4 * C_L * ((q : ℝ) * (T + 4)) ^ δ * y ^ c / T ≤
        4 * C_L * (2 * (q : ℝ) ^ (ε / 2) * y ^ (ε₀ / 8)) * (3 * y) / y ^ 4 := by
      dsimp only [T]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hqT_rpow (by positivity))
          hyc (Real.rpow_nonneg hy_pos.le c) (by positivity)) (by positivity)
    have h2 : 4 * C_L * (2 * (q : ℝ) ^ (ε / 2) * y ^ (ε₀ / 8)) * (3 * y) / y ^ 4 ≤
        4 * C_L * (2 * (q : ℝ) ^ (ε / 2) * y) * (3 * y) / y ^ 4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hy_e8_le_y (by positivity)) (by positivity))
          (by positivity)) (by positivity)
    exact hraw.trans (h1.trans (h2.trans_eq (four_mul_two_mul_three_div_pow_four hy_pos.ne')))
  have hHy_bd : ‖H y * CircleMethod.stdExp (γ * y)‖ ≤ 24 * C_L * (q : ℝ) ^ (ε / 2) := by
    rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
    exact (hH_pt y ⟨hy1, le_rfl⟩).trans
      ((div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith)).trans_eq (div_one _))
  have hHint_bd : ‖(2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
      ∫ u in (1 : ℝ)..y, H u * CircleMethod.stdExp (γ * u)‖ ≤
      48 * Real.pi * C_L * (q : ℝ) ^ (ε / 2) := by
    rw [norm_mul, norm_2pi_mul_gamma_mul_I]
    set B_H : ℝ := 24 * C_L * (q : ℝ) ^ (ε / 2) / y ^ 2
    have hB_H_nn : 0 ≤ B_H := by dsimp only [B_H]; positivity
    have hint_le : ‖∫ u in (1 : ℝ)..y, H u * CircleMethod.stdExp (γ * u)‖ ≤ (y - 1) * B_H := by
      calc ‖∫ u in (1 : ℝ)..y, H u * CircleMethod.stdExp (γ * u)‖
          ≤ ∫ _u in (1 : ℝ)..y, B_H :=
            intervalIntegral.norm_integral_le_of_norm_le hy1
              (Filter.Eventually.of_forall fun u hu ↦ by
                rw [norm_mul, CircleMethod.norm_stdExp, mul_one]; exact hH_pt u ⟨hu.1.le, hu.2⟩)
              intervalIntegrable_const
        _ = (y - 1) * B_H := by simp [smul_eq_mul]
    calc 2 * Real.pi * |γ| * ‖∫ u in (1 : ℝ)..y, H u * CircleMethod.stdExp (γ * u)‖
        ≤ 2 * Real.pi * y * (y * B_H) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hγ_le_y (by positivity))
            (hint_le.trans (mul_le_mul_of_nonneg_right (by linarith) hB_H_nn))
            (norm_nonneg _) (by positivity)
      _ = 48 * Real.pi * C_L * (q : ℝ) ^ (ε / 2) := by
          have hy2_ne : y ^ 2 ≠ 0 := by positivity
          dsimp only [B_H]
          rw [show 2 * Real.pi * y * (y * (24 * C_L * (q : ℝ) ^ (ε / 2) / y ^ 2)) =
                (48 * Real.pi * C_L * (q : ℝ) ^ (ε / 2) * y ^ 2) / y ^ 2 by ring,
            mul_div_cancel_right₀ _ hy2_ne]
  have hL_vert : ∀ t : ℝ, |t| ≤ T →
      ‖DirichletCharacter.invLFunction ψ ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
        2 * C_L * (q : ℝ) ^ (ε / 2) * y ^ (ε₀ / 8) := fun t ht ↦ by
    have h1 := hL_on_σ₁ ((σ₁ : ℂ) + (t : ℂ) * I) (by simp)
    rw [show ((σ₁ : ℂ) + (t : ℂ) * I).im = t by simp] at h1
    have ht4 : |t| + 4 ≤ T + 4 := by linarith
    have h2 : C_L * ((q : ℝ) * (|t| + 4)) ^ δ ≤ C_L * ((q : ℝ) * (T + 4)) ^ δ :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left ht4 (by positivity)) hδ_pos.le) hC_L.le
    have h3 : C_L * ((q : ℝ) * (T + 4)) ^ δ ≤ 2 * C_L * (q : ℝ) ^ (ε / 2) * y ^ (ε₀ / 8) :=
      (mul_le_mul_of_nonneg_left hqT_rpow hC_L.le).trans_eq (by ring)
    exact h1.trans (h2.trans h3)
  have hmain_bd := norm_shifted_perron_main_le ψ γ hGQRH hε₀_pos hε₀_le1 hε₀_le
    hσ₁0 hσ₁1 haσ₁ hσ₁_le hC_L hK4 hL_vert
  dsimp only at hmain_bd
  set R : ℝ := (q : ℝ) ^ (ε / 2) * (K : ℝ) ^ (a + ε / 2) * (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ)
  have hq_le_R : (q : ℝ) ^ (ε / 2) ≤ R := by
    dsimp only [R]
    calc (q : ℝ) ^ (ε / 2) = (q : ℝ) ^ (ε / 2) * 1 := (mul_one _).symm
      _ ≤ (q : ℝ) ^ (ε / 2) * ((K : ℝ) ^ (a + ε / 2) * (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hKγ_ge1 (by positivity)
      _ = (q : ℝ) ^ (ε / 2) * (K : ℝ) ^ (a + ε / 2) * (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) := by ring
  have hsum_f : ∑ m ∈ Finset.Icc 1 K,
      (ArithmeticFunction.moebius m : ℂ) * ψ m * CircleMethod.stdExp (γ * (m : ℝ)) =
      ∑ m ∈ Finset.Icc 1 K, f m * CircleMethod.stdExp (γ * (m : ℝ)) := rfl
  rw [hsum_f, hdecomp]
  have hmain_R : 160000 * C_L * (4 / β ^ 2) * (q : ℝ) ^ (ε / 2) * (K : ℝ) ^ (a + ε / 2) *
      (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) = 160000 * C_L * (4 / β ^ 2) * R := by
    dsimp only [R]; ring
  rw [hmain_R] at hmain_bd
  have hH_R : ‖H y * CircleMethod.stdExp (γ * y) -
        (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
          ∫ u in (1 : ℝ)..y, H u * CircleMethod.stdExp (γ * u)‖ ≤
      (24 + 48 * Real.pi) * C_L * R := by
    refine (norm_sub_le _ _).trans ((add_le_add hHy_bd hHint_bd).trans ?_)
    rw [show 24 * C_L * (q : ℝ) ^ (ε / 2) + 48 * Real.pi * C_L * (q : ℝ) ^ (ε / 2) =
      (24 + 48 * Real.pi) * C_L * (q : ℝ) ^ (ε / 2) by ring]
    exact mul_le_mul_of_nonneg_left hq_le_R (by positivity)
  have hE_R : ‖E y * CircleMethod.stdExp (γ * y) -
        (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
          ∫ u in (1 : ℝ)..y, E u * CircleMethod.stdExp (γ * u)‖ ≤
      (2 * C_P1 + 3200 * Real.pi * C_P2) * R :=
    htriE.trans (le_mul_of_one_le_right (by positivity) hRHS_ge1)
  have htot : ‖(perronLineIntegral ψ σ₁ T y * CircleMethod.stdExp (γ * y) -
          (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
            ∫ u in (1 : ℝ)..y, perronLineIntegral ψ σ₁ T u * CircleMethod.stdExp (γ * u)) +
        (H y * CircleMethod.stdExp (γ * y) -
          (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
            ∫ u in (1 : ℝ)..y, H u * CircleMethod.stdExp (γ * u)) +
        (E y * CircleMethod.stdExp (γ * y) -
          (2 * (Real.pi : ℂ) * (γ : ℂ) * I) *
            ∫ u in (1 : ℝ)..y, E u * CircleMethod.stdExp (γ * u))‖ ≤ C_rem * R := by
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add hmain_bd hH_R)) hE_R).trans_eq ?_)
    dsimp only [C_rem]; ring
  have h4R_nn : 0 ≤ 4 * R := mul_nonneg (by norm_num) (zero_le_one.trans hRHS_ge1)
  refine htot.trans ?_
  rw [show C_main * (q : ℝ) ^ (ε / 2) * (K : ℝ) ^ (a + ε / 2) *
      (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) = C_rem * R + 4 * R by dsimp only [C_main, R]; ring]
  exact le_add_of_nonneg_right h4R_nn

/-- **Conditional bound on Dirichlet-character-twisted Möbius exponential sums**: under
`GeneralizedQuasiRiemannHypothesis a`, for every `ε > 0`, there exists `C > 0` such that
uniformly for all moduli `q ≥ 1`, characters `ψ : DirichletCharacter ℂ q`, integers `K ≥ 1`,
and frequencies `γ : ℝ`,
$$\left|\sum_{m=1}^K \mu(m)\,\psi(m)\,e(\gamma m)\right|
  \le C\,q^{\varepsilon / 2}\,K^{a + \varepsilon / 2}\,(1 + K |\gamma|)^{1/2}.$$ -/
theorem exists_norm_sum_moebius_mul_char_mul_stdExp_le {a ε : ℝ}
    (hGQRH : GeneralizedQuasiRiemannHypothesis a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (K : ℕ) (γ : ℝ),
      1 ≤ K →
      ‖∑ m ∈ Finset.Icc 1 K,
          (ArithmeticFunction.moebius m : ℂ) * ψ m * CircleMethod.stdExp (γ * (m : ℝ))‖ ≤
        C * (q : ℝ) ^ (ε / 2) * (K : ℝ) ^ (a + ε / 2) * (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) := by
  have ha0 : (1 / 2 : ℝ) ≤ a := half_le_of_generalizedQuasiRiemannHypothesis hGQRH
  rcases lt_or_ge a 1 with ha1 | ha1
  · exact exists_norm_sum_moebius_mul_char_mul_stdExp_le_of_lt_one hGQRH ha0 ha1 hε
  · refine ⟨1, zero_lt_one, fun {q} _ ψ K γ hK ↦ ?_⟩
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hq_ge1 : 1 ≤ (q : ℝ) ^ (ε / 2) := Real.one_le_rpow hq1 (by positivity)
    have hγ_ge1 : 1 ≤ (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num)
    have hK_le : (K : ℝ) ≤ (K : ℝ) ^ (a + ε / 2) := by
      calc (K : ℝ) = (K : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (K : ℝ) ^ (a + ε / 2) := Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
    calc ‖∑ m ∈ Finset.Icc 1 K,
            (ArithmeticFunction.moebius m : ℂ) * ψ m * CircleMethod.stdExp (γ * (m : ℝ))‖
        ≤ ∑ m ∈ Finset.Icc 1 K,
            ‖(ArithmeticFunction.moebius m : ℂ) * ψ m * CircleMethod.stdExp (γ * (m : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 K, (1 : ℝ) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [norm_mul, norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_intCast]
          have hμ : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
          exact (mul_le_mul hμ (ψ.norm_le_one m) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      _ = 1 * 1 * (K : ℝ) * 1 := by simp
      _ ≤ 1 * (q : ℝ) ^ (ε / 2) * (K : ℝ) ^ (a + ε / 2) * (1 + (K : ℝ) * |γ|) ^ (1 / 2 : ℝ) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul le_rfl hq_ge1 zero_le_one zero_le_one)
            hK_le (by positivity) (by positivity)) hγ_ge1 zero_le_one (by positivity)

/-! ### Section 4: Baker–Harman conditional rational-approximation bound (Lemma 2.2) -/

/-- **Baker–Harman conditional rational-approximation bound**: assuming
`GeneralizedQuasiRiemannHypothesis a`, for every `ε > 0` there exists `C > 0` such that for all
`x ≥ 1`, `α ∈ ℝ`, `q ≥ 1`, and `r ∈ ℤ` with `gcd(|r|, q) = 1`,
$$|S(x, \alpha)| \le C\,x^{a + \varepsilon}\,q^{1/2}\,(1 + x |\alpha - r / q|)^{1/2}.$$ -/
theorem exists_norm_moebiusExpSum_le_bakerHarman {a ε : ℝ}
    (hGQRH : GeneralizedQuasiRiemannHypothesis a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} (α : ℝ) {q : ℕ} [NeZero q] (r : ℤ),
      1 ≤ x → Nat.Coprime r.natAbs q →
      ‖moebiusExpSum x α‖ ≤
        C * x ^ (a + ε) * (q : ℝ) ^ (1 / 2 : ℝ) *
          (1 + x * |α - (r : ℝ) / q|) ^ (1 / 2 : ℝ) := by
  have ha0 : (1 / 2 : ℝ) ≤ a := half_le_of_generalizedQuasiRiemannHypothesis hGQRH
  obtain ⟨C₁, hC₁, hchar⟩ :=
    exists_norm_sum_moebius_mul_char_mul_stdExp_le hGQRH (show 0 < ε / 2 by positivity)
  obtain ⟨C_div, hC_div, hdiv⟩ :=
    exists_card_divisors_le_rpow (show 0 < ε / 8 by positivity)
  set C : ℝ := max 1 (C₁ * C_div)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun {x} α {q} _ r hx hr ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hq_pos : 0 < q := NeZero.pos q
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_pos
  set β : ℝ := α - (r : ℝ) / q
  have hγ_ge1 : 1 ≤ (1 + x * |β|) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num)
  by_cases hxq : x ^ (2 : ℕ) ≤ (q : ℝ)
  · have hx_le_sqrt : x ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hxq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le] at h1
      simpa using h1
    have hx_pow_ge1 : 1 ≤ x ^ (a + ε) := Real.one_le_rpow hx (by linarith)
    have h1_le_C : 1 ≤ C := le_max_left _ _
    calc ‖moebiusExpSum x α‖ ≤ x := norm_moebiusExpSum_le hx_pos.le α
      _ = 1 * 1 * x * 1 := by ring
      _ ≤ C * x ^ (a + ε) * (q : ℝ) ^ (1 / 2 : ℝ) * (1 + x * |β|) ^ (1 / 2 : ℝ) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul h1_le_C hx_pow_ge1 zero_le_one hC_pos.le)
            hx_le_sqrt hx_pos.le (by positivity)) hγ_ge1 zero_le_one (by positivity)
  push Not at hxq
  have hα_eq : α = (r : ℝ) / q + β := by dsimp only [β]; ring
  rw [hα_eq, moebiusExpSum_rat_add_eq x r hr β]
  set B_d : ℝ := C₁ * (q : ℝ) ^ (ε / 4) * x ^ (a + ε / 4) *
    (q : ℝ) ^ (1 / 2 : ℝ) * (1 + x * |β|) ^ (1 / 2 : ℝ)
  have hB_d_nn : 0 ≤ B_d := by dsimp only [B_d]; positivity
  have hd_bound : ∀ d ∈ q.divisors.attach,
      ‖(ArithmeticFunction.moebius d.1 : ℂ) * ((Nat.totient (q / d.1) : ℝ) : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ (q / d.1),
            gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod (q / d.1)) *
              ∑ m ∈ Finset.Icc 1 ⌊x / d.1⌋₊,
                (ArithmeticFunction.moebius m : ℂ) *
                  (χ.changeLevel (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2))) m *
                  CircleMethod.stdExp (β * (d.1 : ℝ) * (m : ℝ))‖ ≤ B_d := by
    intro d _
    have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
    have hd1 : (1 : ℝ) ≤ (d.1 : ℝ) := Nat.one_le_cast.mpr hd_pos
    set M : ℕ := q / d.1
    have : NeZero M := instNeZeroDivOfMemDivisors d
    have hM_pos : 0 < M := NeZero.pos M
    have hM_le_q : (M : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.div_le_self q d.1
    have hphi_pos : (0 : ℝ) < (M.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM_pos)
    have hμd : ‖(ArithmeticFunction.moebius d.1 : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d.1)
    have hinv_phi : ‖(((M.totient : ℝ) : ℂ))⁻¹‖ = ((M.totient : ℝ))⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hphi_pos.le]
    have hχ_term : ∀ χ : DirichletCharacter ℂ M,
        ‖gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod M) *
            ∑ m ∈ Finset.Icc 1 ⌊x / d.1⌋₊,
              (ArithmeticFunction.moebius m : ℂ) *
                (χ.changeLevel (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2))) m *
                CircleMethod.stdExp (β * (d.1 : ℝ) * (m : ℝ))‖ ≤ B_d := by
      intro χ
      rw [norm_mul, norm_mul]
      have hg_le : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
        calc ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ≤ Real.sqrt M :=
              norm_gaussSum_inv_stdAddChar_le_sqrt χ
          _ = (M : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow M
          _ ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_q (by norm_num)
      have hχr : ‖χ (r : ZMod M)‖ ≤ 1 := χ.norm_le_one _
      have hgχ : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ * ‖χ (r : ZMod M)‖ ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
        (mul_le_mul hg_le hχr (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      set K : ℕ := ⌊x / d.1⌋₊
      have hinner : ‖∑ m ∈ Finset.Icc 1 K,
          (ArithmeticFunction.moebius m : ℂ) *
            (χ.changeLevel (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2))) m *
            CircleMethod.stdExp (β * (d.1 : ℝ) * (m : ℝ))‖ ≤
          C₁ * (q : ℝ) ^ (ε / 4) * x ^ (a + ε / 4) * (1 + x * |β|) ^ (1 / 2 : ℝ) := by
        rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
        · rw [hK0]
          simp only [Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty, norm_zero]
          positivity
        · have h1 := hchar (χ.changeLevel (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2)))
            K (β * (d.1 : ℝ)) hK_pos
          have hdiv_eq : (ε / 2) / 2 = ε / 4 := by ring
          rw [hdiv_eq] at h1
          have hK_le_xd : (K : ℝ) ≤ x / (d.1 : ℝ) :=
            Nat.floor_le (div_nonneg hx_pos.le (by positivity))
          have hxd_le_x : x / (d.1 : ℝ) ≤ x := div_le_self hx_pos.le hd1
          have hK_le_x : (K : ℝ) ≤ x := hK_le_xd.trans hxd_le_x
          have hK_pow : (K : ℝ) ^ (a + ε / 4) ≤ x ^ (a + ε / 4) :=
            Real.rpow_le_rpow (Nat.cast_nonneg K) hK_le_x (by linarith)
          have hKγ_le : (K : ℝ) * |β * (d.1 : ℝ)| ≤ x * |β| := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < d.1)]
            have hKd : (K : ℝ) * (d.1 : ℝ) ≤ x :=
              (le_div_iff₀ (by positivity : (0 : ℝ) < d.1)).mp hK_le_xd
            calc (K : ℝ) * (|β| * (d.1 : ℝ)) = ((K : ℝ) * (d.1 : ℝ)) * |β| := by ring
              _ ≤ x * |β| := mul_le_mul_of_nonneg_right hKd (abs_nonneg β)
          have hγ_pow : (1 + (K : ℝ) * |β * (d.1 : ℝ)|) ^ (1 / 2 : ℝ) ≤
              (1 + x * |β|) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hK_pow (by positivity))
            hγ_pow (by positivity) (by positivity))
      calc ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ * ‖χ (r : ZMod M)‖ *
              ‖∑ m ∈ Finset.Icc 1 K,
                (ArithmeticFunction.moebius m : ℂ) *
                  (χ.changeLevel (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2))) m *
                  CircleMethod.stdExp (β * (d.1 : ℝ) * (m : ℝ))‖
          ≤ (q : ℝ) ^ (1 / 2 : ℝ) *
              (C₁ * (q : ℝ) ^ (ε / 4) * x ^ (a + ε / 4) * (1 + x * |β|) ^ (1 / 2 : ℝ)) :=
            mul_le_mul hgχ hinner (norm_nonneg _) (by positivity)
        _ = B_d := by dsimp only [B_d]; ring
    rw [norm_mul, norm_mul, hinv_phi]
    have hsum_χ : ‖∑ χ : DirichletCharacter ℂ M,
        gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod M) *
          ∑ m ∈ Finset.Icc 1 ⌊x / d.1⌋₊,
            (ArithmeticFunction.moebius m : ℂ) *
              (χ.changeLevel (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2))) m *
              CircleMethod.stdExp (β * (d.1 : ℝ) * (m : ℝ))‖ ≤ (M.totient : ℝ) * B_d := by
      calc ‖∑ χ : DirichletCharacter ℂ M, _‖
          ≤ ∑ χ : DirichletCharacter ℂ M, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _χ : DirichletCharacter ℂ M, B_d := Finset.sum_le_sum fun χ _ ↦ hχ_term χ
        _ = (Fintype.card (DirichletCharacter ℂ M) : ℝ) * B_d := by simp
        _ = (M.totient : ℝ) * B_d := by rw [card_dirichletCharacter_complex M]
    calc ‖(ArithmeticFunction.moebius d.1 : ℂ)‖ * ((M.totient : ℝ))⁻¹ *
            ‖∑ χ : DirichletCharacter ℂ M, _‖
        ≤ (1 * ((M.totient : ℝ))⁻¹) * ((M.totient : ℝ) * B_d) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hμd (inv_nonneg.mpr hphi_pos.le))
            hsum_χ (norm_nonneg _) (by positivity)
      _ = B_d := by rw [one_mul, inv_mul_cancel_left₀ hphi_pos.ne']
  have hcard_le : (q.divisors.attach.card : ℝ) ≤ C_div * (q : ℝ) ^ (ε / 8) := by
    rw [Finset.card_attach]
    exact hdiv q hq_pos
  have hq_rpow : (q : ℝ) ^ (ε / 8) * (q : ℝ) ^ (ε / 4) * x ^ (a + ε / 4) ≤ x ^ (a + ε) := by
    have hq_comb : (q : ℝ) ^ (ε / 8) * (q : ℝ) ^ (ε / 4) = (q : ℝ) ^ (3 * ε / 8) := by
      rw [← Real.rpow_add (by positivity)]
      ring_nf
    have hq_le_x : (q : ℝ) ^ (3 * ε / 8) ≤ x ^ (3 * ε / 4) := by
      calc (q : ℝ) ^ (3 * ε / 8)
          ≤ (x ^ (2 : ℕ)) ^ (3 * ε / 8) :=
            Real.rpow_le_rpow (Nat.cast_nonneg q) hxq.le (by positivity)
        _ = x ^ (3 * ε / 4) := by
            rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]
            ring_nf
    calc (q : ℝ) ^ (ε / 8) * (q : ℝ) ^ (ε / 4) * x ^ (a + ε / 4)
        = (q : ℝ) ^ (3 * ε / 8) * x ^ (a + ε / 4) := by rw [hq_comb]
      _ ≤ x ^ (3 * ε / 4) * x ^ (a + ε / 4) :=
          mul_le_mul_of_nonneg_right hq_le_x (by positivity)
      _ = x ^ (a + ε) := by
          rw [← Real.rpow_add hx_pos]
          ring_nf
  have hC1div_le : C₁ * C_div ≤ C := le_max_right _ _
  calc ‖∑ d ∈ q.divisors.attach, _‖
      ≤ ∑ d ∈ q.divisors.attach, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ q.divisors.attach, B_d := Finset.sum_le_sum hd_bound
    _ = (q.divisors.attach.card : ℝ) * B_d := by simp
    _ ≤ (C_div * (q : ℝ) ^ (ε / 8)) * B_d := mul_le_mul_of_nonneg_right hcard_le hB_d_nn
    _ = (C₁ * C_div) * ((q : ℝ) ^ (ε / 8) * (q : ℝ) ^ (ε / 4) * x ^ (a + ε / 4)) *
          (q : ℝ) ^ (1 / 2 : ℝ) * (1 + x * |β|) ^ (1 / 2 : ℝ) := by
        dsimp only [B_d]; ring
    _ ≤ C * x ^ (a + ε) * (q : ℝ) ^ (1 / 2 : ℝ) * (1 + x * |β|) ^ (1 / 2 : ℝ) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul hC1div_le hq_rpow (by positivity) hC_pos.le)
          le_rfl (by positivity) (by positivity)) le_rfl (by positivity) (by positivity)

end Papers.arxiv_2204_04613
