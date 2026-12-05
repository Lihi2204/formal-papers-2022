module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liudmyla Kryvonos, "Almost optimal
   polynomial approximation on convex sets in $\mathbb{C}$", arXiv:2210.09567 (v1),
   https://arxiv.org/abs/2210.09567. Original paper copyright (c) 2022 Liudmyla Kryvonos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2210_09567.Domains
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm

/-!
# Harmonic Bounds and Two-Constants Propagation on Double-Sector Domains

Subharmonic barrier estimates and two-constants propagation lemmas supporting Lemma 2
(`\label{EstimPol}`) in `arXiv:2210.09567v1`:
1. Local subharmonicity of truncated log-modulus $\log \max(\|f(z)\| / C, e^a)$ for holomorphic
   functions $f$ (`subharmonicOn_log_max_norm`).
2. Joukowski-map polynomial Bernstein bound on $\overline{D(0, R)}$ from $[-R, R] \subseteq K$
   (`norm_eval_le_three_pow_mul_of_doubleSector`).
3. Exterior sector Bernstein barrier on $K^c \cap \overline{D(0, R \cdot 2^{-(1-\alpha)})}$ via
   the planar Poisson integral on the right half-disc (`norm_eval_le_exp_compl_doubleSector`).
4. Annulus two-constants propagation from an interior open set $V \subset \mathrm{int}(K)$ to a
   compact right-sector arc box (`exists_doubleSector_arcBox_poly_decay`).

## Main declarations

* `Papers.«arxiv-2210.09567».subharmonicOn_log_max_norm`,
  `Papers.«arxiv-2210.09567».continuousOn_log_max_norm`,
  `Papers.«arxiv-2210.09567».norm_le_mul_exp_of_log_max_le`.
* `Papers.«arxiv-2210.09567».norm_eval_le_three_pow_mul_of_doubleSector`.
* `Papers.«arxiv-2210.09567».norm_eval_le_exp_compl_doubleSector`.
* `Papers.«arxiv-2210.09567».doubleSectorRightInterior`,
  `Papers.«arxiv-2210.09567».doubleSectorArcBox`,
  `Papers.«arxiv-2210.09567».exists_doubleSector_arcBox_poly_decay`.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`), Section 4, Lemma 2
(`\label{EstimPol}`, lines 352--394).
-/

public section

namespace Papers.arxiv_2210_09567

open Complex Filter InnerProductSpace Metric Polynomial Real Set TauCeti Topology
open scoped ComplexConjugate Real

/-! ### 1. Subharmonicity of Truncated Log-Modulus -/

/-- Continuity of the truncated log-modulus $z \mapsto \log \max(\|f(z)\| / C, e^a)$ on any set
where $f$ is continuous. -/
theorem continuousOn_log_max_norm {f : ℂ → ℂ} {S : Set ℂ} (hf : ContinuousOn f S) (C a : ℝ) :
    ContinuousOn (fun z ↦ Real.log (max (‖f z‖ / C) (Real.exp a))) S := by
  refine Real.continuousOn_log.comp ?_ fun z _ ↦ ?_
  · exact (hf.norm.div_const C).sup continuousOn_const
  · exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos a) (le_max_right _ _))

/-- Pointwise norm extraction from an upper bound on $\log \max(\|f(z)\| / C, e^a)$ when
$0 < C$. -/
theorem norm_le_mul_exp_of_log_max_le {f : ℂ → ℂ} {C a M : ℝ} (hC : 0 < C) {z : ℂ}
    (hle : Real.log (max (‖f z‖ / C) (Real.exp a)) ≤ M) : ‖f z‖ ≤ C * Real.exp M := by
  have hmax_pos : 0 < max (‖f z‖ / C) (Real.exp a) :=
    lt_of_lt_of_le (Real.exp_pos a) (le_max_right _ _)
  have hdiv : ‖f z‖ / C ≤ Real.exp M :=
    (le_max_left _ _).trans ((Real.exp_log hmax_pos).symm.trans_le (Real.exp_le_exp.mpr hle))
  exact ((div_le_iff₀ hC).mp hdiv).trans_eq (mul_comm _ _)

/-- Subharmonicity of the truncated log-modulus $z \mapsto \log \max(\|f(z)\| / C, e^a)$ on an
open set $U$ where $f$ is holomorphic, for $0 < C$. -/
theorem subharmonicOn_log_max_norm {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {C : ℝ} (hC : 0 < C) (a : ℝ) :
    SubharmonicOn (fun z ↦ Real.log (max (‖f z‖ / C) (Real.exp a))) U := by
  have hfa : AnalyticOnNhd ℂ f U := (analyticOnNhd_iff_differentiableOn hU).mpr hf
  refine subharmonicOn_of_locally_subharmonicOn fun x hx ↦ ?_
  by_cases hfx : f x = 0
  · have hcont : ContinuousAt (fun z ↦ ‖f z‖ / C) x :=
      ((hfa x hx).continuousAt.norm).div_const C
    have hlt : ‖f x‖ / C < Real.exp a := by simp [hfx, Real.exp_pos a]
    obtain ⟨V, hVsub, hVo, hVx⟩ := _root_.mem_nhds_iff.mp (hcont.eventually_lt_const hlt)
    refine ⟨V, hVo, hVx, ?_⟩
    exact (harmonicOnNhd_const a (s := U ∩ V)).subharmonicOn.congr (hU.inter hVo) fun y hy ↦ by
      rw [max_eq_right (le_of_lt (hVsub hy.2)), Real.log_exp]
  · have hcont : ContinuousAt f x := (hfa x hx).continuousAt
    obtain ⟨V, hVsub, hVo, hVx⟩ := _root_.mem_nhds_iff.mp (hcont.eventually_ne hfx)
    refine ⟨V, hVo, hVx, ?_⟩
    have hharm_log : HarmonicOnNhd (fun y ↦ Real.log ‖f y / (C : ℂ)‖) (U ∩ V) := fun y hy ↦
      ((hfa y hy.1).div_const : AnalyticAt ℂ (fun x ↦ f x / (C : ℂ)) y).harmonicAt_log_norm
        (div_ne_zero (hVsub hy.2) (Complex.ofReal_ne_zero.mpr hC.ne'))
    have hsup : SubharmonicOn ((fun y ↦ Real.log ‖f y / (C : ℂ)‖) ⊔ (fun _ ↦ a)) (U ∩ V) :=
      hharm_log.subharmonicOn.sup (harmonicOnNhd_const a).subharmonicOn (hU.inter hVo)
    refine hsup.congr (hU.inter hVo) fun y hy ↦ ?_
    have hpos : 0 < ‖f y‖ / C := div_pos (norm_pos_iff.mpr (hVsub hy.2)) hC
    have hnorm : ‖f y / (C : ℂ)‖ = ‖f y‖ / C := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hC.le]
    change Real.log (max (‖f y‖ / C) (Real.exp a)) = max (Real.log ‖f y / (C : ℂ)‖) a
    rw [hnorm]
    rcases le_total (‖f y‖ / C) (Real.exp a) with hle | hle
    · rw [max_eq_right hle, Real.log_exp, max_eq_right ((Real.log_le_log hpos hle).trans_eq
        (Real.log_exp a))]
    · rw [max_eq_left hle, max_eq_left ((Real.log_le_log (Real.exp_pos a) hle).trans'
        (Real.log_exp a).ge)]

/-! ### 2. Polynomial Bernstein Bound on `closedBall 0 R` -/

private lemma exists_joukowski_root {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ 1 ∧ 1 / 3 ≤ ‖w‖ ∧ (R / 2 : ℂ) * (w + w⁻¹) = z := by
  let ζ : ℂ := z / (R : ℂ)
  have hζ_norm : ‖ζ‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact (div_le_one hR).mpr hz
  obtain ⟨d, hd⟩ := Complex.isSquare (ζ ^ 2 - 1)
  let w₁ : ℂ := ζ + d
  let w₂ : ℂ := ζ - d
  have hprod : w₁ * w₂ = 1 := by
    calc w₁ * w₂ = ζ ^ 2 - d * d := by dsimp [w₁, w₂]; ring
      _ = ζ ^ 2 - (ζ ^ 2 - 1) := by rw [← hd]
      _ = 1 := by ring
  have hw₁_ne : w₁ ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hw₂_ne : w₂ ≠ 0 := right_ne_zero_of_mul_eq_one hprod
  have hw₁_inv : w₁⁻¹ = w₂ := inv_eq_of_mul_eq_one_right hprod
  have hw₂_inv : w₂⁻¹ = w₁ := inv_eq_of_mul_eq_one_left hprod
  have hsum : w₁ + w₂ = 2 * ζ := by dsimp [w₁, w₂]; ring
  have hnorm_prod : ‖w₁‖ * ‖w₂‖ = 1 := by rw [← norm_mul, hprod, norm_one]
  have hle_or : ‖w₁‖ ≤ 1 ∨ ‖w₂‖ ≤ 1 := by
    by_contra! hgt
    have : 1 < ‖w₁‖ * ‖w₂‖ := by nlinarith
    linarith
  rcases hle_or with hw₁ | hw₂
  · refine ⟨w₁, hw₁_ne, hw₁, ?_, ?_⟩
    · have hinv_le : ‖w₁‖⁻¹ ≤ 3 := by
        rw [← norm_inv, hw₁_inv, show w₂ = 2 * ζ - w₁ by rw [← hsum]; ring]
        calc ‖2 * ζ - w₁‖ ≤ ‖2 * ζ‖ + ‖w₁‖ := norm_sub_le _ _
          _ = 2 * ‖ζ‖ + ‖w₁‖ := by simp
          _ ≤ 2 * 1 + 1 := by linarith
          _ = 3 := by norm_num
      have hw₁_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁_ne
      rw [one_div, inv_le_comm₀ zero_lt_three hw₁_pos]
      exact hinv_le
    · rw [hw₁_inv, hsum, show (R / 2 : ℂ) * (2 * ζ) = z by
        dsimp [ζ]; field_simp [Complex.ofReal_ne_zero.mpr hR.ne']]
  · refine ⟨w₂, hw₂_ne, hw₂, ?_, ?_⟩
    · have hinv_le : ‖w₂‖⁻¹ ≤ 3 := by
        rw [← norm_inv, hw₂_inv, show w₁ = 2 * ζ - w₂ by rw [← hsum]; ring]
        calc ‖2 * ζ - w₂‖ ≤ ‖2 * ζ‖ + ‖w₂‖ := norm_sub_le _ _
          _ = 2 * ‖ζ‖ + ‖w₂‖ := by simp
          _ ≤ 2 * 1 + 1 := by linarith
          _ = 3 := by norm_num
      have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂_ne
      rw [one_div, inv_le_comm₀ zero_lt_three hw₂_pos]
      exact hinv_le
    · rw [hw₂_inv, add_comm, hsum, show (R / 2 : ℂ) * (2 * ζ) = z by
        dsimp [ζ]; field_simp [Complex.ofReal_ne_zero.mpr hR.ne']]

/-- Polynomial Bernstein inequality on the disc $\overline{D(0, R)}$ from a uniform bound on
`doubleSectorSet α R`: since $[-R, R] \subseteq K$, any polynomial $Q$ of degree $\le n$ bounded by
$C$ on $K$ satisfies $\|Q(z)\| \le C \cdot 3^n$ for all $\|z\| \le R$. -/
theorem norm_eval_le_three_pow_mul_of_doubleSector {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hR : 0 < R) {n : ℕ} {Q : ℂ[X]} (hdeg : Q.natDegree ≤ n) {C : ℝ}
    (hK : ∀ z ∈ doubleSectorSet α R, ‖Q.eval z‖ ≤ C) :
    ∀ z ∈ closedBall (0 : ℂ) R, ‖Q.eval z‖ ≤ C * (3 : ℝ) ^ n := by
  let P : ℂ[X] := ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (Q.coeff k * ((R / 2 : ℝ) : ℂ) ^ k) *
      (Polynomial.X ^ 2 + 1) ^ k * Polynomial.X ^ (n - k)
  have hP_eval : ∀ w : ℂ, w ≠ 0 →
      P.eval w = w ^ n * Q.eval ((R / 2 : ℂ) * (w + w⁻¹)) := by
    intro w hw
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    rw [show P.eval w = ∑ k ∈ Finset.range (n + 1),
        (Q.coeff k * ((R / 2 : ℝ) : ℂ) ^ k) * (w ^ 2 + 1) ^ k * w ^ (n - k) by
      dsimp [P]; rw [← Polynomial.coe_evalRingHom, map_sum]
      simp [Polynomial.coe_evalRingHom]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hwn : w ^ n = w ^ k * w ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    have hmul : ((R / 2 : ℂ) * (w + w⁻¹)) ^ k * w ^ k =
        ((R / 2 : ℝ) : ℂ) ^ k * (w ^ 2 + 1) ^ k := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      push_cast
      field_simp [hw]
    calc Q.coeff k * ((R / 2 : ℝ) : ℂ) ^ k * (w ^ 2 + 1) ^ k * w ^ (n - k)
        = Q.coeff k * (((R / 2 : ℝ) : ℂ) ^ k * (w ^ 2 + 1) ^ k) * w ^ (n - k) := by ring
      _ = Q.coeff k * (((R / 2 : ℂ) * (w + w⁻¹)) ^ k * w ^ k) * w ^ (n - k) := by rw [hmul]
      _ = w ^ k * w ^ (n - k) * (Q.coeff k * ((R / 2 : ℂ) * (w + w⁻¹)) ^ k) := by ring
      _ = w ^ n * (Q.coeff k * ((R / 2 : ℂ) * (w + w⁻¹)) ^ k) := by rw [hwn]
  have hP_bd : ∀ w ∈ closedBall (0 : ℂ) 1, ‖P.eval w‖ ≤ C := by
    have hfr : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖P.eval w‖ ≤ C := by
      intro w hw
      rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
      have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
      have hwinv : w⁻¹ = star w := by
        apply inv_eq_of_mul_eq_one_right
        rw [RCLike.star_def, Complex.mul_conj', hw]
        norm_num
      have harg_eq : (R / 2 : ℂ) * (w + w⁻¹) = ((R * w.re : ℝ) : ℂ) := by
        rw [hwinv, RCLike.star_def, Complex.add_conj]
        push_cast
        ring
      have hmem_K : ((R * w.re : ℝ) : ℂ) ∈ doubleSectorSet α R := by
        rw [mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R]
        refine ⟨?_, ?_⟩
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hR.le]
          calc R * |w.re| ≤ R * ‖w‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm w) hR.le
            _ = R := by rw [hw, mul_one]
        · simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re]
          exact mul_nonneg (abs_nonneg _)
            (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity)
              (by nlinarith [Real.pi_pos])).le
      rw [hP_eval w hw_ne, norm_mul, norm_pow, hw, one_pow, one_mul, harg_eq]
      exact hK _ hmem_K
    have hd : DiffContOnCl ℂ (fun w ↦ P.eval w) (ball (0 : ℂ) 1) :=
      P.differentiableOn.diffContOnCl
    intro w hw
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hw
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hfr hw
  intro z hz
  rw [mem_closedBall_zero_iff] at hz
  obtain ⟨w, hw_ne, hw_le, hw_ge, hw_eq⟩ := exists_joukowski_root hR hz
  have hPw := hP_bd w (mem_closedBall_zero_iff.mpr hw_le)
  rw [hP_eval w hw_ne, hw_eq, norm_mul, norm_pow] at hPw
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hpow_ge : (1 / 3 : ℝ) ^ n ≤ ‖w‖ ^ n := pow_le_pow_left₀ (by norm_num) hw_ge n
  have hpow_pos : 0 < (1 / 3 : ℝ) ^ n := by positivity
  calc ‖Q.eval z‖ = (‖w‖ ^ n)⁻¹ * (‖w‖ ^ n * ‖Q.eval z‖) := by
        field_simp [(pow_pos hw_pos n).ne']
    _ ≤ (3 : ℝ) ^ n * C := by
        refine mul_le_mul ?_ hPw (by positivity) (by positivity)
        rw [show (3 : ℝ) ^ n = ((1 / 3 : ℝ) ^ n)⁻¹ by rw [one_div, inv_pow, inv_inv]]
        exact inv_anti₀ hpow_pos hpow_ge
    _ = C * (3 : ℝ) ^ n := mul_comm _ _

/-! ### 3. Exterior Sector Bernstein Barrier via Half-Disc Poisson Integral -/

private def halfUnitDisc : Set ℂ := {ζ : ℂ | ‖ζ‖ < 1 ∧ 0 < ζ.re}

private lemma isOpen_halfUnitDisc : IsOpen halfUnitDisc :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_re)

private lemma isBounded_halfUnitDisc : Bornology.IsBounded halfUnitDisc :=
  isBounded_ball.subset fun _ h ↦ mem_ball_zero_iff.mpr h.1

private lemma closure_halfUnitDisc_eq :
    closure halfUnitDisc = {ζ : ℂ | ‖ζ‖ ≤ 1 ∧ 0 ≤ ζ.re} := by
  refine Subset.antisymm (closure_minimal (fun _ h ↦ ⟨h.1.le, h.2.le⟩)
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re))) ?_
  intro ζ ⟨hnorm, hre⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  set t : ℝ := min (ε / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
  have ht_le_eps : t ≤ ε / 2 := min_le_left _ _
  let w : ℂ := ((1 - t : ℝ) : ℂ) * ζ + ((t / 2 : ℝ) : ℂ)
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · calc ‖w‖ ≤ ‖((1 - t : ℝ) : ℂ) * ζ‖ + ‖((t / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = (1 - t) * ‖ζ‖ + t / 2 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
      _ ≤ (1 - t) * 1 + t / 2 := by nlinarith
      _ = 1 - t / 2 := by ring
      _ < 1 := by linarith
  · simp only [w, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    nlinarith
  · rw [dist_eq_norm, show ζ - w = (t : ℂ) * ζ - ((t / 2 : ℝ) : ℂ) by dsimp [w]; push_cast; ring]
    calc ‖(t : ℂ) * ζ - ((t / 2 : ℝ) : ℂ)‖ ≤ ‖(t : ℂ) * ζ‖ + ‖((t / 2 : ℝ) : ℂ)‖ :=
          norm_sub_le _ _
      _ = t * ‖ζ‖ + t / 2 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg (by linarith)]
      _ ≤ t * 1 + t / 2 := by nlinarith
      _ = 3 / 2 * t := by ring
      _ ≤ 3 / 2 * (ε / 2) := by linarith
      _ < ε := by linarith

private lemma mem_frontier_halfUnitDisc {ζ : ℂ} (hζ : ζ ∈ frontier halfUnitDisc) :
    ‖ζ‖ ≤ 1 ∧ 0 ≤ ζ.re ∧ (‖ζ‖ = 1 ∨ ζ.re = 0) := by
  rw [isOpen_halfUnitDisc.frontier_eq, closure_halfUnitDisc_eq, Set.mem_sdiff,
    Set.mem_ofPred_eq, halfUnitDisc, Set.mem_ofPred_eq] at hζ
  rcases hζ with ⟨⟨h1, h2⟩, hnot⟩
  refine ⟨h1, h2, ?_⟩
  by_contra! hne
  exact hnot ⟨lt_of_le_of_ne h1 hne.1, lt_of_le_of_ne h2 hne.2.symm⟩

private lemma mem_slitPlane_of_mem_closure_halfUnitDisc {ζ : ℂ} (hζ : ζ ∈ closure halfUnitDisc)
    (hz : ζ ≠ 0) : ζ ∈ Complex.slitPlane := by
  rw [closure_halfUnitDisc_eq, Set.mem_ofPred_eq] at hζ
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le hζ.2 with hre | hre
  · exact Or.inr fun him ↦ hz (Complex.ext hre.symm him)
  · exact Or.inl hre

private noncomputable def oddCutoff (s : ℝ) (w : ℂ) : ℝ := max (-1) (min 1 (w.re / s))

private lemma continuous_oddCutoff (s : ℝ) : Continuous (oddCutoff s) :=
  continuous_const.max (continuous_const.min (Complex.continuous_re.div_const s))

private lemma abs_oddCutoff_le_one (s : ℝ) (w : ℂ) : |oddCutoff s w| ≤ 1 := by
  dsimp [oddCutoff]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma oddCutoff_neg_star (s : ℝ) (w : ℂ) : oddCutoff s (-star w) = -oddCutoff s w := by
  dsimp [oddCutoff]
  rw [neg_div]
  by_cases h1 : w.re / s ≤ -1
  · rw [min_eq_right (by linarith : w.re / s ≤ 1), max_eq_left h1,
      min_eq_left (by linarith : 1 ≤ -(w.re / s)), max_eq_right (by norm_num)]
    norm_num
  · by_cases h2 : 1 ≤ w.re / s
    · rw [min_eq_left h2, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
        min_eq_right (by linarith : -(w.re / s) ≤ 1),
        max_eq_left (by linarith : -(w.re / s) ≤ -1)]
    · rw [min_eq_right (by linarith : w.re / s ≤ 1), max_eq_right (by linarith : -1 ≤ w.re / s),
        min_eq_right (by linarith : -(w.re / s) ≤ 1),
        max_eq_right (by linarith : -1 ≤ -(w.re / s))]

private lemma oddCutoff_of_re_zero (s : ℝ) {w : ℂ} (hw : w.re = 0) : oddCutoff s w = 0 := by
  simp [oddCutoff, hw]

private lemma oddCutoff_of_re_ge (s : ℝ) (hs : 0 < s) {w : ℂ} (hw : s ≤ w.re) :
    oddCutoff s w = 1 := by
  have hge : 1 ≤ w.re / s := (one_le_div hs).mpr hw
  dsimp [oddCutoff]
  rw [min_eq_left hge, max_eq_right (by norm_num)]

private lemma oddCutoff_nonneg_of_re_nonneg (s : ℝ) (hs : 0 < s) {w : ℂ} (hw : 0 ≤ w.re) :
    0 ≤ oddCutoff s w := by
  dsimp [oddCutoff]
  exact le_max_of_le_right (le_min zero_le_one (div_nonneg hw hs.le))

private lemma circleAverage_neg_star (f : ℂ → ℝ) :
    Real.circleAverage (fun w ↦ f (-star w)) 0 1 = Real.circleAverage f 0 1 := by
  have h1 : Real.circleAverage (fun w ↦ f (-star w)) 0 1 =
      Real.circleAverage (fun w ↦ f (-w⁻¹)) 0 1 := by
    refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
    have hw1 : ‖w‖ = 1 := by simpa using hw
    have hinv : w⁻¹ = star w := inv_eq_of_mul_eq_one_right (by
      rw [RCLike.star_def, Complex.mul_conj', hw1]; norm_num)
    rw [hinv]
  have h2 : Real.circleAverage (fun w ↦ f (-w⁻¹)) 0 1 =
      Real.circleAverage (fun w ↦ f (-w)) 0 1 :=
    Real.circleAverage_zero_one_congr_inv (f := fun w ↦ f (-w))
  have h3 : Real.circleAverage (fun w ↦ f (-w)) 0 1 = Real.circleAverage f 0 1 := by
    rw [Real.circleAverage_def, Real.circleAverage_eq_integral_add Real.pi]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    congr 1
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_add]
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [h1, h2, h3]

private lemma planarPoissonIntegral_oddCutoff_eq_zero_of_re_zero (s : ℝ) {ζ : ℂ}
    (hζ_re : ζ.re = 0) : planarPoissonIntegral (oddCutoff s) 0 1 ζ = 0 := by
  have hsymm : ∀ w : ℂ, poissonKernel 0 ζ (-star w) = poissonKernel 0 ζ w := by
    intro w
    have hζ_neg_star : -star ζ = ζ := Complex.ext (by simp [hζ_re]) (by simp)
    have hnorm_sub : ‖-star w - ζ‖ = ‖w - ζ‖ := by
      calc ‖-star w - ζ‖ = ‖-star w - (-star ζ)‖ := by rw [hζ_neg_star]
        _ = ‖-star (w - ζ)‖ := by
            congr 1; simp [sub_eq_add_neg, add_comm]
        _ = ‖w - ζ‖ := by rw [norm_neg, norm_star]
    simp only [poissonKernel_def, sub_zero, norm_neg, norm_star, hnorm_sub]
  have hneg : Real.circleAverage (poissonKernel 0 ζ • oddCutoff s) 0 1 =
      -Real.circleAverage (poissonKernel 0 ζ • oddCutoff s) 0 1 := by
    conv_lhs => rw [← circleAverage_neg_star (poissonKernel 0 ζ • oddCutoff s)]
    have heq : (fun w ↦ (poissonKernel 0 ζ • oddCutoff s) (-star w)) =
        (-1 : ℝ) • (poissonKernel 0 ζ • oddCutoff s) := by
      ext w
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, neg_mul, one_mul, hsymm w,
        oddCutoff_neg_star, mul_neg]
    rw [heq, Real.circleAverage_smul, neg_one_smul]
  rw [planarPoissonIntegral_def]
  linarith

private lemma planarPoissonIntegral_oddCutoff_le (s : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 / 2) :
    planarPoissonIntegral (oddCutoff s) 0 1 ζ ≤ 32 * ‖ζ‖ := by
  have hball : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hK : ContinuousOn (poissonKernel 0 ζ) (sphere 0 |1|) :=
    continuousOn_poissonKernel (Set.disjoint_right.mp sphere_disjoint_ball (by simpa using hball))
  have hK_neg_star : ContinuousOn (fun w ↦ poissonKernel 0 ζ (-star w)) (sphere 0 |1|) := by
    refine hK.comp (continuous_neg.comp continuous_star).continuousOn fun w hw ↦ ?_
    simpa [norm_star] using hw
  have hint1 : CircleIntegrable (poissonKernel 0 ζ • oddCutoff s) 0 1 :=
    (hK.mul (continuous_oddCutoff s).continuousOn).circleIntegrable'
  have hint2 : CircleIntegrable (fun w ↦ poissonKernel 0 ζ (-star w) * (-oddCutoff s w)) 0 1 :=
    (hK_neg_star.mul (continuous_oddCutoff s).neg.continuousOn).circleIntegrable'
  have hsymm_eq : Real.circleAverage (poissonKernel 0 ζ • oddCutoff s) 0 1 =
      Real.circleAverage (fun w ↦ poissonKernel 0 ζ (-star w) * (-oddCutoff s w)) 0 1 := by
    rw [← circleAverage_neg_star (poissonKernel 0 ζ • oddCutoff s)]
    congr 1; ext w
    change poissonKernel 0 ζ (-star w) * oddCutoff s (-star w) =
      poissonKernel 0 ζ (-star w) * -oddCutoff s w
    rw [oddCutoff_neg_star]
  have h2I : 2 * planarPoissonIntegral (oddCutoff s) 0 1 ζ =
      Real.circleAverage
        (fun w ↦ (poissonKernel 0 ζ w - poissonKernel 0 ζ (-star w)) * oddCutoff s w) 0 1 := by
    rw [two_mul, planarPoissonIntegral_def]
    nth_rw 2 [hsymm_eq]
    rw [← Real.circleAverage_add hint1 hint2]
    congr 1; ext w
    change poissonKernel 0 ζ w * oddCutoff s w +
      poissonKernel 0 ζ (-star w) * -oddCutoff s w =
      (poissonKernel 0 ζ w - poissonKernel 0 ζ (-star w)) * oddCutoff s w
    ring
  have hpt : ∀ w ∈ sphere (0 : ℂ) |1|,
      (poissonKernel 0 ζ w - poissonKernel 0 ζ (-star w)) * oddCutoff s w ≤ 64 * ‖ζ‖ := by
    intro w hw
    rw [abs_one, mem_sphere_zero_iff_norm] at hw
    have hw_sub : 1 / 2 ≤ ‖w - ζ‖ := by
      have := norm_sub_norm_le w ζ
      linarith [hw]
    have hw_star_sub : 1 / 2 ≤ ‖-star w - ζ‖ := by
      have := norm_sub_norm_le (-star w) ζ
      rw [norm_neg, norm_star, hw] at this
      linarith
    have hnum_diff : ‖-star w - ζ‖ ^ 2 - ‖w - ζ‖ ^ 2 = 4 * w.re * ζ.re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.neg_re,
        Complex.neg_im, RCLike.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hk_diff : |poissonKernel 0 ζ w - poissonKernel 0 ζ (-star w)| ≤ 64 * ‖ζ‖ := by
      simp only [poissonKernel_def, sub_zero, norm_neg, norm_star, hw, one_pow]
      have hden_pos : 0 < ‖w - ζ‖ ^ 2 * ‖-star w - ζ‖ ^ 2 := by positivity
      have h1 : (1 / 4 : ℝ) ≤ ‖w - ζ‖ ^ 2 := by nlinarith
      have h2 : (1 / 4 : ℝ) ≤ ‖-star w - ζ‖ ^ 2 := by nlinarith
      have hden_ge : 1 / 16 ≤ ‖w - ζ‖ ^ 2 * ‖-star w - ζ‖ ^ 2 := by nlinarith
      have hfrac : (1 - ‖ζ‖ ^ 2) / ‖w - ζ‖ ^ 2 - (1 - ‖ζ‖ ^ 2) / ‖-star w - ζ‖ ^ 2 =
          (1 - ‖ζ‖ ^ 2) * (4 * w.re * ζ.re) / (‖w - ζ‖ ^ 2 * ‖-star w - ζ‖ ^ 2) := by
        rw [div_sub_div _ _ (by positivity) (by positivity)]
        congr 1
        calc (1 - ‖ζ‖ ^ 2) * ‖-star w - ζ‖ ^ 2 - ‖w - ζ‖ ^ 2 * (1 - ‖ζ‖ ^ 2)
            = (1 - ‖ζ‖ ^ 2) * (‖-star w - ζ‖ ^ 2 - ‖w - ζ‖ ^ 2) := by ring
          _ = (1 - ‖ζ‖ ^ 2) * (4 * w.re * ζ.re) := by rw [hnum_diff]
      rw [hfrac, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      have h1z : |1 - ‖ζ‖ ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (by nlinarith [norm_nonneg ζ])]
        nlinarith [norm_nonneg ζ]
      have hwre : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans_eq hw
      have hzre : |ζ.re| ≤ ‖ζ‖ := Complex.abs_re_le_norm ζ
      have hnum_abs : |(1 - ‖ζ‖ ^ 2) * (4 * w.re * ζ.re)| ≤ 4 * ‖ζ‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        calc |1 - ‖ζ‖ ^ 2| * (4 * |w.re| * |ζ.re|)
            ≤ 1 * (4 * 1 * ‖ζ‖) := by
              refine mul_le_mul h1z ?_ (by positivity) zero_le_one
              exact mul_le_mul (mul_le_mul_of_nonneg_left hwre (by norm_num)) hzre
                (abs_nonneg _) (by positivity)
          _ = 4 * ‖ζ‖ := by ring
      calc |(1 - ‖ζ‖ ^ 2) * (4 * w.re * ζ.re)| ≤ 4 * ‖ζ‖ := hnum_abs
        _ = (64 * ‖ζ‖) * (1 / 16) := by ring
        _ ≤ (64 * ‖ζ‖) * (‖w - ζ‖ ^ 2 * ‖-star w - ζ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
    calc (poissonKernel 0 ζ w - poissonKernel 0 ζ (-star w)) * oddCutoff s w
        ≤ |(poissonKernel 0 ζ w - poissonKernel 0 ζ (-star w)) * oddCutoff s w| := le_abs_self _
      _ = |poissonKernel 0 ζ w - poissonKernel 0 ζ (-star w)| * |oddCutoff s w| := abs_mul _ _
      _ ≤ (64 * ‖ζ‖) * 1 := by
          exact mul_le_mul hk_diff (abs_oddCutoff_le_one s w) (abs_nonneg _) (by positivity)
      _ = 64 * ‖ζ‖ := mul_one _
  have hint_diff : CircleIntegrable
      (fun w ↦ (poissonKernel 0 ζ w - poissonKernel 0 ζ (-star w)) * oddCutoff s w) 0 1 :=
    ((hK.sub hK_neg_star).mul (continuous_oddCutoff s).continuousOn).circleIntegrable'
  have hle_avg := Real.circleAverage_mono_on_of_le_circle hint_diff hpt
  linarith [h2I]

private noncomputable def poissonExt (g : ℂ → ℝ) (ζ : ℂ) : ℝ :=
  if ‖ζ‖ < 1 then planarPoissonIntegral g 0 1 ζ else g ζ

private lemma harmonicOnNhd_poissonExt {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) :
    HarmonicOnNhd (poissonExt g) (ball (0 : ℂ) 1) := by
  have hg' : ContinuousOn g (sphere 0 |1|) := by simpa [abs_one] using hg
  have hint : CircleIntegrable g 0 1 := hg'.circleIntegrable'
  have hharm : HarmonicOnNhd (planarPoissonIntegral g 0 1) (ball (0 : ℂ) 1) :=
    (harmonicOnNhd_planarPoissonIntegral hint).mono fun z hz hmem ↦ by
      rw [abs_one, mem_sphere_zero_iff_norm] at hmem
      rw [mem_ball_zero_iff] at hz
      linarith
  intro z hz
  refine (harmonicAt_congr_nhds ?_).2 (hharm z hz)
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  simp [poissonExt, mem_ball_zero_iff.mp hw]

private lemma continuousOn_poissonExt {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) :
    ContinuousOn (poissonExt g) (closedBall (0 : ℂ) 1) := by
  have hg' : ContinuousOn g (sphere 0 |1|) := by simpa [abs_one] using hg
  intro ζ hζ
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hζ) with hlt | heq
  · have hcont := (harmonicOnNhd_poissonExt hg ζ (mem_ball_zero_iff.mpr hlt)).1.continuousAt
    exact hcont.continuousWithinAt
  · have hζ_sph : ζ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr heq
    have hζ_sph' : ζ ∈ sphere (0 : ℂ) |1| := by simpa [abs_one] using hζ_sph
    have htend : Tendsto (planarPoissonIntegral g 0 1) (𝓝[ball 0 1] ζ) (𝓝 (g ζ)) := by
      simpa [abs_one] using tendsto_planarPoissonIntegral (R := 1) hg' hζ_sph'
    have hball_tend : (fun w ↦ poissonExt g w) =ᶠ[𝓝[ball 0 1] ζ]
        planarPoissonIntegral g 0 1 := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp [poissonExt, mem_ball_zero_iff.mp hw]
    have htend1 : Tendsto (poissonExt g) (𝓝[ball 0 1] ζ) (𝓝 (g ζ)) := htend.congr' hball_tend.symm
    have hsphere_tend : Tendsto (poissonExt g) (𝓝[sphere 0 1] ζ) (𝓝 (g ζ)) := by
      have hcont_g : ContinuousWithinAt g (sphere 0 1) ζ := hg ζ hζ_sph
      refine hcont_g.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
      simp [poissonExt, hw1]
    have hsplit : closedBall (0 : ℂ) 1 = ball (0 : ℂ) 1 ∪ sphere (0 : ℂ) 1 := by
      ext w; simp [le_iff_lt_or_eq]
    have heq_ext : poissonExt g ζ = g ζ := by simp [poissonExt, heq]
    rw [ContinuousWithinAt, heq_ext, hsplit, nhdsWithin_union]
    exact htend1.sup hsphere_tend

private lemma norm_eval_le_exp_top_halfUnitDisc {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hα_gt : 1 - α < α) (hR : 0 < R) {n : ℕ} {Q : ℂ[X]} (hdeg : Q.natDegree ≤ n) {C : ℝ}
    (hC : 0 < C) (hK : ∀ z ∈ doubleSectorSet α R, ‖Q.eval z‖ ≤ C) :
    ∀ ζ ∈ halfUnitDisc, ‖ζ‖ ≤ 1 / 2 →
      ‖Q.eval ((R : ℂ) * I * ζ ^ ((1 - α : ℝ) : ℂ))‖ ≤
        C * Real.exp ((32 * Real.log 3) * n * ‖ζ‖) := by
  set β : ℝ := 1 - α
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβ_lt : β < 1 / 2 := by dsimp [β]; linarith
  let ψ : ℂ → ℂ := fun ζ ↦ (R : ℂ) * I * ζ ^ (β : ℂ)
  have hψ_cont : ContinuousOn ψ (closure halfUnitDisc) := by
    intro ζ hζ
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · rw [ContinuousWithinAt, show ψ 0 = 0 by simp [ψ, Complex.zero_cpow
        (Complex.ofReal_ne_zero.mpr hβ_pos.ne')]]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hpos : 0 < (ε / R) ^ (1 / β) := Real.rpow_pos_of_pos (div_pos hε hR) _
      refine eventually_nhdsWithin_of_eventually_nhds
        (Filter.Eventually.mono (Metric.ball_mem_nhds 0 hpos) fun w hw ↦ ?_)
      rw [dist_zero_right] at hw
      rw [dist_zero_right, show ‖ψ w‖ = R * ‖w‖ ^ β by
        simp [ψ, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_cpow_real]]
      have hlt : ‖w‖ ^ β < ((ε / R) ^ (1 / β)) ^ β :=
        Real.rpow_lt_rpow (norm_nonneg _) hw hβ_pos
      rw [← Real.rpow_mul (div_pos hε hR).le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one] at hlt
      calc R * ‖w‖ ^ β < R * (ε / R) := mul_lt_mul_of_pos_left hlt hR
        _ = ε := mul_div_cancel₀ ε hR.ne'
    · have hslit := mem_slitPlane_of_mem_closure_halfUnitDisc hζ hζ0
      have hana : AnalyticAt ℂ ψ ζ :=
        (analyticAt_const : AnalyticAt ℂ (fun _ ↦ (R : ℂ) * I) ζ).mul
          (analyticAt_id.cpow analyticAt_const hslit)
      exact hana.continuousAt.continuousWithinAt
  have hψ_diff : DifferentiableOn ℂ ψ halfUnitDisc := fun ζ hζ ↦ by
    have hslit : ζ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hζ.2)
    exact ((analyticAt_const : AnalyticAt ℂ (fun _ ↦ (R : ℂ) * I) ζ).mul
      (analyticAt_id.cpow analyticAt_const hslit)).differentiableAt.differentiableWithinAt
  have hnorm_bd : ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖ψ ζ‖ ≤ R := fun ζ hζ ↦ by
    rw [mem_closedBall_zero_iff] at hζ
    simp only [ψ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_I, mul_one,
      Complex.norm_cpow_real]
    calc R * ‖ζ‖ ^ β ≤ R * 1 ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hζ hβ_pos.le) hR.le
      _ = R := by simp
  have hre_zero_mem_K : ∀ ζ ∈ frontier halfUnitDisc, ζ.re = 0 → ψ ζ ∈ doubleSectorSet α R := by
    intro ζ hζ hre
    have hζ_le : ‖ζ‖ ≤ 1 := (mem_frontier_halfUnitDisc hζ).1
    have hnorm_ψ : ‖ψ ζ‖ ≤ R := hnorm_bd ζ (mem_closedBall_zero_iff.mpr hζ_le)
    rw [mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R]
    refine ⟨hnorm_ψ, ?_⟩
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · simp [ψ, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hβ_pos.ne')]
    · have him_ne : ζ.im ≠ 0 := fun him ↦ hζ0 (Complex.ext hre him)
      have hcos_pos : 0 < Real.cos (α * Real.pi / 2) := Real.cos_pos_of_mem_Ioo
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have hsin_nn : 0 ≤ Real.sin (α * Real.pi / 2) := Real.sin_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have hc : (ψ ζ).re = (R * ‖ζ‖ ^ β) * (-Real.sin (ζ.arg * β)) ∧
          (ψ ζ).im = (R * ‖ζ‖ ^ β) * Real.cos (ζ.arg * β) := by
        simp only [ψ, Complex.cpow_ofReal, Complex.mul_re, Complex.mul_im, Complex.add_re,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, sub_zero, zero_mul, add_zero, mul_one, zero_add]
        constructor <;> ring
      rcases lt_or_gt_of_ne him_ne with him | him
      · have harg : ζ.arg = -(Real.pi / 2) := Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hre, him⟩
        rw [hc.1, hc.2, harg, neg_mul, Real.sin_neg, neg_neg, Real.cos_neg]
        have hangle : Real.pi / 2 * β = Real.pi / 2 - α * Real.pi / 2 := by dsimp [β]; ring
        rw [hangle, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
        have hpow_nn : 0 ≤ ‖ζ‖ ^ β := Real.rpow_nonneg (norm_nonneg ζ) β
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), Real.tan_eq_sin_div_cos]
        have heq : R * ‖ζ‖ ^ β * Real.sin (α * Real.pi / 2) =
            R * ‖ζ‖ ^ β * Real.cos (α * Real.pi / 2) *
              (Real.sin (α * Real.pi / 2) / Real.cos (α * Real.pi / 2)) := by
          field_simp [hcos_pos.ne']
        exact heq.le
      · have harg : ζ.arg = Real.pi / 2 := Complex.arg_eq_pi_div_two_iff.mpr ⟨hre, him⟩
        rw [hc.1, hc.2, harg]
        have hangle : Real.pi / 2 * β = Real.pi / 2 - α * Real.pi / 2 := by dsimp [β]; ring
        rw [hangle, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
        have hpow_nn : 0 ≤ ‖ζ‖ ^ β := Real.rpow_nonneg (norm_nonneg ζ) β
        rw [abs_of_nonneg (by positivity),
          abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hR.le hpow_nn)
            (neg_nonpos.mpr hcos_pos.le)),
          Real.tan_eq_sin_div_cos]
        have heq : R * ‖ζ‖ ^ β * Real.sin (α * Real.pi / 2) =
            -(R * ‖ζ‖ ^ β * -Real.cos (α * Real.pi / 2)) *
              (Real.sin (α * Real.pi / 2) / Real.cos (α * Real.pi / 2)) := by
          field_simp [hcos_pos.ne']
        exact heq.le
  let u : ℂ → ℝ := fun ζ ↦ Real.log (max (‖Q.eval (ψ ζ)‖ / C) (Real.exp (-1)))
  have hu_cont : ContinuousOn u (closure halfUnitDisc) :=
    continuousOn_log_max_norm (Q.continuous.continuousOn.comp hψ_cont (mapsTo_image _ _)) C (-1)
  have hu_sub : SubharmonicOn u halfUnitDisc :=
    subharmonicOn_log_max_norm isOpen_halfUnitDisc
      (fun ζ hζ ↦ Q.differentiableAt.differentiableWithinAt.comp ζ (hψ_diff ζ hζ)
        (mapsTo_univ _ _)) hC (-1)
  have hu_bd : ∀ ζ ∈ closure halfUnitDisc, u ζ ≤ n * Real.log 3 := fun ζ hζ ↦ by
    have hζ_le : ‖ζ‖ ≤ 1 := by
      rw [closure_halfUnitDisc_eq, Set.mem_ofPred_eq] at hζ
      exact hζ.1
    have hQ_bd : ‖Q.eval (ψ ζ)‖ ≤ C * (3 : ℝ) ^ n :=
      norm_eval_le_three_pow_mul_of_doubleSector hα₀ hα₁ hR hdeg hK (ψ ζ)
        (mem_closedBall_zero_iff.mpr (hnorm_bd ζ (mem_closedBall_zero_iff.mpr hζ_le)))
    have hdiv : ‖Q.eval (ψ ζ)‖ / C ≤ (3 : ℝ) ^ n := (div_le_iff₀ hC).mpr (by linarith)
    have hexp_le : Real.exp (-1) ≤ (3 : ℝ) ^ n := by
      have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      exact this.trans (one_le_pow₀ (by norm_num))
    have hmax_le : max (‖Q.eval (ψ ζ)‖ / C) (Real.exp (-1)) ≤ (3 : ℝ) ^ n := max_le hdiv hexp_le
    have hmax_pos : 0 < max (‖Q.eval (ψ ζ)‖ / C) (Real.exp (-1)) :=
      lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
    calc u ζ ≤ Real.log ((3 : ℝ) ^ n) := Real.log_le_log hmax_pos hmax_le
      _ = n * Real.log 3 := by rw [Real.log_pow]
  have hu_re_zero : ∀ ζ ∈ frontier halfUnitDisc, ζ.re = 0 → u ζ ≤ 0 := fun ζ hζ hre ↦ by
    have hQ_bd : ‖Q.eval (ψ ζ)‖ ≤ C := hK (ψ ζ) (hre_zero_mem_K ζ hζ hre)
    have hdiv : ‖Q.eval (ψ ζ)‖ / C ≤ 1 := (div_le_one hC).mpr hQ_bd
    have hexp_le : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hmax_pos : 0 < max (‖Q.eval (ψ ζ)‖ / C) (Real.exp (-1)) :=
      lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
    calc u ζ ≤ Real.log 1 := Real.log_le_log hmax_pos (max_le hdiv hexp_le)
      _ = 0 := Real.log_one
  intro ζ hζ_mem hζ_norm
  change ‖Q.eval (ψ ζ)‖ ≤ C * Real.exp ((32 * Real.log 3) * n * ‖ζ‖)
  refine norm_le_mul_exp_of_log_max_le (f := fun w ↦ Q.eval (ψ w)) hC (a := -1) ?_
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hI_mem : I ∈ frontier halfUnitDisc := by
    rw [isOpen_halfUnitDisc.frontier_eq, closure_halfUnitDisc_eq, Set.mem_sdiff,
      Set.mem_ofPred_eq, halfUnitDisc, Set.mem_ofPred_eq]
    exact ⟨⟨by simp, by simp⟩, fun h ↦ by simp at h⟩
  have hnegI_mem : -I ∈ frontier halfUnitDisc := by
    rw [isOpen_halfUnitDisc.frontier_eq, closure_halfUnitDisc_eq, Set.mem_sdiff,
      Set.mem_ofPred_eq, halfUnitDisc, Set.mem_ofPred_eq]
    exact ⟨⟨by simp, by simp⟩, fun h ↦ by simp at h⟩
  have hu_I : u I ≤ 0 := hu_re_zero I hI_mem (by simp)
  have hu_negI : u (-I) ≤ 0 := hu_re_zero (-I) hnegI_mem (by simp)
  have hcont_I : ContinuousWithinAt u (closure halfUnitDisc) I :=
    hu_cont I (frontier_subset_closure hI_mem)
  have hcont_negI : ContinuousWithinAt u (closure halfUnitDisc) (-I) :=
    hu_cont (-I) (frontier_subset_closure hnegI_mem)
  obtain ⟨δ₁, hδ₁, hball_I⟩ := Metric.continuousWithinAt_iff.mp hcont_I η hη
  obtain ⟨δ₂, hδ₂, hball_negI⟩ := Metric.continuousWithinAt_iff.mp hcont_negI η hη
  set δ : ℝ := min (min δ₁ δ₂) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by norm_num)
  set s : ℝ := δ ^ 2 / 4
  have hs_pos : 0 < s := by positivity
  let H : ℂ → ℝ := fun w ↦ η + (n * Real.log 3) * poissonExt (oddCutoff s) w
  have hg_cont : ContinuousOn (oddCutoff s) (sphere 0 1) := (continuous_oddCutoff s).continuousOn
  have hH_harm : HarmonicOnNhd H (halfUnitDisc) := fun w hw ↦ by
    have hball_w : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw.1
    exact (harmonicAt_const η).add (harmonicOnNhd_poissonExt hg_cont w hball_w).const_smul
  have hH_cont : ContinuousOn H (closure halfUnitDisc) := by
    have hsub : closure halfUnitDisc ⊆ closedBall (0 : ℂ) 1 := by
      rw [closure_halfUnitDisc_eq]
      exact fun _ hw ↦ mem_closedBall_zero_iff.mpr hw.1
    exact continuousOn_const.add
      (continuousOn_const.mul ((continuousOn_poissonExt hg_cont).mono hsub))
  have hH_fr : ∀ w ∈ frontier halfUnitDisc, u w ≤ H w := by
    intro w hw
    have ⟨hw_norm, hw_re, hcase⟩ := mem_frontier_halfUnitDisc hw
    by_cases hre0 : w.re = 0
    · have hu_le : u w ≤ 0 := hu_re_zero w hw hre0
      have hp_eq : poissonExt (oddCutoff s) w = 0 := by
        dsimp [poissonExt]
        split_ifs with hlt
        · exact planarPoissonIntegral_oddCutoff_eq_zero_of_re_zero s hre0
        · exact oddCutoff_of_re_zero s hre0
      dsimp [H]
      rw [hp_eq, mul_zero, add_zero]
      linarith
    · have hw1 : ‖w‖ = 1 := hcase.resolve_right hre0
      have hp_eq : poissonExt (oddCutoff s) w = oddCutoff s w := by
        simp [poissonExt, hw1]
      dsimp [H]
      rw [hp_eq]
      rcases le_or_gt w.re s with hws | hws
      · have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
        have hs_le : s ≤ 1 / 16 := by dsimp [s]; nlinarith
        have him_sq : 1 - s ^ 2 ≤ w.im ^ 2 := by
          have hnorm_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
            have hsq : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw1, one_pow]
            simpa [Complex.normSq_apply, sq] using hsq
          have : w.re ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) hws
          linarith
        have him_abs : 1 - s ^ 2 ≤ |w.im| := by
          have h1s_nn : 0 ≤ 1 - s ^ 2 := by nlinarith
          have h1s_sq : (1 - s ^ 2) ^ 2 ≤ |w.im| ^ 2 := by
            rw [sq_abs]
            exact (by nlinarith : (1 - s ^ 2) ^ 2 ≤ 1 - s ^ 2).trans him_sq
          exact (sq_le_sq₀ h1s_nn (abs_nonneg _)).mp h1s_sq
        have hdist_sq : w.re ^ 2 + (1 - |w.im|) ^ 2 < δ ^ 2 := by
          have h1im : 0 ≤ 1 - |w.im| := sub_nonneg.mpr ((Complex.abs_im_le_norm w).trans_eq hw1)
          have hre_sq : w.re ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) hws
          have him_diff_sq : (1 - |w.im|) ^ 2 ≤ s ^ 4 := by
            have : 1 - |w.im| ≤ s ^ 2 := by linarith
            nlinarith [sq_nonneg s]
          have hs2_le : s ^ 2 ≤ 1 := by nlinarith
          have hs4_le : s ^ 4 ≤ s ^ 2 := by
            calc s ^ 4 = s ^ 2 * s ^ 2 := by ring
              _ ≤ s ^ 2 * 1 := mul_le_mul_of_nonneg_left hs2_le (sq_nonneg s)
              _ = s ^ 2 := mul_one _
          have h2s2_lt : 2 * s ^ 2 < δ ^ 2 := by
            have hδ2_le : δ ^ 2 ≤ 1 / 4 := by nlinarith
            have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
            dsimp [s]
            nlinarith
          linarith
        have hu_lt : u w < η := by
          have hw_cl : w ∈ closure halfUnitDisc := frontier_subset_closure hw
          rcases le_total 0 w.im with him | him
          · have hdist : dist w I < δ := by
              rw [← sq_lt_sq₀ dist_nonneg hδ_pos.le, dist_eq_norm, ← Complex.normSq_eq_norm_sq]
              simp only [Complex.normSq_apply, Complex.sub_re, Complex.I_re, sub_zero,
                Complex.sub_im, Complex.I_im, ← sq]
              have : (w.im - 1) ^ 2 = (1 - |w.im|) ^ 2 := by rw [abs_of_nonneg him]; ring
              linarith
            have hmem := hball_I hw_cl
              (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _)))
            rw [Real.dist_eq] at hmem
            linarith [hu_I, le_abs_self (u w - u I)]
          · have hdist : dist w (-I) < δ := by
              rw [← sq_lt_sq₀ dist_nonneg hδ_pos.le, dist_eq_norm, ← Complex.normSq_eq_norm_sq]
              simp only [sub_neg_eq_add, Complex.normSq_apply, Complex.add_re, Complex.add_im,
                Complex.I_re, Complex.I_im, add_zero, ← sq]
              have : (w.im + 1) ^ 2 = (1 - |w.im|) ^ 2 := by rw [abs_of_nonpos him]; ring
              linarith
            have hmem := hball_negI hw_cl
              (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _)))
            rw [Real.dist_eq] at hmem
            linarith [hu_negI, le_abs_self (u w - u (-I))]
        have hnonneg : 0 ≤ (n : ℝ) * Real.log 3 * oddCutoff s w :=
          mul_nonneg (mul_nonneg n.cast_nonneg (Real.log_nonneg (by norm_num)))
            (oddCutoff_nonneg_of_re_nonneg s hs_pos hw_re)
        linarith
      · rw [oddCutoff_of_re_ge s hs_pos hws.le, mul_one]
        linarith [hu_bd w (frontier_subset_closure hw)]
  have hcmp := hu_sub.le_of_le_frontier isOpen_halfUnitDisc isBounded_halfUnitDisc hu_cont
    hH_harm hH_cont hH_fr ζ (subset_closure hζ_mem)
  have hH_ζ : H ζ = η + (n * Real.log 3) * planarPoissonIntegral (oddCutoff s) 0 1 ζ := by
    simp [H, poissonExt, hζ_mem.1]
  have hp_bd := planarPoissonIntegral_oddCutoff_le s hζ_norm
  have hlog3_nn : 0 ≤ (n : ℝ) * Real.log 3 :=
    mul_nonneg n.cast_nonneg (Real.log_nonneg (by norm_num))
  have hmul : (n : ℝ) * Real.log 3 * planarPoissonIntegral (oddCutoff s) 0 1 ζ ≤
      (n : ℝ) * Real.log 3 * (32 * ‖ζ‖) := mul_le_mul_of_nonneg_left hp_bd hlog3_nn
  linarith

/-- Exterior sector Bernstein barrier on $K^c \cap \overline{D(0, R \cdot 2^{-(1-\alpha)})}$:
for $1 - \alpha < \alpha$, any polynomial $Q$ of degree $\le n$ with $\|Q\|_K \le C$ satisfies
$\|Q(z)\| \le C \exp(32 \log 3 \cdot R^{-1/(1-\alpha)} \cdot n \|z\|^{1/(1-\alpha)})$ there. -/
theorem norm_eval_le_exp_compl_doubleSector {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hα_gt : 1 - α < α) (hR : 0 < R) {n : ℕ} {Q : ℂ[X]} (hdeg : Q.natDegree ≤ n) {C : ℝ}
    (hC : 0 < C) (hK : ∀ z ∈ doubleSectorSet α R, ‖Q.eval z‖ ≤ C) :
    ∀ z ∈ (doubleSectorSet α R)ᶜ ∩ closedBall (0 : ℂ) (R * (1 / 2 : ℝ) ^ (1 - α)),
      ‖Q.eval z‖ ≤ C * Real.exp ((32 * Real.log 3 * R ^ (-(1 / (1 - α)))) *
        n * ‖z‖ ^ (1 / (1 - α))) := by
  set β : ℝ := 1 - α
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have h_pos_im : ∀ (P : ℂ[X]), P.natDegree ≤ n →
      (∀ w ∈ doubleSectorSet α R, ‖P.eval w‖ ≤ C) →
      ∀ z ∈ (doubleSectorSet α R)ᶜ ∩ closedBall (0 : ℂ) (R * (1 / 2 : ℝ) ^ β),
        0 < z.im → ‖P.eval z‖ ≤ C * Real.exp ((32 * Real.log 3 * R ^ (-(1 / β))) *
          n * ‖z‖ ^ (1 / β)) := by
    intro P hPdeg hPK z ⟨hz_notK, hz_ball⟩ hzim
    rw [mem_closedBall_zero_iff] at hz_ball
    have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hzim
    have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hhalf_lt : (1 / 2 : ℝ) ^ β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ_pos
    have hz_lt_R : ‖z‖ < R := by nlinarith
    have him_gt : |z.re| * Real.tan (α * Real.pi / 2) < |z.im| := by
      by_contra! hle
      exact hz_notK ((mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R z).mpr ⟨hz_lt_R.le, hle⟩)
    have htan_pos : 0 < Real.tan (α * Real.pi / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two
      (by positivity) (by nlinarith [Real.pi_pos])
    have harg_mem : α * Real.pi / 2 < z.arg ∧ z.arg < Real.pi - α * Real.pi / 2 := by
      have hz_arg_pos : 0 < z.arg := by
        have := Complex.arg_nonneg_iff.mpr hzim.le
        rcases eq_or_lt_of_le this with h0 | hgt
        · exfalso
          have h0' := Complex.arg_eq_zero_iff.mp h0.symm
          linarith
        · exact hgt
      have hz_arg_lt_pi : z.arg < Real.pi := by
        by_contra! hge
        have hpi := le_antisymm (Complex.arg_le_pi z) hge
        have him0 := (Complex.arg_eq_pi_iff.mp hpi).2
        linarith
      have hsin_pos : 0 < Real.sin z.arg := Real.sin_pos_of_pos_of_lt_pi hz_arg_pos hz_arg_lt_pi
      have hre_eq : z.re = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
      have him_eq : z.im = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
      rw [hre_eq, him_eq, abs_mul, abs_of_pos hz_norm_pos, abs_mul, abs_of_pos hz_norm_pos,
        abs_of_pos hsin_pos] at him_gt
      have hcos_lt : |Real.cos z.arg| * Real.tan (α * Real.pi / 2) < Real.sin z.arg := by
        nlinarith
      have hα_ioo : α * Real.pi / 2 ∈ Ioo 0 (Real.pi / 2) :=
        ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      constructor
      · by_contra! hle
        rcases le_or_gt (Real.cos z.arg) 0 with hcos_le | hcos_gt
        · linarith [Real.cos_pos_of_mem_Ioo
            ⟨by linarith [hz_arg_pos, Real.pi_pos], hle.trans_lt hα_ioo.2⟩]
        · have hmono : Real.tan z.arg ≤ Real.tan (α * Real.pi / 2) :=
            Real.strictMonoOn_tan.monotoneOn ⟨by linarith [hz_arg_pos, Real.pi_pos],
              hle.trans_lt hα_ioo.2⟩ ⟨by linarith [hα_ioo.1, Real.pi_pos], hα_ioo.2⟩ hle
          rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_gt] at hmono
          rw [abs_of_pos hcos_gt] at hcos_lt
          nlinarith
      · by_contra! hge
        have hsub_le : Real.pi - z.arg ≤ α * Real.pi / 2 := by linarith
        have hsub_pos : 0 < Real.pi - z.arg := sub_pos.mpr hz_arg_lt_pi
        have hmono : Real.tan (Real.pi - z.arg) ≤ Real.tan (α * Real.pi / 2) :=
          Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], hsub_le.trans_lt hα_ioo.2⟩
            ⟨by linarith [hα_ioo.1, Real.pi_pos], hα_ioo.2⟩ hsub_le
        have hcos_neg : Real.cos z.arg < 0 := by
          have := Real.cos_pos_of_mem_Ioo
            ⟨by linarith [hsub_pos, Real.pi_pos], hsub_le.trans_lt hα_ioo.2⟩
          rw [Real.cos_pi_sub] at this
          linarith
        rw [Real.tan_eq_sin_div_cos, Real.sin_pi_sub, Real.cos_pi_sub,
          div_le_iff₀ (neg_pos.mpr hcos_neg)] at hmono
        rw [abs_of_neg hcos_neg] at hcos_lt
        nlinarith
    set θ : ℝ := z.arg - Real.pi / 2
    have hθ_mem : -β * Real.pi / 2 < θ ∧ θ < β * Real.pi / 2 := by
      dsimp [θ, β]; constructor <;> linarith
    set φ : ℝ := θ / β
    have hφ_mem : -(Real.pi / 2) < φ ∧ φ < Real.pi / 2 := by
      dsimp [φ]
      constructor
      · rw [lt_div_iff₀ hβ_pos]; linarith
      · rw [div_lt_iff₀ hβ_pos]; linarith
    set ρ : ℝ := (‖z‖ / R) ^ (1 / β)
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (div_pos hz_norm_pos hR) _
    have hρ_le_half : ρ ≤ 1 / 2 := by
      dsimp [ρ]
      have hdiv : ‖z‖ / R ≤ (1 / 2 : ℝ) ^ β := (div_le_iff₀ hR).mpr (by linarith)
      calc (‖z‖ / R) ^ (1 / β) ≤ ((1 / 2 : ℝ) ^ β) ^ (1 / β) :=
            Real.rpow_le_rpow (div_nonneg hz_norm_pos.le hR.le) hdiv (by positivity)
        _ = 1 / 2 := by
            rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hβ_pos.ne', Real.rpow_one]
    let ζ : ℂ := (ρ : ℂ) * Complex.exp ((φ : ℂ) * I)
    have hζ_norm : ‖ζ‖ = ρ := by
      simp [ζ, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, Complex.norm_exp_ofReal_mul_I]
    have hζ_mem : ζ ∈ halfUnitDisc := by
      refine ⟨by rw [hζ_norm]; linarith, ?_⟩
      simp only [ζ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      exact mul_pos hρ_pos (Real.cos_pos_of_mem_Ioo hφ_mem)
    have hζ_arg : ζ.arg = φ := by
      dsimp [ζ]
      rw [Complex.arg_real_mul _ hρ_pos, Complex.arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr]
      rw [Set.mem_Ioc]
      constructor <;> linarith [Real.pi_pos]
    have hψζ : (R : ℂ) * I * ζ ^ (β : ℂ) = z := by
      have hζ_pow : ζ ^ (β : ℂ) = ((ρ ^ β : ℝ) : ℂ) * Complex.exp (((φ * β : ℝ) : ℂ) * I) := by
        rw [Complex.cpow_ofReal, hζ_norm, hζ_arg, Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin]
      have hρβ : ρ ^ β = ‖z‖ / R := by
        dsimp [ρ]
        rw [← Real.rpow_mul (div_nonneg hz_norm_pos.le hR.le), one_div_mul_cancel hβ_pos.ne',
          Real.rpow_one]
      have hφβ : φ * β = θ := div_mul_cancel₀ θ hβ_pos.ne'
      rw [hζ_pow, hρβ, hφβ]
      have hI : I = Complex.exp ((Real.pi / 2 : ℂ) * I) := by
        rw [Complex.exp_mul_I]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      calc (R : ℂ) * I * (((‖z‖ / R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I))
          = ((R * (‖z‖ / R) : ℝ) : ℂ) * (Complex.exp ((Real.pi / 2 : ℂ) * I) *
              Complex.exp ((θ : ℂ) * I)) := by
            nth_rw 1 [hI]; push_cast; ring
        _ = (‖z‖ : ℂ) * Complex.exp (((Real.pi / 2 + θ : ℝ) : ℂ) * I) := by
            rw [mul_div_cancel₀ _ hR.ne', ← Complex.exp_add]
            congr 2; push_cast; ring
        _ = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * I) := by
            congr 3; dsimp [θ]; ring
        _ = z := Complex.norm_mul_exp_arg_mul_I z
    have hbd := norm_eval_le_exp_top_halfUnitDisc hα₀ hα₁ hα_gt hR hPdeg hC hPK ζ hζ_mem
      (by rwa [hζ_norm])
    rw [hψζ, hζ_norm] at hbd
    have hρ_eq : ρ = R ^ (-(1 / β)) * ‖z‖ ^ (1 / β) := by
      dsimp [ρ]
      rw [Real.div_rpow (norm_nonneg z) hR.le, div_eq_mul_inv, Real.rpow_neg hR.le, mul_comm]
    rw [hρ_eq] at hbd
    calc ‖P.eval z‖ ≤ C * Real.exp ((32 * Real.log 3) * n * (R ^ (-(1 / β)) * ‖z‖ ^ (1 / β))) := hbd
      _ = C * Real.exp ((32 * Real.log 3 * R ^ (-(1 / β))) * n * ‖z‖ ^ (1 / β)) := by ring_nf
  intro z hz
  rcases lt_trichotomy 0 z.im with hpos | hzero | hneg
  · exact h_pos_im Q hdeg hK z hz hpos
  · exfalso
    have hz_ball : ‖z‖ ≤ R * (1 / 2 : ℝ) ^ β := mem_closedBall_zero_iff.mp hz.2
    have hhalf_lt : (1 / 2 : ℝ) ^ β ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) hβ_pos.le
    have hz_le_R : ‖z‖ ≤ R := by nlinarith
    have hmem_K : z ∈ doubleSectorSet α R := by
      rw [mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R]
      refine ⟨hz_le_R, ?_⟩
      rw [← hzero, abs_zero]
      exact mul_nonneg (abs_nonneg _)
        (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity)
          (by nlinarith [Real.pi_pos])).le
    exact hz.1 hmem_K
  · let Qneg : ℂ[X] := Q.comp (-Polynomial.X)
    have hQneg_deg : Qneg.natDegree ≤ n :=
      (Polynomial.natDegree_comp_le.trans (by simp)).trans hdeg
    have hQneg_K : ∀ w ∈ doubleSectorSet α R, ‖Qneg.eval w‖ ≤ C := fun w hw ↦ by
      simpa [Qneg, Polynomial.eval_comp] using hK (-w) ((neg_mem_doubleSectorSet_iff α R w).mpr hw)
    have hneg_z : -z ∈ (doubleSectorSet α R)ᶜ ∩ closedBall (0 : ℂ) (R * (1 / 2 : ℝ) ^ β) :=
      ⟨fun h ↦ hz.1 ((neg_mem_doubleSectorSet_iff α R z).mp h),
        by simpa [mem_closedBall_zero_iff] using hz.2⟩
    have hbd := h_pos_im Qneg hQneg_deg hQneg_K (-z) hneg_z (by simp [hneg])
    simpa [Qneg, Polynomial.eval_comp] using hbd

/-! ### 4. Two-Constants Propagation to the Right-Sector Arc Box -/

/-- The right half $\{z \in \mathrm{int}(K) \mid \mathrm{Re}\,z > 0\}$ of the double-sector
interior. -/
def doubleSectorRightInterior (α R : ℝ) : Set ℂ :=
  {z ∈ interior (doubleSectorSet α R) | 0 < z.re}

/-- Definitional formula for `doubleSectorRightInterior`. -/
theorem doubleSectorRightInterior_def (α R : ℝ) :
    doubleSectorRightInterior α R = {z ∈ interior (doubleSectorSet α R) | 0 < z.re} := by rfl

@[simp, grind =]
theorem mem_doubleSectorRightInterior_iff {α R : ℝ} {z : ℂ} :
    z ∈ doubleSectorRightInterior α R ↔ z ∈ interior (doubleSectorSet α R) ∧ 0 < z.re := by rfl

private lemma isOpen_doubleSectorRightInterior (α R : ℝ) :
    IsOpen (doubleSectorRightInterior α R) :=
  isOpen_interior.inter (isOpen_lt continuous_const Complex.continuous_re)

private lemma convex_doubleSectorRightInterior {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hR : 0 < R) : Convex ℝ (doubleSectorRightInterior α R) := by
  intro x hx y hy a b ha hb hab
  rw [mem_doubleSectorRightInterior_iff, interior_doubleSectorSet_eq hα₀ hα₁ hR] at hx hy ⊢
  rcases hx with ⟨⟨hx_norm, hx_im⟩, hx_re⟩
  rcases hy with ⟨⟨hy_norm, hy_im⟩, hy_re⟩
  rw [abs_of_pos hx_re] at hx_im
  rw [abs_of_pos hy_re] at hy_im
  have hre : 0 < (a • x + b • y).re := by
    simp only [Complex.add_re, Complex.real_smul, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  refine ⟨⟨?_, ?_⟩, hre⟩
  · calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * R + b * R := by
        rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
      _ = (a + b) * R := by ring
      _ = R := by rw [hab, one_mul]
  · rw [abs_of_pos hre]
    simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.mul_re, zero_mul, add_zero, sub_zero]
    calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * (x.re * Real.tan (α * Real.pi / 2)) + b * (y.re * Real.tan (α * Real.pi / 2)) := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb' : b = 1 := by linarith
          subst hb'; simpa using hy_im
        · rcases eq_or_lt_of_le hb with rfl | hb'
          · have ha'' : a = 1 := by linarith
            subst ha''; simpa using hx_im
          · exact add_lt_add (mul_lt_mul_of_pos_left hx_im ha')
              (mul_lt_mul_of_pos_left hy_im hb')
      _ = (a * x.re + b * y.re) * Real.tan (α * Real.pi / 2) := by ring

/-- Compact right-sector arc box $\{-w + r_0 e^{i\phi} \mid w \in [0, w_0],\, |\phi| \le
\widetilde{\alpha}\pi/2\}$. -/
noncomputable def doubleSectorArcBox (r₀ w₀ tildeα : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ ↦ -(p.1 : ℂ) + (r₀ : ℂ) * Complex.exp ((p.2 : ℂ) * I)) ''
    (Icc (0 : ℝ) w₀ ×ˢ Icc (-tildeα * Real.pi / 2) (tildeα * Real.pi / 2))

/-- Definitional formula for `doubleSectorArcBox`. -/
theorem doubleSectorArcBox_def (r₀ w₀ tildeα : ℝ) :
    doubleSectorArcBox r₀ w₀ tildeα =
      (fun p : ℝ × ℝ ↦ -(p.1 : ℂ) + (r₀ : ℂ) * Complex.exp ((p.2 : ℂ) * I)) ''
        (Icc (0 : ℝ) w₀ ×ˢ Icc (-tildeα * Real.pi / 2) (tildeα * Real.pi / 2)) := by rfl

@[simp, grind =]
theorem mem_doubleSectorArcBox_iff {r₀ w₀ tildeα : ℝ} {z : ℂ} :
    z ∈ doubleSectorArcBox r₀ w₀ tildeα ↔
      ∃ w ∈ Icc (0 : ℝ) w₀, ∃ φ ∈ Icc (-tildeα * Real.pi / 2) (tildeα * Real.pi / 2),
        -(w : ℂ) + (r₀ : ℂ) * Complex.exp ((φ : ℂ) * I) = z := by
  simp only [doubleSectorArcBox, mem_image, mem_prod, Prod.exists]
  exact ⟨fun ⟨w, φ, ⟨hw, hφ⟩, hz⟩ ↦ ⟨w, hw, φ, hφ, hz⟩,
    fun ⟨w, hw, φ, hφ, hz⟩ ↦ ⟨w, φ, ⟨hw, hφ⟩, hz⟩⟩

private lemma isCompact_doubleSectorArcBox (r₀ w₀ tildeα : ℝ) :
    IsCompact (doubleSectorArcBox r₀ w₀ tildeα) :=
  (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

private lemma annulus_two_constants_step {u : ℂ → ℝ} (hu_sub : SubharmonicOn u univ)
    {a : ℂ} {r₁ M : ℝ} (hr₁ : 0 < r₁) (hM : 0 ≤ M)
    (h_inner : ∀ z ∈ closedBall a (r₁ / 2), u z ≤ -M)
    (h_outer : ∀ z ∈ closedBall a (2 * r₁), u z ≤ 0) :
    ∀ z ∈ closedBall a r₁, u z ≤ -(M / 2) := by
  let U : Set ℂ := ball a (2 * r₁) \ closedBall a (r₁ / 2)
  have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
  have hU_bdd : Bornology.IsBounded U := isBounded_ball.subset sdiff_subset
  have hU_cl_sub : closure U ⊆ closedBall a (2 * r₁) \ ball a (r₁ / 2) :=
    closure_minimal (fun z hz ↦ ⟨ball_subset_closedBall hz.1,
      fun hball ↦ hz.2 (ball_subset_closedBall hball)⟩) (isClosed_closedBall.sdiff isOpen_ball)
  have hU_fr : ∀ z ∈ frontier U, dist z a = r₁ / 2 ∨ dist z a = 2 * r₁ := by
    intro z hz
    rw [hU_open.frontier_eq, Set.mem_sdiff] at hz
    have hcl := hU_cl_sub hz.1
    rw [Set.mem_sdiff, mem_closedBall, mem_ball, not_lt] at hcl
    have hnot := hz.2
    simp only [U, Set.mem_sdiff, mem_ball, mem_closedBall, not_and, not_not] at hnot
    rcases eq_or_lt_of_le hcl.1 with h2 | hlt2
    · exact Or.inr h2
    · exact Or.inl (le_antisymm (hnot hlt2) hcl.2)
  let h : ℂ → ℝ := fun z ↦ -M * (Real.log (2 * r₁) - Real.log ‖z - a‖) / Real.log 4
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hcl_ne : ∀ z ∈ closure U, z ≠ a := fun z hz hza ↦ by
    have := (hU_cl_sub hz).2
    rw [mem_ball, hza, dist_self] at this
    exact this (by linarith)
  have hh_harm : HarmonicOnNhd h U := by
    have hlog : HarmonicOnNhd (fun z ↦ Real.log ‖z - a‖) ({a}ᶜ : Set ℂ) :=
      harmonicOnNhd_log_norm_sub_of_finrank_eq_two Complex.finrank_real_complex a
    have heq : ∀ z : ℂ, h z = (-M * Real.log (2 * r₁) / Real.log 4) +
        (M / Real.log 4) • Real.log ‖z - a‖ := fun z ↦ by
      simp only [h, smul_eq_mul]; ring
    intro z hz
    have hza : z ≠ a := hcl_ne z (subset_closure hz)
    refine (harmonicAt_congr_nhds (Filter.Eventually.of_forall heq)).2 ?_
    exact (harmonicAt_const _).add (hlog z hza).const_smul
  have hh_cont : ContinuousOn h (closure U) := by
    refine ContinuousOn.div_const (ContinuousOn.mul continuousOn_const
      (continuousOn_const.sub ?_)) _
    refine Real.continuousOn_log.comp (continuous_id.sub continuous_const).norm.continuousOn ?_
    intro z hz
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hcl_ne z hz))
  have hh_fr : ∀ z ∈ frontier U, u z ≤ h z := by
    intro z hz
    rcases hU_fr z hz with h_in | h_out
    · have hnorm : ‖z - a‖ = r₁ / 2 := by rwa [← dist_eq_norm]
      have hlog_eq : Real.log (2 * r₁) - Real.log (r₁ / 2) = Real.log 4 := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp; ring
      have hz_mem : z ∈ closedBall a (r₁ / 2) := mem_closedBall.mpr h_in.le
      calc u z ≤ -M := h_inner z hz_mem
        _ = h z := by dsimp [h]; rw [hnorm, hlog_eq, mul_div_cancel_right₀ _ hlog4_pos.ne']
    · have hnorm : ‖z - a‖ = 2 * r₁ := by rwa [← dist_eq_norm]
      have hz_mem : z ∈ closedBall a (2 * r₁) := mem_closedBall.mpr h_out.le
      calc u z ≤ 0 := h_outer z hz_mem
        _ = h z := by dsimp [h]; rw [hnorm, sub_self, mul_zero, zero_div]
  have hcmp := (hu_sub.mono (subset_univ U)).le_of_le_frontier hU_open hU_bdd
    (hu_sub.continuousOn.mono (subset_univ _)) hh_harm hh_cont hh_fr
  intro z hz
  rw [mem_closedBall] at hz
  rcases le_or_gt (dist z a) (r₁ / 2) with hin | hout
  · exact (h_inner z (mem_closedBall.mpr hin)).trans (by linarith)
  · have hzU : z ∈ U := ⟨mem_ball.mpr (by linarith), fun hmem ↦ by
      rw [mem_closedBall] at hmem; linarith⟩
    have hle := hcmp z (subset_closure hzU)
    have hnorm_le : ‖z - a‖ ≤ r₁ := by rwa [← dist_eq_norm]
    have hnorm_pos : 0 < ‖z - a‖ := by rw [← dist_eq_norm]; linarith
    have hlog_le : Real.log ‖z - a‖ ≤ Real.log r₁ := Real.log_le_log hnorm_pos hnorm_le
    have hlog_ge : Real.log 2 ≤ Real.log (2 * r₁) - Real.log ‖z - a‖ := by
      calc Real.log 2 = Real.log (2 * r₁) - Real.log r₁ := by
            rw [← Real.log_div (by positivity) hr₁.ne']; congr 1; field_simp
        _ ≤ Real.log (2 * r₁) - Real.log ‖z - a‖ := by linarith
    have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hratio : 1 / 2 ≤ (Real.log (2 * r₁) - Real.log ‖z - a‖) / Real.log 4 := by
      rw [le_div_iff₀ hlog4_pos, hlog4_eq]
      linarith
    have hmul : h z ≤ -(M / 2) := by
      dsimp [h]
      rw [neg_mul, neg_div, neg_le_neg_iff]
      calc M / 2 = M * (1 / 2) := by ring
        _ ≤ M * ((Real.log (2 * r₁) - Real.log ‖z - a‖) / Real.log 4) :=
            mul_le_mul_of_nonneg_left hratio hM
        _ = M * (Real.log (2 * r₁) - Real.log ‖z - a‖) / Real.log 4 := by ring
    exact hle.trans hmul

/-- Two-constants propagation along convex `doubleSectorRightInterior`: given an open nonempty
subset of `V ∩ doubleSectorRightInterior α R`, exponential decay $C e^{-cn}$ on `closure V`
propagates with a fixed constant $c_1 > 0$ to a compact right-sector arc box `doubleSectorArcBox
r₀ w₀ tildeα` inside `interior (doubleSectorSet α R)` with $0 < w_0 \le r_0 / 4$. -/
theorem exists_doubleSector_arcBox_poly_decay {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hR : 0 < R) {V : Set ℂ} (hV_open : IsOpen V)
    (hV_pos : (V ∩ doubleSectorRightInterior α R).Nonempty) {c tildeα : ℝ} (hc : 0 < c)
    (htildeα₀ : 0 < tildeα) (htildeα_lt : tildeα < α) :
    ∃ r₀ w₀ c₁ : ℝ, 0 < r₀ ∧ r₀ ≤ R / 4 ∧ 0 < w₀ ∧ w₀ ≤ r₀ / 4 ∧ 0 < c₁ ∧
      doubleSectorArcBox r₀ w₀ tildeα ⊆ doubleSectorRightInterior α R ∧
      ∀ (n : ℕ) (Q : ℂ[X]), 1 ≤ n → Q.natDegree ≤ n → ∀ C : ℝ, 0 < C →
        (∀ z ∈ doubleSectorSet α R, ‖Q.eval z‖ ≤ C) →
        (∀ z ∈ closure V, ‖Q.eval z‖ ≤ C * Real.exp (-c * n)) →
        ∀ z ∈ doubleSectorArcBox r₀ w₀ tildeα, ‖Q.eval z‖ ≤ C * Real.exp (-c₁ * n) := by
  set r₀ : ℝ := R / 4
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hphi_lt : tildeα * Real.pi / 2 < α * Real.pi / 2 := by
    nlinarith [Real.pi_pos]
  have hphi_ioo : tildeα * Real.pi / 2 ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have hα_ioo : α * Real.pi / 2 ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have hcos_pos : 0 < Real.cos (tildeα * Real.pi / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hphi_ioo.1, Real.pi_pos], hphi_ioo.2⟩
  have htan_pos : 0 < Real.tan (tildeα * Real.pi / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two
    hphi_ioo.1 hphi_ioo.2
  have htan_lt : Real.tan (tildeα * Real.pi / 2) < Real.tan (α * Real.pi / 2) :=
    Real.strictMonoOn_tan ⟨by linarith [hphi_ioo.1, Real.pi_pos], hphi_ioo.2⟩
      ⟨by linarith [hα_ioo.1, Real.pi_pos], hα_ioo.2⟩ hphi_lt
  set c_re : ℝ := r₀ * Real.cos (tildeα * Real.pi / 2)
  have hc_re : 0 < c_re := mul_pos hr₀_pos hcos_pos
  set tan_diff : ℝ := Real.tan (α * Real.pi / 2) - Real.tan (tildeα * Real.pi / 2)
  have htan_diff : 0 < tan_diff := sub_pos.mpr htan_lt
  set w₀ : ℝ := min (r₀ / 4) (min (c_re / 2) ((c_re * tan_diff) /
    (4 * Real.tan (tildeα * Real.pi / 2))))
  have hw₀_pos : 0 < w₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hw₀_le_r₀ : w₀ ≤ r₀ / 4 := min_le_left _ _
  have hw₀_le_cre : w₀ ≤ c_re / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hw₀_le_tan : w₀ ≤ (c_re * tan_diff) / (4 * Real.tan (tildeα * Real.pi / 2)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have harc_sub : doubleSectorArcBox r₀ w₀ tildeα ⊆ doubleSectorRightInterior α R := by
    intro z hz
    rw [mem_doubleSectorArcBox_iff] at hz
    rcases hz with ⟨w, hw, φ, hφ, rfl⟩
    rw [mem_doubleSectorRightInterior_iff, interior_doubleSectorSet_eq hα₀ hα₁ hR]
    have hφ_abs : |φ| ≤ tildeα * Real.pi / 2 := abs_le.mpr ⟨by linarith [hφ.1], hφ.2⟩
    have hcos_ge : Real.cos (tildeα * Real.pi / 2) ≤ Real.cos φ := by
      rw [← Real.cos_abs φ]
      refine Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg φ, by linarith [hφ_abs, hphi_ioo.2, Real.pi_pos]⟩
        ⟨hphi_ioo.1.le, by linarith [hphi_ioo.2, Real.pi_pos]⟩ hφ_abs
    have hre_val : (-(w : ℂ) + (r₀ : ℂ) * Complex.exp ((φ : ℂ) * I)).re = r₀ * Real.cos φ - w := by
      simp [Complex.exp_ofReal_mul_I_re]; ring
    have him_val : (-(w : ℂ) + (r₀ : ℂ) * Complex.exp ((φ : ℂ) * I)).im = r₀ * Real.sin φ := by
      simp [Complex.exp_ofReal_mul_I_im]
    have hre_ge : c_re / 2 ≤ (-(w : ℂ) + (r₀ : ℂ) * Complex.exp ((φ : ℂ) * I)).re := by
      rw [hre_val]
      have : c_re ≤ r₀ * Real.cos φ := mul_le_mul_of_nonneg_left hcos_ge hr₀_pos.le
      linarith [hw.2]
    have hre_pos : 0 < (-(w : ℂ) + (r₀ : ℂ) * Complex.exp ((φ : ℂ) * I)).re := by linarith
    have hnorm_lt : ‖-(w : ℂ) + (r₀ : ℂ) * Complex.exp ((φ : ℂ) * I)‖ < R := by
      calc ‖-(w : ℂ) + (r₀ : ℂ) * Complex.exp ((φ : ℂ) * I)‖
          ≤ ‖-(w : ℂ)‖ + ‖(r₀ : ℂ) * Complex.exp ((φ : ℂ) * I)‖ := norm_add_le _ _
        _ = w + r₀ := by
          rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hw.1, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le, Complex.norm_exp_ofReal_mul_I,
            mul_one]
        _ ≤ r₀ / 4 + r₀ := by linarith [hw.2]
        _ < R := by dsimp [r₀]; linarith
    have hsin_le : |Real.sin φ| ≤ Real.cos φ * Real.tan (tildeα * Real.pi / 2) := by
      have hsin_abs : |Real.sin φ| = Real.sin |φ| := by
        rcases le_total 0 φ with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
            (by nlinarith [hφ.2, hphi_ioo.2, Real.pi_pos]))]
        · have hsin_neg_nn : 0 ≤ Real.sin (-φ) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
              (by nlinarith [hφ.1, hphi_ioo.2, Real.pi_pos])
          rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos (by linarith [Real.sin_neg φ])]
      have htan_le : Real.tan |φ| ≤ Real.tan (tildeα * Real.pi / 2) :=
        Real.strictMonoOn_tan.monotoneOn ⟨by nlinarith [abs_nonneg φ, Real.pi_pos],
          hφ_abs.trans_lt hphi_ioo.2⟩ ⟨by nlinarith [Real.pi_pos], hphi_ioo.2⟩ hφ_abs
      have hcos_φ_pos : 0 < Real.cos φ := lt_of_lt_of_le hcos_pos hcos_ge
      rw [← Real.cos_abs φ] at hcos_φ_pos ⊢
      rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_φ_pos] at htan_le
      rw [hsin_abs]
      nlinarith
    have him_lt : |(-(w : ℂ) + (r₀ : ℂ) * Complex.exp ((φ : ℂ) * I)).im| <
        |(-(w : ℂ) + (r₀ : ℂ) * Complex.exp ((φ : ℂ) * I)).re| *
          Real.tan (α * Real.pi / 2) := by
      rw [abs_of_pos hre_pos, him_val, abs_mul, abs_of_pos hr₀_pos]
      have h1 : r₀ * |Real.sin φ| ≤
          ((-(w : ℂ) + (r₀ : ℂ) * Complex.exp ((φ : ℂ) * I)).re + w) *
            Real.tan (tildeα * Real.pi / 2) := by
        rw [hre_val, sub_add_cancel, mul_assoc]
        exact mul_le_mul_of_nonneg_left hsin_le hr₀_pos.le
      have h2 : w * Real.tan (tildeα * Real.pi / 2) ≤ (c_re * tan_diff) / 4 := by
        calc w * Real.tan (tildeα * Real.pi / 2)
            ≤ ((c_re * tan_diff) / (4 * Real.tan (tildeα * Real.pi / 2))) *
                Real.tan (tildeα * Real.pi / 2) :=
              mul_le_mul_of_nonneg_right (hw.2.trans hw₀_le_tan) htan_pos.le
          _ = (c_re * tan_diff) / 4 := by field_simp [htan_pos.ne']
      have h3 : (c_re * tan_diff) / 4 <
          (-(w : ℂ) + (r₀ : ℂ) * Complex.exp ((φ : ℂ) * I)).re * tan_diff := by
        calc (c_re * tan_diff) / 4 = (c_re / 4) * tan_diff := by ring
          _ < (-(w : ℂ) + (r₀ : ℂ) * Complex.exp ((φ : ℂ) * I)).re * tan_diff :=
              mul_lt_mul_of_pos_right
                (lt_of_lt_of_le (show c_re / 4 < c_re / 2 by linarith) hre_ge) htan_diff
      have hsplit : (-(w : ℂ) + (r₀ : ℂ) * Complex.exp ((φ : ℂ) * I)).re *
            Real.tan (α * Real.pi / 2) =
          (-(w : ℂ) + (r₀ : ℂ) * Complex.exp ((φ : ℂ) * I)).re *
            Real.tan (tildeα * Real.pi / 2) +
          (-(w : ℂ) + (r₀ : ℂ) * Complex.exp ((φ : ℂ) * I)).re * tan_diff := by
        dsimp [tan_diff]; ring
      linarith
    exact ⟨⟨hnorm_lt, him_lt⟩, hre_pos⟩
  obtain ⟨z₀, hz₀_V, hz₀_L⟩ := hV_pos
  have hVL_open : IsOpen (V ∩ doubleSectorRightInterior α R) :=
    hV_open.inter (isOpen_doubleSectorRightInterior α R)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_ball⟩ := Metric.isOpen_iff.mp hVL_open z₀ ⟨hz₀_V, hz₀_L⟩
  let K_seg : Set ℂ := (fun p : ℝ × ℂ ↦ (1 - p.1) • z₀ + p.1 • p.2) ''
    (Icc (0 : ℝ) 1 ×ˢ doubleSectorArcBox r₀ w₀ tildeα)
  have hK_seg_compact : IsCompact K_seg :=
    (isCompact_Icc.prod (isCompact_doubleSectorArcBox r₀ w₀ tildeα)).image (by fun_prop)
  have hK_seg_sub : K_seg ⊆ doubleSectorRightInterior α R := by
    rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    exact convex_doubleSectorRightInterior hα₀ hα₁ hR hz₀_L (harc_sub hy) (sub_nonneg.mpr ht.2)
      ht.1 (sub_add_cancel 1 t)
  have hcover : ∀ a ∈ K_seg, ∃ δ > 0, ball a (4 * δ) ⊆ doubleSectorRightInterior α R := by
    intro a ha
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_doubleSectorRightInterior α R) a
      (hK_seg_sub ha)
    exact ⟨ε / 4, by positivity, by simpa [mul_div_cancel₀] using hball⟩
  choose δ hδ_pos hδ_ball using fun a : K_seg ↦ hcover a.1 a.2
  have hK_sub_cov : K_seg ⊆ ⋃ a : K_seg, ball a.1 (δ a) := fun a ha ↦
    mem_iUnion.mpr ⟨⟨a, ha⟩, mem_ball_self (hδ_pos ⟨a, ha⟩)⟩
  obtain ⟨s, hs⟩ := hK_seg_compact.elim_finite_subcover (fun a : K_seg ↦ ball a.1 (δ a))
    (fun _ ↦ isOpen_ball) hK_sub_cov
  have harc_ne : (doubleSectorArcBox r₀ w₀ tildeα).Nonempty :=
    ⟨(r₀ : ℂ), mem_doubleSectorArcBox_iff.mpr ⟨0, ⟨le_rfl, hw₀_pos.le⟩, 0,
      ⟨by nlinarith [Real.pi_pos], by positivity⟩, by simp⟩⟩
  have hK_seg_ne : K_seg.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := harc_ne
    exact ⟨z₀, ⟨(0, y₀), ⟨⟨le_rfl, zero_le_one⟩, hy₀⟩, by simp⟩⟩
  have hs_ne : s.Nonempty := by
    by_contra! hs_empty
    rw [hs_empty] at hs
    obtain ⟨x, hx⟩ := hK_seg_ne
    have := hs hx
    simp at this
  set r₁ : ℝ := min (ρ₀ / 4) (s.inf' hs_ne δ)
  have hr₁_pos : 0 < r₁ := lt_min (by positivity)
    ((Finset.lt_inf'_iff hs_ne).mpr fun a _ ↦ hδ_pos a)
  have hr₁_ρ₀ : r₁ ≤ ρ₀ / 4 := min_le_left _ _
  have hr₁_ball : ∀ a ∈ K_seg, closedBall a (2 * r₁) ⊆ doubleSectorRightInterior α R := by
    intro a ha
    obtain ⟨b, hb_mem, ha_ball⟩ := mem_iUnion₂.mp (hs ha)
    have hr₁_le_b : r₁ ≤ δ b := (min_le_right _ _).trans (Finset.inf'_le δ hb_mem)
    intro x hx
    rw [mem_closedBall] at hx
    rw [mem_ball] at ha_ball
    exact hδ_ball b (mem_ball.mpr (by linarith [dist_triangle x a b.1]))
  let N : ℕ := Nat.ceil (4 * R / r₁) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_ge : 4 * R / r₁ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  set c₁ : ℝ := c / (2 : ℝ) ^ N
  have hc₁_pos : 0 < c₁ := div_pos hc (by positivity)
  refine ⟨r₀, w₀, c₁, hr₀_pos, le_rfl, hw₀_pos, hw₀_le_r₀, hc₁_pos, harc_sub, ?_⟩
  intro n Q _h1n _hdeg C hC hK hV z hz
  let u : ℂ → ℝ := fun w ↦ Real.log (max (‖Q.eval w‖ / C) (Real.exp (-c * n)))
  have hu_sub : SubharmonicOn u univ :=
    subharmonicOn_log_max_norm isOpen_univ Q.differentiable.differentiableOn hC (-c * n)
  have hu_K : ∀ w ∈ doubleSectorSet α R, u w ≤ 0 := fun w hw ↦ by
    have hdiv : ‖Q.eval w‖ / C ≤ 1 := (div_le_one hC).mpr (hK w hw)
    have hexp : Real.exp (-c * n) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hmax_pos : 0 < max (‖Q.eval w‖ / C) (Real.exp (-c * n)) :=
      lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
    calc u w ≤ Real.log 1 := Real.log_le_log hmax_pos (max_le hdiv hexp)
      _ = 0 := Real.log_one
  have hu_V : ∀ w ∈ closure V, u w ≤ -c * n := fun w hw ↦ by
    have hdiv : ‖Q.eval w‖ / C ≤ Real.exp (-c * n) := (div_le_iff₀ hC).mpr (by
      linarith [hV w hw])
    dsimp [u]
    rw [max_eq_right hdiv, Real.log_exp]
  let a : ℕ → ℂ := fun k ↦ (1 - (k : ℝ) / N) • z₀ + ((k : ℝ) / N) • z
  have ha_mem : ∀ k ≤ N, a k ∈ K_seg := fun k hk ↦ by
    have hkN : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast hk)⟩
    exact ⟨((k : ℝ) / N, z), ⟨hkN, hz⟩, rfl⟩
  have hdist_step : ∀ k : ℕ, dist (a (k + 1)) (a k) ≤ r₁ / 2 := fun k ↦ by
    have hdiff : a (k + 1) - a k = ((1 / (N : ℝ)) : ℝ) • (z - z₀) := by
      dsimp [a]
      simp only [Nat.cast_add, Nat.cast_one]
      push_cast
      ring
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hzz₀ : ‖z - z₀‖ ≤ 2 * R := by
      have hzR : ‖z‖ < R := by
        have := (mem_doubleSectorRightInterior_iff.mp (harc_sub hz)).1
        rw [interior_doubleSectorSet_eq hα₀ hα₁ hR] at this
        exact this.1
      have hz₀R : ‖z₀‖ < R := by
        rw [mem_doubleSectorRightInterior_iff, interior_doubleSectorSet_eq hα₀ hα₁ hR] at hz₀_L
        exact hz₀_L.1.1
      calc ‖z - z₀‖ ≤ ‖z‖ + ‖z₀‖ := norm_sub_le _ _
        _ ≤ R + R := by linarith
        _ = 2 * R := by ring
    calc (1 / (N : ℝ)) * ‖z - z₀‖ ≤ (1 / (N : ℝ)) * (2 * R) :=
          mul_le_mul_of_nonneg_left hzz₀ (by positivity)
      _ = (2 * R) / (N : ℝ) := by ring
      _ ≤ (2 * R) / (4 * R / r₁) := by
          gcongr
      _ = r₁ / 2 := by field_simp [hR.ne', hr₁_pos.ne']; ring
  have hstep : ∀ k ≤ N, ∀ w ∈ closedBall (a k) (r₁ / 2), u w ≤ -(c * n / (2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero =>
      intro _ w hw
      simp only [pow_zero, div_one, Nat.cast_zero, zero_div, sub_zero, one_smul, zero_smul,
        add_zero, a] at hw ⊢
      have hw_V : w ∈ closure V := subset_closure (hρ₀_ball (mem_ball.mpr (by
        have := mem_closedBall.mp hw; linarith))).1
      exact (hu_V w hw_V).trans (by linarith)
    | succ k ih =>
      intro hk w hw
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      have houter : ∀ x ∈ closedBall (a k) (2 * r₁), u x ≤ 0 := fun x hx ↦
        hu_K x (interior_subset (hr₁_ball (a k) (ha_mem k hk_le) hx).1)
      have hmid := annulus_two_constants_step hu_sub hr₁_pos (by positivity)
        (ih hk_le) houter
      have hw_ball : w ∈ closedBall (a k) r₁ := mem_closedBall.mpr (by
        have hw1 := mem_closedBall.mp hw
        linarith [dist_triangle w (a (k + 1)) (a k), hdist_step k])
      calc u w ≤ -(c * n / (2 : ℝ) ^ k / 2) := hmid w hw_ball
        _ = -(c * n / (2 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
  have hN_res := hstep N le_rfl z (by
    have haN : a N = z := by simp [a, hN_pos.ne']
    rw [haN]; exact mem_closedBall_self (by positivity))
  refine norm_le_mul_exp_of_log_max_le (f := fun w ↦ Q.eval w) hC (a := -c * n) ?_
  calc u z ≤ -(c * n / (2 : ℝ) ^ N) := hN_res
    _ = -c₁ * n := by dsimp [c₁]; ring

end Papers.arxiv_2210_09567
