module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Subharmonic solutions for a class of predator-prey models
   with degenerate weights in periodic environments", arXiv:2212.11280 (v1),
   https://arxiv.org/abs/2212.11280. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2212_11280.BifurcationPolynomials
public import Papers.arxiv_2212_11280.HalfStepAngles
public import Papers.arxiv_2212_11280.SingleHumpBifurcation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Diagonal and Antidiagonal Subharmonics for Single-Hump Predator-Prey Systems

Linearized half-step angle bounds `linStepAngle`, intermediate-value existence of diagonal
subharmonic branches for `halfStepAngleAB` and `halfStepAngleBA`, and the main single-hump
subharmonic multiplicity theorems (`\label{th2.1}`, `\label{th2.2}` of `arXiv:2212.11280v1`,
`LG-MH-Z4.tex`). -/

@[expose] public section
namespace Papers.arxiv_2212_11280
open Function Real Set
open Finset (range)

/-! ### 1. Linearized Half-Step Rotation Angles near the Equilibrium -/
private lemma continuousAt_expSlopePsi_zero : ContinuousAt expSlopePsi 0 := by
  rw [Metric.continuousAt_iff]; intro ε hε; refine ⟨min ε 1, by positivity, fun x hx ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hx
  rw [Real.dist_eq, show expSlopePsi 0 = 1 by simp [expSlopePsi_def]]
  rcases eq_or_ne x 0 with rfl | hx0; · simpa [expSlopePsi_def] using hε
  have hb := Real.exp_bound (hx.le.trans (min_le_right ε 1)) (n := 2) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, Nat.succ_eq_add_one,
    Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at hb
  have hdiv : |expSlopePsi x - 1| ≤ |x| := by
    simp only [expSlopePsi_def, hx0, ↓reduceIte]
    rw [div_sub_one hx0, show exp x - 1 - x = exp x - (1 + x) by ring, abs_div,
      div_le_iff₀ (abs_pos.mpr hx0)]
    have hsq : |x| ^ 2 * ((3 : ℝ) / ((2 : ℝ) * 2)) ≤ |x| ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg _)
    nlinarith [sq_abs x]
  linarith [lt_of_lt_of_le hx (min_le_left ε 1)]
private lemma smul_approxHalfStep {b : Bool} {r t : ℝ} (ht : t ≠ 0) (s : ℕ) (p : ℝ × ℝ) :
    t • approxHalfStep b r t s p = logHalfStep b r s (t • p) := by
  induction s with | zero => rfl | succ k ih =>
    rw [approxHalfStep_succ, logHalfStep_succ, ← ih]
    simp_rw [logHalfStepAt_apply]; set q := approxHalfStep b r t k p
    by_cases hk : (if b then Even k else Odd k) <;> simp only [hk, ↓reduceIte] <;> ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, logAlphaStep_apply, logBetaStep_apply,
        expSlopePsi_def]
    · by_cases hy : t * q.2 = 0
      · simp [(mul_eq_zero.mp hy).resolve_left ht]
      · have hq2 := right_ne_zero_of_mul hy; simp only [hy, ↓reduceIte]; field_simp [ht, hq2]; ring
    · by_cases hx : t * q.1 = 0
      · simp [(mul_eq_zero.mp hx).resolve_left ht]
      · have hq1 := right_ne_zero_of_mul hx; simp only [hx, ↓reduceIte]; field_simp [ht, hq1]
private lemma continuousAt_approxHalfStep (b : Bool) (r : ℝ) (s : ℕ) (p : ℝ × ℝ) :
    ContinuousAt (fun t ↦ approxHalfStep b r t s p) 0 := by
  induction s with | zero => exact continuousAt_const | succ k ih =>
    have hf1 := continuousAt_fst.comp ih; have hf2 := continuousAt_snd.comp ih
    have hψ2 := continuousAt_expSlopePsi_zero.comp_of_eq (continuousAt_id.mul hf2) (by simp)
    have hψ1 := continuousAt_expSlopePsi_zero.comp_of_eq (continuousAt_id.mul hf1) (by simp)
    simp_rw [approxHalfStep_succ]
    by_cases hk : (if b then Even k else Odd k) <;> simp only [hk, ↓reduceIte]
    · exact (hf1.sub ((continuousAt_const.mul hf2).mul hψ2)).prodMk hf2
    · exact hf1.prodMk (hf2.add ((continuousAt_const.mul hf1).mul hψ1))
/-- Cumulative linearized half-step rotation angle at `t = 0`. -/
noncomputable def linStepAngle (b : Bool) (r : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ s ∈ range n, stepAngle (approxHalfStep b r 0 s p) (approxHalfStep b r 0 (s + 1) p)
theorem linStepAngle_def (b : Bool) (r : ℝ) (n : ℕ) (p : ℝ × ℝ) : linStepAngle b r n p =
    ∑ s ∈ range n, stepAngle (approxHalfStep b r 0 s p) (approxHalfStep b r 0 (s + 1) p) := rfl
private noncomputable def coneAngle (p : ℝ × ℝ) : ℝ := arccos (p.1 / √(p.1 ^ 2 + p.2 ^ 2))
private lemma coneAngle_firstQuad {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    coneAngle (u, v) ∈ Ioo 0 (π / 2) ∧ u / √(u ^ 2 + v ^ 2) = cos (coneAngle (u, v)) ∧
      v / √(u ^ 2 + v ^ 2) = sin (coneAngle (u, v)) := by
  set np := √(u ^ 2 + v ^ 2)
  have hnp : 0 < np := pNorm_pos (p := (u, v)) (fun h ↦ hu.ne' (congrArg Prod.fst h))
  have hnp2 : np ^ 2 = u ^ 2 + v ^ 2 := sq_sqrt (by positivity)
  have hc_lt : u / np < 1 :=
    (div_lt_one hnp).mpr (by nlinarith [sq_nonneg (np - u), sq_pos_of_pos hv])
  refine ⟨⟨arccos_pos.mpr hc_lt, arccos_lt_pi_div_two.mpr (div_pos hu hnp)⟩,
    (cos_arccos (by linarith [div_pos hu hnp]) hc_lt.le).symm, ?_⟩
  change v / np = sin (arccos (u / np))
  rw [sin_arccos, show 1 - (u / np) ^ 2 = (v / np) ^ 2 by field_simp [hnp.ne']; linarith [hnp2],
    sqrt_sq (div_pos hv hnp).le]
private lemma coneAngle_one_one : coneAngle (1, 1) = π / 4 := by
  have h1 : (1 : ℝ) / √((1 : ℝ) ^ 2 + 1 ^ 2) = cos (π / 4) := by
    rw [cos_pi_div_four, one_pow, show (1 : ℝ) + 1 = 2 by ring,
      div_eq_div_iff (sqrt_ne_zero'.mpr two_pos) two_ne_zero]; ring_nf; rw [sq_sqrt two_pos.le]
  have hq := coneAngle_firstQuad one_pos one_pos
  exact injOn_cos ⟨hq.1.1.le, by linarith [hq.1.2, pi_pos]⟩ ⟨by positivity, by linarith [pi_pos]⟩
    (hq.2.1.symm.trans h1)
private lemma pi_div_four_lt_coneAngle {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    π / 4 < coneAngle (u, v) := by
  obtain ⟨hmem, hcos, _⟩ := coneAngle_firstQuad hu (hu.trans huv)
  by_contra hle; push Not at hle
  have hcos_le := cos_le_cos_of_nonneg_of_le_pi hmem.1.le (by linarith [pi_pos]) hle
  rw [← hcos, cos_pi_div_four] at hcos_le
  have hnp : 0 < √(u ^ 2 + v ^ 2) := pNorm_pos (p := (u, v)) (fun h ↦ hu.ne' (congrArg Prod.fst h))
  have hsq := pow_le_pow_left₀ (by positivity)
    (show √2 * √(u ^ 2 + v ^ 2) ≤ 2 * u by linarith [(div_le_div_iff₀ two_pos hnp).mp hcos_le]) 2
  rw [mul_pow, sq_sqrt two_pos.le, sq_sqrt (by positivity)] at hsq; nlinarith
private lemma coneAngle_two_step_eq {r u v : ℝ} (hr : 2 < r) (hu : 0 < u) (huv : u ≤ v) :
    let q₁ : ℝ × ℝ := (u - r * v, v); let a := r * v - u; let b := (r ^ 2 - 1) * v - r * u
    0 < a ∧ a < b ∧ coneAngle (u, v) + stepAngle (u, v) q₁ + stepAngle q₁ (-a, -b) =
      π + coneAngle (a, b) := by
  intro q₁ a b; have hv : 0 < v := lt_of_lt_of_le hu huv
  have ha : 0 < a := by dsimp [a]; nlinarith
  have hab : a < b := by dsimp [a, b]; nlinarith
  have hb : 0 < b := ha.trans hab; obtain ⟨hθ₀, hx₀, hy₀⟩ := coneAngle_firstQuad hu hv
  have hp0 : (u, v) ≠ (0, 0) := fun h ↦ hu.ne' (congrArg Prod.fst h)
  have hq1 : q₁ ≠ (0, 0) := fun h ↦ hv.ne' (congrArg Prod.snd h)
  have hq2 : (-a, -b) ≠ (0, 0) := fun h ↦ (neg_ne_zero.mpr ha.ne') (congrArg Prod.fst h)
  have hd1 : 0 < (u, v).1 * q₁.2 - (u, v).2 * q₁.1 := by
    dsimp [q₁]; rw [show u * v - v * (u - r * v) = r * v ^ 2 by ring]; positivity
  have hd2 : 0 < q₁.1 * (-a, -b).2 - q₁.2 * (-a, -b).1 := by
    dsimp [q₁, a, b]; rw [show (u - r * v) * -((r ^ 2 - 1) * v - r * u) - v * -(r * v - u) =
      r * (r * v - u) ^ 2 by ring]; exact mul_pos (by linarith) (sq_pos_of_pos ha)
  obtain ⟨_, hΔ1_lt, hΔ1_pos, hrot1⟩ := stepAngle_step_props hp0 hq1 hd1.le fun h ↦ (hd1.ne' h).elim
  obtain ⟨_, hΔ2_lt, hΔ2_pos, hrot2⟩ := stepAngle_step_props hq1 hq2 hd2.le fun h ↦ (hd2.ne' h).elim
  set ψ₁ := coneAngle (u, v) + stepAngle (u, v) q₁; set ψ₂ := ψ₁ + stepAngle q₁ (-a, -b)
  obtain ⟨hc1, hs1⟩ := hrot1 (coneAngle (u, v)) hx₀ hy₀; obtain ⟨hc2, hs2⟩ := hrot2 ψ₁ hc1 hs1
  have hc1_neg : cos ψ₁ < 0 :=
    hc1 ▸ div_neg_of_neg_of_pos (by dsimp [q₁]; nlinarith) (pNorm_pos hq1)
  have hs1_pos : 0 < sin ψ₁ := hs1 ▸ div_pos hv (pNorm_pos hq1)
  have hψ₁_lo : π / 2 < ψ₁ := by
    by_contra hle; push Not at hle
    linarith [cos_nonneg_of_neg_pi_div_two_le_of_le
      (by dsimp [ψ₁]; linarith [hθ₀.1, hΔ1_pos hd1, pi_pos] : -(π / 2) ≤ ψ₁) hle]
  have hψ₁_hi : ψ₁ < π := by
    by_contra hge; push Not at hge
    have h1 : ψ₁ - π ≤ π := by dsimp [ψ₁]; linarith [hθ₀.2, hΔ1_lt]
    have hsin_nn := sin_nonneg_of_nonneg_of_le_pi (by linarith) h1
    rw [sin_sub_pi] at hsin_nn; linarith
  have hc2_neg : cos ψ₂ < 0 := hc2 ▸ div_neg_of_neg_of_pos (by simp [ha]) (pNorm_pos hq2)
  have hs2_neg : sin ψ₂ < 0 := hs2 ▸ div_neg_of_neg_of_pos (by simp [hb]) (pNorm_pos hq2)
  have hψ₂_lo : π < ψ₂ := by
    by_contra hle; push Not at hle
    linarith [sin_nonneg_of_nonneg_of_le_pi (by dsimp [ψ₂]; linarith [hψ₁_lo, hΔ2_pos hd2]) hle]
  have hψ₂_hi : ψ₂ < 3 * π / 2 := by
    by_contra hge; push Not at hge
    have h1 : ψ₂ - 2 * π ≤ π / 2 := by dsimp [ψ₂]; linarith [hψ₁_hi, hΔ2_lt, pi_pos]
    have hcos_nn := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1
    rw [cos_sub_two_pi] at hcos_nn; linarith
  have hcos_eq : cos (ψ₂ - π) = cos (coneAngle (a, b)) := by
    rw [cos_sub_pi, ← hc2, ← (coneAngle_firstQuad ha hb).2.1]; simp [neg_div]
  have heq : ψ₂ - π = coneAngle (a, b) := injOn_cos ⟨by linarith, by linarith⟩
    ⟨(coneAngle_firstQuad ha hb).1.1.le, by linarith [(coneAngle_firstQuad ha hb).1.2]⟩ hcos_eq
  exact ⟨ha, hab, by linarith⟩
private lemma approxHalfStep_AB_cone_blocks {r : ℝ} (hr : 2 < r) (m : ℕ) {u v : ℝ} (hu : 0 < u)
    (huv : u ≤ v) : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ (1 ≤ m → a < b) ∧
      approxHalfStep true r 0 (2 * m) (u, v) = (-1 : ℝ) ^ m • (a, b) ∧
      coneAngle (u, v) + linStepAngle true r (2 * m) (u, v) = (m : ℝ) * π + coneAngle (a, b) := by
  induction m with
  | zero => exact ⟨u, v, hu, huv, fun h ↦ (by omega : False).elim,
      by simp [approxHalfStep_zero], by simp [linStepAngle_def]⟩
  | succ k ih =>
    obtain ⟨u', v', hu', huv', _, hq0, hsum⟩ := ih
    obtain ⟨ha, hab, hblk⟩ := coneAngle_two_step_eq hr hu' huv'
    set q₁ : ℝ × ℝ := (u' - r * v', v'); set a := r * v' - u'; set b := (r ^ 2 - 1) * v' - r * u'
    have hstep1 : approxHalfStep true r 0 (2 * k + 1) (u, v) = (-1 : ℝ) ^ k • q₁ := by
      simp only [approxHalfStep_succ, ↓reduceIte, show Even (2 * k) from ⟨k, by omega⟩, hq0,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, zero_mul, expSlopePsi_def, mul_one]
      ext <;> dsimp [q₁]; ring
    have hstep2 : approxHalfStep true r 0 (2 * (k + 1)) (u, v) = (-1 : ℝ) ^ (k + 1) • (a, b) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, approxHalfStep_succ]
      simp only [↓reduceIte, show ¬ Even (2 * k + 1) from fun ⟨j, _⟩ ↦ by omega, hstep1,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, zero_mul, expSlopePsi_def, mul_one]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, pow_succ', neg_mul, one_mul,
        q₁, a, b] <;> ring
    have hm_ne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have ha1 : stepAngle (approxHalfStep true r 0 (2 * k) (u, v))
        (approxHalfStep true r 0 (2 * k + 1) (u, v)) = stepAngle (u', v') q₁ := by
      rw [hq0, hstep1, stepAngle_smul hm_ne]
    have ha2 : stepAngle (approxHalfStep true r 0 (2 * k + 1) (u, v))
        (approxHalfStep true r 0 (2 * (k + 1)) (u, v)) = stepAngle q₁ (-a, -b) := by
      rw [hstep1, hstep2, show (-1 : ℝ) ^ (k + 1) • (a, b) = (-1 : ℝ) ^ k • (-a, -b) from
        by ext <;> simp [pow_succ'], stepAngle_smul hm_ne]
    have hlin : linStepAngle true r (2 * (k + 1)) (u, v) =
        linStepAngle true r (2 * k) (u, v) + stepAngle (u', v') q₁ + stepAngle q₁ (-a, -b) := by
      simp_rw [linStepAngle_def]
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ha1, show (2 * k + 1) + 1 = 2 * (k + 1) by omega, ha2]
    exact ⟨a, b, ha, hab.le, fun _ ↦ hab, hstep2, by rw [hlin]; push_cast; linarith⟩
private lemma linStepAngle_sub_le (b : Bool) {r : ℝ} (hr : 0 ≤ r) {m n : ℕ} (hmn : m ≤ n)
    {p : ℝ × ℝ} (hp : p ≠ (0, 0)) : linStepAngle b r m p ≤ linStepAngle b r n p :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun s _ _ ↦
    (stepAngle_step_props (approxHalfStep_ne_zero b r 0 s hp)
      (approxHalfStep_ne_zero b r 0 (s + 1) hp) (approxHalfStep_det hr 0 s p).1
      (approxHalfStep_det hr 0 s p).2).1
/-- Lower bound `⌊n / 2⌋ * π < linStepAngle true r n (1, 1)` for `n ≥ 2` and `r > 2`. -/
theorem linStepAngle_AB_gt {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 2 < r) :
    ((n / 2 : ℕ) : ℝ) * π < linStepAngle true r n (1, 1) := by
  obtain ⟨a, b, ha, _, hab, _, hsum⟩ := approxHalfStep_AB_cone_blocks hr (n / 2) one_pos le_rfl
  have hgt := pi_div_four_lt_coneAngle ha (hab (by omega)); rw [coneAngle_one_one] at hsum
  linarith [linStepAngle_sub_le true (show 0 ≤ r by linarith) (by omega : 2 * (n / 2) ≤ n)
    (by norm_num : ((1 : ℝ), (1 : ℝ)) ≠ (0, 0))]
/-- Lower bound `⌊(n - 1) / 2⌋ * π < linStepAngle false r n (1, 1)` for `n ≥ 3` and `r > 2`. -/
theorem linStepAngle_BA_gt {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 2 < r) :
    (((n - 1) / 2 : ℕ) : ℝ) * π < linStepAngle false r n (1, 1) := by
  have hr0 : 0 ≤ r := by linarith
  have hshift (s : ℕ) :
      approxHalfStep false r 0 (s + 1) (1, 1) = approxHalfStep true r 0 s (1, 1 + r) := by
    induction s with
    | zero => simp [approxHalfStep_zero, approxHalfStep_succ, expSlopePsi_def]
    | succ k ih =>
      have heq : Odd (k + 1) ↔ Even k := ⟨fun ⟨w, hw⟩ ↦ ⟨w, by omega⟩, fun ⟨w, hw⟩ ↦ ⟨w, by omega⟩⟩
      rw [approxHalfStep_succ, ih, approxHalfStep_succ]
      simp only [Bool.false_eq_true, ↓reduceIte, heq]
  set m := (n - 1) / 2; set Δ₀ := stepAngle ((1 : ℝ), (1 : ℝ)) ((1 : ℝ), 1 + r)
  have hp11 : ((1 : ℝ), (1 : ℝ)) ≠ (0, 0) := by norm_num
  have hp1r : ((1 : ℝ), 1 + r) ≠ (0, 0) := fun h ↦ by linarith [congrArg Prod.fst h]
  have hdet0 : 0 < ((1 : ℝ), (1 : ℝ)).1 * ((1 : ℝ), 1 + r).2 -
      ((1 : ℝ), (1 : ℝ)).2 * ((1 : ℝ), 1 + r).1 := by dsimp; linarith
  obtain ⟨_, _, hΔ0_pos, hrot0⟩ :=
    stepAngle_step_props hp11 hp1r hdet0.le fun h ↦ (hdet0.ne' h).elim
  obtain ⟨_, hc0, hs0⟩ := coneAngle_firstQuad one_pos one_pos; rw [coneAngle_one_one] at hc0 hs0
  obtain ⟨hx₀, _⟩ := hrot0 (π / 4) hc0 hs0; have hΔ0_gt := hΔ0_pos hdet0
  have hθ₀_lt : π / 4 + Δ₀ < π / 2 := by
    by_contra hge; push Not at hge
    linarith [cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [pi_pos]),
      show 0 < cos (π / 4 + Δ₀) from hx₀ ▸ div_pos one_pos (pNorm_pos hp1r)]
  have hc1r := coneAngle_firstQuad one_pos (by linarith : 0 < 1 + r)
  have hθ₀_eq : π / 4 + Δ₀ = coneAngle (1, 1 + r) := injOn_cos ⟨by linarith [pi_pos],
    by linarith [pi_pos]⟩ ⟨hc1r.1.1.le, by linarith [hc1r.1.2]⟩ (hx₀.symm.trans hc1r.2.1)
  obtain ⟨a, b, ha, _, hab, _, hsum⟩ :=
    approxHalfStep_AB_cone_blocks hr m one_pos (by linarith : (1 : ℝ) ≤ 1 + r)
  have hgt := pi_div_four_lt_coneAngle ha (hab (by omega))
  have hsplit : linStepAngle false r (2 * m + 1) (1, 1) =
      Δ₀ + linStepAngle true r (2 * m) (1, 1 + r) := by
    simp_rw [linStepAngle_def]; rw [Finset.sum_range_succ']
    have h1r : approxHalfStep false r 0 1 (1, 1) = (1, 1 + r) := by
      simp [approxHalfStep_zero, approxHalfStep_succ, expSlopePsi_def]
    rw [approxHalfStep_zero, h1r, add_comm _ Δ₀]; exact congrArg (Δ₀ + ·)
      (Finset.sum_congr rfl fun s _ ↦ by rw [hshift s, hshift (s + 1)])
  linarith [linStepAngle_sub_le false hr0 (by omega : 2 * m + 1 ≤ n) hp11]
private lemma continuousAt_finset_sum_nat (s : Finset ℕ) {f : ℕ → ℝ → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert a s ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma continuousAt_stepAngle {f g : ℝ → ℝ × ℝ} {x₀ : ℝ} (hf : ContinuousAt f x₀)
    (hg : ContinuousAt g x₀) (hf0 : f x₀ ≠ (0, 0)) (hg0 : g x₀ ≠ (0, 0)) :
    ContinuousAt (fun x ↦ stepAngle (f x) (g x)) x₀ := by
  simp_rw [stepAngle_def]
  have hf1 := continuousAt_fst.comp hf; have hf2 := continuousAt_snd.comp hf
  have hg1 := continuousAt_fst.comp hg; have hg2 := continuousAt_snd.comp hg
  exact continuous_arccos.continuousAt.comp (((hf1.mul hg1).add (hf2.mul hg2)).div
    (((hf1.pow 2).add (hf2.pow 2)).sqrt.mul ((hg1.pow 2).add (hg2.pow 2)).sqrt)
    (mul_ne_zero (pNorm_pos hf0).ne' (pNorm_pos hg0).ne'))
private lemma continuous_logHalfStep (b : Bool) (r : ℝ) (s : ℕ) :
    Continuous (fun X : ℝ ↦ logHalfStep b r s (X, X)) := by
  induction s with | zero => exact continuous_id.prodMk continuous_id | succ k ih =>
    simp_rw [logHalfStep_succ, logHalfStepAt_apply]
    by_cases hk : (if b then Even k else Odd k) <;>
      simp only [hk, ↓reduceIte, logAlphaStep_apply, logBetaStep_apply]
    · exact ((continuous_fst.comp ih).add (continuous_const.mul (continuous_const.sub
        (continuous_exp.comp (continuous_snd.comp ih))))).prodMk (continuous_snd.comp ih)
    · exact (continuous_fst.comp ih).prodMk ((continuous_snd.comp ih).add (continuous_const.mul
        ((continuous_exp.comp (continuous_fst.comp ih)).sub continuous_const)))
private lemma continuousAt_halfStepAngle (b : Bool) (r : ℝ) (n : ℕ) {X : ℝ} (hX : X ≠ 0) :
    ContinuousAt (halfStepAngle b r n) X := by
  have hp0 : (X, X) ≠ (0, 0) := fun h ↦ hX (congrArg Prod.fst h)
  rw [show halfStepAngle b r n = fun Y ↦
      ∑ s ∈ range n, stepAngle (logHalfStep b r s (Y, Y)) (logHalfStep b r (s + 1) (Y, Y)) from
    funext (halfStepAngle_def b r n)]
  exact continuousAt_finset_sum_nat _ fun s _ ↦ continuousAt_stepAngle
    (continuous_logHalfStep b r s).continuousAt (continuous_logHalfStep b r (s + 1)).continuousAt
    (logHalfStep_ne_zero b r s hp0) (logHalfStep_ne_zero b r (s + 1) hp0)
private lemma exists_small_gt_halfStepAngle {b : Bool} (r : ℝ) (n : ℕ) {L : ℝ}
    (hL : L < linStepAngle b r n (1, 1)) :
    ∃ δ > 0, ∀ X : ℝ, X ≠ 0 → |X| < δ → L < halfStepAngle b r n X := by
  let g : ℝ → ℝ := fun t ↦ ∑ s ∈ range n,
    stepAngle (approxHalfStep b r t s (1, 1)) (approxHalfStep b r t (s + 1) (1, 1))
  have hp11 : ((1 : ℝ), (1 : ℝ)) ≠ (0, 0) := by norm_num
  have hg_cont : ContinuousAt g 0 := continuousAt_finset_sum_nat _ fun s _ ↦ continuousAt_stepAngle
    (continuousAt_approxHalfStep b r s (1, 1)) (continuousAt_approxHalfStep b r (s + 1) (1, 1))
    (approxHalfStep_ne_zero b r 0 s hp11) (approxHalfStep_ne_zero b r 0 (s + 1) hp11)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hg_cont.eventually (lt_mem_nhds hL))
  refine ⟨δ, hδ_pos, fun X hX hXδ ↦ ?_⟩
  have hgX := hδ (y := X) (by simpa [Real.dist_eq] using hXδ)
  have heq : g X = halfStepAngle b r n X := Finset.sum_congr rfl fun s _ ↦ by
    rw [← stepAngle_smul hX, smul_approxHalfStep hX, smul_approxHalfStep hX]; simp [Prod.smul_mk]
  exact heq ▸ hgX

/-! ### 2. Positive and Negative Diagonal Branches and Single-Hump Subharmonics -/
/-- Intermediate-value existence of positive and negative roots `halfStepAngle b r n X = j * π`
for `1 ≤ j ≤ M` whenever `M * π < linStepAngle b r n (1, 1)` and `r ≥ 0`. -/
theorem exists_pos_and_neg_halfStepAngle_of_linStepAngle {b : Bool} {r : ℝ} {n j M : ℕ}
    (hr : 0 ≤ r) (hL : (M : ℝ) * π < linStepAngle b r n (1, 1)) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    (∃ Xpos > 0, halfStepAngle b r n Xpos = (j : ℝ) * π) ∧
      (∃ Xneg < 0, halfStepAngle b r n Xneg = (j : ℝ) * π) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_small_gt_halfStepAngle r n hL
  set Xp0 := min (δ / 2) 1; set Xn0 := -Xp0
  have hXp0_pos : 0 < Xp0 := by positivity
  have hXn0_neg : Xn0 < 0 := by linarith
  have hgt_pos := hδ Xp0 hXp0_pos.ne'
    (by rw [abs_of_pos hXp0_pos]; linarith [min_le_left (δ / 2) 1])
  have hgt_neg := hδ Xn0 hXn0_neg.ne
    (by rw [abs_neg, abs_of_pos hXp0_pos]; linarith [min_le_left (δ / 2) 1])
  set Xp1 := max Xp0 ((n : ℝ) * r + 1); set Xn1 := min Xn0 (-((n : ℝ) * r + 1))
  have hlt_pos := halfStepAngle_lt_pi_large_pos (b := b) hr n (X := Xp1) (le_max_right Xp0 _)
  have hlt_neg := halfStepAngle_lt_pi_large_neg (b := b) hr n (X := Xn1) (min_le_right Xn0 _)
  have hj_lo := mul_le_mul_of_nonneg_right (by exact_mod_cast hj1 : (1 : ℝ) ≤ j) pi_pos.le
  have hj_hi := mul_le_mul_of_nonneg_right (by exact_mod_cast hjM : (j : ℝ) ≤ M) pi_pos.le
  have hcp : ContinuousOn (halfStepAngle b r n) (Icc Xp0 Xp1) := fun x hx ↦
    (continuousAt_halfStepAngle b r n (by linarith [hx.1, hXp0_pos])).continuousWithinAt
  have hcn : ContinuousOn (halfStepAngle b r n) (Icc Xn1 Xn0) := fun x hx ↦
    (continuousAt_halfStepAngle b r n (by linarith [hx.2, hXn0_neg])).continuousWithinAt
  obtain ⟨Xpos, hXp, hXpeq⟩ := intermediate_value_Icc' (le_max_left Xp0 ((n : ℝ) * r + 1)) hcp
    (show (j : ℝ) * π ∈ Icc (halfStepAngle b r n Xp1) (halfStepAngle b r n Xp0) from
      ⟨by linarith, by linarith⟩)
  obtain ⟨Xneg, hXn, hXneq⟩ := intermediate_value_Icc (min_le_left Xn0 (-((n : ℝ) * r + 1))) hcn
    (show (j : ℝ) * π ∈ Icc (halfStepAngle b r n Xn1) (halfStepAngle b r n Xn0) from
      ⟨by linarith, by linarith⟩)
  exact ⟨⟨Xpos, lt_of_lt_of_le hXp0_pos hXp.1, hXpeq⟩, ⟨Xneg, lt_of_le_of_lt hXn.2 hXn0_neg, hXneq⟩⟩
/-- For `n ≥ 2` and `2 < r`, every integer `1 ≤ j ≤ n / 2` yields both a positive and a negative
root `X` of `halfStepAngleAB r n X = j * π`. -/
theorem exists_pos_and_neg_halfStepAngleAB_eq_mul_pi {n j : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 2 < r)
    (hj1 : 1 ≤ j) (hj : j ≤ n / 2) :
    (∃ Xpos > 0, halfStepAngleAB r n Xpos = (j : ℝ) * π) ∧
      (∃ Xneg < 0, halfStepAngleAB r n Xneg = (j : ℝ) * π) :=
  exists_pos_and_neg_halfStepAngle_of_linStepAngle (by linarith) (linStepAngle_AB_gt hn hr) hj1 hj
/-- For `n ≥ 3` and `2 < r`, every integer `1 ≤ j ≤ (n - 1) / 2` yields both a positive and a
negative root `X` of `halfStepAngleBA r n X = j * π`. -/
theorem exists_pos_and_neg_halfStepAngleBA_eq_mul_pi {n j : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 2 < r)
    (hj1 : 1 ≤ j) (hj : j ≤ (n - 1) / 2) :
    (∃ Xpos > 0, halfStepAngleBA r n Xpos = (j : ℝ) * π) ∧
      (∃ Xneg < 0, halfStepAngleBA r n Xneg = (j : ℝ) * π) :=
  exists_pos_and_neg_halfStepAngle_of_linStepAngle (by linarith) (linStepAngle_BA_gt hn hr) hj1 hj
/-- General angle-to-subharmonic bridge: whenever the Poincaré map agrees with `F` on `posQuadrant`
and diagonal angle multiples `j * π` yield `F^[n] (exp X, exp X) = (exp X, exp X)`, a strict
linearized angle bound `M * π < linStepAngle b (lam * ∫ α) n (1, 1)` yields `2 * M` distinct
nontrivial diagonal `nT`-periodic coexistence states. -/
theorem exists_diag_subharmonics_of_angle {b : Bool} {n M : ℕ} (hn : 1 ≤ n)
    {T lam : ℝ} (hlam_pos : 0 < lam) {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β)
    {F : ℝ × ℝ → ℝ × ℝ} (hF_pos : MapsTo F posQuadrant posQuadrant)
    (hPF : ∀ p, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p = F p)
    (hF_fix : ∀ X : ℝ, X ≠ 0 → (∃ j : ℕ, halfStepAngle b (lam * ∫ s in 0..T, α s) n X =
      (j : ℝ) * π) → F^[n] (exp X, exp X) = (exp X, exp X))
    (hL : (M : ℝ) * π < linStepAngle b (lam * ∫ s in 0..T, α s) n (1, 1))
    (hr : 2 < lam * ∫ s in 0..T, α s) :
    ∃ S : Finset (ℝ → ℝ × ℝ), S.card = 2 * M ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧ (z 0).1 = (z 0).2 := by
  classical
  have hr0 : 0 ≤ lam * ∫ s in 0..T, α s := by linarith
  choose Xp hXp_pos hXp_ang using
    fun k : Fin M ↦ (exists_pos_and_neg_halfStepAngle_of_linStepAngle hr0 hL (by omega) k.isLt).1
  choose Xn hXn_neg hXn_ang using
    fun k : Fin M ↦ (exists_pos_and_neg_halfStepAngle_of_linStepAngle hr0 hL (by omega) k.isLt).2
  let Xof : Fin M ⊕ Fin M → ℝ := Sum.elim Xp Xn
  have hX_ne (u : Fin M ⊕ Fin M) : Xof u ≠ 0 := by
    cases u with | inl k => exact (hXp_pos k).ne' | inr k => exact (hXn_neg k).ne
  have hX_inj : Injective Xof := by
    intro u v heq; cases u with
    | inl k => cases v with
      | inl j =>
        have h1 : ((k.1 + 1 : ℕ) : ℝ) * π = ((j.1 + 1 : ℕ) : ℝ) * π := by
          rw [← hXp_ang k, ← hXp_ang j]; exact congrArg _ heq
        have h2 : (k.1 + 1 : ℕ) = j.1 + 1 := by exact_mod_cast mul_right_cancel₀ pi_ne_zero h1
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr j => change Xp k = Xn j at heq; linarith [hXp_pos k, hXn_neg j]
    | inr k => cases v with
      | inl j => change Xn k = Xp j at heq; linarith [hXn_neg k, hXp_pos j]
      | inr j =>
        have h1 : ((k.1 + 1 : ℕ) : ℝ) * π = ((j.1 + 1 : ℕ) : ℝ) * π := by
          rw [← hXn_ang k, ← hXn_ang j]; exact congrArg _ heq
        have h2 : (k.1 + 1 : ℕ) = j.1 + 1 := by exact_mod_cast mul_right_cancel₀ pi_ne_zero h1
        exact congrArg Sum.inr (Fin.ext (by omega))
  let Φ : Fin M ⊕ Fin M → (ℝ → ℝ × ℝ) :=
    fun u t ↦ volterraFlow lam α β 0 t (exp (Xof u), exp (Xof u))
  have hΦ_inj : Injective Φ := fun u v heq ↦ hX_inj <| exp_injective <| by
    have h0 := congrArg Prod.fst (congrFun heq 0); dsimp only [Φ] at h0
    rwa [volterraFlow_init lam α β 0 ⟨exp_pos _, exp_pos _⟩,
      volterraFlow_init lam α β 0 ⟨exp_pos _, exp_pos _⟩] at h0
  refine ⟨Finset.univ.image Φ, ?_, fun z hz ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, two_mul]
  · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
    have h0 : Φ u 0 = (exp (Xof u), exp (Xof u)) :=
      volterraFlow_init lam α β 0 ⟨exp_pos _, exp_pos _⟩
    have hfix := hF_fix (Xof u) (hX_ne u) (by cases u with
      | inl k => exact ⟨k.1 + 1, hXp_ang k⟩ | inr k => exact ⟨k.1 + 1, hXn_ang k⟩)
    exact ⟨⟨(isCoexistenceState_iff_mapFixed hn hlam_pos.le hw hF_pos hPF).mpr
      ⟨fun _ ↦ by rw [h0], h0 ▸ ⟨exp_pos _, exp_pos _⟩, h0 ▸ hfix⟩,
      fun he ↦ hX_ne u ((exp_eq_one_iff _).mp (congrArg Prod.fst (h0.symm.trans he)))⟩, by rw [h0]⟩
/-- Under symmetric single-hump `AB` support (`A₁ = B₁ > 0`), `lam > 2 / A₁`, and `n ≥ 2`, there
exist at least `nuCount n` distinct nontrivial `nT`-periodic coexistence states on `u₀ = v₀`. -/
theorem singleHumpAB_subharmonics_diag {n : ℕ} (hn : 2 ≤ n) {T lam t₀ t₁ t₂ t₃ : ℝ}
    {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁)
    (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T)
    (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → α t = 0) (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → β t = 0)
    (hA : 0 < ∫ s in 0..T, α s) (hAB : ∫ s in 0..T, α s = ∫ s in 0..T, β s)
    (hlam : 2 / ∫ s in 0..T, α s < lam) : ∃ S : Finset (ℝ → ℝ × ℝ), S.card = nuCount n ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧ (z 0).1 = (z 0).2 := by
  have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hA) hlam
  have hr : 2 < lam * ∫ s in 0..T, α s := by linarith [(div_lt_iff₀ hA).mp hlam]
  set A := ∫ s in 0..T, α s
  obtain ⟨S, hcard, hmem⟩ := exists_diag_subharmonics_of_angle (b := true) (M := n / 2) (by omega)
    hlam_pos hw (bijOn_singleHumpMapAB_posQuadrant 1 (lam * A) (lam * A)).mapsTo
    (fun p hp ↦ by rw [volterraPoincareMap_eq_singleHumpMapAB hlam_pos.le hw ht₀ ht₀₁ ht₁₂ ht₂₃
      ht₃ hα hβ hp, ← hAB, singleHumpMapAB_eq_one_mul])
    (fun X hX ↦ (singleHumpMapAB_iterate_expCoord_diag_iff_angle n (by linarith) hX).mpr)
    (linStepAngle_AB_gt hn hr) hr
  exact ⟨S, hcard.trans (nuCount_eq n).symm, hmem⟩
/-- Under symmetric single-hump `BA` support (`A₁ = B₁ > 0`), `lam > 2 / A₁`, and `n ≥ 3`, there
exist at least `muCount n` distinct nontrivial `nT`-periodic coexistence states on `u₀ = v₀`. -/
theorem singleHumpBA_subharmonics_diag {n : ℕ} (hn : 3 ≤ n) {T lam t₀ t₁ t₂ t₃ : ℝ}
    {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁)
    (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T)
    (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → β t = 0) (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → α t = 0)
    (hA : 0 < ∫ s in 0..T, α s) (hAB : ∫ s in 0..T, α s = ∫ s in 0..T, β s)
    (hlam : 2 / ∫ s in 0..T, α s < lam) : ∃ S : Finset (ℝ → ℝ × ℝ), S.card = muCount n ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧ (z 0).1 = (z 0).2 := by
  have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hA) hlam
  have hr : 2 < lam * ∫ s in 0..T, α s := by linarith [(div_lt_iff₀ hA).mp hlam]
  set A := ∫ s in 0..T, α s
  obtain ⟨S, hcard, hmem⟩ := exists_diag_subharmonics_of_angle (b := false) (M := (n - 1) / 2)
    (by omega) hlam_pos hw (bijOn_singleHumpMapBA_posQuadrant 1 (lam * A) (lam * A)).mapsTo
    (fun p hp ↦ by rw [volterraPoincareMap_eq_singleHumpMapBA hlam_pos.le hw ht₀ ht₀₁ ht₁₂ ht₂₃
      ht₃ hβ hα hp, ← hAB, singleHumpMapBA_eq_one_mul])
    (fun X hX ↦ (singleHumpMapBA_iterate_expCoord_diag_iff_angle n (by linarith) hX).mpr)
    (linStepAngle_BA_gt hn hr) hr
  exact ⟨S, hcard.trans (muCount_eq n).symm, hmem⟩
/-- Under symmetric single-hump `BA` support (`A₁ = B₁ > 0`), `lam > 2 / A₁`, and even `n`,
the two `2T`-periodic nontrivial coexistence states yield at least `2` distinct nontrivial
`nT`-periodic coexistence states satisfying `(z 0).1 + (z 0).2 = 2`. -/
theorem singleHumpBA_even_antidiagonal_at_least_two {n : ℕ} (heven : Even n)
    {T lam t₀ t₁ t₂ t₃ : ℝ} {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β)
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T)
    (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → β t = 0) (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → α t = 0)
    (hA : 0 < ∫ s in 0..T, α s) (hAB : ∫ s in 0..T, α s = ∫ s in 0..T, β s)
    (hlam : 2 / ∫ s in 0..T, α s < lam) : ∃ S : Finset (ℝ → ℝ × ℝ), S.card = 2 ∧
      ∀ z ∈ S, IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧ (z 0).1 + (z 0).2 = 2 := by
  classical
  have hlam' : 2 / √((∫ s in 0..T, α s) * ∫ s in 0..T, β s) < lam := by
    rwa [← hAB, sqrt_mul_self hA.le]
  obtain ⟨_, hcard⟩ := singleHumpBA_twoT_ncard hw ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃ hβ hα hA (hAB ▸ hA) hlam'
  have heq := (singleHumpBA_twoT_antidiagonal hw ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃ hβ hα hA hAB hlam).1
  obtain ⟨z₁, z₂, hzne, hpair⟩ := Set.ncard_eq_two.mp (heq ▸ hcard)
  have hm₁ : z₁ ∈ {z | IsNontrivialCoexistenceState (2 * T) lam α β z ∧ (z 0).1 + (z 0).2 = 2} :=
    hpair ▸ Or.inl rfl
  have hm₂ : z₂ ∈ {z | IsNontrivialCoexistenceState (2 * T) lam α β z ∧ (z 0).1 + (z 0).2 = 2} :=
    hpair ▸ Or.inr rfl
  obtain ⟨k, rfl⟩ := heven
  have hper (z : ℝ → ℝ × ℝ) (hz : IsNontrivialCoexistenceState (2 * T) lam α β z) :
      IsNontrivialCoexistenceState (((k + k : ℕ) : ℝ) * T) lam α β z := by
    refine ⟨⟨⟨fun t ↦ ?_, hz.1.1.2⟩, hz.1.2⟩, hz.2⟩
    rw [show ((k + k : ℕ) : ℝ) * T = (k : ℝ) * (2 * T) by push_cast; ring]
    exact hz.1.1.1.nat_mul k t
  refine ⟨({z₁, z₂} : Finset (ℝ → ℝ × ℝ)), Finset.card_pair hzne, fun z hz ↦ ?_⟩
  rcases Finset.mem_insert.mp hz with hz1 | hz2
  · rw [hz1]; exact ⟨hper z₁ hm₁.1, hm₁.2⟩
  · rw [Finset.mem_singleton.mp hz2]; exact ⟨hper z₂ hm₂.1, hm₂.2⟩

end Papers.arxiv_2212_11280
