module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sirendaoreji, "Weierstrass type projective
   Riccati equation expansion method and solutions of KdV equation", arXiv:2205.05766 (v1),
   https://arxiv.org/abs/2205.05766. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05766.DegenerateWeierstrass
public import Papers.arxiv_2205_05766.KdVMethod
public import Papers.arxiv_2205_05766.ProjectiveRiccati

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Solitary-Wave, Singular Solitary-Wave, and Periodic KdV Solutions

Formalization of Section 3 (`SD39.tex` lines 260–269, 309–322, 364–389, 441–485) of Sirendaoreji,
*Weierstrass type projective Riccati equation expansion method and solutions of KdV equation*
(`arXiv:2205.05766v1`), together with parameter sanity checks for Figures 1–3 and compiling
counterexamples for the four typographical discrepancies in the source preprint.

## Main declarations

- `Papers.arxiv_2205_05766.kdvSol1_1`..`Papers.arxiv_2205_05766.kdvSol1_4` and
  `Papers.arxiv_2205_05766.kdvSol1_1_isKdVLocalSol`..
  `Papers.arxiv_2205_05766.kdvSol1_4_isKdVLocalSol`: Family (1) hyperbolic and trigonometric
  KdV solutions (`SD39.tex` lines 263–268) and their PDE verifications via
  `kdvWeierstrassSol1_isKdVLocalSol`.
- `Papers.arxiv_2205_05766.kdvSol2_1`, `Papers.arxiv_2205_05766.kdvSol2_2` and
  `Papers.arxiv_2205_05766.kdvSol2_1_isKdVLocalSol`,
  `Papers.arxiv_2205_05766.kdvSol2_2_isKdVLocalSol`: Family (2) solitary-wave-like KdV solutions
  (`SD39.tex` lines 314–321) and their PDE verifications.
- `Papers.arxiv_2205_05766.kdvSol3_1`..`Papers.arxiv_2205_05766.kdvSol3_4`,
  `Papers.arxiv_2205_05766.kdvSol3_1_eq_kdvSol1_2`..
  `Papers.arxiv_2205_05766.kdvSol3_4_eq_kdvSol1_3`, and
  `Papers.arxiv_2205_05766.kdvSol3_1_isKdVLocalSol`..
  `Papers.arxiv_2205_05766.kdvSol3_4_isKdVLocalSol`: Family (3) KdV solutions (`SD39.tex` lines
  367–374), their $q = -4$ specialization identities, and PDE verifications.
- `Papers.arxiv_2205_05766.kdvSol4_1`, `Papers.arxiv_2205_05766.kdvSol4_2` and
  `Papers.arxiv_2205_05766.kdvSol4_1_isKdVLocalSol`,
  `Papers.arxiv_2205_05766.kdvSol4_2_isKdVLocalSol`: Family (4) solitary-wave-like KdV solutions
  (`SD39.tex` lines 448–457) and their PDE verifications.
- `Papers.arxiv_2205_05766.fig1a_kdvSol1_1_isKdVLocalSol`..
  `Papers.arxiv_2205_05766.fig3b_kdvSol1_4_isKdVLocalSol`: parameter sanity checks for
  Figures 1–3.
- `Papers.arxiv_2205_05766.erratum_eq2_2_counterexample`,
  `Papers.arxiv_2205_05766.erratum_eq2_11_counterexample`,
  `Papers.arxiv_2205_05766.erratum_case3_system_counterexample`, and
  `Papers.arxiv_2205_05766.erratum_eq3_12_counterexample`: concrete counterexamples documenting
  the four typographical discrepancies in `arXiv:2205.05766v1`.

## Source correspondence

- `SD39.tex` (`arXiv:2205.05766v1`), Section 3, lines 260–269 (Family (1)), lines 309–322
  (Family (2)), lines 364–389 (Family (3) and Figure 1), and lines 441–485 (Family (4) and
  Figures 2–3), plus Section 2 lines 94 and 140 and Section 3 lines 335–343 and 434.
-/

public noncomputable section

namespace Papers.arxiv_2205_05766

/-! ### Auxiliary denominator and smooth-extension helpers -/

private lemma sech_pq_nonzero {p q : ℝ} (hpq : p * q < 0) (ξ : ℝ) :
    p * q + 12 * degenerateWeierstrassSech (-p * q) ξ ≠ 0 := by
  simp only [degenerateWeierstrassSech_apply]
  have hC : Real.cosh (Real.sqrt (-p * q) / 2 * ξ) ≠ 0 := (Real.cosh_pos _).ne'
  have h1 : p * q + 12 * (-p * q / 12 - -p * q / 4 *
      (1 / Real.cosh (Real.sqrt (-p * q) / 2 * ξ)) ^ 2) =
      3 * p * q * (1 / Real.cosh (Real.sqrt (-p * q) / 2 * ξ)) ^ 2 := by ring
  rw [h1]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (left_ne_zero_of_mul hpq.ne))
      (right_ne_zero_of_mul hpq.ne))
    (pow_ne_zero 2 (one_div_ne_zero hC))

private lemma csch_pq_nonzero {p q : ℝ} (hpq : p * q < 0) {ξ : ℝ}
    (hS : Real.sinh (Real.sqrt (-p * q) / 2 * ξ) ≠ 0) :
    p * q + 12 * degenerateWeierstrassCsch (-p * q) ξ ≠ 0 := by
  simp only [degenerateWeierstrassCsch_apply]
  have h1 : p * q + 12 * (-p * q / 12 + -p * q / 4 *
      (1 / Real.sinh (Real.sqrt (-p * q) / 2 * ξ)) ^ 2) =
      -3 * p * q * (1 / Real.sinh (Real.sqrt (-p * q) / 2 * ξ)) ^ 2 := by ring
  rw [h1]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (left_ne_zero_of_mul hpq.ne))
      (right_ne_zero_of_mul hpq.ne))
    (pow_ne_zero 2 (one_div_ne_zero hS))

private lemma csch_val_nonzero {p q : ℝ} (hpq : p * q < 0) {ξ : ℝ}
    (hS : Real.sinh (Real.sqrt (-p * q) / 2 * ξ) ≠ 0) :
    degenerateWeierstrassCsch (-p * q) ξ ≠ 0 := by
  have hθ : 0 < -p * q := by linarith
  simp only [degenerateWeierstrassCsch_apply]
  have hS2 : Real.sinh (Real.sqrt (-p * q) / 2 * ξ) ^ 2 ≠ 0 := pow_ne_zero 2 hS
  have hS3 : Real.sinh (Real.sqrt (-p * q) / 2 * ξ) ^ 2 + 3 ≠ 0 := by positivity
  intro h0
  have h1 : (-p * q / 12 + -p * q / 4 *
      (1 / Real.sinh (Real.sqrt (-p * q) / 2 * ξ)) ^ 2) *
      (12 * Real.sinh (Real.sqrt (-p * q) / 2 * ξ) ^ 2) = 0 := by rw [h0]; ring
  have h2 : (-p * q / 12 + -p * q / 4 *
      (1 / Real.sinh (Real.sqrt (-p * q) / 2 * ξ)) ^ 2) *
      (12 * Real.sinh (Real.sqrt (-p * q) / 2 * ξ) ^ 2) =
      -p * q * (Real.sinh (Real.sqrt (-p * q) / 2 * ξ) ^ 2 + 3) := by
    rw [div_pow, one_pow]
    generalize hX : Real.sinh (Real.sqrt (-p * q) / 2 * ξ) ^ 2 = X at hS2 ⊢
    field_simp; ring
  rw [h2] at h1
  exact mul_ne_zero hθ.ne' hS3 h1

private lemma isKdVTravelingODE_of_slice {ω : ℝ} {U : ℝ → ℝ} {S₀ : Set ℝ}
    (hsol : IsKdVLocalSol (fun x t ↦ U (x - ω * t)) {pt : ℝ × ℝ | pt.1 - ω * pt.2 ∈ S₀}) :
    IsKdVTravelingODE ω U S₀ := by
  rw [isKdVTravelingODE_iff]
  intro ξ hξ
  have hmem : (ξ, (0 : ℝ)) ∈ {pt : ℝ × ℝ | pt.1 - ω * pt.2 ∈ S₀} := by simpa using hξ
  obtain ⟨ut, ux, uxx, uxxx, hut, hux, huxx, huxxx, hpde⟩ :=
    isKdVLocalSol_iff.mp hsol (ξ, 0) hmem
  dsimp only at hut hux huxx huxxx hpde
  simp only [mul_zero, sub_zero] at hux huxx huxxx hpde
  have ht_lin : HasDerivAt (fun t : ℝ ↦ ξ - ω * t) (-ω) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul ω).const_sub ξ).congr_deriv (by ring)
  have hux' : HasDerivAt U ux (ξ - ω * 0) := by simpa using hux
  have hut_eq : ut = -ω * ux := by
    have h := hut.unique (hux'.comp (0 : ℝ) ht_lin)
    linarith
  refine ⟨ux, uxx, uxxx, hux, huxx, huxxx, ?_⟩
  rw [hut_eq] at hpde
  linarith

private lemma isKdVLocalSol_traveling_extend_zero {ω : ℝ} {U : ℝ → ℝ} {V : ℝ → ℝ → ℝ}
    {S : Set ℝ} (hS : IsOpen S) (hU : ContDiffOn ℝ ⊤ U S)
    (heq : ∀ x t : ℝ, x - ω * t ∈ S \ {0} → U (x - ω * t) = V x t)
    (hV : IsKdVLocalSol V {pt : ℝ × ℝ | pt.1 - ω * pt.2 ∈ S \ {0}}) :
    IsKdVLocalSol (fun x t ↦ U (x - ω * t)) {pt : ℝ × ℝ | pt.1 - ω * pt.2 ∈ S} := by
  let S₀ : Set ℝ := S \ {0}
  have hS₀ : IsOpen S₀ := hS.sdiff isClosed_singleton
  have hU_sol0 : IsKdVLocalSol (fun x t ↦ U (x - ω * t))
      {pt : ℝ × ℝ | pt.1 - ω * pt.2 ∈ S₀} := by
    rw [isKdVLocalSol_iff]
    intro pt hpt
    have hopenΩ : IsOpen {qpt : ℝ × ℝ | qpt.1 - ω * qpt.2 ∈ S₀} :=
      hS₀.preimage (continuous_fst.sub (continuous_const.mul continuous_snd))
    have hev : (fun qpt : ℝ × ℝ ↦ U (qpt.1 - ω * qpt.2)) =ᶠ[nhds pt]
        fun qpt : ℝ × ℝ ↦ V qpt.1 qpt.2 := by
      filter_upwards [hopenΩ.mem_nhds hpt] with qpt hqpt
      exact heq qpt.1 qpt.2 hqpt
    obtain ⟨ut, ux, uxx, uxxx, hut, hux, huxx, huxxx, hpde⟩ := isKdVLocalSol_iff.mp hV pt hpt
    have hev_t := hev.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
    have hev_x := hev.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
    refine ⟨ut, ux, uxx, uxxx, ?_, ?_, ?_, ?_, ?_⟩
    · exact hut.congr_of_eventuallyEq hev_t
    · exact hux.congr_of_eventuallyEq hev_x
    · exact huxx.congr_of_eventuallyEq hev_x.deriv
    · exact huxxx.congr_of_eventuallyEq hev_x.deriv.deriv
    · have hpt_eq : U (pt.1 - ω * pt.2) = V pt.1 pt.2 := hev.eq_of_nhds
      rw [hpt_eq]; exact hpde
  have hode0 := isKdVTravelingODE_of_slice hU_sol0
  have hU1 : ContDiffOn ℝ ⊤ (deriv U) S := hU.deriv_of_isOpen hS le_top
  have hU2 : ContDiffOn ℝ ⊤ (deriv (deriv U)) S := hU1.deriv_of_isOpen hS le_top
  have hU3 : ContDiffOn ℝ ⊤ (deriv (deriv (deriv U))) S := hU2.deriv_of_isOpen hS le_top
  have hode : IsKdVTravelingODE ω U S := by
    rw [isKdVTravelingODE_iff]
    intro ξ hξ
    by_cases hξ0 : ξ = 0
    · subst hξ0
      have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
      have hd1 : HasDerivAt U (deriv U 0) 0 :=
        (hU.differentiableOn htop 0 hξ).differentiableAt (hS.mem_nhds hξ) |>.hasDerivAt
      have hd2 : HasDerivAt (deriv U) (deriv (deriv U) 0) 0 :=
        (hU1.differentiableOn htop 0 hξ).differentiableAt (hS.mem_nhds hξ) |>.hasDerivAt
      have hd3 : HasDerivAt (deriv (deriv U)) (deriv (deriv (deriv U)) 0) 0 :=
        (hU2.differentiableOn htop 0 hξ).differentiableAt (hS.mem_nhds hξ) |>.hasDerivAt
      refine ⟨deriv U 0, deriv (deriv U) 0, deriv (deriv (deriv U)) 0, hd1, hd2, hd3, ?_⟩
      let φ : ℝ → ℝ := fun x ↦ -ω * deriv U x + 6 * U x * deriv U x + deriv (deriv (deriv U)) x
      have hφ_cont : ContinuousAt φ 0 := by
        have hc0 := (hU.continuousOn 0 hξ).continuousAt (hS.mem_nhds hξ)
        have hc1 := (hU1.continuousOn 0 hξ).continuousAt (hS.mem_nhds hξ)
        have hc3 := (hU3.continuousOn 0 hξ).continuousAt (hS.mem_nhds hξ)
        exact ((continuousAt_const.mul hc1).add ((continuousAt_const.mul hc0).mul hc1)).add hc3
      have hev : φ =ᶠ[nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ)] 0 := by
        filter_upwards [inter_mem_nhdsWithin _ (hS.mem_nhds hξ)] with x hx
        obtain ⟨u1, u2, u3, h1, _, h3, heq'⟩ := isKdVTravelingODE_iff.mp hode0 x ⟨hx.2, hx.1⟩
        dsimp only [φ, Pi.zero_apply]
        rw [h1.deriv, h3.deriv]
        exact heq'
      exact tendsto_nhds_unique hφ_cont.continuousWithinAt.tendsto
        (tendsto_const_nhds.congr' hev.symm)
    · exact isKdVTravelingODE_iff.mp hode0 ξ ⟨hξ, hξ0⟩
  exact isKdVLocalSol_of_travelingWave hS hode

/-! ### Family (1) KdV solutions (`SD39.tex` lines 263–268) -/

/-- Family (1) hyperbolic secant solitary-wave KdV solution ($u_1^{(1)}$, $q p < 0$). -/
def kdvSol1_1 (p q ω x t : ℝ) : ℝ :=
  (q * p + ω) / 6 - q * p / 2 * (1 / Real.cosh (Real.sqrt (-q * p) / 2 * (x - ω * t))) ^ 2

/-- Definitional equation for `kdvSol1_1`. -/
lemma kdvSol1_1_def (p q ω : ℝ) :
    kdvSol1_1 p q ω = fun x t ↦
      (q * p + ω) / 6 - q * p / 2 * (1 / Real.cosh (Real.sqrt (-q * p) / 2 * (x - ω * t))) ^ 2 := by
  unfold kdvSol1_1; rfl

/-- Evaluation lemma for `kdvSol1_1`. -/
@[simp] lemma kdvSol1_1_apply (p q ω x t : ℝ) :
    kdvSol1_1 p q ω x t =
      (q * p + ω) / 6 - q * p / 2 * (1 / Real.cosh (Real.sqrt (-q * p) / 2 * (x - ω * t))) ^ 2 := by
  unfold kdvSol1_1; rfl

/-- `kdvSol1_1` coincides with `kdvWeierstrassSol1` applied to
`degenerateWeierstrassSech (-p * q)`. -/
theorem kdvSol1_1_eq_weierstrass (p q ω x t : ℝ) :
    kdvSol1_1 p q ω x t =
      kdvWeierstrassSol1 ω (degenerateWeierstrassSech (-p * q)) x t := by
  simp only [kdvSol1_1_apply, kdvWeierstrassSol1_apply, degenerateWeierstrassSech_apply]
  have hneg : -p * q = -q * p := by ring
  rw [hneg]; ring

/-- Verification that `kdvSol1_1` solves the KdV PDE on $\mathbb{R} \times \mathbb{R}$ when
$q p < 0$. -/
theorem kdvSol1_1_isKdVLocalSol {p q ω : ℝ} (hpq : q * p < 0) :
    IsKdVLocalSol (kdvSol1_1 p q ω) Set.univ := by
  have hpq' : p * q < 0 := by linarith
  have hW := kdvWeierstrassSol1_isKdVLocalSol (ω := ω) (left_ne_zero_of_mul hpq'.ne) isOpen_univ
    (isWeierstrassODE_weierstrassPQ_degenerateWeierstrassSech hpq')
    (fun ξ _ ↦ sech_pq_nonzero hpq' ξ)
  have hfun : kdvSol1_1 p q ω = kdvWeierstrassSol1 ω (degenerateWeierstrassSech (-p * q)) := by
    ext x t; exact kdvSol1_1_eq_weierstrass p q ω x t
  rw [hfun]; simpa using hW

/-- Family (1) hyperbolic cosecant singular solitary-wave KdV solution ($u_2^{(1)}$, $q p < 0$). -/
def kdvSol1_2 (p q ω x t : ℝ) : ℝ :=
  (q * p + ω) / 6 + q * p / 2 * (1 / Real.sinh (Real.sqrt (-q * p) / 2 * (x - ω * t))) ^ 2

/-- Definitional equation for `kdvSol1_2`. -/
lemma kdvSol1_2_def (p q ω : ℝ) :
    kdvSol1_2 p q ω = fun x t ↦
      (q * p + ω) / 6 + q * p / 2 * (1 / Real.sinh (Real.sqrt (-q * p) / 2 * (x - ω * t))) ^ 2 := by
  unfold kdvSol1_2; rfl

/-- Evaluation lemma for `kdvSol1_2`. -/
@[simp] lemma kdvSol1_2_apply (p q ω x t : ℝ) :
    kdvSol1_2 p q ω x t =
      (q * p + ω) / 6 + q * p / 2 * (1 / Real.sinh (Real.sqrt (-q * p) / 2 * (x - ω * t))) ^ 2 := by
  unfold kdvSol1_2; rfl

/-- `kdvSol1_2` coincides with `kdvWeierstrassSol1` applied to
`degenerateWeierstrassCsch (-p * q)`. -/
theorem kdvSol1_2_eq_weierstrass (p q ω x t : ℝ) :
    kdvSol1_2 p q ω x t =
      kdvWeierstrassSol1 ω (degenerateWeierstrassCsch (-p * q)) x t := by
  simp only [kdvSol1_2_apply, kdvWeierstrassSol1_apply, degenerateWeierstrassCsch_apply]
  have hneg : -p * q = -q * p := by ring
  rw [hneg]; ring

/-- Verification that `kdvSol1_2` solves the KdV PDE away from the blow-up locus when $q p < 0$. -/
theorem kdvSol1_2_isKdVLocalSol {p q ω : ℝ} (hpq : q * p < 0) :
    IsKdVLocalSol (kdvSol1_2 p q ω)
      {pt : ℝ × ℝ | Real.sinh (Real.sqrt (-q * p) / 2 * (pt.1 - ω * pt.2)) ≠ 0} := by
  have hpq' : p * q < 0 := by linarith
  have hneg : -p * q = -q * p := by ring
  have hopen : IsOpen {ξ : ℝ | Real.sinh (Real.sqrt (-p * q) / 2 * ξ) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sinh.comp (continuous_const.mul continuous_id))
  have hW := kdvWeierstrassSol1_isKdVLocalSol (ω := ω) (left_ne_zero_of_mul hpq'.ne) hopen
    (isWeierstrassODE_weierstrassPQ_degenerateWeierstrassCsch hpq')
    (fun _ hξ ↦ csch_pq_nonzero hpq' hξ)
  have hfun : kdvSol1_2 p q ω = kdvWeierstrassSol1 ω (degenerateWeierstrassCsch (-p * q)) := by
    ext x t; exact kdvSol1_2_eq_weierstrass p q ω x t
  rw [hfun, ← hneg]; exact hW

/-- Family (1) trigonometric secant periodic KdV solution ($u_3^{(1)}$, $q p > 0$). -/
def kdvSol1_3 (p q ω x t : ℝ) : ℝ :=
  (q * p + ω) / 6 - q * p / 2 * (1 / Real.cos (Real.sqrt (q * p) / 2 * (x - ω * t))) ^ 2

/-- Definitional equation for `kdvSol1_3`. -/
lemma kdvSol1_3_def (p q ω : ℝ) :
    kdvSol1_3 p q ω = fun x t ↦
      (q * p + ω) / 6 - q * p / 2 * (1 / Real.cos (Real.sqrt (q * p) / 2 * (x - ω * t))) ^ 2 := by
  unfold kdvSol1_3; rfl

/-- Evaluation lemma for `kdvSol1_3`. -/
@[simp] lemma kdvSol1_3_apply (p q ω x t : ℝ) :
    kdvSol1_3 p q ω x t =
      (q * p + ω) / 6 - q * p / 2 * (1 / Real.cos (Real.sqrt (q * p) / 2 * (x - ω * t))) ^ 2 := by
  unfold kdvSol1_3; rfl

/-- `kdvSol1_3` coincides with `kdvWeierstrassSol1` applied to
`degenerateWeierstrassSec (-p * q)`. -/
theorem kdvSol1_3_eq_weierstrass (p q ω x t : ℝ) :
    kdvSol1_3 p q ω x t =
      kdvWeierstrassSol1 ω (degenerateWeierstrassSec (-p * q)) x t := by
  simp only [kdvSol1_3_apply, kdvWeierstrassSol1_apply, degenerateWeierstrassSec_apply]
  have hneg : -(-p * q) = q * p := by ring
  rw [hneg]; ring

/-- Verification that `kdvSol1_3` solves the KdV PDE away from the zeros of $\cos$ when
$q p > 0$. -/
theorem kdvSol1_3_isKdVLocalSol {p q ω : ℝ} (hpq : 0 < q * p) :
    IsKdVLocalSol (kdvSol1_3 p q ω)
      {pt : ℝ × ℝ | Real.cos (Real.sqrt (q * p) / 2 * (pt.1 - ω * pt.2)) ≠ 0} := by
  have hpq' : 0 < p * q := by linarith
  have hcomm : p * q = q * p := by ring
  have hopen : IsOpen {ξ : ℝ | Real.cos (Real.sqrt (p * q) / 2 * ξ) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hden : ∀ ξ ∈ {ξ : ℝ | Real.cos (Real.sqrt (p * q) / 2 * ξ) ≠ 0},
      p * q + 12 * degenerateWeierstrassSec (-p * q) ξ ≠ 0 := by
    intro ξ hξ
    simp only [degenerateWeierstrassSec_apply]
    have hneg : -(-p * q) = p * q := by ring
    rw [hneg]
    have h1 : p * q + 12 * (-p * q / 12 - -p * q / 4 *
        (1 / Real.cos (Real.sqrt (p * q) / 2 * ξ)) ^ 2) =
        3 * p * q * (1 / Real.cos (Real.sqrt (p * q) / 2 * ξ)) ^ 2 := by ring
    rw [h1]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (left_ne_zero_of_mul hpq'.ne'))
        (right_ne_zero_of_mul hpq'.ne'))
      (pow_ne_zero 2 (one_div_ne_zero hξ))
  have hW := kdvWeierstrassSol1_isKdVLocalSol (ω := ω) (left_ne_zero_of_mul hpq'.ne') hopen
    (isWeierstrassODE_weierstrassPQ_degenerateWeierstrassSec hpq') hden
  have hfun : kdvSol1_3 p q ω = kdvWeierstrassSol1 ω (degenerateWeierstrassSec (-p * q)) := by
    ext x t; exact kdvSol1_3_eq_weierstrass p q ω x t
  rw [hfun, ← hcomm]; exact hW

/-- Family (1) trigonometric cosecant periodic KdV solution ($u_4^{(1)}$, $q p > 0$). -/
def kdvSol1_4 (p q ω x t : ℝ) : ℝ :=
  (q * p + ω) / 6 - q * p / 2 * (1 / Real.sin (Real.sqrt (q * p) / 2 * (x - ω * t))) ^ 2

/-- Definitional equation for `kdvSol1_4`. -/
lemma kdvSol1_4_def (p q ω : ℝ) :
    kdvSol1_4 p q ω = fun x t ↦
      (q * p + ω) / 6 - q * p / 2 * (1 / Real.sin (Real.sqrt (q * p) / 2 * (x - ω * t))) ^ 2 := by
  unfold kdvSol1_4; rfl

/-- Evaluation lemma for `kdvSol1_4`. -/
@[simp] lemma kdvSol1_4_apply (p q ω x t : ℝ) :
    kdvSol1_4 p q ω x t =
      (q * p + ω) / 6 - q * p / 2 * (1 / Real.sin (Real.sqrt (q * p) / 2 * (x - ω * t))) ^ 2 := by
  unfold kdvSol1_4; rfl

/-- `kdvSol1_4` coincides with `kdvWeierstrassSol1` applied to
`degenerateWeierstrassCsc (-p * q)`. -/
theorem kdvSol1_4_eq_weierstrass (p q ω x t : ℝ) :
    kdvSol1_4 p q ω x t =
      kdvWeierstrassSol1 ω (degenerateWeierstrassCsc (-p * q)) x t := by
  simp only [kdvSol1_4_apply, kdvWeierstrassSol1_apply, degenerateWeierstrassCsc_apply]
  have hneg : -(-p * q) = q * p := by ring
  rw [hneg]; ring

/-- Verification that `kdvSol1_4` solves the KdV PDE away from the zeros of $\sin$ when
$q p > 0$. -/
theorem kdvSol1_4_isKdVLocalSol {p q ω : ℝ} (hpq : 0 < q * p) :
    IsKdVLocalSol (kdvSol1_4 p q ω)
      {pt : ℝ × ℝ | Real.sin (Real.sqrt (q * p) / 2 * (pt.1 - ω * pt.2)) ≠ 0} := by
  have hpq' : 0 < p * q := by linarith
  have hcomm : p * q = q * p := by ring
  have hopen : IsOpen {ξ : ℝ | Real.sin (Real.sqrt (p * q) / 2 * ξ) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hden : ∀ ξ ∈ {ξ : ℝ | Real.sin (Real.sqrt (p * q) / 2 * ξ) ≠ 0},
      p * q + 12 * degenerateWeierstrassCsc (-p * q) ξ ≠ 0 := by
    intro ξ hξ
    simp only [degenerateWeierstrassCsc_apply]
    have hneg : -(-p * q) = p * q := by ring
    rw [hneg]
    have h1 : p * q + 12 * (-p * q / 12 - -p * q / 4 *
        (1 / Real.sin (Real.sqrt (p * q) / 2 * ξ)) ^ 2) =
        3 * p * q * (1 / Real.sin (Real.sqrt (p * q) / 2 * ξ)) ^ 2 := by ring
    rw [h1]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (left_ne_zero_of_mul hpq'.ne'))
        (right_ne_zero_of_mul hpq'.ne'))
      (pow_ne_zero 2 (one_div_ne_zero hξ))
  have hW := kdvWeierstrassSol1_isKdVLocalSol (ω := ω) (left_ne_zero_of_mul hpq'.ne') hopen
    (isWeierstrassODE_weierstrassPQ_degenerateWeierstrassCsc hpq') hden
  have hfun : kdvSol1_4 p q ω = kdvWeierstrassSol1 ω (degenerateWeierstrassCsc (-p * q)) := by
    ext x t; exact kdvSol1_4_eq_weierstrass p q ω x t
  rw [hfun, ← hcomm]; exact hW

/-! ### Family (2) KdV solutions (`SD39.tex` lines 314–321) -/

/-- Family (2) singular solitary-wave-like KdV solution ($u_1^{(2)}$, $p q < 0$). -/
def kdvSol2_1 (p q ω ε x t : ℝ) : ℝ :=
  let η := 1 / 2 * Real.sqrt (-p * q) * (x - ω * t)
  ((p * q + ω) * Real.cosh η ^ 4 + 3 * (3 * p * q - 2 * ω) * Real.cosh η ^ 2 -
    6 * Real.sqrt 6 * ε * p * q * Real.sinh η * Real.cosh η + 9 * ω) /
    (6 * (Real.cosh η ^ 2 - 3) ^ 2)

/-- Definitional equation for `kdvSol2_1`. -/
lemma kdvSol2_1_def (p q ω ε : ℝ) :
    kdvSol2_1 p q ω ε = fun x t ↦
      let η := 1 / 2 * Real.sqrt (-p * q) * (x - ω * t)
      ((p * q + ω) * Real.cosh η ^ 4 + 3 * (3 * p * q - 2 * ω) * Real.cosh η ^ 2 -
        6 * Real.sqrt 6 * ε * p * q * Real.sinh η * Real.cosh η + 9 * ω) /
        (6 * (Real.cosh η ^ 2 - 3) ^ 2) := by
  unfold kdvSol2_1; rfl

/-- Evaluation lemma for `kdvSol2_1`. -/
@[simp] lemma kdvSol2_1_apply (p q ω ε x t : ℝ) :
    kdvSol2_1 p q ω ε x t =
      let η := 1 / 2 * Real.sqrt (-p * q) * (x - ω * t)
      ((p * q + ω) * Real.cosh η ^ 4 + 3 * (3 * p * q - 2 * ω) * Real.cosh η ^ 2 -
        6 * Real.sqrt 6 * ε * p * q * Real.sinh η * Real.cosh η + 9 * ω) /
        (6 * (Real.cosh η ^ 2 - 3) ^ 2) := by
  unfold kdvSol2_1; rfl

/-- `kdvSol2_1` agrees with `kdvWeierstrassSol2` applied to `degenerateWeierstrassSech (-p * q)`. -/
theorem kdvSol2_1_eq_weierstrass {p q : ℝ} (hpq : p * q < 0) (ω ε x t : ℝ) :
    kdvSol2_1 p q ω ε x t =
      kdvWeierstrassSol2 p q ω ε
        (degenerateWeierstrassSech (-p * q)) (deriv (degenerateWeierstrassSech (-p * q))) x t := by
  have hθ : 0 < -p * q := by linarith
  have hsq : Real.sqrt (-p * q) ^ 2 = -p * q := Real.sq_sqrt hθ.le
  have hsqrt6 : Real.sqrt (-6 * p * q) = Real.sqrt 6 * Real.sqrt (-p * q) := by
    have h1 : -6 * p * q = 6 * (-p * q) := by ring
    rw [h1, Real.sqrt_mul (by norm_num)]
  simp only [kdvSol2_1_apply, kdvWeierstrassSol2_apply, degenerateWeierstrassSech_apply,
    deriv_degenerateWeierstrassSech hθ]
  have harg : Real.sqrt (-p * q) / 2 * (x - ω * t) = 1 / 2 * Real.sqrt (-p * q) * (x - ω * t) := by
    ring
  rw [harg, hsqrt6]
  have hCne : Real.cosh (1 / 2 * Real.sqrt (-p * q) * (x - ω * t)) ≠ 0 := (Real.cosh_pos _).ne'
  generalize hC : Real.cosh (1 / 2 * Real.sqrt (-p * q) * (x - ω * t)) = C at hCne ⊢
  generalize hS : Real.sinh (1 / 2 * Real.sqrt (-p * q) * (x - ω * t)) = S
  by_cases hC3 : C ^ 2 - 3 = 0
  · have hw0 : -(p * q) / 12 - -(p * q) / 4 * (C ^ 2)⁻¹ = 0 := by
      have hC2 : C ^ 2 = 3 := by linear_combination hC3
      rw [hC2]; field_simp; ring
    simp [hC3, hw0]
  · have hwne : -p * q / 12 - -p * q / 4 * (1 / C) ^ 2 ≠ 0 := by
      intro h0; apply hC3
      have h1 : (-p * q / 12 - -p * q / 4 * (1 / C) ^ 2) * (12 * C ^ 2) = 0 := by rw [h0]; ring
      have h2 : (-p * q / 12 - -p * q / 4 * (1 / C) ^ 2) * (12 * C ^ 2) =
          -p * q * (C ^ 2 - 3) := by field_simp; ring
      rw [h2] at h1
      exact (mul_eq_zero.mp h1).resolve_left hθ.ne'
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hC3))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hwne))]
    have hr : Real.sqrt (-p * q) * Real.sqrt (-p * q) = -p * q := by
      calc Real.sqrt (-p * q) * Real.sqrt (-p * q) = Real.sqrt (-p * q) ^ 2 := by ring
        _ = -p * q := hsq
    have hsplit : 6 * ε * (Real.sqrt 6 * Real.sqrt (-p * q)) *
        (-p * q * Real.sqrt (-p * q) / 4 * (S / C ^ 3)) =
        6 * ε * Real.sqrt 6 * (Real.sqrt (-p * q) * Real.sqrt (-p * q)) *
          (-p * q / 4 * (S / C ^ 3)) := by ring
    rw [hsplit, hr]; field_simp; ring

/-- Verification that `kdvSol2_1` solves the KdV PDE away from $\cosh^2\eta = 3$ when $p q < 0$
and $\varepsilon^2 = 1$. -/
theorem kdvSol2_1_isKdVLocalSol {p q ω ε : ℝ} (hpq : p * q < 0) (hε : ε ^ 2 = 1) :
    IsKdVLocalSol (kdvSol2_1 p q ω ε)
      {pt : ℝ × ℝ | Real.cosh (1 / 2 * Real.sqrt (-p * q) * (pt.1 - ω * pt.2)) ^ 2 ≠ 3} := by
  have hθ : 0 < -p * q := by linarith
  have harg : ∀ ξ : ℝ,
      Real.sqrt (-p * q) / 2 * ξ = 1 / 2 * Real.sqrt (-p * q) * ξ := fun ξ ↦ by ring
  have hopen : IsOpen {ξ : ℝ | Real.cosh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 2 ≠ 3} :=
    isOpen_ne.preimage ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
  have hw0 : ∀ ξ ∈ {ξ : ℝ | Real.cosh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 2 ≠ 3},
      degenerateWeierstrassSech (-p * q) ξ ≠ 0 := by
    intro ξ hξ
    simp only [Set.mem_ofPred_eq] at hξ
    simp only [degenerateWeierstrassSech_apply, harg]
    have hCne : Real.cosh (1 / 2 * Real.sqrt (-p * q) * ξ) ≠ 0 := (Real.cosh_pos _).ne'
    have hC3 : Real.cosh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 2 - 3 ≠ 0 := sub_ne_zero.mpr hξ
    intro h0
    have h1 : (-p * q / 12 - -p * q / 4 *
        (1 / Real.cosh (1 / 2 * Real.sqrt (-p * q) * ξ)) ^ 2) *
        (12 * Real.cosh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 2) = 0 := by rw [h0]; ring
    have h2 : (-p * q / 12 - -p * q / 4 *
        (1 / Real.cosh (1 / 2 * Real.sqrt (-p * q) * ξ)) ^ 2) *
        (12 * Real.cosh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 2) =
        -p * q * (Real.cosh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 2 - 3) := by field_simp; ring
    rw [h2] at h1
    exact mul_ne_zero hθ.ne' hC3 h1
  have hW := kdvWeierstrassSol2_isKdVLocalSol (ω := ω) hpq hε hopen
    (isWeierstrassODE_iff.mpr fun ξ _ ↦
      isWeierstrassODE_iff.mp (isWeierstrassODE_weierstrassPQ_degenerateWeierstrassSech hpq)
        ξ (Set.mem_univ ξ))
    hw0 (fun ξ _ ↦ by rw [mul_comm q p]; exact sech_pq_nonzero hpq ξ)
  have hfun : kdvSol2_1 p q ω ε =
      kdvWeierstrassSol2 p q ω ε
        (degenerateWeierstrassSech (-p * q)) (deriv (degenerateWeierstrassSech (-p * q))) := by
    ext x t; exact kdvSol2_1_eq_weierstrass hpq ω ε x t
  rw [hfun]; exact hW

/-- Family (2) smooth solitary-wave KdV solution ($u_2^{(2)}$, $p q < 0$). -/
def kdvSol2_2 (p q ω ε x t : ℝ) : ℝ :=
  let η := 1 / 2 * Real.sqrt (-p * q) * (x - ω * t)
  ((p * q + ω) * Real.sinh η ^ 4 - 3 * (3 * p * q - 2 * ω) * Real.sinh η ^ 2 +
    6 * Real.sqrt 6 * ε * p * q * Real.sinh η * Real.cosh η + 9 * ω) /
    (6 * (Real.sinh η ^ 2 + 3) ^ 2)

/-- Definitional equation for `kdvSol2_2`. -/
lemma kdvSol2_2_def (p q ω ε : ℝ) :
    kdvSol2_2 p q ω ε = fun x t ↦
      let η := 1 / 2 * Real.sqrt (-p * q) * (x - ω * t)
      ((p * q + ω) * Real.sinh η ^ 4 - 3 * (3 * p * q - 2 * ω) * Real.sinh η ^ 2 +
        6 * Real.sqrt 6 * ε * p * q * Real.sinh η * Real.cosh η + 9 * ω) /
        (6 * (Real.sinh η ^ 2 + 3) ^ 2) := by
  unfold kdvSol2_2; rfl

/-- Evaluation lemma for `kdvSol2_2`. -/
@[simp] lemma kdvSol2_2_apply (p q ω ε x t : ℝ) :
    kdvSol2_2 p q ω ε x t =
      let η := 1 / 2 * Real.sqrt (-p * q) * (x - ω * t)
      ((p * q + ω) * Real.sinh η ^ 4 - 3 * (3 * p * q - 2 * ω) * Real.sinh η ^ 2 +
        6 * Real.sqrt 6 * ε * p * q * Real.sinh η * Real.cosh η + 9 * ω) /
        (6 * (Real.sinh η ^ 2 + 3) ^ 2) := by
  unfold kdvSol2_2; rfl

/-- Away from $\sinh\eta = 0$, `kdvSol2_2` agrees with `kdvWeierstrassSol2` applied to
`degenerateWeierstrassCsch (-p * q)`. -/
theorem kdvSol2_2_eq_weierstrass_of_sinh_ne {p q : ℝ} (hpq : p * q < 0) (ω ε x t : ℝ)
    (hsinh : Real.sinh (1 / 2 * Real.sqrt (-p * q) * (x - ω * t)) ≠ 0) :
    kdvSol2_2 p q ω ε x t =
      kdvWeierstrassSol2 p q ω ε
        (degenerateWeierstrassCsch (-p * q)) (deriv (degenerateWeierstrassCsch (-p * q))) x t := by
  have hθ : 0 < -p * q := by linarith
  have hsq : Real.sqrt (-p * q) ^ 2 = -p * q := Real.sq_sqrt hθ.le
  have hsqrt6 : Real.sqrt (-6 * p * q) = Real.sqrt 6 * Real.sqrt (-p * q) := by
    have h1 : -6 * p * q = 6 * (-p * q) := by ring
    rw [h1, Real.sqrt_mul (by norm_num)]
  have harg : Real.sqrt (-p * q) / 2 * (x - ω * t) = 1 / 2 * Real.sqrt (-p * q) * (x - ω * t) := by
    ring
  have hsinh' : Real.sinh (Real.sqrt (-p * q) / 2 * (x - ω * t)) ≠ 0 := by rwa [harg]
  have hwne : degenerateWeierstrassCsch (-p * q) (x - ω * t) ≠ 0 := csch_val_nonzero hpq hsinh'
  simp only [degenerateWeierstrassCsch_apply] at hwne
  simp only [kdvSol2_2_apply, kdvWeierstrassSol2_apply, degenerateWeierstrassCsch_apply,
    deriv_degenerateWeierstrassCsch hθ hsinh']
  rw [harg] at hwne ⊢
  rw [hsqrt6]
  generalize hS : Real.sinh (1 / 2 * Real.sqrt (-p * q) * (x - ω * t)) = S at hsinh hwne ⊢
  generalize hC : Real.cosh (1 / 2 * Real.sqrt (-p * q) * (x - ω * t)) = C
  have hS3 : S ^ 2 + 3 ≠ 0 := by positivity
  rw [div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hS3))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hwne))]
  have hr : Real.sqrt (-p * q) * Real.sqrt (-p * q) = -p * q := by
    calc Real.sqrt (-p * q) * Real.sqrt (-p * q) = Real.sqrt (-p * q) ^ 2 := by ring
      _ = -p * q := hsq
  have hsplit : 6 * ε * (Real.sqrt 6 * Real.sqrt (-p * q)) *
      (-(-p * q * Real.sqrt (-p * q) / 4) * (C / S ^ 3)) =
      6 * ε * Real.sqrt 6 * (Real.sqrt (-p * q) * Real.sqrt (-p * q)) *
        (-(-p * q / 4) * (C / S ^ 3)) := by ring
  rw [hsplit, hr]; field_simp; ring

/-- Verification that `kdvSol2_2` solves the KdV PDE on $\mathbb{R} \times \mathbb{R}$ when
$p q < 0$ and $\varepsilon^2 = 1$ (since $\sinh^2\eta + 3 > 0$ everywhere). -/
theorem kdvSol2_2_isKdVLocalSol {p q ω ε : ℝ} (hpq : p * q < 0) (hε : ε ^ 2 = 1) :
    IsKdVLocalSol (kdvSol2_2 p q ω ε) Set.univ := by
  have hθ : 0 < -p * q := by linarith
  have hc_pos : 0 < 1 / 2 * Real.sqrt (-p * q) := by positivity
  have harg : ∀ ξ : ℝ,
      Real.sqrt (-p * q) / 2 * ξ = 1 / 2 * Real.sqrt (-p * q) * ξ := fun ξ ↦ by ring
  let S₀ : Set ℝ := Set.univ \ {0}
  have hS₀_open : IsOpen S₀ := isOpen_univ.sdiff isClosed_singleton
  have hS₀_sinh : ∀ ξ ∈ S₀, Real.sinh (Real.sqrt (-p * q) / 2 * ξ) ≠ 0 := by
    intro ξ hξ; rw [harg]; exact Real.sinh_ne_zero.mpr (mul_ne_zero hc_pos.ne' hξ.2)
  have hW := kdvWeierstrassSol2_isKdVLocalSol (ω := ω) hpq hε hS₀_open
    (isWeierstrassODE_iff.mpr fun ξ hξ ↦
      isWeierstrassODE_iff.mp (isWeierstrassODE_weierstrassPQ_degenerateWeierstrassCsch hpq)
        ξ (hS₀_sinh ξ hξ))
    (fun ξ hξ ↦ csch_val_nonzero hpq (hS₀_sinh ξ hξ))
    (fun ξ hξ ↦ by rw [mul_comm q p]; exact csch_pq_nonzero hpq (hS₀_sinh ξ hξ))
  let U : ℝ → ℝ := fun ξ ↦
    let η := 1 / 2 * Real.sqrt (-p * q) * ξ
    ((p * q + ω) * Real.sinh η ^ 4 - 3 * (3 * p * q - 2 * ω) * Real.sinh η ^ 2 +
      6 * Real.sqrt 6 * ε * p * q * Real.sinh η * Real.cosh η + 9 * ω) /
      (6 * (Real.sinh η ^ 2 + 3) ^ 2)
  have hU_cd : ContDiff ℝ ⊤ U := by
    have hlin : ContDiff ℝ ⊤ (fun ξ : ℝ ↦ 1 / 2 * Real.sqrt (-p * q) * ξ) :=
      contDiff_const.mul contDiff_id
    have hs := Real.contDiff_sinh.comp hlin
    have hc := Real.contDiff_cosh.comp hlin
    have hnum : ContDiff ℝ ⊤ (fun ξ : ℝ ↦
        (p * q + ω) * Real.sinh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 4 -
        3 * (3 * p * q - 2 * ω) * Real.sinh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 2 +
        6 * Real.sqrt 6 * ε * p * q * Real.sinh (1 / 2 * Real.sqrt (-p * q) * ξ) *
          Real.cosh (1 / 2 * Real.sqrt (-p * q) * ξ) + 9 * ω) :=
      ((((contDiff_const.mul (hs.pow 4)).sub (contDiff_const.mul (hs.pow 2))).add
        ((contDiff_const.mul hs).mul hc)).add contDiff_const)
    have hden' : ContDiff ℝ ⊤ (fun ξ : ℝ ↦
        6 * (Real.sinh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 2 + 3) ^ 2) :=
      contDiff_const.mul ((hs.pow 2).add contDiff_const |>.pow 2)
    exact hnum.div hden' (fun ξ ↦ by positivity)
  have hext := isKdVLocalSol_traveling_extend_zero isOpen_univ hU_cd.contDiffOn
    (fun x t hxt ↦ by
      have hS := hS₀_sinh (x - ω * t) hxt
      rw [harg] at hS
      exact kdvSol2_2_eq_weierstrass_of_sinh_ne hpq ω ε x t hS) hW
  have hfun : kdvSol2_2 p q ω ε = fun x t ↦ U (x - ω * t) := by ext x t; rfl
  rw [hfun]; simpa using hext

/-! ### Family (3) KdV solutions and $q = -4$ specialization (`SD39.tex` lines 367–375) -/

/-- Family (3) hyperbolic cosecant singular solitary-wave KdV solution ($u_1^{(3)}$, $p > 0$). -/
def kdvSol3_1 (p ω x t : ℝ) : ℝ :=
  (ω - 4 * p) / 6 - 2 * p * (1 / Real.sinh (Real.sqrt p * (x - ω * t))) ^ 2

/-- Definitional equation for `kdvSol3_1`. -/
lemma kdvSol3_1_def (p ω : ℝ) :
    kdvSol3_1 p ω = fun x t ↦
      (ω - 4 * p) / 6 - 2 * p * (1 / Real.sinh (Real.sqrt p * (x - ω * t))) ^ 2 := by
  unfold kdvSol3_1; rfl

/-- Evaluation lemma for `kdvSol3_1`. -/
@[simp] lemma kdvSol3_1_apply (p ω x t : ℝ) :
    kdvSol3_1 p ω x t =
      (ω - 4 * p) / 6 - 2 * p * (1 / Real.sinh (Real.sqrt p * (x - ω * t))) ^ 2 := by
  unfold kdvSol3_1; rfl

/-- Specialization identity (`SD39.tex` line 373): $u_1^{(3)}$ equals $u_2^{(1)}$ at $q = -4$
when $p > 0$. -/
theorem kdvSol3_1_eq_kdvSol1_2 {p : ℝ} (_hp : 0 < p) (ω x t : ℝ) :
    kdvSol3_1 p ω x t = kdvSol1_2 p (-4) ω x t := by
  simp only [kdvSol3_1_apply, kdvSol1_2_apply]
  have hsq : Real.sqrt (-(-4) * p) / 2 = Real.sqrt p := by
    have h1 : -(-4) * p = 2 ^ 2 * p := by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  rw [hsq]; ring

/-- Verification that `kdvSol3_1` solves the KdV PDE away from the zeros of $\sinh$ when $p > 0$. -/
theorem kdvSol3_1_isKdVLocalSol {p ω : ℝ} (hp : 0 < p) :
    IsKdVLocalSol (kdvSol3_1 p ω)
      {pt : ℝ × ℝ | Real.sinh (Real.sqrt p * (pt.1 - ω * pt.2)) ≠ 0} := by
  have hpq : (-4 : ℝ) * p < 0 := by linarith
  have hsq : Real.sqrt (-(-4) * p) / 2 = Real.sqrt p := by
    have h1 : -(-4) * p = 2 ^ 2 * p := by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have hW := kdvSol1_2_isKdVLocalSol (ω := ω) hpq
  have hfun : kdvSol3_1 p ω = kdvSol1_2 p (-4) ω := by
    ext x t; exact kdvSol3_1_eq_kdvSol1_2 hp ω x t
  rw [hfun, ← hsq]; exact hW

/-- Family (3) hyperbolic secant solitary-wave KdV solution ($u_2^{(3)}$, $p > 0$). -/
def kdvSol3_2 (p ω x t : ℝ) : ℝ :=
  (ω - 4 * p) / 6 + 2 * p * (1 / Real.cosh (Real.sqrt p * (x - ω * t))) ^ 2

/-- Definitional equation for `kdvSol3_2`. -/
lemma kdvSol3_2_def (p ω : ℝ) :
    kdvSol3_2 p ω = fun x t ↦
      (ω - 4 * p) / 6 + 2 * p * (1 / Real.cosh (Real.sqrt p * (x - ω * t))) ^ 2 := by
  unfold kdvSol3_2; rfl

/-- Evaluation lemma for `kdvSol3_2`. -/
@[simp] lemma kdvSol3_2_apply (p ω x t : ℝ) :
    kdvSol3_2 p ω x t =
      (ω - 4 * p) / 6 + 2 * p * (1 / Real.cosh (Real.sqrt p * (x - ω * t))) ^ 2 := by
  unfold kdvSol3_2; rfl

/-- Specialization identity (`SD39.tex` line 373): $u_2^{(3)}$ equals $u_1^{(1)}$ at $q = -4$
when $p > 0$. -/
theorem kdvSol3_2_eq_kdvSol1_1 {p : ℝ} (_hp : 0 < p) (ω x t : ℝ) :
    kdvSol3_2 p ω x t = kdvSol1_1 p (-4) ω x t := by
  simp only [kdvSol3_2_apply, kdvSol1_1_apply]
  have hsq : Real.sqrt (-(-4) * p) / 2 = Real.sqrt p := by
    have h1 : -(-4) * p = 2 ^ 2 * p := by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  rw [hsq]; ring

/-- Verification that `kdvSol3_2` solves the KdV PDE on $\mathbb{R} \times \mathbb{R}$ when
$p > 0$. -/
theorem kdvSol3_2_isKdVLocalSol {p ω : ℝ} (hp : 0 < p) :
    IsKdVLocalSol (kdvSol3_2 p ω) Set.univ := by
  have hpq : (-4 : ℝ) * p < 0 := by linarith
  have hfun : kdvSol3_2 p ω = kdvSol1_1 p (-4) ω := by
    ext x t; exact kdvSol3_2_eq_kdvSol1_1 hp ω x t
  rw [hfun]; exact kdvSol1_1_isKdVLocalSol hpq

/-- Family (3) trigonometric cosecant periodic KdV solution ($u_3^{(3)}$, $p < 0$). -/
def kdvSol3_3 (p ω x t : ℝ) : ℝ :=
  (ω - 4 * p) / 6 + 2 * p * (1 / Real.sin (Real.sqrt (-p) * (x - ω * t))) ^ 2

/-- Definitional equation for `kdvSol3_3`. -/
lemma kdvSol3_3_def (p ω : ℝ) :
    kdvSol3_3 p ω = fun x t ↦
      (ω - 4 * p) / 6 + 2 * p * (1 / Real.sin (Real.sqrt (-p) * (x - ω * t))) ^ 2 := by
  unfold kdvSol3_3; rfl

/-- Evaluation lemma for `kdvSol3_3`. -/
@[simp] lemma kdvSol3_3_apply (p ω x t : ℝ) :
    kdvSol3_3 p ω x t =
      (ω - 4 * p) / 6 + 2 * p * (1 / Real.sin (Real.sqrt (-p) * (x - ω * t))) ^ 2 := by
  unfold kdvSol3_3; rfl

/-- Specialization identity (`SD39.tex` line 374): $u_3^{(3)}$ equals $u_4^{(1)}$ at $q = -4$
when $p < 0$. -/
theorem kdvSol3_3_eq_kdvSol1_4 {p : ℝ} (_hp : p < 0) (ω x t : ℝ) :
    kdvSol3_3 p ω x t = kdvSol1_4 p (-4) ω x t := by
  simp only [kdvSol3_3_apply, kdvSol1_4_apply]
  have hsq : Real.sqrt (-4 * p) / 2 = Real.sqrt (-p) := by
    have h1 : -4 * p = 2 ^ 2 * (-p) := by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  rw [hsq]; ring

/-- Verification that `kdvSol3_3` solves the KdV PDE away from the zeros of $\sin$ when $p < 0$. -/
theorem kdvSol3_3_isKdVLocalSol {p ω : ℝ} (hp : p < 0) :
    IsKdVLocalSol (kdvSol3_3 p ω)
      {pt : ℝ × ℝ | Real.sin (Real.sqrt (-p) * (pt.1 - ω * pt.2)) ≠ 0} := by
  have hpq : 0 < (-4 : ℝ) * p := by linarith
  have hsq : Real.sqrt (-4 * p) / 2 = Real.sqrt (-p) := by
    have h1 : -4 * p = 2 ^ 2 * (-p) := by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have hW := kdvSol1_4_isKdVLocalSol (ω := ω) hpq
  have hfun : kdvSol3_3 p ω = kdvSol1_4 p (-4) ω := by
    ext x t; exact kdvSol3_3_eq_kdvSol1_4 hp ω x t
  rw [hfun, ← hsq]; exact hW

/-- Family (3) trigonometric secant periodic KdV solution ($u_4^{(3)}$, $p < 0$). -/
def kdvSol3_4 (p ω x t : ℝ) : ℝ :=
  (ω - 4 * p) / 6 + 2 * p * (1 / Real.cos (Real.sqrt (-p) * (x - ω * t))) ^ 2

/-- Definitional equation for `kdvSol3_4`. -/
lemma kdvSol3_4_def (p ω : ℝ) :
    kdvSol3_4 p ω = fun x t ↦
      (ω - 4 * p) / 6 + 2 * p * (1 / Real.cos (Real.sqrt (-p) * (x - ω * t))) ^ 2 := by
  unfold kdvSol3_4; rfl

/-- Evaluation lemma for `kdvSol3_4`. -/
@[simp] lemma kdvSol3_4_apply (p ω x t : ℝ) :
    kdvSol3_4 p ω x t =
      (ω - 4 * p) / 6 + 2 * p * (1 / Real.cos (Real.sqrt (-p) * (x - ω * t))) ^ 2 := by
  unfold kdvSol3_4; rfl

/-- Specialization identity (`SD39.tex` line 374): $u_4^{(3)}$ equals $u_3^{(1)}$ at $q = -4$
when $p < 0$. -/
theorem kdvSol3_4_eq_kdvSol1_3 {p : ℝ} (_hp : p < 0) (ω x t : ℝ) :
    kdvSol3_4 p ω x t = kdvSol1_3 p (-4) ω x t := by
  simp only [kdvSol3_4_apply, kdvSol1_3_apply]
  have hsq : Real.sqrt (-4 * p) / 2 = Real.sqrt (-p) := by
    have h1 : -4 * p = 2 ^ 2 * (-p) := by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  rw [hsq]; ring

/-- Verification that `kdvSol3_4` solves the KdV PDE away from the zeros of $\cos$ when $p < 0$. -/
theorem kdvSol3_4_isKdVLocalSol {p ω : ℝ} (hp : p < 0) :
    IsKdVLocalSol (kdvSol3_4 p ω)
      {pt : ℝ × ℝ | Real.cos (Real.sqrt (-p) * (pt.1 - ω * pt.2)) ≠ 0} := by
  have hpq : 0 < (-4 : ℝ) * p := by linarith
  have hsq : Real.sqrt (-4 * p) / 2 = Real.sqrt (-p) := by
    have h1 : -4 * p = 2 ^ 2 * (-p) := by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have hW := kdvSol1_3_isKdVLocalSol (ω := ω) hpq
  have hfun : kdvSol3_4 p ω = kdvSol1_3 p (-4) ω := by
    ext x t; exact kdvSol3_4_eq_kdvSol1_3 hp ω x t
  rw [hfun, ← hsq]; exact hW

/-! ### Family (4) KdV solutions (`SD39.tex` lines 448–457) -/

/-- Family (4) smooth solitary-wave-like KdV solution ($u_1^{(4)}$, $q p < 0$). -/
def kdvSol4_1 (p q ω ε x t : ℝ) : ℝ :=
  let η := 1 / 2 * Real.sqrt (-p * q) * (x - ω * t)
  let r := 8 * p * (-2 * p ^ 2 * q + ω * p - 6 * q)
  let s := p ^ 3 * (p ^ 2 * q + ω * p + 12 * q)
  (24 * p ^ 2 * q * ε * Real.sqrt (p ^ 2 + 4) * Real.sinh η * Real.cosh η +
    16 * (p * q + ω) * Real.cosh η ^ 4 + r * Real.cosh η ^ 2 + s) /
    (6 * (4 * Real.cosh η ^ 2 + p ^ 2) ^ 2)

/-- Definitional equation for `kdvSol4_1`. -/
lemma kdvSol4_1_def (p q ω ε : ℝ) :
    kdvSol4_1 p q ω ε = fun x t ↦
      let η := 1 / 2 * Real.sqrt (-p * q) * (x - ω * t)
      let r := 8 * p * (-2 * p ^ 2 * q + ω * p - 6 * q)
      let s := p ^ 3 * (p ^ 2 * q + ω * p + 12 * q)
      (24 * p ^ 2 * q * ε * Real.sqrt (p ^ 2 + 4) * Real.sinh η * Real.cosh η +
        16 * (p * q + ω) * Real.cosh η ^ 4 + r * Real.cosh η ^ 2 + s) /
        (6 * (4 * Real.cosh η ^ 2 + p ^ 2) ^ 2) := by
  unfold kdvSol4_1; rfl

/-- Evaluation lemma for `kdvSol4_1`. -/
@[simp] lemma kdvSol4_1_apply (p q ω ε x t : ℝ) :
    kdvSol4_1 p q ω ε x t =
      let η := 1 / 2 * Real.sqrt (-p * q) * (x - ω * t)
      let r := 8 * p * (-2 * p ^ 2 * q + ω * p - 6 * q)
      let s := p ^ 3 * (p ^ 2 * q + ω * p + 12 * q)
      (24 * p ^ 2 * q * ε * Real.sqrt (p ^ 2 + 4) * Real.sinh η * Real.cosh η +
        16 * (p * q + ω) * Real.cosh η ^ 4 + r * Real.cosh η ^ 2 + s) /
        (6 * (4 * Real.cosh η ^ 2 + p ^ 2) ^ 2) := by
  unfold kdvSol4_1; rfl

private lemma sqrt_neg_p_cube_div_q {p q : ℝ} (hpq : p * q < 0) :
    Real.sqrt (-(p ^ 3 + 4 * p) / q) =
      Real.sqrt (p ^ 2 + 4) * Real.sqrt (-p * q) / |q| := by
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq.ne
  have h1 : 0 ≤ -p * q := by linarith
  have h2 : 0 ≤ p ^ 2 + 4 := by positivity
  have hdiv : -(p ^ 3 + 4 * p) / q = ((p ^ 2 + 4) * (-p * q)) / q ^ 2 := by field_simp
  rw [hdiv, Real.sqrt_div (mul_nonneg h2 h1), Real.sqrt_mul h2, Real.sqrt_sq_eq_abs]

/-- `kdvSol4_1` agrees with `kdvWeierstrassSol4` applied to `degenerateWeierstrassSech (-p * q)`
with sign parameter `if 0 < q then ε else -ε`. -/
theorem kdvSol4_1_eq_weierstrass {p q : ℝ} (hpq : p * q < 0) (ω ε x t : ℝ) :
    kdvSol4_1 p q ω ε x t =
      kdvWeierstrassSol4 p q ω (if 0 < q then ε else -ε)
        (degenerateWeierstrassSech (-p * q)) (deriv (degenerateWeierstrassSech (-p * q))) x t := by
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq.ne
  have hθ : 0 < -p * q := by linarith
  have hsq : Real.sqrt (-p * q) ^ 2 = -p * q := Real.sq_sqrt hθ.le
  have hrad := sqrt_neg_p_cube_div_q hpq
  have harg : Real.sqrt (-p * q) / 2 * (x - ω * t) = 1 / 2 * Real.sqrt (-p * q) * (x - ω * t) := by
    ring
  simp only [kdvSol4_1_apply, kdvWeierstrassSol4_apply, degenerateWeierstrassSech_apply,
    deriv_degenerateWeierstrassSech hθ]
  rw [harg, hrad]
  have hCne : Real.cosh (1 / 2 * Real.sqrt (-p * q) * (x - ω * t)) ≠ 0 := (Real.cosh_pos _).ne'
  generalize hC : Real.cosh (1 / 2 * Real.sqrt (-p * q) * (x - ω * t)) = C at hCne ⊢
  generalize hS : Real.sinh (1 / 2 * Real.sqrt (-p * q) * (x - ω * t)) = S
  have hdenR : 6 * (p ^ 2 * q + 12 * q + 12 * p * (-p * q / 12 - -p * q / 4 * (1 / C) ^ 2)) ^ 2 ≠
      0 := by
    have h1 : p ^ 2 * q + 12 * q + 12 * p * (-p * q / 12 - -p * q / 4 * (1 / C) ^ 2) =
        3 * q * (4 * C ^ 2 + p ^ 2) / C ^ 2 := by field_simp; ring
    rw [h1]
    have h4 : 4 * C ^ 2 + p ^ 2 ≠ 0 := by positivity
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (div_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) hq) h4) (pow_ne_zero 2 hCne)))
  rw [div_eq_div_iff (by positivity) hdenR]
  have hsign : (if 0 < q then ε else -ε) * (q ^ 2 / |q|) = ε * q := by
    split_ifs with hqpos
    · rw [abs_of_pos hqpos]; field_simp
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hqpos) hq)]; field_simp
  have hr : Real.sqrt (-p * q) * Real.sqrt (-p * q) = -p * q := by
    calc Real.sqrt (-p * q) * Real.sqrt (-p * q) = Real.sqrt (-p * q) ^ 2 := by ring
      _ = -p * q := hsq
  have heps : 864 * q ^ 2 * (if 0 < q then ε else -ε) *
      (Real.sqrt (p ^ 2 + 4) * Real.sqrt (-p * q) / |q|) *
      (-p * q * Real.sqrt (-p * q) / 4 * (S / C ^ 3)) =
      216 * p ^ 2 * q ^ 2 * ((if 0 < q then ε else -ε) * (q ^ 2 / |q|)) *
        Real.sqrt (p ^ 2 + 4) * S * C / C ^ 4 := by
    have hsplit : 864 * q ^ 2 * (if 0 < q then ε else -ε) *
        (Real.sqrt (p ^ 2 + 4) * Real.sqrt (-p * q) / |q|) *
        (-p * q * Real.sqrt (-p * q) / 4 * (S / C ^ 3)) =
        864 * q ^ 2 * (if 0 < q then ε else -ε) * (Real.sqrt (p ^ 2 + 4) / |q|) *
          (Real.sqrt (-p * q) * Real.sqrt (-p * q)) * (-p * q / 4 * (S / C ^ 3)) := by ring
    have habsne : |q| ≠ 0 := abs_ne_zero.mpr hq
    rw [hsplit, hr]; field_simp; ring
  rw [heps, hsign]; field_simp; ring

/-- Verification that `kdvSol4_1` solves the KdV PDE on $\mathbb{R} \times \mathbb{R}$ when
$p q < 0$ and $\varepsilon^2 = 1$. -/
theorem kdvSol4_1_isKdVLocalSol {p q ω ε : ℝ} (hpq : p * q < 0) (hε : ε ^ 2 = 1) :
    IsKdVLocalSol (kdvSol4_1 p q ω ε) Set.univ := by
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq.ne
  let ε' : ℝ := if 0 < q then ε else -ε
  have hε' : ε' ^ 2 = 1 := by dsimp only [ε']; split_ifs <;> simp [hε]
  have hdenC : ∀ ξ ∈ (Set.univ : Set ℝ),
      12 * q + p ^ 2 * q + 12 * p * degenerateWeierstrassSech (-p * q) ξ ≠ 0 := by
    intro ξ _
    simp only [degenerateWeierstrassSech_apply]
    have hCne : Real.cosh (Real.sqrt (-p * q) / 2 * ξ) ≠ 0 := (Real.cosh_pos _).ne'
    have h1 : 12 * q + p ^ 2 * q + 12 * p * (-p * q / 12 - -p * q / 4 *
        (1 / Real.cosh (Real.sqrt (-p * q) / 2 * ξ)) ^ 2) =
        3 * q * (4 * Real.cosh (Real.sqrt (-p * q) / 2 * ξ) ^ 2 + p ^ 2) /
          Real.cosh (Real.sqrt (-p * q) / 2 * ξ) ^ 2 := by field_simp; ring
    rw [h1]
    have h4 : 4 * Real.cosh (Real.sqrt (-p * q) / 2 * ξ) ^ 2 + p ^ 2 ≠ 0 := by positivity
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hq) h4) (pow_ne_zero 2 hCne)
  have hW := kdvWeierstrassSol4_isKdVLocalSol (ω := ω) hpq hε' isOpen_univ
    (isWeierstrassODE_weierstrassPQ_degenerateWeierstrassSech hpq)
    (fun ξ _ ↦ sech_pq_nonzero hpq ξ) hdenC
  have hfun : kdvSol4_1 p q ω ε =
      kdvWeierstrassSol4 p q ω ε'
        (degenerateWeierstrassSech (-p * q)) (deriv (degenerateWeierstrassSech (-p * q))) := by
    ext x t; exact kdvSol4_1_eq_weierstrass hpq ω ε x t
  rw [hfun]; simpa using hW

/-- Family (4) singular solitary-wave-like KdV solution ($u_2^{(4)}$, $q p < 0$). -/
def kdvSol4_2 (p q ω ε x t : ℝ) : ℝ :=
  let η := 1 / 2 * Real.sqrt (-p * q) * (x - ω * t)
  let r := 8 * p * (-2 * p ^ 2 * q + ω * p - 6 * q)
  let s := p ^ 3 * (p ^ 2 * q + ω * p + 12 * q)
  (-24 * p ^ 2 * q * ε * Real.sqrt (p ^ 2 + 4) * Real.sinh η * Real.cosh η +
    16 * (p * q + ω) * Real.sinh η ^ 4 - r * Real.sinh η ^ 2 + s) /
    (6 * (4 * Real.sinh η ^ 2 - p ^ 2) ^ 2)

/-- Definitional equation for `kdvSol4_2`. -/
lemma kdvSol4_2_def (p q ω ε : ℝ) :
    kdvSol4_2 p q ω ε = fun x t ↦
      let η := 1 / 2 * Real.sqrt (-p * q) * (x - ω * t)
      let r := 8 * p * (-2 * p ^ 2 * q + ω * p - 6 * q)
      let s := p ^ 3 * (p ^ 2 * q + ω * p + 12 * q)
      (-24 * p ^ 2 * q * ε * Real.sqrt (p ^ 2 + 4) * Real.sinh η * Real.cosh η +
        16 * (p * q + ω) * Real.sinh η ^ 4 - r * Real.sinh η ^ 2 + s) /
        (6 * (4 * Real.sinh η ^ 2 - p ^ 2) ^ 2) := by
  unfold kdvSol4_2; rfl

/-- Evaluation lemma for `kdvSol4_2`. -/
@[simp] lemma kdvSol4_2_apply (p q ω ε x t : ℝ) :
    kdvSol4_2 p q ω ε x t =
      let η := 1 / 2 * Real.sqrt (-p * q) * (x - ω * t)
      let r := 8 * p * (-2 * p ^ 2 * q + ω * p - 6 * q)
      let s := p ^ 3 * (p ^ 2 * q + ω * p + 12 * q)
      (-24 * p ^ 2 * q * ε * Real.sqrt (p ^ 2 + 4) * Real.sinh η * Real.cosh η +
        16 * (p * q + ω) * Real.sinh η ^ 4 - r * Real.sinh η ^ 2 + s) /
        (6 * (4 * Real.sinh η ^ 2 - p ^ 2) ^ 2) := by
  unfold kdvSol4_2; rfl

/-- Away from $\sinh\eta = 0$, `kdvSol4_2` agrees with `kdvWeierstrassSol4` applied to
`degenerateWeierstrassCsch (-p * q)` with sign parameter `if 0 < q then ε else -ε`. -/
theorem kdvSol4_2_eq_weierstrass_of_sinh_ne {p q : ℝ} (hpq : p * q < 0) (ω ε x t : ℝ)
    (hsinh : Real.sinh (1 / 2 * Real.sqrt (-p * q) * (x - ω * t)) ≠ 0) :
    kdvSol4_2 p q ω ε x t =
      kdvWeierstrassSol4 p q ω (if 0 < q then ε else -ε)
        (degenerateWeierstrassCsch (-p * q)) (deriv (degenerateWeierstrassCsch (-p * q))) x t := by
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq.ne
  have hθ : 0 < -p * q := by linarith
  have hsq : Real.sqrt (-p * q) ^ 2 = -p * q := Real.sq_sqrt hθ.le
  have hrad := sqrt_neg_p_cube_div_q hpq
  have harg : Real.sqrt (-p * q) / 2 * (x - ω * t) = 1 / 2 * Real.sqrt (-p * q) * (x - ω * t) := by
    ring
  have hsinh' : Real.sinh (Real.sqrt (-p * q) / 2 * (x - ω * t)) ≠ 0 := by rwa [harg]
  simp only [kdvSol4_2_apply, kdvWeierstrassSol4_apply, degenerateWeierstrassCsch_apply,
    deriv_degenerateWeierstrassCsch hθ hsinh']
  rw [harg, hrad]
  generalize hS : Real.sinh (1 / 2 * Real.sqrt (-p * q) * (x - ω * t)) = S at hsinh ⊢
  generalize hC : Real.cosh (1 / 2 * Real.sqrt (-p * q) * (x - ω * t)) = C
  by_cases h4S : 4 * S ^ 2 - p ^ 2 = 0
  · have hden0 : p ^ 2 * q + 12 * q + 12 * p * (-(p * q) / 12 + -(p * q) / 4 * (S ^ 2)⁻¹) = 0 := by
      have h1 : p ^ 2 * q + 12 * q + 12 * p * (-(p * q) / 12 + -(p * q) / 4 * (S ^ 2)⁻¹) =
          3 * q * (4 * S ^ 2 - p ^ 2) / S ^ 2 := by field_simp; ring
      rw [h1, h4S]; ring
    simp [h4S, hden0]
  · have hdenR : 6 * (p ^ 2 * q + 12 * q + 12 * p * (-p * q / 12 + -p * q / 4 * (1 / S) ^ 2)) ^ 2 ≠
        0 := by
      have h1 : p ^ 2 * q + 12 * q + 12 * p * (-p * q / 12 + -p * q / 4 * (1 / S) ^ 2) =
          3 * q * (4 * S ^ 2 - p ^ 2) / S ^ 2 := by field_simp; ring
      rw [h1]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (div_ne_zero (mul_ne_zero
        (mul_ne_zero (by norm_num) hq) h4S) (pow_ne_zero 2 hsinh)))
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 h4S)) hdenR]
    have hsign : (if 0 < q then ε else -ε) * (q ^ 2 / |q|) = ε * q := by
      split_ifs with hqpos
      · rw [abs_of_pos hqpos]; field_simp
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hqpos) hq)]; field_simp
    have hr : Real.sqrt (-p * q) * Real.sqrt (-p * q) = -p * q := by
      calc Real.sqrt (-p * q) * Real.sqrt (-p * q) = Real.sqrt (-p * q) ^ 2 := by ring
        _ = -p * q := hsq
    have heps : 864 * q ^ 2 * (if 0 < q then ε else -ε) *
        (Real.sqrt (p ^ 2 + 4) * Real.sqrt (-p * q) / |q|) *
        (-(-p * q * Real.sqrt (-p * q) / 4) * (C / S ^ 3)) =
        -216 * p ^ 2 * q ^ 2 * ((if 0 < q then ε else -ε) * (q ^ 2 / |q|)) *
          Real.sqrt (p ^ 2 + 4) * S * C / S ^ 4 := by
      have hsplit : 864 * q ^ 2 * (if 0 < q then ε else -ε) *
          (Real.sqrt (p ^ 2 + 4) * Real.sqrt (-p * q) / |q|) *
          (-(-p * q * Real.sqrt (-p * q) / 4) * (C / S ^ 3)) =
          864 * q ^ 2 * (if 0 < q then ε else -ε) * (Real.sqrt (p ^ 2 + 4) / |q|) *
            (Real.sqrt (-p * q) * Real.sqrt (-p * q)) * (-(-p * q / 4) * (C / S ^ 3)) := by ring
      have habsne : |q| ≠ 0 := abs_ne_zero.mpr hq
      rw [hsplit, hr]; field_simp; ring
    rw [heps, hsign]; field_simp; ring

/-- Verification that `kdvSol4_2` solves the KdV PDE away from $4 \sinh^2\eta = p^2$ when
$p q < 0$ and $\varepsilon^2 = 1$. -/
theorem kdvSol4_2_isKdVLocalSol {p q ω ε : ℝ} (hpq : p * q < 0) (hε : ε ^ 2 = 1) :
    IsKdVLocalSol (kdvSol4_2 p q ω ε)
      {pt : ℝ × ℝ |
        4 * Real.sinh (1 / 2 * Real.sqrt (-p * q) * (pt.1 - ω * pt.2)) ^ 2 ≠ p ^ 2} := by
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq.ne
  have hθ : 0 < -p * q := by linarith
  have hc_pos : 0 < 1 / 2 * Real.sqrt (-p * q) := by positivity
  have harg : ∀ ξ : ℝ,
      Real.sqrt (-p * q) / 2 * ξ = 1 / 2 * Real.sqrt (-p * q) * ξ := fun ξ ↦ by ring
  let ε' : ℝ := if 0 < q then ε else -ε
  have hε' : ε' ^ 2 = 1 := by dsimp only [ε']; split_ifs <;> simp [hε]
  let S : Set ℝ := {ξ : ℝ | 4 * Real.sinh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 2 ≠ p ^ 2}
  have hS_open : IsOpen S :=
    isOpen_ne.preimage (continuous_const.mul
      ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2))
  let S₀ : Set ℝ := S \ {0}
  have hS₀_open : IsOpen S₀ := hS_open.sdiff isClosed_singleton
  have hS₀_sinh : ∀ ξ ∈ S₀, Real.sinh (Real.sqrt (-p * q) / 2 * ξ) ≠ 0 := by
    intro ξ hξ; rw [harg]; exact Real.sinh_ne_zero.mpr (mul_ne_zero hc_pos.ne' hξ.2)
  have hdenC : ∀ ξ ∈ S₀,
      12 * q + p ^ 2 * q + 12 * p * degenerateWeierstrassCsch (-p * q) ξ ≠ 0 := by
    intro ξ hξ
    have hsinh := hS₀_sinh ξ hξ
    have h4S : 4 * Real.sinh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 2 - p ^ 2 ≠ 0 :=
      sub_ne_zero.mpr hξ.1
    simp only [degenerateWeierstrassCsch_apply, harg] at hsinh ⊢
    have hS2 : Real.sinh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 hsinh
    have h1 : 12 * q + p ^ 2 * q + 12 * p * (-p * q / 12 + -p * q / 4 *
        (1 / Real.sinh (1 / 2 * Real.sqrt (-p * q) * ξ)) ^ 2) =
        3 * q * (4 * Real.sinh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 2 - p ^ 2) /
          Real.sinh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 2 := by
      rw [div_pow, one_pow]
      generalize hX : Real.sinh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 2 = X at hS2 ⊢
      field_simp; ring
    rw [h1]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hq) h4S) (pow_ne_zero 2 hsinh)
  have hW := kdvWeierstrassSol4_isKdVLocalSol (ω := ω) hpq hε' hS₀_open
    (isWeierstrassODE_iff.mpr fun ξ hξ ↦
      isWeierstrassODE_iff.mp (isWeierstrassODE_weierstrassPQ_degenerateWeierstrassCsch hpq)
        ξ (hS₀_sinh ξ hξ))
    (fun ξ hξ ↦ csch_pq_nonzero hpq (hS₀_sinh ξ hξ)) hdenC
  let U : ℝ → ℝ := fun ξ ↦
    let η := 1 / 2 * Real.sqrt (-p * q) * ξ
    let r := 8 * p * (-2 * p ^ 2 * q + ω * p - 6 * q)
    let s := p ^ 3 * (p ^ 2 * q + ω * p + 12 * q)
    (-24 * p ^ 2 * q * ε * Real.sqrt (p ^ 2 + 4) * Real.sinh η * Real.cosh η +
      16 * (p * q + ω) * Real.sinh η ^ 4 - r * Real.sinh η ^ 2 + s) /
      (6 * (4 * Real.sinh η ^ 2 - p ^ 2) ^ 2)
  have hU_cd : ContDiffOn ℝ ⊤ U S := by
    have hlin : ContDiff ℝ ⊤ (fun ξ : ℝ ↦ 1 / 2 * Real.sqrt (-p * q) * ξ) :=
      contDiff_const.mul contDiff_id
    have hs := Real.contDiff_sinh.comp hlin
    have hc := Real.contDiff_cosh.comp hlin
    let r := 8 * p * (-2 * p ^ 2 * q + ω * p - 6 * q)
    let s := p ^ 3 * (p ^ 2 * q + ω * p + 12 * q)
    have hnum : ContDiff ℝ ⊤ (fun ξ : ℝ ↦
        -24 * p ^ 2 * q * ε * Real.sqrt (p ^ 2 + 4) *
          Real.sinh (1 / 2 * Real.sqrt (-p * q) * ξ) *
          Real.cosh (1 / 2 * Real.sqrt (-p * q) * ξ) +
        16 * (p * q + ω) * Real.sinh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 4 -
        r * Real.sinh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 2 + s) :=
      (((((contDiff_const.mul hs).mul hc).add (contDiff_const.mul (hs.pow 4))).sub
        (contDiff_const.mul (hs.pow 2))).add contDiff_const)
    have hden' : ContDiff ℝ ⊤ (fun ξ : ℝ ↦
        6 * (4 * Real.sinh (1 / 2 * Real.sqrt (-p * q) * ξ) ^ 2 - p ^ 2) ^ 2) :=
      contDiff_const.mul (((contDiff_const.mul (hs.pow 2)).sub contDiff_const).pow 2)
    refine hnum.contDiffOn.div hden'.contDiffOn fun ξ hξ ↦ ?_
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hξ))
  have hext := isKdVLocalSol_traveling_extend_zero hS_open hU_cd
    (fun x t hxt ↦ by
      have hS := hS₀_sinh (x - ω * t) hxt
      rw [harg] at hS
      exact kdvSol4_2_eq_weierstrass_of_sinh_ne hpq ω ε x t hS) hW
  have hfun : kdvSol4_2 p q ω ε = fun x t ↦ U (x - ω * t) := by ext x t; rfl
  rw [hfun]; exact hext

/-! ### Figure 1–3 parameter sanity checks (`SD39.tex` lines 384–388, 471–475, 481–484) -/

/-- Figure 1(a) parameter check: $u_1^{(1)}$ with $(p, q, \omega) = (-1, 1, 1.025)$ solves KdV
on $\mathbb{R} \times \mathbb{R}$. -/
theorem fig1a_kdvSol1_1_isKdVLocalSol :
    IsKdVLocalSol (kdvSol1_1 (-1) 1 (1.025 : ℝ)) Set.univ :=
  kdvSol1_1_isKdVLocalSol (by norm_num)

/-- Figure 1(b) parameter check: $u_2^{(2)}$ with $(p, q, \omega, \varepsilon) = (1, -1, 0.995, 1)$
solves KdV on $\mathbb{R} \times \mathbb{R}$. -/
theorem fig1b_kdvSol2_2_isKdVLocalSol :
    IsKdVLocalSol (kdvSol2_2 1 (-1) (0.995 : ℝ) 1) Set.univ :=
  kdvSol2_2_isKdVLocalSol (by norm_num) (by norm_num)

/-- Figure 1(c) parameter check: $u_1^{(4)}$ with $(p, q, \omega, \varepsilon) = (-1, 1, 1.025, -1)$
solves KdV on $\mathbb{R} \times \mathbb{R}$. -/
theorem fig1c_kdvSol4_1_isKdVLocalSol :
    IsKdVLocalSol (kdvSol4_1 (-1) 1 (1.025 : ℝ) (-1)) Set.univ :=
  kdvSol4_1_isKdVLocalSol (by norm_num) (by norm_num)

/-- Figure 2(a) parameter check: $u_2^{(1)}$ with $(p, q, \omega) = (1, -1, 1.025)$ solves KdV away
from the blow-up locus. -/
theorem fig2a_kdvSol1_2_isKdVLocalSol :
    IsKdVLocalSol (kdvSol1_2 1 (-1) (1.025 : ℝ))
      {pt : ℝ × ℝ | Real.sinh (Real.sqrt (-(-1) * 1) / 2 * (pt.1 - (1.025 : ℝ) * pt.2)) ≠ 0} :=
  kdvSol1_2_isKdVLocalSol (by norm_num)

/-- Figure 2(b) parameter check: $u_1^{(2)}$ with $(p, q, \omega, \varepsilon) = (-1, 1, 1.025, -1)$
solves KdV away from $\cosh^2\eta = 3$. -/
theorem fig2b_kdvSol2_1_isKdVLocalSol :
    IsKdVLocalSol (kdvSol2_1 (-1) 1 (1.025 : ℝ) (-1))
      {pt : ℝ × ℝ |
        Real.cosh (1 / 2 * Real.sqrt (-(-1) * 1) * (pt.1 - (1.025 : ℝ) * pt.2)) ^ 2 ≠ 3} :=
  kdvSol2_1_isKdVLocalSol (by norm_num) (by norm_num)

/-- Figure 2(c) parameter check: $u_2^{(4)}$ with $(p, q, \omega, \varepsilon) = (1, -1, 1.025, 1)$
solves KdV away from $4 \sinh^2\eta = 1$. -/
theorem fig2c_kdvSol4_2_isKdVLocalSol :
    IsKdVLocalSol (kdvSol4_2 1 (-1) (1.025 : ℝ) 1)
      {pt : ℝ × ℝ |
        4 * Real.sinh (1 / 2 * Real.sqrt (-1 * (-1)) * (pt.1 - (1.025 : ℝ) * pt.2)) ^ 2 ≠
          1 ^ 2} :=
  kdvSol4_2_isKdVLocalSol (by norm_num) (by norm_num)

/-- Figure 3(a) parameter check: $u_3^{(1)}$ with $(p, q, \omega) = (1, 1, 1.025)$ solves KdV away
from the zeros of $\cos$. -/
theorem fig3a_kdvSol1_3_isKdVLocalSol :
    IsKdVLocalSol (kdvSol1_3 1 1 (1.025 : ℝ))
      {pt : ℝ × ℝ | Real.cos (Real.sqrt (1 * 1) / 2 * (pt.1 - (1.025 : ℝ) * pt.2)) ≠ 0} :=
  kdvSol1_3_isKdVLocalSol (by norm_num)

/-- Figure 3(b) parameter check: $u_4^{(1)}$ with $(p, q, \omega) = (1, 1, 1.025)$ solves KdV away
from the zeros of $\sin$. -/
theorem fig3b_kdvSol1_4_isKdVLocalSol :
    IsKdVLocalSol (kdvSol1_4 1 1 (1.025 : ℝ))
      {pt : ℝ × ℝ | Real.sin (Real.sqrt (1 * 1) / 2 * (pt.1 - (1.025 : ℝ) * pt.2)) ≠ 0} :=
  kdvSol1_4_isKdVLocalSol (by norm_num)

/-! ### Compiling counterexamples for source discrepancies -/

/-- Counterexample for `SD39.tex` Equation (`eq2:2`) (line 94): omitting the square on $dw/d\xi$
fails for `w := degenerateWeierstrassSech 1` at $\xi = -2$ because $w'(-2) < 0$ whereas
$4 w(-2)^3 - g_2 w(-2) - g_3 = (w'(-2))^2 > 0$. -/
theorem erratum_eq2_2_counterexample :
    let w := degenerateWeierstrassSech 1
    deriv w (-2) ≠ 4 * (w (-2)) ^ 3 - (1 ^ 2 / 12) * w (-2) - (-(1 ^ 3 / 216)) := by
  dsimp only
  have hode :=
    (isWeierstrassODE_iff.mp (isWeierstrassODE_degenerateWeierstrassSech zero_lt_one)
      (-2) (Set.mem_univ _)).2.2
  rw [deriv_degenerateWeierstrassSech zero_lt_one (-2)] at hode ⊢
  have harg : Real.sqrt 1 / 2 * (-2) = -1 := by norm_num
  rw [harg] at hode ⊢
  have hdivneg : Real.sinh (-1) / Real.cosh (-1) ^ 3 < 0 :=
    div_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr (by norm_num)) (pow_pos (Real.cosh_pos (-1)) 3)
  have hderivneg : 1 * Real.sqrt 1 / 4 * (Real.sinh (-1) / Real.cosh (-1) ^ 3) < 0 := by
    nlinarith [Real.sqrt_one]
  have hsqpos : 0 < (1 * Real.sqrt 1 / 4 * (Real.sinh (-1) / Real.cosh (-1) ^ 3)) ^ 2 :=
    sq_pos_of_neg hderivneg
  linarith

/-- Counterexample for `SD39.tex` Equation (`eq2:11`) (line 140): at $(p, q, r) = (2, -1, 1)$,
`w := degenerateWeierstrassSech 2`, and $\xi = 0$, the printed denominator $q(p + 2)^2 = -16$ gives
$5/16 \neq 0 = G_4(0)^2$. -/
theorem erratum_eq2_11_counterexample :
    let w := degenerateWeierstrassSech 2
    (riccatiG4 2 (-1) w (deriv w) 0) ^ 2 ≠
      -(-1) / 2 + 2 * 1 / 2 * riccatiF4 2 (-1) 1 w 0 -
        2 * 1 ^ 2 * (2 ^ 2 + 4) / (-1 * (2 + 2) ^ 2) * (riccatiF4 2 (-1) 1 w 0) ^ 2 := by
  dsimp only
  simp only [riccatiG4_apply, riccatiF4_apply,
    deriv_degenerateWeierstrassSech (by norm_num : (0 : ℝ) < 2), degenerateWeierstrassSech_apply]
  norm_num

/-- Counterexample for `SD39.tex` Case (3) determining system (line 343): at
$(p, q, r, \omega, a_0, a_1, b_1, a_2, b_2) = (1, 1, 1, 0, 0, 0, 1, 0, 0)$ the printed last equation
with leading term $-2 b_1 p q r$ evaluates to $-2 \neq 0$, whereas shifting $a_0$ to $1/6$ satisfies
the true $F^1 G^0$ coefficient equation while still violating the printed equation. -/
theorem erratum_case3_system_counterexample :
    (let p : ℝ := 1; let q : ℝ := 1; let r : ℝ := 1;
    let ω : ℝ := 0; let a₀ : ℝ := 0; let a₁ : ℝ := 0;
    let b₁ : ℝ := 1; let _a₂ : ℝ := 0; let b₂ : ℝ := 0;
    -2 * b₁ * p * q * r + b₂ * p * q ^ 2 + 6 * a₀ * b₁ * r - 6 * a₀ * b₂ * q -
      6 * a₁ * b₁ * q - ω * b₁ * r + ω * b₂ * q ≠ 0 ∧
    -b₁ * p * q * r + b₂ * p * q ^ 2 + 6 * (1 / 6 : ℝ) * b₁ * r - 6 * (1 / 6 : ℝ) * b₂ * q -
      6 * a₁ * b₁ * q - ω * b₁ * r + ω * b₂ * q = 0 ∧
    -2 * b₁ * p * q * r + b₂ * p * q ^ 2 + 6 * (1 / 6 : ℝ) * b₁ * r -
      6 * (1 / 6 : ℝ) * b₂ * q - 6 * a₁ * b₁ * q - ω * b₁ * r + ω * b₂ * q ≠ 0) := by
  norm_num

/-- Rational enclosures for `degenerateWeierstrassSech 1 1` and its derivative at `1`. -/
private lemma erratum_eq3_12_sech1_bounds :
    -1 / 6 < degenerateWeierstrassSech 1 1 ∧ degenerateWeierstrassSech 1 1 < -1 / 15 ∧
      1 / 18 ≤ deriv (degenerateWeierstrassSech 1) 1 := by
  have hexp_half_lo : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hexp_half_hi : Real.exp (1 / 2) ≤ 16 / 9 := by
    have hq_lo : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have hq_hi : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have hinv : Real.exp (1 / 4 : ℝ) = (Real.exp (-(1 / 4 : ℝ)))⁻¹ := by
        rw [Real.exp_neg, inv_inv]
      rw [hinv]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hsq' : Real.exp (1 / 2 : ℝ) = Real.exp (1 / 4 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hsq']; nlinarith [Real.exp_pos (1 / 4 : ℝ)]
  have hexp_neg_hi : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hC1 : 1 < Real.cosh (1 / 2) := Real.one_lt_cosh.mpr (by norm_num)
  have hC2 : Real.cosh (1 / 2) ≤ 11 / 9 := by
    rw [Real.cosh_eq]; linarith
  have hS1 : (5 / 12 : ℝ) ≤ Real.sinh (1 / 2) := by
    rw [Real.sinh_eq]; linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [degenerateWeierstrassSech_apply, Real.sqrt_one, mul_one]
    have hCsq1 : 1 < Real.cosh (1 / 2) ^ 2 := by nlinarith
    have hinv1 : (1 / Real.cosh (1 / 2)) ^ 2 < 1 := by
      rw [div_pow, one_pow, div_lt_one (by positivity)]; exact hCsq1
    linarith
  · simp only [degenerateWeierstrassSech_apply, Real.sqrt_one, mul_one]
    have hCsq2 : Real.cosh (1 / 2) ^ 2 ≤ 121 / 81 := by nlinarith
    have hinv2 : 81 / 121 ≤ (1 / Real.cosh (1 / 2)) ^ 2 := by
      rw [div_pow, one_pow, le_div_iff₀ (by positivity)]; linarith
    linarith
  · simp only [deriv_degenerateWeierstrassSech zero_lt_one, Real.sqrt_one, mul_one]
    have hCsq2 : Real.cosh (1 / 2) ^ 2 ≤ 121 / 81 := by nlinarith
    have hCcube : Real.cosh (1 / 2) ^ 3 ≤ 15 / 8 := by nlinarith
    have hdiv : 2 / 9 ≤ Real.sinh (1 / 2) / Real.cosh (1 / 2) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

/-- Auxiliary numerical bound showing that the KdV PDE residual of the misprinted `eq3:12`
cannot vanish at $\xi = 1$. -/
private lemma erratum_eq3_12_poly_bound {W Wp : ℝ}
    (hW_lo : -1 / 6 < W) (hW_hi : W < -1 / 15) (hWp_lo : 1 / 18 ≤ Wp) :
    10032 * Wp * (864 * W ^ 3 + 2808 * W ^ 2 - 3078 * W - 7135 / 2) +
      361152 * Real.sqrt 5 * (120 * W ^ 3 + 78 * W ^ 2 - 7 / 2 * W - 23 / 72) ≠ 0 := by
  have hsqrt5 : Real.sqrt 5 < 9 / 4 := by
    have hsq' : Real.sqrt 5 ^ 2 < (9 / 4 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hW_sq : W ^ 2 < 1 / 36 := by nlinarith
  have hpoly1 : 864 * W ^ 3 + 2808 * W ^ 2 - 3078 * W - 7135 / 2 < -2970 := by nlinarith
  have hpoly2 : 120 * W ^ 3 + 78 * W ^ 2 - 7 / 2 * W - 23 / 72 < 2 := by nlinarith
  have hterm1 : 10032 * Wp *
      (864 * W ^ 3 + 2808 * W ^ 2 - 3078 * W - 7135 / 2) ≤ -1655280 := by nlinarith
  have hterm2 : 361152 * Real.sqrt 5 *
      (120 * W ^ 3 + 78 * W ^ 2 - 7 / 2 * W - 23 / 72) < 1625184 := by
    nlinarith [Real.sqrt_nonneg 5]
  linarith

/-- Counterexample for `SD39.tex` Equation (`eq3:12`) (line 434): at $(p, q, \omega, \varepsilon) =
(1, -1, 1, 1)$ and `w := degenerateWeierstrassSech 1`, replacing $+ b$ with $+ a$ in the numerator
changes the value at $(0, 0)$ and fails `IsKdVLocalSol` on $\mathbb{R} \times \mathbb{R}$. -/
theorem erratum_eq3_12_counterexample :
    let w := degenerateWeierstrassSech 1
    let a : ℝ :=
      24 * (-1) * (1 ^ 4 * (-1) + 1 * 1 ^ 3 - 12 * 1 ^ 2 * (-1) + 12 * 1 * 1 - 72 * (-1))
    let uPrinted : ℝ → ℝ → ℝ := fun x t ↦
      (144 * 1 * (1 ^ 2 * (-1) + 1 * 1 + 12 * (-1)) * (w (x - 1 * t)) ^ 2 + a * w (x - 1 * t) +
        864 * (-1) ^ 2 * 1 * Real.sqrt (-(1 ^ 3 + 4 * 1) / (-1)) * deriv w (x - 1 * t) + a) /
        (6 * (1 ^ 2 * (-1) + 12 * (-1) + 12 * 1 * w (x - 1 * t)) ^ 2)
    uPrinted 0 0 ≠ kdvWeierstrassSol4 1 (-1) 1 1 w (deriv w) 0 0 ∧
    ¬ IsKdVLocalSol uPrinted Set.univ := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [kdvWeierstrassSol4_apply,
      deriv_degenerateWeierstrassSech zero_lt_one, degenerateWeierstrassSech_apply]
    norm_num
  · intro hPrint
    have hw_ode : IsWeierstrassODE (weierstrassG2 1 (-1)) (weierstrassG3 1 (-1))
        (degenerateWeierstrassSech 1) Set.univ := by
      have h := isWeierstrassODE_weierstrassPQ_degenerateWeierstrassSech (p := 1) (q := -1)
        (by norm_num)
      convert h using 3; norm_num
    have hdenC : ∀ ξ ∈ (Set.univ : Set ℝ),
        12 * (-1 : ℝ) + 1 ^ 2 * (-1) + 12 * 1 * degenerateWeierstrassSech 1 ξ ≠ 0 := by
      intro ξ _
      simp only [degenerateWeierstrassSech_apply]
      have hC : Real.cosh (Real.sqrt 1 / 2 * ξ) ≠ 0 := (Real.cosh_pos _).ne'
      have h1 : 12 * (-1 : ℝ) + 1 ^ 2 * (-1) +
          12 * 1 * (1 / 12 - 1 / 4 * (1 / Real.cosh (Real.sqrt 1 / 2 * ξ)) ^ 2) =
          -(12 + 3 * (1 / Real.cosh (Real.sqrt 1 / 2 * ξ)) ^ 2) := by ring
      rw [h1]; exact neg_ne_zero.mpr (by positivity)
    have hTrue := kdvWeierstrassSol4_isKdVLocalSol (p := 1) (q := -1) (ω := 1) (ε := 1)
      (by norm_num) (by norm_num) isOpen_univ hw_ode
      (fun ξ _ ↦ by
        have h := sech_pq_nonzero (p := 1) (q := -1) (by norm_num) ξ
        convert h using 3; norm_num) hdenC
    let w := degenerateWeierstrassSech 1
    let a : ℝ :=
      24 * (-1) * (1 ^ 4 * (-1) + 1 * 1 ^ 3 - 12 * 1 ^ 2 * (-1) + 12 * 1 * 1 - 72 * (-1))
    let uTrue := kdvWeierstrassSol4 1 (-1) 1 1 w (deriv w)
    let δ : ℝ → ℝ := fun ξ ↦ -418 / (-13 + 12 * w ξ) ^ 2
    have hD_ne : ∀ ξ : ℝ, -13 + 12 * w ξ ≠ 0 := fun ξ ↦ by
      have h : 12 * (-1 : ℝ) + 1 ^ 2 * (-1) + 12 * 1 * w ξ ≠ 0 := hdenC ξ (Set.mem_univ _)
      norm_num at h
      exact h
    have hu_rel : ∀ x t : ℝ,
        (144 * 1 * (1 ^ 2 * (-1) + 1 * 1 + 12 * (-1)) * (w (x - 1 * t)) ^ 2 + a * w (x - 1 * t) +
          864 * (-1) ^ 2 * 1 * Real.sqrt (-(1 ^ 3 + 4 * 1) / (-1)) * deriv w (x - 1 * t) + a) /
          (6 * (1 ^ 2 * (-1) + 12 * (-1) + 12 * 1 * w (x - 1 * t)) ^ 2) =
        uTrue x t + δ (x - t) := by
      intro x t
      dsimp only [w, uTrue, δ, a]
      simp only [kdvWeierstrassSol4_apply]
      have h1 : x - 1 * t = x - t := by ring
      have hD := hD_ne (x - t)
      dsimp only [w] at hD
      rw [h1]
      generalize hW : degenerateWeierstrassSech 1 (x - t) = W at hD ⊢
      generalize hWp : deriv (degenerateWeierstrassSech 1) (x - t) = Wp
      have hden_eq :
          6 * (1 ^ 2 * (-1 : ℝ) + 12 * (-1) + 12 * 1 * W) ^ 2 = 6 * (-13 + 12 * W) ^ 2 := by
        ring
      have h418 :
          -418 / (-13 + 12 * W) ^ 2 = (6 * (-418)) / (6 * (-13 + 12 * W) ^ 2) := by
        rw [mul_div_mul_left _ _ (by norm_num)]
      rw [hden_eq, h418, ← add_div,
        div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD))
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD))]
      ring
    have hw_d1 : ∀ ξ : ℝ, HasDerivAt w (deriv w ξ) ξ :=
      fun ξ ↦ (isWeierstrassODE_iff.mp hw_ode ξ (Set.mem_univ _)).1.hasDerivAt
    have hw_d2 : ∀ ξ : ℝ, HasDerivAt (deriv w) (6 * (w ξ) ^ 2 - 1 / 24) ξ := fun ξ ↦ by
      have h := (isWeierstrassODE_iff.mp hw_ode ξ (Set.mem_univ _)).2.1
      rw [weierstrassG2_apply] at h
      convert h using 2
      norm_num
    have hδ_d1 : ∀ ξ : ℝ, HasDerivAt δ (10032 * deriv w ξ / (-13 + 12 * w ξ) ^ 3) ξ := fun ξ ↦ by
      have hden := (((hw_d1 ξ).const_mul 12).const_add (-13)).pow 2
      refine (hden.inv (pow_ne_zero 2 (hD_ne ξ)) |>.const_mul (-418)).congr_deriv ?_
      dsimp only [Pi.pow_apply]
      have hD := hD_ne ξ
      generalize hW : w ξ = W at hD ⊢
      generalize hWp : deriv w ξ = Wp
      field_simp; ring
    have hδ_d2 : ∀ ξ : ℝ, HasDerivAt (deriv δ)
        (10032 * ((6 * (w ξ) ^ 2 - 1 / 24) * (-13 + 12 * w ξ) - 36 * (deriv w ξ) ^ 2) /
          (-13 + 12 * w ξ) ^ 4) ξ := fun ξ ↦ by
      have hev : deriv δ =ᶠ[nhds ξ]
          fun z ↦ 10032 * deriv w z / (-13 + 12 * w z) ^ 3 :=
        Filter.Eventually.of_forall fun z ↦ (hδ_d1 z).deriv
      have hnum := (hw_d2 ξ).const_mul 10032
      have hden := (((hw_d1 ξ).const_mul 12).const_add (-13)).pow 3
      refine ((hnum.div hden (pow_ne_zero 3 (hD_ne ξ))).congr_deriv ?_).congr_of_eventuallyEq hev
      dsimp only [Pi.pow_apply]
      have hD := hD_ne ξ
      norm_num
      generalize hW : w ξ = W at hD ⊢
      generalize hWp : deriv w ξ = Wp
      field_simp; ring
    have hδ_d3 : HasDerivAt (deriv (deriv δ))
        (10032 * (12 * w 1 * deriv w 1 * (-13 + 12 * w 1) ^ 2 -
          108 * deriv w 1 * (6 * (w 1) ^ 2 - 1 / 24) * (-13 + 12 * w 1) +
          1728 * (deriv w 1) ^ 3) / (-13 + 12 * w 1) ^ 5) 1 := by
      have hev : deriv (deriv δ) =ᶠ[nhds (1 : ℝ)]
          (fun z ↦ 10032 * ((6 * (w z) ^ 2 - 1 / 24) * (-13 + 12 * w z) - 36 * (deriv w z) ^ 2) /
            (-13 + 12 * w z) ^ 4) :=
        Filter.Eventually.of_forall fun z ↦ (hδ_d2 z).deriv
      have hp1 := (((((hw_d1 1).pow 2).const_mul 6).sub_const (1 / 24))).mul
        (((hw_d1 1).const_mul 12).const_add (-13))
      have hp2 := (((hw_d2 1).pow 2).const_mul 36)
      have hden := (((hw_d1 1).const_mul 12).const_add (-13)).pow 4
      refine (((hp1.sub hp2).const_mul 10032).div hden
        (pow_ne_zero 4 (hD_ne 1)) |>.congr_deriv ?_).congr_of_eventuallyEq hev
      dsimp only [Pi.pow_apply]
      have hD := hD_ne 1
      norm_num
      generalize hW : w 1 = W at hD ⊢
      generalize hWp : deriv w 1 = Wp
      field_simp; ring
    have huT_x : HasDerivAt (fun x ↦ uTrue x 0)
        (((12096 * w 1 + 4176) * deriv w 1 +
          144 * Real.sqrt 5 * ((6 * (w 1) ^ 2 - 1 / 24) * (-13 + 12 * w 1) -
            24 * (deriv w 1) ^ 2)) / (-13 + 12 * w 1) ^ 3) 1 := by
      have hsimp : (fun x ↦ uTrue x 0) = fun x ↦
          (-288 * (w x) ^ 2 - 384 * w x + 34 + 144 * Real.sqrt 5 * deriv w x) /
            (-13 + 12 * w x) ^ 2 := by
        ext x
        dsimp only [uTrue, w]
        simp only [kdvWeierstrassSol4_apply]
        have hx0 : x - 1 * (0 : ℝ) = x := by ring
        have hsq5 : Real.sqrt (-(1 ^ 3 + 4 * 1) / (-1 : ℝ)) = Real.sqrt 5 := by
          congr 1; norm_num
        have hD := hD_ne x
        dsimp only [w] at hD
        rw [hx0, hsq5]
        generalize hW : degenerateWeierstrassSech 1 x = W at hD ⊢
        generalize hWp : deriv (degenerateWeierstrassSech 1) x = Wp
        have hden_eq :
            6 * (1 ^ 2 * (-1 : ℝ) + 12 * (-1) + 12 * 1 * W) ^ 2 = 6 * (-13 + 12 * W) ^ 2 := by
          ring
        rw [hden_eq, div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD))
          (pow_ne_zero 2 hD)]
        ring
      rw [hsimp]
      have h1 :=
        (((((hw_d1 1).pow 2).const_mul (-288)).sub ((hw_d1 1).const_mul 384)).add_const 34).add
          ((hw_d2 1).const_mul (144 * Real.sqrt 5))
      have hden := (((hw_d1 1).const_mul 12).const_add (-13)).pow 2
      refine (h1.div hden (pow_ne_zero 2 (hD_ne 1))).congr_deriv ?_
      have hD := hD_ne 1
      norm_num
      generalize hW : w 1 = W at hD ⊢
      generalize hWp : deriv w 1 = Wp
      field_simp; ring
    obtain ⟨utT, uxT, _, uxxxT, hutT, huxT, _, huxxxT, hpdeT⟩ :=
      isKdVLocalSol_iff.mp hTrue (1, 0) (Set.mem_univ _)
    obtain ⟨utP, uxP, uxxP, uxxxP, hutP, huxP, huxxP, huxxxP, hpdeP⟩ :=
      isKdVLocalSol_iff.mp hPrint (1, 0) (Set.mem_univ _)
    dsimp only at hutT huxT huxxxT hpdeT hutP huxP huxxP huxxxP hpdeP
    rw [show (fun t ↦
        (144 * 1 * (1 ^ 2 * (-1) + 1 * 1 + 12 * (-1)) * (w (1 - 1 * t)) ^ 2 + a * w (1 - 1 * t) +
          864 * (-1) ^ 2 * 1 * Real.sqrt (-(1 ^ 3 + 4 * 1) / (-1)) * deriv w (1 - 1 * t) + a) /
          (6 * (1 ^ 2 * (-1) + 12 * (-1) + 12 * 1 * w (1 - 1 * t)) ^ 2)) =
        fun t ↦ uTrue 1 t + δ (1 - t) by ext t; exact hu_rel 1 t] at hutP
    rw [show (fun x ↦
        (144 * 1 * (1 ^ 2 * (-1) + 1 * 1 + 12 * (-1)) * (w (x - 1 * 0)) ^ 2 + a * w (x - 1 * 0) +
          864 * (-1) ^ 2 * 1 * Real.sqrt (-(1 ^ 3 + 4 * 1) / (-1)) * deriv w (x - 1 * 0) + a) /
          (6 * (1 ^ 2 * (-1) + 12 * (-1) + 12 * 1 * w (x - 1 * 0)) ^ 2)) =
        fun x ↦ uTrue x 0 + δ x by ext x; simpa using hu_rel x 0] at huxP huxxP huxxxP
    have hut_diff : utP = utT - deriv δ 1 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
        convert (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ) using 1
        rfl
      have hd0 : HasDerivAt δ (deriv δ 1) (1 - (0 : ℝ)) := by
        rw [sub_zero, (hδ_d1 1).deriv]; exact hδ_d1 1
      have hsum : HasDerivAt (fun t : ℝ ↦ uTrue 1 t + δ (1 - t)) (utT - deriv δ 1) 0 := by
        convert hutT.add (hd0.comp (0 : ℝ) hlin) using 1
        · rfl
        · ring
      exact hutP.unique hsum
    have hux_diff : uxP = uxT + deriv δ 1 := by
      rw [(hδ_d1 1).deriv]
      exact huxP.unique (huxT.add (hδ_d1 1))
    have huxxx_diff : uxxxP = uxxxT + deriv (deriv (deriv δ)) 1 := by
      have hev1 : (fun y ↦ deriv (fun x ↦ uTrue x 0 + δ x) y) =
          fun y ↦ deriv (fun x ↦ uTrue x 0) y + deriv δ y := by
        ext y
        obtain ⟨_, _, _, _, _, hux', _, _, _⟩ :=
          isKdVLocalSol_iff.mp hTrue (y, 0) (Set.mem_univ _)
        exact deriv_add hux'.differentiableAt (hδ_d1 y).differentiableAt
      rw [hev1] at huxxP huxxxP
      have hev2 : (fun z ↦ deriv (fun y ↦ deriv (fun x ↦ uTrue x 0) y + deriv δ y) z) =
          fun z ↦ deriv (fun y ↦ deriv (fun x ↦ uTrue x 0) y) z + deriv (deriv δ) z := by
        ext z
        obtain ⟨_, _, _, _, _, _, huxx', _, _⟩ :=
          isKdVLocalSol_iff.mp hTrue (z, 0) (Set.mem_univ _)
        exact deriv_add huxx'.differentiableAt (hδ_d2 z).differentiableAt
      rw [hev2] at huxxxP
      rw [hδ_d3.deriv]
      exact huxxxP.unique (huxxxT.add hδ_d3)
    rw [show (144 * 1 * (1 ^ 2 * (-1) + 1 * 1 + 12 * (-1)) * (w (1 - 1 * 0)) ^ 2 +
          a * w (1 - 1 * 0) + 864 * (-1) ^ 2 * 1 * Real.sqrt (-(1 ^ 3 + 4 * 1) / (-1)) *
            deriv w (1 - 1 * 0) + a) /
          (6 * (1 ^ 2 * (-1) + 12 * (-1) + 12 * 1 * w (1 - 1 * 0)) ^ 2) =
        uTrue 1 0 + δ 1 by simpa using hu_rel 1 0, hut_diff, hux_diff, huxxx_diff] at hpdeP
    have huxT_eq := huxT.unique huT_x
    have huT_val : uTrue 1 0 =
        (-288 * (w 1) ^ 2 - 384 * w 1 + 34 + 144 * Real.sqrt 5 * deriv w 1) /
          (-13 + 12 * w 1) ^ 2 := by
      dsimp only [uTrue, w]
      simp only [kdvWeierstrassSol4_apply]
      have h10 : (1 : ℝ) - 1 * 0 = 1 := by ring
      have hsq5 : Real.sqrt (-(1 ^ 3 + 4 * 1) / (-1 : ℝ)) = Real.sqrt 5 := by
        congr 1; norm_num
      have hD := hD_ne 1
      dsimp only [w] at hD
      rw [h10, hsq5]
      generalize hW : degenerateWeierstrassSech 1 1 = W at hD ⊢
      generalize hWp : deriv (degenerateWeierstrassSech 1) 1 = Wp
      have hden_eq :
          6 * (1 ^ 2 * (-1 : ℝ) + 12 * (-1) + 12 * 1 * W) ^ 2 = 6 * (-13 + 12 * W) ^ 2 := by
        ring
      rw [hden_eq, div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD))
        (pow_ne_zero 2 hD)]
      ring
    have hw_sq : (deriv w 1) ^ 2 = 4 * (w 1) ^ 3 - 1 / 12 * w 1 + 1 / 216 := by
      have h := (isWeierstrassODE_iff.mp hw_ode 1 (Set.mem_univ _)).2.2
      simp only [weierstrassG2_apply, weierstrassG3_apply] at h; linarith
    have hres0 : (-1 + 6 * uTrue 1 0 + 6 * δ 1) * deriv δ 1 + 6 * δ 1 * uxT +
        deriv (deriv (deriv δ)) 1 = 0 := by linarith
    rw [huT_val, huxT_eq, (hδ_d1 1).deriv, hδ_d3.deriv] at hres0
    dsimp only [δ] at hres0
    have hD1 := hD_ne 1
    have hnum0 :
        10032 * deriv w 1 *
          (864 * (w 1) ^ 3 + 2808 * (w 1) ^ 2 - 3078 * w 1 - 7135 / 2) +
        361152 * Real.sqrt 5 *
          (120 * (w 1) ^ 3 + 78 * (w 1) ^ 2 - 7 / 2 * w 1 - 23 / 72) = 0 := by
      generalize hW : w 1 = W at hD1 hres0 hw_sq ⊢
      generalize hWp : deriv w 1 = Wp at hres0 hw_sq ⊢
      generalize hD_def : -13 + 12 * W = D at hD1 hres0
      have hmul : ((-1 + 6 * ((-288 * W ^ 2 - 384 * W + 34 +
            144 * Real.sqrt 5 * Wp) / D ^ 2) + 6 * (-418 / D ^ 2)) *
          (10032 * Wp / D ^ 3) +
          6 * (-418 / D ^ 2) *
            (((12096 * W + 4176) * Wp +
              144 * Real.sqrt 5 * ((6 * W ^ 2 - 1 / 24) * D - 24 * Wp ^ 2)) / D ^ 3) +
          10032 * (12 * W * Wp * D ^ 2 -
            108 * Wp * (6 * W ^ 2 - 1 / 24) * D + 1728 * Wp ^ 3) / D ^ 5) *
          D ^ 5 = 0 := by rw [hres0]; ring
      have hid : ((-1 + 6 * ((-288 * W ^ 2 - 384 * W + 34 +
            144 * Real.sqrt 5 * Wp) / D ^ 2) + 6 * (-418 / D ^ 2)) *
          (10032 * Wp / D ^ 3) +
          6 * (-418 / D ^ 2) *
            (((12096 * W + 4176) * Wp +
              144 * Real.sqrt 5 * ((6 * W ^ 2 - 1 / 24) * D - 24 * Wp ^ 2)) / D ^ 3) +
          10032 * (12 * W * Wp * D ^ 2 -
            108 * Wp * (6 * W ^ 2 - 1 / 24) * D + 1728 * Wp ^ 3) / D ^ 5) *
          D ^ 5 =
          10032 * Wp * (864 * W ^ 3 + 2808 * W ^ 2 - 3078 * W - 7135 / 2) +
          361152 * Real.sqrt 5 * (120 * W ^ 3 + 78 * W ^ 2 - 7 / 2 * W - 23 / 72) +
          (17335296 * Real.sqrt 5 + 17335296 * Wp) *
            (Wp ^ 2 - (4 * W ^ 3 - 1 / 12 * W + 1 / 216)) := by
        field_simp; subst hD_def; ring
      rw [hid, hw_sq] at hmul; linarith
    obtain ⟨hw_lo, hw_hi, hw'_lo⟩ := erratum_eq3_12_sech1_bounds
    exact erratum_eq3_12_poly_bound hw_lo hw_hi hw'_lo hnum0

end Papers.arxiv_2205_05766
