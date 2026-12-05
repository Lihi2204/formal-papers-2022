module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sundar Ganesh, Fabio Nobile,
   "Gradient-based optimisation of the conditional-value-at-risk using the multi-level Monte
   Carlo method", arXiv:2210.03485, https://arxiv.org/abs/2210.03485, DOI:
   https://doi.org/10.1016/j.jcp.2023.112523. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03485.AlternatingConvergence
public import Papers.arxiv_2210_03485.ParametricSensitivities

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# AMGD Tolerance Sharpness and OUU Strong-Convexity Regimes (`arXiv:2210.03485`)

Tolerance-threshold sharpness counterexamples for Theorem 3.1 and strong-convexity / Lipschitz-
gradient regime analysis for Remark 2 (`sections/convergence_analysis.tex`, lines 54–89, 140, 146,
154–155) of Sundar Ganesh and Fabio Nobile (`arXiv:2210.03485v4`, *J. Comput. Phys.* 495, 112523,
2023), proved under standard Lean axioms.

## Main declarations & source correspondence

* `\label{thm:approx_convergence}` (lines 76–89, 140, 146): `not_thm_approx_convergence_at_eta_two`
  (unbounded `η > 0` fails at `η = 2`) and `not_thm_approx_convergence_naive_eta_threshold`
  (sign-flipped `C₁` on line 140 and `η < √(1 + α μ / L̃²) - 1` on line 146 fail at `η = 7 / 20`).
* `\label{assume:strong_convexity}`, `\label{assume:lipschitz_grad}`, Remark 2 (lines 54–66,
  154–155): `cvarPhi_eq_of_ae_le`, `cvarPhi_eq_of_ae_ge`, `cvarPhi_slope_bounds`,
  `not_strongConvexOn_univ_ouuObjective`, `not_hasLipschitzGrad_ouuObjective_unbounded_pdf`,
  `ouuObjective_local_strongConvexOn_and_hasLipschitzGrad`, and `amgd_regularized_ouu_witness`.

## Formalization notes

In `sections/convergence_analysis.tex` (`arXiv:2210.03485v4`),
`\label{thm:approx_convergence}` (lines 76–89) omits an upper bound on `η > 0`, line 140 writes
`C₁ = α μ - η L̃² + η L̃`, and line 146 deduces `C₁ > C₂` from `η < √(1 + α μ / L̃²) - 1`.
For Remark 2 (lines 154–155), `not_strongConvexOn_univ_ouuObjective` refutes global strong
convexity of the unregularized OUU objective on `ℝ × ℝ^d`, while bounded QoI support and positive
PDF bounds give active-band strong convexity and global smoothness.
-/

public section
noncomputable section

namespace Papers.arxiv_2210_03485

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace

private abbrev ProdLp2 (d : ℕ) := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))

private lemma prodLp2_ext {d : ℕ} {x y : ProdLp2 d} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y :=
  (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin d))).injective (Prod.ext h1 h2)

/-! ### 1. Tolerance-threshold sharpness counterexamples -/

/-- Counterexample showing AMGD contraction fails when `η > 0` has no upper bound: on
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))` with `J(w) = ‖w‖ ^ 2 / 2` (`μ = L = α = 1`),
`Θ = Set.univ`, `P = volume.restrict (Set.Icc (0 : ℝ) 1)`, and `η = 2`, `amgdGradCondMSE` holds at
`(θPrev, zCur) = (0, ![1])`, yet `zNext = amgdStepZ 1 ![1] ![3]` expands the expected Lyapunov
functional from `1` to `4`, refuting contraction for every `C₁ : ℝ` and `ξ < 1`. -/
theorem not_thm_approx_convergence_at_eta_two :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let J : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
    let g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) := id
    let θPrev : ℝ → ℝ := fun _ ↦ 0; let θNext : ℝ → ℝ := fun _ ↦ 0
    let zCur : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let g1Hat : ℝ → ℝ → ℝ := fun _ θ ↦ θ
    let g2Hat : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
    let zNext : ℝ → EuclideanSpace ℝ (Fin 1) := fun ω ↦ amgdStepZ 1 (zCur ω) (g2Hat ω (θNext ω))
    Convex ℝ (Set.univ : Set ℝ) ∧ StrongConvexOn Set.univ (1 : ℝ) J ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) J g ∧
      IsMinOn J Set.univ (WithLp.toLp 2 ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) ∧
      IsAMGDMinimizer Set.univ (fun θ : ℝ ↦ θ ^ 2 / 2) 0 ∧
      amgdGradCondMSE Set.univ (inferInstance : MeasurableSpace ℝ) P g zCur g1Hat g2Hat ≤ᵐ[P]
        (fun ω ↦ (2 : ℝ) ^ 2 * ‖g (WithLp.toLp 2 (θPrev ω, zCur ω))‖ ^ 2) ∧
      ∀ (C₁ ξ : ℝ), ξ < 1 → ¬ (∫ ω, (‖zNext ω - 0‖ ^ 2 + C₁ * (θNext ω - 0) ^ 2) ∂P ≤
        ξ * ∫ ω, (‖zCur ω - 0‖ ^ 2 + C₁ * (θPrev ω - 0) ^ 2) ∂P) := by
  intro P J g θPrev θNext zCur g1Hat g2Hat zNext
  have hprob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hsc : StrongConvexOn Set.univ (1 : ℝ) J := by
    rw [strongConvexOn_iff_convex, show (fun w : ProdLp2 1 ↦ J w - (1 : ℝ) / 2 * ‖w‖ ^ 2) =
      fun _ ↦ 0 by ext w; dsimp only [J]; ring]; exact convexOn_const 0 convex_univ
  have hmin : IsMinOn J Set.univ (WithLp.toLp 2 ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) :=
    fun w _ ↦ by simpa [J] using div_nonneg (sq_nonneg ‖w‖) zero_le_two
  have hmin_theta : IsAMGDMinimizer Set.univ (fun θ : ℝ ↦ θ ^ 2 / 2) 0 := isAMGDMinimizer_iff.mpr
    ⟨mem_univ 0, fun θ _ ↦ by simpa using div_nonneg (sq_nonneg θ) zero_le_two⟩
  have hmse_eq : (fun ω : ℝ ↦
      linfSqOn Set.univ (fun θ ↦ g1Hat ω θ - (g (WithLp.toLp 2 (θ, zCur ω))).fst) + ∑ k : Fin 1,
        linfSqOn Set.univ (fun θ ↦ g2Hat ω θ k - (g (WithLp.toLp 2 (θ, zCur ω))).snd k)) =
      fun _ : ℝ ↦ (4 : ℝ) := by
    ext ω; rw [Fin.sum_univ_one,
      show (fun θ : ℝ ↦ g1Hat ω θ - (g (WithLp.toLp 2 (θ, zCur ω))).fst) = fun _ ↦ 0 by
        ext θ; simp [g1Hat, g],
      show (fun θ : ℝ ↦ g2Hat ω θ 0 - (g (WithLp.toLp 2 (θ, zCur ω))).snd 0) = fun _ ↦ (2 : ℝ) by
        ext θ; simp [g2Hat, zCur, g]; norm_num,
      linfSqOn_zero, zero_add, linfSqOn_apply, univ_nonempty.image_const, csSup_singleton]; norm_num
  have hnorm_zCur : ∀ ω, ‖zCur ω‖ ^ 2 = 1 := fun ω ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [zCur]
  have hnorm_zNext : ∀ ω, ‖zNext ω‖ ^ 2 = 4 := fun ω ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    simp only [zNext, amgdStepZ_apply, zCur, g2Hat, one_smul, PiLp.sub_apply, Real.norm_eq_abs,
      sq_abs]; change (1 - 3 : ℝ) ^ 2 = 4; norm_num
  have hmse :
      amgdGradCondMSE Set.univ (inferInstance : MeasurableSpace ℝ) P g zCur g1Hat g2Hat ≤ᵐ[P]
        (fun ω ↦ (2 : ℝ) ^ 2 * ‖g (WithLp.toLp 2 (θPrev ω, zCur ω))‖ ^ 2) := by
    rw [amgdGradCondMSE_apply, hmse_eq, condExp_const le_rfl (4 : ℝ)]
    refine Eventually.of_forall fun ω ↦ ?_; dsimp only
    rw [show ‖g (WithLp.toLp 2 (θPrev ω, zCur ω))‖ ^ 2 = 1 by
      dsimp only [g]; rw [id_eq, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
        hnorm_zCur ω]; simp [θPrev]]; norm_num
  refine ⟨convex_univ, hsc, TauCeti.hasLipschitzGrad_half_norm_sq, hmin, hmin_theta, hmse,
    fun C₁ ξ hξ hle ↦ ?_⟩
  rw [show (∫ ω, (‖zNext ω - 0‖ ^ 2 + C₁ * (θNext ω - 0) ^ 2) ∂P) = 4 by
      rw [show (fun ω ↦ ‖zNext ω - 0‖ ^ 2 + C₁ * (θNext ω - 0) ^ 2) = fun _ ↦ (4 : ℝ) by
        ext ω; simp [θNext, hnorm_zNext ω], integral_const, probReal_univ, one_smul],
    show (∫ ω, (‖zCur ω - 0‖ ^ 2 + C₁ * (θPrev ω - 0) ^ 2) ∂P) = 1 by
      rw [show (fun ω ↦ ‖zCur ω - 0‖ ^ 2 + C₁ * (θPrev ω - 0) ^ 2) = fun _ ↦ (1 : ℝ) by
        ext ω; simp [θPrev, hnorm_zCur ω], integral_const, probReal_univ, one_smul],
    mul_one] at hle; linarith

/-- Sharpness witness at `α = 1`, `μ = 1`, `η = 7 / 20` showing that the naive upper bound
`η < √(1 + α * μ / (amgdLtilde α μ) ^ 2) - 1` (from the sign-flipped expression
`α * μ - η * (amgdLtilde α μ) ^ 2 + η * amgdLtilde α μ`) does not imply
`amgdC2 α μ η < amgdC1 α μ η` or `amgdXi α μ η < 1`. -/
theorem not_thm_approx_convergence_naive_eta_threshold :
    let α : ℝ := 1; let μ : ℝ := 1; let η : ℝ := 7 / 20
    0 < η ∧ η < Real.sqrt (1 + α * μ / (amgdLtilde α μ) ^ 2) - 1 ∧
      α * μ - η * (amgdLtilde α μ) ^ 2 + η * amgdLtilde α μ ≠ amgdC1 α μ η ∧
      amgdC1 α μ η < amgdC2 α μ η ∧ 1 < amgdXi α μ η := by
  intro α μ η
  have hLt : amgdLtilde α μ = 1 := by norm_num [α, μ, amgdLtilde_def]
  have hsqrt : (27 / 20 : ℝ) < Real.sqrt (1 + α * μ / (amgdLtilde α μ) ^ 2) := by
    rw [hLt]; refine (Real.lt_sqrt (by norm_num)).2 ?_; norm_num [α, μ]
  have hC1 : amgdC1 α μ η = 3 / 10 := by rw [amgdC1_def, hLt]; norm_num [α, μ, η]
  have hC2 : amgdC2 α μ η = 329 / 400 := by rw [amgdC2_def, hLt]; norm_num [α, μ, η]
  have htypo : α * μ - η * (amgdLtilde α μ) ^ 2 + η * amgdLtilde α μ ≠ amgdC1 α μ η := by
    rw [hC1, hLt]; norm_num [α, μ, η]
  exact ⟨by norm_num [η], by dsimp only [η]; linarith, htypo, by rw [hC1, hC2]; norm_num,
    by rw [amgdXi_def, hC1, hC2]; exact lt_max_of_lt_left (by norm_num)⟩

/-! ### 2. Asymptotic threshold slopes and Remark 2 global obstructions -/

/-- Upper-tail affine regime of `cvarPhi`: whenever `Q z ≤ᵐ[P] θ`, `cvarPhi P τ Q θ z = θ`. -/
theorem cvarPhi_eq_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    {θ : ℝ} (hle : ∀ᵐ ω ∂P, Q z ω ≤ θ) (τ : ℝ) : cvarPhi P τ Q θ z = θ := by
  rw [cvarPhi_apply, integral_congr_ae (hle.mono fun _ hω ↦ max_eq_right (sub_nonpos.mpr hω)),
    integral_zero, mul_zero, add_zero]

/-- Lower-tail affine regime of `cvarPhi`: on a probability space, for `P`-integrable `Q z` with
`θ ≤ᵐ[P] Q z`, `cvarPhi P τ Q θ z = (1 - (1 - τ)⁻¹) * θ + (1 - τ)⁻¹ * ∫ ω, Q z ω ∂P`. -/
theorem cvarPhi_eq_of_ae_ge {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hQ : Integrable (Q z) P) {θ : ℝ}
    (hge : ∀ᵐ ω ∂P, θ ≤ Q z ω) (τ : ℝ) :
    cvarPhi P τ Q θ z = (1 - (1 - τ)⁻¹) * θ + (1 - τ)⁻¹ * ∫ ω, Q z ω ∂P := by
  rw [cvarPhi_apply, integral_congr_ae (hge.mono fun _ hω ↦ max_eq_left (sub_nonneg.mpr hω)),
    integral_sub hQ (integrable_const θ), integral_const, probReal_univ, one_smul]; ring

/-- For any probability measure `P`, `τ ∈ Set.Ioo 0 1`, `P`-integrable `Q z`, and `θ₁ ≤ θ₂`,
`cvarPhi P τ Q θ₂ z - cvarPhi P τ Q θ₁ z` lies in `[-(τ / (1 - τ)) * (θ₂ - θ₁), θ₂ - θ₁]`. -/
theorem cvarPhi_slope_bounds {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hQ : Integrable (Q z) P) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    -(τ / (1 - τ)) * (θ₂ - θ₁) ≤ cvarPhi P τ Q θ₂ z - cvarPhi P τ Q θ₁ z ∧
      cvarPhi P τ Q θ₂ z - cvarPhi P τ Q θ₁ z ≤ θ₂ - θ₁ := by
  have h1mτ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hi1 : Integrable (fun ω ↦ max (Q z ω - θ₁) 0) P :=
    (hQ.sub (integrable_const θ₁)).sup (integrable_zero Ω ℝ P)
  have hi2 : Integrable (fun ω ↦ max (Q z ω - θ₂) 0) P :=
    (hQ.sub (integrable_const θ₂)).sup (integrable_zero Ω ℝ P)
  have hint_le : ∫ ω, max (Q z ω - θ₂) 0 ∂P ≤ ∫ ω, max (Q z ω - θ₁) 0 ∂P :=
    integral_mono hi2 hi1 fun _ ↦ max_le_max_right 0 (by linarith)
  have hint_ge : ∫ ω, max (Q z ω - θ₁) 0 ∂P ≤ ∫ ω, max (Q z ω - θ₂) 0 ∂P + (θ₂ - θ₁) := by
    have hm : ∫ ω, max (Q z ω - θ₁) 0 ∂P ≤ ∫ ω, (max (Q z ω - θ₂) 0 + (θ₂ - θ₁)) ∂P :=
      integral_mono hi1 (hi2.add (integrable_const (θ₂ - θ₁))) fun ω ↦
        max_le (by linarith [le_max_left (Q z ω - θ₂) 0])
          (add_nonneg (le_max_right _ _) (sub_nonneg.mpr hθ))
    rwa [integral_add hi2 (integrable_const (θ₂ - θ₁)), integral_const, probReal_univ,
      one_smul] at hm
  rw [cvarPhi_apply, cvarPhi_apply, show θ₂ + (1 - τ)⁻¹ * ∫ ω, max (Q z ω - θ₂) 0 ∂P -
      (θ₁ + (1 - τ)⁻¹ * ∫ ω, max (Q z ω - θ₁) 0 ∂P) =
      (θ₂ - θ₁) - (1 - τ)⁻¹ * (∫ ω, max (Q z ω - θ₁) 0 ∂P - ∫ ω, max (Q z ω - θ₂) 0 ∂P) by ring]
  refine ⟨?_, by linarith [mul_nonneg (inv_nonneg.mpr h1mτ.le) (sub_nonneg.mpr hint_le)]⟩
  have hm := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hint_ge) (inv_nonneg.mpr h1mτ.le)
  have hcoef : (θ₂ - θ₁) - (1 - τ)⁻¹ * (θ₂ - θ₁) = -(τ / (1 - τ)) * (θ₂ - θ₁) := by
    have hne : 1 - τ ≠ 0 := h1mτ.ne'; field_simp; ring
  linarith

/-- Global strong-convexity obstruction for the unregularized OUU objective: for every probability
measure `P`, `τ ∈ Set.Ioo 0 1`, `κ : ℝ`, `zRef : EuclideanSpace ℝ (Fin d)`, `P`-integrable QoI
family `Q`, and `0 < μ`, `ouuObjective P τ κ zRef Q` is not `μ`-strongly convex on `Set.univ`. -/
theorem not_strongConvexOn_univ_ouuObjective {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    (κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hQ : ∀ z, Integrable (Q z) P)
    {μ : ℝ} (hμ : 0 < μ) :
    ¬ StrongConvexOn Set.univ μ (ouuObjective P τ κ zRef Q) := by
  intro hsc
  let K : ℝ := 1 + τ / (1 - τ); let t : ℝ := K / μ + 1
  have ht_pos : 0 < t :=
    add_pos (div_pos (add_pos zero_lt_one (div_pos hτ.1 (sub_pos.mpr hτ.2))) hμ) zero_lt_one
  let wNeg : ProdLp2 d := WithLp.toLp 2 (-t, zRef); let wPos : ProdLp2 d := WithLp.toLp 2 (t, zRef)
  let wZero : ProdLp2 d := WithLp.toLp 2 (0, zRef)
  have hmid : (1 / 2 : ℝ) • wNeg + (1 / 2 : ℝ) • wPos = wZero :=
    prodLp2_ext (by simp [wNeg, wPos, wZero]) (by
      simp only [WithLp.add_snd, WithLp.smul_snd, wNeg, wPos, wZero, WithLp.toLp_snd, ← add_smul]
      norm_num)
  have hnorm_sq : ‖wNeg - wPos‖ ^ 2 = 4 * t ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [wNeg, wPos, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      sub_self, norm_zero, Real.norm_eq_abs, sq_abs]; ring
  have hconv := hsc.2 (mem_univ wNeg) (mem_univ wPos)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hconv; rw [hmid, hnorm_sq] at hconv
  simp only [ouuObjective_apply, wNeg, wPos, wZero, WithLp.toLp_fst, WithLp.toLp_snd, sub_self,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    smul_eq_mul] at hconv
  have h_left := (cvarPhi_slope_bounds hτ (hQ zRef) (by linarith : -t ≤ 0)).1
  have h_right := (cvarPhi_slope_bounds hτ (hQ zRef) ht_pos.le).2
  have h_lin : μ * t ≤ K := le_of_mul_le_mul_right
    (by dsimp only [K]; nlinarith [hconv, h_left, h_right] : μ * t * t ≤ K * t) ht_pos
  have h_gt : K < μ * t := by
    dsimp only [t]; rw [mul_add, mul_div_cancel₀ K hμ.ne', mul_one]; linarith
  linarith

/-- Remark 2 sharpness for Assumption 3 (`HasLipschitzGrad`): on
`P = volume.restrict (Set.Icc (0 : ℝ) 1)` in dimension `d = 1`, the bounded QoI `Q z ω = ω ^ 2`
(`Qz z ω = 0`), whose pushforward density `(2 √y)⁻¹` on `(0, 1]` is unbounded near `0`, satisfies
`IsRegularQoI P 2 Q Qz` and `Q z ∈ L^∞(P)`, yet `ouuObjective P τ κ zRef Q` fails to have an
`L`-Lipschitz gradient for every `L : ℝ`. -/
theorem not_hasLipschitzGrad_ouuObjective_unbounded_pdf {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    (κ : ℝ) (zRef : EuclideanSpace ℝ (Fin 1)) :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let Q : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ ω ↦ ω ^ 2
    let Qz : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    IsRegularQoI P 2 Q Qz ∧ (∀ z, MemLp (Q z) ⊤ P) ∧
      ∀ L : ℝ, ¬ TauCeti.HasLipschitzGrad L (ouuObjective P τ κ zRef Q)
        (ouuGrad P τ κ zRef Q Qz) := by
  intro P Q Qz
  have hprob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hQ_top : ∀ z, MemLp (Q z) ⊤ P := fun z ↦ by
    refine memLp_top_of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ω)]; nlinarith [hω.1, hω.2]
  have h_atom : ∀ z, IsAtomFreeRV P (Q z) := fun z ↦ by
    rw [isAtomFreeRV_iff, nullSingletonClass_map_iff_measure_eq_zero
      (Continuous.aemeasurable (by fun_prop))]; intro c
    have hsub : {ω : ℝ | Q z ω = c} ⊆ ({Real.sqrt c, -Real.sqrt c} : Set ℝ) := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq] at hω
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (hω.trans (Real.sq_sqrt (hω ▸ sq_nonneg ω)).symm)
    exact measure_mono_null hsub (nonpos_iff_eq_zero.mp
      ((Measure.restrict_apply_le _ _).trans_eq ((Set.toFinite _).measure_zero volume)))
  have hreg : IsRegularQoI P 2 Q Qz := isRegularQoI_iff.mpr
    ⟨⟨by norm_num, ENNReal.ofNat_ne_top⟩, fun z ↦ ⟨(hQ_top z).mono_exponent le_top, h_atom z⟩,
      fun _ ↦ ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, integrable_const 1, 1, zero_lt_one,
        fun _ _ ↦ ae_of_all _ fun _ ↦ by simp [Q]⟩,
      ae_of_all _ fun ω z ↦ by simpa [Q, Qz] using hasFDerivAt_const (ω ^ 2) z,
      fun _ ↦ memLp_const 0⟩
  refine ⟨hreg, hQ_top, fun L hlip ↦ ?_⟩
  have h1mτ : 0 < 1 - τ := sub_pos.mpr hτ.2
  let M : ℝ := max L 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  let s : ℝ := min 1 (1 / (2 * (1 - τ) * M))
  have hs_pos : 0 < s := lt_min zero_lt_one (by positivity)
  let w₁ : ProdLp2 1 := WithLp.toLp 2 (s ^ 2, zRef); let w₀ : ProdLp2 1 := WithLp.toLp 2 (0, zRef)
  have hm (c : ℝ) : MeasurableSet {ω : ℝ | c ≤ Q zRef ω} :=
    measurableSet_le measurable_const (Continuous.measurable (by fun_prop) : Measurable (Q zRef))
  have hP₁ : P.real {ω : ℝ | s ^ 2 ≤ Q zRef ω} = 1 - s := by
    have hset : {ω : ℝ | s ^ 2 ≤ Q zRef ω} ∩ Set.Icc 0 1 = Set.Icc s 1 := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Q]
      exact ⟨fun ⟨hsq, h0, h1⟩ ↦ ⟨(sq_le_sq₀ hs_pos.le h0).mp hsq, h1⟩,
        fun ⟨hsω, h1⟩ ↦ ⟨(sq_le_sq₀ hs_pos.le (hs_pos.le.trans hsω)).mpr hsω,
          ⟨hs_pos.le.trans hsω, h1⟩⟩⟩
    dsimp only [P]; rw [measureReal_def, Measure.restrict_apply (hm _), hset, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_left _ _))]
  have hP₀ : P.real {ω : ℝ | (0 : ℝ) ≤ Q zRef ω} = 1 := by
    have hset : {ω : ℝ | (0 : ℝ) ≤ Q zRef ω} ∩ Set.Icc 0 1 = Set.Icc 0 1 := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Q]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨sq_nonneg ω, h⟩⟩
    dsimp only [P]; rw [measureReal_def, Measure.restrict_apply (hm _), hset, Real.volume_Icc]
    norm_num
  have hfst_le : (1 - τ)⁻¹ * s ≤ ‖ouuGrad P τ κ zRef Q Qz w₁ - ouuGrad P τ κ zRef Q Qz w₀‖ := by
    have hfst : |(ouuGrad P τ κ zRef Q Qz w₁ - ouuGrad P τ κ zRef Q Qz w₀).fst| =
        (1 - τ)⁻¹ * s := by
      rw [WithLp.sub_fst, ouuGrad_apply, ouuGrad_apply]
      simp only [w₁, w₀, WithLp.toLp_fst, WithLp.toLp_snd, ouuGradTheta_apply, hP₁, hP₀]
      rw [show (1 - (1 - τ)⁻¹ * (1 - s)) - (1 - (1 - τ)⁻¹ * 1) = (1 - τ)⁻¹ * s by ring,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr h1mτ.le) hs_pos.le)]
    rw [← hfst]; refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hnorm_w : ‖w₁ - w₀‖ = s ^ 2 := (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg s)).mp (by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [w₁, w₀, Real.norm_eq_abs, sq_abs])
  have hbound : (1 - τ)⁻¹ * s ≤ M * s ^ 2 := hfst_le.trans ((hlip.lipschitz w₁ w₀).trans
    (by rw [hnorm_w]; exact mul_le_mul_of_nonneg_right (le_max_left L 1) (sq_nonneg s)))
  have hdiv : (1 - τ)⁻¹ ≤ M * s :=
    le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hbound) hs_pos
  have hMs : M * s ≤ (1 - τ)⁻¹ / 2 := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right 1 (1 / (2 * (1 - τ) * M))) hM_pos.le
    have hneτ : 1 - τ ≠ 0 := h1mτ.ne'; have hneM : M ≠ 0 := hM_pos.ne'
    rwa [show M * (1 / (2 * (1 - τ) * M)) = (1 - τ)⁻¹ / 2 by field_simp] at hmul
  linarith [inv_pos.mpr h1mτ]

/-! ### 3. Active-band strong convexity and global smoothness on the linear-uniform OUU model -/

private lemma strongConvexOn_of_grad_mono_on {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} (hS : Convex ℝ S) {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hmono : ∀ x ∈ S, ∀ y ∈ S, μ * ‖y - x‖ ^ 2 ≤ ⟪g y - g x, y - x⟫_ℝ) :
    StrongConvexOn S μ f := by
  have htan : ∀ x ∈ S, ∀ y ∈ S, f x + ⟪g x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
    intro x hx y hy
    let γ : ℝ → E := fun t ↦ x + t • (y - x)
    let lo : ℝ → ℝ := fun s ↦ f x + s * ⟪g x, y - x⟫_ℝ + μ / 2 * s ^ 2 * ‖y - x‖ ^ 2
    have hγ_mem : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ S := fun t ht ↦ by
      rw [show γ t = (1 - t) • x + t • y by simp [γ, sub_smul, smul_sub]; abel]
      exact hS hx hy (sub_nonneg.mpr ht.2.le) ht.1 (by ring)
    have hB_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ f (γ s)) ⟪g (γ t), y - x⟫_ℝ t := fun t ↦ by
      have hγ : HasDerivAt γ (y - x) t := by
        simpa only [γ, id_eq, one_smul] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
      simpa [Function.comp_def, innerSL_apply_apply] using (hd (γ t)).comp_hasDerivAt t hγ
    have hlo_deriv : ∀ t : ℝ, HasDerivAt lo (⟪g x, y - x⟫_ℝ + μ * t * ‖y - x‖ ^ 2) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ f x + s * ⟪g x, y - x⟫_ℝ) ⟪g x, y - x⟫_ℝ t := by
        simpa using ((hasDerivAt_id t).mul_const ⟪g x, y - x⟫_ℝ).const_add (f x)
      have h2 : HasDerivAt (fun s : ℝ ↦ μ / 2 * s ^ 2 * ‖y - x‖ ^ 2) (μ * t * ‖y - x‖ ^ 2) t := by
        convert ((hasDerivAt_pow 2 t).const_mul (μ / 2)).mul_const (‖y - x‖ ^ 2) using 1; ring
      exact h1.add h2
    simpa [lo, γ] using image_le_of_deriv_right_le_deriv_boundary
      (fun t _ ↦ (hlo_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hlo_deriv t).hasDerivWithinAt) (by simp [lo, γ])
      (fun t _ ↦ (hB_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hB_deriv t).hasDerivWithinAt)
      (fun t ht ↦ by
        rcases ht.1.eq_or_lt with rfl | htpos
        · simp [γ]
        · have hm := hmono x hx (γ t) (hγ_mem t ht)
          rw [show γ t - x = t • (y - x) by simp [γ], norm_smul, Real.norm_of_nonneg htpos.le,
            mul_pow, real_inner_smul_right, inner_sub_left] at hm
          linarith [le_of_mul_le_mul_left
            (by linarith : t * (μ * t * ‖y - x‖ ^ 2) ≤ t * (⟪g (γ t), y - x⟫_ℝ - ⟪g x, y - x⟫_ℝ))
            htpos])
      (right_mem_Icc.mpr zero_le_one)
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let z : E := a • x + b • y
  have h1 := htan z (hS hx hy ha hb hab) x hx; have h2 := htan z (hS hx hy ha hb hab) y hy
  rw [show x - z = b • (x - y) by
      rw [show x - (a • x + b • y) = (1 - a) • x - b • y by module, show 1 - a = b by linarith,
        smul_sub],
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg hb, mul_pow] at h1
  rw [show y - z = (-a) • (x - y) by
      rw [show y - (a • x + b • y) = -a • x + (1 - b) • y by module, show 1 - b = a by linarith];
      module,
    real_inner_smul_right, norm_smul, norm_neg, Real.norm_of_nonneg ha, mul_pow] at h2
  have hm1 := mul_le_mul_of_nonneg_left h1 ha; have hm2 := mul_le_mul_of_nonneg_left h2 hb
  simp only [smul_eq_mul]
  have hcomb : (a + b) * f z + a * b * (a + b) * (μ / 2 * ‖x - y‖ ^ 2) ≤ a * f x + b * f y := by
    linarith
  rw [hab, one_mul, mul_one] at hcomb; linarith

private def linUnifP : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
private def linUnifVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
private def linUnifQ (z : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) : ℝ := ⟪linUnifVec, z⟫_ℝ + ω
private def linUnifQz : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun _ _ ↦ linUnifVec

private lemma linUnifVec_norm_sq : ‖linUnifVec‖ ^ 2 = 5 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [linUnifVec]; norm_num

private lemma linUnif_memLp_top (z : EuclideanSpace ℝ (Fin 2)) :
    MemLp (linUnifQ z) ⊤ linUnifP := by
  refine memLp_top_of_bound ((continuous_const.add continuous_id').aestronglyMeasurable)
    (|⟪linUnifVec, z⟫_ℝ| + 1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
  rw [Real.norm_eq_abs, show linUnifQ z ω = ⟪linUnifVec, z⟫_ℝ + ω from rfl]
  exact (abs_add_le _ _).trans (add_le_add_right (by rw [abs_of_nonneg hω.1]; exact hω.2) _)

private lemma linUnif_convexOn_ouuObjective {κ : ℝ} (hκ : 0 ≤ κ) :
    ConvexOn ℝ Set.univ (ouuObjective linUnifP (7 / 10) κ 0 linUnifQ) := by
  have hprob : IsProbabilityMeasure linUnifP := ⟨by simp [linUnifP]⟩
  have hreg : IsRegularQoI linUnifP 2 linUnifQ linUnifQz := isRegularQoI_linear_uniform_witness.1
  refine convexOn_ouuObjective_of_ae_convexOn (by norm_num) hκ 0 (fun z ↦ hreg.integrable z)
    (ae_of_all _ fun ω ↦ ⟨convex_univ, fun z₁ _ z₂ _ a b _ _ hab ↦ ?_⟩)
  simp only [linUnifQ, inner_add_right, inner_smul_right, smul_eq_mul]
  rw [show a * (⟪linUnifVec, z₁⟫_ℝ + ω) + b * (⟪linUnifVec, z₂⟫_ℝ + ω) =
    a * ⟪linUnifVec, z₁⟫_ℝ + b * ⟪linUnifVec, z₂⟫_ℝ + (a + b) * ω by ring, hab, one_mul]

private lemma linUnif_tail_prob (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    linUnifP.real {ω : ℝ | θ ≤ linUnifQ z ω} = max (1 - max 0 (θ - ⟪linUnifVec, z⟫_ℝ)) 0 := by
  set u := θ - ⟪linUnifVec, z⟫_ℝ
  have hset : {ω : ℝ | θ ≤ linUnifQ z ω} = Set.Ici u := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Ici, linUnifQ, u]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hinter : Set.Ici u ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (max 0 u) 1 := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, max_le_iff]; tauto
  dsimp only [linUnifP]
  rw [hset, measureReal_def, Measure.restrict_apply measurableSet_Ici, hinter, Real.volume_Icc]
  rcases le_total 0 (1 - max 0 u) with hnn | hnp
  · rw [ENNReal.toReal_ofReal hnn, max_eq_left hnn]
  · rw [ENNReal.ofReal_of_nonpos hnp, ENNReal.toReal_zero, max_eq_right hnp]

private lemma linUnif_ouuGrad_sub (zRef : EuclideanSpace ℝ (Fin 2)) (w₁ w₂ : ProdLp2 2) :
    let v : ProdLp2 2 := WithLp.toLp 2 (1, -linUnifVec)
    let ψ : ℝ → ℝ := fun u ↦ max (1 - max 0 u) 0
    let u₁ : ℝ := w₁.fst - ⟪linUnifVec, w₁.snd⟫_ℝ
    let u₂ : ℝ := w₂.fst - ⟪linUnifVec, w₂.snd⟫_ℝ
    ouuGrad linUnifP (7 / 10) 1 zRef linUnifQ linUnifQz w₁ -
        ouuGrad linUnifP (7 / 10) 1 zRef linUnifQ linUnifQz w₂ =
      (-(10 / 3 : ℝ) * (ψ u₁ - ψ u₂)) • v + WithLp.toLp 2 (0, (2 : ℝ) • (w₁.snd - w₂.snd)) := by
  intro v ψ u₁ u₂
  have hprob : IsProbabilityMeasure linUnifP := ⟨by simp [linUnifP]⟩
  have hreg : IsRegularQoI linUnifP 2 linUnifQ linUnifQz := isRegularQoI_linear_uniform_witness.1
  have hind : ∀ w : ProdLp2 2,
      ∫ ω, Set.indicator {ω | w.fst ≤ linUnifQ w.snd ω} (linUnifQz w.snd) ω ∂linUnifP =
        ψ (w.fst - ⟪linUnifVec, w.snd⟫_ℝ) • linUnifVec := fun w ↦ by
    rw [integral_indicator₀ (nullMeasurableSet_le aemeasurable_const (hreg.aemeasurable w.snd))]
    simp only [linUnifQz, setIntegral_const, linUnif_tail_prob, ψ]
  refine prodLp2_ext ?_ ?_
  · rw [WithLp.sub_fst, WithLp.add_fst, WithLp.smul_fst]
    simp only [ouuGrad_apply, WithLp.toLp_fst, ouuGradTheta_apply, linUnif_tail_prob, v, ψ, u₁, u₂,
      smul_eq_mul]; ring
  · rw [WithLp.sub_snd, WithLp.add_snd, WithLp.smul_snd]
    simp only [ouuGrad_apply, WithLp.toLp_snd, ouuGradZ_apply, hind, v, u₁, u₂]; module

private lemma linUnif_hasLipschitzGrad (zRef : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.HasLipschitzGrad 22 (ouuObjective linUnifP (7 / 10) 1 zRef linUnifQ)
      (ouuGrad linUnifP (7 / 10) 1 zRef linUnifQ linUnifQz) := by
  have hprob : IsProbabilityMeasure linUnifP := ⟨by simp [linUnifP]⟩
  have hreg : IsRegularQoI linUnifP 2 linUnifQ linUnifQz := isRegularQoI_linear_uniform_witness.1
  refine TauCeti.hasLipschitzGrad_iff.mpr
    ⟨by norm_num, fun w ↦ hasFDerivAt_ouuObjective hreg (7 / 10) 1 zRef w, fun w₁ w₂ ↦ ?_⟩
  let v : ProdLp2 2 := WithLp.toLp 2 (1, -linUnifVec)
  let ψ : ℝ → ℝ := fun u ↦ max (1 - max 0 u) 0
  let u₁ : ℝ := w₁.fst - ⟪linUnifVec, w₁.snd⟫_ℝ
  let u₂ : ℝ := w₂.fst - ⟪linUnifVec, w₂.snd⟫_ℝ
  have hv_sq : ‖v‖ ^ 2 = 6 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_neg,
      linUnifVec_norm_sq]; norm_num
  have hψ_lip : |ψ u₁ - ψ u₂| ≤ |u₁ - u₂| := by
    have h1 : |max (1 - max 0 u₁) 0 - max (1 - max 0 u₂) 0| ≤
        |(1 - max 0 u₁) - (1 - max 0 u₂)| := by
      simpa only [Real.dist_eq, one_mul, NNReal.coe_one, id_eq] using
        (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul (1 - max 0 u₁) (1 - max 0 u₂)
    have h2 : |max (0 : ℝ) u₁ - max 0 u₂| ≤ |u₁ - u₂| := by
      simpa only [Real.dist_eq, one_mul, NNReal.coe_one, id_eq, max_comm (0 : ℝ)] using
        (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul u₁ u₂
    exact h1.trans (by simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using h2)
  have hu_in : u₁ - u₂ = ⟪v, w₁ - w₂⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    change (w₁.fst - ⟪linUnifVec, w₁.snd⟫_ℝ) - (w₂.fst - ⟪linUnifVec, w₂.snd⟫_ℝ) =
      ⟪(1 : ℝ), w₁.fst - w₂.fst⟫_ℝ + ⟪-linUnifVec, w₁.snd - w₂.snd⟫_ℝ
    simp only [inner_neg_left, inner_sub_right, RCLike.inner_apply, conj_trivial]; ring
  have hterm1 : ‖(-(10 / 3 : ℝ) * (ψ u₁ - ψ u₂)) • v‖ ≤ 20 * ‖w₁ - w₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_neg (by norm_num : -(10 / 3 : ℝ) < 0),
      neg_neg]
    calc (10 / 3 : ℝ) * |ψ u₁ - ψ u₂| * ‖v‖
        ≤ (10 / 3 : ℝ) * |⟪v, w₁ - w₂⟫_ℝ| * ‖v‖ := by rw [← hu_in]; gcongr
      _ ≤ (10 / 3 : ℝ) * (‖v‖ * ‖w₁ - w₂‖) * ‖v‖ := by
          gcongr; exact abs_real_inner_le_norm v (w₁ - w₂)
      _ = 20 * ‖w₁ - w₂‖ := by rw [show (10 / 3 : ℝ) * (‖v‖ * ‖w₁ - w₂‖) * ‖v‖ =
          (10 / 3 : ℝ) * ‖v‖ ^ 2 * ‖w₁ - w₂‖ by ring, hv_sq]; ring
  have hterm2 : ‖(WithLp.toLp 2 (0, (2 : ℝ) • (w₁.snd - w₂.snd)) : ProdLp2 2)‖ ≤ 2 * ‖w₁ - w₂‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0 : ℝ)‖ ^ 2 + ‖(2 : ℝ) • (w₁ - w₂).snd‖ ^ 2 ≤ (2 * ‖w₁ - w₂‖) ^ 2
    rw [norm_zero, zero_pow two_ne_zero, zero_add, norm_smul, Real.norm_of_nonneg zero_le_two,
      mul_pow, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [sq_nonneg ‖(w₁ - w₂).fst‖]
  rw [linUnif_ouuGrad_sub zRef w₁ w₂]
  exact (norm_add_le _ _).trans (by linarith)

/-- Positive local-strong-convexity and global-smoothness bridge on the `d = 2` linear-uniform OUU
model (`P = volume.restrict (Set.Icc (0 : ℝ) 1)`, `Q z ω = ⟪c, z⟫_ℝ + ω`, `c = ![1, 2]`,
`τ = 7 / 10`, `κ = 1`), where `Q z ∈ L^∞(P)` has constant positive density `1` on
`[⟪c, z⟫_ℝ, ⟪c, z⟫_ℝ + 1]`: `ouuObjective` is `(1 / 4)`-strongly convex on the active quantile band
`S = {w | ⟪c, w.snd⟫_ℝ ≤ w.fst ∧ w.fst ≤ ⟪c, w.snd⟫_ℝ + 1}` and globally `22`-smooth on
`Set.univ`. -/
theorem ouuObjective_local_strongConvexOn_and_hasLipschitzGrad (zRef : EuclideanSpace ℝ (Fin 2)) :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let Q : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun z ω ↦ ⟪c, z⟫_ℝ + ω
    let Qz : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ c
    let S : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :=
      {w | ⟪c, w.snd⟫_ℝ ≤ w.fst ∧ w.fst ≤ ⟪c, w.snd⟫_ℝ + 1}
    IsRegularQoI P 2 Q Qz ∧ (∀ z, MemLp (Q z) ⊤ P) ∧
      StrongConvexOn S (1 / 4 : ℝ) (ouuObjective P (7 / 10) 1 zRef Q) ∧
      TauCeti.HasLipschitzGrad 22 (ouuObjective P (7 / 10) 1 zRef Q)
        (ouuGrad P (7 / 10) 1 zRef Q Qz) := by
  intro P c Q Qz S; have hsmooth := linUnif_hasLipschitzGrad zRef
  have hS_conv : Convex ℝ S := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    rw [Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, inner_add_right,
      inner_smul_right, smul_eq_mul]
    exact ⟨by nlinarith [hw₁.1, hw₂.1], by nlinarith [hw₁.2, hw₂.2, hab]⟩
  have hsc : StrongConvexOn S (1 / 4 : ℝ) (ouuObjective P (7 / 10) 1 zRef Q) := by
    refine strongConvexOn_of_grad_mono_on hS_conv hsmooth.hasFDerivAt fun w₁ hw₁ w₂ hw₂ ↦ ?_
    rw [Set.mem_ofPred_eq] at hw₁ hw₂
    have hu₁0 : 0 ≤ w₁.fst - ⟪linUnifVec, w₁.snd⟫_ℝ := sub_nonneg.mpr hw₁.1
    have hu₁1 : w₁.fst - ⟪linUnifVec, w₁.snd⟫_ℝ ≤ 1 := sub_le_iff_le_add'.mpr hw₁.2
    have hu₂0 : 0 ≤ w₂.fst - ⟪linUnifVec, w₂.snd⟫_ℝ := sub_nonneg.mpr hw₂.1
    have hu₂1 : w₂.fst - ⟪linUnifVec, w₂.snd⟫_ℝ ≤ 1 := sub_le_iff_le_add'.mpr hw₂.2
    have hsub := linUnif_ouuGrad_sub zRef w₂ w₁; dsimp only at hsub
    rw [hsub, max_eq_right hu₂0, max_eq_left (sub_nonneg.mpr hu₂1),
      max_eq_right hu₁0, max_eq_left (sub_nonneg.mpr hu₁1)]
    set a := w₂.fst - w₁.fst; set b := ⟪linUnifVec, w₂.snd - w₁.snd⟫_ℝ
    have hub : (1 - (w₂.fst - ⟪linUnifVec, w₂.snd⟫_ℝ)) -
        (1 - (w₁.fst - ⟪linUnifVec, w₁.snd⟫_ℝ)) = -(a - b) := by simp [a, b, inner_sub_right]; ring
    have hin_v : ⟪(WithLp.toLp 2 (1, -linUnifVec) : ProdLp2 2), w₂ - w₁⟫_ℝ = a - b := by
      rw [WithLp.prod_inner_apply]
      change ⟪(1 : ℝ), a⟫_ℝ + ⟪-linUnifVec, w₂.snd - w₁.snd⟫_ℝ = a - b
      simp only [inner_neg_left, RCLike.inner_apply, conj_trivial, b]; ring
    have hin_z : ⟪(WithLp.toLp 2 (0, (2 : ℝ) • (w₂.snd - w₁.snd)) : ProdLp2 2), w₂ - w₁⟫_ℝ =
        2 * ‖w₂.snd - w₁.snd‖ ^ 2 := by
      rw [WithLp.prod_inner_apply]
      change ⟪(0 : ℝ), a⟫_ℝ + ⟪(2 : ℝ) • (w₂.snd - w₁.snd), w₂.snd - w₁.snd⟫_ℝ = _
      rw [inner_zero_left, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [hub, inner_add_left, real_inner_smul_left, hin_v, hin_z,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs, sq_abs]
    have hcs_sq : b ^ 2 ≤ 5 * ‖w₂.snd - w₁.snd‖ ^ 2 := by
      simpa only [sq_abs, mul_pow, linUnifVec_norm_sq] using (sq_le_sq₀ (abs_nonneg _)
        (by positivity)).mpr (abs_real_inner_le_norm linUnifVec (w₂.snd - w₁.snd))
    nlinarith [sq_nonneg (a - b), sq_nonneg (5 * a - 6 * b), hcs_sq]
  exact ⟨isRegularQoI_linear_uniform_witness.1, linUnif_memLp_top, hsc, hsmooth⟩

/-! ### 4. End-to-end AMGD contraction witness on the regularized OUU objective -/

private def linUnifJReg (w : ProdLp2 2) : ℝ :=
  ouuObjective linUnifP (7 / 10) 1 0 linUnifQ w + (1 / 2 : ℝ) * w.fst ^ 2
private def linUnifGReg (w : ProdLp2 2) : ProdLp2 2 :=
  ouuGrad linUnifP (7 / 10) 1 0 linUnifQ linUnifQz w + WithLp.toLp 2 (w.fst, 0)

private lemma linUnifJReg_strong_and_smooth :
    StrongConvexOn Set.univ (1 : ℝ) linUnifJReg ∧
      TauCeti.HasLipschitzGrad 23 linUnifJReg linUnifGReg := by
  have hsc : StrongConvexOn Set.univ (1 : ℝ) linUnifJReg := by
    rw [strongConvexOn_iff_convex,
      show (fun w : ProdLp2 2 ↦ linUnifJReg w - (1 : ℝ) / 2 * ‖w‖ ^ 2) =
        ouuObjective linUnifP (7 / 10) (1 / 2) 0 linUnifQ by
        ext w; rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
        simp only [linUnifJReg, ouuObjective_apply, sub_zero]; ring]
    exact linUnif_convexOn_ouuObjective (by norm_num)
  have hsmooth_ouu := linUnif_hasLipschitzGrad 0
  refine ⟨hsc, TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩⟩
  · have hf_reg : HasFDerivAt (fun x : ProdLp2 2 ↦ (1 / 2 : ℝ) * x.fst ^ 2)
        ((1 / 2 : ℝ) • ((2 * w.fst) • WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) w := by
      simpa using (((WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt (x := w)).pow
        2).const_mul (1 / 2 : ℝ)
    refine (hsmooth_ouu.hasFDerivAt w |>.add hf_reg).congr_fderiv ?_
    ext δw; have h1 : δw.ofLp.1 = δw.fst := rfl
    simp only [linUnifGReg, add_apply, smul_apply, WithLp.fstL_apply, innerSL_apply_apply,
      inner_add_left, WithLp.prod_inner_apply, inner_zero_left, add_zero, RCLike.inner_apply,
      conj_trivial, smul_eq_mul]; rw [h1]; ring
  · have hl1 := hsmooth_ouu.lipschitz w₁ w₂
    have hl2 : ‖(WithLp.toLp 2 (w₁.fst, (0 : EuclideanSpace ℝ (Fin 2))) : ProdLp2 2) -
        WithLp.toLp 2 (w₂.fst, 0)‖ ≤ ‖w₁ - w₂‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, sub_self,
        norm_zero]; nlinarith [sq_nonneg ‖(w₁ - w₂).snd‖]
    rw [show linUnifGReg w₁ - linUnifGReg w₂ =
      (ouuGrad linUnifP (7 / 10) 1 0 linUnifQ linUnifQz w₁ -
        ouuGrad linUnifP (7 / 10) 1 0 linUnifQ linUnifQz w₂) +
        (WithLp.toLp 2 (w₁.fst, 0) - WithLp.toLp 2 (w₂.fst, 0)) by dsimp only [linUnifGReg]; abel]
    exact (norm_add_le _ _).trans (by linarith)

private def dyadicCell (n : ℕ) (ω : ℝ) : ℕ :=
  min (2 ^ n - 1) ⌊(2 : ℝ) ^ n * max 0 ω⌋₊

@[instance_reducible]
private def dyadicFiltration (n : ℕ) : MeasurableSpace ℝ :=
  MeasurableSpace.comap (dyadicCell n) ⊤

private lemma dyadicCell_lt (n : ℕ) (ω : ℝ) : dyadicCell n ω < 2 ^ n :=
  Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (pow_pos zero_lt_two n) zero_lt_one)

private lemma dyadicCell_succ_div_two (n : ℕ) (ω : ℝ) :
    dyadicCell n ω = dyadicCell (n + 1) ω / 2 := by
  let x : ℝ := (2 : ℝ) ^ n * max 0 ω
  have hx : 0 ≤ x := mul_nonneg (by positivity) (le_max_left 0 ω)
  let k : ℕ := ⌊x⌋₊
  have hk_le : (k : ℝ) ≤ x := Nat.floor_le hx
  have hk_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have h2x : (2 : ℝ) ^ (n + 1) * max 0 ω = 2 * x := by rw [pow_succ']; ring
  have hfl_le : 2 * k ≤ ⌊(2 : ℝ) ^ (n + 1) * max 0 ω⌋₊ := by
    rw [h2x]; exact Nat.le_floor (by push_cast; linarith)
  have hfl_lt : ⌊(2 : ℝ) ^ (n + 1) * max 0 ω⌋₊ < 2 * k + 2 := by
    rw [h2x]; exact (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith)
  have hfl_div : ⌊(2 : ℝ) ^ (n + 1) * max 0 ω⌋₊ / 2 = k := by omega
  have hN : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 zero_lt_two
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
  dsimp only [dyadicCell]
  rw [hpow]
  change min (2 ^ n - 1) k = min (2 * 2 ^ n - 1) ⌊(2 : ℝ) ^ (n + 1) * max 0 ω⌋₊ / 2
  simp only [min_def]
  split_ifs <;> omega

private lemma dyadicCell_eq_on_Ico {n idx : ℕ} (hidx : idx < 2 ^ n) {ω : ℝ}
    (hω : ω ∈ Set.Ico ((idx : ℝ) / 2 ^ n) (((idx : ℝ) + 1) / 2 ^ n)) :
    dyadicCell n ω = idx := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hω_nn : 0 ≤ ω := le_trans (div_nonneg (Nat.cast_nonneg idx) hpos.le) hω.1
  have hlo : (idx : ℝ) ≤ (2 : ℝ) ^ n * max 0 ω := by
    rw [max_eq_right hω_nn]; exact (div_le_iff₀' hpos).mp hω.1
  have hhi : (2 : ℝ) ^ n * max 0 ω < (idx : ℝ) + 1 := by
    rw [max_eq_right hω_nn]; exact (lt_div_iff₀' hpos).mp hω.2
  have hfl : ⌊(2 : ℝ) ^ n * max 0 ω⌋₊ = idx :=
    (Nat.floor_eq_iff (mul_nonneg hpos.le (le_max_left _ _))).mpr ⟨hlo, hhi⟩
  rw [dyadicCell, hfl]; omega

private lemma measurable_dyadicCell (n : ℕ) : Measurable (dyadicCell n) := by
  have hfl : Measurable (fun x : ℝ ↦ ⌊x⌋₊) := by
    intro s _
    rw [← Set.biUnion_preimage_singleton]
    refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
    rcases k with _ | k
    · convert measurableSet_Iio (a := (1 : ℝ)) using 1
      ext x; simp
    · convert measurableSet_Ico (a := ((k + 1 : ℕ) : ℝ)) (b := ((k + 1 : ℕ) : ℝ) + 1) using 1
      ext x
      by_cases hx : 0 ≤ x
      · simp [Nat.floor_eq_iff hx]
      · have h0 : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos (not_le.mp hx).le
        simp only [Set.mem_preimage, Set.mem_singleton_iff, h0, Set.mem_Ico]
        exact ⟨fun h ↦ by omega,
          fun ⟨hle, _⟩ ↦ by linarith [(Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ (k + 1 : ℕ))]⟩
  have hcont : Continuous (fun ω : ℝ ↦ (2 : ℝ) ^ n * max 0 ω) := by fun_prop
  have hmin : Measurable (fun k : ℕ ↦ min (2 ^ n - 1) k) := fun _ _ ↦ .of_discrete
  exact hmin.comp (hfl.comp hcont.measurable)

private lemma dyadicFiltration_le (n : ℕ) :
    dyadicFiltration n ≤ (inferInstance : MeasurableSpace ℝ) :=
  (measurable_dyadicCell n).comap_le

private lemma monotone_dyadicFiltration : Monotone dyadicFiltration := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hcomp : dyadicCell n = (fun k ↦ k / 2) ∘ dyadicCell (n + 1) :=
    funext (dyadicCell_succ_div_two n)
  dsimp only [dyadicFiltration]
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono le_top

private lemma dyadicFiltration_strictLt_succ (n : ℕ) :
    dyadicFiltration n < dyadicFiltration (n + 1) := by
  refine lt_of_le_not_ge (monotone_dyadicFiltration (Nat.le_succ n)) fun hle ↦ ?_
  have hm_succ : MeasurableSet[dyadicFiltration (n + 1)] (dyadicCell (n + 1) ⁻¹' {0}) :=
    ⟨{0}, trivial, rfl⟩
  rcases hle _ hm_succ with ⟨T, _, hT⟩
  have h0n : dyadicCell n 0 = 0 := by simp [dyadicCell]
  have h0s : dyadicCell (n + 1) 0 = 0 := by simp [dyadicCell]
  have hx : (1 : ℝ) / (2 : ℝ) ^ (n + 1) ∈
      Set.Ico (((0 : ℕ) : ℝ) / 2 ^ n) ((((0 : ℕ) : ℝ) + 1) / 2 ^ n) := by
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    rw [Nat.cast_zero, zero_div]
    refine ⟨by positivity, ?_⟩
    rw [zero_add, pow_succ', div_lt_div_iff₀ (by positivity) hpos]
    linarith
  have hxn : dyadicCell n (1 / (2 : ℝ) ^ (n + 1)) = 0 :=
    dyadicCell_eq_on_Ico (pow_pos zero_lt_two n) hx
  have h1_lt : 1 < 2 ^ (n + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right zero_lt_two (Nat.succ_pos n)
    omega
  have hxs_mem : (1 : ℝ) / (2 : ℝ) ^ (n + 1) ∈
      Set.Ico (((1 : ℕ) : ℝ) / 2 ^ (n + 1)) ((((1 : ℕ) : ℝ) + 1) / 2 ^ (n + 1)) := by
    have hpos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    rw [Nat.cast_one]
    exact ⟨le_rfl, div_lt_div_of_pos_right (by norm_num) hpos⟩
  have hxs : dyadicCell (n + 1) (1 / (2 : ℝ) ^ (n + 1)) = 1 :=
    dyadicCell_eq_on_Ico h1_lt hxs_mem
  have h0_mem : (0 : ℝ) ∈ dyadicCell (n + 1) ⁻¹' {0} := by simp [h0s]
  rw [← hT, Set.mem_preimage, h0n, ← hxn] at h0_mem
  have hx_mem : (1 : ℝ) / (2 : ℝ) ^ (n + 1) ∈ dyadicCell (n + 1) ⁻¹' {0} := by
    rwa [← hT, Set.mem_preimage]
  rw [Set.mem_preimage, Set.mem_singleton_iff, hxs] at hx_mem
  exact one_ne_zero hx_mem

private lemma dyadicFiltration_lt_borel (n : ℕ) :
    dyadicFiltration n < (inferInstance : MeasurableSpace ℝ) :=
  lt_of_lt_of_le (dyadicFiltration_strictLt_succ n) (dyadicFiltration_le (n + 1))

private lemma stronglyMeasurable_comp_dyadicCell {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (f : ℕ → E) :
    StronglyMeasurable[dyadicFiltration n] (fun ω ↦ f (dyadicCell n ω)) := by
  have heq : (fun ω ↦ f (dyadicCell n ω)) = fun ω ↦
      ∑ i ∈ Finset.range (2 ^ n), (dyadicCell n ⁻¹' {i}).indicator (fun _ ↦ f i) ω := by
    ext ω
    have hlt : dyadicCell n ω ∈ Finset.range (2 ^ n) := Finset.mem_range.mpr (dyadicCell_lt n ω)
    rw [Finset.sum_eq_single (dyadicCell n ω)]
    · simp
    · intro i _ hne; simp [Set.indicator_of_notMem, hne.symm]
    · intro habs; exact False.elim (habs hlt)
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    stronglyMeasurable_const.indicator ⟨{i}, trivial, rfl⟩

private lemma memLp_comp_dyadicCell {E : Type*} [NormedAddCommGroup E]
    (P : Measure ℝ) [IsFiniteMeasure P] (n : ℕ) (f : ℕ → E) :
    MemLp (fun ω ↦ f (dyadicCell n ω)) 2 P :=
  (MemLp.of_bound
    ((stronglyMeasurable_comp_dyadicCell n f).mono (dyadicFiltration_le n)).aestronglyMeasurable
    (∑ i ∈ Finset.range (2 ^ n), ‖f i‖)
    (ae_of_all _ fun ω ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (dyadicCell_lt n ω))) :
    MemLp (fun ω ↦ f (dyadicCell n ω)) ⊤ P).mono_exponent le_top

private lemma not_stronglyMeasurable_dyadicFiltration_of_ne {n : ℕ} {f : ℝ → ℝ}
    {x y : ℝ} (hcell : dyadicCell n x = dyadicCell n y) (hne : f x ≠ f y) :
    ¬ StronglyMeasurable[dyadicFiltration n] f := by
  intro hf
  have hm : MeasurableSet[dyadicFiltration n] (f ⁻¹' {f x}) :=
    (measurableSet_singleton (f x)).preimage hf.measurable
  rcases hm with ⟨T, _, hT⟩
  have hx : x ∈ f ⁻¹' {f x} := rfl
  rw [← hT, Set.mem_preimage, hcell] at hx
  have hy : y ∈ f ⁻¹' {f x} := by rwa [← hT, Set.mem_preimage]
  exact hne (Set.mem_singleton_iff.mp hy).symm

private lemma linUnifJReg_shifted_hasDerivAt (z : EuclideanSpace ℝ (Fin 2)) (δ θ' : ℝ) :
    HasDerivAt (fun s : ℝ ↦ linUnifJReg (WithLp.toLp 2 (s, z)) + δ * s)
      ((linUnifGReg (WithLp.toLp 2 (θ', z))).fst + δ) θ' := by
  have hprob : IsProbabilityMeasure linUnifP := ⟨by simp [linUnifP]⟩
  have hreg : IsRegularQoI linUnifP 2 linUnifQ linUnifQz := isRegularQoI_linear_uniform_witness.1
  have h1 := (hasDerivAt_ouuObjective_theta hreg (7 / 10) 1 0 θ' z).add
    (by convert ((hasDerivAt_pow 2 θ').const_mul (1 / 2 : ℝ)) using 1; ring :
      HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) θ' θ')
  have h2 : HasDerivAt (fun s : ℝ ↦ δ * s) δ θ' := by
    convert (hasDerivAt_id θ').const_mul δ using 1 <;> simp
  exact ((h1.add h2).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp [linUnifJReg])).congr_deriv
    (by simp [linUnifGReg])

private lemma linUnifJReg_exists_shifted_theta_min (z : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    ∃ θm : ℝ, IsMinOn (fun θ' ↦ linUnifJReg (WithLp.toLp 2 (θ', z)) + δ * θ') Set.univ θm ∧
      (linUnifGReg (WithLp.toLp 2 (θm, z))).fst + δ = 0 := by
  have hsc_z : StrongConvexOn Set.univ (1 : ℝ)
      (fun θ' : ℝ ↦ linUnifJReg (WithLp.toLp 2 (θ', z)) + δ * θ') := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hj := linUnifJReg_strong_and_smooth.1.2 (mem_univ (WithLp.toLp 2 (x, z)))
      (mem_univ (WithLp.toLp 2 (y, z))) ha hb hab
    have hcomb : a • (WithLp.toLp 2 (x, z) : ProdLp2 2) + b • WithLp.toLp 2 (y, z) =
        WithLp.toLp 2 (a • x + b • y, z) := prodLp2_ext (by simp) (by simp [← add_smul, hab])
    have hnsq : ‖(WithLp.toLp 2 (x, z) : ProdLp2 2) - WithLp.toLp 2 (y, z)‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    dsimp only at hj ⊢; rw [hcomb, hnsq] at hj
    simp only [smul_eq_mul] at hj ⊢
    nlinarith [hj]
  have hd_z : ∀ θ' : ℝ, HasFDerivAt
      (fun s : ℝ ↦ linUnifJReg (WithLp.toLp 2 (s, z)) + δ * s)
      (innerSL ℝ ((linUnifGReg (WithLp.toLp 2 (θ', z))).fst + δ)) θ' := fun θ' ↦
    (linUnifJReg_shifted_hasDerivAt z δ θ').hasFDerivAt.congr_fderiv (by ext; simp)
  obtain ⟨θm, ⟨hmin_m, hg_m⟩, _⟩ :=
    Optimization.existsUnique_isMinOn_and_grad_eq_zero_of_strongConvexOn zero_lt_one hsc_z hd_z
  exact ⟨θm, hmin_m, hg_m⟩

private def dyadicSign (idx : ℕ) : ℝ := if idx % 2 = 0 then 1 else -(1 / 2 : ℝ)
private def linUnifE0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private def trajDyadicStep (prev : ℝ × EuclideanSpace ℝ (Fin 2)) (idx : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin 2) :=
  let δ := dyadicSign idx *
    (((1 / 1000 : ℝ) / 4) * ‖linUnifGReg (WithLp.toLp 2 (prev.1, prev.2))‖)
  let θm := (linUnifJReg_exists_shifted_theta_min prev.2 δ).choose
  (θm, amgdStepZ (1 / 23) prev.2
    ((linUnifGReg (WithLp.toLp 2 (θm, prev.2))).snd + δ • linUnifE0))

private def trajDyadic : ℕ → ℕ → ℝ × EuclideanSpace ℝ (Fin 2)
  | 0, _ => (1, linUnifVec)
  | j + 1, idx => trajDyadicStep (trajDyadic j (idx / 2)) idx

/-- Intended-domain stochastic witness for `thm_approx_convergence_iterated` on the
quadratically regularized `d = 2` linear-uniform OUU objective
`JReg w = ouuObjective P (7 / 10) 1 0 Q w + (1 / 2) * w.fst^2`:
`JReg` is globally `1`-strongly convex and `23`-smooth, admits a unique global minimizer
`(θStar, zStar)`, and generates a genuinely random, noisy-surrogate AMGD trajectory over a
strictly increasing dyadic filtration strictly coarser than the Borel `σ`-algebra, with full
`BddAbove`, `MemLp`, and `Integrable` guards, positive initial Lyapunov error and conditional
gradient MSE, non-trivial surrogate gradient noise, and geometric contraction. -/
theorem amgd_regularized_ouu_witness :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let Q : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun z ω ↦ ⟪c, z⟫_ℝ + ω
    let Qz : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ c
    let JReg : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun w ↦ ouuObjective P (7 / 10) 1 0 Q w + (1 / 2 : ℝ) * w.fst ^ 2
    let gReg : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      fun w ↦ ouuGrad P (7 / 10) 1 0 Q Qz w + WithLp.toLp 2 (w.fst, 0)
    let α : ℝ := 1 / 23; let η : ℝ := 1 / 1000
    IsRegularQoI P 2 Q Qz ∧ StrongConvexOn Set.univ (1 : ℝ) JReg ∧
      TauCeti.HasLipschitzGrad 23 JReg gReg ∧
      ∃ (θStar : ℝ) (zStar : EuclideanSpace ℝ (Fin 2)) (ℱ : ℕ → MeasurableSpace ℝ)
        (θ : ℕ → ℝ → ℝ) (z : ℕ → ℝ → EuclideanSpace ℝ (Fin 2))
        (JHat : ℕ → ℝ → ℝ → ℝ) (g1Hat : ℕ → ℝ → ℝ → ℝ)
        (g2Hat : ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
        IsMinOn JReg Set.univ (WithLp.toLp 2 (θStar, zStar)) ∧
        Monotone ℱ ∧ (∀ j : ℕ, ℱ j < ℱ (j + 1)) ∧
        (∀ j : ℕ, ℱ j < (inferInstance : MeasurableSpace ℝ)) ∧
        (∀ j : ℕ, StronglyMeasurable[ℱ (j + 1)] (θ j)) ∧
        (∀ j : ℕ, StronglyMeasurable[ℱ (j + 1)] (z (j + 1))) ∧
        ¬ StronglyMeasurable[ℱ 1] (θ 1) ∧
        ¬ StronglyMeasurable[ℱ 1] (fun ω ↦ g1Hat 1 ω 0) ∧
        (∀ j : ℕ, MemLp (θ j) 2 P) ∧ MemLp (z 1) 2 P ∧
        (∀ j : ℕ, MemLp (fun ω ↦ g2Hat (j + 1) ω (θ (j + 1) ω)) 2 P) ∧
        (∀ j : ℕ, ∀ᵐ ω ∂P, BddAbove
          ((fun θ' ↦ |g1Hat (j + 1) ω θ' - (gReg (WithLp.toLp 2 (θ', z (j + 1) ω))).fst|) ''
            Set.univ)) ∧
        (∀ j : ℕ, ∀ᵐ ω ∂P, ∀ k : Fin 2, BddAbove
          ((fun θ' ↦ |g2Hat (j + 1) ω θ' k - (gReg (WithLp.toLp 2 (θ', z (j + 1) ω))).snd k|) ''
            Set.univ)) ∧
        (∀ j : ℕ, Integrable (fun ω ↦
          linfSqOn Set.univ
              (fun θ' ↦ g1Hat (j + 1) ω θ' - (gReg (WithLp.toLp 2 (θ', z (j + 1) ω))).fst) +
            ∑ k : Fin 2, linfSqOn Set.univ
              (fun θ' ↦ g2Hat (j + 1) ω θ' k - (gReg (WithLp.toLp 2 (θ', z (j + 1) ω))).snd k))
          P) ∧
        (∀ k : ℕ, Integrable (fun ω ↦ ‖z (k + 1) ω - zStar‖ ^ 2 +
          amgdC1 α 1 η * (θ k ω - θStar) ^ 2) P) ∧
        0 < ∫ ω, (‖z 1 ω - zStar‖ ^ 2 + amgdC1 α 1 η * (θ 0 ω - θStar) ^ 2) ∂P ∧
        0 < ∫ ω, amgdGradCondMSE Set.univ (ℱ 1) P gReg (z 1) (g1Hat 1) (g2Hat 1) ω ∂P ∧
        (∀ j ω, IsAMGDMinimizer Set.univ (JHat (j + 1) ω) (θ (j + 1) ω)) ∧
        (∀ j ω θ', HasDerivAt (JHat (j + 1) ω) (g1Hat (j + 1) ω θ') θ') ∧
        (∀ j : ℕ, ∃ᵐ ω ∂P,
          ∀ θ', g1Hat (j + 1) ω θ' ≠ (gReg (WithLp.toLp 2 (θ', z (j + 1) ω))).fst) ∧
        (∀ j : ℕ, ∃ᵐ ω ∂P,
          ∀ θ', g2Hat (j + 1) ω θ' ≠ (gReg (WithLp.toLp 2 (θ', z (j + 1) ω))).snd) ∧
        (∀ j : ℕ, ∀ᵐ ω ∂P,
          z (j + 2) ω = amgdStepZ α (z (j + 1) ω) (g2Hat (j + 1) ω (θ (j + 1) ω))) ∧
        (∀ j : ℕ, amgdGradCondMSE Set.univ (ℱ (j + 1)) P gReg (z (j + 1))
            (g1Hat (j + 1)) (g2Hat (j + 1)) ≤ᵐ[P]
          fun ω ↦ η ^ 2 * ‖gReg (WithLp.toLp 2 (θ j ω, z (j + 1) ω))‖ ^ 2) ∧
        0 < amgdC1 α 1 η ∧ 0 < amgdXi α 1 η ∧ amgdXi α 1 η < 1 ∧
        ∀ k : ℕ, ∫ ω, (‖z (k + 1) ω - zStar‖ ^ 2 + amgdC1 α 1 η * (θ k ω - θStar) ^ 2) ∂P ≤
          amgdXi α 1 η ^ k *
            ∫ ω, (‖z 1 ω - zStar‖ ^ 2 + amgdC1 α 1 η * (θ 0 ω - θStar) ^ 2) ∂P := by
  intro P c Q Qz JReg gReg α η
  have hprob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hreg : IsRegularQoI P 2 Q Qz := isRegularQoI_linear_uniform_witness.1
  obtain ⟨hsc, hsmooth⟩ := linUnifJReg_strong_and_smooth
  obtain ⟨wStar, ⟨hmin_wStar, hgStar_fst, hgStar_snd⟩, _⟩ :=
    existsUnique_minimizer_of_strongConvexOn zero_lt_one hsc hsmooth.hasFDerivAt
  let θStar : ℝ := wStar.fst; let zStar : EuclideanSpace ℝ (Fin 2) := wStar.snd
  let ℱ : ℕ → MeasurableSpace ℝ := dyadicFiltration
  let θSeq : ℕ → ℝ → ℝ := fun j ω ↦ (trajDyadic j (dyadicCell (j + 1) ω)).1
  let zSeq : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) := fun
    | 0, _ => 0
    | j + 1, ω => (trajDyadic j (dyadicCell (j + 1) ω)).2
  let δSeq : ℕ → ℝ → ℝ := fun j ω ↦
    dyadicSign (dyadicCell (j + 2) ω) *
      ((η / 4) * ‖gReg (WithLp.toLp 2 (θSeq j ω, zSeq (j + 1) ω))‖)
  let JHat : ℕ → ℝ → ℝ → ℝ := fun
    | 0, _, θ' => JReg (WithLp.toLp 2 (θ', 0))
    | j + 1, ω, θ' => JReg (WithLp.toLp 2 (θ', zSeq (j + 1) ω)) + δSeq j ω * θ'
  let g1Hat : ℕ → ℝ → ℝ → ℝ := fun
    | 0, _, θ' => (gReg (WithLp.toLp 2 (θ', 0))).fst
    | j + 1, ω, θ' => (gReg (WithLp.toLp 2 (θ', zSeq (j + 1) ω))).fst + δSeq j ω
  let g2Hat : ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun
    | 0, _, _ => 0
    | j + 1, ω, θ' => (gReg (WithLp.toLp 2 (θ', zSeq (j + 1) ω))).snd + δSeq j ω • linUnifE0
  have hθ_next_eq : ∀ j ω,
      θSeq (j + 1) ω = (linUnifJReg_exists_shifted_theta_min (zSeq (j + 1) ω) (δSeq j ω)).choose :=
    fun j ω ↦ by
      dsimp only [θSeq, zSeq, δSeq, trajDyadic]
      rw [← dyadicCell_succ_div_two (j + 1) ω]
      rfl
  have hz_next_eq : ∀ j ω,
      zSeq (j + 2) ω = amgdStepZ α (zSeq (j + 1) ω) (g2Hat (j + 1) ω (θSeq (j + 1) ω)) :=
    fun j ω ↦ by
      dsimp only [zSeq, g2Hat, θSeq, δSeq, trajDyadic]
      rw [← dyadicCell_succ_div_two (j + 1) ω]
      rfl
  have hθ_sm : ∀ j : ℕ, StronglyMeasurable[ℱ (j + 1)] (θSeq j) :=
    fun j ↦ stronglyMeasurable_comp_dyadicCell (j + 1) (fun idx ↦ (trajDyadic j idx).1)
  have hz_sm : ∀ j : ℕ, StronglyMeasurable[ℱ (j + 1)] (zSeq (j + 1)) :=
    fun j ↦ stronglyMeasurable_comp_dyadicCell (j + 1) (fun idx ↦ (trajDyadic j idx).2)
  have hθ_lp : ∀ j : ℕ, MemLp (θSeq j) 2 P :=
    fun j ↦ memLp_comp_dyadicCell P (j + 1) (fun idx ↦ (trajDyadic j idx).1)
  have hz1_lp : MemLp (zSeq 1) 2 P :=
    memLp_comp_dyadicCell P 1 (fun idx ↦ (trajDyadic 0 idx).2)
  let δIdx : ℕ → ℕ → ℝ := fun j idx ↦
    dyadicSign idx * ((η / 4) * ‖gReg (WithLp.toLp 2
      ((trajDyadic j (idx / 2)).1, (trajDyadic j (idx / 2)).2))‖)
  have hδ_eq : ∀ j ω, δSeq j ω = δIdx j (dyadicCell (j + 2) ω) := fun j ω ↦ by
    dsimp only [δSeq, δIdx, θSeq, zSeq]
    rw [← dyadicCell_succ_div_two (j + 1) ω]
  let g2Idx : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) := fun j idx ↦
    (gReg (WithLp.toLp 2 ((trajDyadic (j + 1) idx).1, (trajDyadic j (idx / 2)).2))).snd +
      δIdx j idx • linUnifE0
  have hg2_eq : ∀ j ω, g2Hat (j + 1) ω (θSeq (j + 1) ω) = g2Idx j (dyadicCell (j + 2) ω) :=
    fun j ω ↦ by
      dsimp only [g2Hat, g2Idx, θSeq, zSeq]
      rw [← hδ_eq j ω, ← dyadicCell_succ_div_two (j + 1) ω]
  have hg2_lp : ∀ j : ℕ, MemLp (fun ω ↦ g2Hat (j + 1) ω (θSeq (j + 1) ω)) 2 P := fun j ↦ by
    simp_rw [hg2_eq j]; exact memLp_comp_dyadicCell P (j + 2) (g2Idx j)
  have hbdd1 : ∀ j : ℕ, ∀ᵐ ω ∂P, BddAbove
      ((fun θ' ↦ |g1Hat (j + 1) ω θ' - (gReg (WithLp.toLp 2 (θ', zSeq (j + 1) ω))).fst|) ''
        Set.univ) := fun j ↦ ae_of_all _ fun ω ↦ ⟨|δSeq j ω|, by
    rintro _ ⟨θ', _, rfl⟩; simp [g1Hat]⟩
  have hbdd2 : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ k : Fin 2, BddAbove
      ((fun θ' ↦ |g2Hat (j + 1) ω θ' k - (gReg (WithLp.toLp 2 (θ', zSeq (j + 1) ω))).snd k|) ''
        Set.univ) := fun j ↦ ae_of_all _ fun ω k ↦ ⟨|δSeq j ω|, by
    rintro _ ⟨θ', _, rfl⟩
    fin_cases k <;> simp [g2Hat, linUnifE0]⟩
  have hmse_val : ∀ j : ℕ, (fun ω : ℝ ↦
      linfSqOn Set.univ
          (fun θ' ↦ g1Hat (j + 1) ω θ' - (gReg (WithLp.toLp 2 (θ', zSeq (j + 1) ω))).fst) +
        ∑ k : Fin 2, linfSqOn Set.univ
          (fun θ' ↦ g2Hat (j + 1) ω θ' k - (gReg (WithLp.toLp 2 (θ', zSeq (j + 1) ω))).snd k)) =
      fun ω ↦ 2 * (δSeq j ω) ^ 2 := fun j ↦ by
    ext ω; rw [Fin.sum_univ_two,
      show (fun θ' : ℝ ↦ g1Hat (j + 1) ω θ' - (gReg (WithLp.toLp 2 (θ', zSeq (j + 1) ω))).fst) =
        fun _ ↦ δSeq j ω by ext θ'; simp [g1Hat],
      show (fun θ' : ℝ ↦ g2Hat (j + 1) ω θ' 0 -
        (gReg (WithLp.toLp 2 (θ', zSeq (j + 1) ω))).snd 0) = fun _ ↦ δSeq j ω by
        ext θ'; simp [g2Hat, linUnifE0],
      show (fun θ' : ℝ ↦ g2Hat (j + 1) ω θ' 1 -
        (gReg (WithLp.toLp 2 (θ', zSeq (j + 1) ω))).snd 1) = fun _ ↦ 0 by
        ext θ'; simp [g2Hat, linUnifE0],
      linfSqOn_zero, add_zero, linfSqOn_apply, univ_nonempty.image_const, csSup_singleton,
      sq_abs]
    ring
  have h_mse_int : ∀ j : ℕ, Integrable (fun ω ↦
      linfSqOn Set.univ
          (fun θ' ↦ g1Hat (j + 1) ω θ' - (gReg (WithLp.toLp 2 (θ', zSeq (j + 1) ω))).fst) +
        ∑ k : Fin 2, linfSqOn Set.univ
          (fun θ' ↦ g2Hat (j + 1) ω θ' k - (gReg (WithLp.toLp 2 (θ', zSeq (j + 1) ω))).snd k))
      P := fun j ↦ by
    rw [hmse_val j]
    have heq : (fun ω ↦ 2 * (δSeq j ω) ^ 2) =
        fun ω ↦ (fun idx ↦ 2 * (δIdx j idx) ^ 2) (dyadicCell (j + 2) ω) := by
      ext ω; rw [hδ_eq j ω]
    rw [heq]
    exact (memLp_comp_dyadicCell P (j + 2) (fun idx ↦ 2 * (δIdx j idx) ^ 2)).integrable
      one_le_two
  have h_rhs_sm : ∀ j : ℕ, StronglyMeasurable[ℱ (j + 1)]
      (fun ω ↦ η ^ 2 * ‖gReg (WithLp.toLp 2 (θSeq j ω, zSeq (j + 1) ω))‖ ^ 2) := fun j ↦
    stronglyMeasurable_comp_dyadicCell (j + 1)
      (fun idx ↦ η ^ 2 * ‖gReg (WithLp.toLp 2 ((trajDyadic j idx).1, (trajDyadic j idx).2))‖ ^ 2)
  have h_rhs_int : ∀ j : ℕ, Integrable
      (fun ω ↦ η ^ 2 * ‖gReg (WithLp.toLp 2 (θSeq j ω, zSeq (j + 1) ω))‖ ^ 2) P := fun j ↦
    (memLp_comp_dyadicCell P (j + 1)
      (fun idx ↦ η ^ 2 * ‖gReg (WithLp.toLp 2 ((trajDyadic j idx).1, (trajDyadic j idx).2))‖ ^ 2)
      ).integrable one_le_two
  have hmse_le : ∀ j : ℕ, amgdGradCondMSE Set.univ (ℱ (j + 1)) P gReg
      (zSeq (j + 1)) (g1Hat (j + 1)) (g2Hat (j + 1)) ≤ᵐ[P]
      fun ω ↦ η ^ 2 * ‖gReg (WithLp.toLp 2 (θSeq j ω, zSeq (j + 1) ω))‖ ^ 2 := fun j ↦ by
    rw [amgdGradCondMSE_apply]
    refine (condExp_mono (h_mse_int j) (h_rhs_int j) (ae_of_all _ fun ω ↦ ?_)).trans
      (EventuallyEq.of_eq (condExp_of_stronglyMeasurable
        (dyadicFiltration_le (j + 1)) (h_rhs_sm j) (h_rhs_int j))).le
    have hpt := congrFun (hmse_val j) ω
    dsimp only at hpt ⊢
    rw [hpt]
    dsimp only [δSeq]
    have hds_sq : (dyadicSign (dyadicCell (j + 2) ω)) ^ 2 ≤ 1 := by
      dsimp only [dyadicSign]; split_ifs <;> norm_num
    have hgnn : 0 ≤ ‖gReg (WithLp.toLp 2 (θSeq j ω, zSeq (j + 1) ω))‖ ^ 2 := sq_nonneg _
    have h1 : 2 * (dyadicSign (dyadicCell (j + 2) ω) *
        ((η / 4) * ‖gReg (WithLp.toLp 2 (θSeq j ω, zSeq (j + 1) ω))‖)) ^ 2 ≤
        2 * (1 * ((η / 4) ^ 2 * ‖gReg (WithLp.toLp 2 (θSeq j ω, zSeq (j + 1) ω))‖ ^ 2)) := by
      nlinarith [hds_sq, sq_nonneg η, hgnn]
    have h2 : 2 * (1 * ((η / 4) ^ 2 * ‖gReg (WithLp.toLp 2 (θSeq j ω, zSeq (j + 1) ω))‖ ^ 2)) ≤
        η ^ 2 * ‖gReg (WithLp.toLp 2 (θSeq j ω, zSeq (j + 1) ω))‖ ^ 2 := by
      nlinarith [sq_nonneg η, hgnn]
    exact h1.trans h2
  have hcond : (η ^ 2 + 2 * η) * (amgdLtilde α 1) ^ 2 + 2 * η * amgdLtilde α 1 < α * 1 := by
    have hLt_lt : amgdLtilde α 1 < 2 := amgdLtilde_lt_two_of_pos (by norm_num [α]) zero_lt_one
    have hLt_ge : 1 ≤ amgdLtilde α 1 := one_le_amgdLtilde α 1
    dsimp only [α, η] at hLt_lt ⊢; nlinarith
  have hg1_zero : ∀ j ω, g1Hat (j + 1) ω (θSeq (j + 1) ω) = 0 := fun j ω ↦ by
    rw [hθ_next_eq j ω]
    exact (linUnifJReg_exists_shifted_theta_min (zSeq (j + 1) ω) (δSeq j ω)).choose_spec.2
  have hmin_surr : ∀ j ω, IsAMGDMinimizer Set.univ (JHat (j + 1) ω) (θSeq (j + 1) ω) :=
    fun j ω ↦ by
      rw [hθ_next_eq j ω]
      exact isAMGDMinimizer_iff.mpr ⟨mem_univ _,
        (linUnifJReg_exists_shifted_theta_min (zSeq (j + 1) ω) (δSeq j ω)).choose_spec.1⟩
  have hderiv_surr : ∀ j ω θ', HasDerivAt (JHat (j + 1) ω) (g1Hat (j + 1) ω θ') θ' :=
    fun j ω θ' ↦ linUnifJReg_shifted_hasDerivAt (zSeq (j + 1) ω) (δSeq j ω) θ'
  obtain ⟨hC1_pos, hXi_pos, hXi_lt, hiter⟩ :=
    thm_approx_convergence_iterated Set.univ ℱ dyadicFiltration_le
      hsc hsmooth (by norm_num) (by norm_num [α]) (by norm_num [α]) (by norm_num [α])
      (by norm_num [η]) hcond hmin_wStar hθ_lp hz1_lp hg2_lp
      (fun _ ↦ ae_of_all _ fun _ ↦ mem_univ _) hbdd1 hbdd2 h_mse_int
      (fun j ↦ ae_of_all _ fun ω ↦ hg1_zero j ω) (fun j ↦ ae_of_all _ fun ω ↦ hz_next_eq j ω)
      hmse_le
  have h_err_int : ∀ k : ℕ, Integrable
      (fun ω ↦ ‖zSeq (k + 1) ω - zStar‖ ^ 2 + amgdC1 α 1 η * (θSeq k ω - θStar) ^ 2) P :=
    fun k ↦ (memLp_comp_dyadicCell P (k + 1) fun idx ↦
      ‖(trajDyadic k idx).2 - zStar‖ ^ 2 + amgdC1 α 1 η * ((trajDyadic k idx).1 - θStar) ^ 2
      ).integrable one_le_two
  have hg_c_ne : gReg (WithLp.toLp 2 ((1 : ℝ), c)) ≠ 0 := by
    have hprob_c : linUnifP.real {ω : ℝ | (1 : ℝ) ≤ linUnifQ c ω} = 1 := by
      rw [linUnif_tail_prob]
      change max (1 - max 0 (1 - ⟪linUnifVec, linUnifVec⟫_ℝ)) 0 = 1
      rw [(real_inner_self_eq_norm_sq linUnifVec).trans linUnifVec_norm_sq]; norm_num
    have hind_c : ∫ ω, Set.indicator {ω | (1 : ℝ) ≤ Q c ω} (Qz c) ω ∂P = c := by
      rw [integral_indicator₀ (nullMeasurableSet_le aemeasurable_const (hreg.aemeasurable c))]
      simp only [Qz, setIntegral_const, show P.real {ω | (1 : ℝ) ≤ Q c ω} = 1 from hprob_c,
        one_smul]
    have hg_c : (gReg (WithLp.toLp 2 ((1 : ℝ), c))).snd = (16 / 3 : ℝ) • c := by
      simp only [gReg, ouuGrad_apply, ouuGradZ_apply, WithLp.add_snd, WithLp.toLp_fst,
        WithLp.toLp_snd, hind_c, sub_zero, add_zero]; module
    intro h0; have hsnd := congrArg WithLp.snd h0; rw [WithLp.zero_snd, hg_c] at hsnd
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsnd; simp [c] at hc0
  have hmse_pos : 0 < ∫ ω, amgdGradCondMSE Set.univ (ℱ 1) P gReg
      (zSeq 1) (g1Hat 1) (g2Hat 1) ω ∂P := by
    rw [amgdGradCondMSE_apply, integral_condExp (dyadicFiltration_le 1)]
    let lo : ℝ := (1 / 2 : ℝ) * ((η / 4) * ‖gReg (WithLp.toLp 2 ((1 : ℝ), c))‖) ^ 2
    have hlo_pos : 0 < lo :=
      mul_pos (by norm_num) (sq_pos_of_pos (mul_pos (by norm_num [η]) (norm_pos_iff.mpr hg_c_ne)))
    have hlo_le : ∀ ω : ℝ, lo ≤ 2 * (δSeq 0 ω) ^ 2 := fun ω ↦ by
      have hds_lo : (1 / 4 : ℝ) ≤ (dyadicSign (dyadicCell 2 ω)) ^ 2 := by
        dsimp only [dyadicSign]; split_ifs <;> norm_num
      have h0_eq : (θSeq 0 ω, zSeq 1 ω) = (1, c) := rfl
      have hnn : 0 ≤ ((η / 4) * ‖gReg (WithLp.toLp 2 ((1 : ℝ), c))‖) ^ 2 := sq_nonneg _
      dsimp only [lo, δSeq]
      rw [show θSeq 0 ω = 1 from rfl, show zSeq 1 ω = c from rfl]
      nlinarith [hds_lo, hnn]
    have hint_mono := integral_mono (integrable_const lo)
      ((h_mse_int 0).congr (Eventually.of_forall (congrFun (hmse_val 0)))) hlo_le
    rw [integral_const, probReal_univ, one_smul] at hint_mono
    rw [hmse_val 0]; exact hlo_pos.trans_le hint_mono
  have hinit_pos : 0 < ∫ ω,
      (‖zSeq 1 ω - zStar‖ ^ 2 + amgdC1 α 1 η * (θSeq 0 ω - θStar) ^ 2) ∂P := by
    rw [show (fun ω ↦ ‖zSeq 1 ω - zStar‖ ^ 2 + amgdC1 α 1 η * (θSeq 0 ω - θStar) ^ 2) =
        fun _ ↦ ‖c - zStar‖ ^ 2 + amgdC1 α 1 η * (1 - θStar) ^ 2 from rfl,
      integral_const, probReal_univ, one_smul]
    by_contra hle; push Not at hle
    have hcz : ‖c - zStar‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (1 - θStar), hC1_pos]) (sq_nonneg _)
    have h1θ : (1 - θStar) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg ‖c - zStar‖, hC1_pos]) (sq_nonneg _)
    have hw_eq : WithLp.toLp 2 ((1 : ℝ), c) = wStar := by
      rw [sub_eq_zero.mp (sq_eq_zero_iff.mp h1θ),
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hcz))]; rfl
    exact hg_c_ne (hw_eq ▸ prodLp2_ext hgStar_fst hgStar_snd)
  have hcell1_0 : dyadicCell 1 0 = 0 := by simp [dyadicCell]
  have hcell1_q : dyadicCell 1 (1 / 4 : ℝ) = 0 :=
    dyadicCell_eq_on_Ico (n := 1) (idx := 0) (by norm_num) ⟨by norm_num, by norm_num⟩
  have hcell2_0 : dyadicCell 2 0 = 0 := by simp [dyadicCell]
  have hcell2_q : dyadicCell 2 (1 / 4 : ℝ) = 1 :=
    dyadicCell_eq_on_Ico (n := 2) (idx := 1) (by norm_num) ⟨by norm_num, by norm_num⟩
  have hδ0_ne : δSeq 0 0 ≠ δSeq 0 (1 / 4 : ℝ) := by
    have hpos : 0 < (η / 4) * ‖gReg (WithLp.toLp 2 ((1 : ℝ), c))‖ :=
      mul_pos (by norm_num [η]) (norm_pos_iff.mpr hg_c_ne)
    have hds0 : dyadicSign (dyadicCell 2 0) = 1 := by rw [hcell2_0]; simp [dyadicSign]
    have hds1 : dyadicSign (dyadicCell 2 (1 / 4 : ℝ)) = -(1 / 2 : ℝ) := by
      rw [hcell2_q]; simp [dyadicSign]
    dsimp only [δSeq]; rw [hds0, hds1, show θSeq 0 0 = 1 from rfl, show zSeq 1 0 = c from rfl,
      show θSeq 0 (1 / 4 : ℝ) = 1 from rfl, show zSeq 1 (1 / 4 : ℝ) = c from rfl]
    linarith
  have h_not_sm_g1 : ¬ StronglyMeasurable[ℱ 1] (fun ω ↦ g1Hat 1 ω 0) := by
    refine not_stronglyMeasurable_dyadicFiltration_of_ne (hcell1_0.trans hcell1_q.symm) ?_
    intro heq
    have hz_eq : zSeq 1 0 = zSeq 1 (1 / 4 : ℝ) := rfl
    dsimp only [g1Hat] at heq
    rw [hz_eq] at heq
    exact hδ0_ne (by linarith)
  have h_not_sm_θ1 : ¬ StronglyMeasurable[ℱ 1] (θSeq 1) := by
    refine not_stronglyMeasurable_dyadicFiltration_of_ne (hcell1_0.trans hcell1_q.symm) ?_
    intro heq
    have hs0 := hg1_zero 0 0
    have hs1 := hg1_zero 0 (1 / 4 : ℝ)
    change (gReg (WithLp.toLp 2 (θSeq 1 0, c))).fst + δSeq 0 0 = 0 at hs0
    change (gReg (WithLp.toLp 2 (θSeq 1 (1 / 4 : ℝ), c))).fst + δSeq 0 (1 / 4 : ℝ) = 0 at hs1
    rw [heq] at hs0
    exact hδ0_ne (by linarith)
  have hw_eq_of_g_zero : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2),
      gReg (WithLp.toLp 2 p) = 0 → p = (θStar, zStar) := by
    intro p hp
    change linUnifGReg (WithLp.toLp 2 p) = 0 at hp
    have htan := (strongConvexOn_iff_tangent_lower_bound hsmooth.hasFDerivAt).mp hsc
      (WithLp.toLp 2 p) wStar
    rw [hp, inner_zero_right, add_zero] at htan
    have hmin_le : linUnifJReg wStar ≤ linUnifJReg (WithLp.toLp 2 p) := hmin_wStar (mem_univ _)
    have hnsq : ‖wStar - WithLp.toLp 2 p‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    have hweq : wStar = WithLp.toLp 2 p :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq))
    exact Prod.ext (congrArg WithLp.fst hweq).symm (congrArg WithLp.snd hweq).symm
  have hex_ne : ∀ j : ℕ, ∃ idx < 2 ^ (j + 1), trajDyadic j idx ≠ (θStar, zStar) := by
    intro j
    induction j with
    | zero =>
      refine ⟨0, by norm_num, fun heq ↦ hg_c_ne ?_⟩
      have h0 : (trajDyadic 0 0).1 = 1 ∧ (trajDyadic 0 0).2 = c := ⟨rfl, rfl⟩
      rw [heq] at h0
      rw [← h0.1, ← h0.2]
      exact prodLp2_ext hgStar_fst hgStar_snd
    | succ m ih =>
      rcases ih with ⟨idx, hidx, hne⟩
      have hg_ne : gReg (WithLp.toLp 2 ((trajDyadic m idx).1, (trajDyadic m idx).2)) ≠ 0 :=
        fun h0 ↦ hne (hw_eq_of_g_zero _ h0)
      by_cases h0 : trajDyadic (m + 1) (2 * idx) = (θStar, zStar)
      · refine ⟨2 * idx + 1, by rw [pow_succ']; omega, fun h1 ↦ ?_⟩
        have heq_fst : (trajDyadic (m + 1) (2 * idx)).1 = (trajDyadic (m + 1) (2 * idx + 1)).1 := by
          rw [h0, h1]
        let mag : ℝ := ((1 / 1000 : ℝ) / 4) *
          ‖linUnifGReg (WithLp.toLp 2 ((trajDyadic m idx).1, (trajDyadic m idx).2))‖
        have hmag_pos : 0 < mag := mul_pos (by norm_num) (norm_pos_iff.mpr hg_ne)
        have hs0 := (linUnifJReg_exists_shifted_theta_min (trajDyadic m idx).2
          (dyadicSign (2 * idx) * mag)).choose_spec.2
        have hs1 := (linUnifJReg_exists_shifted_theta_min (trajDyadic m idx).2
          (dyadicSign (2 * idx + 1) * mag)).choose_spec.2
        have ht0 : (trajDyadic (m + 1) (2 * idx)).1 = (linUnifJReg_exists_shifted_theta_min
            (trajDyadic m idx).2 (dyadicSign (2 * idx) * mag)).choose := by
          dsimp only [trajDyadic]; rw [show (2 * idx) / 2 = idx by omega]; rfl
        have ht1 : (trajDyadic (m + 1) (2 * idx + 1)).1 = (linUnifJReg_exists_shifted_theta_min
            (trajDyadic m idx).2 (dyadicSign (2 * idx + 1) * mag)).choose := by
          dsimp only [trajDyadic]; rw [show (2 * idx + 1) / 2 = idx by omega]; rfl
        have hds0 : dyadicSign (2 * idx) = 1 := by simp [dyadicSign]
        have hds1 : dyadicSign (2 * idx + 1) = -(1 / 2 : ℝ) := by
          dsimp only [dyadicSign]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
        rw [← ht0, hds0] at hs0
        rw [← ht1, ← heq_fst, hds1] at hs1
        linarith
      · exact ⟨2 * idx, by rw [pow_succ']; omega, h0⟩
  have hδ_freq_ne : ∀ j : ℕ, ∃ᵐ ω ∂P, δSeq j ω ≠ 0 := fun j ↦ by
    rcases hex_ne j with ⟨idx, hidx, hne⟩
    let S : Set ℝ := Set.Ico ((idx : ℝ) / 2 ^ (j + 1)) (((idx : ℝ) + 1) / 2 ^ (j + 1))
    have hS_sub : S ⊆ Set.Icc (0 : ℝ) 1 := fun ω hω ↦ by
      have hpos : (0 : ℝ) < 2 ^ (j + 1) := by positivity
      have hle1 : ((idx : ℝ) + 1) / 2 ^ (j + 1) ≤ 1 := by
        rw [div_le_one hpos]
        exact_mod_cast (by omega : idx + 1 ≤ 2 ^ (j + 1))
      exact ⟨(div_nonneg (Nat.cast_nonneg idx) hpos.le).trans hω.1, hω.2.le.trans hle1⟩
    have hS_pos : 0 < P S := by
      have hpos : (0 : ℝ) < 2 ^ (j + 1) := by positivity
      dsimp only [P]
      rw [Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hS_sub, Real.volume_Ico]
      rw [show ((idx : ℝ) + 1) / 2 ^ (j + 1) - (idx : ℝ) / 2 ^ (j + 1) = 1 / 2 ^ (j + 1) by ring]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have hS_pred : ∀ ω ∈ S, δSeq j ω ≠ 0 := fun ω hω hδ0 ↦ by
      have hcell : dyadicCell (j + 1) ω = idx := dyadicCell_eq_on_Ico hidx hω
      have hds_ne : dyadicSign (dyadicCell (j + 2) ω) ≠ 0 := by
        dsimp only [dyadicSign]; split_ifs <;> norm_num
      have hgnorm : ‖gReg (WithLp.toLp 2 (θSeq j ω, zSeq (j + 1) ω))‖ = 0 := by
        rcases mul_eq_zero.mp hδ0 with h1 | h2
        · exact absurd h1 hds_ne
        · exact (mul_eq_zero.mp h2).resolve_left (by norm_num [η])
      have hg0 : gReg (WithLp.toLp 2 (θSeq j ω, zSeq (j + 1) ω)) = 0 := norm_eq_zero.mp hgnorm
      have hp : (θSeq j ω, zSeq (j + 1) ω) = (θStar, zStar) := hw_eq_of_g_zero _ hg0
      dsimp only [θSeq, zSeq] at hp
      rw [hcell] at hp
      exact hne hp
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    exact hS_pos.ne' (measure_mono_null (fun ω hω ↦ not_not.mpr (hS_pred ω hω))
      (mem_ae_iff.mp hnot))
  have hg1_freq_ne : ∀ j : ℕ, ∃ᵐ ω ∂P,
      ∀ θ', g1Hat (j + 1) ω θ' ≠ (gReg (WithLp.toLp 2 (θ', zSeq (j + 1) ω))).fst := fun j ↦
    (hδ_freq_ne j).mono fun ω hω θ' heq ↦ hω (by dsimp only [g1Hat] at heq; linarith)
  have hg2_freq_ne : ∀ j : ℕ, ∃ᵐ ω ∂P,
      ∀ θ', g2Hat (j + 1) ω θ' ≠ (gReg (WithLp.toLp 2 (θ', zSeq (j + 1) ω))).snd := fun j ↦
    (hδ_freq_ne j).mono fun ω hω θ' heq ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      dsimp only [g2Hat] at h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, linUnifE0,
        Matrix.cons_val_zero] at h0
      exact hω (by linarith)
  exact ⟨hreg, hsc, hsmooth, θStar, zStar, ℱ, θSeq, zSeq, JHat, g1Hat, g2Hat, hmin_wStar,
    monotone_dyadicFiltration, dyadicFiltration_strictLt_succ, dyadicFiltration_lt_borel,
    hθ_sm, hz_sm, h_not_sm_θ1, h_not_sm_g1, hθ_lp, hz1_lp, hg2_lp, hbdd1, hbdd2,
    h_mse_int, h_err_int, hinit_pos, hmse_pos, hmin_surr, hderiv_surr, hg1_freq_ne, hg2_freq_ne,
    fun j ↦ ae_of_all _ fun ω ↦ hz_next_eq j ω, hmse_le, hC1_pos, hXi_pos, hXi_lt, hiter⟩

end Papers.arxiv_2210_03485
