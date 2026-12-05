module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.ParticularKernel

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Inverse-Scattering Mass-Shell Densities and Boundary Regularity
Defines `densityFromAsympPlus`/`Minus` and proves Theorem 2 (`\label{thm-exist}`,
`main.tex:245-265, 981-988`) of M. N. Demchenko (`arXiv:2210.17413`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_17413

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace SchwartzMap

private noncomputable def defaultUnitTime {n : ℕ} (hn : 1 ≤ n) : sphere (0 : TimeVec n) 1 :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ 1, mem_sphere_zero_iff_norm.mpr
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).norm_eq_one ⟨0, hn⟩)⟩

/-- Positive unit-time spherical projection $\tau \mapsto \tau / \|\tau\|$ onto $S^{n-1}$. -/
noncomputable def posUnitTime {n : ℕ} (hn : 1 ≤ n) (τ : TimeVec n) :
    sphere (0 : TimeVec n) 1 := by
  classical
  exact if h : τ = 0 then defaultUnitTime hn else ⟨‖τ‖⁻¹ • τ, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

/-- Negative unit-time spherical projection $\tau \mapsto -\tau / \|\tau\|$ onto $S^{n-1}$. -/
noncomputable def negUnitTime {n : ℕ} (hn : 1 ≤ n) (τ : TimeVec n) :
    sphere (0 : TimeVec n) 1 := by
  classical
  exact if h : τ = 0 then defaultUnitTime hn else ⟨(-‖τ‖⁻¹) • τ, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_neg, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

lemma coe_posUnitTime_of_ne_zero {n : ℕ} (hn : 1 ≤ n) {τ : TimeVec n} (hτ : τ ≠ 0) :
    ((posUnitTime hn τ : sphere (0 : TimeVec n) 1) : TimeVec n) = ‖τ‖⁻¹ • τ := by
  classical
  simp [posUnitTime, hτ]

lemma coe_negUnitTime_of_ne_zero {n : ℕ} (hn : 1 ≤ n) {τ : TimeVec n} (hτ : τ ≠ 0) :
    ((negUnitTime hn τ : sphere (0 : TimeVec n) 1) : TimeVec n) = (-‖τ‖⁻¹) • τ := by
  classical
  simp [negUnitTime, hτ]

@[simp] lemma norm_shellPoint_snd {d n : ℕ} (m : ℝ) (ξ : SpaceVec d)
    (σ : sphere (0 : TimeVec n) 1) : ‖(shellPoint m ξ σ).2‖ = Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) := by
  simp [shellPoint_def, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_eq_of_mem_sphere]

@[simp] lemma posUnitTime_shellPoint {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1) : posUnitTime hn (shellPoint m ξ σ).2 = σ :=
  have hp : 0 < Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
  Subtype.ext (by rw [coe_posUnitTime_of_ne_zero hn (norm_ne_zero_iff.mp <| by
    rw [norm_shellPoint_snd]; exact hp.ne'), norm_shellPoint_snd, shellPoint_def, smul_smul,
    inv_mul_cancel₀ hp.ne', one_smul])

@[simp] lemma negUnitTime_shellPoint {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1) : negUnitTime hn (shellPoint m ξ σ).2 = -σ :=
  have hp : 0 < Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
  Subtype.ext (by rw [coe_negUnitTime_of_ne_zero hn (norm_ne_zero_iff.mp <| by
    rw [norm_shellPoint_snd]; exact hp.ne'), norm_shellPoint_snd, shellPoint_def, smul_smul,
    neg_mul, inv_mul_cancel₀ hp.ne', neg_one_smul]; rfl)

/-- Mass-shell density reconstructed from a forward asymptotic amplitude $U_+$ (`thm-exist`). -/
noncomputable def densityFromAsympPlus {d n : ℕ} (hn : 1 ≤ n) (m : ℝ)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (U_plus : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ)
    (q : SpacetimeVec d n) : ℂ := ((4 * Real.pi * m : ℝ) : ℂ) *
  Complex.exp (-Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) *
  (((2 * Real.pi / ‖q.2‖ : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2)) *
  U_plus ((-‖q.2‖⁻¹) • q.1, negUnitTime hn q.2) +
  Complex.I * (Real.pi : ℂ) * paperFourierTransform f q

lemma densityFromAsympPlus_def {d n : ℕ} (hn : 1 ≤ n) (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (U_plus : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ) (q : SpacetimeVec d n) :
    densityFromAsympPlus hn m f U_plus q = ((4 * Real.pi * m : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) *
        (((2 * Real.pi / ‖q.2‖ : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2)) *
        U_plus ((-‖q.2‖⁻¹) • q.1, negUnitTime hn q.2) +
      Complex.I * (Real.pi : ℂ) * paperFourierTransform f q := by rw [densityFromAsympPlus]

/-- Mass-shell density reconstructed from a backward asymptotic amplitude $U_-$ (`thm-exist`). -/
noncomputable def densityFromAsympMinus {d n : ℕ} (hn : 1 ≤ n) (m : ℝ)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (U_minus : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ)
    (q : SpacetimeVec d n) : ℂ := ((4 * Real.pi * m : ℝ) : ℂ) *
  Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) *
  (((2 * Real.pi / ‖q.2‖ : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2)) *
  U_minus (‖q.2‖⁻¹ • q.1, posUnitTime hn q.2) -
  Complex.I * (Real.pi : ℂ) * paperFourierTransform f q

lemma densityFromAsympMinus_def {d n : ℕ} (hn : 1 ≤ n) (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (U_minus : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ) (q : SpacetimeVec d n) :
    densityFromAsympMinus hn m f U_minus q = ((4 * Real.pi * m : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) *
        (((2 * Real.pi / ‖q.2‖ : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2)) *
        U_minus (‖q.2‖⁻¹ • q.1, posUnitTime hn q.2) -
      Complex.I * (Real.pi : ℂ) * paperFourierTransform f q := by rw [densityFromAsympMinus]

private lemma iteratedFDeriv_zero_fun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : ∀ k x, iteratedFDeriv ℝ k (0 : E → F) x = 0
  | 0, _ => by ext; simp
  | k + 1, _ => by simp [Pi.zero_def, iteratedFDeriv_const_of_ne k.succ_ne_zero]

private lemma eq_zero_of_one_le_of_eq_zero_of_one_lt {d n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {G : SpacetimeVec d n → F} (hGc : Continuous G) (hGt : ∀ q, 1 < ‖q.1‖ → G q = 0) :
    ∀ q, 1 ≤ ‖q.1‖ → G q = 0 := fun q hq ↦ hq.lt_or_eq.elim (hGt q) fun heq ↦ by
  refine tendsto_nhds_unique (hGc.continuousAt.tendsto.comp (by
    simpa [one_smul] using (((continuous_id.smul (continuous_const (y := q.1))).prodMk
      (continuous_const (y := q.2))).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ ↦ (t • q.1, q.2)) (𝓝[Ioi 1] 1) (𝓝 q))) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht1 : 1 < t)
  exact (hGt _ (by rwa [norm_smul, Real.norm_of_nonneg (by linarith), ← heq, mul_one])).symm

private lemma iteratedFDeriv_eq_zero_of_one_le {d n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : SpacetimeVec d n → F} (hG_cd : ContDiff ℝ ∞ G)
    (hG_zero : ∀ q, 1 ≤ ‖q.1‖ → G q = 0) (k : ℕ) : ∀ q, 1 ≤ ‖q.1‖ → iteratedFDeriv ℝ k G q = 0 :=
  eq_zero_of_one_le_of_eq_zero_of_one_lt (hG_cd.iteratedFDeriv_right
    (by simp : (∞ : ℕ∞ω) + k ≤ ∞)).continuous fun q hq ↦ by
    have hev : G =ᶠ[𝓝 q] 0 := Filter.eventually_of_mem ((isOpen_lt continuous_const
      (continuous_norm.comp continuous_fst)).mem_nhds hq) fun y hy ↦ hG_zero y hy.le
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero_fun]

private lemma bound_of_vanish_outside_ball {d n : ℕ} :
    ∀ (M : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : SpacetimeVec d n → F),
      ContDiff ℝ ∞ G → HasCompactSupport G → (∀ q : SpacetimeVec d n, 1 ≤ ‖q.1‖ → G q = 0) →
      ∃ C : ℝ, 0 < C ∧ ∀ (θ : SpaceVec d) (τ : TimeVec n), ‖θ‖ < 1 →
        ‖G (θ, τ)‖ ≤ C * (1 - ‖θ‖) ^ M
  | 0, _, _, _, G, hG_cd, hG_supp, _ =>
    let ⟨C₀, hC₀⟩ := hG_cd.continuous.bounded_above_of_compact_support hG_supp
    ⟨max C₀ 1, by positivity, fun θ τ _ ↦ by simpa using (hC₀ (θ, τ)).trans (le_max_left _ _)⟩
  | M + 1, _, _, _, G, hG_cd, hG_supp, hG_zero => by
    have hG'_zero : ∀ q : SpacetimeVec d n, 1 ≤ ‖q.1‖ → fderiv ℝ G q = 0 := fun q hq ↦
      norm_eq_zero.mp (by rw [← norm_iteratedFDeriv_one (𝕜 := ℝ),
        iteratedFDeriv_eq_zero_of_one_le hG_cd hG_zero 1 q hq, norm_zero])
    obtain ⟨C, hC_pos, hC⟩ := bound_of_vanish_outside_ball M (fderiv ℝ G)
      (hG_cd.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)) (hG_supp.fderiv ℝ) hG'_zero
    obtain ⟨C₀, hC₀⟩ := hG_cd.continuous.bounded_above_of_compact_support hG_supp
    refine ⟨max C (max C₀ 1), by positivity, fun θ τ hθ ↦ ?_⟩
    by_cases hθ0 : θ = 0
    · subst hθ0; simpa using ((hC₀ (0, τ)).trans (le_max_left C₀ 1)).trans (le_max_right C _)
    · have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ0
      have h1m : 0 ≤ 1 - ‖θ‖ := sub_nonneg.mpr hθ.le; let θ₀ : SpaceVec d := ‖θ‖⁻¹ • θ
      have h_bd : ∀ q ∈ segment ℝ (θ₀, τ) (θ, τ), ‖fderiv ℝ G q‖ ≤ C * (1 - ‖θ‖) ^ M := by
        rintro q hq; rw [segment_eq_image ℝ] at hq; obtain ⟨t, ht, rfl⟩ := hq
        have hnorm : ‖((1 - t) • (θ₀, τ) + t • (θ, τ)).1‖ = 1 - t * (1 - ‖θ‖) := by
          rw [show ((1 - t) • (θ₀, τ) + t • (θ, τ)).1 = ((1 - t) * ‖θ‖⁻¹ + t) • θ by
              simp [θ₀, smul_smul]; module, norm_smul, Real.norm_of_nonneg (add_nonneg
            (mul_nonneg (sub_nonneg.mpr ht.2) (inv_nonneg.mpr hθ_pos.le)) ht.1),
            add_mul, mul_assoc, inv_mul_cancel₀ hθ_pos.ne', mul_one]; ring
        rcases eq_or_lt_of_le (show ‖((1 - t) • (θ₀, τ) + t • (θ, τ)).1‖ ≤ 1 by
          rw [hnorm]; nlinarith [ht.1, ht.2, h1m]) with heq | hlt
        · rw [hG'_zero _ heq.ge, norm_zero]; positivity
        · refine (hC _ _ hlt).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ M)
            hC_pos.le) <;> rw [hnorm] <;> nlinarith [ht.1, ht.2, h1m]
      have hmv := (convex_segment (θ₀, τ) (θ, τ)).norm_image_sub_le_of_norm_fderiv_le
        (fun q _ ↦ hG_cd.differentiable (by simp) q) h_bd
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      rw [hG_zero (θ₀, τ) (by simp [θ₀, norm_smul, inv_mul_cancel₀ hθ_pos.ne']), sub_zero,
        show ‖(θ, τ) - (θ₀, τ)‖ = 1 - ‖θ‖ by
          rw [Prod.norm_def, Prod.snd_sub, sub_self, norm_zero, max_eq_left (norm_nonneg _),
            Prod.fst_sub, show θ - θ₀ = (1 - ‖θ‖⁻¹) • θ by simp [θ₀, sub_smul], norm_smul,
            Real.norm_eq_abs, abs_of_nonpos (by linarith [(one_le_inv₀ hθ_pos).mpr hθ.le]),
            neg_sub, sub_mul, inv_mul_cancel₀ hθ_pos.ne', one_mul]] at hmv
      exact (hmv.trans_eq (by rw [mul_assoc, ← pow_succ])).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg h1m _))

private lemma hasTemperateGrowth_prodMk {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth) :
    (fun x ↦ (f x, g x)).HasTemperateGrowth :=
  (show (fun x ↦ (f x, g x)) = (fun x ↦ ContinuousLinearMap.inl ℝ F G (f x)) +
      (fun x ↦ ContinuousLinearMap.inr ℝ F G (g x)) from funext fun x ↦ by ext <;> simp) ▸
    ((ContinuousLinearMap.inl ℝ F G).hasTemperateGrowth.comp hf).add
      ((ContinuousLinearMap.inr ℝ F G).hasTemperateGrowth.comp hg)

private lemma hasTemperateGrowth_inv_energyFactor {d : ℕ} {m : ℝ} (hm : 0 < m) :
    (fun ξ : SpaceVec d ↦ (energyFactor m ξ)⁻¹).HasTemperateGrowth := by
  have heq : (fun ξ : SpaceVec d ↦ (energyFactor m ξ)⁻¹) = fun ξ ↦
      Complex.reCLM (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((-1 / 2 : ℝ) : ℂ)) := funext fun ξ ↦ by
    rw [← Complex.ofReal_cpow (by positivity), Complex.reCLM_apply, Complex.ofReal_re,
      energyFactor_def, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), neg_div]
  exact heq ▸ Complex.reCLM.hasTemperateGrowth.comp (hasTemperateGrowth_energyFactor_cpow hm _)

private lemma one_sub_norm_div_energyFactor_le {d : ℕ} {m : ℝ} (hm : 0 < m) (ξ : SpaceVec d) :
    (1 + ‖ξ‖) ^ 2 * (1 - ‖ξ‖ / energyFactor m ξ) ≤ 4 * max 1 (m ^ 2) := by
  have hE_pos := energyFactor_pos hm ξ
  have h1 : 1 - ‖ξ‖ / energyFactor m ξ ≤ m ^ 2 / (‖ξ‖ ^ 2 + m ^ 2) := by
    rw [one_sub_div hE_pos.ne', div_le_div_iff₀ hE_pos (by positivity)]
    have hE_sq : energyFactor m ξ ^ 2 = ‖ξ‖ ^ 2 + m ^ 2 :=
      energyFactor_def m ξ ▸ Real.sq_sqrt (by positivity)
    have hle : ‖ξ‖ ≤ energyFactor m ξ :=
      energyFactor_def m ξ ▸ Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg m])
    nlinarith [hE_sq, mul_nonneg hE_pos.le (mul_nonneg (norm_nonneg ξ) (sub_nonneg.mpr hle))]
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]; by_cases hξ : ‖ξ‖ ≤ 1
  · have h4 : (1 + ‖ξ‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg ξ]
    nlinarith [h4, le_max_left 1 (m ^ 2), sq_nonneg ‖ξ‖, sq_nonneg m]
  · push Not at hξ; have h4 : (1 + ‖ξ‖) ^ 2 ≤ 4 * ‖ξ‖ ^ 2 := by nlinarith
    nlinarith [h4, le_max_right 1 (m ^ 2), sq_nonneg ‖ξ‖, sq_nonneg m]

private lemma norm_smul_inv_energyFactor_lt_one {d : ℕ} {m : ℝ} (hm : 0 < m)
    {s : ℝ} (hs : |s| = 1) (ξ : SpaceVec d) : ‖(s * (energyFactor m ξ)⁻¹) • ξ‖ < 1 := by
  have hE_pos := energyFactor_pos hm ξ
  rw [norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_pos (inv_pos.mpr hE_pos),
    inv_mul_eq_div, div_lt_one hE_pos]; exact lt_of_pow_lt_pow_left₀ 2 hE_pos.le
    (by rw [energyFactor_def, Real.sq_sqrt (by positivity)]; nlinarith [sq_pos_of_pos hm])

private noncomputable def radialPullbackSchwartz {d n : ℕ} {m : ℝ} (hm : 0 < m) (s : ℝ)
    (hs : |s| = 1) (H : SpacetimeVec d n → ℂ) (hH_cd : ContDiff ℝ ∞ H)
    (hH_supp : HasCompactSupport H) (hH_zero : ∀ q : SpacetimeVec d n, 1 ≤ ‖q.1‖ → H q = 0)
    (hH_time : ∀ q : SpacetimeVec d n, 2 ≤ ‖q.2‖ → H q = 0) : 𝓢(SpacetimeVec d n, ℂ) :=
  let h1 := (ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n)).hasTemperateGrowth
  let g : SpacetimeVec d n → SpacetimeVec d n :=
    fun q ↦ ((s * (energyFactor m q.1)⁻¹) • q.1, s • q.2)
  have hg_tg : g.HasTemperateGrowth := hasTemperateGrowth_prodMk
    (((Function.HasTemperateGrowth.const s).mul ((hasTemperateGrowth_inv_energyFactor hm).comp
      h1)).smul h1) ((Function.HasTemperateGrowth.const s).smul
      (ContinuousLinearMap.snd ℝ (SpaceVec d) (TimeVec n)).hasTemperateGrowth)
  { toFun := H ∘ g, smooth' := hH_cd.comp hg_tg.1, decay' := fun k r ↦ by
      rcases hg_tg.norm_iteratedFDeriv_le_uniform r with ⟨N, D₀, _, hD₀⟩; let M := k + N * r
      choose Ci hCi_pos hCi using fun i : Fin (r + 1) ↦ bound_of_vanish_outside_ball M
        (iteratedFDeriv ℝ i.1 H) (hH_cd.iteratedFDeriv_right (by simp : (∞ : ℕ∞ω) + i.1 ≤ ∞))
        (hH_supp.iteratedFDeriv i.1) (iteratedFDeriv_eq_zero_of_one_le hH_cd hH_zero i.1)
      let C₁ := 1 + ∑ i : Fin (r + 1), Ci i; let D₁ := max 1 (D₀ * 3 ^ N)
      have hC₁_pos : 0 < C₁ :=
        add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ (hCi_pos i).le)
      refine ⟨3 ^ k * (r.factorial : ℝ) * C₁ * D₁ ^ r * (4 * max 1 (m ^ 2)) ^ M, fun q ↦ ?_⟩
      by_cases hq2 : 2 < ‖q.2‖
      · have hev : H ∘ g =ᶠ[𝓝 q] 0 := Filter.eventually_of_mem
          ((isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).mem_nhds hq2)
          fun y hy ↦ hH_time (g y) (by simpa [g, norm_smul, Real.norm_eq_abs, hs] using hy.le)
        rw [(hev.iteratedFDeriv ℝ r).eq_of_nhds, iteratedFDeriv_zero_fun, norm_zero, mul_zero]
        positivity
      · push Not at hq2; have hq_norm : 1 + ‖q‖ ≤ 3 * (1 + ‖q.1‖) := by
          rw [Prod.norm_def]; linarith [max_le (by linarith : ‖q.1‖ ≤ ‖q.1‖ + 2)
            (by linarith [norm_nonneg q.1] : ‖q.2‖ ≤ ‖q.1‖ + 2), norm_nonneg q.1]
        have hg1_norm : ‖(g q).1‖ = ‖q.1‖ / energyFactor m q.1 := by
          simp only [g, norm_smul, norm_mul, Real.norm_eq_abs, hs, one_mul,
            abs_of_pos (inv_pos.mpr (energyFactor_pos hm q.1)), div_eq_inv_mul]
        have hg1_lt := norm_smul_inv_energyFactor_lt_one hm hs q.1
        have hcomp : ‖iteratedFDeriv ℝ r (H ∘ g) q‖ ≤ (r.factorial : ℝ) * (C₁ * (1 - ‖(g q).1‖) ^
            M) * (D₁ * (1 + ‖q.1‖) ^ N) ^ r := norm_iteratedFDeriv_comp_le hH_cd hg_tg.1
          (by simp) q (fun i hi ↦ (hCi ⟨i, Nat.lt_succ_of_le hi⟩ (g q).1 (g q).2 hg1_lt).trans
            (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ ↦ (hCi_pos j).le)
              (Finset.mem_univ _)).trans (by dsimp [C₁]; linarith)) (pow_nonneg (sub_nonneg.mpr
              hg1_lt.le) M))) fun i _ hi ↦ (hD₀ i hi q).trans (((mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hq_norm N) (by positivity)).trans
            ((mul_le_mul_of_nonneg_right (le_max_right 1 (D₀ * 3 ^ N)) (by positivity)).trans_eq'
              (by rw [mul_pow]; ring))).trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le
            (le_max_left _ _) (one_le_pow₀ (by linarith [norm_nonneg q.1]))) (by omega)))
        have hpow_comb : (1 + ‖q.1‖) ^ M * (1 - ‖(g q).1‖) ^ M ≤ (4 * max 1 (m ^ 2)) ^ M :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [norm_nonneg q.1])
            (by omega : M ≤ 2 * M)) (pow_nonneg (sub_nonneg.mpr hg1_lt.le) M)).trans
            ((by rw [pow_mul, mul_pow] : (1 + ‖q.1‖) ^ (2 * M) * (1 - ‖(g q).1‖) ^ M =
              ((1 + ‖q.1‖) ^ 2 * (1 - ‖(g q).1‖)) ^ M) ▸ pow_le_pow_left₀ (by positivity)
              (by rw [hg1_norm]; exact one_sub_norm_div_energyFactor_le hm q.1) M)
        refine (mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) ((le_add_of_nonneg_left
          zero_le_one).trans hq_norm) k).trans_eq (mul_pow _ _ _)) hcomp (norm_nonneg _)
          (by positivity)).trans ((mul_le_mul_of_nonneg_left hpow_comb (by positivity)).trans_eq'
            (by rw [mul_pow, ← pow_mul]; dsimp [M]; rw [pow_add]; ring)) }

private lemma isSchwartzOnMassShell_densityFromAsymp_aux {d n : ℕ} {m : ℝ}
    (hm : 0 < m) (f : 𝓢(SpacetimeVec d n, ℂ)) {U : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ}
    (hU : IsZeroInfiniteOrderOnBall d n U) (s : ℝ) (hs : |s| = 1) (c_exp c_f : ℂ)
    (a : SpacetimeVec d n → ℂ)
    (ha : ∀ (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1), a (shellPoint m ξ σ) =
      ((4 * Real.pi * m : ℝ) : ℂ) * c_exp *
        (((2 * Real.pi / ‖(shellPoint m ξ σ).2‖ : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2)) *
        U ((s * (energyFactor m ξ)⁻¹) • ξ,
          ⟨s • (σ : TimeVec n), by simp [norm_smul, hs, norm_eq_of_mem_sphere]⟩) +
      c_f * Complex.I * (Real.pi : ℂ) * paperFourierTransform f (shellPoint m ξ σ)) :
    IsSchwartzOnMassShell m a := by
  rw [isSchwartzOnMassShell_iff]; rw [isZeroInfiniteOrderOnBall_iff] at hU
  rcases hU with ⟨Utilde, hUtilde_cd, hUtilde_supp, hUtilde_eq⟩
  let ψ : ContDiffBump (0 : TimeVec n) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  let H : SpacetimeVec d n → ℂ := fun p ↦ ((ψ p.2 : ℝ) : ℂ) * Utilde p
  have hH_cd : ContDiff ℝ ∞ H :=
    (Complex.ofRealCLM.contDiff.comp (ψ.contDiff.comp contDiff_snd)).mul hUtilde_cd
  have hH_supp : HasCompactSupport H := HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : SpaceVec d) 1).prod (isCompact_closedBall (0 : TimeVec n) 2))
    fun p hp ↦ ⟨(hUtilde_supp fun h0 ↦ hp (by simp [H, h0])).1, mem_closedBall_zero_iff.mpr
      (not_lt.mp fun hlt ↦ hp (by simp [H, ψ.zero_of_le_dist (by simpa using hlt.le)]))⟩
  have hH_zero : ∀ q : SpacetimeVec d n, 1 ≤ ‖q.1‖ → H q = 0 :=
    eq_zero_of_one_le_of_eq_zero_of_one_lt hH_cd.continuous fun q hq ↦ by
      simp [H, show Utilde q = 0 from not_not.mp fun hne ↦ by
        have := mem_closedBall_zero_iff.mp (hUtilde_supp hne).1; linarith]
  let S₁ := radialPullbackSchwartz hm s hs H hH_cd hH_supp hH_zero fun q hq ↦ by
    simp [H, ψ.zero_of_le_dist (by simpa [dist_zero_right] using hq)]
  let r₀ : ℝ := ((d : ℝ) + (n : ℝ) - 1) / 2; let r₂ : ℝ := (n : ℝ) / 2 - 1
  let r₁ : ℝ := r₂ - r₀ / 2
  have hfst := (ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n)).hasTemperateGrowth
  let mult₁ : SpacetimeVec d n → ℂ := fun q ↦ ((1 / 2 : ℂ) * ((4 * Real.pi * m : ℝ) : ℂ) *
    c_exp * (((2 * Real.pi) ^ r₀ : ℝ) : ℂ)) * (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (r₁ : ℂ))
  have hmult₁ : mult₁.HasTemperateGrowth := (Function.HasTemperateGrowth.const _).mul
    ((hasTemperateGrowth_energyFactor_cpow hm r₁).comp hfst)
  let g_f : SpacetimeVec d n → SpacetimeVec d n := fun q ↦ (q.1, energyFactor m q.1 • q.2)
  have hg_f_tg : g_f.HasTemperateGrowth := hasTemperateGrowth_prodMk hfst
    (((hasTemperateGrowth_energyFactor hm).comp hfst).smul
      (ContinuousLinearMap.snd ℝ (SpaceVec d) (TimeVec n)).hasTemperateGrowth)
  have hg_f_up : ∃ (k : ℕ) (C : ℝ), ∀ q : SpacetimeVec d n, ‖q‖ ≤ C * (1 + ‖g_f q‖) ^ k :=
    ⟨1, 1 + m⁻¹, fun q ↦ by
      have hm_le : m ≤ energyFactor m q.1 :=
        energyFactor_def m q.1 ▸ Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖q.1‖])
      have hq1 : ‖q.1‖ ≤ ‖g_f q‖ := le_max_left _ _
      have hq2 : ‖q.2‖ ≤ m⁻¹ * ‖g_f q‖ := ((le_div_iff₀' hm).mpr
        ((mul_le_mul_of_nonneg_right hm_le (norm_nonneg q.2)).trans
          (by rw [← Real.norm_of_nonneg (energyFactor_pos hm q.1).le, ← norm_smul]
              exact le_max_right _ _))).trans_eq (div_eq_inv_mul _ _)
      rw [pow_one, Prod.norm_def, max_le_iff]
      constructor <;> nlinarith [norm_nonneg (g_f q), inv_pos.mpr hm]⟩
  let mult₂ : SpacetimeVec d n → ℂ := fun q ↦
    ((1 / 2 : ℂ) * c_f * Complex.I * (Real.pi : ℂ)) * (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (r₂ : ℂ))
  have hmult₂ : mult₂.HasTemperateGrowth := (Function.HasTemperateGrowth.const _).mul
    ((hasTemperateGrowth_energyFactor_cpow hm r₂).comp hfst)
  refine ⟨SchwartzMap.smulLeftCLM ℂ mult₁ S₁ + SchwartzMap.smulLeftCLM ℂ mult₂
    ((paperFourierTransformSchwartz f).compCLM ℂ hg_f_tg hg_f_up), fun ξ σ ↦ ?_⟩
  rw [sphericalDensity_def, ha ξ σ]; let σs : sphere (0 : TimeVec n) 1 :=
    ⟨s • (σ : TimeVec n), by simp [norm_smul, hs, norm_eq_of_mem_sphere]⟩
  have hS1_eq : S₁ (ξ, (σ : TimeVec n)) = U ((s * (energyFactor m ξ)⁻¹) • ξ, σs) := by
    change H ((s * (energyFactor m ξ)⁻¹) • ξ, s • (σ : TimeVec n)) = _; dsimp only [H]
    rw [ψ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      hs, one_mul, norm_eq_of_mem_sphere]; norm_num [ψ]), Complex.ofReal_one, one_mul]
    exact hUtilde_eq ⟨_, mem_ball_zero_iff.mpr (norm_smul_inv_energyFactor_lt_one hm hs ξ)⟩ σs
  have hbase_pos : 0 < ‖ξ‖ ^ 2 + m ^ 2 := by positivity
  have hexp2 : (((n : ℂ) / 2) - 1) = (r₂ : ℂ) := by dsimp [r₂]; push_cast; ring
  have hpow_comb : (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) *
      (((2 * Real.pi / ‖(shellPoint m ξ σ).2‖ : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2)) =
    (((2 * Real.pi) ^ r₀ : ℝ) : ℂ) * (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (r₁ : ℂ)) := by
    rw [show (((d : ℂ) + (n : ℂ) - 1) / 2) = (r₀ : ℂ) by dsimp [r₀]; push_cast; ring, hexp2,
      ← Complex.ofReal_cpow hbase_pos.le, ← Complex.ofReal_cpow (by positivity),
      show 2 * Real.pi / ‖(shellPoint m ξ σ).2‖ = (2 * Real.pi) * (‖ξ‖ ^ 2 + m ^ 2) ^ (-1 / 2 : ℝ)
        by rw [norm_shellPoint_snd, Real.sqrt_eq_rpow, div_eq_mul_inv,
          ← Real.rpow_neg hbase_pos.le, neg_div], Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hbase_pos.le, show (-1 / 2 : ℝ) * r₀ = -r₀ / 2 by ring, Complex.ofReal_mul,
      Complex.ofReal_cpow hbase_pos.le, Complex.ofReal_cpow hbase_pos.le, mul_left_comm,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hbase_pos.ne')]
    congr 2; dsimp [r₁]; push_cast; ring
  rw [add_apply, SchwartzMap.smulLeftCLM_apply hmult₁, SchwartzMap.smulLeftCLM_apply hmult₂,
    SchwartzMap.compCLM_apply]
  simp only [smul_eq_mul, Function.comp_apply, paperFourierTransformSchwartz_apply, hS1_eq,
    show g_f (ξ, (σ : TimeVec n)) = shellPoint m ξ σ by
      simp [g_f, energyFactor_def, shellPoint_def]]; dsimp only [mult₁, mult₂]; rw [← hexp2]
  linear_combination (1 / 2 : ℂ) * (((4 * Real.pi * m : ℝ) : ℂ) * c_exp) *
    U ((s * (energyFactor m ξ)⁻¹) • ξ, σs) * hpow_comb.symm

/-- If $U_+ \in \mathcal{S}(B^d \times S^{n-1})$ and $f \in \mathcal{S}(\mathbb{R}^{d+n})$,
then `densityFromAsympPlus hn m f U_plus` belongs to $\mathcal{S}(\Sigma_m)$ (`thm-exist`). -/
theorem isSchwartzOnMassShell_densityFromAsympPlus {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {U_plus : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ}
    (hU : IsZeroInfiniteOrderOnBall d n U_plus) :
    IsSchwartzOnMassShell m (densityFromAsympPlus hn m f U_plus) := by
  refine isSchwartzOnMassShell_densityFromAsymp_aux hm f hU (-1) (by norm_num) (Complex.exp
    (-Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ))) 1 _ fun ξ σ ↦ ?_
  rw [densityFromAsympPlus_def, negUnitTime_shellPoint hn hm, norm_shellPoint_snd,
    show (⟨(-1 : ℝ) • (σ : TimeVec n), by simp [norm_eq_of_mem_sphere]⟩ :
      sphere (0 : TimeVec n) 1) = -σ from Subtype.ext (by simp)]
  simp [energyFactor_def, shellPoint_def]

/-- If $U_- \in \mathcal{S}(B^d \times S^{n-1})$ and $f \in \mathcal{S}(\mathbb{R}^{d+n})$,
then `densityFromAsympMinus hn m f U_minus` belongs to $\mathcal{S}(\Sigma_m)$ (`thm-exist`). -/
theorem isSchwartzOnMassShell_densityFromAsympMinus {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {U_minus : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ}
    (hU : IsZeroInfiniteOrderOnBall d n U_minus) :
    IsSchwartzOnMassShell m (densityFromAsympMinus hn m f U_minus) := by
  refine isSchwartzOnMassShell_densityFromAsymp_aux hm f hU 1 (by norm_num) (Complex.exp
    (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ))) (-1) _ fun ξ σ ↦ ?_
  rw [densityFromAsympMinus_def, posUnitTime_shellPoint hn hm, norm_shellPoint_snd,
    show (⟨(1 : ℝ) • (σ : TimeVec n), by simp [norm_eq_of_mem_sphere]⟩ :
      sphere (0 : TimeVec n) 1) = σ from Subtype.ext (by simp)]
  simp [energyFactor_def, shellPoint_def, sub_eq_add_neg]

private lemma isOpen_ball_prod_univ (d n : ℕ) :
    IsOpen (ball (0 : SpaceVec d) 1 ×ˢ (univ : Set (TimeVec n))) :=
  (@isOpen_ball (SpaceVec d) _ 0 1).prod isOpen_univ

private lemma norm_iteratedFDeriv_smul_le_of_ball {d n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : SpacetimeVec d n → ℝ}
    {g : SpacetimeVec d n → F} (hf : ContDiffOn ℝ ∞ f (ball 0 1 ×ˢ univ))
    (hg : ContDiffOn ℝ ∞ g (ball 0 1 ×ˢ univ)) {p : SpacetimeVec d n}
    (hp : p ∈ ball (0 : SpaceVec d) 1 ×ˢ (univ : Set (TimeVec n))) {k : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hf_bd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f p‖ ≤ A)
    (hg_bd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g p‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun q ↦ f q • g q) p‖ ≤ 2 ^ k * A * B := by
  have hO := isOpen_ball_prod_univ d n; rw [← iteratedFDerivWithin_of_isOpen k hO hp]
  have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A * B)) = 2 ^ k * A * B := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  refine (norm_iteratedFDerivWithin_smul_le hf hg hO.uniqueDiffOn hp (by simp)).trans
    ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq hsum)
  rw [iteratedFDerivWithin_of_isOpen i hO hp, iteratedFDerivWithin_of_isOpen (k - i) hO hp]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hf_bd i (Nat.lt_succ_iff.mp
    (Finset.mem_range.mp hi))) (Nat.cast_nonneg _)) (hg_bd (k - i) (by omega))
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma contDiff_of_contDiffOn_ball_prod_zero {d n : ℕ} :
    ∀ (k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : SpacetimeVec d n → F),
      ContDiffOn ℝ ∞ h (ball (0 : SpaceVec d) 1 ×ˢ univ) →
      (∀ p : SpacetimeVec d n, 1 ≤ ‖p.1‖ → h p = 0) →
      (∀ (j : ℕ) (p₀ : SpacetimeVec d n), ‖p₀.1‖ = 1 →
        Tendsto (iteratedFDeriv ℝ j h) (𝓝[ball (0 : SpaceVec d) 1 ×ˢ univ] p₀) (𝓝 0)) →
      ContDiff ℝ k h
  | 0, F, _, _, h, h_cd, h_zero, h_lim => by
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]; intro p₀
    rcases lt_trichotomy ‖p₀.1‖ 1 with hlt | heq | hgt
    · have hp₀ : p₀ ∈ ball 0 1 ×ˢ univ := ⟨mem_ball_zero_iff.mpr hlt, trivial⟩
      exact (h_cd.continuousOn.continuousWithinAt hp₀).continuousAt
        ((isOpen_ball_prod_univ d n).mem_nhds hp₀)
    · rw [ContinuousAt, h_zero p₀ heq.ge, Metric.tendsto_nhds_nhds]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
        (tendsto_zero_iff_norm_tendsto_zero.mp (h_lim 0 p₀ heq) (ball_mem_nhds 0 hε))
      refine ⟨δ, hδ_pos, fun {p} hp ↦ ?_⟩; by_cases hp1 : ‖p.1‖ < 1
      · simpa [dist_zero_right, norm_iteratedFDeriv_zero] using
          hδ ⟨hp, mem_ball_zero_iff.mpr hp1, trivial⟩
      · push Not at hp1; rwa [dist_zero_right, h_zero p hp1, norm_zero]
    · exact (continuousAt_const (y := (0 : F))).congr (Filter.eventually_of_mem ((isOpen_lt
        continuous_const (continuous_norm.comp continuous_fst)).mem_nhds hgt)
        fun p hp ↦ (h_zero p hp.le).symm)
  | k + 1, F, _, _, h, h_cd, h_zero, h_lim => by
    have h_cont := contDiff_zero.mp (contDiff_of_contDiffOn_ball_prod_zero 0 h h_cd h_zero h_lim)
    let D : SpacetimeVec d n → _ := fun p ↦ if ‖p.1‖ < 1 then fderiv ℝ h p else 0
    have hopenB := isOpen_ball_prod_univ d n
    have h_has : ∀ p₀ : SpacetimeVec d n, HasFDerivAt h (D p₀) p₀ := fun p₀ ↦ by
      rcases lt_trichotomy ‖p₀.1‖ 1 with hlt | heq | hgt
      · have hp₀ : p₀ ∈ ball 0 1 ×ˢ univ := ⟨mem_ball_zero_iff.mpr hlt, trivial⟩
        simpa [D, hlt] using (((h_cd p₀ hp₀).differentiableWithinAt (by simp)).differentiableAt
          (hopenB.mem_nhds hp₀)).hasFDerivAt
      · rw [show D p₀ = 0 by simp [D, heq], hasFDerivAt_iff_isLittleO_nhds_zero,
          Asymptotics.isLittleO_iff]; intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
          (show {p : SpacetimeVec d n | ‖fderiv ℝ h p‖ ≤ ε} ∈ 𝓝[ball 0 1 ×ˢ univ] p₀ by
            filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp (h_lim 1 p₀ heq))
              (Iio_mem_nhds hε)] with p hp
            rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]; exact hp.le)
        rw [Filter.eventually_iff, Metric.mem_nhds_iff]
        refine ⟨δ, hδ_pos, fun y (hy : y ∈ ball 0 δ) ↦ ?_⟩; set p := p₀ + y
        change ‖h p - h p₀ - (0 : SpacetimeVec d n →L[ℝ] F) y‖ ≤ ε * ‖y‖
        rw [h_zero p₀ heq.ge, sub_zero, zero_apply, sub_zero]; by_cases hp1 : 1 ≤ ‖p.1‖
        · rw [h_zero p hp1, norm_zero]; positivity
        · push Not at hp1; let γ : ℝ → SpacetimeVec d n := fun t ↦ p + t • (p₀ - p)
          have hγ_mem : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ ball p₀ δ ∩ (ball 0 1 ×ˢ univ) := fun t ht ↦ by
            have h1t : 0 < 1 - t := sub_pos.mpr ht.2
            refine ⟨mem_ball_iff_norm.mpr ?_, mem_ball_zero_iff.mpr ?_, trivial⟩
            · rw [show γ t - p₀ = (1 - t) • y by simp only [γ, p]; module, norm_smul,
                Real.norm_of_nonneg h1t.le]
              nlinarith [ht.1, ht.2, norm_nonneg y, mem_ball_zero_iff.mp hy]
            · have hle := norm_add_le ((1 - t) • p.1) (t • p₀.1)
              rw [show (1 - t) • p.1 + t • p₀.1 = (γ t).1 by simp [γ]; module,
                norm_smul, norm_smul, Real.norm_of_nonneg h1t.le, Real.norm_of_nonneg ht.1,
                heq, mul_one] at hle; nlinarith [ht.1, ht.2, hp1]
          simpa [show γ 1 = p₀ by dsimp [γ]; module, h_zero p₀ heq.ge,
            show γ 0 = p by dsimp [γ]; module] using
            norm_image_sub_le_of_norm_deriv_right_le_segment
              (h_cont.comp (by fun_prop : Continuous γ)).continuousOn
              (fun t ht ↦ ((((h_cd (γ t) (hγ_mem t ht).2).differentiableWithinAt (by simp)
                ).differentiableAt (hopenB.mem_nhds (hγ_mem t ht).2)).hasFDerivAt.comp_hasDerivAt
                  t (((hasDerivAt_id t).smul_const (p₀ - p)).const_add p)).hasDerivWithinAt)
              (fun t ht ↦ ((fderiv ℝ h (γ t)).le_opNorm _).trans (by
                rw [one_smul, show p₀ - p = -y by dsimp [p]; abel, norm_neg]
                exact mul_le_mul_of_nonneg_right (hδ (hγ_mem t ht)) (norm_nonneg y)))
              1 (right_mem_Icc.mpr zero_le_one)
      · rw [show D p₀ = 0 by simp [D, hgt.le]]
        exact (hasFDerivAt_const (0 : F) p₀).congr_of_eventuallyEq (Filter.eventually_of_mem
          ((isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).mem_nhds hgt)
          fun p hp ↦ h_zero p hp.le)
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = ((k : ℕ∞) : ℕ∞ω) + 1 by simp, contDiff_succ_iff_fderiv]
    refine ⟨fun p ↦ (h_has p).differentiableAt, fun h ↦ by simp at h,
      contDiff_of_contDiffOn_ball_prod_zero k (fderiv ℝ h) ((h_cd.fderivWithin
        hopenB.uniqueDiffOn (by simp)).congr fun p hp ↦ (fderivWithin_of_isOpen hopenB hp).symm)
        (fun p hp ↦ (h_has p).fderiv.trans (ite_eq_right_iff.mpr fun hlt ↦
          absurd hp (not_le.mpr hlt))) fun j p₀ hp₀ ↦ tendsto_zero_iff_norm_tendsto_zero.mpr
        (by simpa [norm_iteratedFDeriv_fderiv] using
          tendsto_zero_iff_norm_tendsto_zero.mp (h_lim (j + 1) p₀ hp₀))⟩

private lemma norm_iteratedFDeriv_clm_le_of_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {M : ℝ}
    {x : E} (hx : ‖L x‖ ≤ M) : ∀ j, ‖iteratedFDeriv ℝ j L x‖ ≤ max M ‖L‖
  | 0 => by simpa only [norm_iteratedFDeriv_zero] using hx.trans (le_max_left _ _)
  | 1 => by rw [norm_iteratedFDeriv_one, L.fderiv]; exact le_max_right _ _
  | j + 2 => by rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ ↦ L from funext
      fun _ ↦ L.fderiv, iteratedFDeriv_const_of_ne j.succ_ne_zero _]; simp

private lemma contDiffOn_one_sub_norm_sq_rpow {d n : ℕ} (α : ℝ) :
    ContDiffOn ℝ ∞ (fun q : SpacetimeVec d n ↦ (1 - ‖q.1‖ ^ 2) ^ α) (ball 0 1 ×ˢ univ) :=
  ((show (fun q : SpacetimeVec d n ↦ 1 - ‖q.1‖ ^ 2) =
      fun q : SpacetimeVec d n ↦ 1 - ⟪q.1, q.1⟫_ℝ from
    funext fun q ↦ by rw [real_inner_self_eq_norm_sq]) ▸ contDiff_const.sub
    (contDiff_fst.inner ℝ contDiff_fst)).contDiffOn.rpow_const_of_ne fun q hq ↦
      (by nlinarith [mem_ball_zero_iff.mp hq.1, norm_nonneg q.1] : 0 < 1 - ‖q.1‖ ^ 2).ne'

private lemma norm_iteratedFDeriv_one_sub_norm_sq_rpow_le {d n : ℕ} :
    ∀ (k : ℕ) (α : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ u ≤ k, ∀ i ≤ u, ∀ p : SpacetimeVec d n,
      ‖p.1‖ < 1 → ‖iteratedFDeriv ℝ i (fun q : SpacetimeVec d n ↦ (1 - ‖q.1‖ ^ 2) ^ α) p‖ ≤
        C * (1 - ‖p.1‖ ^ 2) ^ (α - u)
  | 0, α => ⟨1, zero_lt_one, fun u hu i hi p hp1 ↦ by
    obtain ⟨rfl, rfl⟩ : u = 0 ∧ i = 0 := by omega
    simp [abs_of_pos (Real.rpow_pos_of_pos (by nlinarith [norm_nonneg p.1] :
      0 < 1 - ‖p.1‖ ^ 2) α)]⟩
  | k + 1, α => by
    obtain ⟨C₀, _, hC₀⟩ := norm_iteratedFDeriv_one_sub_norm_sq_rpow_le (d := d) (n := n) k α
    obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
      norm_iteratedFDeriv_one_sub_norm_sq_rpow_le (d := d) (n := n) k (α - 1)
    let fstL := ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n)
    let P := (ContinuousLinearMap.compL ℝ (SpacetimeVec d n) (SpaceVec d) ℝ).flip fstL
    let L₀ : SpaceVec d →L[ℝ] (SpaceVec d →L[ℝ] ℝ) := (-2 * α) • innerSL ℝ
    let L := (P.comp L₀).comp fstL
    let φ : ℝ → SpacetimeVec d n → ℝ := fun β q ↦ (1 - ‖q.1‖ ^ 2) ^ β
    refine ⟨max C₀ (2 ^ k * C₁ * max (‖P‖ * ‖L₀‖) ‖L‖ + 1), by positivity,
      fun u hu i hi p hp1 ↦ ?_⟩
    have hpos : 0 < 1 - ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1]
    rcases Nat.lt_or_eq_of_le hu with hu_lt | rfl
    · exact (hC₀ u (Nat.lt_succ_iff.mp hu_lt) i hi p hp1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hpos.le _))
    · rcases Nat.lt_or_eq_of_le hi with hi_lt | rfl
      · exact (hC₀ k le_rfl i (Nat.lt_succ_iff.mp hi_lt) p hp1).trans (mul_le_mul
          (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_ge hpos
            (by nlinarith [sq_nonneg ‖p.1‖]) (by push_cast; linarith))
          (Real.rpow_nonneg hpos.le _) (by positivity))
      · have hp_mem : p ∈ ball 0 1 ×ˢ univ := ⟨mem_ball_zero_iff.mpr hp1, trivial⟩
        have hev : fderiv ℝ (φ α) =ᶠ[𝓝 p] fun q ↦ φ (α - 1) q • L q :=
          Filter.eventually_of_mem ((isOpen_ball_prod_univ d n).mem_nhds hp_mem) fun q hq ↦ by
            have hqpos : 0 < 1 - ‖q.1‖ ^ 2 := by
              nlinarith [mem_ball_zero_iff.mp hq.1, norm_nonneg q.1]
            have h2 := ((Real.hasStrictDerivAt_rpow_const_of_ne hqpos.ne' α).hasDerivAt
              ).comp_hasFDerivAt q (((hasStrictFDerivAt_norm_sq q.1).hasFDerivAt.comp q
                fstL.hasFDerivAt).const_sub 1)
            rw [show φ α = (fun x : ℝ ↦ x ^ α) ∘ fun x : SpacetimeVec d n ↦
                1 - ((fun z : SpaceVec d ↦ ‖z‖ ^ 2) ∘ Prod.fst) x from rfl, h2.fderiv]
            refine ContinuousLinearMap.ext fun v ↦ by
              simp only [φ, L, P, L₀, fstL, smul_apply, neg_apply, ContinuousLinearMap.coe_comp,
                Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.flip_apply,
                ContinuousLinearMap.compL_apply, smul_eq_mul]; rw [innerSL_apply_apply ℝ]; ring
        rw [← norm_iteratedFDeriv_fderiv, (hev.iteratedFDeriv ℝ k).eq_of_nhds,
          show α - ((k + 1 : ℕ) : ℝ) = (α - 1) - (k : ℕ) by push_cast; ring]
        have hL_bd : ∀ j, ‖iteratedFDeriv ℝ j L p‖ ≤ max (‖P‖ * ‖L₀‖) ‖L‖ :=
          norm_iteratedFDeriv_clm_le_of_bound L ((P.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((L₀.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
              (show ‖fstL p‖ ≤ 1 from hp1.le) (norm_nonneg L₀)).trans_eq (mul_one _)))
              (norm_nonneg P)))
        exact (norm_iteratedFDeriv_smul_le_of_ball (contDiffOn_one_sub_norm_sq_rpow (α - 1))
          L.contDiff.contDiffOn hp_mem (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hpos.le _))
          (fun j hj ↦ hC₁ k le_rfl j hj p hp1) fun j _ ↦ hL_bd j).trans
          ((mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
            (le_max_right C₀ _)) (Real.rpow_nonneg hpos.le (α - 1 - k))).trans_eq' (by ring))

private lemma norm_iteratedFDeriv_rpow_smul_clm_le {d n : ℕ} (β : ℝ)
    (L : SpacetimeVec d n →L[ℝ] SpacetimeVec d n) {R : ℝ} (hR : 1 ≤ R) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ≤ k, ∀ p : SpacetimeVec d n, ‖p.1‖ < 1 → ‖p.2‖ ≤ R →
      ‖iteratedFDeriv ℝ u (fun q : SpacetimeVec d n ↦ ((1 - ‖q.1‖ ^ 2) ^ β) • L q) p‖ ≤
        C * (1 - ‖p.1‖ ^ 2) ^ (β - (u : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_iteratedFDeriv_one_sub_norm_sq_rpow_le (d := d) (n := n) k β
  refine ⟨2 ^ k * C₀ * (‖L‖ * R) + 1, by positivity, fun u hu p hp1 hp2 ↦ ?_⟩
  have hpos : 0 < 1 - ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1]
  have hB : ∀ i ≤ u, ‖iteratedFDeriv ℝ i L p‖ ≤ ‖L‖ * R := fun i _ ↦
    (norm_iteratedFDeriv_clm_le_of_bound L ((L.le_opNorm p).trans (mul_le_mul_of_nonneg_left
      (by rw [Prod.norm_def]; exact max_le (hp1.le.trans hR) hp2) (norm_nonneg _))) i).trans
      (max_le le_rfl (le_mul_of_one_le_right (norm_nonneg _) hR))
  exact (norm_iteratedFDeriv_smul_le_of_ball (contDiffOn_one_sub_norm_sq_rpow β)
    L.contDiff.contDiffOn ⟨mem_ball_zero_iff.mpr hp1, trivial⟩ (mul_nonneg hC₀_pos.le
      (Real.rpow_nonneg hpos.le _)) (fun i hi ↦ hC₀ u hu i hi p hp1) hB).trans
    ((mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hu) hC₀_pos.le) (by positivity)).trans
      (le_add_of_nonneg_right zero_le_one)) (Real.rpow_nonneg hpos.le _)).trans_eq' (by ring))

private lemma contDiff_schwartzPullback_rpow {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (s : ℝ) (hs : |s| = 1) (scaleTime : Bool) (α : ℝ) (Φ : 𝓢(SpacetimeVec d n, ℂ)) :
    ContDiff ℝ ∞ (fun p : SpacetimeVec d n ↦ if ‖p.1‖ < 1 then (((1 - ‖p.1‖ ^ 2) ^ α : ℝ) : ℂ) *
        Φ ((s * m * (1 - ‖p.1‖ ^ 2) ^ (-1 / 2 : ℝ)) • p.1,
          if scaleTime then (s * m * (1 - ‖p.1‖ ^ 2) ^ (-1 / 2 : ℝ)) • p.2 else s • p.2)
      else 0) := by
  let β : ℝ := if scaleTime then -1 / 2 else 0; let c₂ : ℝ := if scaleTime then s * m else s
  let L₁ := (ContinuousLinearMap.inl ℝ (SpaceVec d) (TimeVec n)).comp (.fst ℝ _ (TimeVec n))
  let L₂ := (ContinuousLinearMap.inr ℝ (SpaceVec d) (TimeVec n)).comp (.snd ℝ (SpaceVec d) _)
  let g₁ := fun p : SpacetimeVec d n ↦ ((1 - ‖p.1‖ ^ 2) ^ (-1 / 2 : ℝ)) • ((s * m) • L₁ p)
  let g₂ := fun p : SpacetimeVec d n ↦ ((1 - ‖p.1‖ ^ 2) ^ β) • (c₂ • L₂ p)
  let g := g₁ + g₂; let h : SpacetimeVec d n → ℂ :=
    fun p ↦ if ‖p.1‖ < 1 then (((1 - ‖p.1‖ ^ 2) ^ α : ℝ) : ℂ) * Φ (g p) else 0
  rw [show (fun p : SpacetimeVec d n ↦ if ‖p.1‖ < 1 then (((1 - ‖p.1‖ ^ 2) ^ α : ℝ) : ℂ) *
      Φ ((s * m * (1 - ‖p.1‖ ^ 2) ^ (-1 / 2 : ℝ)) • p.1, if scaleTime then
        (s * m * (1 - ‖p.1‖ ^ 2) ^ (-1 / 2 : ℝ)) • p.2 else s • p.2) else 0) = h from funext
    fun p ↦ by cases scaleTime <;> simp [h, g, g₁, g₂, L₁, L₂, β, c₂, smul_smul, mul_comm]]
  have hopenB := isOpen_ball_prod_univ d n; have hg₁_cd : ContDiffOn ℝ ∞ g₁ (ball 0 1 ×ˢ univ) :=
    (contDiffOn_one_sub_norm_sq_rpow (-1 / 2)).smul ((s * m) • L₁).contDiff.contDiffOn
  have hg₂_cd : ContDiffOn ℝ ∞ g₂ (ball 0 1 ×ˢ univ) :=
    (contDiffOn_one_sub_norm_sq_rpow β).smul (c₂ • L₂).contDiff.contDiffOn
  have hg_cd : ContDiffOn ℝ ∞ g (ball 0 1 ×ˢ univ) := hg₁_cd.add hg₂_cd
  have hh_cd : ContDiffOn ℝ ∞ h (ball 0 1 ×ˢ univ) :=
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_one_sub_norm_sq_rpow α)).mul
      (Φ.smooth'.comp_contDiffOn hg_cd)).congr fun p hp ↦
        ite_eq_left_iff.mpr fun hn ↦ absurd (mem_ball_zero_iff.mp hp.1) hn
  rw [contDiff_infty]; intro k; refine contDiff_of_contDiffOn_ball_prod_zero k h hh_cd
    (fun p hp ↦ ite_eq_right_iff.mpr fun hlt ↦ absurd hp (not_le.mpr hlt)) fun j p₀ hp₀ ↦ ?_
  let R := ‖p₀.2‖ + 1; have hR : 1 ≤ R := by linarith [norm_nonneg p₀.2]
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := norm_iteratedFDeriv_one_sub_norm_sq_rpow_le (d := d) (n := n) j α
  obtain ⟨Cg₁, _, hCg₁⟩ := norm_iteratedFDeriv_rpow_smul_clm_le (-1 / 2) ((s * m) • L₁) hR j
  obtain ⟨Cg₂, _, hCg₂⟩ := norm_iteratedFDeriv_rpow_smul_clm_le β (c₂ • L₂) hR j
  let B := 1 + Cg₁ + Cg₂; have hB_ge : 1 ≤ B := by dsimp [B]; linarith
  let Q := Nat.ceil |α| + 3 * j + 1; let P := 2 * Q; let S_Φ := schwartzFunctional j P Φ
  have hS_Φ := schwartzFunctional_nonneg j P Φ
  let K := 2 ^ j * C₁ * ((j.factorial : ℝ) * (S_Φ * (2 / m) ^ P) * B ^ j)
  have hev_bd : ∀ᶠ p in 𝓝[ball (0 : SpaceVec d) 1 ×ˢ univ] p₀,
      ‖iteratedFDeriv ℝ j h p‖ ≤ K * (1 - ‖p.1‖ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (ball_mem_nhds p₀ (by norm_num : (0 : ℝ) < 1 / 2))] with p hp_mem hp_ball
    have hp1_lt : ‖p.1‖ < 1 := mem_ball_zero_iff.mp hp_mem.1
    rw [mem_ball_iff_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_lt_iff] at hp_ball
    have hp1_gt : 1 / 2 < ‖p.1‖ := by
      linarith [hp_ball.1, norm_sub_norm_le p₀.1 p.1, norm_sub_rev p.1 p₀.1, hp₀]
    have hp2_le : ‖p.2‖ ≤ R := by linarith [hp_ball.2, norm_sub_norm_le p.2 p₀.2]
    set t := 1 - ‖p.1‖ ^ 2; have hp_nhds := hopenB.mem_nhds hp_mem
    have hpos : 0 < t := by nlinarith [norm_nonneg p.1]
    have hle1 : t ≤ 1 := by nlinarith [sq_nonneg ‖p.1‖]
    have hev : h =ᶠ[𝓝 p] fun q ↦ ((1 - ‖q.1‖ ^ 2) ^ α : ℝ) • Φ (g q) := Filter.eventually_of_mem
      hp_nhds fun q hq ↦ by dsimp only [h]; rw [ite_eq_left_iff.mpr fun h0 ↦ absurd
        (mem_ball_zero_iff.mp hq.1) h0, Complex.real_smul]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    have hC_Φ : ∀ u ≤ j, ‖iteratedFDeriv ℝ u Φ (g p)‖ ≤ (S_Φ * (2 / m) ^ P) * t ^ (Q : ℝ) := by
      have h1' : (m / 2) * t ^ (-1 / 2 : ℝ) ≤ ‖(g p).1‖ := by
        rw [(by simp [t, g, g₁, g₂, L₁, L₂, smul_smul, mul_comm] :
            (g p).1 = (s * m * t ^ (-1 / 2 : ℝ)) • p.1), norm_smul, Real.norm_eq_abs, abs_mul,
          abs_mul, hs, one_mul, abs_of_pos hm, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
        exact (mul_le_mul_of_nonneg_left hp1_gt.le (by positivity)).trans_eq' (by ring)
      have hlow : (m / 2) ^ P * t ^ (-(Q : ℝ)) ≤ (1 + ‖g p‖) ^ P := by
        have hpow := pow_le_pow_left₀ (by positivity) (h1'.trans (show ‖(g p).1‖ ≤ 1 + ‖g p‖ by
          rw [Prod.norm_def]; linarith [le_max_left ‖(g p).1‖ ‖(g p).2‖])) P
        rwa [mul_pow, ← Real.rpow_natCast (t ^ (-1 / 2 : ℝ)) P, ← Real.rpow_mul hpos.le,
          show (-1 / 2 : ℝ) * P = -(Q : ℝ) by dsimp [P]; push_cast; ring] at hpow
      intro u hu; refine ((le_div_iff₀' (by positivity : 0 < (m / 2) ^ P * t ^ (-(Q : ℝ)))).mpr
        ((mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans
          (norm_iteratedFDeriv_le_schwartzFunctional Φ hu P (g p)))).trans_eq ?_
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hpos.le, neg_neg, ← inv_pow, inv_div]; ring
    have hD_g : ∀ u, 1 ≤ u → u ≤ j →
        ‖iteratedFDeriv ℝ u g p‖ ≤ (B * t ^ (-2 : ℝ)) ^ u := fun u hu₁ hu_le ↦ by
      have hrpow_u : t ^ (-1 / 2 - (u : ℝ)) ≤ (t ^ (-2 : ℝ)) ^ u := by
        rw [← Real.rpow_natCast (t ^ (-2 : ℝ)) u, ← Real.rpow_mul hpos.le]
        exact Real.rpow_le_rpow_of_exponent_ge hpos hle1
          (by linarith [show (1 : ℝ) ≤ u by exact_mod_cast hu₁])
      rw [show g = g₁ + g₂ from rfl, iteratedFDeriv_add_apply ((hg₁_cd.contDiffAt hp_nhds).of_le
        (by simp)) ((hg₂_cd.contDiffAt hp_nhds).of_le (by simp))]
      refine (norm_add_le _ _).trans ((add_le_add (hCg₁ u hu_le p hp1_lt hp2_le)
        ((hCg₂ u hu_le p hp1_lt hp2_le).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hpos hle1 (show (-1 / 2 : ℝ) - u ≤ β - u by
            cases scaleTime <;> norm_num [β])) (by positivity)))).trans ?_)
      rw [← add_mul, mul_pow]; exact mul_le_mul ((by dsimp [B]; linarith : Cg₁ + Cg₂ ≤ B).trans
        (le_self_pow₀ hB_ge (n := u) (by omega))) hrpow_u (Real.rpow_nonneg hpos.le _)
        (by positivity)
    have hB : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (Φ ∘ g) p‖ ≤
        ((j.factorial : ℝ) * (S_Φ * (2 / m) ^ P) * B ^ j) * t ^ ((Q : ℝ) - 2 * (j : ℝ)) := by
      intro i hi; refine ((TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt
        (Φ.smooth'.contDiffAt.of_le (by simp)) ((hg_cd.contDiffAt hp_nhds).of_le (by simp))
        (fun u hu ↦ hC_Φ u (hu.trans hi)) (fun u hu₁ hu ↦ hD_g u hu₁ (hu.trans hi))).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right (show (i.factorial : ℝ) ≤ j.factorial from by
            exact_mod_cast Nat.factorial_le hi) (by positivity))
          (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hB_ge
            (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos hle1 (by norm_num))) hi)
          (by positivity) (by positivity))).trans_eq ?_
      rw [mul_pow B (t ^ (-2 : ℝ)) j, ← Real.rpow_natCast (t ^ (-2 : ℝ)) j, ← Real.rpow_mul
        hpos.le, show (Q : ℝ) - 2 * (j : ℝ) = (Q : ℝ) + (-2 : ℝ) * (j : ℝ) by ring,
        Real.rpow_add hpos]; ring
    have hrpow_comb : t ^ (α - j) * t ^ ((Q : ℝ) - 2 * (j : ℝ)) ≤ t := by
      have := Nat.le_ceil |α|; have := neg_le_abs α; rw [← Real.rpow_add hpos]
      exact (Real.rpow_le_rpow_of_exponent_ge hpos hle1
        (by dsimp [Q]; push_cast; linarith)).trans_eq (Real.rpow_one _)
    exact (norm_iteratedFDeriv_smul_le_of_ball (contDiffOn_one_sub_norm_sq_rpow α)
      (Φ.smooth'.comp_contDiffOn hg_cd) hp_mem
      (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hpos.le (α - j)))
      (fun i hi ↦ hC₁ j le_rfl i hi p hp1_lt) hB).trans
      ((mul_le_mul_of_nonneg_left hrpow_comb (by positivity)).trans_eq' (by dsimp [K]; ring))
  refine squeeze_zero_norm' (hev_bd.mono fun p hp ↦ by simpa using hp) ?_
  have htend : Continuous (fun p : SpacetimeVec d n ↦ K * (1 - ‖p.1‖ ^ 2)) := by fun_prop
  simpa [hp₀] using (htend.tendsto p₀).mono_left nhdsWithin_le_nhds

private lemma isZeroInfiniteOrderOnBall_asymptoticCoeff_aux {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {a : SpacetimeVec d n → ℂ} (ha : IsSchwartzOnMassShell m a)
    (s : ℝ) (hs : |s| = 1) (c_exp c_f : ℂ) (U : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ)
    (hU : ∀ (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1), U (θ, w) =
      (c_exp / ((4 * Real.pi * m : ℝ) : ℂ)) * (((m / (2 * Real.pi * Real.sqrt (1 - ‖θ‖ ^ 2)) :
        ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2)) *
        (a ((s * m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ,
            (s * m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n)) +
          c_f * Complex.I * (Real.pi : ℂ) * paperFourierTransform f
            ((s * m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ,
              (s * m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n)))) :
    IsZeroInfiniteOrderOnBall d n U := by
  rw [isZeroInfiniteOrderOnBall_iff]; rw [isSchwartzOnMassShell_iff] at ha; rcases ha with ⟨A, hA⟩
  let r₀ : ℝ := ((d : ℝ) + (n : ℝ) - 1) / 2; let r_n : ℝ := 1 - (n : ℝ) / 2
  let α₁ : ℝ := -r₀ / 2 - r_n; let α₂ : ℝ := -r₀ / 2
  let k₁ : ℂ := 2 * (c_exp / ((4 * Real.pi * m : ℝ) : ℂ)) *
    (((m / (2 * Real.pi)) ^ r₀ * (m ^ 2) ^ r_n : ℝ) : ℂ)
  let k₂ : ℂ := (c_exp / ((4 * Real.pi * m : ℝ) : ℂ)) * (((m / (2 * Real.pi)) ^ r₀ : ℝ) : ℂ) *
    (c_f * Complex.I * (Real.pi : ℂ))
  let h₁ : SpacetimeVec d n → ℂ := fun p ↦ if ‖p.1‖ < 1 then (((1 - ‖p.1‖ ^ 2) ^ α₁ : ℝ) : ℂ) *
    A ((s * m * (1 - ‖p.1‖ ^ 2) ^ (-1 / 2 : ℝ)) • p.1, s • p.2) else 0
  let h₂ : SpacetimeVec d n → ℂ := fun p ↦ if ‖p.1‖ < 1 then (((1 - ‖p.1‖ ^ 2) ^ α₂ : ℝ) : ℂ) *
    (paperFourierTransformSchwartz f) ((s * m * (1 - ‖p.1‖ ^ 2) ^ (-1 / 2 : ℝ)) • p.1,
      (s * m * (1 - ‖p.1‖ ^ 2) ^ (-1 / 2 : ℝ)) • p.2) else 0
  refine ⟨fun p ↦ k₁ * h₁ p + k₂ * h₂ p,
    (contDiff_const.mul (by simpa [h₁] using contDiff_schwartzPullback_rpow hm s hs false α₁ A)
      ).add (contDiff_const.mul (by simpa [h₂] using
        contDiff_schwartzPullback_rpow hm s hs true α₂ (paperFourierTransformSchwartz f))), ?_,
    fun θ w ↦ ?_⟩
  · intro p hp; refine ⟨mem_closedBall_zero_iff.mpr (not_lt.mp fun hlt ↦ hp ?_), trivial⟩
    simp [h₁, h₂, ite_eq_right_iff.mpr fun (h : ‖p.1‖ < 1) ↦ absurd hlt (not_lt.mpr h.le)]
  · have hθ_lt : ‖θ.1‖ < 1 := mem_ball_zero_iff.mp θ.2
    set t := 1 - ‖θ.1‖ ^ 2; have hpos : 0 < t := by nlinarith [norm_nonneg θ.1]
    have hdiv_eq : s * m / Real.sqrt t = s * m * t ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hpos.le, neg_div, mul_assoc]
    let ξ : SpaceVec d := (s * m / Real.sqrt t) • θ.1; let σ : sphere (0 : TimeVec n) 1 :=
      ⟨s • (w : TimeVec n), by simp [norm_smul, hs, norm_eq_of_mem_sphere]⟩
    have hE_sq : ‖ξ‖ ^ 2 + m ^ 2 = m ^ 2 / t := by
      have hξ_sq : ‖ξ‖ ^ 2 = m ^ 2 * ‖θ.1‖ ^ 2 / t := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, hs, one_mul, abs_of_pos hm,
          abs_of_pos (Real.sqrt_pos.mpr hpos), mul_pow, div_pow, Real.sq_sqrt hpos.le]; ring
      rw [hξ_sq]; field_simp [hpos.ne']; ring
    let q_arg : SpacetimeVec d n := (ξ, (s * m / Real.sqrt t) • (w : TimeVec n))
    have hshell : shellPoint m ξ σ = q_arg :=
      Prod.ext (by simp [shellPoint_def, q_arg]) (by simp only [shellPoint_def, σ, hE_sq,
        Real.sqrt_div (sq_nonneg m), Real.sqrt_sq hm.le, smul_smul, q_arg]; congr 1; ring)
    have hA_eq := hA ξ σ; rw [sphericalDensity_def, hshell, hE_sq] at hA_eq
    have ha_eq : a q_arg =
        2 * (((m ^ 2 / t : ℝ) : ℂ) ^ (r_n : ℂ)) * A (ξ, s • (w : TimeVec n)) := by
      have hmul : (((m ^ 2 / t : ℝ) : ℂ) ^ (r_n : ℂ)) *
          (((m ^ 2 / t : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) = 1 := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by positivity)),
          show (r_n : ℂ) + ((n : ℂ) / 2 - 1) = 0 by dsimp [r_n]; push_cast; ring,
          Complex.cpow_zero]
      linear_combination -2 * (((m ^ 2 / t : ℝ) : ℂ) ^ (r_n : ℂ)) * hA_eq - a q_arg * hmul
    have hpref_eq : (((m / (2 * Real.pi * Real.sqrt t) : ℝ) : ℂ) ^
        (((d : ℂ) + (n : ℂ) - 1) / 2)) = (((m / (2 * Real.pi)) ^ r₀ : ℝ) : ℂ) *
        ((t ^ α₂ : ℝ) : ℂ) := by
      rw [show (((d : ℂ) + (n : ℂ) - 1) / 2) = (r₀ : ℂ) by dsimp [r₀]; push_cast; ring,
        ← Complex.ofReal_cpow (by positivity), show m / (2 * Real.pi * Real.sqrt t) =
          (m / (2 * Real.pi)) * t ^ (-1 / 2 : ℝ) by rw [Real.sqrt_eq_rpow, div_eq_mul_inv,
          mul_inv, ← Real.rpow_neg hpos.le, neg_div]; ring, Real.mul_rpow (by positivity)
          (by positivity), ← Real.rpow_mul hpos.le, Complex.ofReal_mul,
        show (-1 / 2 : ℝ) * r₀ = α₂ by dsimp [α₂]; ring]
    have hpow_n_eq : (((m ^ 2 / t : ℝ) : ℂ) ^ (r_n : ℂ)) =
        (((m ^ 2) ^ r_n : ℝ) : ℂ) * ((t ^ (-r_n) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cpow (by positivity), div_eq_mul_inv, Real.mul_rpow (sq_nonneg m)
        (inv_nonneg.mpr hpos.le), Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le,
        Complex.ofReal_mul]
    have hpow_comb : ((t ^ α₂ : ℝ) : ℂ) * ((t ^ (-r_n) : ℝ) : ℂ) = ((t ^ α₁ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]; rfl
    dsimp only; dsimp only [q_arg] at ha_eq; rw [hU θ.1 w, ha_eq, hpref_eq, hpow_n_eq]
    dsimp only [h₁, h₂, k₁, k₂, ξ]; simp only [ite_eq_left_iff.mpr fun (h : ¬‖θ.1‖ < 1) ↦
      absurd hθ_lt h, paperFourierTransformSchwartz_apply]; dsimp only [t] at hdiv_eq hpow_comb ⊢
    rw [← hdiv_eq, ← hpow_comb]; simp only [Complex.ofReal_mul]; push_cast; ring

/-- If $a \in \mathcal{S}(\Sigma_m)$ and $f \in \mathcal{S}(\mathbb{R}^{d+n})$, then
$U_+(\theta, w)$ belongs to $\mathcal{S}(B^d \times S^{n-1})$ (`thm-exist`). -/
theorem isZeroInfiniteOrderOnBall_asymptoticCoeffPlus {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {a : SpacetimeVec d n → ℂ} (ha : IsSchwartzOnMassShell m a) :
    IsZeroInfiniteOrderOnBall d n (fun q ↦ asymptoticCoeffPlus m f a q.1 q.2) := by
  refine isZeroInfiniteOrderOnBall_asymptoticCoeff_aux hm f ha (-1) (by norm_num)
    (Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ))) (-1)
    (fun q ↦ asymptoticCoeffPlus m f a q.1 q.2) fun θ w ↦ ?_
  rw [asymptoticCoeffPlus_def]; simp [neg_div, neg_mul, one_mul, sub_eq_add_neg]

/-- If $a \in \mathcal{S}(\Sigma_m)$ and $f \in \mathcal{S}(\mathbb{R}^{d+n})$, then
$U_-(\theta, w)$ belongs to $\mathcal{S}(B^d \times S^{n-1})$ (`thm-exist`). -/
theorem isZeroInfiniteOrderOnBall_asymptoticCoeffMinus {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {a : SpacetimeVec d n → ℂ} (ha : IsSchwartzOnMassShell m a) :
    IsZeroInfiniteOrderOnBall d n (fun q ↦ asymptoticCoeffMinus m f a q.1 q.2) := by
  refine isZeroInfiniteOrderOnBall_asymptoticCoeff_aux hm f ha 1 (by norm_num)
    (Complex.exp (-Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ))) 1
    (fun q ↦ asymptoticCoeffMinus m f a q.1 q.2) fun θ w ↦ ?_
  rw [asymptoticCoeffMinus_def]; simp [one_mul]

end Papers.arxiv_2210_17413
