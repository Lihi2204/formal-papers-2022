module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Black, Ehsan Arabi, Dimitra
   Panagou, "Fixed-Time Parameter Adaptation for Safe Control Synthesis", arXiv:2204.10453 (v2),
   https://arxiv.org/abs/2204.10453. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10453.Adaptation

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Fixed-Time Parameter Adaptation Theorems, Supremum-Norm Envelopes, and Counterexamples

This module continues `Papers.arxiv_2204_10453.Adaptation` and formalizes under standard Lean
axioms the remainder of Section 3 of Black, Arabi, and Panagou, *Fixed-Time Parameter Adaptation
for Safe Control Synthesis* (`arXiv:2204.10453v2`):

- **Theorem 2 (Fixed-Time Parameter Adaptation)**: fixed-time parameter adaptation on `[0, T]` and
  `[0, ∞)`, nullspace-projection invariance, and counterexamples to $\Omega$-set membership without
  nullspace invariance (`fxt_adaptation_omegaSet_counterexample`) and to the
  $\lambda_{\max}(\Gamma)$ gain factor (`fxt_adaptation_lambdaMax_counterexample`).
- **Corollary 1 (Upper Bound on Parameter Error)**: monotonically decreasing supremum rowspace
  error envelope $\eta(t)$ (`cor1Eta`), its exact derivative Eq. (30) (`cor1EtaDot`,
  `hasDerivAt_cor1Eta`, `hasDerivWithinAt_cor1Eta`), the main envelope theorem
  (`supNorm_rowProj_paramError_le_cor1Eta`), and the swapped-$c_1/c_2$ counterexample
  (`cor1_swapped_constants_counterexample`).
- **Remark 4 (Section 3)**: tightened admissible parameter set $\Lambda(t)$ (`tightenedParamSet`),
  membership for all $t \ge 0$, and singleton collapse under full column rank
  (`tightenedParamSet_eq_singleton_of_nullSpace_eq_bot`).

See `Papers/arxiv_2204_10453/README.md` for detailed formalization notes.

## Source correspondence

- Source file: `root_colorless.tex` (`arXiv:2204.10453v2`), Section 3 (*Parameter Adaptation*):
  - Theorem 2 (Eqs. (12)–(16)): `fxt_parameter_adaptation`, `fxt_parameter_adaptation_global`,
    `nullProj_paramError_eq_init_of_mapsTo`, `fxt_adaptation_omegaSet_counterexample`,
    `fxt_adaptation_lambdaMax_counterexample`.
  - Corollary 1 (Eqs. (17)–(19), and Eq. (30) in Section 4): `cor1InitEnergy`, `cor1Xi`,
    `cor1Angle`, `cor1Eta`, `cor1EtaDot`, `cor1Eta_nonneg`, `antitone_cor1Eta`,
    `cor1Eta_eq_zero_of_ge_parsegovTimeBound`, `cor1EtaDot_nonpos`, `hasDerivAt_cor1Eta`,
    `hasDerivWithinAt_cor1Eta`, `supNorm_rowProj_paramError_le_cor1Eta_on_Icc`,
    `supNorm_rowProj_paramError_le_cor1Eta`, `cor1_swapped_constants_counterexample`.
  - Remark 4: `tightenedParamSet`, `mem_tightenedParamSet_of_cor1`,
    `tightenedParamSet_eq_singleton_of_nullSpace_eq_bot`.
-/

@[expose] public section

open Filter Function Matrix Metric Set Topology
open scoped ComplexOrder NNReal

namespace Papers.arxiv_2204_10453

/-! ## 1. Fixed-Time Parameter Adaptation Settling-Time Theorems and Counterexamples -/

section FixedTimeAdaptationTheorems

private lemma continuous_subspaceEnergy {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (R : Submodule ℝ (Euc p)) : Continuous (subspaceEnergy hΓ R) := by
  have h : subspaceEnergy hΓ R = fun w ↦ (1 / 2 : ℝ) * inner ℝ (R.orthogonalProjectionOnto w)
      ((subspacePosEquiv hΓ R).symm (R.orthogonalProjectionOnto w)) :=
    funext (subspaceEnergy_def hΓ R)
  rw [h]
  exact continuous_const.mul (R.orthogonalProjectionOnto.continuous.inner
    ((subspacePosEquiv hΓ R).symm.continuous.comp R.orthogonalProjectionOnto.continuous))

private lemma hasDerivAt_tan_max_tail {c₁ c₂ μ T a₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hμ : 1 < μ) (_ha₀_nn : 0 ≤ a₀)
    (ha₀_lt : a₀ < Real.pi / 2) (t : ℝ) (ht : T < t) :
    let r : ℝ := √(c₁ * c₂) / μ
    let φ : ℝ → ℝ := fun τ ↦ (√(c₂ / c₁) * Real.tan (max (a₀ - r * (τ - T)) 0)) ^ μ
    0 ≤ φ t ∧
      (0 < φ t → ∃ d, HasDerivWithinAt φ d (Ici t) t ∧
        d ≤ -c₁ * φ t ^ (1 + 1 / μ) - c₂ * φ t ^ (1 - 1 / μ)) := by
  intro r φ
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr (mul_pos hc₁ hc₂)) hμ_pos
  have harg_lt_pi : max (a₀ - r * (t - T)) 0 < Real.pi / 2 := by
    refine max_lt ?_ Real.pi_div_two_pos
    have hrt : 0 < r * (t - T) := mul_pos hr_pos (sub_pos.mpr ht)
    linarith
  have htan_nn : 0 ≤ Real.tan (max (a₀ - r * (t - T)) 0) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (le_max_right _ _) harg_lt_pi.le
  refine ⟨Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) htan_nn) μ, fun hφ_pos ↦ ?_⟩
  have hdiff_pos : 0 < a₀ - r * (t - T) := by
    by_contra hle; push Not at hle
    simp [φ, max_eq_right hle, Real.zero_rpow hμ_pos.ne'] at hφ_pos
  let θ : ℝ := a₀ - r * (t - T)
  have hθ_lt : θ < Real.pi / 2 := by
    have : 0 < r * (t - T) := mul_pos hr_pos (sub_pos.mpr ht)
    dsimp only [θ]; linarith
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_div_two_pos], hθ_lt⟩
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hdiff_pos hθ_lt
  have hq_pos : 0 < √(c₂ / c₁) * Real.tan θ :=
    mul_pos (Real.sqrt_pos.mpr (div_pos hc₂ hc₁)) htan_pos
  let ψ : ℝ → ℝ := fun τ ↦ (√(c₂ / c₁) * Real.tan (a₀ - r * (τ - T))) ^ μ
  have hlin : HasDerivAt (fun τ ↦ a₀ - r * (τ - T)) (-r) t := by
    convert (((hasDerivAt_id t).sub_const T).const_mul r).const_sub a₀ using 1
    · ext τ; simp
    · ring
  have htan_d : HasDerivAt (fun τ ↦ Real.tan (a₀ - r * (τ - T)))
      (1 / Real.cos θ ^ 2 * (-r)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_tan hcos_pos.ne') hlin
  have hbase_d : HasDerivAt (fun τ ↦ √(c₂ / c₁) * Real.tan (a₀ - r * (τ - T)))
      (√(c₂ / c₁) * (1 / Real.cos θ ^ 2 * (-r))) t := htan_d.const_mul _
  have hψ_d := (Real.hasDerivAt_rpow_const (p := μ) (Or.inl hq_pos.ne')).comp t hbase_d
  have hev : φ =ᶠ[𝓝 t] ψ := by
    have hopen : IsOpen {τ : ℝ | 0 < a₀ - r * (τ - T)} :=
      isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul
        (continuous_id.sub continuous_const)))
    filter_upwards [hopen.mem_nhds hdiff_pos] with τ hτ
    dsimp only [φ, ψ]; rw [max_eq_left (le_of_lt hτ)]
  refine ⟨_, (hψ_d.congr_of_eventuallyEq hev).hasDerivWithinAt, le_of_eq ?_⟩
  have hφt : φ t = (√(c₂ / c₁) * Real.tan θ) ^ μ := by
    dsimp only [φ, θ]; rw [max_eq_left hdiff_pos.le]
  have hsec : 1 / Real.cos θ ^ 2 = 1 + Real.tan θ ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hcos_pos.ne']
    linarith [Real.sin_sq_add_cos_sq θ]
  have hp1 : φ t ^ (1 + 1 / μ) = (√(c₂ / c₁) * Real.tan θ) ^ (μ - 1) *
      (√(c₂ / c₁) * Real.tan θ) ^ 2 := by
    rw [hφt, ← Real.rpow_mul hq_pos.le, ← Real.rpow_natCast (√(c₂ / c₁) * Real.tan θ) 2,
      ← Real.rpow_add hq_pos]; congr 1; field_simp [hμ_pos.ne']; ring
  have hp2 : φ t ^ (1 - 1 / μ) = (√(c₂ / c₁) * Real.tan θ) ^ (μ - 1) := by
    rw [hφt, ← Real.rpow_mul hq_pos.le]; congr 2; field_simp [hμ_pos.ne']
  have hr_sq : √(c₂ / c₁) ^ 2 = c₂ / c₁ := Real.sq_sqrt (div_nonneg hc₂.le hc₁.le)
  have hsqrt_prod : √(c₂ / c₁) * r = c₂ / μ := by
    have : √(c₂ / c₁) * √(c₁ * c₂) = c₂ := by
      rw [← Real.sqrt_mul (div_nonneg hc₂.le hc₁.le), show (c₂ / c₁) * (c₁ * c₂) = c₂ ^ 2 by
        field_simp [hc₁.ne'], Real.sqrt_sq hc₂.le]
    dsimp only [r]; rw [mul_div_assoc', this]
  have hterm2 : √(c₂ / c₁) * Real.tan θ ^ 2 * r =
      c₁ / μ * (√(c₂ / c₁) * Real.tan θ) ^ 2 := by
    calc √(c₂ / c₁) * Real.tan θ ^ 2 * r
        = (√(c₂ / c₁) * r) * Real.tan θ ^ 2 := by ring
      _ = (c₂ / μ) * Real.tan θ ^ 2 := by rw [hsqrt_prod]
      _ = c₁ / μ * ((c₂ / c₁) * Real.tan θ ^ 2) := by field_simp [hc₁.ne', hμ_pos.ne']
      _ = c₁ / μ * (√(c₂ / c₁) * Real.tan θ) ^ 2 := by rw [mul_pow, hr_sq]
  have htrig : √(c₂ / c₁) * (1 + Real.tan θ ^ 2) * r =
      c₁ / μ * (√(c₂ / c₁) * Real.tan θ) ^ 2 + c₂ / μ := by
    calc √(c₂ / c₁) * (1 + Real.tan θ ^ 2) * r
        = √(c₂ / c₁) * r + √(c₂ / c₁) * Real.tan θ ^ 2 * r := by ring
      _ = c₂ / μ + c₁ / μ * (√(c₂ / c₁) * Real.tan θ) ^ 2 := by rw [hsqrt_prod, hterm2]
      _ = c₁ / μ * (√(c₂ / c₁) * Real.tan θ) ^ 2 + c₂ / μ := by ring
  rw [hp1, hp2, hsec]
  calc μ * (√(c₂ / c₁) * Real.tan θ) ^ (μ - 1) * (√(c₂ / c₁) * ((1 + Real.tan θ ^ 2) * (-r)))
      = -μ * (√(c₂ / c₁) * Real.tan θ) ^ (μ - 1) *
          (√(c₂ / c₁) * (1 + Real.tan θ ^ 2) * r) := by ring
    _ = -μ * (√(c₂ / c₁) * Real.tan θ) ^ (μ - 1) *
          (c₁ / μ * (√(c₂ / c₁) * Real.tan θ) ^ 2 + c₂ / μ) := by rw [htrig]
    _ = -c₁ * ((√(c₂ / c₁) * Real.tan θ) ^ (μ - 1) * (√(c₂ / c₁) * Real.tan θ) ^ 2) -
          c₂ * (√(c₂ / c₁) * Real.tan θ) ^ (μ - 1) := by field_simp [hμ_pos.ne']; ring

private lemma symm_bipower_on_Icc {c₁ c₂ μ T : ℝ} {V : ℝ → ℝ}
    (hμ : 1 < μ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hT : 0 ≤ T)
    (hcont : ContinuousOn V (Icc 0 T)) (hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ V t)
    (hderiv : ∀ t ∈ Ico 0 T, 0 < V t →
      ∃ d, HasDerivWithinAt V d (Ici t) t ∧
        d ≤ -c₁ * V t ^ (1 + 1 / μ) - c₂ * V t ^ (1 - 1 / μ)) :
    AntitoneOn V (Icc 0 T) ∧
      (∀ Vbar, V 0 ≤ Vbar → ∀ t ∈ Icc 0 T,
        V t ≤ (√(c₂ / c₁) * Real.tan
          (max (Real.arctan (√(c₁ / c₂) * Vbar ^ (1 / μ)) - √(c₁ * c₂) / μ * t) 0)) ^ μ) ∧
      (parsegovTimeBound c₁ c₂ μ ≤ T → ∀ t ∈ Icc (parsegovTimeBound c₁ c₂ μ) T, V t = 0) := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  let a₀ : ℝ := Real.arctan (√(c₁ / c₂) * (V T) ^ (1 / μ))
  let r : ℝ := √(c₁ * c₂) / μ
  let φ : ℝ → ℝ := fun t ↦ (√(c₂ / c₁) * Real.tan (max (a₀ - r * (t - T)) 0)) ^ μ
  let Vext : ℝ → ℝ := fun t ↦ if t ≤ T then V t else φ t
  have ha₀_nn : 0 ≤ a₀ := Real.arctan_nonneg.mpr
    (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (hnonneg T ⟨hT, le_rfl⟩) _))
  have ha₀_lt : a₀ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hφT : φ T = V T := by
    dsimp only [φ, a₀]
    rw [sub_self, mul_zero, sub_zero, max_eq_left ha₀_nn, Real.tan_arctan]
    have hprod : √(c₂ / c₁) * √(c₁ / c₂) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hc₂.le hc₁.le), div_mul_div_cancel₀ hc₁.ne',
        div_self hc₂.ne', Real.sqrt_one]
    rw [← mul_assoc, hprod, one_mul, ← Real.rpow_mul (hnonneg T ⟨hT, le_rfl⟩),
      one_div_mul_cancel hμ_pos.ne', Real.rpow_one]
  have hφ_cont : ContinuousOn φ (Ici T) := by
    have harg_cont : ContinuousOn (fun t ↦ max (a₀ - r * (t - T)) 0) (Ici T) :=
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.sub
        continuousOn_const))).sup continuousOn_const
    have htan_cont : ContinuousOn (fun t ↦ Real.tan (max (a₀ - r * (t - T)) 0)) (Ici T) :=
      Real.continuousOn_tan.comp harg_cont fun t (ht : T ≤ t) ↦
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [le_max_right (a₀ - r * (t - T)) 0,
          Real.pi_div_two_pos], max_lt (by
            have : 0 ≤ r * (t - T) := mul_nonneg (by positivity) (sub_nonneg.mpr ht)
            linarith) Real.pi_div_two_pos⟩).ne'
    exact (continuousOn_const.mul htan_cont).rpow_const fun _ _ ↦ Or.inr hμ_pos.le
  have hVext_cont : ContinuousOn Vext (Ici 0) := by
    have hunion : Ici (0 : ℝ) = Icc 0 T ∪ Ici T := by
      ext t; simp only [mem_Ici, mem_union, mem_Icc]
      exact ⟨fun ht ↦ (le_total t T).imp (fun h ↦ ⟨ht, h⟩) id, fun h ↦ h.elim And.left hT.trans⟩
    rw [hunion]
    have h1 : ContinuousOn Vext (Icc 0 T) := hcont.congr fun t ht ↦ ite_eq_left ht.2
    have h2 : ContinuousOn Vext (Ici T) := hφ_cont.congr fun t (ht : T ≤ t) ↦ by
      rcases eq_or_lt_of_le ht with rfl | hlt
      · dsimp only [Vext]; rw [ite_eq_left le_rfl, hφT]
      · exact ite_eq_right (not_le.mpr hlt)
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici
  have hVext_nn : ∀ t, 0 ≤ t → 0 ≤ Vext t := fun t ht ↦ by
    dsimp only [Vext]; split_ifs with hle
    · exact hnonneg t ⟨ht, hle⟩
    · exact (hasDerivAt_tan_max_tail hc₁ hc₂ hμ ha₀_nn ha₀_lt t (not_le.mp hle)).1
  have hVext_deriv : ∀ t, 0 ≤ t → 0 < Vext t →
      ∃ d, HasDerivWithinAt Vext d (Ici t) t ∧
        d ≤ -c₁ * Vext t ^ (1 + 1 / μ) - c₂ * Vext t ^ (1 - 1 / μ) := fun t ht hpos ↦ by
    rcases lt_trichotomy t T with hlt | h_eq_T | hgt
    · have hVext_t : Vext t = V t := ite_eq_left hlt.le
      rw [hVext_t] at hpos ⊢
      obtain ⟨d, hd, hdle⟩ := hderiv t ⟨ht, hlt⟩ hpos
      have hev : Vext =ᶠ[𝓝[Ici t] t] V := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s (hs : s < T)
        exact ite_eq_left hs.le
      exact ⟨d, hd.congr_of_eventuallyEq hev hVext_t, hdle⟩
    · have hVext_T : Vext t = φ t := by
        dsimp only [Vext]; rw [h_eq_T, ite_eq_left le_rfl, hφT]
      rw [hVext_T, h_eq_T] at hpos ⊢
      have ha₀_pos : 0 < a₀ := by
        by_contra hle; push Not at hle
        have ha₀0 : a₀ = 0 := le_antisymm hle ha₀_nn
        simp [φ, ha₀0, Real.zero_rpow hμ_pos.ne'] at hpos
      have hcos_pos : 0 < Real.cos a₀ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_div_two_pos], ha₀_lt⟩
      have htan_pos : 0 < Real.tan a₀ := Real.tan_pos_of_pos_of_lt_pi_div_two ha₀_pos ha₀_lt
      have hq_pos : 0 < √(c₂ / c₁) * Real.tan a₀ :=
        mul_pos (Real.sqrt_pos.mpr (div_pos hc₂ hc₁)) htan_pos
      let ψ : ℝ → ℝ := fun τ ↦ (√(c₂ / c₁) * Real.tan (a₀ - r * (τ - T))) ^ μ
      have hlin : HasDerivAt (fun τ ↦ a₀ - r * (τ - T)) (-r) T := by
        convert (((hasDerivAt_id T).sub_const T).const_mul r).const_sub a₀ using 1
        · ext τ; simp
        · ring
      have htan_d : HasDerivAt (fun τ ↦ Real.tan (a₀ - r * (τ - T)))
          (1 / Real.cos a₀ ^ 2 * (-r)) T := by
        have hcos' : Real.cos (a₀ - r * (T - T)) ≠ 0 := by simpa using hcos_pos.ne'
        have hd := HasDerivAt.comp T (Real.hasDerivAt_tan hcos') hlin
        refine hd.congr_deriv ?_
        simp
      have hbase_d : HasDerivAt (fun τ ↦ √(c₂ / c₁) * Real.tan (a₀ - r * (τ - T)))
          (√(c₂ / c₁) * (1 / Real.cos a₀ ^ 2 * (-r))) T := htan_d.const_mul _
      have hψ_d : HasDerivWithinAt (fun τ ↦ (√(c₂ / c₁) * Real.tan (a₀ - r * (τ - T))) ^ μ)
          (μ * (√(c₂ / c₁) * Real.tan a₀) ^ (μ - 1) *
            (√(c₂ / c₁) * (1 / Real.cos a₀ ^ 2 * (-r)))) (Ici T) T := by
        have hq' : √(c₂ / c₁) * Real.tan (a₀ - r * (T - T)) ≠ 0 := by simpa using hq_pos.ne'
        have hd := HasDerivAt.comp T (Real.hasDerivAt_rpow_const (p := μ) (Or.inl hq')) hbase_d
        exact (hd.congr_deriv (by simp)).hasDerivWithinAt
      have hev_φ : φ =ᶠ[𝓝[Ici T] T] ψ := by
        have hopen : IsOpen {τ : ℝ | 0 < a₀ - r * (τ - T)} :=
          isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul
            (continuous_id.sub continuous_const)))
        have hmem : {τ : ℝ | 0 < a₀ - r * (τ - T)} ∈ 𝓝 T :=
          hopen.mem_nhds (by simpa using ha₀_pos)
        filter_upwards [nhdsWithin_le_nhds hmem] with τ hτ
        dsimp only [φ, ψ]; rw [max_eq_left (le_of_lt hτ)]
      have hev_Vext : Vext =ᶠ[𝓝[Ici T] T] φ := by
        filter_upwards [self_mem_nhdsWithin] with τ (hτ : T ≤ τ)
        rcases eq_or_lt_of_le hτ with rfl | hlt
        · dsimp only [Vext]; rw [ite_eq_left le_rfl, hφT]
        · exact ite_eq_right (not_le.mpr hlt)
      refine ⟨_, (hψ_d.congr_of_eventuallyEq (hev_Vext.trans hev_φ) (by
        rw [← h_eq_T, hVext_T, h_eq_T]; dsimp only [φ, ψ]
        rw [sub_self, mul_zero, sub_zero, max_eq_left ha₀_nn])), le_of_eq ?_⟩
      have hφT_val : φ T = (√(c₂ / c₁) * Real.tan a₀) ^ μ := by
        dsimp only [φ]; rw [sub_self, mul_zero, sub_zero, max_eq_left ha₀_nn]
      have hsec : 1 / Real.cos a₀ ^ 2 = 1 + Real.tan a₀ ^ 2 := by
        rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hcos_pos.ne']
        linarith [Real.sin_sq_add_cos_sq a₀]
      have hp1 : φ T ^ (1 + 1 / μ) = (√(c₂ / c₁) * Real.tan a₀) ^ (μ - 1) *
          (√(c₂ / c₁) * Real.tan a₀) ^ 2 := by
        rw [hφT_val, ← Real.rpow_mul hq_pos.le, ← Real.rpow_natCast (√(c₂ / c₁) * Real.tan a₀) 2,
          ← Real.rpow_add hq_pos]; congr 1; field_simp [hμ_pos.ne']; ring
      have hp2 : φ T ^ (1 - 1 / μ) = (√(c₂ / c₁) * Real.tan a₀) ^ (μ - 1) := by
        rw [hφT_val, ← Real.rpow_mul hq_pos.le]; congr 2; field_simp [hμ_pos.ne']
      have hr_sq : √(c₂ / c₁) ^ 2 = c₂ / c₁ := Real.sq_sqrt (div_nonneg hc₂.le hc₁.le)
      have hsqrt_prod : √(c₂ / c₁) * r = c₂ / μ := by
        have : √(c₂ / c₁) * √(c₁ * c₂) = c₂ := by
          rw [← Real.sqrt_mul (div_nonneg hc₂.le hc₁.le), show (c₂ / c₁) * (c₁ * c₂) = c₂ ^ 2 by
            field_simp [hc₁.ne'], Real.sqrt_sq hc₂.le]
        dsimp only [r]; rw [mul_div_assoc', this]
      have htrig : √(c₂ / c₁) * (1 + Real.tan a₀ ^ 2) * r =
          c₁ / μ * (√(c₂ / c₁) * Real.tan a₀) ^ 2 + c₂ / μ := by
        calc √(c₂ / c₁) * (1 + Real.tan a₀ ^ 2) * r
            = √(c₂ / c₁) * r + (√(c₂ / c₁) * r) * Real.tan a₀ ^ 2 := by ring
          _ = c₂ / μ + (c₂ / μ) * Real.tan a₀ ^ 2 := by rw [hsqrt_prod]
          _ = c₁ / μ * ((c₂ / c₁) * Real.tan a₀ ^ 2) + c₂ / μ := by
              field_simp [hc₁.ne', hμ_pos.ne']; ring
          _ = c₁ / μ * (√(c₂ / c₁) * Real.tan a₀) ^ 2 + c₂ / μ := by rw [mul_pow, hr_sq]
      rw [hp1, hp2, hsec]
      calc μ * (√(c₂ / c₁) * Real.tan a₀) ^ (μ - 1) *
            (√(c₂ / c₁) * ((1 + Real.tan a₀ ^ 2) * (-r)))
          = -μ * (√(c₂ / c₁) * Real.tan a₀) ^ (μ - 1) *
              (√(c₂ / c₁) * (1 + Real.tan a₀ ^ 2) * r) := by ring
        _ = -μ * (√(c₂ / c₁) * Real.tan a₀) ^ (μ - 1) *
              (c₁ / μ * (√(c₂ / c₁) * Real.tan a₀) ^ 2 + c₂ / μ) := by rw [htrig]
        _ = -c₁ * ((√(c₂ / c₁) * Real.tan a₀) ^ (μ - 1) * (√(c₂ / c₁) * Real.tan a₀) ^ 2) -
              c₂ * (√(c₂ / c₁) * Real.tan a₀) ^ (μ - 1) := by field_simp [hμ_pos.ne']; ring
    · have hVext_t : Vext t = φ t := ite_eq_right (not_le.mpr hgt)
      rw [hVext_t] at hpos ⊢
      obtain ⟨d, hd, hdle⟩ := (hasDerivAt_tan_max_tail hc₁ hc₂ hμ ha₀_nn ha₀_lt t hgt).2 hpos
      have hev : Vext =ᶠ[𝓝[Ici t] t] φ := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with τ (hτ : T < τ)
        exact ite_eq_right (not_le.mpr hτ)
      exact ⟨d, hd.congr_of_eventuallyEq hev hVext_t, hdle⟩
  obtain ⟨hanti, htan, hzero⟩ :=
    le_tan_and_eq_zero_of_symm_bipower_hasDerivWithinAt hμ hc₁ hc₂ hVext_cont hVext_nn hVext_deriv
  refine ⟨fun t₁ ht₁ t₂ ht₂ hle ↦ ?_, fun Vbar hVbar t ht ↦ ?_, fun hleT t ht ↦ ?_⟩
  · simpa only [Vext, ite_eq_left ht₁.2, ite_eq_left ht₂.2] using hanti ht₁.1 ht₂.1 hle
  · have hV0_ext : Vext 0 ≤ Vbar := by simpa only [Vext, ite_eq_left hT] using hVbar
    simpa only [Vext, ite_eq_left ht.2] using htan Vbar hV0_ext t ht.1
  · simpa only [Vext, ite_eq_left ht.2] using hzero t ht.1

private lemma fxt_subspace_lyapunov_ineq {n q p : ℕ} [NeZero p]
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Euc n}
    {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v : ℝ → Euc q}
    {θStar : Euc p} {θHat : ℝ → Euc p} {a b μ s t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hs : 0 < s)
    (hreg : (M t).toEuclideanLin (paramError θStar (θHat t)) = v t)
    (hnullM : nullSpace (M t) = nullSpace (Δ (x t)))
    (hnullΔ : nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hsing : rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      s ≤ minNonzeroSingularValue (M t))
    (hderiv : HasDerivWithinAt θHat (fxtUpdateLaw Γ a b μ (M t) (v t)) (Ici t) t)
    (hV_pos : 0 < subspaceEnergy hΓ (rowSpace (Δ (x 0)))
      (rowProj (Δ (x 0)) (paramError θStar (θHat t)))) :
    let kV := fxtKV hΓ s
    let c₁ := fxtC1 a μ kV
    let c₂ := fxtC2 b μ kV
    let R := rowSpace (Δ (x 0))
    let w : ℝ → Euc p := fun τ ↦ rowProj (Δ (x 0)) (paramError θStar (θHat τ))
    let V : ℝ → ℝ := fun τ ↦ subspaceEnergy hΓ R (w τ)
    ∃ d, HasDerivWithinAt V d (Ici t) t ∧
      d ≤ -c₁ * V t ^ (1 + 1 / μ) - c₂ * V t ^ (1 - 1 / μ) := by
  intro kV c₁ c₂ R w V
  have hkV_pos : 0 < kV := fxtKV_pos hΓ hs
  have hV_nn : 0 ≤ V t := subspaceEnergy_nonneg hΓ R (w t)
  have hw_ne : w t ≠ 0 := fun h0 ↦ by simp [w, h0] at hV_pos
  have hnull_eq : nullSpace (M t) = nullSpace (Δ (x 0)) := hnullM.trans hnullΔ
  have hR_eq : rowSpace (M t) = R := rowSpace_eq_of_nullSpace_eq hnull_eq
  have hw_mem : w t ∈ R := rowProj_mem (Δ (x 0)) (paramError θStar (θHat t))
  have hMw_eq : (M t).toEuclideanLin (w t) = v t := by
    rw [← hreg]; dsimp only [w]
    rw [← rowProj_eq_of_nullSpace_eq hnull_eq, toEuclideanLin_rowProj]
  have hct : (M t)ᴴ = (M t)ᵀ := by ext i j; simp
  have hadj : (M t)ᵀ.toEuclideanLin = LinearMap.adjoint (M t).toEuclideanLin := by
    rw [← hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  let sc : ℝ := a * ‖v t‖ ^ (2 / μ) + b / ‖v t‖ ^ (2 / μ)
  let z : Euc p := sc • (M t)ᵀ.toEuclideanLin (v t)
  have hz_mem : z ∈ R := by
    refine R.smul_mem sc ?_
    rw [← hR_eq, rowSpace_eq_range_transpose]
    exact LinearMap.mem_range_self _ _
  have hdw : HasDerivWithinAt w (-Submodule.starProjection R (Γ.toEuclideanLin z)) (Ici t) t := by
    have hdθ : HasDerivWithinAt (fun τ ↦ paramError θStar (θHat τ)) (-Γ.toEuclideanLin z)
        (Ici t) t := by
      have h := hasDerivWithinAt_paramError θStar hderiv
      refine h.congr_deriv ?_
      rw [fxtUpdateLaw_def, map_smul]
    refine ((rowProj (Δ (x 0))).hasFDerivAt.comp_hasDerivWithinAt t hdθ).congr_deriv ?_
    change R.starProjection (-Γ.toEuclideanLin z) = -R.starProjection (Γ.toEuclideanLin z)
    exact map_neg _ _
  have hdV := hasDerivWithinAt_subspaceEnergy_neg_proj hΓ R hw_mem hz_mem hdw
  refine ⟨-inner ℝ (w t) z, hdV, ?_⟩
  have h2_div : 2 / μ < 2 := by
    calc 2 / μ < 2 / 2 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hμ
      _ = 1 := by norm_num
      _ < 2 := by norm_num
  have hinner_eq : inner ℝ (w t) z = a * ‖v t‖ ^ (2 + 2 / μ) + b * ‖v t‖ ^ (2 - 2 / μ) := by
    have hvw : inner ℝ (w t) ((M t)ᵀ.toEuclideanLin (v t)) = ‖v t‖ ^ 2 := by
      rw [hadj, LinearMap.adjoint_inner_right, hMw_eq, real_inner_self_eq_norm_sq]
    dsimp only [z, sc]
    rw [inner_smul_right, hvw, add_mul]
    rcases eq_or_ne (v t) 0 with hv0 | hv_ne
    · have h2p : 2 + 2 / μ ≠ 0 := by positivity
      have h2m : 2 - 2 / μ ≠ 0 := (sub_pos.mpr h2_div).ne'
      simp [hv0, Real.zero_rpow h2p, Real.zero_rpow h2m]
    · have hv_pos : 0 < ‖v t‖ := norm_pos_iff.mpr hv_ne
      have hp1 : ‖v t‖ ^ (2 / μ) * ‖v t‖ ^ 2 = ‖v t‖ ^ (2 + 2 / μ) := by
        rw [← Real.rpow_natCast ‖v t‖ 2, ← Real.rpow_add hv_pos]; congr 1; ring
      have hp2 : ‖v t‖ ^ 2 / ‖v t‖ ^ (2 / μ) = ‖v t‖ ^ (2 - 2 / μ) := by
        rw [← Real.rpow_natCast ‖v t‖ 2, ← Real.rpow_sub hv_pos]; congr 1
      rw [mul_assoc, hp1, div_mul_eq_mul_div, ← mul_div_assoc', hp2]
  have hV_le : V t ≤ ‖w t‖ ^ 2 / (2 * lambdaMin hΓ.isHermitian) :=
    subspaceEnergy_le_norm_sq_div_two_lambdaMin hΓ R hw_mem
  have hw_rowM : w t ∈ rowSpace (M t) := hR_eq.symm ▸ hw_mem
  have hM_low : s * ‖w t‖ ≤ ‖v t‖ := by
    rw [← hMw_eq]
    exact (mul_le_mul_of_nonneg_right (hsing hw_ne) (norm_nonneg _)).trans
      (minNonzeroSingularValue_mul_norm_le hw_rowM)
  have hlmin : 0 < lambdaMin hΓ.isHermitian := lambdaMin_pos_of_posDef hΓ
  have hkV_sq_V : kV ^ 2 * V t ≤ ‖v t‖ ^ 2 := by
    have h1 : 2 * lambdaMin hΓ.isHermitian * V t ≤ ‖w t‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hV_le (by positivity : 0 ≤ 2 * lambdaMin hΓ.isHermitian)
      rwa [div_mul_cancel₀ _ (by positivity), mul_comm] at hm
    have h2 : (s * ‖w t‖) ^ 2 ≤ ‖v t‖ ^ 2 := pow_le_pow_left₀ (by positivity) hM_low 2
    have hkV_sq : kV ^ 2 = s ^ 2 * (2 * lambdaMin hΓ.isHermitian) := by
      dsimp only [kV]; rw [fxtKV_def, mul_pow, Real.sq_sqrt (by positivity)]
    rw [hkV_sq, mul_assoc]
    calc s ^ 2 * (2 * lambdaMin hΓ.isHermitian * V t) ≤ s ^ 2 * ‖w t‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
      _ = (s * ‖w t‖) ^ 2 := (mul_pow s ‖w t‖ 2).symm
      _ ≤ ‖v t‖ ^ 2 := h2
  have hkV_V_half : kV * √(V t) ≤ ‖v t‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt hV_nn]
    exact hkV_sq_V
  have hterm1 : c₁ * V t ^ (1 + 1 / μ) ≤ a * ‖v t‖ ^ (2 + 2 / μ) := by
    have hsqrt_le := Real.rpow_le_rpow (by positivity) hkV_V_half (by positivity : 0 ≤ 2 + 2 / μ)
    rw [Real.mul_rpow hkV_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hV_nn] at hsqrt_le
    have hexp : (1 / 2 : ℝ) * (2 + 2 / μ) = 1 + 1 / μ := by ring
    rw [hexp] at hsqrt_le
    calc c₁ * V t ^ (1 + 1 / μ) = a * (kV ^ (2 + 2 / μ) * V t ^ (1 + 1 / μ)) := by
          dsimp only [c₁]; rw [fxtC1_def]; ring
      _ ≤ a * ‖v t‖ ^ (2 + 2 / μ) := mul_le_mul_of_nonneg_left hsqrt_le ha.le
  have hterm2 : c₂ * V t ^ (1 - 1 / μ) ≤ b * ‖v t‖ ^ (2 - 2 / μ) := by
    have h2m_nn : 0 ≤ 2 - 2 / μ := (sub_pos.mpr h2_div).le
    have hsqrt_le := Real.rpow_le_rpow (by positivity) hkV_V_half h2m_nn
    rw [Real.mul_rpow hkV_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hV_nn] at hsqrt_le
    have hexp : (1 / 2 : ℝ) * (2 - 2 / μ) = 1 - 1 / μ := by ring
    rw [hexp] at hsqrt_le
    calc c₂ * V t ^ (1 - 1 / μ) = b * (kV ^ (2 - 2 / μ) * V t ^ (1 - 1 / μ)) := by
          dsimp only [c₂]; rw [fxtC2_def]; ring
      _ ≤ b * ‖v t‖ ^ (2 - 2 / μ) := mul_le_mul_of_nonneg_left hsqrt_le hb.le
  rw [hinner_eq]
  linarith

/-- **Theorem 2 (Fixed-time parameter adaptation on `[0, T]`)**: under the bi-power adaptation law
Eq. (14) with $a, b > 0$ and $\mu > 2$, if $M(t)\tilde{\theta}(t) = v(t)$,
$\mathcal{N}(M(t)) = \mathcal{N}(\Delta(x(t))) = \mathcal{N}(\Delta(x(0)))$ on $[0, T]$, and
$\underline{\sigma}(M(t)) \ge s > 0$ whenever
$P_{\mathrm{row}(\Delta(x(0)))}(\tilde{\theta}(t)) \ne 0$, then there exists $T_c \in [0, T]$
(where $T = \mathrm{fxtTimeBound}\;a\;b\;\mu\;(\mathrm{fxtKV}\;h_\Gamma\;s)$ is independent of
$\hat{\theta}(0)$) such that for all $t \in [T_c, T]$,
$P_{\mathrm{row}(\Delta(x(t)))}(\tilde{\theta}(t)) = 0$,
$\tilde{\theta}(t) \in \mathcal{N}(\Delta(x(t)))$,
$\hat{\theta}(t) \in \theta^* + \mathcal{N}(\Delta(x(t)))$, and
$\Delta(x(t))\hat{\theta}(t) = \Delta(x(t))\theta^*$. -/
theorem fxt_parameter_adaptation {n q p : ℕ} [NeZero p]
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Euc n}
    {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v : ℝ → Euc q}
    {θStar : Euc p} {θHat : ℝ → Euc p} {a b μ s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hs : 0 < s)
    (hreg : ∀ t ∈ Icc 0 (fxtTimeBound a b μ (fxtKV hΓ s)),
      (M t).toEuclideanLin (paramError θStar (θHat t)) = v t)
    (hnullM : ∀ t ∈ Icc 0 (fxtTimeBound a b μ (fxtKV hΓ s)),
      nullSpace (M t) = nullSpace (Δ (x t)))
    (hnullΔ : ∀ t ∈ Icc 0 (fxtTimeBound a b μ (fxtKV hΓ s)),
      nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hsing : ∀ t ∈ Icc 0 (fxtTimeBound a b μ (fxtKV hΓ s)),
      rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      s ≤ minNonzeroSingularValue (M t))
    (hcont : ContinuousOn θHat (Icc 0 (fxtTimeBound a b μ (fxtKV hΓ s))))
    (hderiv : ∀ t ∈ Ico 0 (fxtTimeBound a b μ (fxtKV hΓ s)),
      HasDerivWithinAt θHat (fxtUpdateLaw Γ a b μ (M t) (v t)) (Ici t) t) :
    ∃ Tc ∈ Icc 0 (fxtTimeBound a b μ (fxtKV hΓ s)),
      ∀ t ∈ Icc Tc (fxtTimeBound a b μ (fxtKV hΓ s)),
        rowProj (Δ (x t)) (paramError θStar (θHat t)) = 0 ∧
        paramError θStar (θHat t) ∈ nullSpace (Δ (x t)) ∧
        θHat t ∈ paramCoset Δ (x t) θStar ∧
        (Δ (x t)).toEuclideanLin (θHat t) = (Δ (x t)).toEuclideanLin θStar := by
  let kV := fxtKV hΓ s
  let c₁ := fxtC1 a μ kV
  let c₂ := fxtC2 b μ kV
  let T := fxtTimeBound a b μ kV
  have hkV_pos : 0 < kV := fxtKV_pos hΓ hs
  have hc₁_pos : 0 < c₁ := fxtC1_pos ha hkV_pos
  have hc₂_pos : 0 < c₂ := fxtC2_pos hb hkV_pos
  have hμ1 : 1 < μ := by linarith
  have hT_pos : 0 < T := fxtTimeBound_pos ha hb (by linarith) hkV_pos
  have hT_eq : parsegovTimeBound c₁ c₂ μ = T := parsegovTimeBound_fxtC1_fxtC2 ha hb hkV_pos
  let R : Submodule ℝ (Euc p) := rowSpace (Δ (x 0))
  let θTilde : ℝ → Euc p := fun t ↦ paramError θStar (θHat t)
  let w : ℝ → Euc p := fun t ↦ rowProj (Δ (x 0)) (θTilde t)
  let V : ℝ → ℝ := fun t ↦ subspaceEnergy hΓ R (w t)
  have hw_cont : ContinuousOn w (Icc 0 T) := by
    have hθ_cont : ContinuousOn θTilde (Icc 0 T) := by
      have hrew : θTilde = fun t ↦ θStar - θHat t := funext fun t ↦ paramError_def θStar (θHat t)
      rw [hrew]; exact continuousOn_const.sub hcont
    exact (rowProj (Δ (x 0))).continuous.comp_continuousOn hθ_cont
  have hV_cont : ContinuousOn V (Icc 0 T) :=
    (continuous_subspaceEnergy hΓ R).comp_continuousOn hw_cont
  have hV_nn : ∀ t ∈ Icc 0 T, 0 ≤ V t := fun t _ ↦ subspaceEnergy_nonneg hΓ R (w t)
  have hV_deriv : ∀ t ∈ Ico 0 T, 0 < V t →
      ∃ d, HasDerivWithinAt V d (Ici t) t ∧
        d ≤ -c₁ * V t ^ (1 + 1 / μ) - c₂ * V t ^ (1 - 1 / μ) := fun t ht hV_pos ↦
    fxt_subspace_lyapunov_ineq hΓ ha hb hμ hs (hreg t (Ico_subset_Icc_self ht))
      (hnullM t (Ico_subset_Icc_self ht)) (hnullΔ t (Ico_subset_Icc_self ht))
      (hsing t (Ico_subset_Icc_self ht)) (hderiv t ht) hV_pos
  have hcomp := symm_bipower_on_Icc hμ1 hc₁_pos hc₂_pos hT_pos.le hV_cont hV_nn hV_deriv
  have hVT0 : ∀ t ∈ Icc T T, V t = 0 := by simpa only [hT_eq] using hcomp.2.2 hT_eq.le
  refine ⟨T, ⟨hT_pos.le, le_rfl⟩, fun t ht ↦ ?_⟩
  have ht_eq : t = T := le_antisymm ht.2 ht.1
  subst ht_eq
  have ht_Icc : T ∈ Icc 0 T := ⟨hT_pos.le, le_rfl⟩
  have hw0 : w T = 0 := (subspaceEnergy_eq_zero_iff_of_mem hΓ R (rowProj_mem (Δ (x 0)) _)).mp
    (hVT0 T ⟨le_rfl, le_rfl⟩)
  have hnull_eq : nullSpace (Δ (x T)) = nullSpace (Δ (x 0)) := hnullΔ T ht_Icc
  have hrow_t : rowProj (Δ (x T)) (θTilde T) = 0 := by rwa [rowProj_eq_of_nullSpace_eq hnull_eq]
  have herr_null : θTilde T ∈ nullSpace (Δ (x T)) := rowProj_eq_zero_iff_mem_nullSpace.mp hrow_t
  have hcoset : θHat T ∈ paramCoset Δ (x T) θStar := by
    rw [mem_paramCoset_iff, show θHat T - θStar = -θTilde T by simp [θTilde, paramError_def]]
    exact (nullSpace (Δ (x T))).neg_mem herr_null
  exact ⟨hrow_t, herr_null, hcoset, mem_paramCoset_iff_eq_disturbance.mp hcoset⟩

/-- **Theorem 2 (Global version on `[0, ∞)`)**: when the hypotheses hold for all $t \ge 0$, the
conclusions hold for all $t \ge T$ (with `Tc ≤ T` independent of $\hat{\theta}(0)$), and if
either $\mathcal{N}(\Delta(x(0))) = \bot$ with $\theta^* \in \Theta$ or
$\hat{\theta}(t) \in \Theta$, then $\hat{\theta}(t) \in \Omega(x(t), \theta^*)$ for all
$t \ge T$. -/
theorem fxt_parameter_adaptation_global {n q p : ℕ} [NeZero p]
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Euc n}
    {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v : ℝ → Euc q}
    {θStar : Euc p} {θHat : ℝ → Euc p} {a b μ s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hs : 0 < s)
    (hreg : ∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t)
    (hnullM : ∀ t ≥ 0, nullSpace (M t) = nullSpace (Δ (x t)))
    (hnullΔ : ∀ t ≥ 0, nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hsing : ∀ t ≥ 0, rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      s ≤ minNonzeroSingularValue (M t))
    (hcont : ContinuousOn θHat (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt θHat (fxtUpdateLaw Γ a b μ (M t) (v t)) (Ici t) t) :
    ∃ Tc ∈ Icc 0 (fxtTimeBound a b μ (fxtKV hΓ s)), ∀ t ≥ Tc,
      rowProj (Δ (x t)) (paramError θStar (θHat t)) = 0 ∧
      paramError θStar (θHat t) ∈ nullSpace (Δ (x t)) ∧
      θHat t ∈ paramCoset Δ (x t) θStar ∧
      (Δ (x t)).toEuclideanLin (θHat t) = (Δ (x t)).toEuclideanLin θStar ∧
      (∀ Θ : Set (Euc p), (nullSpace (Δ (x 0)) = ⊥ ∧ θStar ∈ Θ) ∨ θHat t ∈ Θ →
        θHat t ∈ omegaSet Δ Θ (x t) θStar) := by
  let kV := fxtKV hΓ s; let c₁ := fxtC1 a μ kV; let c₂ := fxtC2 b μ kV
  let T := fxtTimeBound a b μ kV
  have hkV_pos : 0 < kV := fxtKV_pos hΓ hs
  have hc₁_pos : 0 < c₁ := fxtC1_pos ha hkV_pos
  have hc₂_pos : 0 < c₂ := fxtC2_pos hb hkV_pos
  have hT_pos : 0 < T := fxtTimeBound_pos ha hb (by linarith) hkV_pos
  have hT_eq : parsegovTimeBound c₁ c₂ μ = T := parsegovTimeBound_fxtC1_fxtC2 ha hb hkV_pos
  let R : Submodule ℝ (Euc p) := rowSpace (Δ (x 0))
  let θTilde : ℝ → Euc p := fun t ↦ paramError θStar (θHat t)
  let w : ℝ → Euc p := fun t ↦ rowProj (Δ (x 0)) (θTilde t)
  let V : ℝ → ℝ := fun t ↦ subspaceEnergy hΓ R (w t)
  have hw_cont : ContinuousOn w (Ici 0) := by
    have hθ : ContinuousOn θTilde (Ici 0) := by
      have hrew : θTilde = fun t ↦ θStar - θHat t := funext fun t ↦ paramError_def θStar (θHat t)
      rw [hrew]; exact continuousOn_const.sub hcont
    exact (rowProj (Δ (x 0))).continuous.comp_continuousOn hθ
  have hcomp := le_tan_and_eq_zero_of_symm_bipower_hasDerivWithinAt (by linarith) hc₁_pos hc₂_pos
    ((continuous_subspaceEnergy hΓ R).comp_continuousOn hw_cont)
    (fun t _ ↦ subspaceEnergy_nonneg hΓ R (w t)) fun t ht hV_pos ↦
      fxt_subspace_lyapunov_ineq hΓ ha hb hμ hs (hreg t ht) (hnullM t ht) (hnullΔ t ht)
        (hsing t ht) (hderiv t ht) hV_pos
  refine ⟨T, ⟨hT_pos.le, le_rfl⟩, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := hT_pos.le.trans ht
  have hw0 : w t = 0 := (subspaceEnergy_eq_zero_iff_of_mem hΓ R (rowProj_mem (Δ (x 0)) _)).mp
    (hcomp.2.2 t (hT_eq.symm ▸ ht))
  have hnull_eq : nullSpace (Δ (x t)) = nullSpace (Δ (x 0)) := hnullΔ t ht0
  have hrow_t : rowProj (Δ (x t)) (θTilde t) = 0 := by rwa [rowProj_eq_of_nullSpace_eq hnull_eq]
  have herr_null : θTilde t ∈ nullSpace (Δ (x t)) := rowProj_eq_zero_iff_mem_nullSpace.mp hrow_t
  have hcoset : θHat t ∈ paramCoset Δ (x t) θStar := by
    rw [mem_paramCoset_iff, show θHat t - θStar = -θTilde t by simp [θTilde, paramError_def]]
    exact (nullSpace (Δ (x t))).neg_mem herr_null
  refine ⟨hrow_t, herr_null, hcoset, mem_paramCoset_iff_eq_disturbance.mp hcoset, fun Θ hΘ ↦ ?_⟩
  rcases hΘ with ⟨hbot, hstar⟩ | hmem
  · refine mem_omegaSet_of_mem_paramCoset_of_mem hcoset ?_
    have herr0 : θTilde t = 0 := by
      rw [hnull_eq, hbot] at herr_null; exact (Submodule.mem_bot ℝ).mp herr_null
    have heq : θHat t = θStar := by
      dsimp only [θTilde] at herr0; rw [paramError_def] at herr0
      exact (sub_eq_zero.mp herr0).symm
    rwa [heq]
  · exact mem_omegaSet_of_mem_paramCoset_of_mem hcoset hmem

/-- When $\Gamma$ preserves $\mathrm{row}(\Delta(x(0)))$, the nullspace projection of
$\tilde{\theta}(t)$ remains constant along the adaptation trajectory. -/
theorem nullProj_paramError_eq_init_of_mapsTo {n q p : ℕ}
    {Γ : Matrix (Fin p) (Fin p) ℝ}
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Euc n}
    {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v : ℝ → Euc q}
    {θStar : Euc p} {θHat : ℝ → Euc p} {a b μ : ℝ}
    (hmaps : ∀ u ∈ rowSpace (Δ (x 0)), Γ.toEuclideanLin u ∈ rowSpace (Δ (x 0)))
    (hnullM : ∀ t ≥ 0, nullSpace (M t) = nullSpace (Δ (x t)))
    (hnullΔ : ∀ t ≥ 0, nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hcont : ContinuousOn θHat (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt θHat (fxtUpdateLaw Γ a b μ (M t) (v t)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    nullProj (Δ (x 0)) (paramError θStar (θHat t)) =
      nullProj (Δ (x 0)) (paramError θStar (θHat 0)) := by
  let ψ : ℝ → Euc p := fun τ ↦ nullProj (Δ (x 0)) (paramError θStar (θHat τ))
  have hψ_cont : ContinuousOn ψ (Ici 0) := by
    have hθ : ContinuousOn (fun τ ↦ paramError θStar (θHat τ)) (Ici 0) := by
      have hrew : (fun τ ↦ paramError θStar (θHat τ)) = fun τ ↦ θStar - θHat τ :=
        funext fun τ ↦ paramError_def θStar (θHat τ)
      rw [hrew]; exact continuousOn_const.sub hcont
    exact (nullProj (Δ (x 0))).continuous.comp_continuousOn hθ
  refine eq_const_of_hasDerivWithinAt_zero hψ_cont (fun τ hτ ↦ ?_) ht
  have hd_err := hasDerivWithinAt_paramError θStar (hderiv τ hτ)
  have hd_proj := (nullProj (Δ (x 0))).hasFDerivAt.comp_hasDerivWithinAt τ hd_err
  refine hd_proj.congr_deriv ?_
  have hrow : fxtUpdateLaw Γ a b μ (M τ) (v τ) ∈ rowSpace (Δ (x 0)) := by
    rw [fxtUpdateLaw_def]
    refine (rowSpace (Δ (x 0))).smul_mem _ (hmaps _ ?_)
    rw [← rowSpace_eq_of_nullSpace_eq ((hnullM τ hτ).trans (hnullΔ τ hτ)),
      rowSpace_eq_range_transpose]
    exact LinearMap.mem_range_self _ _
  have hnull0 : nullProj (Δ (x 0)) (fxtUpdateLaw Γ a b μ (M τ) (v τ)) = 0 := by
    change (nullSpace (Δ (x 0))).starProjection _ = 0
    rw [Submodule.starProjection_apply_eq_zero_iff]
    exact (Submodule.mem_orthogonal (nullSpace (Δ (x 0))) _).mp hrow
  change (nullProj (Δ (x 0))) (-fxtUpdateLaw Γ a b μ (M τ) (v τ)) = 0
  rw [map_neg, hnull0, neg_zero]

/-- **Counterexample to Theorem 2 ($\Omega$-membership)**:
even when $M(t) = \Delta(x(t)) = [1\ 0]$ is constant, $\Theta$ is the closed $\ell_1$-diamond
$\{|\theta_1| + |\theta_2| \le 1\}$, $\theta^* = (0, 0) \in \Theta$, and
$\hat{\theta}(0) = (0, 2) \notin \Theta$, the adaptation law Eq. (14) with
$\Gamma = I_2$ leaves $\hat{\theta}(t) = (0, 2)$ constant, so
$\hat{\theta}(t) \in \theta^* + \mathcal{N}(\Delta(x(t)))$ holds for all $t \ge 0$ while
$\hat{\theta}(t) \notin \Omega(x(t), \theta^*)$ for every $t \ge 0$. -/
theorem fxt_adaptation_omegaSet_counterexample :
    ∃ (Γ : Matrix (Fin 2) (Fin 2) ℝ) (Δ : Euc 1 → Matrix (Fin 1) (Fin 2) ℝ)
      (x : ℝ → Euc 1) (M : ℝ → Matrix (Fin 1) (Fin 2) ℝ) (v : ℝ → Euc 1)
      (Θ : Set (Euc 2)) (θStar : Euc 2) (θHat : ℝ → Euc 2),
      Γ.PosDef ∧
      (∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t) ∧
      (∀ t ≥ 0, nullSpace (M t) = nullSpace (Δ (x t))) ∧
      (∀ t ≥ 0, nullSpace (Δ (x t)) = nullSpace (Δ (x 0))) ∧
      (∀ t ≥ 0, 1 ≤ minNonzeroSingularValue (M t)) ∧
      (∀ t ≥ 0, HasDerivAt θHat (fxtUpdateLaw Γ 1 1 4 (M t) (v t)) t) ∧
      θStar ∈ Θ ∧ Convex ℝ Θ ∧ IsCompact Θ ∧
      (∀ t ≥ 0, θHat t ∈ paramCoset Δ (x t) θStar ∧ θHat t ∉ omegaSet Δ Θ (x t) θStar) := by
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Δ₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let Δ : Euc 1 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Δ₀
  let x : ℝ → Euc 1 := fun _ ↦ 0
  let M : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Δ₀
  let θStar : Euc 2 := 0
  let θHat : ℝ → Euc 2 := fun _ ↦ !₂[0, 2]
  let v : ℝ → Euc 1 := fun _ ↦ 0
  let Θ : Set (Euc 2) := {θ : Euc 2 | |θ.ofLp 0| + |θ.ofLp 1| ≤ 1}
  have hΓ : Γ.PosDef := Matrix.PosDef.one
  have hM_mul : ∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t := fun _ _ ↦ by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [M, Δ₀, paramError_def, θStar, θHat, v, Matrix.toLpLin_apply]
  have hΔ₀_one : 1 ≤ minNonzeroSingularValue Δ₀ := by
    have hne : Δ₀ ≠ 0 := fun h0 ↦ by
      have h00 := congrFun (congrFun h0 0) 0
      simp [Δ₀] at h00
    rw [minNonzeroSingularValue_def, ite_eq_right hne]
    set A := Δ₀.toEuclideanLin
    have hr_le : Module.finrank ℝ (LinearMap.range A) ≤ 1 := by
      simpa using (Submodule.finrank_le (LinearMap.range A))
    have hlin : A ≠ 0 :=
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 1) (n := Fin 2)).map_ne_zero_iff.mpr hne
    have hr_pos : 0 < Module.finrank ℝ (LinearMap.range A) := Nat.pos_of_ne_zero <| by
      rwa [ne_eq, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    have hr1 : Module.finrank ℝ (LinearMap.range A) = 1 := by omega
    rw [hr1, Nat.sub_self]
    have h0 := A.norm_apply_le_singularValues_mul_norm (n := 0) (x := (!₂[1, 0] : Euc 2)) (by
      rw [OrthonormalBasis.mem_spanIndices_iff]; intro i hi
      exact absurd (Nat.zero_le (i : ℕ)) hi)
    have hnx : ‖(!₂[1, 0] : Euc 2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp
    have hAx : ‖A (!₂[1, 0] : Euc 2)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [A, Δ₀, Matrix.toLpLin_apply]
    rwa [hnx, hAx, mul_one] at h0
  have hΘ_compact : IsCompact Θ := by
    have hclosed : IsClosed Θ := isClosed_le
      (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.abs).add
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.abs)) continuous_const
    have hbdd : Bornology.IsBounded Θ := by
      refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨2, fun θ hθ ↦ ?_⟩
      rw [mem_closedBall_zero_iff]
      have h0 : |θ.ofLp 0| ≤ 1 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hθ
      have h1 : |θ.ofLp 1| ≤ 1 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hθ
      have hnorm_le : ‖θ‖ ≤ ‖θ.ofLp 0‖ + ‖θ.ofLp 1‖ := by
        have hsq : ‖θ‖ ^ 2 ≤ (‖θ.ofLp 0‖ + ‖θ.ofLp 1‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          nlinarith [norm_nonneg (θ.ofLp 0), norm_nonneg (θ.ofLp 1)]
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
      refine hnorm_le.trans ?_
      change |θ.ofLp 0| + |θ.ofLp 1| ≤ 2
      linarith
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hΘ_convex : Convex ℝ Θ := fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦ by
    change |(a • θ₁ + b • θ₂).ofLp 0| + |(a • θ₁ + b • θ₂).ofLp 1| ≤ 1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * θ₁.ofLp 0 + b * θ₂.ofLp 0| + |a * θ₁.ofLp 1 + b * θ₂.ofLp 1|
        ≤ (|a * θ₁.ofLp 0| + |b * θ₂.ofLp 0|) + (|a * θ₁.ofLp 1| + |b * θ₂.ofLp 1|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ = a * (|θ₁.ofLp 0| + |θ₁.ofLp 1|) + b * (|θ₂.ofLp 0| + |θ₂.ofLp 1|) := by
          simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
          (mul_le_mul_of_nonneg_left h₂ hb)
      _ = 1 := by linarith
  refine ⟨Γ, Δ, x, M, v, Θ, θStar, θHat, hΓ, hM_mul, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ hΔ₀_one, fun t _ ↦ ?_, ?_, hΘ_convex, hΘ_compact, fun t _ ↦ ⟨?_, ?_⟩⟩
  · have hv0 : fxtUpdateLaw Γ 1 1 4 (M t) (v t) = 0 := fxtUpdateLaw_zero_right _ _ _ _ _
    rw [hv0]
    exact hasDerivAt_const t (!₂[0, 2] : Euc 2)
  · simp [Θ, θStar]
  · rw [mem_paramCoset_iff, mem_nullSpace_iff]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [Δ, Δ₀, θHat, θStar, Matrix.toLpLin_apply]
  · intro hω
    have hmem : (!₂[0, 2] : Euc 2) ∈ Θ := (mem_omegaSet_iff.mp hω).1
    have hle : |(!₂[0, 2] : Euc 2).ofLp 0| + |(!₂[0, 2] : Euc 2).ofLp 1| ≤ 1 := hmem
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_zero,
      zero_add] at hle
    norm_num at hle

/-- **Counterexample to Eq. (13) using $\lambda_{\max}(\Gamma)$**: for
$p = q = 2$, $\Gamma = \mathrm{diag}(1, 100)$, $M(t) = I_2$, $a = b = 1$, $\mu = 4$, and
$\hat{\theta}(0) = (1000, 0)$, the first coordinate solves $\dot{\tilde{\theta}}_1 =
-(\tilde{\theta}_1^{3/2} + \tilde{\theta}_1^{1/2})$ whose exact settling time is
$\int_0^{1000} \frac{\mathrm{d}u}{u^{3/2} + u^{1/2}} = 2\arctan(\sqrt{1000}) > \pi - 0.1 > 3$,
which strictly exceeds the $\lambda_{\max}(\Gamma)$-formula
$\frac{\mu\pi}{2 \cdot 1^2 \cdot (2\lambda_{\max}(\Gamma)) \cdot \sqrt{ab}} = \frac{\pi}{100} <
0.04$, so $\tilde{\theta}(1) \ne 0$ even at $t = 1 > T_{\lambda_{\max}}$. -/
theorem fxt_adaptation_lambdaMax_counterexample :
    ∃ (Γ : Matrix (Fin 2) (Fin 2) ℝ) (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (θStar : Euc 2) (θHat : ℝ → Euc 2),
      ∃ hΓ : Γ.PosDef,
      (∀ t ≥ 0, nullSpace (M t) = ⊥ ∧ 1 ≤ minNonzeroSingularValue (M t)) ∧
      ContinuousOn θHat (Icc 0 1) ∧
      (∀ t ∈ Ico 0 (1 : ℝ),
        HasDerivWithinAt θHat
          (fxtUpdateLaw Γ 1 1 4 (M t) ((M t).toEuclideanLin (paramError θStar (θHat t))))
          (Ici t) t) ∧
      (let kVmax : ℝ := 1 * √(2 * lambdaMax hΓ.isHermitian)
       fxtTimeBound 1 1 4 kVmax < 1 ∧
         (M 1).toEuclideanLin (paramError θStar (θHat 1)) ≠ 0) := by
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 100]
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let θStar : Euc 2 := 0
  let s₀ : ℝ := Real.arctan (√(1000 : ℝ))
  let θHat : ℝ → Euc 2 := fun t ↦ !₂[-(Real.tan (s₀ - t / 2)) ^ 2, 0]
  have hΓ : Γ.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hs₀_gt_half : 1 / 2 < s₀ := by
    have h1 : 1 < √(1000 : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hpi4 : Real.pi / 4 < s₀ := by
      rw [← Real.arctan_one]
      by_contra hle; push Not at hle
      have htan := Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.arctan_nonneg.mpr (Real.sqrt_nonneg (1000 : ℝ)), Real.pi_div_two_pos],
          Real.arctan_lt_pi_div_two (√(1000 : ℝ))⟩
        ⟨by linarith [Real.arctan_nonneg.mpr zero_le_one, Real.pi_div_two_pos],
          Real.arctan_lt_pi_div_two 1⟩ hle
      rw [Real.tan_arctan, Real.tan_arctan] at htan
      linarith
    linarith [Real.pi_gt_three]
  have hs₀_lt : s₀ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have harg_mem : ∀ t ∈ Icc (0 : ℝ) 1, s₀ - t / 2 ∈ Ioo 0 (Real.pi / 2) := fun t ht ↦
    ⟨by linarith [ht.2, hs₀_gt_half], by linarith [ht.1, hs₀_lt]⟩
  have hcos_ne : ∀ t ∈ Icc (0 : ℝ) 1, Real.cos (s₀ - t / 2) ≠ 0 := fun t ht ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(harg_mem t ht).1, Real.pi_div_two_pos],
      (harg_mem t ht).2⟩).ne'
  have htan_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Real.tan (s₀ - t / 2) := fun t ht ↦
    Real.tan_pos_of_pos_of_lt_pi_div_two (harg_mem t ht).1 (harg_mem t ht).2
  have hcont : ContinuousOn θHat (Icc 0 1) := by
    have htan_cont : ContinuousOn (fun t ↦ -(Real.tan (s₀ - t / 2)) ^ 2) (Icc 0 1) :=
      ((Real.continuousOn_tan.comp (continuousOn_const.sub (continuousOn_id.div_const 2))
        (fun t ht ↦ hcos_ne t ht)).pow 2).neg
    have hrew : θHat = fun t ↦ (-(Real.tan (s₀ - t / 2)) ^ 2) • (!₂[1, 0] : Euc 2) := by
      ext t i; fin_cases i <;> simp [θHat]
    rw [hrew]
    exact htan_cont.smul continuousOn_const
  have hderiv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt θHat
        (fxtUpdateLaw Γ 1 1 4 (M t) ((M t).toEuclideanLin (paramError θStar (θHat t))))
        (Ici t) t := fun t ht ↦ by
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have htan_p : 0 < Real.tan (s₀ - t / 2) := htan_pos t ht_Icc
    have hlin : HasDerivAt (fun τ ↦ s₀ - τ / 2) (-(1 / 2 : ℝ)) t :=
      (((hasDerivAt_id t).div_const (2 : ℝ)).const_sub s₀).congr_deriv (by ring)
    have htan_d : HasDerivAt (fun τ ↦ Real.tan (s₀ - τ / 2))
        (1 / Real.cos (s₀ - t / 2) ^ 2 * (-(1 / 2))) t :=
      HasDerivAt.comp t (Real.hasDerivAt_tan (hcos_ne t ht_Icc)) hlin
    have hsq_d : HasDerivAt (fun τ ↦ -(Real.tan (s₀ - τ / 2)) ^ 2)
        (-(2 * Real.tan (s₀ - t / 2) * (1 / Real.cos (s₀ - t / 2) ^ 2 * (-(1 / 2))))) t :=
      (htan_d.pow 2).neg.congr_deriv (by ring)
    have hcoord_d : -(2 * Real.tan (s₀ - t / 2) * (1 / Real.cos (s₀ - t / 2) ^ 2 * (-(1 / 2)))) =
        Real.tan (s₀ - t / 2) ^ 3 + Real.tan (s₀ - t / 2) := by
      have hsec : 1 / Real.cos (s₀ - t / 2) ^ 2 = 1 + Real.tan (s₀ - t / 2) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 (hcos_ne t ht_Icc)),
          Real.cos_sq_add_sin_sq]
      rw [hsec]; ring
    have hvec_d : HasDerivWithinAt θHat
        ((Real.tan (s₀ - t / 2) ^ 3 + Real.tan (s₀ - t / 2)) • (!₂[1, 0] : Euc 2)) (Ici t) t := by
      have hrew : θHat = fun τ ↦ (-(Real.tan (s₀ - τ / 2)) ^ 2) • (!₂[1, 0] : Euc 2) := by
        ext τ i; fin_cases i <;> simp [θHat]
      rw [hrew, ← hcoord_d]
      exact (hsq_d.smul_const (!₂[1, 0] : Euc 2)).hasDerivWithinAt
    refine hvec_d.congr_deriv ?_
    have hv_norm : ‖(M t).toEuclideanLin (paramError θStar (θHat t))‖ =
        Real.tan (s₀ - t / 2) ^ 2 := by
      have hv_eq : (M t).toEuclideanLin (paramError θStar (θHat t)) =
          (Real.tan (s₀ - t / 2) ^ 2) • (!₂[1, 0] : Euc 2) := by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
          simp [M, paramError_def, θStar, θHat]
      rw [hv_eq, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      have hunit : ‖(!₂[1, 0] : Euc 2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp
      rw [hunit, mul_one]
    have hrpow : (Real.tan (s₀ - t / 2) ^ 2) ^ (2 / (4 : ℝ)) = Real.tan (s₀ - t / 2) := by
      rw [show (2 / (4 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq htan_p.le]
    have hlaw : fxtUpdateLaw Γ 1 1 4 (M t) ((M t).toEuclideanLin (paramError θStar (θHat t))) =
        (Real.tan (s₀ - t / 2) ^ 3 + Real.tan (s₀ - t / 2)) • (!₂[1, 0] : Euc 2) := by
      rw [fxtUpdateLaw_def, hv_norm, hrpow]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i
      · simp only [M, Γ, Matrix.transpose_one, Matrix.toLpLin_apply, Matrix.one_mulVec,
          paramError_def, θStar, θHat, zero_sub, WithLp.ofLp_neg, Matrix.mulVec_diagonal,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero,
          Pi.neg_apply, neg_neg, one_mul]
        field_simp [htan_p.ne']
      · simp [M, Γ, paramError_def, θStar, θHat, Matrix.mulVec_diagonal]
    exact hlaw.symm
  have hlmax_ge : 100 ≤ lambdaMax hΓ.isHermitian := by
    let e₁ : Euc 2 := !₂[0, 1]
    have he₁_norm : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₁]
    have hq := inner_le_lambdaMax_mul_norm_sq hΓ.isHermitian e₁
    have hval : inner ℝ e₁ (Γ.toEuclideanLin e₁) = 100 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [e₁, Γ, dotProduct, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [hval, he₁_norm, one_pow, mul_one] at hq
    exact hq
  refine ⟨Γ, M, θStar, θHat, hΓ, fun _ _ ↦ ⟨?_, ?_⟩, hcont, hderiv, ?_⟩
  · rw [Submodule.eq_bot_iff]; intro w hw
    simpa [M] using mem_nullSpace_iff.mp hw
  · rw [minNonzeroSingularValue_def]
    have h1ne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := one_ne_zero
    rw [ite_eq_right h1ne]
    set A := (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
    have hA_id : A = LinearMap.id := by ext v i; simp [A]
    have hr2 : Module.finrank ℝ (LinearMap.range A) = 2 := by
      rw [hA_id, LinearMap.range_id]; simp
    rw [hr2]
    have hnorm : ‖A.rightSingularBasis ⟨1, by simp⟩‖ = 1 :=
      A.rightSingularBasis.norm_eq_one ⟨1, by simp⟩
    have hA_apply : ‖A (A.rightSingularBasis ⟨1, by simp⟩)‖ = 1 := by
      have hsub : A (A.rightSingularBasis ⟨1, by simp⟩) = A.rightSingularBasis ⟨1, by simp⟩ := by
        rw [hA_id, LinearMap.id_apply]
      rw [hsub, hnorm]
    simpa [A.norm_apply_rightSingularBasis ⟨1, by simp⟩] using hA_apply.ge
  · refine ⟨?_, fun h0 ↦ ?_⟩
    · rw [fxtTimeBound_def]
      have hsq1 : √((1 : ℝ) * 1) = 1 := by norm_num
      rw [hsq1, mul_one]
      have hk_sq : 200 ≤ (√(2 * lambdaMax hΓ.isHermitian)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; linarith
      have hdenom : 400 ≤ 2 * (1 * √(2 * lambdaMax hΓ.isHermitian)) ^ 2 := by
        rw [one_mul]; linarith
      have hnum : 4 * Real.pi < 400 := by linarith [Real.pi_lt_four]
      rw [div_lt_one (by positivity)]; linarith
    · have hc0 := congrArg (fun u : Euc 2 ↦ u.ofLp 0) h0
      simp only [M, Matrix.toLpLin_apply, Matrix.one_mulVec, paramError_def, θStar, θHat, zero_sub,
        WithLp.ofLp_neg, WithLp.ofLp_zero, Pi.zero_apply] at hc0
      have hp := htan_pos 1 ⟨zero_le_one, le_rfl⟩
      have hc0' : -(-(Real.tan (s₀ - 1 / 2) ^ 2)) = 0 := hc0
      nlinarith

end FixedTimeAdaptationTheorems

/-! ## 2. Corollary 1: Supremum-Norm Rowspace Error Envelope and Counterexample -/

section CorollaryOneErrorEnvelope

/-- Upper energy bound $V_{\eta,0} = \frac{1}{2}\,\eta_0^\top \Gamma^{-1} \eta_0$ where
$\eta_0 = \vartheta\,\mathbf{1}_p$. -/
noncomputable def cor1InitEnergy {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (ϑ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ (ϑ • onesVec p) (Γ⁻¹.toEuclideanLin (ϑ • onesVec p))

/-- Definitional equality for `cor1InitEnergy`. -/
theorem cor1InitEnergy_def {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (ϑ : ℝ) :
    cor1InitEnergy Γ ϑ =
      (1 / 2 : ℝ) * inner ℝ (ϑ • onesVec p) (Γ⁻¹.toEuclideanLin (ϑ • onesVec p)) := rfl

theorem cor1InitEnergy_nonneg {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) (ϑ : ℝ) :
    0 ≤ cor1InitEnergy Γ ϑ := by
  rw [cor1InitEnergy_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.toLpLin_apply, dotProduct_comm]
  refine mul_nonneg (by positivity) ?_
  simpa using hΓ.inv.posSemidef.dotProduct_mulVec_nonneg (ϑ • onesVec p).ofLp

/-- Initial angle $\Xi = \arctan\left(\sqrt{\frac{c_1}{c_2}}\,V_{\eta,0}^{1/\mu}\right)$. -/
noncomputable def cor1Xi (c₁ c₂ μ Veta0 : ℝ) : ℝ :=
  Real.arctan (√(c₁ / c₂) * Veta0 ^ (1 / μ))

/-- Definitional equality for `cor1Xi`. -/
theorem cor1Xi_def (c₁ c₂ μ Veta0 : ℝ) :
    cor1Xi c₁ c₂ μ Veta0 = Real.arctan (√(c₁ / c₂) * Veta0 ^ (1 / μ)) := rfl

theorem cor1Xi_nonneg {c₁ c₂ μ Veta0 : ℝ} (hVeta0 : 0 ≤ Veta0) : 0 ≤ cor1Xi c₁ c₂ μ Veta0 :=
  Real.arctan_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hVeta0 _))

theorem cor1Xi_lt_pi_div_two (c₁ c₂ μ Veta0 : ℝ) : cor1Xi c₁ c₂ μ Veta0 < Real.pi / 2 :=
  Real.arctan_lt_pi_div_two _

/-- Envelope phase angle $A(t) = \max\left\{\Xi - \frac{\sqrt{c_1 c_2}}{\mu}\,t,\ 0\right\}$. -/
noncomputable def cor1Angle (c₁ c₂ μ Veta0 t : ℝ) : ℝ :=
  max (cor1Xi c₁ c₂ μ Veta0 - √(c₁ * c₂) / μ * t) 0

/-- Definitional equality for `cor1Angle`. -/
theorem cor1Angle_def (c₁ c₂ μ Veta0 t : ℝ) :
    cor1Angle c₁ c₂ μ Veta0 t = max (cor1Xi c₁ c₂ μ Veta0 - √(c₁ * c₂) / μ * t) 0 := rfl

theorem cor1Angle_nonneg (c₁ c₂ μ Veta0 t : ℝ) : 0 ≤ cor1Angle c₁ c₂ μ Veta0 t := le_max_right _ _

theorem cor1Angle_lt_pi_div_two {c₁ c₂ μ Veta0 t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    cor1Angle c₁ c₂ μ Veta0 t < Real.pi / 2 := by
  rw [cor1Angle_def]
  refine max_lt ?_ Real.pi_div_two_pos
  have h1 : 0 ≤ √(c₁ * c₂) / μ * t := mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hμ.le) ht
  linarith [cor1Xi_lt_pi_div_two c₁ c₂ μ Veta0]

/-- Repaired monotonically decreasing supremum-norm rowspace parameter-error envelope
$\eta(t) = \sqrt{2\,\lambda_{\max}(\Gamma)\left(\sqrt{\frac{c_2}{c_1}}\,\tan(A(t))\right)^\mu}$
(using the corrected $c_1/c_2$ ratio inside $\Xi$ and $\tan$). -/
noncomputable def cor1Eta {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ}
    (_hΓ : Γ.PosDef) (c₁ c₂ μ Veta0 t : ℝ) : ℝ :=
  √(2 * lambdaMax _hΓ.isHermitian * (√(c₂ / c₁) * Real.tan (cor1Angle c₁ c₂ μ Veta0 t)) ^ μ)

/-- Definitional equality for `cor1Eta`. -/
theorem cor1Eta_def {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (c₁ c₂ μ Veta0 t : ℝ) :
    cor1Eta hΓ c₁ c₂ μ Veta0 t =
      √(2 * lambdaMax hΓ.isHermitian *
        (√(c₂ / c₁) * Real.tan (cor1Angle c₁ c₂ μ Veta0 t)) ^ μ) := rfl

/-- Exact time derivative (Eq. (30)) of `cor1Eta` away from the corner
$t_0 = \frac{\mu\,\Xi}{\sqrt{c_1 c_2}}$. -/
noncomputable def cor1EtaDot {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (c₁ c₂ μ Veta0 t : ℝ) : ℝ :=
  if cor1Angle c₁ c₂ μ Veta0 t = 0 then 0
  else -(√(c₁ * c₂) * lambdaMax hΓ.isHermitian *
      (√(c₂ / c₁) * Real.tan (cor1Angle c₁ c₂ μ Veta0 t)) ^ (μ - 1) *
      √(c₂ / c₁) * (1 / Real.cos (cor1Angle c₁ c₂ μ Veta0 t) ^ 2)) /
    cor1Eta hΓ c₁ c₂ μ Veta0 t

/-- Definitional equality for `cor1EtaDot`. -/
theorem cor1EtaDot_def {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (c₁ c₂ μ Veta0 t : ℝ) :
    cor1EtaDot hΓ c₁ c₂ μ Veta0 t =
      if cor1Angle c₁ c₂ μ Veta0 t = 0 then 0
      else -(√(c₁ * c₂) * lambdaMax hΓ.isHermitian *
          (√(c₂ / c₁) * Real.tan (cor1Angle c₁ c₂ μ Veta0 t)) ^ (μ - 1) *
          √(c₂ / c₁) * (1 / Real.cos (cor1Angle c₁ c₂ μ Veta0 t) ^ 2)) /
        cor1Eta hΓ c₁ c₂ μ Veta0 t := rfl

theorem cor1Eta_nonneg {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (c₁ c₂ μ Veta0 t : ℝ) : 0 ≤ cor1Eta hΓ c₁ c₂ μ Veta0 t := Real.sqrt_nonneg _

/-- Monotonicity of the Corollary 1 error envelope $\eta(t)$ on $[0, \infty)$. -/
theorem antitone_cor1Eta {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {c₁ c₂ μ Veta0 : ℝ} (_hc₁ : 0 < c₁) (_hc₂ : 0 < c₂) (hμ : 0 < μ) :
    AntitoneOn (cor1Eta hΓ c₁ c₂ μ Veta0) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [cor1Eta_def, cor1Eta_def]
  have hlmax : 0 < lambdaMax hΓ.isHermitian :=
    (lambdaMin_pos_of_posDef hΓ).trans_le (lambdaMin_le_lambdaMax hΓ.isHermitian)
  have hA_anti : cor1Angle c₁ c₂ μ Veta0 t₂ ≤ cor1Angle c₁ c₂ μ Veta0 t₁ := by
    rw [cor1Angle_def, cor1Angle_def]
    refine max_le (le_max_of_le_left ?_) (le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_left hle (div_nonneg (Real.sqrt_nonneg (c₁ * c₂)) hμ.le)]
  have hA2_nn : 0 ≤ cor1Angle c₁ c₂ μ Veta0 t₂ := cor1Angle_nonneg _ _ _ _ _
  have hA1_lt : cor1Angle c₁ c₂ μ Veta0 t₁ < Real.pi / 2 := cor1Angle_lt_pi_div_two hμ ht₁
  have hA2_lt : cor1Angle c₁ c₂ μ Veta0 t₂ < Real.pi / 2 := cor1Angle_lt_pi_div_two hμ ht₂
  have htan_le : Real.tan (cor1Angle c₁ c₂ μ Veta0 t₂) ≤ Real.tan (cor1Angle c₁ c₂ μ Veta0 t₁) :=
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_div_two_pos], hA2_lt⟩
      ⟨by linarith [Real.pi_div_two_pos], hA1_lt⟩ hA_anti
  have htan2_nn : 0 ≤ Real.tan (cor1Angle c₁ c₂ μ Veta0 t₂) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two hA2_nn hA2_lt.le
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow (mul_nonneg (Real.sqrt_nonneg _) htan2_nn)
    (mul_le_mul_of_nonneg_left htan_le (Real.sqrt_nonneg _)) hμ.le

/-- The Corollary 1 envelope $\eta(t)$ vanishes identically for $t \ge T$. -/
theorem cor1Eta_eq_zero_of_ge_parsegovTimeBound {p : ℕ} [NeZero p]
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {c₁ c₂ μ Veta0 t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hμ : 0 < μ)
    (ht : parsegovTimeBound c₁ c₂ μ ≤ t) :
    cor1Eta hΓ c₁ c₂ μ Veta0 t = 0 := by
  have hA0 : cor1Angle c₁ c₂ μ Veta0 t = 0 := by
    rw [cor1Angle_def, max_eq_right]
    have hxi : cor1Xi c₁ c₂ μ Veta0 < Real.pi / 2 := cor1Xi_lt_pi_div_two c₁ c₂ μ Veta0
    have hsq : 0 < √(c₁ * c₂) := Real.sqrt_pos.mpr (mul_pos hc₁ hc₂)
    have hT : √(c₁ * c₂) / μ * parsegovTimeBound c₁ c₂ μ = Real.pi / 2 := by
      rw [parsegovTimeBound_def]; field_simp [hμ.ne', hsq.ne']
    linarith [mul_le_mul_of_nonneg_left ht (div_nonneg hsq.le hμ.le)]
  rw [cor1Eta_def, hA0, Real.tan_zero, mul_zero, Real.zero_rpow hμ.ne', mul_zero, Real.sqrt_zero]

/-- Nonpositivity $\dot{\eta}(t) \le 0$ of the Corollary 1 envelope derivative on $[0, \infty)$. -/
theorem cor1EtaDot_nonpos {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {c₁ c₂ μ Veta0 t : ℝ} (_hc₁ : 0 < c₁) (_hc₂ : 0 < c₂) (hμ : 0 < μ) (ht : 0 ≤ t) :
    cor1EtaDot hΓ c₁ c₂ μ Veta0 t ≤ 0 := by
  rw [cor1EtaDot_def]
  split_ifs with h0
  · exact le_rfl
  · have hlmax : 0 ≤ lambdaMax hΓ.isHermitian :=
      ((lambdaMin_pos_of_posDef hΓ).trans_le (lambdaMin_le_lambdaMax hΓ.isHermitian)).le
    have hA_nn : 0 ≤ cor1Angle c₁ c₂ μ Veta0 t := cor1Angle_nonneg _ _ _ _ _
    have hA_lt : cor1Angle c₁ c₂ μ Veta0 t < Real.pi / 2 := cor1Angle_lt_pi_div_two hμ ht
    have htan_nn : 0 ≤ Real.tan (cor1Angle c₁ c₂ μ Veta0 t) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two hA_nn hA_lt.le
    have hnum : 0 ≤ √(c₁ * c₂) * lambdaMax hΓ.isHermitian *
        (√(c₂ / c₁) * Real.tan (cor1Angle c₁ c₂ μ Veta0 t)) ^ (μ - 1) *
        √(c₂ / c₁) * (1 / Real.cos (cor1Angle c₁ c₂ μ Veta0 t) ^ 2) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hlmax)
        (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) htan_nn) _)) (Real.sqrt_nonneg _))
        (by positivity)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (cor1Eta_nonneg hΓ _ _ _ _ _)

/-- `cor1Eta` is differentiable on `(0, ∞)` away from the corner $t_0 = \mu\,\Xi / \sqrt{c_1 c_2}$,
with derivative `cor1EtaDot`. -/
theorem hasDerivAt_cor1Eta {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {c₁ c₂ μ Veta0 t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hμ : 0 < μ) (ht : 0 ≤ t)
    (hne : t ≠ μ * cor1Xi c₁ c₂ μ Veta0 / √(c₁ * c₂)) :
    HasDerivAt (fun τ ↦ cor1Eta hΓ c₁ c₂ μ Veta0 τ) (cor1EtaDot hΓ c₁ c₂ μ Veta0 t) t := by
  have hlmax : 0 < lambdaMax hΓ.isHermitian :=
    (lambdaMin_pos_of_posDef hΓ).trans_le (lambdaMin_le_lambdaMax hΓ.isHermitian)
  have hsq_pos : 0 < √(c₁ * c₂) := Real.sqrt_pos.mpr (mul_pos hc₁ hc₂)
  set r : ℝ := √(c₁ * c₂) / μ
  have hr_pos : 0 < r := div_pos hsq_pos hμ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff_pos : 0 < cor1Xi c₁ c₂ μ Veta0 - r * t := by
      have : r * t < cor1Xi c₁ c₂ μ Veta0 := by
        rw [mul_comm, ← lt_div_iff₀ hr_pos]
        exact hlt.trans_eq (by dsimp only [r]; field_simp [hμ.ne', hsq_pos.ne'])
      linarith
    have hA_eq : cor1Angle c₁ c₂ μ Veta0 t = cor1Xi c₁ c₂ μ Veta0 - r * t := by
      rw [cor1Angle_def, max_eq_left hdiff_pos.le]
    have hA_pos : 0 < cor1Xi c₁ c₂ μ Veta0 - r * t := hdiff_pos
    have hA_lt : cor1Xi c₁ c₂ μ Veta0 - r * t < Real.pi / 2 := by
      rw [← hA_eq]; exact cor1Angle_lt_pi_div_two hμ ht
    have hcos_pos : 0 < Real.cos (cor1Xi c₁ c₂ μ Veta0 - r * t) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_div_two_pos], hA_lt⟩
    have htan_pos : 0 < Real.tan (cor1Xi c₁ c₂ μ Veta0 - r * t) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hA_pos hA_lt
    have hq_pos : 0 < √(c₂ / c₁) * Real.tan (cor1Xi c₁ c₂ μ Veta0 - r * t) :=
      mul_pos (Real.sqrt_pos.mpr (div_pos hc₂ hc₁)) htan_pos
    have hrad_pos : 0 < 2 * lambdaMax hΓ.isHermitian *
        (√(c₂ / c₁) * Real.tan (cor1Xi c₁ c₂ μ Veta0 - r * t)) ^ μ := by positivity
    let ψ : ℝ → ℝ := fun τ ↦
      √(2 * lambdaMax hΓ.isHermitian * (√(c₂ / c₁) * Real.tan (cor1Xi c₁ c₂ μ Veta0 - r * τ)) ^ μ)
    have hlin : HasDerivAt (fun τ ↦ cor1Xi c₁ c₂ μ Veta0 - r * τ) (-r) t := by
      have hd := ((hasDerivAt_id t).const_mul r).const_sub (cor1Xi c₁ c₂ μ Veta0)
      exact hd.congr_deriv (by ring)
    have htan_d : HasDerivAt (fun τ ↦ Real.tan (cor1Xi c₁ c₂ μ Veta0 - r * τ))
        (1 / Real.cos (cor1Xi c₁ c₂ μ Veta0 - r * t) ^ 2 * (-r)) t :=
      HasDerivAt.comp t (Real.hasDerivAt_tan hcos_pos.ne') hlin
    have hbase_d : HasDerivAt (fun τ ↦ √(c₂ / c₁) * Real.tan (cor1Xi c₁ c₂ μ Veta0 - r * τ))
        (√(c₂ / c₁) * (1 / Real.cos (cor1Xi c₁ c₂ μ Veta0 - r * t) ^ 2 * (-r))) t :=
      htan_d.const_mul _
    have hrpow_d : HasDerivAt
        (fun τ ↦ (√(c₂ / c₁) * Real.tan (cor1Xi c₁ c₂ μ Veta0 - r * τ)) ^ μ)
        (μ * (√(c₂ / c₁) * Real.tan (cor1Xi c₁ c₂ μ Veta0 - r * t)) ^ (μ - 1) *
          (√(c₂ / c₁) * (1 / Real.cos (cor1Xi c₁ c₂ μ Veta0 - r * t) ^ 2 * (-r)))) t :=
      HasDerivAt.comp t (Real.hasDerivAt_rpow_const (p := μ) (Or.inl hq_pos.ne')) hbase_d
    have hmul_d := hrpow_d.const_mul (2 * lambdaMax hΓ.isHermitian)
    have hsqrt_d : HasDerivAt ψ
        ((2 * lambdaMax hΓ.isHermitian *
          (μ * (√(c₂ / c₁) * Real.tan (cor1Xi c₁ c₂ μ Veta0 - r * t)) ^ (μ - 1) *
            (√(c₂ / c₁) * (1 / Real.cos (cor1Xi c₁ c₂ μ Veta0 - r * t) ^ 2 * (-r))))) /
          (2 * ψ t)) t := by
      have h1 := (hmul_d.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hrad_pos.ne')).congr_deriv (g' :=
        ((2 * lambdaMax hΓ.isHermitian *
          (μ * (√(c₂ / c₁) * Real.tan (cor1Xi c₁ c₂ μ Veta0 - r * t)) ^ (μ - 1) *
            (√(c₂ / c₁) * (1 / Real.cos (cor1Xi c₁ c₂ μ Veta0 - r * t) ^ 2 * (-r))))) /
          (2 * ψ t))) ?_
      · simpa [ψ, Real.sqrt_eq_rpow] using h1
      · have hsqrt_rpow : ψ t = (2 * lambdaMax hΓ.isHermitian *
            (√(c₂ / c₁) * Real.tan (cor1Xi c₁ c₂ μ Veta0 - r * t)) ^ μ) ^ (1 / 2 : ℝ) :=
          Real.sqrt_eq_rpow _
        have hneg_half : (2 * lambdaMax hΓ.isHermitian *
            (√(c₂ / c₁) * Real.tan (cor1Xi c₁ c₂ μ Veta0 - r * t)) ^ μ) ^ (1 / 2 - 1 : ℝ) =
            (ψ t)⁻¹ := by
          rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hrad_pos.le,
            ← hsqrt_rpow]
        rw [hneg_half]; ring
    have hev : (fun τ ↦ cor1Eta hΓ c₁ c₂ μ Veta0 τ) =ᶠ[𝓝 t] ψ := by
      have hopen : IsOpen {τ : ℝ | 0 < cor1Xi c₁ c₂ μ Veta0 - r * τ} :=
        isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))
      filter_upwards [hopen.mem_nhds hdiff_pos] with τ hτ
      change √(2 * lambdaMax hΓ.isHermitian *
        (√(c₂ / c₁) * Real.tan (max (cor1Xi c₁ c₂ μ Veta0 - r * τ) 0)) ^ μ) = ψ τ
      rw [max_eq_left hτ.le]
    refine (hsqrt_d.congr_of_eventuallyEq hev).congr_deriv ?_
    have hpsi_eq : ψ t = cor1Eta hΓ c₁ c₂ μ Veta0 t := by
      dsimp only [ψ]; rw [cor1Eta_def, hA_eq]
    rw [cor1EtaDot_def, ite_eq_right (by rw [hA_eq]; exact hdiff_pos.ne'), hpsi_eq, hA_eq]
    have hη_ne : cor1Eta hΓ c₁ c₂ μ Veta0 t ≠ 0 := by
      rw [cor1Eta_def, hA_eq]; exact (Real.sqrt_pos.mpr hrad_pos).ne'
    dsimp only [r]; field_simp [hμ.ne', hη_ne]
  · have hdiff_neg : cor1Xi c₁ c₂ μ Veta0 - r * t < 0 := by
      have : cor1Xi c₁ c₂ μ Veta0 < r * t := by
        rw [mul_comm, ← div_lt_iff₀ hr_pos]
        exact hgt.trans_eq' (by dsimp only [r]; field_simp [hμ.ne', hsq_pos.ne'])
      linarith
    have hA0 : cor1Angle c₁ c₂ μ Veta0 t = 0 := by rw [cor1Angle_def, max_eq_right hdiff_neg.le]
    have hev : (fun τ ↦ cor1Eta hΓ c₁ c₂ μ Veta0 τ) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      have hopen : IsOpen {τ : ℝ | cor1Xi c₁ c₂ μ Veta0 - r * τ < 0} :=
        isOpen_lt (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const
      filter_upwards [hopen.mem_nhds hdiff_neg] with τ hτ
      change √(2 * lambdaMax hΓ.isHermitian *
        (√(c₂ / c₁) * Real.tan (max (cor1Xi c₁ c₂ μ Veta0 - r * τ) 0)) ^ μ) = 0
      rw [max_eq_right hτ.le, Real.tan_zero, mul_zero, Real.zero_rpow hμ.ne', mul_zero,
        Real.sqrt_zero]
    rw [cor1EtaDot_def, ite_eq_left hA0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

/-- Right-derivative of `cor1Eta` away from the settling time $t = \mu \Xi_0 / \sqrt{c_1 c_2}$. -/
theorem hasDerivWithinAt_cor1Eta {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {c₁ c₂ μ Veta0 t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hμ : 0 < μ) (ht : 0 ≤ t)
    (hne : t ≠ μ * cor1Xi c₁ c₂ μ Veta0 / √(c₁ * c₂)) :
    HasDerivWithinAt (fun τ ↦ cor1Eta hΓ c₁ c₂ μ Veta0 τ)
      (cor1EtaDot hΓ c₁ c₂ μ Veta0 t) (Ici t) t :=
  (hasDerivAt_cor1Eta hΓ hc₁ hc₂ hμ ht hne).hasDerivWithinAt

private lemma cor1_initEnergy_le_of_diag {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (hdiag : Γ.IsHermitian → ∃ d : Fin p → ℝ, Γ = Matrix.diagonal d)
    {w : Euc p} {ϑ : ℝ} (hw : supNorm w ≤ ϑ) :
    (1 / 2 : ℝ) * inner ℝ w (Γ⁻¹.toEuclideanLin w) ≤ cor1InitEnergy Γ ϑ := by
  obtain ⟨d, rfl⟩ := hdiag hΓ.isHermitian
  have hd_pos : ∀ i : Fin p, 0 < d i := (Matrix.posDef_diagonal_iff).mp hΓ
  have hinv_diag : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [(hd_pos i).ne']
    · simp [hij]
  rw [cor1InitEnergy_def, hinv_diag]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, onesVec_ofLp_apply, mul_one]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hwi_sq : w.ofLp i ^ 2 ≤ ϑ ^ 2 := by
    have ha := (abs_ofLp_le_supNorm w i).trans hw
    have hϑ_nn : 0 ≤ ϑ := (supNorm_nonneg w).trans hw
    calc w.ofLp i ^ 2 = |w.ofLp i| ^ 2 := (sq_abs _).symm
      _ ≤ ϑ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hdinv_nn : 0 ≤ (d i)⁻¹ := (inv_pos.mpr (hd_pos i)).le
  change (d i)⁻¹ * w.ofLp i * w.ofLp i ≤ (d i)⁻¹ * ϑ * ϑ
  calc (d i)⁻¹ * w.ofLp i * w.ofLp i = (d i)⁻¹ * w.ofLp i ^ 2 := by ring
    _ ≤ (d i)⁻¹ * ϑ ^ 2 := mul_le_mul_of_nonneg_left hwi_sq hdinv_nn
    _ = (d i)⁻¹ * ϑ * ϑ := by ring

private lemma cor1_supNorm_le_of_V_le {n p : ℕ} [NeZero p] {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Euc n}
    {θStar : Euc p} {θHat : ℝ → Euc p} {c₁ c₂ μ Veta0 t : ℝ}
    (hnullΔ : nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hVt_le :
      subspaceEnergy ((Matrix.posDef_diagonal_iff).mpr hd) (rowSpace (Δ (x 0)))
        (rowProj (Δ (x 0)) (paramError θStar (θHat t))) ≤
      (√(c₂ / c₁) * Real.tan (cor1Angle c₁ c₂ μ Veta0 t)) ^ μ) :
    supNorm (rowProj (Δ (x t)) (paramError θStar (θHat t))) ≤
      cor1Eta ((Matrix.posDef_diagonal_iff).mpr hd) c₁ c₂ μ Veta0 t := by
  let hΓ := (Matrix.posDef_diagonal_iff).mpr hd
  let R := rowSpace (Δ (x 0))
  let w := rowProj (Δ (x 0)) (paramError θStar (θHat t))
  have hlmax : 0 < lambdaMax hΓ.isHermitian :=
    (lambdaMin_pos_of_posDef hΓ).trans_le (lambdaMin_le_lambdaMax hΓ.isHermitian)
  have hw_le_V : ‖w‖ ^ 2 ≤ 2 * lambdaMax hΓ.isHermitian * subspaceEnergy hΓ R w := by
    have h1 := norm_sq_div_two_lambdaMax_le_subspaceEnergy hΓ R
      (rowProj_mem (Δ (x 0)) (paramError θStar (θHat t)))
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * lambdaMax hΓ.isHermitian)
    rwa [div_mul_cancel₀ _ (by positivity), mul_comm] at h2
  have hsup_le : supNorm (rowProj (Δ (x t)) (paramError θStar (θHat t))) ≤ ‖w‖ := by
    rw [rowProj_eq_of_nullSpace_eq hnullΔ]; exact supNorm_le_norm w
  have hsqrt_le : ‖w‖ ≤ √(2 * lambdaMax hΓ.isHermitian * subspaceEnergy hΓ R w) :=
    le_of_sq_le_sq (by rwa [Real.sq_sqrt (mul_nonneg (by positivity)
      (subspaceEnergy_nonneg hΓ R w))]) (Real.sqrt_nonneg _)
  refine (hsup_le.trans hsqrt_le).trans ?_
  rw [cor1Eta_def]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hVt_le (by positivity))

private lemma cor1_V0_le_initEnergy {n p : ℕ} {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Euc n} {Θ : Set (Euc p)}
    {θStar : Euc p} {θHat : ℝ → Euc p}
    (hΘ : Bornology.IsBounded Θ) (hθStar : θStar ∈ Θ) (hθHat0 : θHat 0 ∈ Θ) :
    let hΓ := (Matrix.posDef_diagonal_iff).mpr hd
    subspaceEnergy hΓ (rowSpace (Δ (x 0))) (rowProj (Δ (x 0)) (paramError θStar (θHat 0))) ≤
      cor1InitEnergy (Matrix.diagonal d) (paramSetDiam Θ) := by
  intro hΓ
  have hθ0_norm : supNorm (paramError θStar (θHat 0)) ≤ paramSetDiam Θ :=
    supNorm_paramError_le_paramSetDiam (θHat := fun _ ↦ θHat 0) hΘ hθStar hθHat0
      (hasNonincreasingSupError_const θStar (θHat 0)) le_rfl
  exact (subspaceEnergy_starProjection_le_half_inner_inv hΓ (rowSpace (Δ (x 0)))
    (paramError θStar (θHat 0))).trans
      (cor1_initEnergy_le_of_diag hΓ (fun _ ↦ ⟨d, rfl⟩) hθ0_norm)

/-- **Corollary 1 (interval `[0, T]` version)**: for a positive-definite diagonal gain $\Gamma =
\mathrm{diag}(d)$ and bounded $\Theta$ with $\theta^*, \hat{\theta}(0) \in \Theta$, for all
$t \in [0, T]$ with $V_{\eta,0} = \frac{1}{2}(\vartheta\mathbf{1})^\top \Gamma^{-1}
(\vartheta\mathbf{1})$ ($\vartheta = \mathrm{paramSetDiam}\;\Theta$), we have
$\|\tilde{\theta}_R(t)\|_\infty \le \eta(t)$. -/
theorem supNorm_rowProj_paramError_le_cor1Eta_on_Icc {n q p : ℕ} [NeZero p]
    {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Euc n}
    {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v : ℝ → Euc q}
    {Θ : Set (Euc p)} {θStar : Euc p} {θHat : ℝ → Euc p} {a b μ s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hs : 0 < s)
    (hΘ : Bornology.IsBounded Θ)
    (hθStar : θStar ∈ Θ) (hθHat0 : θHat 0 ∈ Θ)
    (hreg : ∀ t ∈ Icc 0 (fxtTimeBound a b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s)),
      (M t).toEuclideanLin (paramError θStar (θHat t)) = v t)
    (hnullM : ∀ t ∈ Icc 0 (fxtTimeBound a b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s)),
      nullSpace (M t) = nullSpace (Δ (x t)))
    (hnullΔ : ∀ t ∈ Icc 0 (fxtTimeBound a b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s)),
      nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hsing : ∀ t ∈ Icc 0 (fxtTimeBound a b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s)),
      rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      s ≤ minNonzeroSingularValue (M t))
    (hcont : ContinuousOn θHat
      (Icc 0 (fxtTimeBound a b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s))))
    (hderiv : ∀ t ∈ Ico 0 (fxtTimeBound a b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s)),
      HasDerivWithinAt θHat (fxtUpdateLaw (Matrix.diagonal d) a b μ (M t) (v t)) (Ici t) t) :
    ∀ t ∈ Icc 0 (fxtTimeBound a b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s)),
      supNorm (rowProj (Δ (x t)) (paramError θStar (θHat t))) ≤
        cor1Eta ((Matrix.posDef_diagonal_iff).mpr hd)
          (fxtC1 a μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s))
          (fxtC2 b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s))
          μ (cor1InitEnergy (Matrix.diagonal d) (paramSetDiam Θ)) t := by
  intro t ht
  let hΓ := (Matrix.posDef_diagonal_iff).mpr hd
  let kV := fxtKV hΓ s
  have hkV_pos : 0 < kV := fxtKV_pos hΓ hs
  have hT_pos : 0 < fxtTimeBound a b μ kV := fxtTimeBound_pos ha hb (by linarith) hkV_pos
  have hw_cont : ContinuousOn (fun τ ↦ rowProj (Δ (x 0)) (paramError θStar (θHat τ)))
      (Icc 0 (fxtTimeBound a b μ kV)) := by
    have hθ : ContinuousOn (fun τ ↦ paramError θStar (θHat τ)) (Icc 0 (fxtTimeBound a b μ kV)) := by
      have hrew : (fun τ ↦ paramError θStar (θHat τ)) = fun τ ↦ θStar - θHat τ :=
        funext fun τ ↦ paramError_def θStar (θHat τ)
      rw [hrew]; exact continuousOn_const.sub hcont
    exact (rowProj (Δ (x 0))).continuous.comp_continuousOn hθ
  have hcomp := symm_bipower_on_Icc (by linarith) (fxtC1_pos ha hkV_pos) (fxtC2_pos hb hkV_pos)
    hT_pos.le ((continuous_subspaceEnergy hΓ (rowSpace (Δ (x 0)))).comp_continuousOn hw_cont)
    (fun τ _ ↦ subspaceEnergy_nonneg hΓ _ _) fun τ hτ hV_pos ↦
      fxt_subspace_lyapunov_ineq hΓ ha hb hμ hs (hreg τ (Ico_subset_Icc_self hτ))
        (hnullM τ (Ico_subset_Icc_self hτ)) (hnullΔ τ (Ico_subset_Icc_self hτ))
        (hsing τ (Ico_subset_Icc_self hτ)) (hderiv τ hτ) hV_pos
  have hVt_le := hcomp.2.1 (cor1InitEnergy (Matrix.diagonal d) (paramSetDiam Θ))
    (cor1_V0_le_initEnergy hd hΘ hθStar hθHat0) t ht
  dsimp only [Function.comp_apply] at hVt_le
  exact cor1_supNorm_le_of_V_le hd (hnullΔ t ht) (by rw [cor1Angle_def, cor1Xi_def]; exact hVt_le)

/-- **Corollary 1 (global `[0, ∞)` version)**: for a positive-definite diagonal gain $\Gamma =
\mathrm{diag}(d)$, bounded $\Theta$ with $\theta^*, \hat{\theta}(0) \in \Theta$, and all $t \ge 0$,
$\|\tilde{\theta}_R(t)\|_\infty \le \eta(t)$ (with $\eta(t) = 0$ and
$\|\tilde{\theta}_R(t)\|_\infty = 0$ for $t \ge T$). -/
theorem supNorm_rowProj_paramError_le_cor1Eta {n q p : ℕ} [NeZero p]
    {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Euc n}
    {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v : ℝ → Euc q}
    {Θ : Set (Euc p)} {θStar : Euc p} {θHat : ℝ → Euc p} {a b μ s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hs : 0 < s)
    (hΘ : Bornology.IsBounded Θ)
    (hθStar : θStar ∈ Θ) (hθHat0 : θHat 0 ∈ Θ)
    (hreg : ∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t)
    (hnullM : ∀ t ≥ 0, nullSpace (M t) = nullSpace (Δ (x t)))
    (hnullΔ : ∀ t ≥ 0, nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hsing : ∀ t ≥ 0, rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      s ≤ minNonzeroSingularValue (M t))
    (hcont : ContinuousOn θHat (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt θHat
      (fxtUpdateLaw (Matrix.diagonal d) a b μ (M t) (v t)) (Ici t) t) :
    ∀ t ≥ 0,
      supNorm (rowProj (Δ (x t)) (paramError θStar (θHat t))) ≤
        cor1Eta ((Matrix.posDef_diagonal_iff).mpr hd)
          (fxtC1 a μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s))
          (fxtC2 b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s))
          μ (cor1InitEnergy (Matrix.diagonal d) (paramSetDiam Θ)) t := by
  intro t ht
  let hΓ := (Matrix.posDef_diagonal_iff).mpr hd
  let kV := fxtKV hΓ s
  have hkV_pos : 0 < kV := fxtKV_pos hΓ hs
  have hw_cont : ContinuousOn (fun τ ↦ rowProj (Δ (x 0)) (paramError θStar (θHat τ))) (Ici 0) := by
    have hθ : ContinuousOn (fun τ ↦ paramError θStar (θHat τ)) (Ici 0) := by
      have hrew : (fun τ ↦ paramError θStar (θHat τ)) = fun τ ↦ θStar - θHat τ :=
        funext fun τ ↦ paramError_def θStar (θHat τ)
      rw [hrew]; exact continuousOn_const.sub hcont
    exact (rowProj (Δ (x 0))).continuous.comp_continuousOn hθ
  have hcomp := le_tan_and_eq_zero_of_symm_bipower_hasDerivWithinAt (by linarith)
    (fxtC1_pos ha hkV_pos) (fxtC2_pos hb hkV_pos)
    ((continuous_subspaceEnergy hΓ (rowSpace (Δ (x 0)))).comp_continuousOn hw_cont)
    (fun τ _ ↦ subspaceEnergy_nonneg hΓ _ _) fun τ hτ hV_pos ↦
      fxt_subspace_lyapunov_ineq hΓ ha hb hμ hs (hreg τ hτ) (hnullM τ hτ) (hnullΔ τ hτ)
        (hsing τ hτ) (hderiv τ hτ) hV_pos
  have hVt_le := hcomp.2.1 (cor1InitEnergy (Matrix.diagonal d) (paramSetDiam Θ))
    (cor1_V0_le_initEnergy hd hΘ hθStar hθHat0) t ht
  dsimp only [Function.comp_apply] at hVt_le
  exact cor1_supNorm_le_of_V_le hd (hnullΔ t ht) (by rw [cor1Angle_def, cor1Xi_def]; exact hVt_le)

/-- **Counterexample to swapped $c_1, c_2$ in Eqs. (17)–(19)**:
using $\mathrm{arctan}(\sqrt{c_2/c_1} V_{\eta,0}^{1/\mu})$ with $c_1 = 4, c_2 = 1, \mu = 3,
\Gamma = I_1, M = \Delta = 1$ yields a swapped bound that drops strictly below
$\|\tilde{\theta}_R(t)\|_\infty$ before convergence. -/
theorem cor1_swapped_constants_counterexample :
    ∃ (c₁ c₂ μ Veta0 t : ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ 2 < μ ∧ 0 < Veta0 ∧ 0 < t ∧
      let xiSwapped := Real.arctan (√(c₂ / c₁) * Veta0 ^ (1 / μ))
      let ASwapped := max (xiSwapped - √(c₁ * c₂) / μ * t) 0
      let etaSwapped := √(2 * 1 * (√(c₁ / c₂) * Real.tan ASwapped) ^ μ)
      etaSwapped < √(2 * 1 * (√(c₂ / c₁) * Real.tan (cor1Angle c₁ c₂ μ Veta0 t)) ^ μ) := by
  refine ⟨4, 1, 3, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp only
  have hxi1 : Real.arctan (√(1 / 4 : ℝ) * (1 : ℝ) ^ (1 / (3 : ℝ))) = Real.arctan (1 / 2) := by
    rw [Real.one_rpow, mul_one, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hxi2 : cor1Xi 4 1 3 1 = Real.arctan 2 := by
    rw [cor1Xi_def, Real.one_rpow, mul_one, show (4 / 1 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have harctan_half : Real.arctan (1 / 2) < 2 / 3 := by
    have hlt : (1 / 2 : ℝ) < 1 / √3 := by
      rw [one_div, one_div, inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have htan6 : Real.tan (Real.pi / 6) = 1 / √3 := by
      rw [Real.tan_pi_div_six, div_eq_mul_inv, one_mul, inv_eq_one_div,
        show (1 / √3 : ℝ) = √3 / 3 by
          rw [div_eq_div_iff (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num)]
          linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
            show √3 * √3 = √3 ^ 2 from (sq _).symm]]
    have h1 := Real.strictMonoOn_tan.lt_iff_lt
      (a := Real.arctan (1 / 2)) (b := Real.pi / 6)
      ⟨by linarith [Real.arctan_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.pi_div_two_pos],
        Real.arctan_lt_pi_div_two (1 / 2)⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Real.tan_arctan, htan6] at h1
    have h1' : Real.arctan (1 / 2) < Real.pi / 6 := h1.mp hlt
    linarith [Real.pi_lt_four]
  have hA1 : max (Real.arctan (√(1 / 4 : ℝ) * (1 : ℝ) ^ (1 / (3 : ℝ))) -
      √(4 * 1 : ℝ) / 3 * 1) 0 = 0 := by
    rw [hxi1, max_eq_right]
    have hsq : √(4 * 1 : ℝ) / 3 * 1 = 2 / 3 := by
      rw [show (4 * 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
    linarith
  have hA2_pos : 0 < cor1Angle 4 1 3 1 1 := by
    rw [cor1Angle_def, hxi2]
    have hsq : √(4 * 1 : ℝ) = 2 := by
      rw [show (4 * 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hpi4 : Real.pi / 4 < Real.arctan 2 := by
      by_contra hle; push Not at hle
      have htan := Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.arctan_nonneg.mpr zero_le_two, Real.pi_div_two_pos],
          Real.arctan_lt_pi_div_two 2⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
      rw [Real.tan_arctan, Real.tan_pi_div_four] at htan; linarith
    have hgt : 2 / 3 < Real.arctan 2 := by linarith [Real.pi_gt_three]
    rw [hsq]; exact lt_max_of_lt_left (by linarith)
  have htan_pos : 0 < Real.tan (cor1Angle 4 1 3 1 1) := Real.tan_pos_of_pos_of_lt_pi_div_two
    hA2_pos (cor1Angle_lt_pi_div_two (by norm_num) (by norm_num))
  rw [hA1, Real.tan_zero, mul_zero, Real.zero_rpow (by norm_num), mul_zero, Real.sqrt_zero,
    Real.sqrt_pos]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num))
    htan_pos) _)

/-! ## 3. Remark 4: Tightened Admissible Parameter Set `Λ(t)` -/

/-- Tightened admissible parameter set from Remark 4 (Section 3): for $t \le T$,
$\Lambda(t) = \{\lambda \in \Theta : \|\lambda_R - \hat{\theta}_R(t)\|_\infty
\le \eta(t)\}$; for $t > T$, $\Lambda(t) = \hat{\theta}(t) + \mathcal{N}(\Delta(x(t)))$. -/
noncomputable def tightenedParamSet {n p : ℕ} (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (Θ : Set (Euc p)) (x : ℝ → Euc n) (θHat : ℝ → Euc p) (η : ℝ → ℝ) (T t : ℝ) : Set (Euc p) :=
  if t ≤ T then
    {l ∈ Θ | supNorm (rowProj (Δ (x t)) l - rowProj (Δ (x t)) (θHat t)) ≤ η t}
  else
    {l | l - θHat t ∈ nullSpace (Δ (x t))}

/-- Definitional equality for `tightenedParamSet`. -/
theorem tightenedParamSet_def {n p : ℕ} (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (Θ : Set (Euc p)) (x : ℝ → Euc n) (θHat : ℝ → Euc p) (η : ℝ → ℝ) (T t : ℝ) :
    tightenedParamSet Δ Θ x θHat η T t =
      (if t ≤ T then
        {l ∈ Θ | supNorm (rowProj (Δ (x t)) l - rowProj (Δ (x t)) (θHat t)) ≤ η t}
      else
        {l | l - θHat t ∈ nullSpace (Δ (x t))}) := rfl

@[simp, grind =]
theorem mem_tightenedParamSet_iff {n p : ℕ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {Θ : Set (Euc p)} {x : ℝ → Euc n} {θHat : ℝ → Euc p} {η : ℝ → ℝ} {T t : ℝ} {l : Euc p} :
    l ∈ tightenedParamSet Δ Θ x θHat η T t ↔
      if t ≤ T then
        l ∈ Θ ∧ supNorm (rowProj (Δ (x t)) l - rowProj (Δ (x t)) (θHat t)) ≤ η t
      else
        l - θHat t ∈ nullSpace (Δ (x t)) := by
  rw [tightenedParamSet_def]; split_ifs <;> simp

/-- Under Corollary 1, the true parameter $\theta^*$ lies in $\Lambda(t)$ for every $t \ge 0$. -/
theorem mem_tightenedParamSet_of_cor1 {n q p : ℕ} [NeZero p]
    {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Euc n}
    {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v : ℝ → Euc q}
    {Θ : Set (Euc p)} {θStar : Euc p} {θHat : ℝ → Euc p} {a b μ s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hs : 0 < s)
    (hΘ : Bornology.IsBounded Θ)
    (hθStar : θStar ∈ Θ) (hθHat0 : θHat 0 ∈ Θ)
    (hreg : ∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t)
    (hnullM : ∀ t ≥ 0, nullSpace (M t) = nullSpace (Δ (x t)))
    (hnullΔ : ∀ t ≥ 0, nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hsing : ∀ t ≥ 0, rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      s ≤ minNonzeroSingularValue (M t))
    (hcont : ContinuousOn θHat (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt θHat
      (fxtUpdateLaw (Matrix.diagonal d) a b μ (M t) (v t)) (Ici t) t) :
    ∀ t ≥ 0, θStar ∈ tightenedParamSet Δ Θ x θHat
      (cor1Eta ((Matrix.posDef_diagonal_iff).mpr hd)
        (fxtC1 a μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s))
        (fxtC2 b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s))
        μ (cor1InitEnergy (Matrix.diagonal d) (paramSetDiam Θ)))
      (fxtTimeBound a b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s)) t := by
  intro t ht
  let hΓ := (Matrix.posDef_diagonal_iff).mpr hd
  let kV := fxtKV hΓ s
  let c₁ := fxtC1 a μ kV
  let c₂ := fxtC2 b μ kV
  let T := fxtTimeBound a b μ kV
  rw [mem_tightenedParamSet_iff]
  split_ifs with hle
  · refine ⟨hθStar, ?_⟩
    have hsub : rowProj (Δ (x t)) θStar - rowProj (Δ (x t)) (θHat t) =
        rowProj (Δ (x t)) (paramError θStar (θHat t)) := by
      rw [← map_sub, paramError_def]
    rw [hsub]
    exact supNorm_rowProj_paramError_le_cor1Eta hd ha hb hμ hs hΘ hθStar hθHat0 hreg
      hnullM hnullΔ hsing hcont hderiv t ht
  · have hT_eq : parsegovTimeBound c₁ c₂ μ = T :=
      parsegovTimeBound_fxtC1_fxtC2 ha hb (fxtKV_pos hΓ hs)
    have hgt : T < t := lt_of_not_ge hle
    have hη_zero : cor1Eta hΓ c₁ c₂ μ (cor1InitEnergy (Matrix.diagonal d) (paramSetDiam Θ)) t = 0 :=
      cor1Eta_eq_zero_of_ge_parsegovTimeBound hΓ (fxtC1_pos ha (fxtKV_pos hΓ hs))
        (fxtC2_pos hb (fxtKV_pos hΓ hs)) (by linarith) (hT_eq.symm ▸ hgt.le)
    have hbound := supNorm_rowProj_paramError_le_cor1Eta hd ha hb hμ hs hΘ hθStar hθHat0
      hreg hnullM hnullΔ hsing hcont hderiv t ht
    rw [hη_zero] at hbound
    have hrow0 : rowProj (Δ (x t)) (paramError θStar (θHat t)) = 0 := by
      apply WithLp.ofLp_injective 2; ext i
      have hi := (supNorm_le_iff le_rfl).mp hbound i
      simpa using abs_nonpos_iff.mp hi
    rw [← paramError_def]
    exact rowProj_eq_zero_iff_mem_nullSpace.mp hrow0

/-- Remark 4 singleton collapse: if $\Delta(x(t))$ has trivial nullspace ($\mathcal{N}(\Delta(x(t)))
= \{0\}$) and $t > T$, then $\Lambda(t) = \{\hat{\theta}(t)\}$. -/
theorem tightenedParamSet_eq_singleton_of_nullSpace_eq_bot {n p : ℕ}
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {Θ : Set (Euc p)} {x : ℝ → Euc n}
    {θHat : ℝ → Euc p} {η : ℝ → ℝ} {T t : ℝ} (hgt : T < t)
    (hbot : nullSpace (Δ (x t)) = ⊥) :
    tightenedParamSet Δ Θ x θHat η T t = {θHat t} := by
  ext l
  rw [mem_tightenedParamSet_iff, ite_eq_right (not_le.mpr hgt), hbot, Submodule.mem_bot,
    sub_eq_zero, Set.mem_singleton_iff]

end CorollaryOneErrorEnvelope

end Papers.arxiv_2204_10453

