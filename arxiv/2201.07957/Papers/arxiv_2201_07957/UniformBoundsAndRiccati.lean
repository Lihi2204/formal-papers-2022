module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Sui, Weiqiang Wang, Huimin Yu, "Vacuum
   and singularity formation for compressible Euler equations with time-dependent damping",
   arXiv:2201.07957 (v1), https://arxiv.org/abs/2201.07957, DOI:
   https://doi.org/10.3934/dcds.2022184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_07957.CharDeriv

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform A Priori Bounds and Characteristic Riccati Equations

Establishes the uniform a priori bounds on `(u, τ)` and `φ(τ)`, the characteristic derivative
system for `(w_x, z_x)`, the weighted characteristic derivatives of `(√c w_x, √c z_x)`, and the
characteristic Riccati equations for both `γ ≠ 3` (including the `λ = 1` power-law variant) and
`γ = 3`. All results are proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2201_07957.repairedM0`, `repairedC0Tilde`, `lem1_1_riemann_bounds`,
  `lem1_1_uniform_bound`, `lem1_1_uniform_bound_strict`: Repaired uniform a priori bounds for
  classical `C¹` Euler solutions.
- `Papers.arxiv_2201_07957.lem6_1_fwd`, `lem6_1_bwd`: Characteristic differential equations for
  `w_x` and `z_x`.
- `Papers.arxiv_2201_07957.step1_sqrt_soundSpeed_wx`, `step1_sqrt_soundSpeed_zx`: Weighted
  characteristic derivatives of `√c w_x` and `√c z_x`.
- `Papers.arxiv_2201_07957.riccatiExp`, `riccatiY`, `riccatiQ`, `riccatiA2`, `riccatiA0`,
  `riccatiExpOne`, `riccatiYOne`, `riccatiQOne`, `riccatiA2One`, `riccatiA0One`, `lem1_2_fwd`,
  `lem1_2_bwd`, `lem1_2_lam_one_fwd`, `lem1_2_lam_one_bwd`: Characteristic Riccati equations for
  `γ ≠ 3` (`λ ≠ 1` and `λ = 1`).
- `Papers.arxiv_2201_07957.riccatiY1`, `riccatiQ1`, `riccati3A2`, `riccati3A1`, `riccati3A0`,
  `lem6_2_fwd`, `lem6_2_bwd`: Characteristic Riccati equations for `γ = 3` and arbitrary `λ ∈ ℝ`.

## Source correspondence
- `main.tex` (`arXiv:2201.07957v1`): Section 2 Lemmas 2.10–2.12
  (`\ref{lem1.1}`, `\ref{L6.1}`, `\ref{lem1.2}`, eqs. `\eqref{6191}`,
  `\eqref{1.14-1}`–`\eqref{1.15}`); Section 3.1 Step 1 eqs. `\eqref{4.9}`–`\eqref{4.9-1}`;
  Section 3.2 Remark 3.1 (`\ref{rem4.1}`); Section 3.3 Lemma 3.2 (`\ref{L6.2}`,
  eqs. `\eqref{610}`–`\eqref{612}`).

## Formalization Notes
- In Lemma 2.10 (`\ref{lem1.1}`, `main.tex:406`), the constant threshold omits the polytropic
  prefactor `2√(Kγ)/(γ - 1)` in `φ(τ)` and the conversion factor `K_τ⁻¹`; `repairedM0` and
  `repairedC0Tilde` restore the sharp constants.
- In Lemma 2.12 (`\ref{lem1.2}`, `main.tex:431, 435`), the integrating-factor exponent in `y` and
  `q` prints `(1 + t)^(-λ)` in place of `(1 + t)^(1 - λ)` (matching `\eqref{1.15}`–`\eqref{1.16}`);
  `riccatiExp` uses the consistent exponent `(1 + t)^(1 - λ)`.
-/

public section

namespace Papers.arxiv_2201_07957

open Set

/-! ### Auxiliary regularity and characteristic derivative lemmas -/

/-- Derivative of `s ↦ (1 + s) ^ r` at any `t > -1`. -/
private lemma hasDerivAt_one_add_rpow {r t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s : ℝ ↦ (1 + s) ^ r) (r * (1 + t) ^ (r - 1)) t := by
  have h1t : 0 < 1 + t := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  simpa only [Function.comp_def, mul_one] using
    (Real.hasDerivAt_rpow_const (p := r) (Or.inl h1t.ne')).comp t hlin

/-- Continuity of `t ↦ damping α lam t / 2` on `Ioi (-1)`. -/
private lemma continuousOn_half_damping (α lam : ℝ) :
    ContinuousOn (fun t : ℝ ↦ damping α lam t / 2) (Ioi (-1 : ℝ)) := by
  have hadd : ContinuousOn (fun t : ℝ ↦ 1 + t) (Ioi (-1 : ℝ)) :=
    (continuous_const.add continuous_id).continuousOn
  have h1 : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ lam) (Ioi (-1 : ℝ)) :=
    hadd.rpow_const fun t ht ↦ Or.inl (by linarith [mem_Ioi.mp ht])
  have hne : ∀ t ∈ Ioi (-1 : ℝ), (1 + t) ^ lam ≠ 0 := fun t ht ↦
    (Real.rpow_pos_of_pos (by linarith [mem_Ioi.mp ht]) lam).ne'
  have hdamp : ContinuousOn (fun t : ℝ ↦ damping α lam t) (Ioi (-1 : ℝ)) :=
    (continuousOn_const.div h1 hne).congr fun t _ ↦ damping_apply α lam t
  exact hdamp.div_const 2

/-- `C¹` regularity of `(x, t) ↦ -(damping α lam t / 2) * (z + w)` on `strip T`. -/
private lemma contDiffOn_riemann_rhs {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) :
    ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ -(damping α lam p.2 / 2) *
        (riemannZ K γ τ u p + riemannW K γ τ u p)) (strip T) := by
  have hadd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ 1 + p.2) (strip T) :=
    (contDiffOn_const.add contDiffOn_snd).congr fun _ _ ↦ rfl
  have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (1 + p.2) ^ lam) (strip T) :=
    hadd.rpow_const_of_ne fun p hp ↦ by linarith [(mem_strip_iff.mp hp).1]
  have hne : ∀ p ∈ strip T, (1 + p.2) ^ lam ≠ 0 := fun p hp ↦
    (Real.rpow_pos_of_pos (by linarith [(mem_strip_iff.mp hp).1]) lam).ne'
  have hdamp : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ damping α lam p.2) (strip T) :=
    (contDiffOn_const.div h1 hne).congr fun p _ ↦ damping_apply α lam p.2
  exact ((hdamp.div_const 2).neg).mul (h.contDiffOn_riemannZ.add h.contDiffOn_riemannW)

/-- Spatial partial derivative of the Riemann transport right-hand side. -/
private lemma px_riemann_rhs {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    px (fun p : ℝ × ℝ ↦ -(damping α lam p.2 / 2) *
        (riemannZ K γ τ u p + riemannW K γ τ u p)) x t =
      -(damping α lam t / 2) *
        (px (riemannZ K γ τ u) x t + px (riemannW K γ τ u) x t) := by
  rw [px_def]
  exact (((contDiffOn_strip_hasDerivAt_px h.contDiffOn_riemannZ (x := x) ht).fun_add
    (contDiffOn_strip_hasDerivAt_px h.contDiffOn_riemannW (x := x) ht)).const_mul
    (-(damping α lam t / 2))).deriv

/-- Forward characteristic derivative of `φ(τ)` in power form `φ' = -K_c φ^((γ+1)/(γ-1)) z_x`. -/
private lemma hasDerivWithinAt_phi_fwd {K γ α lam T t₁ t : ℝ} {τ₀ u₀ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} {γ_f : ℝ → ℝ} (hK : 0 < K) (hγ : 1 < γ)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (ht₁ : t₁ ∈ Ico 0 T) (ht : t ∈ Icc 0 t₁)
    (hγ_d : HasDerivWithinAt γ_f (soundSpeed K γ (τ (γ_f t, t))) (Icc 0 t₁) t) :
    HasDerivWithinAt (fun s ↦ phiFun K γ (τ (γ_f s, s)))
      (-kC K γ * (phiFun K γ (τ (γ_f t, t))) ^ ((γ + 1) / (γ - 1)) *
        px (riemannZ K γ τ u) (γ_f t) t) (Icc 0 t₁) t := by
  have hsub : Icc 0 t₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht₁.2⟩
  have ht_ico : t ∈ Ico 0 T := hsub ht
  have hd := hasDerivWithinAt_comp_curve_strip h.contDiffOn_phi hsub ht hγ_d
  rw [h.phi_fwd_eq hγ ht_ico, soundSpeed_eq_kC_mul_phi_rpow hK hγ (h.pos_τ _ _ ht_ico)] at hd
  exact hd.congr_deriv (by ring)

/-- Backward characteristic derivative of `φ(τ)` in power form `φ^ = -K_c φ^((γ+1)/(γ-1)) w_x`. -/
private lemma hasDerivWithinAt_phi_bwd {K γ α lam T t₁ t : ℝ} {τ₀ u₀ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} {γ_b : ℝ → ℝ} (hK : 0 < K) (hγ : 1 < γ)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (ht₁ : t₁ ∈ Ico 0 T) (ht : t ∈ Icc 0 t₁)
    (hγ_d : HasDerivWithinAt γ_b (-soundSpeed K γ (τ (γ_b t, t))) (Icc 0 t₁) t) :
    HasDerivWithinAt (fun s ↦ phiFun K γ (τ (γ_b s, s)))
      (-kC K γ * (phiFun K γ (τ (γ_b t, t))) ^ ((γ + 1) / (γ - 1)) *
        px (riemannW K γ τ u) (γ_b t) t) (Icc 0 t₁) t := by
  have hsub : Icc 0 t₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht₁.2⟩
  have ht_ico : t ∈ Ico 0 T := hsub ht
  have hd := hasDerivWithinAt_comp_curve_strip h.contDiffOn_phi hsub ht hγ_d
  refine hd.congr_deriv ?_
  have htr := h.phi_bwd_eq hγ (x := γ_b t) ht_ico
  rw [soundSpeed_eq_kC_mul_phi_rpow hK hγ (h.pos_τ _ _ ht_ico)] at htr ⊢
  linarith

/-! ### Section 1: Repaired uniform a priori bounds -/

/-- Repaired upper bound `M₀ = C₀ + (2√(Kγ)/(γ - 1)) C₀^((γ - 1)/2)` for `w` and `-z`. -/
noncomputable def repairedM0 (K γ C₀ : ℝ) : ℝ :=
  C₀ + (2 * Real.sqrt (K * γ) / (γ - 1)) * C₀ ^ ((γ - 1) / 2)

theorem repairedM0_def (K γ : ℝ) :
    repairedM0 K γ = fun C₀ ↦ C₀ + (2 * Real.sqrt (K * γ) / (γ - 1)) * C₀ ^ ((γ - 1) / 2) := by
  rfl

@[simp]
theorem repairedM0_apply (K γ C₀ : ℝ) :
    repairedM0 K γ C₀ = C₀ + (2 * Real.sqrt (K * γ) / (γ - 1)) * C₀ ^ ((γ - 1) / 2) := by rfl

theorem repairedM0_pos {K γ C₀ : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hC₀ : 0 < C₀) :
    0 < repairedM0 K γ C₀ := by
  rw [repairedM0_apply]
  have h1 : 0 < 2 * Real.sqrt (K * γ) / (γ - 1) :=
    div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hK (by linarith)))) (by linarith)
  linarith [mul_pos h1 (Real.rpow_pos_of_pos hC₀ ((γ - 1) / 2))]

/-- Repaired uniform threshold `C̃₀ = max(M₀, K_τ⁻¹ M₀^(2/(γ - 1)))` bounding `|u|` and `τ⁻¹`. -/
noncomputable def repairedC0Tilde (K γ C₀ : ℝ) : ℝ :=
  max (repairedM0 K γ C₀) ((kTau K γ)⁻¹ * (repairedM0 K γ C₀) ^ (2 / (γ - 1)))

theorem repairedC0Tilde_def (K γ : ℝ) :
    repairedC0Tilde K γ =
      fun C₀ ↦ max (repairedM0 K γ C₀) ((kTau K γ)⁻¹ * (repairedM0 K γ C₀) ^ (2 / (γ - 1))) := by
  rfl

@[simp]
theorem repairedC0Tilde_apply (K γ C₀ : ℝ) :
    repairedC0Tilde K γ C₀ =
      max (repairedM0 K γ C₀) ((kTau K γ)⁻¹ * (repairedM0 K γ C₀) ^ (2 / (γ - 1))) := by rfl

theorem repairedC0Tilde_pos {K γ C₀ : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hC₀ : 0 < C₀) :
    0 < repairedC0Tilde K γ C₀ :=
  lt_of_lt_of_le (repairedM0_pos hK hγ hC₀) (le_max_left _ _)

/-- Uniform a priori bounds on the Riemann invariants `w ≤ M₀` and `-M₀ ≤ z` on `ℝ × [0, T)`. -/
theorem lem1_1_riemann_bounds {K γ α lam T C₀ : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hα : 0 ≤ α)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (hinit : InitBound17 C₀ τ₀ u₀) :
    ∀ x, ∀ t ∈ Ico 0 T,
      riemannW K γ τ u (x, t) ≤ repairedM0 K γ C₀ ∧
      -repairedM0 K γ C₀ ≤ riemannZ K γ τ u (x, t) := by
  set M₀ : ℝ := repairedM0 K γ C₀
  set b : ℝ → ℝ := fun t ↦ damping α lam t / 2
  set E : ℝ → ℝ := fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, b s)
  have hb_cont_open : ContinuousOn b (Ioi (-1 : ℝ)) := continuousOn_half_damping α lam
  have hsub_open : Ico 0 T ⊆ Ioi (-1 : ℝ) := fun t ht ↦ by rw [mem_Ioi]; linarith [ht.1]
  have hb_cont : ContinuousOn b (Ico 0 T) := hb_cont_open.mono hsub_open
  have hb_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ b t := fun t ht ↦
    div_nonneg (damping_nonneg hα ht.1) two_pos.le
  have hE_deriv : ∀ t ∈ Ioi (-1 : ℝ), HasDerivAt E (b t * E t) t := by
    intro t ht
    have huIcc : uIcc 0 t ⊆ Ioi (-1 : ℝ) := fun s hs ↦ by
      rw [mem_Ioi]; exact (lt_min (by norm_num : (-1 : ℝ) < 0) (mem_Ioi.mp ht)).trans_le hs.1
    have hI := intervalIntegral.integral_hasDerivAt_right
      (hb_cont_open.mono huIcc).intervalIntegrable
      (hb_cont_open.stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hb_cont_open.continuousAt (isOpen_Ioi.mem_nhds ht))
    exact hI.exp.congr_deriv (by ring)
  have hE_cont : ContinuousOn E (Ico 0 T) := fun t ht ↦
    (hE_deriv t (hsub_open ht)).continuousAt.continuousWithinAt
  set U : ℝ × ℝ → ℝ := fun p ↦ E p.2 * (riemannW K γ τ u p - M₀)
  set V : ℝ × ℝ → ℝ := fun p ↦ E p.2 * (-riemannZ K γ τ u p - M₀)
  have hE_strip : ContinuousOn (fun p : ℝ × ℝ ↦ E p.2) (strip T) :=
    hE_cont.comp continuousOn_snd (fun p hp ↦ mem_strip_iff.mp hp)
  have hU_cont : ContinuousOn U (strip T) :=
    hE_strip.mul (h.contDiffOn_riemannW.continuousOn.sub continuousOn_const)
  have hV_cont : ContinuousOn V (strip T) :=
    hE_strip.mul (h.contDiffOn_riemannZ.continuousOn.neg.sub continuousOn_const)
  have hphi0_le : ∀ x,
      phiFun K γ (τ₀ x) ≤ (2 * Real.sqrt (K * γ) / (γ - 1)) * C₀ ^ ((γ - 1) / 2) := by
    intro x
    rw [phiFun_apply]
    have hτ₀_pos : 0 < τ₀ x := lt_trans (inv_pos.mpr hinit.pos_C₀) (hinit.inv_lt_τ₀ x)
    have hinv : (τ₀ x)⁻¹ ≤ C₀ :=
      (inv_le_comm₀ hτ₀_pos hinit.pos_C₀).mpr (hinit.inv_lt_τ₀ x).le
    have hpow : (τ₀ x) ^ (-(γ - 1) / 2) ≤ C₀ ^ ((γ - 1) / 2) := by
      calc (τ₀ x) ^ (-(γ - 1) / 2) = ((τ₀ x)⁻¹) ^ ((γ - 1) / 2) := by
            rw [Real.inv_rpow hτ₀_pos.le, ← Real.rpow_neg hτ₀_pos.le]; congr 1; ring
        _ ≤ C₀ ^ ((γ - 1) / 2) :=
            Real.rpow_le_rpow (inv_nonneg.mpr hτ₀_pos.le) hinv (by linarith)
    exact mul_le_mul_of_nonneg_left hpow
      (div_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _)) (by linarith))
  have hE0 : E 0 = 1 := by simp [E]
  have hU0 : ∀ x, U (x, 0) ≤ 0 := fun x ↦ by
    have hu := (abs_le.mp (hinit.abs_u₀_le x)).2
    have hφ := hphi0_le x
    simp only [U, hE0, one_mul, riemannW_apply, h.init_u x, h.init_τ x, M₀, repairedM0_apply]
    linarith
  have hV0 : ∀ x, V (x, 0) ≤ 0 := fun x ↦ by
    have hu := (abs_le.mp (hinit.abs_u₀_le x)).1
    have hφ := hphi0_le x
    simp only [V, hE0, one_mul, riemannZ_apply, h.init_u x, h.init_τ x, M₀, repairedM0_apply]
    linarith
  have hU_ineq : ∀ t₁ ∈ Ico 0 T, ∀ γ_f : ℝ → ℝ,
      ContinuousOn γ_f (Icc 0 t₁) →
      (∀ t ∈ Icc 0 t₁, HasDerivWithinAt γ_f (soundSpeed K γ (τ (γ_f t, t))) (Icc 0 t₁) t) →
      ∀ t ∈ Ioc 0 t₁, ∃ d,
        HasDerivWithinAt (fun s ↦ U (γ_f s, s)) d (Icc 0 t₁) t ∧ d ≤ b t * V (γ_f t, t) := by
    intro t₁ ht₁ γ_f _ hγ_deriv t ht
    have hsub : Icc 0 t₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht₁.2⟩
    have ht_icc : t ∈ Icc 0 t₁ := Ioc_subset_Icc_self ht
    have ht_ico : t ∈ Ico 0 T := hsub ht_icc
    have hw_d := hasDerivWithinAt_comp_curve_strip h.contDiffOn_riemannW hsub ht_icc
      (hγ_deriv t ht_icc)
    rw [h.riemannW_transport hK hγ ht_ico] at hw_d
    have hw_sub : HasDerivWithinAt (fun s ↦ riemannW K γ τ u (γ_f s, s) - M₀)
        (-b t * (riemannZ K γ τ u (γ_f t, t) + riemannW K γ τ u (γ_f t, t))) (Icc 0 t₁) t := by
      simpa only [b, sub_zero, neg_mul] using hw_d.sub_const M₀
    have hprod := (hE_deriv t (hsub_open ht_ico)).hasDerivWithinAt.fun_mul hw_sub
    refine ⟨b t * V (γ_f t, t), hprod.congr_deriv ?_, le_rfl⟩
    simp only [V]; ring
  have hV_ineq : ∀ t₁ ∈ Ico 0 T, ∀ γ_b : ℝ → ℝ,
      ContinuousOn γ_b (Icc 0 t₁) →
      (∀ t ∈ Icc 0 t₁, HasDerivWithinAt γ_b (-soundSpeed K γ (τ (γ_b t, t))) (Icc 0 t₁) t) →
      ∀ t ∈ Ioc 0 t₁, ∃ d,
        HasDerivWithinAt (fun s ↦ V (γ_b s, s)) d (Icc 0 t₁) t ∧ d ≤ b t * U (γ_b t, t) := by
    intro t₁ ht₁ γ_b _ hγ_deriv t ht
    have hsub : Icc 0 t₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht₁.2⟩
    have ht_icc : t ∈ Icc 0 t₁ := Ioc_subset_Icc_self ht
    have ht_ico : t ∈ Ico 0 T := hsub ht_icc
    have hz_d := hasDerivWithinAt_comp_curve_strip h.contDiffOn_riemannZ hsub ht_icc
      (hγ_deriv t ht_icc)
    have hz_d' : HasDerivWithinAt (fun s ↦ riemannZ K γ τ u (γ_b s, s))
        (-b t * (riemannZ K γ τ u (γ_b t, t) + riemannW K γ τ u (γ_b t, t))) (Icc 0 t₁) t := by
      refine hz_d.congr_deriv ?_
      simp only [b]; linarith [h.riemannZ_transport hK hγ (x := γ_b t) ht_ico]
    have hz_sub : HasDerivWithinAt (fun s ↦ -riemannZ K γ τ u (γ_b s, s) - M₀)
        (b t * (riemannZ K γ τ u (γ_b t, t) + riemannW K γ τ u (γ_b t, t))) (Icc 0 t₁) t := by
      simpa only [neg_neg, neg_mul, sub_zero] using hz_d'.fun_neg.sub_const M₀
    have hprod := (hE_deriv t (hsub_open ht_ico)).hasDerivWithinAt.fun_mul hz_sub
    refine ⟨b t * U (γ_b t, t), hprod.congr_deriv ?_, le_rfl⟩
    simp only [U]; ring
  have hUV := hyperbolic_nonpos_of_le hK hγ h hU_cont hV_cont hb_cont hb_nonneg
    hU0 hV0 hU_ineq hV_ineq
  intro x t ht
  obtain ⟨hU_le, hV_le⟩ := hUV x t ht
  have hw_le : riemannW K γ τ u (x, t) - M₀ ≤ 0 :=
    nonpos_of_mul_nonpos_right hU_le (Real.exp_pos _)
  have hz_le : -riemannZ K γ τ u (x, t) - M₀ ≤ 0 :=
    nonpos_of_mul_nonpos_right hV_le (Real.exp_pos _)
  exact ⟨by linarith, by linarith⟩

/-- Uniform a priori bounds `|u| ≤ Ctilde`, `Ctilde⁻¹ ≤ τ`, and `φ(τ) ≤ M₀` on `ℝ × [0, T)`. -/
theorem lem1_1_uniform_bound {K γ α lam T C₀ Ctilde : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hα : 0 ≤ α)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (hinit : InitBound17 C₀ τ₀ u₀)
    (hCt : repairedC0Tilde K γ C₀ ≤ Ctilde) :
    0 < Ctilde ∧ ∀ x, ∀ t ∈ Ico 0 T,
      |u (x, t)| ≤ Ctilde ∧ Ctilde⁻¹ ≤ τ (x, t) ∧
      phiFun K γ (τ (x, t)) ≤ repairedM0 K γ C₀ := by
  have hCt_pos : 0 < Ctilde := lt_of_lt_of_le (repairedC0Tilde_pos hK hγ hinit.pos_C₀) hCt
  have hM0_le : repairedM0 K γ C₀ ≤ Ctilde := (le_max_left _ _).trans hCt
  have hpow_le : (kTau K γ)⁻¹ * (repairedM0 K γ C₀) ^ (2 / (γ - 1)) ≤ Ctilde :=
    (le_max_right _ _).trans hCt
  have hrb := lem1_1_riemann_bounds hK hγ hα h hinit
  refine ⟨hCt_pos, fun x t ht ↦ ?_⟩
  obtain ⟨hw, hz⟩ := hrb x t ht
  rw [riemannW_apply] at hw
  rw [riemannZ_apply] at hz
  have hτ_pos : 0 < τ (x, t) := h.pos_τ x t ht
  have hφ_pos : 0 < phiFun K γ (τ (x, t)) := phiFun_pos hK hγ hτ_pos
  have hu_abs : |u (x, t)| ≤ Ctilde := abs_le.mpr ⟨by linarith, by linarith⟩
  have hφ_le : phiFun K γ (τ (x, t)) ≤ repairedM0 K γ C₀ := by linarith
  have hτ_ge : Ctilde⁻¹ ≤ τ (x, t) := by
    have hkt_pos : 0 < kTau K γ := kTau_pos hK hγ
    have hφ_pow_le : (phiFun K γ (τ (x, t))) ^ (2 / (γ - 1)) ≤
        (repairedM0 K γ C₀) ^ (2 / (γ - 1)) :=
      Real.rpow_le_rpow hφ_pos.le hφ_le (div_nonneg two_pos.le (by linarith))
    have hprod_pos : 0 < (kTau K γ)⁻¹ * (phiFun K γ (τ (x, t))) ^ (2 / (γ - 1)) :=
      mul_pos (inv_pos.mpr hkt_pos) (Real.rpow_pos_of_pos hφ_pos _)
    have hinv_le := inv_anti₀ hprod_pos
      ((mul_le_mul_of_nonneg_left hφ_pow_le (inv_pos.mpr hkt_pos).le).trans hpow_le)
    have hτ_eq : τ (x, t) = ((kTau K γ)⁻¹ * (phiFun K γ (τ (x, t))) ^ (2 / (γ - 1)))⁻¹ := by
      conv_lhs => rw [tau_eq_kTau_mul_phi_rpow hK hγ hτ_pos]
      rw [mul_inv, inv_inv, Real.rpow_neg hφ_pos.le]
    rwa [← hτ_eq] at hinv_le
  exact ⟨hu_abs, hτ_ge, hφ_le⟩

/-- Strict-threshold version of the uniform a priori bounds for `C̃₀ < Ctilde`. -/
theorem lem1_1_uniform_bound_strict {K γ α lam T C₀ Ctilde : ℝ} {τ₀ u₀ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hK : 0 < K) (hγ : 1 < γ) (hα : 0 ≤ α)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (hinit : InitBound17 C₀ τ₀ u₀)
    (hCt : repairedC0Tilde K γ C₀ < Ctilde) :
    0 < Ctilde ∧ ∀ x, ∀ t ∈ Ico 0 T,
      |u (x, t)| ≤ Ctilde ∧ Ctilde⁻¹ ≤ τ (x, t) ∧
      phiFun K γ (τ (x, t)) ≤ repairedM0 K γ C₀ :=
  lem1_1_uniform_bound hK hγ hα h hinit hCt.le

/-! ### Section 2: Characteristic derivative equations for `(w_x, z_x)` -/

/-- Forward characteristic derivative equation for `w_x`. -/
theorem lem6_1_fwd {K γ α lam T t₁ : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ} {γ_f : ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (ht₁ : t₁ ∈ Ico 0 T) (hγ_cont : ContinuousOn γ_f (Icc 0 t₁))
    (hγ_deriv : ∀ t ∈ Icc 0 t₁,
      HasDerivWithinAt γ_f (soundSpeed K γ (τ (γ_f t, t))) (Icc 0 t₁) t) :
    ∀ t ∈ Icc 0 t₁, HasDerivWithinAt (fun s ↦ px (riemannW K γ τ u) (γ_f s) s)
      (-(damping α lam t / 2) *
          (px (riemannW K γ τ u) (γ_f t) t + px (riemannZ K γ τ u) (γ_f t) t) +
        kD K γ (phiFun K γ (τ (γ_f t, t))) *
          (px (riemannW K γ τ u) (γ_f t) t * px (riemannZ K γ τ u) (γ_f t) t -
            (px (riemannW K γ τ u) (γ_f t) t) ^ 2)) (Icc 0 t₁) t := by
  obtain ⟨Cmax, hC, hbdd⟩ := h.exists_soundSpeed_bound hK hγ ht₁
  have hv_bdd : ∀ x, ∀ t ∈ Icc 0 t₁, |soundSpeed K γ (τ (x, t))| ≤ Cmax := fun x t ht ↦ by
    rw [abs_of_pos (soundSpeed_pos hK hγ (h.pos_τ x t ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩))]
    exact hbdd x t ht
  have hd := hasDerivWithinAt_px_along_char h.contDiffOn_soundSpeed h.contDiffOn_riemannW
    (contDiffOn_riemann_rhs h) ht₁ hC.le hv_bdd
    (fun x t ht ↦ h.riemannW_transport hK hγ ht) hγ_cont hγ_deriv
  intro t ht
  have ht_ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
  refine (hd t ht).congr_deriv ?_
  rw [px_riemann_rhs h ht_ico, h.px_soundSpeed hK hγ ht_ico]
  ring

/-- Backward characteristic derivative equation for `z_x`. -/
theorem lem6_1_bwd {K γ α lam T t₁ : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ} {γ_b : ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (ht₁ : t₁ ∈ Ico 0 T) (hγ_cont : ContinuousOn γ_b (Icc 0 t₁))
    (hγ_deriv : ∀ t ∈ Icc 0 t₁,
      HasDerivWithinAt γ_b (-soundSpeed K γ (τ (γ_b t, t))) (Icc 0 t₁) t) :
    ∀ t ∈ Icc 0 t₁, HasDerivWithinAt (fun s ↦ px (riemannZ K γ τ u) (γ_b s) s)
      (-(damping α lam t / 2) *
          (px (riemannW K γ τ u) (γ_b t) t + px (riemannZ K γ τ u) (γ_b t) t) +
        kD K γ (phiFun K γ (τ (γ_b t, t))) *
          (px (riemannW K γ τ u) (γ_b t) t * px (riemannZ K γ τ u) (γ_b t) t -
            (px (riemannZ K γ τ u) (γ_b t) t) ^ 2)) (Icc 0 t₁) t := by
  obtain ⟨Cmax, hC, hbdd⟩ := h.exists_soundSpeed_bound hK hγ ht₁
  have hv_bdd : ∀ x, ∀ t ∈ Icc 0 t₁, |-soundSpeed K γ (τ (x, t))| ≤ Cmax := fun x t ht ↦ by
    rw [abs_neg,
      abs_of_pos (soundSpeed_pos hK hγ (h.pos_τ x t ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩))]
    exact hbdd x t ht
  have heq : ∀ x, ∀ t ∈ Ico 0 T,
      pt (riemannZ K γ τ u) x t + (-soundSpeed K γ (τ (x, t))) * px (riemannZ K γ τ u) x t =
        -(damping α lam t / 2) * (riemannZ K γ τ u (x, t) + riemannW K γ τ u (x, t)) :=
    fun x t ht ↦ by linarith [h.riemannZ_transport hK hγ (x := x) ht]
  have hd := hasDerivWithinAt_px_along_char h.contDiffOn_soundSpeed.neg h.contDiffOn_riemannZ
    (contDiffOn_riemann_rhs h) ht₁ hC.le hv_bdd heq hγ_cont hγ_deriv
  intro t ht
  have ht_ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
  have hpx_neg : px (fun p ↦ -soundSpeed K γ (τ p)) (γ_b t) t =
      -px (fun p ↦ soundSpeed K γ (τ p)) (γ_b t) t := by
    rw [px_def]
    exact (contDiffOn_strip_hasDerivAt_px h.contDiffOn_soundSpeed (x := γ_b t) ht_ico).neg.deriv
  refine (hd t ht).congr_deriv ?_
  rw [px_riemann_rhs h ht_ico, hpx_neg, h.px_soundSpeed hK hγ ht_ico]
  ring

/-- Commuted form of `lem6_1_bwd` matching the `(A, B) ↦ (z_x, w_x)` signature of helpers. -/
private lemma lem6_1_bwd_sym {K γ α lam T t₁ : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    {γ_b : ℝ → ℝ} (hK : 0 < K) (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (ht₁ : t₁ ∈ Ico 0 T) (hγ_cont : ContinuousOn γ_b (Icc 0 t₁))
    (hγ_deriv : ∀ t ∈ Icc 0 t₁,
      HasDerivWithinAt γ_b (-soundSpeed K γ (τ (γ_b t, t))) (Icc 0 t₁) t) :
    ∀ t ∈ Icc 0 t₁, HasDerivWithinAt (fun s ↦ px (riemannZ K γ τ u) (γ_b s) s)
      (-(damping α lam t / 2) *
          (px (riemannZ K γ τ u) (γ_b t) t + px (riemannW K γ τ u) (γ_b t) t) +
        kD K γ (phiFun K γ (τ (γ_b t, t))) *
          (px (riemannZ K γ τ u) (γ_b t) t * px (riemannW K γ τ u) (γ_b t) t -
            (px (riemannZ K γ τ u) (γ_b t) t) ^ 2)) (Icc 0 t₁) t := fun t ht ↦
  (lem6_1_bwd hK hγ h ht₁ hγ_cont hγ_deriv t ht).congr_deriv (by ring)

/-! ### Section 3: Weighted characteristic derivatives of `√c w_x` and `√c z_x` -/

/-- Unified product-rule identity for `(√(c(τ)) * A)'` along a characteristic where `τ' = B`. -/
private lemma hasDerivWithinAt_sqrt_soundSpeed_mul {K γ α lam t₁ t : ℝ}
    {τc A B : ℝ → ℝ} (hK : 0 < K) (hγ : 1 < γ)
    (hτ_deriv : HasDerivWithinAt τc (B t) (Icc 0 t₁) t)
    (hA_deriv : HasDerivWithinAt A
      (-(damping α lam t / 2) * (A t + B t) +
        kD K γ (phiFun K γ (τc t)) * (A t * B t - (A t) ^ 2)) (Icc 0 t₁) t)
    (hτ_pos : 0 < τc t) :
    HasDerivWithinAt (fun s ↦ Real.sqrt (soundSpeed K γ (τc s)) * A s)
      (-(damping α lam t / 2) * Real.sqrt (soundSpeed K γ (τc t)) * (B t + A t) -
        Real.sqrt (soundSpeed K γ (τc t)) * kD K γ (phiFun K γ (τc t)) * (A t) ^ 2)
      (Icc 0 t₁) t := by
  have hc_pos : 0 < soundSpeed K γ (τc t) := soundSpeed_pos hK hγ hτ_pos
  have hsq_pos : 0 < Real.sqrt (soundSpeed K γ (τc t)) := Real.sqrt_pos.mpr hc_pos
  have hc_deriv : HasDerivWithinAt (fun s ↦ soundSpeed K γ (τc s))
      (-2 * soundSpeed K γ (τc t) * kD K γ (phiFun K γ (τc t)) * B t) (Icc 0 t₁) t :=
    (hasDerivAt_soundSpeed hK hγ hτ_pos).comp_hasDerivWithinAt t hτ_deriv
  have hsqrt_deriv : HasDerivWithinAt (fun s ↦ Real.sqrt (soundSpeed K γ (τc s)))
      (-Real.sqrt (soundSpeed K γ (τc t)) * kD K γ (phiFun K γ (τc t)) * B t) (Icc 0 t₁) t := by
    have hd := (Real.hasDerivAt_sqrt hc_pos.ne').comp_hasDerivWithinAt t hc_deriv
    refine hd.congr_deriv ?_
    field_simp [hsq_pos.ne']
    rw [Real.sq_sqrt hc_pos.le]
  exact (hsqrt_deriv.fun_mul hA_deriv).congr_deriv (by ring)

/-- Forward characteristic derivative of `√(c(τ)) w_x`. -/
theorem step1_sqrt_soundSpeed_wx {K γ α lam T t₁ : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    {γ_f : ℝ → ℝ} (hK : 0 < K) (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (ht₁ : t₁ ∈ Ico 0 T) (hγ_cont : ContinuousOn γ_f (Icc 0 t₁))
    (hγ_deriv : ∀ t ∈ Icc 0 t₁,
      HasDerivWithinAt γ_f (soundSpeed K γ (τ (γ_f t, t))) (Icc 0 t₁) t) :
    ∀ t ∈ Icc 0 t₁,
      HasDerivWithinAt
        (fun s ↦ Real.sqrt (soundSpeed K γ (τ (γ_f s, s))) *
          px (riemannW K γ τ u) (γ_f s) s)
        (-(damping α lam t / 2) * Real.sqrt (soundSpeed K γ (τ (γ_f t, t))) *
            (px (riemannZ K γ τ u) (γ_f t) t + px (riemannW K γ τ u) (γ_f t) t) -
          Real.sqrt (soundSpeed K γ (τ (γ_f t, t))) *
            kD K γ (phiFun K γ (τ (γ_f t, t))) *
            (px (riemannW K γ τ u) (γ_f t) t) ^ 2) (Icc 0 t₁) t := by
  have hsub : Icc 0 t₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht₁.2⟩
  have hwx := lem6_1_fwd hK hγ h ht₁ hγ_cont hγ_deriv
  intro t ht
  have ht_ico : t ∈ Ico 0 T := hsub ht
  have hτ_d := hasDerivWithinAt_comp_curve_strip h.contDiff_τ hsub ht (hγ_deriv t ht)
  rw [h.tau_fwd_eq hγ ht_ico] at hτ_d
  exact hasDerivWithinAt_sqrt_soundSpeed_mul hK hγ hτ_d (hwx t ht) (h.pos_τ (γ_f t) t ht_ico)

/-- Backward characteristic derivative of `√(c(τ)) z_x`. -/
theorem step1_sqrt_soundSpeed_zx {K γ α lam T t₁ : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    {γ_b : ℝ → ℝ} (hK : 0 < K) (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (ht₁ : t₁ ∈ Ico 0 T) (hγ_cont : ContinuousOn γ_b (Icc 0 t₁))
    (hγ_deriv : ∀ t ∈ Icc 0 t₁,
      HasDerivWithinAt γ_b (-soundSpeed K γ (τ (γ_b t, t))) (Icc 0 t₁) t) :
    ∀ t ∈ Icc 0 t₁,
      HasDerivWithinAt
        (fun s ↦ Real.sqrt (soundSpeed K γ (τ (γ_b s, s))) *
          px (riemannZ K γ τ u) (γ_b s) s)
        (-(damping α lam t / 2) * Real.sqrt (soundSpeed K γ (τ (γ_b t, t))) *
            (px (riemannZ K γ τ u) (γ_b t) t + px (riemannW K γ τ u) (γ_b t) t) -
          Real.sqrt (soundSpeed K γ (τ (γ_b t, t))) *
            kD K γ (phiFun K γ (τ (γ_b t, t))) *
            (px (riemannZ K γ τ u) (γ_b t) t) ^ 2) (Icc 0 t₁) t := by
  have hsub : Icc 0 t₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht₁.2⟩
  have hzx := lem6_1_bwd_sym hK hγ h ht₁ hγ_cont hγ_deriv
  intro t ht
  have ht_ico : t ∈ Ico 0 T := hsub ht
  have hτ_d : HasDerivWithinAt (fun s ↦ τ (γ_b s, s)) (px (riemannW K γ τ u) (γ_b t) t)
      (Icc 0 t₁) t := by
    have hd := hasDerivWithinAt_comp_curve_strip h.contDiff_τ hsub ht (hγ_deriv t ht)
    exact hd.congr_deriv (by linarith [h.tau_bwd_eq hγ (x := γ_b t) ht_ico])
  exact (hasDerivWithinAt_sqrt_soundSpeed_mul hK hγ hτ_d (hzx t ht)
    (h.pos_τ (γ_b t) t ht_ico)).congr_deriv (by ring)

/-! ### Section 4: Repaired characteristic Riccati equations for `γ ≠ 3` -/

/-- Integrating factor `exp(α(3γ - 1) / (2(γ - 3)(1 - λ)) * (1 + t)^(1 - λ))` for
`γ ≠ 3, λ ≠ 1`. -/
noncomputable def riccatiExp (γ α lam t : ℝ) : ℝ :=
  Real.exp ((α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) * (1 + t) ^ (1 - lam))

theorem riccatiExp_def (γ α lam : ℝ) :
    riccatiExp γ α lam =
      fun t ↦ Real.exp ((α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) * (1 + t) ^ (1 - lam)) := by
  rfl

@[simp]
theorem riccatiExp_apply (γ α lam t : ℝ) :
    riccatiExp γ α lam t =
      Real.exp ((α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) * (1 + t) ^ (1 - lam)) := by rfl

theorem riccatiExp_pos (γ α lam t : ℝ) : 0 < riccatiExp γ α lam t := Real.exp_pos _

/-- Forward Riccati variable `y` for `γ ≠ 3, λ ≠ 1`. -/
noncomputable def riccatiY (K γ α lam : ℝ) (τ u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  (phiFun K γ (τ (x, t)) ^ ((γ + 1) / (2 * (γ - 1))) * px (riemannW K γ τ u) x t -
      (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
        phiFun K γ (τ (x, t)) ^ ((γ - 3) / (2 * (γ - 1)))) *
    riccatiExp γ α lam t

theorem riccatiY_def (K γ α lam : ℝ) (τ u : ℝ × ℝ → ℝ) :
    riccatiY K γ α lam τ u = fun x t ↦
      (phiFun K γ (τ (x, t)) ^ ((γ + 1) / (2 * (γ - 1))) * px (riemannW K γ τ u) x t -
          (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
            phiFun K γ (τ (x, t)) ^ ((γ - 3) / (2 * (γ - 1)))) *
        riccatiExp γ α lam t := by rfl

@[simp]
theorem riccatiY_apply (K γ α lam : ℝ) (τ u : ℝ × ℝ → ℝ) (x t : ℝ) :
    riccatiY K γ α lam τ u x t =
      (phiFun K γ (τ (x, t)) ^ ((γ + 1) / (2 * (γ - 1))) * px (riemannW K γ τ u) x t -
          (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
            phiFun K γ (τ (x, t)) ^ ((γ - 3) / (2 * (γ - 1)))) *
        riccatiExp γ α lam t := by rfl

/-- Backward Riccati variable `q` for `γ ≠ 3, λ ≠ 1`. -/
noncomputable def riccatiQ (K γ α lam : ℝ) (τ u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  (phiFun K γ (τ (x, t)) ^ ((γ + 1) / (2 * (γ - 1))) * px (riemannZ K γ τ u) x t -
      (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
        phiFun K γ (τ (x, t)) ^ ((γ - 3) / (2 * (γ - 1)))) *
    riccatiExp γ α lam t

theorem riccatiQ_def (K γ α lam : ℝ) (τ u : ℝ × ℝ → ℝ) :
    riccatiQ K γ α lam τ u = fun x t ↦
      (phiFun K γ (τ (x, t)) ^ ((γ + 1) / (2 * (γ - 1))) * px (riemannZ K γ τ u) x t -
          (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
            phiFun K γ (τ (x, t)) ^ ((γ - 3) / (2 * (γ - 1)))) *
        riccatiExp γ α lam t := by rfl

@[simp]
theorem riccatiQ_apply (K γ α lam : ℝ) (τ u : ℝ × ℝ → ℝ) (x t : ℝ) :
    riccatiQ K γ α lam τ u x t =
      (phiFun K γ (τ (x, t)) ^ ((γ + 1) / (2 * (γ - 1))) * px (riemannZ K γ τ u) x t -
          (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
            phiFun K γ (τ (x, t)) ^ ((γ - 3) / (2 * (γ - 1)))) *
        riccatiExp γ α lam t := by rfl

/-- Quadratic Riccati coefficient `a₂` for `γ ≠ 3, λ ≠ 1`. -/
noncomputable def riccatiA2 (K γ α lam φ t : ℝ) : ℝ :=
  (kC K γ * (γ + 1)) / (2 * (γ - 1)) * φ ^ (-((γ - 3) / (2 * (γ - 1)))) *
    (riccatiExp γ α lam t)⁻¹

theorem riccatiA2_def (K γ α lam : ℝ) :
    riccatiA2 K γ α lam = fun φ t ↦
      (kC K γ * (γ + 1)) / (2 * (γ - 1)) * φ ^ (-((γ - 3) / (2 * (γ - 1)))) *
        (riccatiExp γ α lam t)⁻¹ := by rfl

@[simp]
theorem riccatiA2_apply (K γ α lam φ t : ℝ) :
    riccatiA2 K γ α lam φ t =
      (kC K γ * (γ + 1)) / (2 * (γ - 1)) * φ ^ (-((γ - 3) / (2 * (γ - 1)))) *
        (riccatiExp γ α lam t)⁻¹ := by rfl

theorem riccatiA2_pos {K γ α lam φ t : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hφ : 0 < φ) :
    0 < riccatiA2 K γ α lam φ t := by
  rw [riccatiA2_apply]
  have h1 : 0 < (kC K γ * (γ + 1)) / (2 * (γ - 1)) :=
    div_pos (mul_pos (kC_pos hK hγ) (by linarith)) (by linarith)
  exact mul_pos (mul_pos h1 (Real.rpow_pos_of_pos hφ _)) (inv_pos.mpr (riccatiExp_pos γ α lam t))

/-- Source Riccati coefficient `a₀` for `γ ≠ 3, λ ≠ 1`. -/
noncomputable def riccatiA0 (K γ α lam φ t : ℝ) : ℝ :=
  (lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) - α ^ 2 * (γ - 1) ^ 2) /
      (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ (2 * lam)) *
    φ ^ ((γ - 3) / (2 * (γ - 1))) * riccatiExp γ α lam t

theorem riccatiA0_def (K γ α lam : ℝ) :
    riccatiA0 K γ α lam = fun φ t ↦
      (lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) - α ^ 2 * (γ - 1) ^ 2) /
          (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ (2 * lam)) *
        φ ^ ((γ - 3) / (2 * (γ - 1))) * riccatiExp γ α lam t := by rfl

@[simp]
theorem riccatiA0_apply (K γ α lam φ t : ℝ) :
    riccatiA0 K γ α lam φ t =
      (lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) - α ^ 2 * (γ - 1) ^ 2) /
          (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ (2 * lam)) *
        φ ^ ((γ - 3) / (2 * (γ - 1))) * riccatiExp γ α lam t := by rfl

/-- Integrating factor `(1 + t)^(α(3γ - 1)/(2(γ - 3)))` for the critical damping case `λ = 1`. -/
noncomputable def riccatiExpOne (γ α t : ℝ) : ℝ :=
  (1 + t) ^ (α * (3 * γ - 1) / (2 * (γ - 3)))

theorem riccatiExpOne_def (γ α : ℝ) :
    riccatiExpOne γ α = fun t ↦ (1 + t) ^ (α * (3 * γ - 1) / (2 * (γ - 3))) := by rfl

@[simp]
theorem riccatiExpOne_apply (γ α t : ℝ) :
    riccatiExpOne γ α t = (1 + t) ^ (α * (3 * γ - 1) / (2 * (γ - 3))) := by rfl

theorem riccatiExpOne_pos {γ α t : ℝ} (ht : 0 ≤ t) : 0 < riccatiExpOne γ α t := by
  rw [riccatiExpOne_apply]; exact Real.rpow_pos_of_pos (by linarith) _

/-- Forward Riccati variable for `γ ≠ 3, λ = 1`. -/
noncomputable def riccatiYOne (K γ α : ℝ) (τ u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  (phiFun K γ (τ (x, t)) ^ ((γ + 1) / (2 * (γ - 1))) * px (riemannW K γ τ u) x t -
      (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t)) *
        phiFun K γ (τ (x, t)) ^ ((γ - 3) / (2 * (γ - 1)))) *
    riccatiExpOne γ α t

theorem riccatiYOne_def (K γ α : ℝ) (τ u : ℝ × ℝ → ℝ) :
    riccatiYOne K γ α τ u = fun x t ↦
      (phiFun K γ (τ (x, t)) ^ ((γ + 1) / (2 * (γ - 1))) * px (riemannW K γ τ u) x t -
          (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t)) *
            phiFun K γ (τ (x, t)) ^ ((γ - 3) / (2 * (γ - 1)))) *
        riccatiExpOne γ α t := by rfl

@[simp]
theorem riccatiYOne_apply (K γ α : ℝ) (τ u : ℝ × ℝ → ℝ) (x t : ℝ) :
    riccatiYOne K γ α τ u x t =
      (phiFun K γ (τ (x, t)) ^ ((γ + 1) / (2 * (γ - 1))) * px (riemannW K γ τ u) x t -
          (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t)) *
            phiFun K γ (τ (x, t)) ^ ((γ - 3) / (2 * (γ - 1)))) *
        riccatiExpOne γ α t := by rfl

/-- Backward Riccati variable for `γ ≠ 3, λ = 1`. -/
noncomputable def riccatiQOne (K γ α : ℝ) (τ u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  (phiFun K γ (τ (x, t)) ^ ((γ + 1) / (2 * (γ - 1))) * px (riemannZ K γ τ u) x t -
      (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t)) *
        phiFun K γ (τ (x, t)) ^ ((γ - 3) / (2 * (γ - 1)))) *
    riccatiExpOne γ α t

theorem riccatiQOne_def (K γ α : ℝ) (τ u : ℝ × ℝ → ℝ) :
    riccatiQOne K γ α τ u = fun x t ↦
      (phiFun K γ (τ (x, t)) ^ ((γ + 1) / (2 * (γ - 1))) * px (riemannZ K γ τ u) x t -
          (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t)) *
            phiFun K γ (τ (x, t)) ^ ((γ - 3) / (2 * (γ - 1)))) *
        riccatiExpOne γ α t := by rfl

@[simp]
theorem riccatiQOne_apply (K γ α : ℝ) (τ u : ℝ × ℝ → ℝ) (x t : ℝ) :
    riccatiQOne K γ α τ u x t =
      (phiFun K γ (τ (x, t)) ^ ((γ + 1) / (2 * (γ - 1))) * px (riemannZ K γ τ u) x t -
          (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t)) *
            phiFun K γ (τ (x, t)) ^ ((γ - 3) / (2 * (γ - 1)))) *
        riccatiExpOne γ α t := by rfl

/-- Quadratic Riccati coefficient for `γ ≠ 3, λ = 1`. -/
noncomputable def riccatiA2One (K γ α φ t : ℝ) : ℝ :=
  (kC K γ * (γ + 1)) / (2 * (γ - 1)) * φ ^ (-((γ - 3) / (2 * (γ - 1)))) *
    (riccatiExpOne γ α t)⁻¹

theorem riccatiA2One_def (K γ α : ℝ) :
    riccatiA2One K γ α = fun φ t ↦
      (kC K γ * (γ + 1)) / (2 * (γ - 1)) * φ ^ (-((γ - 3) / (2 * (γ - 1)))) *
        (riccatiExpOne γ α t)⁻¹ := by rfl

@[simp]
theorem riccatiA2One_apply (K γ α φ t : ℝ) :
    riccatiA2One K γ α φ t =
      (kC K γ * (γ + 1)) / (2 * (γ - 1)) * φ ^ (-((γ - 3) / (2 * (γ - 1)))) *
        (riccatiExpOne γ α t)⁻¹ := by rfl

theorem riccatiA2One_pos {K γ α φ t : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hφ : 0 < φ) (ht : 0 ≤ t) :
    0 < riccatiA2One K γ α φ t := by
  rw [riccatiA2One_apply]
  have h1 : 0 < (kC K γ * (γ + 1)) / (2 * (γ - 1)) :=
    div_pos (mul_pos (kC_pos hK hγ) (by linarith)) (by linarith)
  exact mul_pos (mul_pos h1 (Real.rpow_pos_of_pos hφ _)) (inv_pos.mpr (riccatiExpOne_pos ht))

/-- Source Riccati coefficient for `γ ≠ 3, λ = 1`. -/
noncomputable def riccatiA0One (K γ α φ t : ℝ) : ℝ :=
  (α * (γ - 1) * (γ - 3) - α ^ 2 * (γ - 1) ^ 2) /
      (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ 2) *
    φ ^ ((γ - 3) / (2 * (γ - 1))) * riccatiExpOne γ α t

theorem riccatiA0One_def (K γ α : ℝ) :
    riccatiA0One K γ α = fun φ t ↦
      (α * (γ - 1) * (γ - 3) - α ^ 2 * (γ - 1) ^ 2) /
          (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ 2) *
        φ ^ ((γ - 3) / (2 * (γ - 1))) * riccatiExpOne γ α t := by rfl

@[simp]
theorem riccatiA0One_apply (K γ α φ t : ℝ) :
    riccatiA0One K γ α φ t =
      (α * (γ - 1) * (γ - 3) - α ^ 2 * (γ - 1) ^ 2) /
          (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ 2) *
        φ ^ ((γ - 3) / (2 * (γ - 1))) * riccatiExpOne γ α t := by rfl

/-- Unified characteristic Riccati identity for `γ ≠ 3` with an arbitrary positive integrating
factor `E` satisfying `E' = (α(3γ - 1) / (2(γ - 3)(1 + t)^λ)) E`. -/
private lemma hasDerivWithinAt_riccati_general {K γ α lam t₁ t : ℝ} {φ A B E : ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hγ3 : γ ≠ 3) (ht0 : 0 ≤ t)
    (hφ_deriv : HasDerivWithinAt φ
      (-kC K γ * (φ t) ^ ((γ + 1) / (γ - 1)) * B t) (Icc 0 t₁) t)
    (hA_deriv : HasDerivWithinAt A
      (-(damping α lam t / 2) * (A t + B t) +
        kD K γ (φ t) * (A t * B t - (A t) ^ 2)) (Icc 0 t₁) t)
    (hE_deriv : HasDerivWithinAt E
      ((α * (3 * γ - 1) / (2 * (γ - 3) * (1 + t) ^ lam)) * E t) (Icc 0 t₁) t)
    (hφ_pos : 0 < φ t) (hE_pos : 0 < E t) :
    let Y : ℝ → ℝ := fun s ↦
      (φ s ^ ((γ + 1) / (2 * (γ - 1))) * A s -
        (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + s) ^ lam) *
          φ s ^ ((γ - 3) / (2 * (γ - 1)))) * E s
    HasDerivWithinAt Y
      ((lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) - α ^ 2 * (γ - 1) ^ 2) /
          (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ (2 * lam)) *
          (φ t) ^ ((γ - 3) / (2 * (γ - 1))) * E t -
        (kC K γ * (γ + 1)) / (2 * (γ - 1)) * (φ t) ^ (-((γ - 3) / (2 * (γ - 1)))) * (E t)⁻¹ *
          (Y t) ^ 2) (Icc 0 t₁) t := by
  intro Y
  set p : ℝ := (γ + 1) / (2 * (γ - 1))
  set q : ℝ := (γ - 3) / (2 * (γ - 1))
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hγ3' : γ - 3 ≠ 0 := sub_ne_zero.mpr hγ3
  have h1t_pos : 0 < 1 + t := by linarith
  have hL_pos : 0 < (1 + t) ^ lam := Real.rpow_pos_of_pos h1t_pos lam
  have hkc_pos : 0 < kC K γ := kC_pos hK hγ
  have hφp_d : HasDerivWithinAt (fun s ↦ φ s ^ p)
      (p * (φ t) ^ (p - 1) * (-kC K γ * (φ t) ^ ((γ + 1) / (γ - 1)) * B t)) (Icc 0 t₁) t :=
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl hφ_pos.ne')).comp_hasDerivWithinAt t hφ_deriv
  have hφq_d : HasDerivWithinAt (fun s ↦ φ s ^ q)
      (q * (φ t) ^ (q - 1) * (-kC K γ * (φ t) ^ ((γ + 1) / (γ - 1)) * B t)) (Icc 0 t₁) t :=
    (Real.hasDerivAt_rpow_const (p := q) (Or.inl hφ_pos.ne')).comp_hasDerivWithinAt t hφ_deriv
  have hden_d : HasDerivWithinAt (fun s : ℝ ↦ kC K γ * (γ - 3) * (1 + s) ^ lam)
      (kC K γ * (γ - 3) * (lam * (1 + t) ^ (lam - 1))) (Icc 0 t₁) t :=
    ((hasDerivAt_one_add_rpow (r := lam) (by linarith)).const_mul _).hasDerivWithinAt
  have hden_ne : kC K γ * (γ - 3) * (1 + t) ^ lam ≠ 0 :=
    mul_ne_zero (mul_ne_zero hkc_pos.ne' hγ3') hL_pos.ne'
  have hD_d : HasDerivWithinAt (fun s : ℝ ↦ (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + s) ^ lam))
      (-((α * (γ - 1)) * (kC K γ * (γ - 3) * (lam * (1 + t) ^ (lam - 1)))) /
        (kC K γ * (γ - 3) * (1 + t) ^ lam) ^ 2) (Icc 0 t₁) t := by
    simpa [zero_mul, zero_sub] using
      (hasDerivWithinAt_const t (Icc 0 t₁) (α * (γ - 1))).fun_div hden_d hden_ne
  refine (((hφp_d.fun_mul hA_deriv).fun_sub (hD_d.fun_mul hφq_d)).fun_mul hE_deriv).congr_deriv ?_
  have hP_ne : (φ t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hφ_pos p).ne'
  have hQ_ne : (φ t) ^ q ≠ 0 := (Real.rpow_pos_of_pos hφ_pos q).ne'
  have h1 : p * (φ t) ^ (p - 1) * (-kC K γ * (φ t) ^ ((γ + 1) / (γ - 1)) * B t) =
      -p * kC K γ * (((φ t) ^ p) ^ 2 * ((φ t) ^ q)⁻¹) * B t := by
    have hpow : (φ t) ^ (p - 1) * (φ t) ^ ((γ + 1) / (γ - 1)) =
        ((φ t) ^ p) ^ 2 * ((φ t) ^ q)⁻¹ := by
      rw [← Real.rpow_add hφ_pos]
      have hexp : p - 1 + (γ + 1) / (γ - 1) = (p + p) + (-q) := by
        simp only [p, q]; field_simp [hγ1]; ring
      rw [hexp, Real.rpow_add hφ_pos, Real.rpow_add hφ_pos, Real.rpow_neg hφ_pos.le, sq]
    calc p * (φ t) ^ (p - 1) * (-kC K γ * (φ t) ^ ((γ + 1) / (γ - 1)) * B t)
        = -p * kC K γ * ((φ t) ^ (p - 1) * (φ t) ^ ((γ + 1) / (γ - 1))) * B t := by ring
      _ = -p * kC K γ * (((φ t) ^ p) ^ 2 * ((φ t) ^ q)⁻¹) * B t := by rw [hpow]
  have h2 : q * (φ t) ^ (q - 1) * (-kC K γ * (φ t) ^ ((γ + 1) / (γ - 1)) * B t) =
      -q * kC K γ * (φ t) ^ p * B t := by
    have hpow : (φ t) ^ (q - 1) * (φ t) ^ ((γ + 1) / (γ - 1)) = (φ t) ^ p := by
      rw [← Real.rpow_add hφ_pos]
      have hexp : q - 1 + (γ + 1) / (γ - 1) = p := by simp only [p, q]; field_simp [hγ1]; ring
      rw [hexp]
    calc q * (φ t) ^ (q - 1) * (-kC K γ * (φ t) ^ ((γ + 1) / (γ - 1)) * B t)
        = -q * kC K γ * ((φ t) ^ (q - 1) * (φ t) ^ ((γ + 1) / (γ - 1))) * B t := by ring
      _ = -q * kC K γ * (φ t) ^ p * B t := by rw [hpow]
  have h3 : (φ t) ^ (2 / (γ - 1)) = (φ t) ^ p * ((φ t) ^ q)⁻¹ := by
    have hexp : 2 / (γ - 1) = p + (-q) := by simp only [p, q]; field_simp [hγ1]; ring
    rw [hexp, Real.rpow_add hφ_pos, Real.rpow_neg hφ_pos.le]
  have h4 : (φ t) ^ (-q) = ((φ t) ^ q)⁻¹ := Real.rpow_neg hφ_pos.le q
  have h5 : (1 + t) ^ (lam - 1) = (1 + t) ^ lam * (1 + t)⁻¹ := by
    rw [Real.rpow_sub h1t_pos, Real.rpow_one, div_eq_mul_inv]
  have h6 : (1 + t) ^ (2 * lam) = ((1 + t) ^ lam) ^ 2 := by
    rw [mul_comm, Real.rpow_mul h1t_pos.le, Real.rpow_two]
  simp only [Y, damping_apply, kD_apply]
  rw [h1, h2, h3, h4, h5, h6]
  have hP_ne' : (φ t) ^ ((γ + 1) / (2 * (γ - 1))) ≠ 0 := hP_ne
  have hQ_ne' : (φ t) ^ ((γ - 3) / (2 * (γ - 1))) ≠ 0 := hQ_ne
  simp only [p, q]
  field_simp [hγ1, hγ3', hkc_pos.ne', hL_pos.ne', h1t_pos.ne', hP_ne', hQ_ne', hE_pos.ne']
  ring

/-- Derivative of `riccatiExp γ α lam` for `λ ≠ 1` at `t ≥ 0`. -/
private lemma hasDerivWithinAt_riccatiExp {γ α lam t₁ t : ℝ} (hlam : lam ≠ 1) (ht0 : 0 ≤ t) :
    HasDerivWithinAt (riccatiExp γ α lam)
      ((α * (3 * γ - 1) / (2 * (γ - 3) * (1 + t) ^ lam)) * riccatiExp γ α lam t)
      (Icc 0 t₁) t := by
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  have h1t : 0 < 1 + t := by linarith
  have hpow := (hasDerivAt_one_add_rpow (r := 1 - lam) (by linarith)).const_mul
    ((α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)))
  have hexp : HasDerivAt (riccatiExp γ α lam)
      (riccatiExp γ α lam t *
        ((α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) * ((1 - lam) * (1 + t) ^ (1 - lam - 1))))
      t := by
    simpa only [riccatiExp_def, riccatiExp_apply] using hpow.exp
  refine hexp.hasDerivWithinAt.congr_deriv ?_
  have hrpow : (1 + t) ^ (1 - lam - 1) = ((1 + t) ^ lam)⁻¹ := by
    rw [show 1 - lam - 1 = -lam by ring, Real.rpow_neg h1t.le]
  rw [hrpow]
  field_simp [h1lam, (Real.rpow_pos_of_pos h1t lam).ne']

/-- Derivative of `riccatiExpOne γ α` at `t ≥ 0`. -/
private lemma hasDerivWithinAt_riccatiExpOne {γ α t₁ t : ℝ} (ht0 : 0 ≤ t) :
    HasDerivWithinAt (riccatiExpOne γ α)
      ((α * (3 * γ - 1) / (2 * (γ - 3) * (1 + t) ^ (1 : ℝ))) * riccatiExpOne γ α t)
      (Icc 0 t₁) t := by
  have h1t : 0 < 1 + t := by linarith
  have hd : HasDerivAt (riccatiExpOne γ α)
      ((α * (3 * γ - 1) / (2 * (γ - 3))) *
        (1 + t) ^ (α * (3 * γ - 1) / (2 * (γ - 3)) - 1)) t := by
    simpa only [riccatiExpOne_def] using
      hasDerivAt_one_add_rpow (r := α * (3 * γ - 1) / (2 * (γ - 3))) (by linarith)
  refine hd.hasDerivWithinAt.congr_deriv ?_
  rw [riccatiExpOne_apply, Real.rpow_one, Real.rpow_sub h1t, Real.rpow_one,
    div_mul_eq_div_div (α * (3 * γ - 1)) (2 * (γ - 3)) (1 + t)]
  ring

/-- Forward characteristic Riccati equation `y' = a₀ - a₂ y²` for `γ ≠ 3, λ ≠ 1`. -/
theorem lem1_2_fwd {K γ α lam T t₁ : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ} {γ_f : ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hγ3 : γ ≠ 3) (hlam : lam ≠ 1)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (ht₁ : t₁ ∈ Ico 0 T)
    (hγ_cont : ContinuousOn γ_f (Icc 0 t₁))
    (hγ_deriv : ∀ t ∈ Icc 0 t₁,
      HasDerivWithinAt γ_f (soundSpeed K γ (τ (γ_f t, t))) (Icc 0 t₁) t) :
    ∀ t ∈ Icc 0 t₁, HasDerivWithinAt (fun s ↦ riccatiY K γ α lam τ u (γ_f s) s)
      (riccatiA0 K γ α lam (phiFun K γ (τ (γ_f t, t))) t -
        riccatiA2 K γ α lam (phiFun K γ (τ (γ_f t, t))) t *
          (riccatiY K γ α lam τ u (γ_f t) t) ^ 2) (Icc 0 t₁) t := by
  have hwx := lem6_1_fwd hK hγ h ht₁ hγ_cont hγ_deriv
  intro t ht
  have ht_ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
  simpa only [riccatiY_apply, riccatiA0_apply, riccatiA2_apply] using
    hasDerivWithinAt_riccati_general hK hγ hγ3 ht.1
      (hasDerivWithinAt_phi_fwd hK hγ h ht₁ ht (hγ_deriv t ht)) (hwx t ht)
      (hasDerivWithinAt_riccatiExp hlam ht.1)
      (phiFun_pos hK hγ (h.pos_τ _ _ ht_ico)) (riccatiExp_pos γ α lam t)

/-- Backward characteristic Riccati equation `q^ = a₀ - a₂ q²` for `γ ≠ 3, λ ≠ 1`. -/
theorem lem1_2_bwd {K γ α lam T t₁ : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ} {γ_b : ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hγ3 : γ ≠ 3) (hlam : lam ≠ 1)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (ht₁ : t₁ ∈ Ico 0 T)
    (hγ_cont : ContinuousOn γ_b (Icc 0 t₁))
    (hγ_deriv : ∀ t ∈ Icc 0 t₁,
      HasDerivWithinAt γ_b (-soundSpeed K γ (τ (γ_b t, t))) (Icc 0 t₁) t) :
    ∀ t ∈ Icc 0 t₁, HasDerivWithinAt (fun s ↦ riccatiQ K γ α lam τ u (γ_b s) s)
      (riccatiA0 K γ α lam (phiFun K γ (τ (γ_b t, t))) t -
        riccatiA2 K γ α lam (phiFun K γ (τ (γ_b t, t))) t *
          (riccatiQ K γ α lam τ u (γ_b t) t) ^ 2) (Icc 0 t₁) t := by
  have hzx := lem6_1_bwd_sym hK hγ h ht₁ hγ_cont hγ_deriv
  intro t ht
  have ht_ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
  simpa only [riccatiQ_apply, riccatiA0_apply, riccatiA2_apply] using
    hasDerivWithinAt_riccati_general hK hγ hγ3 ht.1
      (hasDerivWithinAt_phi_bwd hK hγ h ht₁ ht (hγ_deriv t ht)) (hzx t ht)
      (hasDerivWithinAt_riccatiExp hlam ht.1)
      (phiFun_pos hK hγ (h.pos_τ _ _ ht_ico)) (riccatiExp_pos γ α lam t)

/-- Forward characteristic Riccati equation for `γ ≠ 3, λ = 1`. -/
theorem lem1_2_lam_one_fwd {K γ α T t₁ : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ} {γ_f : ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hγ3 : γ ≠ 3)
    (h : IsEulerSolution K γ α 1 T τ₀ u₀ τ u) (ht₁ : t₁ ∈ Ico 0 T)
    (hγ_cont : ContinuousOn γ_f (Icc 0 t₁))
    (hγ_deriv : ∀ t ∈ Icc 0 t₁,
      HasDerivWithinAt γ_f (soundSpeed K γ (τ (γ_f t, t))) (Icc 0 t₁) t) :
    ∀ t ∈ Icc 0 t₁, HasDerivWithinAt (fun s ↦ riccatiYOne K γ α τ u (γ_f s) s)
      (riccatiA0One K γ α (phiFun K γ (τ (γ_f t, t))) t -
        riccatiA2One K γ α (phiFun K γ (τ (γ_f t, t))) t *
          (riccatiYOne K γ α τ u (γ_f t) t) ^ 2) (Icc 0 t₁) t := by
  have hwx := lem6_1_fwd hK hγ h ht₁ hγ_cont hγ_deriv
  intro t ht
  have ht_ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
  have hgen := hasDerivWithinAt_riccati_general (lam := 1) hK hγ hγ3 ht.1
    (hasDerivWithinAt_phi_fwd hK hγ h ht₁ ht (hγ_deriv t ht)) (hwx t ht)
    (hasDerivWithinAt_riccatiExpOne ht.1)
    (phiFun_pos hK hγ (h.pos_τ _ _ ht_ico)) (riccatiExpOne_pos ht.1)
  have hcongr : ∀ s, (phiFun K γ (τ (γ_f s, s)) ^ ((γ + 1) / (2 * (γ - 1))) *
        px (riemannW K γ τ u) (γ_f s) s -
      (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + s) ^ (1 : ℝ)) *
        phiFun K γ (τ (γ_f s, s)) ^ ((γ - 3) / (2 * (γ - 1)))) * riccatiExpOne γ α s =
      riccatiYOne K γ α τ u (γ_f s) s := fun s ↦ by
    simp only [riccatiYOne_apply, Real.rpow_one]
  refine (hgen.congr (fun s _ ↦ (hcongr s).symm) (hcongr t).symm).congr_deriv ?_
  simp only [riccatiYOne_apply, riccatiA0One_apply, riccatiA2One_apply, Real.rpow_one,
    sub_self, Real.rpow_zero, one_mul, mul_one, Real.rpow_two]

/-- Backward characteristic Riccati equation for `γ ≠ 3, λ = 1`. -/
theorem lem1_2_lam_one_bwd {K γ α T t₁ : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ} {γ_b : ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hγ3 : γ ≠ 3)
    (h : IsEulerSolution K γ α 1 T τ₀ u₀ τ u) (ht₁ : t₁ ∈ Ico 0 T)
    (hγ_cont : ContinuousOn γ_b (Icc 0 t₁))
    (hγ_deriv : ∀ t ∈ Icc 0 t₁,
      HasDerivWithinAt γ_b (-soundSpeed K γ (τ (γ_b t, t))) (Icc 0 t₁) t) :
    ∀ t ∈ Icc 0 t₁, HasDerivWithinAt (fun s ↦ riccatiQOne K γ α τ u (γ_b s) s)
      (riccatiA0One K γ α (phiFun K γ (τ (γ_b t, t))) t -
        riccatiA2One K γ α (phiFun K γ (τ (γ_b t, t))) t *
          (riccatiQOne K γ α τ u (γ_b t) t) ^ 2) (Icc 0 t₁) t := by
  have hzx := lem6_1_bwd_sym hK hγ h ht₁ hγ_cont hγ_deriv
  intro t ht
  have ht_ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
  have hgen := hasDerivWithinAt_riccati_general (lam := 1) hK hγ hγ3 ht.1
    (hasDerivWithinAt_phi_bwd hK hγ h ht₁ ht (hγ_deriv t ht)) (hzx t ht)
    (hasDerivWithinAt_riccatiExpOne ht.1)
    (phiFun_pos hK hγ (h.pos_τ _ _ ht_ico)) (riccatiExpOne_pos ht.1)
  have hcongr : ∀ s, (phiFun K γ (τ (γ_b s, s)) ^ ((γ + 1) / (2 * (γ - 1))) *
        px (riemannZ K γ τ u) (γ_b s) s -
      (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + s) ^ (1 : ℝ)) *
        phiFun K γ (τ (γ_b s, s)) ^ ((γ - 3) / (2 * (γ - 1)))) * riccatiExpOne γ α s =
      riccatiQOne K γ α τ u (γ_b s) s := fun s ↦ by
    simp only [riccatiQOne_apply, Real.rpow_one]
  refine (hgen.congr (fun s _ ↦ (hcongr s).symm) (hcongr t).symm).congr_deriv ?_
  simp only [riccatiQOne_apply, riccatiA0One_apply, riccatiA2One_apply, Real.rpow_one,
    sub_self, Real.rpow_zero, one_mul, mul_one, Real.rpow_two]

/-! ### Section 5: Characteristic Riccati equations for `γ = 3` -/

/-- Forward Riccati variable `y₁ = φ w_x - (α / (2 K_c (1 + t)^λ)) ln φ` for `γ = 3`. -/
noncomputable def riccatiY1 (K α lam : ℝ) (τ u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  phiFun K 3 (τ (x, t)) * px (riemannW K 3 τ u) x t -
    (α / (2 * kC K 3 * (1 + t) ^ lam)) * Real.log (phiFun K 3 (τ (x, t)))

theorem riccatiY1_def (K α lam : ℝ) (τ u : ℝ × ℝ → ℝ) :
    riccatiY1 K α lam τ u = fun x t ↦
      phiFun K 3 (τ (x, t)) * px (riemannW K 3 τ u) x t -
        (α / (2 * kC K 3 * (1 + t) ^ lam)) * Real.log (phiFun K 3 (τ (x, t))) := by rfl

@[simp]
theorem riccatiY1_apply (K α lam : ℝ) (τ u : ℝ × ℝ → ℝ) (x t : ℝ) :
    riccatiY1 K α lam τ u x t =
      phiFun K 3 (τ (x, t)) * px (riemannW K 3 τ u) x t -
        (α / (2 * kC K 3 * (1 + t) ^ lam)) * Real.log (phiFun K 3 (τ (x, t))) := by rfl

/-- Backward Riccati variable `q₁ = φ z_x - (α / (2 K_c (1 + t)^λ)) ln φ` for `γ = 3`. -/
noncomputable def riccatiQ1 (K α lam : ℝ) (τ u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  phiFun K 3 (τ (x, t)) * px (riemannZ K 3 τ u) x t -
    (α / (2 * kC K 3 * (1 + t) ^ lam)) * Real.log (phiFun K 3 (τ (x, t)))

theorem riccatiQ1_def (K α lam : ℝ) (τ u : ℝ × ℝ → ℝ) :
    riccatiQ1 K α lam τ u = fun x t ↦
      phiFun K 3 (τ (x, t)) * px (riemannZ K 3 τ u) x t -
        (α / (2 * kC K 3 * (1 + t) ^ lam)) * Real.log (phiFun K 3 (τ (x, t))) := by rfl

@[simp]
theorem riccatiQ1_apply (K α lam : ℝ) (τ u : ℝ × ℝ → ℝ) (x t : ℝ) :
    riccatiQ1 K α lam τ u x t =
      phiFun K 3 (τ (x, t)) * px (riemannZ K 3 τ u) x t -
        (α / (2 * kC K 3 * (1 + t) ^ lam)) * Real.log (phiFun K 3 (τ (x, t))) := by rfl

/-- Quadratic Riccati coefficient `a₂ = K_c` for `γ = 3`. -/
noncomputable def riccati3A2 (K : ℝ) : ℝ := kC K 3

theorem riccati3A2_def : riccati3A2 = fun K ↦ kC K 3 := by rfl

@[simp]
theorem riccati3A2_apply (K : ℝ) : riccati3A2 K = kC K 3 := by rfl

theorem riccati3A2_pos {K : ℝ} (hK : 0 < K) : 0 < riccati3A2 K := kC_pos hK (by norm_num)

/-- Linear Riccati coefficient `a₁ = α (1 + 2 ln φ) / (2 (1 + t)^λ)` for `γ = 3`. -/
noncomputable def riccati3A1 (α lam φ t : ℝ) : ℝ :=
  α * (1 + 2 * Real.log φ) / (2 * (1 + t) ^ lam)

theorem riccati3A1_def (α lam : ℝ) :
    riccati3A1 α lam = fun φ t ↦ α * (1 + 2 * Real.log φ) / (2 * (1 + t) ^ lam) := by rfl

@[simp]
theorem riccati3A1_apply (α lam φ t : ℝ) :
    riccati3A1 α lam φ t = α * (1 + 2 * Real.log φ) / (2 * (1 + t) ^ lam) := by rfl

/-- Source Riccati coefficient `a₀` for `γ = 3`. -/
noncomputable def riccati3A0 (K α lam φ t : ℝ) : ℝ :=
  α * Real.log φ * (2 * lam * (1 + t) ^ (lam - 1) - α * (1 + Real.log φ)) /
    (4 * kC K 3 * (1 + t) ^ (2 * lam))

theorem riccati3A0_def (K α lam : ℝ) :
    riccati3A0 K α lam = fun φ t ↦
      α * Real.log φ * (2 * lam * (1 + t) ^ (lam - 1) - α * (1 + Real.log φ)) /
        (4 * kC K 3 * (1 + t) ^ (2 * lam)) := by rfl

@[simp]
theorem riccati3A0_apply (K α lam φ t : ℝ) :
    riccati3A0 K α lam φ t =
      α * Real.log φ * (2 * lam * (1 + t) ^ (lam - 1) - α * (1 + Real.log φ)) /
        (4 * kC K 3 * (1 + t) ^ (2 * lam)) := by rfl

/-- Unified characteristic Riccati identity for `γ = 3` and any `λ ∈ ℝ`. -/
private lemma hasDerivWithinAt_riccati3_general {K α lam t₁ t : ℝ} {φ A B : ℝ → ℝ}
    (hK : 0 < K) (ht0 : 0 ≤ t)
    (hφ_deriv : HasDerivWithinAt φ (-kC K 3 * (φ t) ^ (((3 : ℝ) + 1) / (3 - 1)) * B t)
      (Icc 0 t₁) t)
    (hA_deriv : HasDerivWithinAt A
      (-(damping α lam t / 2) * (A t + B t) +
        kD K 3 (φ t) * (A t * B t - (A t) ^ 2)) (Icc 0 t₁) t)
    (hφ_pos : 0 < φ t) :
    let Y1 : ℝ → ℝ := fun s ↦
      φ s * A s - (α / (2 * kC K 3 * (1 + s) ^ lam)) * Real.log (φ s)
    HasDerivWithinAt Y1
      (-riccati3A2 K * (Y1 t) ^ 2 -
        riccati3A1 α lam (φ t) t * Y1 t +
        riccati3A0 K α lam (φ t) t) (Icc 0 t₁) t := by
  intro Y1
  have h1t_pos : 0 < 1 + t := by linarith
  have hL_pos : 0 < (1 + t) ^ lam := Real.rpow_pos_of_pos h1t_pos lam
  have hkc_pos : 0 < kC K 3 := kC_pos hK (by norm_num)
  have hφ_deriv' : HasDerivWithinAt φ (-kC K 3 * (φ t) ^ 2 * B t) (Icc 0 t₁) t := by
    refine hφ_deriv.congr_deriv ?_
    rw [show ((3 : ℝ) + 1) / (3 - 1) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hden_d : HasDerivWithinAt (fun s : ℝ ↦ 2 * kC K 3 * (1 + s) ^ lam)
      (2 * kC K 3 * (lam * (1 + t) ^ (lam - 1))) (Icc 0 t₁) t :=
    ((hasDerivAt_one_add_rpow (r := lam) (by linarith)).const_mul _).hasDerivWithinAt
  have hden_ne : 2 * kC K 3 * (1 + t) ^ lam ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hkc_pos.ne') hL_pos.ne'
  have hD_d : HasDerivWithinAt (fun s : ℝ ↦ α / (2 * kC K 3 * (1 + s) ^ lam))
      (-(α * (2 * kC K 3 * (lam * (1 + t) ^ (lam - 1)))) /
        (2 * kC K 3 * (1 + t) ^ lam) ^ 2) (Icc 0 t₁) t := by
    simpa [zero_mul, zero_sub] using
      (hasDerivWithinAt_const t (Icc 0 t₁) α).fun_div hden_d hden_ne
  have hlog_d : HasDerivWithinAt (fun s ↦ Real.log (φ s))
      (-kC K 3 * (φ t) ^ 2 * B t / φ t) (Icc 0 t₁) t :=
    hφ_deriv'.log hφ_pos.ne'
  refine ((hφ_deriv'.fun_mul hA_deriv).fun_sub (hD_d.fun_mul hlog_d)).congr_deriv ?_
  have h5 : (1 + t) ^ (lam - 1) = (1 + t) ^ lam * (1 + t)⁻¹ := by
    rw [Real.rpow_sub h1t_pos, Real.rpow_one, div_eq_mul_inv]
  have h6 : (1 + t) ^ (2 * lam) = ((1 + t) ^ lam) ^ 2 := by
    rw [mul_comm, Real.rpow_mul h1t_pos.le, Real.rpow_two]
  simp only [Y1, damping_apply, kD_gamma_three, riccati3A2_apply, riccati3A1_apply,
    riccati3A0_apply]
  rw [h5, h6]
  field_simp [hkc_pos.ne', hL_pos.ne', h1t_pos.ne', hφ_pos.ne']
  ring

/-- Forward characteristic Riccati equation `y₁' = -a₂ y₁² - a₁ y₁ + a₀` for `γ = 3`. -/
theorem lem6_2_fwd {K α lam T t₁ : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ} {γ_f : ℝ → ℝ}
    (hK : 0 < K) (h : IsEulerSolution K 3 α lam T τ₀ u₀ τ u) (ht₁ : t₁ ∈ Ico 0 T)
    (hγ_cont : ContinuousOn γ_f (Icc 0 t₁))
    (hγ_deriv : ∀ t ∈ Icc 0 t₁,
      HasDerivWithinAt γ_f (soundSpeed K 3 (τ (γ_f t, t))) (Icc 0 t₁) t) :
    ∀ t ∈ Icc 0 t₁, HasDerivWithinAt (fun s ↦ riccatiY1 K α lam τ u (γ_f s) s)
      (-riccati3A2 K * (riccatiY1 K α lam τ u (γ_f t) t) ^ 2 -
        riccati3A1 α lam (phiFun K 3 (τ (γ_f t, t))) t * riccatiY1 K α lam τ u (γ_f t) t +
        riccati3A0 K α lam (phiFun K 3 (τ (γ_f t, t))) t) (Icc 0 t₁) t := by
  have hwx := lem6_1_fwd hK (by norm_num) h ht₁ hγ_cont hγ_deriv
  intro t ht
  have ht_ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
  simpa only [riccatiY1_apply] using
    hasDerivWithinAt_riccati3_general hK ht.1
      (hasDerivWithinAt_phi_fwd hK (by norm_num) h ht₁ ht (hγ_deriv t ht)) (hwx t ht)
      (phiFun_pos hK (by norm_num) (h.pos_τ _ _ ht_ico))

/-- Backward characteristic Riccati equation `q₁^ = -a₂ q₁² - a₁ q₁ + a₀` for `γ = 3`. -/
theorem lem6_2_bwd {K α lam T t₁ : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ} {γ_b : ℝ → ℝ}
    (hK : 0 < K) (h : IsEulerSolution K 3 α lam T τ₀ u₀ τ u) (ht₁ : t₁ ∈ Ico 0 T)
    (hγ_cont : ContinuousOn γ_b (Icc 0 t₁))
    (hγ_deriv : ∀ t ∈ Icc 0 t₁,
      HasDerivWithinAt γ_b (-soundSpeed K 3 (τ (γ_b t, t))) (Icc 0 t₁) t) :
    ∀ t ∈ Icc 0 t₁, HasDerivWithinAt (fun s ↦ riccatiQ1 K α lam τ u (γ_b s) s)
      (-riccati3A2 K * (riccatiQ1 K α lam τ u (γ_b t) t) ^ 2 -
        riccati3A1 α lam (phiFun K 3 (τ (γ_b t, t))) t * riccatiQ1 K α lam τ u (γ_b t) t +
        riccati3A0 K α lam (phiFun K 3 (τ (γ_b t, t))) t) (Icc 0 t₁) t := by
  have hzx := lem6_1_bwd_sym hK (by norm_num) h ht₁ hγ_cont hγ_deriv
  intro t ht
  have ht_ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
  simpa only [riccatiQ1_apply] using
    hasDerivWithinAt_riccati3_general hK ht.1
      (hasDerivWithinAt_phi_bwd hK (by norm_num) h ht₁ ht (hγ_deriv t ht)) (hzx t ht)
      (phiFun_pos hK (by norm_num) (h.pos_τ _ _ ht_ico))

end Papers.arxiv_2201_07957

end
