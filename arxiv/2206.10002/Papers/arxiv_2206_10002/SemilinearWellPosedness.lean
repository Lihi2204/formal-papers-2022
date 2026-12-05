module

/- Source paper attribution (adapted work):
   Adapted from: Mustafa Aydin and Nazim I. Mahmudov, "The $\mu$-neutral fractional multi-delayed
   differential equations", arXiv:2206.10002v1 (2022-06-20), https://arxiv.org/abs/2206.10002.
   Copyright (c) 2022 Mustafa Aydin and Nazim I. Mahmudov, licensed under Creative Commons
   Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2206_10002.SystemDefs

import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Well-Posedness and Ulam–Hyers Stability for $\mu$-Neutral Fractional Multi-Delayed Systems

Establishes unconditional global existence, uniqueness on $[-r, T]$, and uniform Ulam–Hyers
stability for semilinear and linear $\mu$-neutral fractional multi-delayed differential systems on a
real Banach space $E$ with positive delays $r_m > 0$, continuous initial history
$\varphi \in C([-r, 0], E)$, and a nonlinearity $g : \mathbb{R} \times E \to E$ continuous on
$[0, T] \times E$ and globally Lipschitz in its state argument.

The proof conjugates the equivalent $\psi$-Riemann–Liouville Volterra operator on the closed
complete affine subspace $\{u \in C([-r, T], E) \mid \forall t \le 0,\, u(t) = \varphi(t)\}$ by a
two-parameter Bielecki exponential weight
$\omega(t) = \exp(M \max(0, t) + \lambda (\mu(\max(0, t)) - \mu(0)))$, where $M \ge 0$ damps the
neutral delay terms across the positive delay gap $r_m > 0$ and $\lambda \ge 0$ damps the weakly
singular $\mu$-fractional integral kernel, yielding a global $1/2$-contraction without any smallness
restriction on the operator norms or Lipschitz constant.

## Main declarations

- `Papers.arxiv_2206_10002.exists_semilinearNeutralSol`,
  `Papers.arxiv_2206_10002.eqOn_semilinearNeutralSol`,
  `Papers.arxiv_2206_10002.eqOn_semilinearNeutralSol_of_eqOn`,
  `Papers.arxiv_2206_10002.exists_unique_semilinearNeutralSol`: unconditional existence and
  uniqueness on $[-r, T]$ for the semilinear $\mu$-neutral fractional multi-delayed system.
- `Papers.arxiv_2206_10002.isLinearNeutralSol_iff_isSemilinearNeutralSol`,
  `Papers.arxiv_2206_10002.exists_linearNeutralSol`,
  `Papers.arxiv_2206_10002.eqOn_linearNeutralSol`,
  `Papers.arxiv_2206_10002.exists_unique_linearNeutralSol`: unconditional existence and
  uniqueness on $[-r, T]$ for the nonhomogeneous linear $\mu$-neutral fractional multi-delayed
  system.
- `Papers.arxiv_2206_10002.isUlamHyersStable_semilinear`,
  `Papers.arxiv_2206_10002.isUlamHyersStable_weak_semilinear`,
  `Papers.arxiv_2206_10002.isUlamHyersStable_linear`: uniform and per-trajectory Ulam–Hyers
  stability for semilinear and linear $\mu$-neutral fractional multi-delayed systems.

## Source correspondence

* `main.tex` (`arXiv:2206.10002v1`, Sections 1, 2.3, 2.4):
  - Eq. `(\ref{sorkok})`: `isLinearNeutralSol_iff_isSemilinearNeutralSol`,
    `exists_linearNeutralSol`, `eqOn_linearNeutralSol`, `exists_unique_linearNeutralSol`.
  - Eq. `(\ref{sorkok2})` & Theorem `\ref{eu1}` (Section 2.3): `exists_semilinearNeutralSol`,
    `eqOn_semilinearNeutralSol`, `eqOn_semilinearNeutralSol_of_eqOn`,
    `exists_unique_semilinearNeutralSol`.
  - Definition 13 & Theorem `\ref{s}` (Section 2.4): `isUlamHyersStable_semilinear`,
    `isUlamHyersStable_weak_semilinear`, `isUlamHyersStable_linear`.

## Formalization notes

- In `Theorem \ref{eu1}` (`main.tex`, lines 507–523), the interval `[-d, T]` in line 508 is a
  typographical slip for `[-r, T]`, and the supremum-norm contraction estimate invokes
  `Lemma \ref{eql}` at $\beta = \alpha \in (0, 1)$, where
  $(\mu(t) - \mu(s + \sum_j i_j r_j))_+^{\alpha - 1}$ has negative exponent $\alpha - 1 < 0$.
  Conjugating the equivalent Volterra equation on $C([-r, T], E)$ by a Bielecki exponential weight
  establishes `exists_unique_semilinearNeutralSol` unconditionally for every global Lipschitz
  constant $L$, continuous history $\varphi \in C([-r, 0], E)$, and admissible scale $\mu$ on
  $[0, T]$, without requiring any smallness condition or $C^1$ regularity of $\varphi$.
- In `Theorem \ref{s}` (`main.tex`, lines 547–585), the same Bielecki-weighted contraction combined
  with `isUlamHyersResidual_exists_perturbation` yields uniform Ulam–Hyers stability
  (`isUlamHyersStable_semilinear`) unconditionally for every global Lipschitz constant $L$, without
  requiring the smallness condition from `Theorem \ref{eu1}`.
-/

namespace Papers.arxiv_2206_10002

public section

open Filter FractionalCalculus MeasureTheory Set
open scoped Topology

/-! ### 1. Bielecki Exponential Weight and Damping Parameter Estimates -/

section BieleckiWeight
private noncomputable def bieleckiWeight (μ : ℝ → ℝ) (M lam t : ℝ) : ℝ :=
  Real.exp (M * max 0 t + lam * (μ (max 0 t) - μ 0))
private lemma bieleckiWeight_pos (μ : ℝ → ℝ) (M lam t : ℝ) : 0 < bieleckiWeight μ M lam t :=
  Real.exp_pos _
private lemma bieleckiWeight_ne_zero (μ : ℝ → ℝ) (M lam t : ℝ) : bieleckiWeight μ M lam t ≠ 0 :=
  (bieleckiWeight_pos μ M lam t).ne'
private lemma bieleckiWeight_of_nonpos (μ : ℝ → ℝ) (M lam : ℝ) {t : ℝ} (ht : t ≤ 0) :
    bieleckiWeight μ M lam t = 1 := by simp [bieleckiWeight, max_eq_left ht]
private lemma bieleckiWeight_of_nonneg (μ : ℝ → ℝ) (M lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bieleckiWeight μ M lam t = Real.exp (M * t + lam * (μ t - μ 0)) := by
  simp [bieleckiWeight, max_eq_right ht]
private lemma max_zero_mem_Icc {T t : ℝ} (hT : 0 ≤ T) (ht : t ≤ T) : max 0 t ∈ Icc 0 T :=
  ⟨le_max_left 0 t, max_le hT ht⟩
private lemma bieleckiWeight_mono {T : ℝ} {μ : ℝ → ℝ} (hT : 0 ≤ T)
    (hμ : IsFractionalScale μ 0 T) {M lam : ℝ} (hM : 0 ≤ M) (hlam : 0 ≤ lam)
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) :
    bieleckiWeight μ M lam s ≤ bieleckiWeight μ M lam t := by
  apply Real.exp_le_exp.mpr
  have hmax : max 0 s ≤ max 0 t := max_le_max_left 0 hst
  have h1 : M * max 0 s ≤ M * max 0 t := mul_le_mul_of_nonneg_left hmax hM
  have hμ_le : μ (max 0 s) ≤ μ (max 0 t) :=
    hμ.strictMonoOn.monotoneOn (max_zero_mem_Icc hT (hst.trans ht)) (max_zero_mem_Icc hT ht) hmax
  have h2 : lam * (μ (max 0 s) - μ 0) ≤ lam * (μ (max 0 t) - μ 0) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hμ_le _) hlam
  linarith
private lemma one_le_bieleckiWeight {T : ℝ} {μ : ℝ → ℝ} (hT : 0 ≤ T)
    (hμ : IsFractionalScale μ 0 T) {M lam : ℝ} (hM : 0 ≤ M) (hlam : 0 ≤ lam)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) : 1 ≤ bieleckiWeight μ M lam t := by
  rw [← bieleckiWeight_of_nonpos μ M lam le_rfl]; exact bieleckiWeight_mono hT hμ hM hlam ht0 htT
private lemma continuousOn_bieleckiWeight {T : ℝ} {μ : ℝ → ℝ} {d : ℕ} (r : Fin d → ℝ)
    (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (M lam : ℝ) :
    ContinuousOn (bieleckiWeight μ M lam) (Icc (-delayRadius r) T) := by
  have hmax_cont : ContinuousOn (fun t : ℝ ↦ max 0 t) (Icc (-delayRadius r) T) :=
    (continuous_const.max continuous_id).continuousOn
  have hμ_comp : ContinuousOn (fun t : ℝ ↦ μ (max 0 t)) (Icc (-delayRadius r) T) :=
    hμ.continuousOn.comp hmax_cont fun _ ht ↦ max_zero_mem_Icc hT ht.2
  exact Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul hmax_cont).add
    (continuousOn_const.mul (hμ_comp.sub continuousOn_const)))
private lemma inv_bieleckiWeight_mul_delay_le {T : ℝ} {μ : ℝ → ℝ} (hμ : IsFractionalScale μ 0 T)
    {M lam gap t : ℝ} (hlam : 0 ≤ lam) (hgap : 0 ≤ gap) (ht_gap : 0 < t - gap) (htT : t ≤ T) :
    (bieleckiWeight μ M lam t)⁻¹ * bieleckiWeight μ M lam (t - gap) ≤ Real.exp (-M * gap) := by
  have ht0 : 0 ≤ t := by linarith
  rw [bieleckiWeight_of_nonneg μ M lam ht0, bieleckiWeight_of_nonneg μ M lam ht_gap.le,
    ← Real.exp_neg, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hμ_le : μ (t - gap) ≤ μ t :=
    hμ.strictMonoOn.monotoneOn ⟨ht_gap.le, by linarith⟩ ⟨ht0, htT⟩ (by linarith)
  have hlam_le : lam * (μ (t - gap) - μ 0) ≤ lam * (μ t - μ 0) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hμ_le _) hlam
  linarith
private lemma inv_bieleckiWeight_mul_le_exp_scale (μ : ℝ → ℝ) {M lam s t : ℝ} (hM : 0 ≤ M)
    (hs0 : 0 ≤ s) (hst : s ≤ t) :
    (bieleckiWeight μ M lam t)⁻¹ * bieleckiWeight μ M lam s ≤
      Real.exp (-lam * (μ t - μ s)) := by
  rw [bieleckiWeight_of_nonneg μ M lam (hs0.trans hst), bieleckiWeight_of_nonneg μ M lam hs0,
    ← Real.exp_neg, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hst hM]
private lemma exists_delay_damping_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) (A : Fin d → (E →L[ℝ] E)) :
    ∃ M ≥ 0, ∑ m : Fin d, ‖A m‖ * Real.exp (-M * r m) ≤ 1 / 4 := by
  let f : Fin d → ℝ := fun k ↦ 4 * (d : ℝ) * ‖A k‖ / r k
  let M : ℝ := ∑ k : Fin d, f k
  have hf_nn : ∀ k : Fin d, 0 ≤ f k := fun k ↦ div_nonneg (by positivity) (hr k).le
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ hf_nn k
  refine ⟨M, hM_nn, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    have hterm : ∀ m : Fin d, ‖A m‖ * Real.exp (-M * r m) ≤ 1 / (4 * (d : ℝ)) := fun m ↦ by
      have hMr_ge : 4 * (d : ℝ) * ‖A m‖ ≤ M * r m := (div_le_iff₀ (hr m)).mp
        (Finset.single_le_sum (f := f) (fun k _ ↦ hf_nn k) (Finset.mem_univ m))
      have hMr_nn : 0 ≤ M * r m := mul_nonneg hM_nn (hr m).le
      have hexp_le : Real.exp (-M * r m) ≤ (1 + M * r m)⁻¹ := by
        rw [neg_mul, Real.exp_neg]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (M * r m)])
      have hprod : 4 * (d : ℝ) * (‖A m‖ * Real.exp (-M * r m)) ≤ 1 := calc
        4 * (d : ℝ) * (‖A m‖ * Real.exp (-M * r m))
            ≤ 4 * (d : ℝ) * (‖A m‖ * (1 + M * r m)⁻¹) := by gcongr
        _ = (4 * (d : ℝ) * ‖A m‖) * (1 + M * r m)⁻¹ := by ring
        _ ≤ (1 + M * r m) * (1 + M * r m)⁻¹ := by gcongr; linarith
        _ = 1 := mul_inv_cancel₀ (by linarith)
      exact (le_div_iff₀' (by positivity)).mpr hprod
    calc ∑ m : Fin d, ‖A m‖ * Real.exp (-M * r m)
        ≤ ∑ _ : Fin d, (1 / (4 * (d : ℝ))) := Finset.sum_le_sum fun m _ ↦ hterm m
      _ = (d : ℝ) * (1 / (4 * (d : ℝ))) := by simp
      _ = 1 / 4 := by field_simp [hd_pos.ne']
private lemma integrableOn_and_integral_rlKernel {α u v : ℝ} (hα : 0 < α) (huv : u ≤ v) :
    IntegrableOn (fun τ : ℝ ↦ (v - τ) ^ (α - 1) / Real.Gamma α) (Ioo u v) ∧
      (∫ τ in Ioo u v, (v - τ) ^ (α - 1) / Real.Gamma α) =
        (v - u) ^ α / Real.Gamma (α + 1) := by
  have hint := ContinuousOn.riemannLiouvilleIntegrable (α := α) (a := u) (x := v) hα
    (continuousOn_const (c := (1 : ℝ)))
  rw [riemannLiouvilleIntegrable_iff] at hint
  have hval := riemannLiouvilleIntegral_const hα huv (1 : ℝ)
  rw [riemannLiouvilleIntegral_def] at hval
  simpa only [smul_eq_mul, mul_one] using And.intro hint hval
private lemma norm_riemannLiouvilleIntegral_exp_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α a x b C lam δ : ℝ} {H : ℝ → E}
    (hα : 0 < α) (hax : a ≤ x) (hxb : x ≤ b) (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hδ : 0 < δ)
    (hH : ∀ τ ∈ Ioo a x, ‖H τ‖ ≤ C * Real.exp (-lam * (x - τ))) :
    ‖riemannLiouvilleIntegral α a H x‖ ≤
      C / Real.Gamma (α + 1) * (Real.exp (-lam * δ) * (b - a) ^ α + δ ^ α) := by
  let k : ℝ → ℝ := fun τ ↦ (x - τ) ^ (α - 1) / Real.Gamma α
  let c : ℝ := max a (x - δ)
  have hac : a ≤ c := le_max_left _ _
  have hcx : c ≤ x := max_le hax (by linarith)
  obtain ⟨hk_int_ax, hk_val_ax⟩ := integrableOn_and_integral_rlKernel hα hax
  obtain ⟨_, hk_val_cx⟩ := integrableOn_and_integral_rlKernel hα hcx
  have hind_int : IntegrableOn ((Ioo c x).indicator k) (Ioo a x) :=
    hk_int_ax.indicator measurableSet_Ioo
  have hmaj_int : IntegrableOn
      (fun τ ↦ C * (Real.exp (-lam * δ) * k τ + (Ioo c x).indicator k τ)) (Ioo a x) :=
    ((hk_int_ax.const_mul _).add hind_int).const_mul C
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hae_ne : ∀ᵐ τ ∂volume.restrict (Ioo a x), τ ≠ c := ae_restrict_of_ae <| ae_iff.mpr <|
    measure_mono_null (fun τ (hτ : ¬τ ≠ c) ↦ mem_singleton_iff.mpr (of_not_not hτ))
      (measure_singleton c)
  rw [riemannLiouvilleIntegral_def]
  calc ‖∫ τ in Ioo a x, k τ • H τ‖
      ≤ ∫ τ in Ioo a x, C * (Real.exp (-lam * δ) * k τ + (Ioo c x).indicator k τ) := by
        refine norm_integral_le_of_norm_le hmaj_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with τ hτ hne
        have hxτ : 0 < x - τ := sub_pos.mpr hτ.2
        have hk_pos : 0 < k τ := div_pos (Real.rpow_pos_of_pos hxτ _) hG
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos]
        have hstep1 : k τ * ‖H τ‖ ≤ C * (Real.exp (-lam * (x - τ)) * k τ) := by
          linarith [mul_le_mul_of_nonneg_left (hH τ hτ) hk_pos.le]
        refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ hC)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hτ_xδ : τ < x - δ := (lt_max_iff.mp hlt).resolve_left hτ.1.not_gt
          have hexp : Real.exp (-lam * (x - τ)) ≤ Real.exp (-lam * δ) :=
            Real.exp_le_exp.mpr (by nlinarith)
          rw [indicator_of_notMem (fun hm : τ ∈ Ioo c x ↦ hlt.not_ge hm.1.le) k, add_zero]
          exact mul_le_mul_of_nonneg_right hexp hk_pos.le
        · rw [indicator_of_mem (mem_Ioo.mpr ⟨hgt, hτ.2⟩) k]
          have hexp1 : Real.exp (-lam * (x - τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have hpos_exp : 0 ≤ Real.exp (-lam * δ) * k τ := by positivity
          nlinarith
    _ = C * (Real.exp (-lam * δ) * ((x - a) ^ α / Real.Gamma (α + 1)) +
          (x - c) ^ α / Real.Gamma (α + 1)) := by
        rw [integral_const_mul, integral_add (hk_int_ax.const_mul _) hind_int,
          integral_const_mul, hk_val_ax, setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr (Ioo_subset_Ioo_left hac), hk_val_cx]
    _ = C / Real.Gamma (α + 1) * (Real.exp (-lam * δ) * (x - a) ^ α + (x - c) ^ α) := by ring
    _ ≤ C / Real.Gamma (α + 1) * (Real.exp (-lam * δ) * (b - a) ^ α + δ ^ α) := by
        have hxa : (x - a) ^ α ≤ (b - a) ^ α :=
          Real.rpow_le_rpow (sub_nonneg.mpr hax) (sub_le_sub_right hxb a) hα.le
        have hxc : (x - c) ^ α ≤ δ ^ α := Real.rpow_le_rpow (sub_nonneg.mpr hcx)
          (by linarith [le_max_right a (x - δ)]) hα.le
        gcongr
private lemma norm_inv_bieleckiWeight_psiIntegral_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α T C M lam δ t : ℝ} {μ : ℝ → ℝ} {f : ℝ → E}
    (hα : 0 < α) (hμ : IsFractionalScale μ 0 T) (ht : t ∈ Icc 0 T) (hM : 0 ≤ M)
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hf : ∀ s ∈ Ioo 0 t, ‖f s‖ ≤ C * bieleckiWeight μ M lam s) :
    ‖(bieleckiWeight μ M lam t)⁻¹ • psiRiemannLiouvilleIntegral α 0 μ f t‖ ≤
      C / Real.Gamma (α + 1) * (Real.exp (-lam * δ) * (μ T - μ 0) ^ α + δ ^ α) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hμ_t : IsFractionalScale μ 0 t := hμ.mono (Icc_subset_Icc_right ht.2)
  rw [← psiRiemannLiouvilleIntegral_const_smul,
    psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hμ_t (right_mem_Icc.mpr ht.1)]
  have hμ0t := hμ.strictMonoOn.monotoneOn (left_mem_Icc.mpr hT) ht ht.1
  have hμtT := hμ.strictMonoOn.monotoneOn ht (right_mem_Icc.mpr hT) ht.2
  refine norm_riemannLiouvilleIntegral_exp_le hα hμ0t hμtT hC hlam hδ fun τ hτ ↦ ?_
  let s : ℝ := scaleInv μ 0 t τ
  have hs_mem : s ∈ Ioo 0 t := hμ_t.scaleInv_mem_Ioo ht.1 hτ
  have hw_pos : 0 < (bieleckiWeight μ M lam t)⁻¹ := inv_pos.mpr (bieleckiWeight_pos μ M lam t)
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos]
  calc (bieleckiWeight μ M lam t)⁻¹ * ‖f s‖
      ≤ (bieleckiWeight μ M lam t)⁻¹ * (C * bieleckiWeight μ M lam s) :=
        mul_le_mul_of_nonneg_left (hf s hs_mem) hw_pos.le
    _ = C * ((bieleckiWeight μ M lam t)⁻¹ * bieleckiWeight μ M lam s) := by ring
    _ ≤ C * Real.exp (-lam * (μ t - μ s)) :=
        mul_le_mul_of_nonneg_left
          (inv_bieleckiWeight_mul_le_exp_scale μ hM hs_mem.1.le hs_mem.2.le) hC
    _ = C * Real.exp (-lam * (μ t - τ)) := by
        rw [comp_scaleInv hμ_t ht.1 (Ioo_subset_Icc_self hτ)]
private lemma exists_scale_damping_param {α T K : ℝ} {μ : ℝ → ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (hK : 0 < K) :
    ∃ lam ≥ 0, ∃ δ > 0,
      K / Real.Gamma (α + 1) * (Real.exp (-lam * δ) * (μ T - μ 0) ^ α + δ ^ α) ≤ 1 / 4 := by
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  let δ : ℝ := (Real.Gamma (α + 1) / (8 * K)) ^ (1 / α)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδα : δ ^ α = Real.Gamma (α + 1) / (8 * K) := by
    dsimp only [δ]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
  have hμ_nn : 0 ≤ μ T - μ 0 := sub_nonneg.mpr
    (hμ.strictMonoOn.monotoneOn (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)
  let D : ℝ := K / Real.Gamma (α + 1) * (μ T - μ 0) ^ α
  have hD_nn : 0 ≤ D := mul_nonneg (by positivity) (Real.rpow_nonneg hμ_nn _)
  let lam : ℝ := 8 * D / δ
  refine ⟨lam, div_nonneg (by positivity) hδ_pos.le, δ, hδ_pos, ?_⟩
  have hlam_δ : lam * δ = 8 * D := div_mul_cancel₀ _ hδ_pos.ne'
  have hexp_le : Real.exp (-lam * δ) ≤ (1 + 8 * D)⁻¹ := by
    rw [neg_mul, Real.exp_neg, hlam_δ]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (8 * D)])
  have hpart1 : D * Real.exp (-lam * δ) ≤ 1 / 8 := by
    have hprod : 8 * (D * Real.exp (-lam * δ)) ≤ 1 := calc
      8 * (D * Real.exp (-lam * δ)) ≤ 8 * (D * (1 + 8 * D)⁻¹) := by gcongr
      _ = (8 * D) * (1 + 8 * D)⁻¹ := by ring
      _ ≤ (1 + 8 * D) * (1 + 8 * D)⁻¹ := by gcongr; linarith
      _ = 1 := mul_inv_cancel₀ (by linarith)
    linarith
  have hpart2 : K / Real.Gamma (α + 1) * δ ^ α = 1 / 8 := by rw [hδα]; field_simp [hG1.ne', hK.ne']
  have hsplit : K / Real.Gamma (α + 1) * (Real.exp (-lam * δ) * (μ T - μ 0) ^ α + δ ^ α) =
      D * Real.exp (-lam * δ) + K / Real.Gamma (α + 1) * δ ^ α := by dsimp only [D]; ring
  linarith
private lemma exists_bielecki_params {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (hα0 : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) (L : ℝ) :
    ∃ M ≥ 0, ∃ lam ≥ 0, ∃ δ > 0,
      (∑ m : Fin d, ‖A m‖ * Real.exp (-M * r m) ≤ 1 / 4) ∧
      ((‖B‖ + (∑ m : Fin d, ‖F m‖) + max 0 L + 1) / Real.Gamma (α + 1) *
        (Real.exp (-lam * δ) * (μ T - μ 0) ^ α + δ ^ α) ≤ 1 / 4) := by
  obtain ⟨M, hM, hM_bound⟩ := exists_delay_damping_param hr A
  let K : ℝ := ‖B‖ + (∑ m : Fin d, ‖F m‖) + max 0 L + 1
  have hK : 0 < K := by
    have : 0 ≤ ‖B‖ + (∑ m : Fin d, ‖F m‖) + max 0 L := add_nonneg
      (add_nonneg (norm_nonneg B) (Finset.sum_nonneg fun m _ ↦ norm_nonneg (F m)))
      (le_max_left 0 L)
    linarith
  obtain ⟨lam, hlam, δ, hδ, hlam_bound⟩ := exists_scale_damping_param hα0 hT hμ hK
  exact ⟨M, hM, lam, hlam, δ, hδ, hM_bound, hlam_bound⟩

end BieleckiWeight

/-! ### 2. Weighted Affine Subspace and Conjugated Volterra Contraction -/

section HistorySubspace
private lemma neg_delayRadius_le_of_nonneg {d : ℕ} (r : Fin d → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    -delayRadius r ≤ T :=
  (neg_nonpos.mpr (delayRadius_nonneg r)).trans hT
private def historySubspace {E : Type*} [TopologicalSpace E] {d : ℕ} (r : Fin d → ℝ) (T : ℝ)
    (φ : ℝ → E) : Set C(Icc (-delayRadius r) T, E) :=
  {u | ∀ t : Icc (-delayRadius r) T, t.1 ≤ 0 → u t = φ t.1}
private lemma isClosed_historySubspace {E : Type*} [TopologicalSpace E] [T2Space E] {d : ℕ}
    (r : Fin d → ℝ) (T : ℝ) (φ : ℝ → E) :
    IsClosed (historySubspace r T φ) := by
  have heq : historySubspace r T φ =
      ⋂ (t : Icc (-delayRadius r) T) (_ : t.1 ≤ 0), {u | u t = φ t.1} := by
    ext u; simp [historySubspace]
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_eval_const t) continuous_const
private lemma isComplete_historySubspace {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {d : ℕ} (r : Fin d → ℝ) (T : ℝ) (φ : ℝ → E) :
    IsComplete (historySubspace r T φ) :=
  (isClosed_historySubspace r T φ).isComplete
private def baseHistory {E : Type*} [TopologicalSpace E] {d : ℕ} (r : Fin d → ℝ) (T : ℝ)
    {φ : ℝ → E} (hφ : ContinuousOn φ (Icc (-delayRadius r) 0)) :
    C(Icc (-delayRadius r) T, E) where
  toFun t := φ (min t.1 0)
  continuous_toFun := hφ.comp_continuous (continuous_subtype_val.min continuous_const) fun t ↦
    ⟨le_min t.2.1 (neg_nonpos.mpr (delayRadius_nonneg r)), min_le_right _ _⟩
private lemma baseHistory_mem_historySubspace {E : Type*} [TopologicalSpace E] {d : ℕ}
    (r : Fin d → ℝ) (T : ℝ) {φ : ℝ → E} (hφ : ContinuousOn φ (Icc (-delayRadius r) 0)) :
    baseHistory r T hφ ∈ historySubspace r T φ :=
  fun _ ht ↦ congrArg φ (min_eq_left ht)

end HistorySubspace

section WeightedOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private noncomputable def trajOf (μ : ℝ → ℝ) {d : ℕ} (r : Fin d → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (M lam : ℝ) (u : C(Icc (-delayRadius r) T, E)) (t : ℝ) : E :=
  bieleckiWeight μ M lam t • u (Set.projIcc (-delayRadius r) T
    (neg_delayRadius_le_of_nonneg r hT) t)
private lemma trajOf_eq_of_mem (μ : ℝ → ℝ) {d : ℕ} (r : Fin d → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (M lam : ℝ) (u : C(Icc (-delayRadius r) T, E)) {t : ℝ} (ht : t ∈ Icc (-delayRadius r) T) :
    trajOf μ r hT M lam u t = bieleckiWeight μ M lam t • u ⟨t, ht⟩ := by
  simp [trajOf, Set.projIcc_of_mem _ ht]
private lemma continuousOn_trajOf {T : ℝ} {μ : ℝ → ℝ} {d : ℕ} (r : Fin d → ℝ)
    (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (M lam : ℝ)
    (u : C(Icc (-delayRadius r) T, E)) :
    ContinuousOn (trajOf μ r hT M lam u) (Icc (-delayRadius r) T) :=
  (continuousOn_bieleckiWeight r hT hμ M lam).smul
    (u.continuous.comp continuous_projIcc).continuousOn
private lemma eqOn_trajOf_history (μ : ℝ → ℝ) {d : ℕ} (r : Fin d → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (M lam : ℝ) {φ : ℝ → E} {u : C(Icc (-delayRadius r) T, E)}
    (hu : u ∈ historySubspace r T φ) :
    EqOn (trajOf μ r hT M lam u) φ (Icc (-delayRadius r) 0) := fun t ht ↦ by
  have htT : t ∈ Icc (-delayRadius r) T := ⟨ht.1, ht.2.trans hT⟩
  rw [trajOf_eq_of_mem μ r hT M lam u htT, bieleckiWeight_of_nonpos μ M lam ht.2, one_smul,
    hu ⟨t, htT⟩ ht.2]
private noncomputable def toWeightedMap {T : ℝ} {μ : ℝ → ℝ} {d : ℕ} (r : Fin d → ℝ)
    (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (M lam : ℝ) (w : ℝ → E)
    (hw : ContinuousOn w (Icc (-delayRadius r) T)) : C(Icc (-delayRadius r) T, E) where
  toFun t := (bieleckiWeight μ M lam t.1)⁻¹ • w t.1
  continuous_toFun := (((continuousOn_bieleckiWeight r hT hμ M lam).inv₀
    fun t _ ↦ bieleckiWeight_ne_zero μ M lam t).smul hw).comp_continuous
    continuous_subtype_val Subtype.prop
@[simp] private lemma toWeightedMap_apply {T : ℝ} {μ : ℝ → ℝ} {d : ℕ} (r : Fin d → ℝ)
    (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (M lam : ℝ) (w : ℝ → E)
    (hw : ContinuousOn w (Icc (-delayRadius r) T)) (t : Icc (-delayRadius r) T) :
    toWeightedMap r hT hμ M lam w hw t = (bieleckiWeight μ M lam t.1)⁻¹ • w t.1 := rfl
private lemma toWeightedMap_mem_historySubspace {T : ℝ} {μ : ℝ → ℝ} {d : ℕ} (r : Fin d → ℝ)
    (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (M lam : ℝ) {φ w : ℝ → E}
    (hw : ContinuousOn w (Icc (-delayRadius r) T)) (hwφ : EqOn w φ (Icc (-delayRadius r) 0)) :
    toWeightedMap r hT hμ M lam w hw ∈ historySubspace r T φ := fun t ht ↦ by
  rw [toWeightedMap_apply, bieleckiWeight_of_nonpos μ M lam ht, inv_one, one_smul]
  exact hwφ ⟨t.2.1, ht⟩
private lemma eqOn_trajOf_toWeightedMap {T : ℝ} {μ : ℝ → ℝ} {d : ℕ} (r : Fin d → ℝ)
    (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (M lam : ℝ) {w : ℝ → E}
    (hw : ContinuousOn w (Icc (-delayRadius r) T)) :
    EqOn (trajOf μ r hT M lam (toWeightedMap r hT hμ M lam w hw)) w (Icc (-delayRadius r) T) :=
  fun t ht ↦ by
    rw [trajOf_eq_of_mem μ r hT M lam _ ht, toWeightedMap_apply, smul_smul,
      mul_inv_cancel₀ (bieleckiWeight_ne_zero μ M lam t), one_smul]
private noncomputable def volterraRaw (α : ℝ) (μ : ℝ → ℝ) {d : ℕ} (r : Fin d → ℝ)
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (φ : ℝ → E) (g : ℝ → E → E) (w : ℝ → E) (t : ℝ) : E :=
  φ (min t 0) + ∑ m : Fin d, A m (w (max 0 t - r m) - φ (-r m)) +
    psiRiemannLiouvilleIntegral α 0 μ (neutralSemilinearRhs r B F g w) (max 0 t)
private lemma volterraRaw_trajOf_toWeightedMap {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {φ w : ℝ → E} {g : ℝ → E → E}
    (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 ≤ r m)
    (M lam : ℝ) (hw : ContinuousOn w (Icc (-delayRadius r) T))
    (hwφ : EqOn w φ (Icc (-delayRadius r) 0)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    volterraRaw α μ r A B F φ g
        (trajOf μ r hT M lam (toWeightedMap r hT hμ M lam w hw)) t =
      neutralDiff r A w 0 + (∑ m : Fin d, A m (w (t - r m))) +
        psiRiemannLiouvilleIntegral α 0 μ (neutralSemilinearRhs r B F g w) t := by
  have heq_w := eqOn_trajOf_toWeightedMap r hT hμ M lam hw
  dsimp only [volterraRaw]
  rw [min_eq_right ht.1, max_eq_right ht.1]
  have hcongr_rhs : EqOn
      (neutralSemilinearRhs r B F g (trajOf μ r hT M lam (toWeightedMap r hT hμ M lam w hw)))
      (neutralSemilinearRhs r B F g w) (Ioo 0 t) := fun s hs ↦ by
    simp only [neutralSemilinearRhs_def]
    rw [heq_w ⟨(neg_nonpos.mpr (delayRadius_nonneg r)).trans hs.1.le, hs.2.le.trans ht.2⟩]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ congrArg (F m) ?_
    exact heq_w ⟨by linarith [hs.1.le, le_delayRadius r m], by linarith [hs.2.le, ht.2, hr m]⟩
  have hsum_eq : ∑ m : Fin d,
        A m (trajOf μ r hT M lam (toWeightedMap r hT hμ M lam w hw) (t - r m) - φ (-r m)) =
      ∑ m : Fin d, A m (w (t - r m) - φ (-r m)) :=
    Finset.sum_congr rfl fun m _ ↦ congrArg (A m) <| congrArg (· - φ (-r m)) <|
      heq_w ⟨by linarith [ht.1, le_delayRadius r m], by linarith [ht.2, hr m]⟩
  have hw0 : w 0 = φ 0 := hwφ ⟨neg_nonpos.mpr (delayRadius_nonneg r), le_rfl⟩
  have hw_rm : ∀ m : Fin d, w (0 - r m) = φ (-r m) := fun m ↦ by
    rw [zero_sub]; exact hwφ ⟨neg_le_neg (le_delayRadius r m), neg_nonpos.mpr (hr m)⟩
  rw [psiRiemannLiouvilleIntegral_congr hcongr_rhs, hsum_eq]
  simp only [neutralDiff_def, hw0, hw_rm, map_sub, Finset.sum_sub_distrib]; abel
private lemma continuousOn_volterraRaw {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {φ : ℝ → E}
    {g : ℝ → E → E} {w : ℝ → E} (hα0 : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 ≤ r m) (hφ : ContinuousOn φ (Icc (-delayRadius r) 0))
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw : ContinuousOn w (Icc (-delayRadius r) T)) :
    ContinuousOn (volterraRaw α μ r A B F φ g w) (Icc (-delayRadius r) T) := by
  have hmax : ContinuousOn (fun t : ℝ ↦ max 0 t) (Icc (-delayRadius r) T) :=
    (continuous_const.max continuous_id).continuousOn
  have h1 : ContinuousOn (fun t : ℝ ↦ φ (min t 0)) (Icc (-delayRadius r) T) :=
    hφ.comp (continuous_id.min continuous_const).continuousOn fun t ht ↦
      ⟨le_min ht.1 (neg_nonpos.mpr (delayRadius_nonneg r)), min_le_right _ _⟩
  have h2 : ContinuousOn (fun t : ℝ ↦ ∑ m : Fin d, A m (w (max 0 t - r m) - φ (-r m)))
      (Icc (-delayRadius r) T) := by
    refine continuousOn_finsetSum Finset.univ fun m _ ↦ (A m).continuous.comp_continuousOn ?_
    refine (hw.comp (((continuous_const.max continuous_id).sub continuous_const).continuousOn)
      fun t ht ↦ ?_).sub continuousOn_const
    have h0t : max 0 t ∈ Icc 0 T := max_zero_mem_Icc hT ht.2
    exact ⟨by dsimp; linarith [h0t.1, le_delayRadius r m], by dsimp; linarith [h0t.2, hr m]⟩
  have hrhs := continuousOn_neutralSemilinearRhs_prod B F hw hr hg
  exact (h1.add h2).add ((continuousOn_psiRiemannLiouvilleIntegral hα0 hT hμ hrhs).comp hmax
    fun _ ht ↦ max_zero_mem_Icc hT ht.2)
private noncomputable def conjVolterra {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {φ : ℝ → E}
    {g : ℝ → E → E} (hα0 : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 ≤ r m) (hφ : ContinuousOn φ (Icc (-delayRadius r) 0))
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ)) (M lam : ℝ)
    (u : C(Icc (-delayRadius r) T, E)) : C(Icc (-delayRadius r) T, E) :=
  toWeightedMap r hT hμ M lam (volterraRaw α μ r A B F φ g (trajOf μ r hT M lam u))
    (continuousOn_volterraRaw A B F hα0 hT hμ hr hφ hg (continuousOn_trajOf r hT hμ M lam u))
@[simp] private lemma conjVolterra_apply {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {φ : ℝ → E}
    {g : ℝ → E → E} (hα0 : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 ≤ r m) (hφ : ContinuousOn φ (Icc (-delayRadius r) 0))
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ)) (M lam : ℝ)
    (u : C(Icc (-delayRadius r) T, E)) (t : Icc (-delayRadius r) T) :
    conjVolterra A B F hα0 hT hμ hr hφ hg M lam u t =
      (bieleckiWeight μ M lam t.1)⁻¹ •
        volterraRaw α μ r A B F φ g (trajOf μ r hT M lam u) t.1 := rfl
private lemma mapsTo_conjVolterra {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {φ : ℝ → E}
    {g : ℝ → E → E} (hα0 : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 ≤ r m) (hφ : ContinuousOn φ (Icc (-delayRadius r) 0))
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ)) (M lam : ℝ) :
    MapsTo (conjVolterra A B F hα0 hT hμ hr hφ hg M lam)
      (historySubspace r T φ) (historySubspace r T φ) := by
  intro u hu t ht
  have hwφ := eqOn_trajOf_history μ r hT M lam hu
  rw [conjVolterra_apply, bieleckiWeight_of_nonpos μ M lam ht, inv_one, one_smul]
  dsimp only [volterraRaw]
  rw [min_eq_left ht, max_eq_left ht, psiRiemannLiouvilleIntegral_same, add_zero]
  have hsum : ∑ m : Fin d, A m (trajOf μ r hT M lam u (0 - r m) - φ (-r m)) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      rw [zero_sub, hwφ ⟨neg_le_neg (le_delayRadius r m), neg_nonpos.mpr (hr m)⟩, sub_self,
        map_zero]
  rw [hsum, add_zero]
private lemma norm_neutralSemilinearRhs_trajOf_sub_le {T L : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)} {g : ℝ → E → E}
    (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 ≤ r m)
    (hL : ∀ t ∈ Icc 0 T, ∀ x y : E, ‖g t x - g t y‖ ≤ L * ‖x - y‖) {M lam : ℝ} (hM : 0 ≤ M)
    (hlam : 0 ≤ lam) (u₁ u₂ : C(Icc (-delayRadius r) T, E)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖neutralSemilinearRhs r B F g (trajOf μ r hT M lam u₁) s -
        neutralSemilinearRhs r B F g (trajOf μ r hT M lam u₂) s‖ ≤
      (‖B‖ + (∑ m : Fin d, ‖F m‖) + max 0 L + 1) * ‖u₁ - u₂‖ * bieleckiWeight μ M lam s := by
  let w₁ := trajOf μ r hT M lam u₁; let w₂ := trajOf μ r hT M lam u₂
  have hs_mem : s ∈ Icc (-delayRadius r) T :=
    ⟨(neg_nonpos.mpr (delayRadius_nonneg r)).trans hs.1, hs.2⟩
  have hw_sub : ‖w₁ s - w₂ s‖ ≤ bieleckiWeight μ M lam s * ‖u₁ - u₂‖ := by
    dsimp only [w₁, w₂]
    rw [trajOf_eq_of_mem μ r hT M lam u₁ hs_mem, trajOf_eq_of_mem μ r hT M lam u₂ hs_mem,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (bieleckiWeight_pos μ M lam s)]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (u₁ - u₂) ⟨s, hs_mem⟩)
      (bieleckiWeight_pos μ M lam s).le
  have hB := (B.le_opNorm (w₁ s - w₂ s)).trans (mul_le_mul_of_nonneg_left hw_sub (norm_nonneg B))
  have hg_sub := ((hL s hs (w₁ s) (w₂ s)).trans
    (mul_le_mul_of_nonneg_right (le_max_right 0 L) (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_left hw_sub (le_max_left 0 L))
  have hF_sum : ‖∑ m : Fin d, F m (w₁ (s - r m) - w₂ (s - r m))‖ ≤
      (∑ m : Fin d, ‖F m‖) * (bieleckiWeight μ M lam s * ‖u₁ - u₂‖) := by
    calc ‖∑ m : Fin d, F m (w₁ (s - r m) - w₂ (s - r m))‖
        ≤ ∑ m : Fin d, ‖F m (w₁ (s - r m) - w₂ (s - r m))‖ := norm_sum_le _ _
      _ ≤ ∑ m : Fin d, ‖F m‖ * (bieleckiWeight μ M lam s * ‖u₁ - u₂‖) := by
          refine Finset.sum_le_sum fun m _ ↦ (F m).le_opNorm _ |>.trans ?_
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg (F m))
          have hsm : s - r m ∈ Icc (-delayRadius r) T :=
            ⟨by linarith [hs.1, le_delayRadius r m], by linarith [hs.2, hr m]⟩
          dsimp only [w₁, w₂]
          rw [trajOf_eq_of_mem μ r hT M lam u₁ hsm, trajOf_eq_of_mem μ r hT M lam u₂ hsm,
            ← smul_sub, norm_smul, Real.norm_eq_abs,
            abs_of_pos (bieleckiWeight_pos μ M lam (s - r m))]
          exact mul_le_mul (bieleckiWeight_mono hT hμ hM hlam (by linarith [hr m]) hs.2)
            (ContinuousMap.norm_coe_le_norm (u₁ - u₂) ⟨s - r m, hsm⟩)
            (norm_nonneg _) (bieleckiWeight_pos μ M lam s).le
      _ = (∑ m : Fin d, ‖F m‖) * (bieleckiWeight μ M lam s * ‖u₁ - u₂‖) :=
          (Finset.sum_mul _ _ _).symm
  have heq : neutralSemilinearRhs r B F g w₁ s - neutralSemilinearRhs r B F g w₂ s =
      B (w₁ s - w₂ s) + ∑ m : Fin d, F m (w₁ (s - r m) - w₂ (s - r m)) +
        (g s (w₁ s) - g s (w₂ s)) := by
    simp only [neutralSemilinearRhs_def, map_sub, Finset.sum_sub_distrib]; abel
  rw [heq]
  have htri1 := norm_add_le (B (w₁ s - w₂ s) + ∑ m : Fin d, F m (w₁ (s - r m) - w₂ (s - r m)))
    (g s (w₁ s) - g s (w₂ s))
  have htri2 := norm_add_le (B (w₁ s - w₂ s)) (∑ m : Fin d, F m (w₁ (s - r m) - w₂ (s - r m)))
  have hextra := mul_nonneg (bieleckiWeight_pos μ M lam s).le (norm_nonneg (u₁ - u₂))
  linarith
private lemma contractingWith_conjVolterra {α T L : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)} {φ : ℝ → E}
    {g : ℝ → E → E} (hα0 : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 < r m) (hφ : ContinuousOn φ (Icc (-delayRadius r) 0))
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (hL : ∀ t ∈ Icc 0 T, ∀ x y : E, ‖g t x - g t y‖ ≤ L * ‖x - y‖)
    {M lam δ : ℝ} (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hδ : 0 < δ)
    (hM_bound : ∑ m : Fin d, ‖A m‖ * Real.exp (-M * r m) ≤ 1 / 4)
    (hlam_bound : (‖B‖ + (∑ m : Fin d, ‖F m‖) + max 0 L + 1) / Real.Gamma (α + 1) *
      (Real.exp (-lam * δ) * (μ T - μ 0) ^ α + δ ^ α) ≤ 1 / 4) :
    ContractingWith (1 / 2 : NNReal)
      ((mapsTo_conjVolterra A B F hα0 hT hμ (fun m ↦ (hr m).le) hφ hg M lam).restrict
        (conjVolterra A B F hα0 hT hμ (fun m ↦ (hr m).le) hφ hg M lam)
        (historySubspace r T φ) (historySubspace r T φ)) := by
  have hr_nn : ∀ m : Fin d, 0 ≤ r m := fun m ↦ (hr m).le
  let T_op := conjVolterra A B F hα0 hT hμ hr_nn hφ hg M lam
  have hmaps := mapsTo_conjVolterra A B F hα0 hT hμ hr_nn hφ hg M lam
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  change dist (T_op u₁.1) (T_op u₂.1) ≤ ((1 / 2 : NNReal) : ℝ) * dist u₁.1 u₂.1
  rw [dist_eq_norm, dist_eq_norm]
  have hK_nn : 0 ≤ ((1 / 2 : NNReal) : ℝ) * ‖u₁.1 - u₂.1‖ := by positivity
  rw [ContinuousMap.norm_le _ hK_nn]; intro t; rcases le_or_gt t.1 0 with ht0 | ht0
  · change ‖T_op u₁.1 t - T_op u₂.1 t‖ ≤ _
    rw [hmaps u₁.2 t ht0, hmaps u₂.2 t ht0, sub_self, norm_zero]; exact hK_nn
  · have ht_Icc : t.1 ∈ Icc 0 T := ⟨ht0.le, t.2.2⟩
    let w₁ := trajOf μ r hT M lam u₁.1; let w₂ := trajOf μ r hT M lam u₂.1
    let rhs₁ := neutralSemilinearRhs r B F g w₁; let rhs₂ := neutralSemilinearRhs r B F g w₂
    have hμ_t : IsFractionalScale μ 0 t.1 := hμ.mono (Icc_subset_Icc_right t.2.2)
    have hint₁ : PsiRiemannLiouvilleIntegrable α 0 μ rhs₁ t.1 :=
      psiRiemannLiouvilleIntegrable_of_continuousOn hα0 hμ_t
        ((continuousOn_neutralSemilinearRhs_prod B F
          (continuousOn_trajOf r hT hμ M lam u₁.1) hr_nn hg).mono
          (Icc_subset_Icc_right t.2.2))
    have hint₂ : PsiRiemannLiouvilleIntegrable α 0 μ rhs₂ t.1 :=
      psiRiemannLiouvilleIntegrable_of_continuousOn hα0 hμ_t
        ((continuousOn_neutralSemilinearRhs_prod B F
          (continuousOn_trajOf r hT hμ M lam u₂.1) hr_nn hg).mono
          (Icc_subset_Icc_right t.2.2))
    have hdiff_eq : (T_op u₁.1 - T_op u₂.1) t =
        (bieleckiWeight μ M lam t.1)⁻¹ • (∑ m : Fin d, A m (w₁ (t.1 - r m) - w₂ (t.1 - r m))) +
        (bieleckiWeight μ M lam t.1)⁻¹ • psiRiemannLiouvilleIntegral α 0 μ (rhs₁ - rhs₂) t.1 := by
      simp only [T_op, ContinuousMap.sub_apply, conjVolterra_apply]
      rw [psiRiemannLiouvilleIntegral_sub hint₁ hint₂, ← smul_add, ← smul_sub]
      dsimp only [volterraRaw, w₁, w₂, rhs₁, rhs₂]
      rw [min_eq_right ht0.le, max_eq_right ht0.le]
      congr 1; simp only [map_sub, Finset.sum_sub_distrib]; abel
    have hpart_A : ‖(bieleckiWeight μ M lam t.1)⁻¹ •
          ∑ m : Fin d, A m (w₁ (t.1 - r m) - w₂ (t.1 - r m))‖ ≤ (1 / 4) * ‖u₁.1 - u₂.1‖ := by
      have hw_inv : 0 < (bieleckiWeight μ M lam t.1)⁻¹ :=
        inv_pos.mpr (bieleckiWeight_pos μ M lam t.1)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_inv]
      calc (bieleckiWeight μ M lam t.1)⁻¹ *
              ‖∑ m : Fin d, A m (w₁ (t.1 - r m) - w₂ (t.1 - r m))‖
          ≤ (bieleckiWeight μ M lam t.1)⁻¹ *
              ∑ m : Fin d, ‖A m (w₁ (t.1 - r m) - w₂ (t.1 - r m))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw_inv.le
        _ = ∑ m : Fin d, (bieleckiWeight μ M lam t.1)⁻¹ *
              ‖A m (w₁ (t.1 - r m) - w₂ (t.1 - r m))‖ := Finset.mul_sum _ _ _
        _ ≤ ∑ m : Fin d, ‖A m‖ * Real.exp (-M * r m) * ‖u₁.1 - u₂.1‖ := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            have htm : t.1 - r m ∈ Icc (-delayRadius r) T :=
              ⟨by linarith [ht0.le, le_delayRadius r m], by linarith [t.2.2, hr_nn m]⟩
            rcases le_or_gt (t.1 - r m) 0 with hle | hgt
            · have heq12 : w₁ (t.1 - r m) = w₂ (t.1 - r m) := by
                have hrm0 : t.1 - r m ∈ Icc (-delayRadius r) 0 := ⟨htm.1, hle⟩
                dsimp only [w₁, w₂]
                rw [eqOn_trajOf_history μ r hT M lam u₁.2 hrm0,
                  eqOn_trajOf_history μ r hT M lam u₂.2 hrm0]
              rw [heq12, sub_self, map_zero, norm_zero, mul_zero]; positivity
            · have hsub_norm : ‖w₁ (t.1 - r m) - w₂ (t.1 - r m)‖ ≤
                  bieleckiWeight μ M lam (t.1 - r m) * ‖u₁.1 - u₂.1‖ := by
                dsimp only [w₁, w₂]
                rw [trajOf_eq_of_mem μ r hT M lam u₁.1 htm,
                  trajOf_eq_of_mem μ r hT M lam u₂.1 htm, ← smul_sub, norm_smul,
                  Real.norm_eq_abs, abs_of_pos (bieleckiWeight_pos μ M lam (t.1 - r m))]
                exact mul_le_mul_of_nonneg_left
                  (ContinuousMap.norm_coe_le_norm (u₁.1 - u₂.1) ⟨t.1 - r m, htm⟩)
                  (bieleckiWeight_pos μ M lam (t.1 - r m)).le
              have hratio := inv_bieleckiWeight_mul_delay_le (M := M) hμ hlam (hr_nn m) hgt t.2.2
              calc (bieleckiWeight μ M lam t.1)⁻¹ * ‖A m (w₁ (t.1 - r m) - w₂ (t.1 - r m))‖
                  ≤ (bieleckiWeight μ M lam t.1)⁻¹ *
                      (‖A m‖ * (bieleckiWeight μ M lam (t.1 - r m) * ‖u₁.1 - u₂.1‖)) := by
                    gcongr
                    exact ((A m).le_opNorm _).trans
                      (mul_le_mul_of_nonneg_left hsub_norm (norm_nonneg (A m)))
                _ = ‖A m‖ * ((bieleckiWeight μ M lam t.1)⁻¹ *
                      bieleckiWeight μ M lam (t.1 - r m)) * ‖u₁.1 - u₂.1‖ := by ring
                _ ≤ ‖A m‖ * Real.exp (-M * r m) * ‖u₁.1 - u₂.1‖ := by gcongr
        _ = (∑ m : Fin d, ‖A m‖ * Real.exp (-M * r m)) * ‖u₁.1 - u₂.1‖ :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / 4) * ‖u₁.1 - u₂.1‖ := mul_le_mul_of_nonneg_right hM_bound (norm_nonneg _)
    let K_lip : ℝ := ‖B‖ + (∑ m : Fin d, ‖F m‖) + max 0 L + 1
    have hK_lip_pos : 0 < K_lip := by
      have : 0 ≤ ‖B‖ + (∑ m : Fin d, ‖F m‖) + max 0 L := add_nonneg
        (add_nonneg (norm_nonneg B) (Finset.sum_nonneg fun m _ ↦ norm_nonneg (F m)))
        (le_max_left 0 L)
      linarith
    have hpart_int : ‖(bieleckiWeight μ M lam t.1)⁻¹ •
          psiRiemannLiouvilleIntegral α 0 μ (rhs₁ - rhs₂) t.1‖ ≤
        (1 / 4) * ‖u₁.1 - u₂.1‖ := by
      have hint_le := norm_inv_bieleckiWeight_psiIntegral_le hα0 hμ ht_Icc hM hlam hδ
        (mul_nonneg hK_lip_pos.le (norm_nonneg _)) fun s hs ↦
        norm_neutralSemilinearRhs_trajOf_sub_le hT hμ hr_nn hL hM hlam u₁.1 u₂.1
          ⟨hs.1.le, hs.2.le.trans t.2.2⟩
      calc ‖(bieleckiWeight μ M lam t.1)⁻¹ •
              psiRiemannLiouvilleIntegral α 0 μ (rhs₁ - rhs₂) t.1‖
          ≤ (K_lip * ‖u₁.1 - u₂.1‖) / Real.Gamma (α + 1) *
              (Real.exp (-lam * δ) * (μ T - μ 0) ^ α + δ ^ α) := hint_le
        _ = (K_lip / Real.Gamma (α + 1) *
              (Real.exp (-lam * δ) * (μ T - μ 0) ^ α + δ ^ α)) * ‖u₁.1 - u₂.1‖ := by ring
        _ ≤ (1 / 4) * ‖u₁.1 - u₂.1‖ := mul_le_mul_of_nonneg_right hlam_bound (norm_nonneg _)
    rw [hdiff_eq]
    have htri := norm_add_le
      ((bieleckiWeight μ M lam t.1)⁻¹ • ∑ m : Fin d, A m (w₁ (t.1 - r m) - w₂ (t.1 - r m)))
      ((bieleckiWeight μ M lam t.1)⁻¹ • psiRiemannLiouvilleIntegral α 0 μ (rhs₁ - rhs₂) t.1)
    have hcast : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [hcast]; linarith

end WeightedOperator

section FixedPointBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private lemma isSemilinearNeutralSol_trajOf_of_isFixedPt {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {φ : ℝ → E} {g : ℝ → E → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 ≤ r m)
    (hφ : ContinuousOn φ (Icc (-delayRadius r) 0))
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (M lam : ℝ) {u : C(Icc (-delayRadius r) T, E)} (hu : u ∈ historySubspace r T φ)
    (hfix : Function.IsFixedPt (conjVolterra A B F hα0 hT hμ hr hφ hg M lam) u) :
    IsSemilinearNeutralSol α T μ r A B F φ g (trajOf μ r hT M lam u) := by
  set w := trajOf μ r hT M lam u
  have hwφ : EqOn w φ (Icc (-delayRadius r) 0) := eqOn_trajOf_history μ r hT M lam hu
  rw [isSemilinearNeutralSol_iff_volterra_prod hα0 hα1 hμ hr hg]
  refine ⟨continuousOn_trajOf r hT hμ M lam u, hwφ, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Icc (-delayRadius r) T :=
    ⟨(neg_nonpos.mpr (delayRadius_nonneg r)).trans ht.1, ht.2⟩
  have hsmul := congrArg (fun x : E ↦ bieleckiWeight μ M lam t • x)
    (congrArg (fun v : C(Icc (-delayRadius r) T, E) ↦ v ⟨t, ht_mem⟩) hfix)
  simp only [conjVolterra_apply] at hsmul
  rw [smul_smul, mul_inv_cancel₀ (bieleckiWeight_ne_zero μ M lam t), one_smul,
    ← trajOf_eq_of_mem μ r hT M lam u ht_mem, show trajOf μ r hT M lam u = w from rfl] at hsmul
  dsimp only [volterraRaw] at hsmul
  rw [min_eq_right ht.1, max_eq_right ht.1] at hsmul
  have hw0 : w 0 = φ 0 := hwφ ⟨neg_nonpos.mpr (delayRadius_nonneg r), le_rfl⟩
  have hw_rm : ∀ m : Fin d, w (0 - r m) = φ (-r m) := fun m ↦ by
    rw [zero_sub]; exact hwφ ⟨neg_le_neg (le_delayRadius r m), neg_nonpos.mpr (hr m)⟩
  simp only [neutralDiff_def, hw0, hw_rm, map_sub, Finset.sum_sub_distrib] at hsmul ⊢
  rw [← hsmul]; abel
private lemma isFixedPt_toWeightedMap_of_isSemilinearNeutralSol {α T : ℝ} {μ : ℝ → ℝ}
    {d : ℕ} {r : Fin d → ℝ} {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E}
    {F : Fin d → (E →L[ℝ] E)} {φ : ℝ → E} {g : ℝ → E → E} {w : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 ≤ r m) (hφ : ContinuousOn φ (Icc (-delayRadius r) 0))
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (M lam : ℝ) (hsol : IsSemilinearNeutralSol α T μ r A B F φ g w) :
    Function.IsFixedPt (conjVolterra A B F hα0 hT hμ hr hφ hg M lam)
      (toWeightedMap r hT hμ M lam w (isSemilinearNeutralSol_iff.mp hsol).1) := by
  obtain ⟨hw_cont, hwφ, hvol⟩ :=
    (isSemilinearNeutralSol_iff_volterra_prod hα0 hα1 hμ hr hg).mp hsol
  have hu_mem := toWeightedMap_mem_historySubspace r hT hμ M lam hw_cont hwφ
  ext t
  rcases le_or_gt t.1 0 with ht0 | ht0
  · rw [mapsTo_conjVolterra A B F hα0 hT hμ hr hφ hg M lam hu_mem t ht0, hu_mem t ht0]
  · rw [conjVolterra_apply, toWeightedMap_apply]; congr 1
    rw [volterraRaw_trajOf_toWeightedMap A B F hT hμ hr M lam hw_cont hwφ ⟨ht0.le, t.2.2⟩]
    have hvt := hvol t.1 ⟨ht0.le, t.2.2⟩
    rw [neutralDiff_def] at hvt; rw [eq_add_of_sub_eq' hvt]; abel

end FixedPointBridge

/-! ### 3. Semilinear and Linear Global Existence and Uniqueness -/

section LinearSemilinearEquiv

/-- Equivalence between `IsLinearNeutralSol` with state-independent forcing $g : \mathbb{R} \to E$
and `IsSemilinearNeutralSol` with nonlinearity $(t, \_) \mapsto g(t)$. -/
theorem isLinearNeutralSol_iff_isSemilinearNeutralSol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {φ g w : ℝ → E} :
    IsLinearNeutralSol α T μ r A B F φ g w ↔
      IsSemilinearNeutralSol α T μ r A B F φ (fun t _ ↦ g t) w := by
  rw [isLinearNeutralSol_iff, isSemilinearNeutralSol_iff]
  simp only [neutralLinearRhs_def, neutralSemilinearRhs_def]

end LinearSemilinearEquiv

section WellPosedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Unconditional global existence of a continuous solution on $[-r, T]$ for the semilinear
$\mu$-neutral fractional multi-delayed system with positive delays $r_m > 0$, continuous initial
history $\varphi$, and globally Lipschitz nonlinearity $g$. -/
theorem exists_semilinearNeutralSol {α T L : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)} {φ : ℝ → E}
    {g : ℝ → E → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 < r m) (hφ : ContinuousOn φ (Icc (-delayRadius r) 0))
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (hL : ∀ t ∈ Icc 0 T, ∀ x y : E, ‖g t x - g t y‖ ≤ L * ‖x - y‖) :
    ∃ w : ℝ → E, IsSemilinearNeutralSol α T μ r A B F φ g w := by
  obtain ⟨M, hM, lam, hlam, δ, hδ, hM_bound, hlam_bound⟩ :=
    exists_bielecki_params hα0 hT hμ hr A B F L
  have hmaps := mapsTo_conjVolterra A B F hα0 hT hμ (fun m ↦ (hr m).le) hφ hg M lam
  have hcontr := contractingWith_conjVolterra hα0 hT hμ hr hφ hg hL hM hlam hδ hM_bound hlam_bound
  obtain ⟨u, hu_mem, hu_fix, _, _⟩ := hcontr.exists_fixedPoint'
    (isComplete_historySubspace r T φ) hmaps (baseHistory_mem_historySubspace r T hφ)
    (edist_ne_top _ _)
  exact ⟨trajOf μ r hT M lam u, isSemilinearNeutralSol_trajOf_of_isFixedPt hα0 hα1 hT hμ
    (fun m ↦ (hr m).le) hφ hg M lam hu_mem hu_fix⟩

/-- Uniqueness on $[-r, T]$ for solutions of the semilinear $\mu$-neutral fractional multi-delayed
system sharing the same initial history $\varphi$. -/
theorem eqOn_semilinearNeutralSol {α T L : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)} {φ : ℝ → E}
    {g : ℝ → E → E} {w₁ w₂ : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (hL : ∀ t ∈ Icc 0 T, ∀ x y : E, ‖g t x - g t y‖ ≤ L * ‖x - y‖)
    (hw₁ : IsSemilinearNeutralSol α T μ r A B F φ g w₁)
    (hw₂ : IsSemilinearNeutralSol α T μ r A B F φ g w₂) :
    EqOn w₁ w₂ (Icc (-delayRadius r) T) := by
  have hw₁_iff := isSemilinearNeutralSol_iff.mp hw₁
  have hw₂_iff := isSemilinearNeutralSol_iff.mp hw₂
  have hφ : ContinuousOn φ (Icc (-delayRadius r) 0) :=
    (hw₁_iff.1.mono (Icc_subset_Icc_right hT)).congr hw₁_iff.2.1.symm
  obtain ⟨M, hM, lam, hlam, δ, hδ, hM_bound, hlam_bound⟩ :=
    exists_bielecki_params hα0 hT hμ hr A B F L
  have hr_nn : ∀ m : Fin d, 0 ≤ r m := fun m ↦ (hr m).le
  have hmaps := mapsTo_conjVolterra A B F hα0 hT hμ hr_nn hφ hg M lam
  have hcontr := contractingWith_conjVolterra hα0 hT hμ hr hφ hg hL hM hlam hδ hM_bound hlam_bound
  let f_res := hmaps.restrict (conjVolterra A B F hα0 hT hμ hr_nn hφ hg M lam)
    (historySubspace r T φ) (historySubspace r T φ)
  let u₁ : historySubspace r T φ := ⟨toWeightedMap r hT hμ M lam w₁ hw₁_iff.1,
    toWeightedMap_mem_historySubspace r hT hμ M lam hw₁_iff.1 hw₁_iff.2.1⟩
  let u₂ : historySubspace r T φ := ⟨toWeightedMap r hT hμ M lam w₂ hw₂_iff.1,
    toWeightedMap_mem_historySubspace r hT hμ M lam hw₂_iff.1 hw₂_iff.2.1⟩
  have hfix₁ : Function.IsFixedPt f_res u₁ := Subtype.ext <|
    isFixedPt_toWeightedMap_of_isSemilinearNeutralSol hα0 hα1 hT hμ hr_nn hφ hg M lam hw₁
  have hfix₂ : Function.IsFixedPt f_res u₂ := Subtype.ext <|
    isFixedPt_toWeightedMap_of_isSemilinearNeutralSol hα0 hα1 hT hμ hr_nn hφ hg M lam hw₂
  have hu_eq : u₁.1 = u₂.1 := congrArg Subtype.val (hcontr.fixedPoint_unique' hfix₁ hfix₂)
  intro t ht
  rw [← eqOn_trajOf_toWeightedMap r hT hμ M lam hw₁_iff.1 ht,
    ← eqOn_trajOf_toWeightedMap r hT hμ M lam hw₂_iff.1 ht]
  change trajOf μ r hT M lam u₁.1 t = trajOf μ r hT M lam u₂.1 t; rw [hu_eq]

/-- Uniqueness on $[-r, T]$ for any two semilinear $\mu$-neutral fractional multi-delayed solutions
whose trajectories agree on the history interval $[-r, 0]$. -/
theorem eqOn_semilinearNeutralSol_of_eqOn {α T L : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)} {φ₁ φ₂ : ℝ → E}
    {g : ℝ → E → E} {w₁ w₂ : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (hL : ∀ t ∈ Icc 0 T, ∀ x y : E, ‖g t x - g t y‖ ≤ L * ‖x - y‖)
    (hw₁ : IsSemilinearNeutralSol α T μ r A B F φ₁ g w₁)
    (hw₂ : IsSemilinearNeutralSol α T μ r A B F φ₂ g w₂)
    (h0 : EqOn w₁ w₂ (Icc (-delayRadius r) 0)) : EqOn w₁ w₂ (Icc (-delayRadius r) T) := by
  have hw₁_iff := isSemilinearNeutralSol_iff.mp hw₁
  have hw₂_iff := isSemilinearNeutralSol_iff.mp hw₂
  exact eqOn_semilinearNeutralSol hα0 hα1 hT hμ hr hg hL hw₁
    (isSemilinearNeutralSol_iff.mpr ⟨hw₂_iff.1, h0.symm.trans hw₁_iff.2.1, hw₂_iff.2.2⟩)

/-- Unconditional global existence and uniqueness on $[-r, T]$ for the semilinear $\mu$-neutral
fractional multi-delayed system with positive delays $r_m > 0$, continuous initial history
$\varphi$, and globally Lipschitz nonlinearity $g$. -/
theorem exists_unique_semilinearNeutralSol {α T L : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)} {φ : ℝ → E}
    {g : ℝ → E → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 < r m) (hφ : ContinuousOn φ (Icc (-delayRadius r) 0))
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (hL : ∀ t ∈ Icc 0 T, ∀ x y : E, ‖g t x - g t y‖ ≤ L * ‖x - y‖) :
    ∃ w : ℝ → E, IsSemilinearNeutralSol α T μ r A B F φ g w ∧
      ∀ w' : ℝ → E, IsSemilinearNeutralSol α T μ r A B F φ g w' →
        EqOn w' w (Icc (-delayRadius r) T) := by
  obtain ⟨w, hw⟩ := exists_semilinearNeutralSol hα0 hα1 hT hμ hr hφ hg hL
  exact ⟨w, hw, fun w' hw' ↦ eqOn_semilinearNeutralSol hα0 hα1 hT hμ hr hg hL hw' hw⟩

/-- Global existence of a continuous solution on $[-r, T]$ for the nonhomogeneous linear
$\mu$-neutral fractional multi-delayed system with positive delays $r_m > 0$, continuous initial
history $\varphi$, and continuous forcing $g$ on $[0, T]$. -/
theorem exists_linearNeutralSol {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)} {φ g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 < r m) (hφ : ContinuousOn φ (Icc (-delayRadius r) 0))
    (hg : ContinuousOn g (Icc 0 T)) : ∃ w : ℝ → E, IsLinearNeutralSol α T μ r A B F φ g w := by
  obtain ⟨w, hw⟩ := exists_semilinearNeutralSol (g := fun t _ ↦ g t) (L := 0) hα0 hα1 hT hμ hr hφ
    (hg.comp continuous_fst.continuousOn fun _ hp ↦ hp.1) (fun _ _ _ _ ↦ by simp)
  exact ⟨w, isLinearNeutralSol_iff_isSemilinearNeutralSol.mpr hw⟩

/-- Uniqueness on $[-r, T]$ for solutions of the nonhomogeneous linear $\mu$-neutral fractional
multi-delayed system sharing the same initial history $\varphi$. -/
theorem eqOn_linearNeutralSol {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)} {φ g w₁ w₂ : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 < r m) (hg : ContinuousOn g (Icc 0 T))
    (hw₁ : IsLinearNeutralSol α T μ r A B F φ g w₁)
    (hw₂ : IsLinearNeutralSol α T μ r A B F φ g w₂) : EqOn w₁ w₂ (Icc (-delayRadius r) T) :=
  eqOn_semilinearNeutralSol (g := fun t _ ↦ g t) (L := 0) hα0 hα1 hT hμ hr
    (hg.comp continuous_fst.continuousOn fun _ hp ↦ hp.1) (fun _ _ _ _ ↦ by simp)
    (isLinearNeutralSol_iff_isSemilinearNeutralSol.mp hw₁)
    (isLinearNeutralSol_iff_isSemilinearNeutralSol.mp hw₂)

/-- Global existence and uniqueness on $[-r, T]$ for the nonhomogeneous linear $\mu$-neutral
fractional multi-delayed system with positive delays $r_m > 0$, continuous initial history
$\varphi$, and continuous forcing $g$ on $[0, T]$. -/
theorem exists_unique_linearNeutralSol {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)} {φ g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 < r m) (hφ : ContinuousOn φ (Icc (-delayRadius r) 0))
    (hg : ContinuousOn g (Icc 0 T)) :
    ∃ w : ℝ → E, IsLinearNeutralSol α T μ r A B F φ g w ∧
      ∀ w' : ℝ → E, IsLinearNeutralSol α T μ r A B F φ g w' →
        EqOn w' w (Icc (-delayRadius r) T) := by
  obtain ⟨w, hw⟩ := exists_linearNeutralSol hα0 hα1 hT hμ hr hφ hg
  exact ⟨w, hw, fun w' hw' ↦ eqOn_linearNeutralSol hα0 hα1 hT hμ hr hg hw' hw⟩

end WellPosedness

/-! ### 4. Uniform and Per-Trajectory Ulam–Hyers Stability -/

section UlamHyersStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Unconditional uniform Ulam–Hyers stability for the semilinear $\mu$-neutral fractional
multi-delayed system with positive delays $r_m > 0$ and globally Lipschitz nonlinearity $g$. -/
theorem isUlamHyersStable_semilinear {α T L : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)} {φ : ℝ → E}
    {g : ℝ → E → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 < r m) (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (hL : ∀ t ∈ Icc 0 T, ∀ x y : E, ‖g t x - g t y‖ ≤ L * ‖x - y‖) :
    IsUlamHyersStable α T μ r A B F φ g := by
  rw [isUlamHyersStable_iff]
  obtain ⟨M, hM, lam, hlam, δ, hδ, hM_bound, hlam_bound⟩ :=
    exists_bielecki_params hα0 hT hμ hr A B F L
  have hr_nn : ∀ m : Fin d, 0 ≤ r m := fun m ↦ (hr m).le
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hμ_nn : 0 ≤ μ T - μ 0 := sub_nonneg.mpr
    (hμ.strictMonoOn.monotoneOn (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)
  let C_int : ℝ := (μ T - μ 0) ^ α / Real.Gamma (α + 1)
  have hC_int_nn : 0 ≤ C_int := div_nonneg (Real.rpow_nonneg hμ_nn _) hG1.le
  let η : ℝ := bieleckiWeight μ M lam T * (2 * C_int) + 1
  have hη_pos : 0 < η := by
    have := mul_nonneg (bieleckiWeight_pos μ M lam T).le (by positivity : 0 ≤ 2 * C_int)
    linarith
  refine ⟨η, hη_pos, fun ε hε w hwφ hres ↦ ?_⟩
  have hw_cont : ContinuousOn w (Icc (-delayRadius r) T) := (isUlamHyersResidual_iff.mp hres).1
  have hφ : ContinuousOn φ (Icc (-delayRadius r) 0) :=
    (hw_cont.mono (Icc_subset_Icc_right hT)).congr hwφ.symm
  obtain ⟨z, hz_cont, hz_norm, _, hw_vol⟩ :=
    isUlamHyersResidual_exists_perturbation hα0 hα1 hμ hr_nn hε.le hg hres
  have hmaps := mapsTo_conjVolterra A B F hα0 hT hμ hr_nn hφ hg M lam
  have hcontr := contractingWith_conjVolterra hα0 hT hμ hr hφ hg hL hM hlam hδ hM_bound hlam_bound
  let uw : historySubspace r T φ := ⟨toWeightedMap r hT hμ M lam w hw_cont,
    toWeightedMap_mem_historySubspace r hT hμ M lam hw_cont hwφ⟩
  obtain ⟨u₀_val, hu₀_mem, hu₀_fix, _, _⟩ := hcontr.exists_fixedPoint'
    (isComplete_historySubspace r T φ) hmaps uw.2 (edist_ne_top _ _)
  let u₀ : historySubspace r T φ := ⟨u₀_val, hu₀_mem⟩
  have hu₀_fix' : Function.IsFixedPt
      (hmaps.restrict (conjVolterra A B F hα0 hT hμ hr_nn hφ hg M lam) _ _) u₀ :=
    Subtype.ext hu₀_fix
  let w₀ : ℝ → E := trajOf μ r hT M lam u₀_val
  have hw₀_sol : IsSemilinearNeutralSol α T μ r A B F φ g w₀ :=
    isSemilinearNeutralSol_trajOf_of_isFixedPt hα0 hα1 hT hμ hr_nn hφ hg M lam hu₀_mem hu₀_fix
  have heq_w : EqOn (trajOf μ r hT M lam uw.1) w (Icc (-delayRadius r) T) :=
    eqOn_trajOf_toWeightedMap r hT hμ M lam hw_cont
  have hres_dist : dist uw (hmaps.restrict
      (conjVolterra A B F hα0 hT hμ hr_nn hφ hg M lam) _ _ uw) ≤ C_int * ε := by
    change dist uw.1 (conjVolterra A B F hα0 hT hμ hr_nn hφ hg M lam uw.1) ≤ C_int * ε
    rw [dist_eq_norm, ContinuousMap.norm_le _ (mul_nonneg hC_int_nn hε.le)]
    intro t; rcases le_or_gt t.1 0 with ht0 | ht0
    · change ‖uw.1 t - conjVolterra A B F hα0 hT hμ hr_nn hφ hg M lam uw.1 t‖ ≤ _
      rw [uw.2 t ht0, hmaps uw.2 t ht0, sub_self, norm_zero]; exact mul_nonneg hC_int_nn hε.le
    · have ht_Icc : t.1 ∈ Icc 0 T := ⟨ht0.le, t.2.2⟩
      have hμ_t : IsFractionalScale μ 0 t.1 := hμ.mono (Icc_subset_Icc_right t.2.2)
      have hrhs_int : PsiRiemannLiouvilleIntegrable α 0 μ (neutralSemilinearRhs r B F g w) t.1 :=
        psiRiemannLiouvilleIntegrable_of_continuousOn hα0 hμ_t
          ((continuousOn_neutralSemilinearRhs_prod B F hw_cont hr_nn hg).mono
            (Icc_subset_Icc_right t.2.2))
      have hz_int : PsiRiemannLiouvilleIntegrable α 0 μ z t.1 :=
        psiRiemannLiouvilleIntegrable_of_continuousOn hα0 hμ_t
          (hz_cont.mono (Icc_subset_Icc_right t.2.2))
      have hvt := hw_vol t.1 ht_Icc
      change neutralDiff r A w t.1 = neutralDiff r A w 0 +
        psiRiemannLiouvilleIntegral α 0 μ (neutralSemilinearRhs r B F g w + z) t.1 at hvt
      rw [psiRiemannLiouvilleIntegral_add hrhs_int hz_int, neutralDiff_def] at hvt
      have hwt : w t.1 - volterraRaw α μ r A B F φ g (trajOf μ r hT M lam uw.1) t.1 =
          psiRiemannLiouvilleIntegral α 0 μ z t.1 := by
        rw [volterraRaw_trajOf_toWeightedMap A B F hT hμ hr_nn M lam hw_cont hwφ ht_Icc,
          eq_add_of_sub_eq' hvt]; abel
      have hdiff_pt : (uw.1 - conjVolterra A B F hα0 hT hμ hr_nn hφ hg M lam uw.1) t =
          (bieleckiWeight μ M lam t.1)⁻¹ • psiRiemannLiouvilleIntegral α 0 μ z t.1 := by
        simp only [uw, ContinuousMap.sub_apply, toWeightedMap_apply, conjVolterra_apply]
        rw [← smul_sub, hwt]
      rw [hdiff_pt, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (bieleckiWeight_pos μ M lam t.1))]
      have hinv_le : (bieleckiWeight μ M lam t.1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_bieleckiWeight hT hμ hM hlam ht0.le t.2.2)
      have hz_psi : ‖psiRiemannLiouvilleIntegral α 0 μ z t.1‖ ≤ C_int * ε := by
        have h1 := norm_psiRiemannLiouvilleIntegral_le hα0 ht0.le hμ_t fun s hs ↦
          hz_norm s ⟨hs.1.le, hs.2.le.trans t.2.2⟩
        have hμ_le := Real.rpow_le_rpow
          (sub_nonneg.mpr (hμ.strictMonoOn.monotoneOn (left_mem_Icc.mpr hT) ht_Icc ht0.le))
          (sub_le_sub_right
            (hμ.strictMonoOn.monotoneOn ht_Icc (right_mem_Icc.mpr hT) t.2.2) _) hα0.le
        calc ‖psiRiemannLiouvilleIntegral α 0 μ z t.1‖
            ≤ ε * (μ t.1 - μ 0) ^ α / Real.Gamma (α + 1) := h1
          _ ≤ ε * (μ T - μ 0) ^ α / Real.Gamma (α + 1) := by gcongr
          _ = C_int * ε := by dsimp only [C_int]; ring
      calc (bieleckiWeight μ M lam t.1)⁻¹ * ‖psiRiemannLiouvilleIntegral α 0 μ z t.1‖
          ≤ 1 * (C_int * ε) := mul_le_mul hinv_le hz_psi (norm_nonneg _) zero_le_one
        _ = C_int * ε := one_mul _
  have hdist_u : ‖uw.1 - u₀_val‖ ≤ 2 * C_int * ε := by
    have hfp := hcontr.dist_le_of_fixedPoint uw hu₀_fix'
    change dist uw.1 u₀_val ≤ _ / (1 - ((1 / 2 : NNReal) : ℝ)) at hfp
    rw [dist_eq_norm, show (1 : ℝ) - ((1 / 2 : NNReal) : ℝ) = 1 / 2 by norm_num] at hfp; linarith
  refine ⟨w₀, hw₀_sol, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Icc (-delayRadius r) T :=
    ⟨(neg_nonpos.mpr (delayRadius_nonneg r)).trans ht.1, ht.2⟩
  rw [← heq_w ht_mem]; dsimp only [w₀]
  rw [trajOf_eq_of_mem μ r hT M lam uw.1 ht_mem, trajOf_eq_of_mem μ r hT M lam u₀_val ht_mem,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (bieleckiWeight_pos μ M lam t)]
  calc bieleckiWeight μ M lam t * ‖uw.1 ⟨t, ht_mem⟩ - u₀_val ⟨t, ht_mem⟩‖
      ≤ bieleckiWeight μ M lam T * ‖uw.1 - u₀_val‖ := mul_le_mul
        (bieleckiWeight_mono hT hμ hM hlam ht.2 le_rfl) (ContinuousMap.norm_coe_le_norm
        (uw.1 - u₀_val) ⟨t, ht_mem⟩) (norm_nonneg _) (bieleckiWeight_pos μ M lam T).le
    _ ≤ bieleckiWeight μ M lam T * (2 * C_int * ε) :=
        mul_le_mul_of_nonneg_left hdist_u (bieleckiWeight_pos μ M lam T).le
    _ ≤ η * ε := by dsimp only [η]; linarith

/-- Per-trajectory Ulam–Hyers stability for the semilinear $\mu$-neutral fractional multi-delayed
system (with existential $\eta > 0$ after $(\varepsilon, w)$). -/
theorem isUlamHyersStable_weak_semilinear {α T L : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)} {φ : ℝ → E}
    {g : ℝ → E → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 < r m) (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (hL : ∀ t ∈ Icc 0 T, ∀ x y : E, ‖g t x - g t y‖ ≤ L * ‖x - y‖) :
    ∀ ε > 0, ∀ w : ℝ → E, EqOn w φ (Icc (-delayRadius r) 0) →
      IsUlamHyersResidual α T ε μ r A B F g w →
      ∃ w₀ : ℝ → E, IsSemilinearNeutralSol α T μ r A B F φ g w₀ ∧
        ∃ η > 0, ∀ t ∈ Icc 0 T, ‖w t - w₀ t‖ ≤ η * ε :=
  isUlamHyersStable_weak (isUlamHyersStable_semilinear hα0 hα1 hT hμ hr hg hL)

/-- Uniform Ulam–Hyers stability for the nonhomogeneous linear $\mu$-neutral fractional
multi-delayed system with positive delays $r_m > 0$ and continuous forcing $g$ on $[0, T]$. -/
theorem isUlamHyersStable_linear {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)} {φ g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 < r m) (hg : ContinuousOn g (Icc 0 T)) :
    IsUlamHyersStable α T μ r A B F φ (fun t _ ↦ g t) :=
  isUlamHyersStable_semilinear (g := fun t _ ↦ g t) (L := 0) hα0 hα1 hT hμ hr
    (hg.comp continuous_fst.continuousOn fun _ hp ↦ hp.1) (fun _ _ _ _ ↦ by simp)

end UlamHyersStability

end

end Papers.arxiv_2206_10002
