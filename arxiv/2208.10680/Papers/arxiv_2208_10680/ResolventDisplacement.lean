module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, "Projective splitting
   with backward, half-forward and proximal-Newton steps", arXiv:2208.10680v2,
   https://arxiv.org/abs/2208.10680. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone

/-!
# Resolvent Displacement Bounds and Problem B Test Function

Monteiro–Svaiter resolvent displacement and the Problem B scalar test function on real Hilbert
spaces under standard Lean axioms:

1. **Monteiro–Svaiter resolvent displacement**: `resDisplacement`
   ($\varphi(\rho, z) = \rho \|J_{\rho T}(z) - z\|$), positivity away from $\mathrm{zer}(T)$,
   degree-$(1, 2)$ step-size scaling bounds (`resDisplacement_bounds`), continuity on $(0, \infty)$
   (`continuousOn_resDisplacement`), and vanishing right-hand limit at $0$
   (`tendsto_resDisplacement_nhdsGT_zero`).
2. **Problem B test function**: `probBTestFun`
   ($\psi(\rho, z) = a \rho^2 + b \rho + \varphi(\rho, z)^2$), target-band predicate `IsProbBSol`,
   and degree-$(1, 4)$ step-size scaling bounds (`probBTestFun_bounds`).

## Main declarations

- Resolvent displacement: `resDisplacement`, `resDisplacement_def`, `resDisplacement_apply`,
  `resDisplacement_nonneg`, `resDisplacement_pos_iff`, `resDisplacement_bounds`,
  `continuousOn_resDisplacement`, `tendsto_resDisplacement_nhdsGT_zero`.
- Problem B test function: `probBTestFun`, `probBTestFun_def`, `probBTestFun_apply`, `IsProbBSol`,
  `isProbBSol_def`, `isProbBSol_iff`, `quadLinear_bounds`, `probBTestFun_bounds`.

## Source correspondence

Anchored to M. Marques Alves, *Projective splitting with backward, half-forward and proximal-Newton
steps*, `arXiv:2208.10680v2` (`main.tex`, Section 5.2):
- Problem B: `probBTestFun`, `IsProbBSol`.
- , : `resDisplacement`, `resDisplacement_bounds`,
  `continuousOn_resDisplacement`.
- , : `probBTestFun_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10680

open Filter Set Topology
open scoped InnerProductSpace

/-! ### 1. Monteiro–Svaiter Resolvent Displacement -/

section ResDisplacement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Monteiro–Svaiter resolvent displacement $\varphi(\rho, z) = \rho \|J_{\rho T}(z) - z\|$ of a
set-valued operator $T : H \to \mathcal{P}(H)$ at step size $\rho \in \mathbb{R}$ and point
$z \in H$. -/
noncomputable def resDisplacement (T : H → Set H) (ρ : ℝ) (z : H) : ℝ :=
  ρ * ‖MonotoneOperator.resolvent T ρ z - z‖

/-- Definitional unfolding of `resDisplacement`. -/
theorem resDisplacement_def (T : H → Set H) (ρ : ℝ) (z : H) :
    resDisplacement T ρ z = ρ * ‖MonotoneOperator.resolvent T ρ z - z‖ := rfl

@[simp]
theorem resDisplacement_apply (T : H → Set H) (ρ : ℝ) (z : H) :
    resDisplacement T ρ z = ρ * ‖MonotoneOperator.resolvent T ρ z - z‖ := rfl

/-- For nonnegative step size $\rho \ge 0$, `resDisplacement T ρ z` is nonnegative. -/
theorem resDisplacement_nonneg {T : H → Set H} {ρ : ℝ} (hρ : 0 ≤ ρ) (z : H) :
    0 ≤ resDisplacement T ρ z :=
  mul_nonneg hρ (norm_nonneg _)

section Complete

variable [CompleteSpace H]

/-- For a maximally monotone operator $T$ on a real Hilbert space and $\rho > 0$,
`resDisplacement T ρ z` is strictly positive if and only if $z \notin \mathrm{zer}(T)$. -/
theorem resDisplacement_pos_iff {T : H → Set H} (hT : MonotoneOperator.IsMaximalMonotone T)
    {ρ : ℝ} (hρ : 0 < ρ) {z : H} :
    0 < resDisplacement T ρ z ↔ z ∉ MonotoneOperator.zeroSet T := by
  rw [resDisplacement_def, mul_pos_iff_of_pos_left hρ, norm_sub_pos_iff]
  exact (hT.isFixedPt_resolvent_iff hρ).not

/-- Step-size scaling bounds for the resolvent displacement of a maximally monotone operator $T$ on
a real Hilbert space: for $0 < \mu < \rho$ and $z \in H$,
$\frac{\rho}{\mu} \varphi(\mu, z) \le \varphi(\rho, z) \le
\left(\frac{\rho}{\mu}\right)^2 \varphi(\mu, z)$. -/
theorem resDisplacement_bounds {T : H → Set H} (hT : MonotoneOperator.IsMaximalMonotone T)
    {μ ρ : ℝ} (hμ : 0 < μ) (hμρ : μ < ρ) (z : H) :
    ρ / μ * resDisplacement T μ z ≤ resDisplacement T ρ z ∧
      resDisplacement T ρ z ≤ (ρ / μ) ^ 2 * resDisplacement T μ z := by
  have hρ : 0 < ρ := hμ.trans hμρ
  set dμ : H := z - MonotoneOperator.resolvent T μ z
  set dρ : H := z - MonotoneOperator.resolvent T ρ z
  have hmemμ : μ⁻¹ • dμ ∈ T (MonotoneOperator.resolvent T μ z) := hT.sub_resolvent_mem hμ z
  have hmemρ : ρ⁻¹ • dρ ∈ T (MonotoneOperator.resolvent T ρ z) := hT.sub_resolvent_mem hρ z
  have hmono : 0 ≤ ⟪MonotoneOperator.resolvent T ρ z - MonotoneOperator.resolvent T μ z,
      ρ⁻¹ • dρ - μ⁻¹ • dμ⟫_ℝ := hT.isSetMonotone hmemρ hmemμ
  have hdiff : MonotoneOperator.resolvent T ρ z - MonotoneOperator.resolvent T μ z = dμ - dρ := by
    simp only [dμ, dρ]; abel
  rw [hdiff] at hmono
  have hmul : 0 ≤ μ * ρ * ⟪dμ - dρ, ρ⁻¹ • dρ - μ⁻¹ • dμ⟫_ℝ :=
    mul_nonneg (mul_pos hμ hρ).le hmono
  have hexp : μ * ρ * ⟪dμ - dρ, ρ⁻¹ • dρ - μ⁻¹ • dμ⟫_ℝ =
      (μ + ρ) * ⟪dμ, dρ⟫_ℝ - ρ * ‖dμ‖ ^ 2 - μ * ‖dρ‖ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm dρ dμ]
    have hμ0 : μ ≠ 0 := hμ.ne'
    have hρ0 : ρ ≠ 0 := hρ.ne'
    field_simp
    ring
  have hcs : ⟪dμ, dρ⟫_ℝ ≤ ‖dμ‖ * ‖dρ‖ := real_inner_le_norm dμ dρ
  have hquad : (‖dρ‖ - ‖dμ‖) * (μ * ‖dρ‖ - ρ * ‖dμ‖) ≤ 0 := by
    have h1 : (μ + ρ) * ⟪dμ, dρ⟫_ℝ ≤ (μ + ρ) * (‖dμ‖ * ‖dρ‖) :=
      mul_le_mul_of_nonneg_left hcs (by linarith)
    nlinarith [hexp]
  have hd_le : ‖dμ‖ ≤ ‖dρ‖ := by
    by_contra hlt
    push Not at hlt
    have hpos1 : ‖dρ‖ - ‖dμ‖ < 0 := by linarith
    have hpos2 : μ * ‖dρ‖ - ρ * ‖dμ‖ < 0 := by
      have h0 : 0 ≤ ‖dρ‖ := norm_nonneg dρ
      nlinarith
    nlinarith [mul_pos_of_neg_of_neg hpos1 hpos2]
  have hd_upper : μ * ‖dρ‖ ≤ ρ * ‖dμ‖ := by
    by_contra hgt
    push Not at hgt
    have hpos2 : 0 < μ * ‖dρ‖ - ρ * ‖dμ‖ := by linarith
    have hpos1 : 0 < ‖dρ‖ - ‖dμ‖ := by
      have h0 : 0 ≤ ‖dμ‖ := norm_nonneg dμ
      nlinarith
    nlinarith [mul_pos hpos1 hpos2]
  have hnormμ : ‖MonotoneOperator.resolvent T μ z - z‖ = ‖dμ‖ := norm_sub_rev _ _
  have hnormρ : ‖MonotoneOperator.resolvent T ρ z - z‖ = ‖dρ‖ := norm_sub_rev _ _
  rw [resDisplacement_def, resDisplacement_def, hnormμ, hnormρ]
  constructor
  · have hcancel : ρ / μ * (μ * ‖dμ‖) = ρ * ‖dμ‖ := by
      have hμ0 : μ ≠ 0 := hμ.ne'
      field_simp
    rw [hcancel]
    exact mul_le_mul_of_nonneg_left hd_le hρ.le
  · have hrhs : (ρ / μ) ^ 2 * (μ * ‖dμ‖) = ρ * (ρ * ‖dμ‖ / μ) := by
      have hμ0 : μ ≠ 0 := hμ.ne'
      field_simp
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hμ).mpr (by linarith)) hρ.le

/-- For a maximally monotone operator $T$ on a real Hilbert space and $z \in H$, the resolvent
displacement $\rho \mapsto \varphi(\rho, z)$ is continuous on $(0, \infty)$. -/
theorem continuousOn_resDisplacement {T : H → Set H} (hT : MonotoneOperator.IsMaximalMonotone T)
    (z : H) :
    ContinuousOn (fun ρ ↦ resDisplacement T ρ z) (Set.Ioi 0) := by
  rw [isOpen_Ioi.continuousOn_iff]
  intro ρ₀ hρ₀
  rw [Set.mem_Ioi] at hρ₀
  let a : ℝ → ℝ := fun ρ ↦ ρ / ρ₀ * resDisplacement T ρ₀ z
  let b : ℝ → ℝ := fun ρ ↦ (ρ / ρ₀) ^ 2 * resDisplacement T ρ₀ z
  have ha_cont : Continuous a := (continuous_id.div_const ρ₀).mul continuous_const
  have hb_cont : Continuous b := ((continuous_id.div_const ρ₀).pow 2).mul continuous_const
  have ha0 : a ρ₀ = resDisplacement T ρ₀ z := by
    simp only [a, div_self hρ₀.ne', one_mul]
  have hb0 : b ρ₀ = resDisplacement T ρ₀ z := by
    simp only [b, div_self hρ₀.ne', one_pow, one_mul]
  have hlow_lim : Tendsto (fun ρ ↦ min (a ρ) (b ρ)) (𝓝 ρ₀) (𝓝 (resDisplacement T ρ₀ z)) := by
    simpa [ha0, hb0] using (ha_cont.min hb_cont).tendsto ρ₀
  have hhigh_lim : Tendsto (fun ρ ↦ max (a ρ) (b ρ)) (𝓝 ρ₀) (𝓝 (resDisplacement T ρ₀ z)) := by
    simpa [ha0, hb0] using (ha_cont.max hb_cont).tendsto ρ₀
  have hbd : ∀ᶠ ρ in 𝓝 ρ₀,
      min (a ρ) (b ρ) ≤ resDisplacement T ρ z ∧ resDisplacement T ρ z ≤ max (a ρ) (b ρ) := by
    filter_upwards [Ioi_mem_nhds hρ₀] with ρ hρ
    rw [Set.mem_Ioi] at hρ
    rcases lt_trichotomy ρ ρ₀ with hlt | rfl | hgt
    · obtain ⟨h1, h2⟩ := resDisplacement_bounds hT hρ hlt z
      have hb_le : b ρ ≤ resDisplacement T ρ z := by
        have hpos : 0 < (ρ₀ / ρ) ^ 2 := sq_pos_of_pos (div_pos hρ₀ hρ)
        have hmul := (div_le_iff₀' hpos).mpr h2
        convert hmul using 1
        have hρ0 : ρ ≠ 0 := hρ.ne'
        have hρ₀0 : ρ₀ ≠ 0 := hρ₀.ne'
        simp only [b]; field_simp
      have ha_ge : resDisplacement T ρ z ≤ a ρ := by
        have hpos : 0 < ρ₀ / ρ := div_pos hρ₀ hρ
        have hmul := (le_div_iff₀' hpos).mpr h1
        convert hmul using 1
        have hρ0 : ρ ≠ 0 := hρ.ne'
        have hρ₀0 : ρ₀ ≠ 0 := hρ₀.ne'
        simp only [a]; field_simp
      exact ⟨min_le_of_right_le hb_le, le_max_of_le_left ha_ge⟩
    · simp [ha0, hb0]
    · obtain ⟨h1, h2⟩ := resDisplacement_bounds hT hρ₀ hgt z
      exact ⟨min_le_of_left_le h1, le_max_of_le_right h2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim
    (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)

/-- For a maximally monotone operator $T$ on a real Hilbert space and $z \in H$,
$\lim_{\rho \to 0^+} \varphi(\rho, z) = 0$. -/
theorem tendsto_resDisplacement_nhdsGT_zero {T : H → Set H}
    (hT : MonotoneOperator.IsMaximalMonotone T) (z : H) :
    Tendsto (fun ρ ↦ resDisplacement T ρ z) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (g := fun ρ ↦ ρ * resDisplacement T 1 z) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact resDisplacement_nonneg (Set.mem_Ioi.mp hρ).le z
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
    have h1 := (resDisplacement_bounds hT hρ.1 hρ.2 z).1
    have hmul := mul_le_mul_of_nonneg_left h1 hρ.1.le
    rwa [one_div, ← mul_assoc, mul_inv_cancel₀ hρ.1.ne', one_mul] at hmul
  · simpa using (continuous_id.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds).mul_const
      (resDisplacement T 1 z)

end Complete

end ResDisplacement

/-! ### 2. Problem B Test Function and Degree-(1, 4) Bounds -/

section ProbBTestFun

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The scalar test function $\psi(\rho, z) = a \rho^2 + b \rho + \varphi(\rho, z)^2$ governing the
step-size inclusion subproblem for $T : H \to \mathcal{P}(H)$. -/
noncomputable def probBTestFun (T : H → Set H) (a b ρ : ℝ) (z : H) : ℝ :=
  a * ρ ^ 2 + b * ρ + (resDisplacement T ρ z) ^ 2

/-- Definitional unfolding of `probBTestFun`. -/
theorem probBTestFun_def (T : H → Set H) (a b ρ : ℝ) (z : H) :
    probBTestFun T a b ρ z = a * ρ ^ 2 + b * ρ + (resDisplacement T ρ z) ^ 2 := rfl

@[simp]
theorem probBTestFun_apply (T : H → Set H) (a b ρ : ℝ) (z : H) :
    probBTestFun T a b ρ z = a * ρ ^ 2 + b * ρ + (resDisplacement T ρ z) ^ 2 := rfl

/-- Predicate asserting that $\rho > 0$ satisfies the target-band inequalities
$\theta_{\mathrm{low}} \le \psi(\rho, z) \le \theta_{\mathrm{high}}$. -/
def IsProbBSol (T : H → Set H) (a b θ_low θ_high : ℝ) (z : H) (ρ : ℝ) : Prop :=
  0 < ρ ∧ θ_low ≤ probBTestFun T a b ρ z ∧ probBTestFun T a b ρ z ≤ θ_high

/-- Definitional unfolding of `IsProbBSol`. -/
theorem isProbBSol_def (T : H → Set H) (a b θ_low θ_high : ℝ) (z : H) (ρ : ℝ) :
    IsProbBSol T a b θ_low θ_high z ρ ↔
      0 < ρ ∧ θ_low ≤ probBTestFun T a b ρ z ∧ probBTestFun T a b ρ z ≤ θ_high := Iff.rfl

@[simp, grind =]
theorem isProbBSol_iff {T : H → Set H} {a b θ_low θ_high : ℝ} {z : H} {ρ : ℝ} :
    IsProbBSol T a b θ_low θ_high z ρ ↔
      0 < ρ ∧ θ_low ≤ probBTestFun T a b ρ z ∧ probBTestFun T a b ρ z ≤ θ_high := Iff.rfl

/-- Degree-$(1, 4)$ multiplicative step-size scaling bounds for nonnegative quadratic-linear
polynomials $a \rho^2 + b \rho$ ($a, b \ge 0$, $0 < \mu < \rho$). -/
theorem quadLinear_bounds {a b μ ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hμ : 0 < μ) (hμρ : μ < ρ) :
    ρ / μ * (a * μ ^ 2 + b * μ) ≤ a * ρ ^ 2 + b * ρ ∧
      a * ρ ^ 2 + b * ρ ≤ (ρ / μ) ^ 4 * (a * μ ^ 2 + b * μ) := by
  have hρ : 0 < ρ := hμ.trans hμρ
  have hr_gt : 1 < ρ / μ := (one_lt_div hμ).mpr hμρ
  have hr2_le : (ρ / μ) ^ 2 ≤ (ρ / μ) ^ 4 := pow_le_pow_right₀ hr_gt.le (by omega)
  have hr1_le : ρ / μ ≤ (ρ / μ) ^ 4 := by
    simpa using pow_le_pow_right₀ hr_gt.le (by omega : 1 ≤ 4)
  have hμ0 : μ ≠ 0 := hμ.ne'
  constructor
  · have ht1 : ρ / μ * (a * μ ^ 2) ≤ a * ρ ^ 2 := by
      have heq : ρ / μ * (a * μ ^ 2) = a * ρ * μ := by field_simp
      rw [heq]
      have haρ : 0 ≤ a * ρ := mul_nonneg ha hρ.le
      nlinarith
    have ht2 : ρ / μ * (b * μ) = b * ρ := by field_simp
    linarith
  · have ht1 : a * ρ ^ 2 ≤ (ρ / μ) ^ 4 * (a * μ ^ 2) := by
      have heq : a * ρ ^ 2 = (ρ / μ) ^ 2 * (a * μ ^ 2) := by field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_right hr2_le (mul_nonneg ha (sq_nonneg μ))
    have ht2 : b * ρ ≤ (ρ / μ) ^ 4 * (b * μ) := by
      have heq : b * ρ = (ρ / μ) * (b * μ) := by field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_right hr1_le (mul_nonneg hb hμ.le)
    linarith

/-- Degree-$(1, 4)$ step-size scaling bounds for `probBTestFun`: for a maximally monotone operator
$T$ on a real Hilbert space, $a, b \ge 0$, $0 < \mu < \rho$, and $z \in H$,
$\frac{\rho}{\mu} \psi(\mu, z) \le \psi(\rho, z) \le
\left(\frac{\rho}{\mu}\right)^4 \psi(\mu, z)$. -/
theorem probBTestFun_bounds [CompleteSpace H] {T : H → Set H}
    (hT : MonotoneOperator.IsMaximalMonotone T) {a b μ ρ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hμ : 0 < μ) (hμρ : μ < ρ) (z : H) :
    ρ / μ * probBTestFun T a b μ z ≤ probBTestFun T a b ρ z ∧
      probBTestFun T a b ρ z ≤ (ρ / μ) ^ 4 * probBTestFun T a b μ z := by
  have hρ : 0 < ρ := hμ.trans hμρ
  obtain ⟨hφ_low, hφ_high⟩ := resDisplacement_bounds hT hμ hμρ z
  obtain ⟨hq_low, hq_high⟩ := quadLinear_bounds ha hb hμ hμρ
  have hφμ_nn : 0 ≤ resDisplacement T μ z := resDisplacement_nonneg hμ.le z
  have hφρ_nn : 0 ≤ resDisplacement T ρ z := resDisplacement_nonneg hρ.le z
  have hr_gt : 1 < ρ / μ := (one_lt_div hμ).mpr hμρ
  have hr_nn : 0 ≤ ρ / μ := by positivity
  rw [probBTestFun_def, probBTestFun_def]
  constructor
  · have ht3 : ρ / μ * (resDisplacement T μ z) ^ 2 ≤ (resDisplacement T ρ z) ^ 2 := by
      have hstep1 : ρ / μ * (resDisplacement T μ z) ^ 2 ≤
          (ρ / μ * resDisplacement T μ z) ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith
      exact hstep1.trans (pow_le_pow_left₀ (mul_nonneg hr_nn hφμ_nn) hφ_low 2)
    linarith
  · have ht3 : (resDisplacement T ρ z) ^ 2 ≤ (ρ / μ) ^ 4 * (resDisplacement T μ z) ^ 2 := by
      have hsq : ((ρ / μ) ^ 2 * resDisplacement T μ z) ^ 2 =
          (ρ / μ) ^ 4 * (resDisplacement T μ z) ^ 2 := by ring
      rw [← hsq]
      exact pow_le_pow_left₀ hφρ_nn hφ_high 2
    linarith

end ProbBTestFun

end Papers.arxiv_2208_10680
