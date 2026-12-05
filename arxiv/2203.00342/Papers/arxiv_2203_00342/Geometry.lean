module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Guille-Escuret, Adam Ibrahim,
   Baptiste Goujaud, and Ioannis Mitliagkas, "Gradient Descent Is Optimal Under Lower Restricted
   Secant Inequality And Upper Error Bound", arXiv:2203.00342, https://arxiv.org/abs/2203.00342.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2203_00342.Defs

import Papers.arxiv_2203_00342.Interpolation

/-!
# Feasible Minimizer Disk/Ball Geometry and the $L / \mu = \sqrt{2}$ Phase Transition

This module formalizes the geometric disk/ball characterizations of $C_{\mathrm{RSI}}$
(`Papers.arxiv_2203_00342.rsiDisk`) and $C_{\mathrm{EB}}$
(`Papers.arxiv_2203_00342.ebBall`), singleton-minimizer interpolability
(`Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_singleton_grad_iff`), and the exact
one-step worst-case minimax geometry across the phase transition $L / \mu = \sqrt{2}$ from
Section 5.1 of Guille-Escuret, Ibrahim, Goujaud, and Mitliagkas
(arXiv:2203.00342).

## Main declarations

- `Papers.arxiv_2203_00342.ebBall`, `Papers.arxiv_2203_00342.ebBall_def`,
  `Papers.arxiv_2203_00342.notMem_ebBall_iff`,
  `Papers.arxiv_2203_00342.div_le_norm_sub_of_notMem_ebBall`,
  `Papers.arxiv_2203_00342.rsiDisk`, `Papers.arxiv_2203_00342.rsiDisk_def`,
  `Papers.arxiv_2203_00342.mem_rsiDisk_iff`,
  `Papers.arxiv_2203_00342.norm_sub_le_div_of_mem_rsiDisk`,
  `Papers.arxiv_2203_00342.feasibleMinSet`, `Papers.arxiv_2203_00342.feasibleMinSet_def`,
  `Papers.arxiv_2203_00342.mem_feasibleMinSet_iff`,
  `Papers.arxiv_2203_00342.mem_feasibleMinSet_iff_ineq`,
  `Papers.arxiv_2203_00342.sub_one_div_smul_mem_feasibleMinSet`,
  `Papers.arxiv_2203_00342.feasibleMinSet_nonempty`,
  `Papers.arxiv_2203_00342.isClosed_feasibleMinSet`,
  `Papers.arxiv_2203_00342.isBounded_feasibleMinSet`,
  `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_singleton_grad_iff`,
  `Papers.arxiv_2203_00342.oneStepWorstRatio`, `Papers.arxiv_2203_00342.oneStepWorstRatio_def`,
  `Papers.arxiv_2203_00342.nonempty_image_div_feasibleMinSet`,
  `Papers.arxiv_2203_00342.bddAbove_image_div_feasibleMinSet`,
  `Papers.arxiv_2203_00342.oneStepWorstRatio_gdStep`,
  `Papers.arxiv_2203_00342.lt_oneStepWorstRatio_of_ne_gdStep`,
  `Papers.arxiv_2203_00342.oneStepWorstDist`, `Papers.arxiv_2203_00342.oneStepWorstDist_def`,
  `Papers.arxiv_2203_00342.nonempty_image_norm_sub_feasibleMinSet`,
  `Papers.arxiv_2203_00342.bddAbove_image_norm_sub_feasibleMinSet`,
  `Papers.arxiv_2203_00342.oneStepWorstDist_halfInvStep_of_sqrt_two_le`,
  `Papers.arxiv_2203_00342.lt_oneStepWorstDist_of_ne_halfInvStep`,
  `Papers.arxiv_2203_00342.oneStepWorstDist_gdStep_of_sqrt_two_lt`,
  `Papers.arxiv_2203_00342.half_div_lt_oneStepWorstDist_gdStep_of_sqrt_two_lt`,
  `Papers.arxiv_2203_00342.div_halfInvStep_oneStepWorstDist_eq`,
  `Papers.arxiv_2203_00342.oneStepWorstDist_gdStep_of_le_sqrt_two`,
  `Papers.arxiv_2203_00342.lt_oneStepWorstDist_of_ne_gdStep_of_le_sqrt_two`,
  `Papers.arxiv_2203_00342.gdStep_unique_min_ratio_and_dist_of_le_sqrt_two`.

## Source correspondence

- `sections/lower_bound.tex` (, `\eqref{eq:rem1}`,
  , , , ): all
  declarations above.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_00342

/-! ### Feasible Minimizer Geometry $C_{\mathrm{RSI}} \setminus C_{\mathrm{EB}}$ -/

section EbBall

variable {E : Type*} [NormedAddCommGroup E]

/-- The open ball $C_{\mathrm{EB}}(x_0, g_0, L) = B(x_0, \frac{\|g_0\|}{L})$ excluded by the upper
error bound inequality at `(x₀, g₀)`. -/
noncomputable def ebBall (x₀ g₀ : E) (L : ℝ) : Set E :=
  Metric.ball x₀ (‖g₀‖ / L)

/-- Definitional unfolding of `Papers.arxiv_2203_00342.ebBall`. -/
theorem ebBall_def (x₀ g₀ : E) (L : ℝ) :
    ebBall x₀ g₀ L = Metric.ball x₀ (‖g₀‖ / L) :=
  rfl

@[simp, grind =]
theorem notMem_ebBall_iff {x₀ g₀ xStar : E} {L : ℝ} (hL : 0 < L) :
    xStar ∉ ebBall x₀ g₀ L ↔ ‖g₀‖ ≤ L * ‖x₀ - xStar‖ := by
  rw [ebBall_def, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm, div_le_iff₀' hL]

/-- Every point `xStar ∉ ebBall x₀ g₀ L` (`0 < L`) satisfies `‖g₀‖ / L ≤ ‖x₀ - xStar‖`. -/
theorem div_le_norm_sub_of_notMem_ebBall {x₀ g₀ xStar : E} {L : ℝ} (hL : 0 < L)
    (hx : xStar ∉ ebBall x₀ g₀ L) :
    ‖g₀‖ / L ≤ ‖x₀ - xStar‖ :=
  (div_le_iff₀' hL).mpr ((notMem_ebBall_iff hL).mp hx)

end EbBall

section FeasibleGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed ball $C_{\mathrm{RSI}}(x_0, g_0, \mu) = \overline{B}(x_0 - \frac{1}{2\mu} g_0,
\frac{\|g_0\|}{2\mu})$ of candidate minimizers compatible with the lower restricted secant
inequality at `(x₀, g₀)`. -/
noncomputable def rsiDisk (x₀ g₀ : E) (μ : ℝ) : Set E :=
  Metric.closedBall (x₀ - (1 / (2 * μ)) • g₀) (‖g₀‖ / (2 * μ))

/-- Definitional unfolding of `Papers.arxiv_2203_00342.rsiDisk`. -/
theorem rsiDisk_def (x₀ g₀ : E) (μ : ℝ) :
    rsiDisk x₀ g₀ μ = Metric.closedBall (x₀ - (1 / (2 * μ)) • g₀) (‖g₀‖ / (2 * μ)) :=
  rfl

private lemma norm_rsiCenter_sub_le {x₀ g₀ xStar : E} {μ : ℝ} (hx : xStar ∈ rsiDisk x₀ g₀ μ) :
    ‖x₀ - (1 / (2 * μ)) • g₀ - xStar‖ ≤ ‖g₀‖ / (2 * μ) := by
  rw [rsiDisk_def, Metric.mem_closedBall, dist_comm, dist_eq_norm] at hx
  exact hx

@[simp, grind =]
theorem mem_rsiDisk_iff {x₀ g₀ xStar : E} {μ : ℝ} (hμ : 0 < μ) :
    xStar ∈ rsiDisk x₀ g₀ μ ↔ μ * ‖x₀ - xStar‖ ^ 2 ≤ inner ℝ g₀ (x₀ - xStar) := by
  have h2μ : 0 < 2 * μ := by positivity
  rw [rsiDisk_def, Metric.mem_closedBall, dist_comm, dist_eq_norm,
    show (x₀ - (1 / (2 * μ)) • g₀) - xStar = (x₀ - xStar) - (1 / (2 * μ)) • g₀ by abel]
  have hrad_nonneg : 0 ≤ ‖g₀‖ / (2 * μ) := div_nonneg (norm_nonneg g₀) h2μ.le
  have hsq_iff : ‖(x₀ - xStar) - (1 / (2 * μ)) • g₀‖ ≤ ‖g₀‖ / (2 * μ) ↔
      ‖(x₀ - xStar) - (1 / (2 * μ)) • g₀‖ ^ 2 ≤ (‖g₀‖ / (2 * μ)) ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
      fun h ↦ by nlinarith [norm_nonneg ((x₀ - xStar) - (1 / (2 * μ)) • g₀)]⟩
  rw [hsq_iff, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
    Real.norm_of_nonneg (one_div_nonneg.mpr h2μ.le), mul_pow,
    show (1 / (2 * μ)) ^ 2 * ‖g₀‖ ^ 2 = (‖g₀‖ / (2 * μ)) ^ 2 by ring]
  constructor <;> intro h
  · have hdiv : ‖x₀ - xStar‖ ^ 2 ≤ (1 / μ) * inner ℝ g₀ (x₀ - xStar) := by
      linarith [show 2 * (1 / (2 * μ) * inner ℝ g₀ (x₀ - xStar)) =
        (1 / μ) * inner ℝ g₀ (x₀ - xStar) by ring]
    have hm := mul_le_mul_of_nonneg_left hdiv hμ.le
    rwa [← mul_assoc, mul_one_div_cancel hμ.ne', one_mul] at hm
  · have hm := mul_le_mul_of_nonneg_left h (one_div_nonneg.mpr hμ.le)
    rw [← mul_assoc, one_div_mul_cancel hμ.ne', one_mul] at hm
    linarith [show 2 * (1 / (2 * μ) * inner ℝ g₀ (x₀ - xStar)) =
      (1 / μ) * inner ℝ g₀ (x₀ - xStar) by ring]

/-- Every point `xStar ∈ rsiDisk x₀ g₀ μ` (`0 < μ`) satisfies `‖x₀ - xStar‖ ≤ ‖g₀‖ / μ`. -/
theorem norm_sub_le_div_of_mem_rsiDisk {x₀ g₀ xStar : E} {μ : ℝ} (hμ : 0 < μ)
    (hx : xStar ∈ rsiDisk x₀ g₀ μ) :
    ‖x₀ - xStar‖ ≤ ‖g₀‖ / μ := by
  have hrsi := (mem_rsiDisk_iff hμ).mp hx
  rcases eq_or_lt_of_le (norm_nonneg (x₀ - xStar)) with h0 | hpos
  · rw [← h0]; exact div_nonneg (norm_nonneg g₀) hμ.le
  · have hcs : (μ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ ≤ ‖g₀‖ * ‖x₀ - xStar‖ := by
      linarith [hrsi, real_inner_le_norm g₀ (x₀ - xStar),
        show μ * ‖x₀ - xStar‖ ^ 2 = (μ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ by ring]
    exact (le_div_iff₀' hμ).mpr (le_of_mul_le_mul_right hcs hpos)

/-- The feasible minimizer set $C_{\mathrm{RSI}}(x_0, g_0, \mu) \setminus
C_{\mathrm{EB}}(x_0, g_0, L)$ of candidate minimizer locations compatible with both
$\mathrm{RSI}^-(\mu)$ and $\mathrm{EB}^+(L)$ at `(x₀, g₀)`. -/
noncomputable def feasibleMinSet (x₀ g₀ : E) (μ L : ℝ) : Set E :=
  rsiDisk x₀ g₀ μ \ ebBall x₀ g₀ L

/-- Definitional unfolding of `Papers.arxiv_2203_00342.feasibleMinSet`. -/
theorem feasibleMinSet_def (x₀ g₀ : E) (μ L : ℝ) :
    feasibleMinSet x₀ g₀ μ L = rsiDisk x₀ g₀ μ \ ebBall x₀ g₀ L :=
  rfl

@[simp, grind =]
theorem mem_feasibleMinSet_iff {x₀ g₀ xStar : E} {μ L : ℝ} :
    xStar ∈ feasibleMinSet x₀ g₀ μ L ↔ xStar ∈ rsiDisk x₀ g₀ μ ∧ xStar ∉ ebBall x₀ g₀ L :=
  Iff.rfl

/-- Algebraic characterization of membership in `Papers.arxiv_2203_00342.feasibleMinSet` when `0 <
μ` and
`0 < L`: `xStar ∈ feasibleMinSet x₀ g₀ μ L` holds if and only if
`μ * ‖x₀ - xStar‖ ^ 2 ≤ inner ℝ g₀ (x₀ - xStar)` and `‖g₀‖ ≤ L * ‖x₀ - xStar‖`. -/
theorem mem_feasibleMinSet_iff_ineq {x₀ g₀ xStar : E} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    xStar ∈ feasibleMinSet x₀ g₀ μ L ↔
      μ * ‖x₀ - xStar‖ ^ 2 ≤ inner ℝ g₀ (x₀ - xStar) ∧ ‖g₀‖ ≤ L * ‖x₀ - xStar‖ := by
  rw [mem_feasibleMinSet_iff, mem_rsiDisk_iff hμ, notMem_ebBall_iff hL]

/-- For `0 < μ ≤ L`, the antipodal boundary point `x₀ - (1 / μ) • g₀` of `rsiDisk x₀ g₀ μ` belongs
to `feasibleMinSet x₀ g₀ μ L`. -/
theorem sub_one_div_smul_mem_feasibleMinSet (x₀ g₀ : E) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    x₀ - (1 / μ) • g₀ ∈ feasibleMinSet x₀ g₀ μ L := by
  have hL : 0 < L := hμ.trans_le hμL
  rw [mem_feasibleMinSet_iff_ineq hμ hL, sub_sub_cancel]
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hμ.le), mul_pow,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact le_of_eq (by field_simp [hμ.ne'])
  · rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hμ.le), ← mul_assoc, one_div,
      ← div_eq_mul_inv]
    exact le_mul_of_one_le_left (norm_nonneg g₀) ((one_le_div hμ).mpr hμL)

/-- For `0 < μ ≤ L`, `feasibleMinSet x₀ g₀ μ L` is nonempty. -/
theorem feasibleMinSet_nonempty (x₀ g₀ : E) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    (feasibleMinSet x₀ g₀ μ L).Nonempty :=
  ⟨x₀ - (1 / μ) • g₀, sub_one_div_smul_mem_feasibleMinSet x₀ g₀ hμ hμL⟩

/-- `feasibleMinSet x₀ g₀ μ L` is closed for all `x₀ g₀ : E` and `μ L : ℝ`. -/
theorem isClosed_feasibleMinSet (x₀ g₀ : E) (μ L : ℝ) :
    IsClosed (feasibleMinSet x₀ g₀ μ L) :=
  Metric.isClosed_closedBall.sdiff Metric.isOpen_ball

/-- `feasibleMinSet x₀ g₀ μ L` is bounded (`Bornology.IsBounded`) for all `x₀ g₀ : E` and
`μ L : ℝ`. -/
theorem isBounded_feasibleMinSet (x₀ g₀ : E) (μ L : ℝ) :
    Bornology.IsBounded (feasibleMinSet x₀ g₀ μ L) :=
  Metric.isBounded_closedBall.subset Set.sdiff_subset

end FeasibleGeometry

section SingletonInterpolability

/-- Singleton-minimizer interpolability characterization on `EuclideanSpace ℝ (Fin d)`: for
`0 < μ ≤ L`, a point `xStar` is the unique global minimizer (`globalMinSet f = {xStar}`) of some
`f ∈ lowerRSI μ ∩ upperEB L` satisfying `gradient f x₀ = g₀` if and only if
`xStar ∈ feasibleMinSet x₀ g₀ μ L`. -/
theorem exists_mem_lowerRSI_inter_upperEB_singleton_grad_iff {d : ℕ} {μ L : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (x₀ g₀ xStar : EuclideanSpace ℝ (Fin d)) :
    (∃ f ∈ lowerRSI μ ∩ upperEB L, globalMinSet f = {xStar} ∧ gradient f x₀ = g₀) ↔
      xStar ∈ feasibleMinSet x₀ g₀ μ L := by
  have hL : 0 < L := hμ.trans_le hμL
  rw [mem_feasibleMinSet_iff_ineq hμ hL]
  refine ⟨?_, fun ⟨hrsi, heb⟩ ↦ ?_⟩
  · rintro ⟨f, hf, hmin, hgrad⟩
    have hp_rsi := projGlobalMin_of_globalMinSet_singleton
      (mem_convexMinClass_of_mem_lowerRSI hf.1) hmin x₀
    have hp_eb := projGlobalMin_of_globalMinSet_singleton
      (mem_convexMinClass_of_mem_upperEB hf.2) hmin x₀
    have hrsi := mul_norm_sub_projGlobalMin_sq_le_inner_of_mem_lowerRSI hf.1 x₀
    have heb := norm_gradient_le_mul_norm_sub_projGlobalMin_of_mem_upperEB hf.2 x₀
    rw [hp_rsi, hgrad] at hrsi; rw [hp_eb, hgrad] at heb
    exact ⟨hrsi, heb⟩
  · have hinj : Function.Injective (fun _ : Fin 1 ↦ x₀) := fun a b _ ↦ Subsingleton.elim a b
    obtain ⟨f, hf, hmin, hfg⟩ := exists_mem_lowerRSI_inter_upperEB_singleton_min (n := 0) hμ hμL
      xStar (x := fun _ ↦ x₀) (g := fun _ ↦ g₀)
      (fVal := fun _ ↦ (μ + L) / 4 * ‖x₀ - xStar‖ ^ 2) hinj
      (fun _ ↦ heb) (fun _ ↦ hrsi) (fun _ ↦ rfl)
    exact ⟨f, hf, hmin, (hfg 0).2⟩

end SingletonInterpolability

/-! ### Antipodal Sphere Helpers on `EuclideanSpace ℝ (Fin d)` (`2 ≤ d`) -/

section EuclideanSphereHelpers

private lemma sqrt_sub_sq_div_eq {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    Real.sqrt (L ^ 2 - μ ^ 2) / L = Real.sqrt (1 - μ ^ 2 / L ^ 2) := by
  have hL : 0 < L := hμ.trans_le hμL
  rw [show L ^ 2 - μ ^ 2 = L ^ 2 * (1 - μ ^ 2 / L ^ 2) by field_simp [hL.ne'],
    Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le, mul_div_cancel_left₀ _ hL.ne']

private lemma exists_unit_ortho {d : ℕ} (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ inner ℝ u v = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by injection h with h01; omega
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ (1 : ℝ)
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)
  have he₀_norm : ‖e₀‖ = 1 := horth.1 i₀
  have he₁_norm : ‖e₁‖ = 1 := horth.1 i₁
  have he₀₁ : inner ℝ e₀ e₁ = 0 := horth.2 hi_ne
  let a : ℝ := inner ℝ e₀ v
  let b : ℝ := inner ℝ e₁ v
  by_cases hab : a = 0 ∧ b = 0
  · exact ⟨e₀, he₀_norm, hab.1⟩
  · have hpos : 0 < b ^ 2 + a ^ 2 := by
      rcases not_and_or.mp hab with ha | hb
      · exact add_pos_of_nonneg_of_pos (sq_nonneg b) (sq_pos_of_ne_zero ha)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hb) (sq_nonneg a)
    let w : EuclideanSpace ℝ (Fin d) := b • e₀ - a • e₁
    have hw_sq : ‖w‖ ^ 2 = b ^ 2 + a ^ 2 := by
      dsimp only [w]
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs, he₀_norm, he₁_norm, one_pow, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, he₀₁]; ring
    have hw_pos : 0 < ‖w‖ := by
      by_contra hnp
      rw [le_antisymm (not_lt.mp hnp) (norm_nonneg w)] at hw_sq; linarith
    have hw_in : inner ℝ w v = 0 := by
      dsimp only [w, a, b]; rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]; ring
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    · rw [real_inner_smul_left, hw_in, mul_zero]

private lemma exists_unit_ortho_and_lt_norm_sub {d : ℕ} (hd : 2 ≤ d)
    (g₀ c x₁ : EuclideanSpace ℝ (Fin d)) (hx₁ : x₁ ≠ c) {r : ℝ} (hr : 0 ≤ r) :
    ∃ w : EuclideanSpace ℝ (Fin d),
      ‖w‖ = 1 ∧ inner ℝ w g₀ = 0 ∧ r < ‖x₁ - (c + r • w)‖ := by
  obtain ⟨u, hu_norm, hu_orth⟩ := exists_unit_ortho hd g₀
  have hvc_pos : 0 < ‖x₁ - c‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx₁))
  rcases le_or_gt (inner ℝ (x₁ - c) u) 0 with hle | hgt
  · refine ⟨u, hu_norm, hu_orth, ?_⟩
    have hsq : r ^ 2 < ‖x₁ - (c + r • u)‖ ^ 2 := by
      rw [show x₁ - (c + r • u) = (x₁ - c) - r • u by abel, norm_sub_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_of_nonneg hr, mul_pow, hu_norm, one_pow,
        mul_one]; nlinarith
    nlinarith [norm_nonneg (x₁ - (c + r • u))]
  · refine ⟨-u, by rw [norm_neg, hu_norm], by rw [inner_neg_left, hu_orth, neg_zero], ?_⟩
    have hsq : r ^ 2 < ‖x₁ - (c + r • (-u))‖ ^ 2 := by
      rw [smul_neg, show x₁ - (c + -(r • u)) = (x₁ - c) + r • u by abel, norm_add_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_of_nonneg hr, mul_pow, hu_norm, one_pow,
        mul_one]; nlinarith
    nlinarith [norm_nonneg (x₁ - (c + r • (-u)))]

private lemma gdSphere_mem_feasibleMinSet_and_norm {d : ℕ}
    {x₀ g₀ w : EuclideanSpace ℝ (Fin d)} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hw_norm : ‖w‖ = 1) (hw_orth : inner ℝ w g₀ = 0) :
    let c₀ := x₀ - (μ / L ^ 2) • g₀
    let r₀ := Real.sqrt (L ^ 2 - μ ^ 2) / L ^ 2 * ‖g₀‖
    c₀ + r₀ • w ∈ feasibleMinSet x₀ g₀ μ L ∧
      ‖x₀ - (c₀ + r₀ • w)‖ = ‖g₀‖ / L ∧
      ‖c₀ - (c₀ + r₀ • w)‖ = r₀ := by
  intro c₀ r₀
  have hL : 0 < L := hμ.trans_le hμL
  have hsub_nonneg : 0 ≤ L ^ 2 - μ ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hμ.le hμL 2)
  have hr₀_nonneg : 0 ≤ r₀ := by dsimp only [r₀]; positivity
  have hr₀_sq : r₀ ^ 2 = (L ^ 2 - μ ^ 2) / L ^ 4 * ‖g₀‖ ^ 2 := by
    dsimp only [r₀]; rw [mul_pow, div_pow, Real.sq_sqrt hsub_nonneg]; ring
  have hgw : inner ℝ g₀ w = 0 := by rw [real_inner_comm, hw_orth]
  have hdiff : x₀ - (c₀ + r₀ • w) = (μ / L ^ 2) • g₀ - r₀ • w := by dsimp only [c₀]; abel
  have hnorm_sq : ‖x₀ - (c₀ + r₀ • w)‖ ^ 2 = (‖g₀‖ / L) ^ 2 := by
    rw [hdiff, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hgw, mul_zero,
      mul_zero, mul_zero, sub_zero, norm_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg hμ.le (sq_nonneg L)), Real.norm_of_nonneg hr₀_nonneg,
      mul_pow, mul_pow, hw_norm, one_pow, mul_one, hr₀_sq]
    field_simp [hL.ne']; ring
  have hnorm_eq : ‖x₀ - (c₀ + r₀ • w)‖ = ‖g₀‖ / L := by
    have hnonneg : 0 ≤ ‖g₀‖ / L := div_nonneg (norm_nonneg g₀) hL.le
    nlinarith [norm_nonneg (x₀ - (c₀ + r₀ • w))]
  refine ⟨?_, hnorm_eq, ?_⟩
  · rw [mem_feasibleMinSet_iff_ineq hμ hL, hnorm_eq]
    refine ⟨?_, le_of_eq (mul_div_cancel₀ ‖g₀‖ hL.ne').symm⟩
    rw [hdiff, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_smul_right, hgw, mul_zero, sub_zero]
    exact le_of_eq (by field_simp [hL.ne'])
  · rw [show c₀ - (c₀ + r₀ • w) = -(r₀ • w) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hr₀_nonneg, hw_norm, mul_one]

private lemma rsiEquator_mem_feasibleMinSet {d : ℕ}
    {x₀ g₀ w : EuclideanSpace ℝ (Fin d)} {μ L : ℝ} (hμ : 0 < μ) (hratio : Real.sqrt 2 ≤ L / μ)
    (hw_norm : ‖w‖ = 1) (hw_orth : inner ℝ w g₀ = 0) :
    let c₁ := x₀ - (1 / (2 * μ)) • g₀
    let r₁ := ‖g₀‖ / (2 * μ)
    c₁ + r₁ • w ∈ feasibleMinSet x₀ g₀ μ L := by
  intro c₁ r₁
  have hmul : Real.sqrt 2 * μ ≤ L := (le_div_iff₀ hμ).mp hratio
  have hL : 0 < L := (mul_pos (Real.sqrt_pos.mpr two_pos) hμ).trans_le hmul
  have hr₁_nonneg : 0 ≤ r₁ := by dsimp only [r₁]; positivity
  have hgw : inner ℝ g₀ w = 0 := by rw [real_inner_comm, hw_orth]
  have h2μ2_le : 2 * μ ^ 2 ≤ L ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rwa [mul_pow, Real.sq_sqrt two_pos.le] at hsq
  rw [mem_feasibleMinSet_iff]
  refine ⟨?_, ?_⟩
  · rw [rsiDisk_def, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr₁_nonneg, hw_norm, mul_one]
  · rw [notMem_ebBall_iff hL]
    have hdiff : x₀ - (c₁ + r₁ • w) = (1 / (2 * μ)) • g₀ - r₁ • w := by dsimp only [c₁]; abel
    have hnorm_sq : ‖x₀ - (c₁ + r₁ • w)‖ ^ 2 = ‖g₀‖ ^ 2 / (2 * μ ^ 2) := by
      rw [hdiff, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hgw, mul_zero,
        mul_zero, mul_zero, sub_zero, norm_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hr₁_nonneg, mul_pow, mul_pow,
        hw_norm, one_pow, mul_one]
      dsimp only [r₁]; field_simp [hμ.ne']; ring
    have hsq_le : ‖g₀‖ ^ 2 ≤ (L * ‖x₀ - (c₁ + r₁ • w)‖) ^ 2 := by
      rw [mul_pow, hnorm_sq]
      calc ‖g₀‖ ^ 2 = (2 * μ ^ 2) / (2 * μ ^ 2) * ‖g₀‖ ^ 2 := by field_simp [hμ.ne']
        _ ≤ L ^ 2 / (2 * μ ^ 2) * ‖g₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right h2μ2_le (by positivity)) (sq_nonneg ‖g₀‖)
        _ = L ^ 2 * (‖g₀‖ ^ 2 / (2 * μ ^ 2)) := by ring
    have hprod_nonneg : 0 ≤ L * ‖x₀ - (c₁ + r₁ • w)‖ := mul_nonneg hL.le (norm_nonneg _)
    nlinarith [norm_nonneg g₀]

private lemma norm_gdStep_sub_sq_le_of_mem_rsiDisk {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x₀ g₀ xStar : E} {μ L : ℝ} (hμ : 0 < μ)
    (hx : xStar ∈ rsiDisk x₀ g₀ μ) :
    ‖(x₀ - (μ / L ^ 2) • g₀) - xStar‖ ^ 2 ≤
      (1 - 2 * μ ^ 2 / L ^ 2) * ‖x₀ - xStar‖ ^ 2 + (μ ^ 2 / L ^ 4) * ‖g₀‖ ^ 2 := by
  have hrsi := (mem_rsiDisk_iff hμ).mp hx
  have hexp : ‖(x₀ - (μ / L ^ 2) • g₀) - xStar‖ ^ 2 =
      ‖x₀ - xStar‖ ^ 2 - 2 * (μ / L ^ 2) * inner ℝ g₀ (x₀ - xStar) +
        (μ ^ 2 / L ^ 4) * ‖g₀‖ ^ 2 := by
    rw [show (x₀ - (μ / L ^ 2) • g₀) - xStar = (x₀ - xStar) - (μ / L ^ 2) • g₀ by abel,
      norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
      Real.norm_of_nonneg (div_nonneg hμ.le (sq_nonneg L)), mul_pow]; ring
  have hm := mul_le_mul_of_nonneg_left hrsi (show 0 ≤ 2 * (μ / L ^ 2) by positivity)
  linarith [hexp, show 2 * (μ / L ^ 2) * (μ * ‖x₀ - xStar‖ ^ 2) =
    (2 * μ ^ 2 / L ^ 2) * ‖x₀ - xStar‖ ^ 2 by ring,
    show (1 - 2 * μ ^ 2 / L ^ 2) * ‖x₀ - xStar‖ ^ 2 =
      ‖x₀ - xStar‖ ^ 2 - (2 * μ ^ 2 / L ^ 2) * ‖x₀ - xStar‖ ^ 2 by ring]

end EuclideanSphereHelpers

/-! ### One-Step Worst-Case Relative Ratio Minimax (`\eqref{eq:rem1}`) -/

section OneStepWorstRatio

/-- Worst-case one-step relative distance ratio
$\sup_{x^* \in C_{\mathrm{RSI}} \setminus C_{\mathrm{EB}}} \frac{\|x_1 - x^*\|_2}{\|x_0 - x^*\|_2}$
over all singleton-interpolable minimizer locations compatible with `(x₀, g₀)` in
$\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$. -/
noncomputable def oneStepWorstRatio {d : ℕ} (x₀ g₀ : EuclideanSpace ℝ (Fin d)) (μ L : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun xStar ↦ ‖x₁ - xStar‖ / ‖x₀ - xStar‖) '' feasibleMinSet x₀ g₀ μ L)

/-- Definitional unfolding of `Papers.arxiv_2203_00342.oneStepWorstRatio`. -/
theorem oneStepWorstRatio_def {d : ℕ} (x₀ g₀ : EuclideanSpace ℝ (Fin d)) (μ L : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) :
    oneStepWorstRatio x₀ g₀ μ L x₁ =
      sSup ((fun xStar ↦ ‖x₁ - xStar‖ / ‖x₀ - xStar‖) '' feasibleMinSet x₀ g₀ μ L) :=
  rfl

/-- For `0 < μ ≤ L`, the relative-ratio image set defining
`Papers.arxiv_2203_00342.oneStepWorstRatio` is
nonempty. -/
theorem nonempty_image_div_feasibleMinSet {d : ℕ} (x₀ g₀ : EuclideanSpace ℝ (Fin d)) {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (x₁ : EuclideanSpace ℝ (Fin d)) :
    ((fun xStar ↦ ‖x₁ - xStar‖ / ‖x₀ - xStar‖) '' feasibleMinSet x₀ g₀ μ L).Nonempty :=
  (feasibleMinSet_nonempty x₀ g₀ hμ hμL).image _

/-- For `0 < μ ≤ L` and `g₀ ≠ 0`, the relative-ratio image set defining
`Papers.arxiv_2203_00342.oneStepWorstRatio` is bounded above (`BddAbove`). -/
theorem bddAbove_image_div_feasibleMinSet {d : ℕ} (x₀ g₀ : EuclideanSpace ℝ (Fin d)) {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hg₀ : g₀ ≠ 0) (x₁ : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun xStar ↦ ‖x₁ - xStar‖ / ‖x₀ - xStar‖) '' feasibleMinSet x₀ g₀ μ L) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hg₀
  refine ⟨L * ‖x₁ - x₀‖ / ‖g₀‖ + 1, ?_⟩
  rintro _ ⟨xStar, hx, rfl⟩
  have hlow : ‖g₀‖ / L ≤ ‖x₀ - xStar‖ :=
    div_le_norm_sub_of_notMem_ebBall hL (mem_feasibleMinSet_iff.mp hx).2
  have hpos : 0 < ‖x₀ - xStar‖ := (div_pos hg₀_pos hL).trans_le hlow
  have htri : ‖x₁ - xStar‖ ≤ ‖x₁ - x₀‖ + ‖x₀ - xStar‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x₁ - x₀) (x₀ - xStar)
  have hquot : ‖x₁ - x₀‖ / ‖x₀ - xStar‖ ≤ ‖x₁ - x₀‖ / (‖g₀‖ / L) :=
    div_le_div_of_nonneg_left (norm_nonneg _) (div_pos hg₀_pos hL) hlow
  calc ‖x₁ - xStar‖ / ‖x₀ - xStar‖
      ≤ (‖x₁ - x₀‖ + ‖x₀ - xStar‖) / ‖x₀ - xStar‖ := div_le_div_of_nonneg_right htri hpos.le
    _ = ‖x₁ - x₀‖ / ‖x₀ - xStar‖ + 1 := by rw [add_div, div_self hpos.ne']
    _ ≤ ‖x₁ - x₀‖ / (‖g₀‖ / L) + 1 := by linarith
    _ = L * ‖x₁ - x₀‖ / ‖g₀‖ + 1 := by rw [div_div_eq_mul_div, mul_comm]

/-- For `2 ≤ d`, `0 < μ < L`, and `g₀ ≠ 0`, the constant-step gradient descent update
`x₁ = x₀ - (μ / L ^ 2) • g₀` achieves worst-case one-step relative ratio
`Real.sqrt (1 - μ ^ 2 / L ^ 2)`. -/
theorem oneStepWorstRatio_gdStep {d : ℕ} (hd : 2 ≤ d) {x₀ g₀ : EuclideanSpace ℝ (Fin d)}
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (hg₀ : g₀ ≠ 0) :
    oneStepWorstRatio x₀ g₀ μ L (x₀ - (μ / L ^ 2) • g₀) = Real.sqrt (1 - μ ^ 2 / L ^ 2) := by
  have hL : 0 < L := hμ.trans hμL
  have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hg₀
  have hrate_nonneg : 0 ≤ 1 - μ ^ 2 / L ^ 2 := by
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hL)]
    exact pow_le_pow_left₀ hμ.le hμL.le 2
  set x₁ := x₀ - (μ / L ^ 2) • g₀
  rw [oneStepWorstRatio_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_image_div_feasibleMinSet x₀ g₀ hμ hμL.le x₁) ?_
    rintro _ ⟨xStar, hx, rfl⟩
    obtain ⟨hx_rsi, hx_eb⟩ := mem_feasibleMinSet_iff.mp hx
    have heb := (notMem_ebBall_iff hL).mp hx_eb
    have hxp_pos : 0 < ‖x₀ - xStar‖ := (div_pos hg₀_pos hL).trans_le ((div_le_iff₀' hL).mpr heb)
    have heb_sq : (μ ^ 2 / L ^ 4) * ‖g₀‖ ^ 2 ≤ (μ ^ 2 / L ^ 2) * ‖x₀ - xStar‖ ^ 2 := by
      calc (μ ^ 2 / L ^ 4) * ‖g₀‖ ^ 2
          ≤ (μ ^ 2 / L ^ 4) * (L ^ 2 * ‖x₀ - xStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (norm_nonneg g₀) heb 2).trans_eq (mul_pow L _ 2))
              (by positivity)
        _ = (μ ^ 2 / L ^ 2) * ‖x₀ - xStar‖ ^ 2 := by field_simp [hL.ne']
    have hsq_le : ‖x₁ - xStar‖ ^ 2 ≤ (Real.sqrt (1 - μ ^ 2 / L ^ 2) * ‖x₀ - xStar‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrate_nonneg]
      linarith [norm_gdStep_sub_sq_le_of_mem_rsiDisk (L := L) hμ hx_rsi, heb_sq,
        show (1 - 2 * μ ^ 2 / L ^ 2) * ‖x₀ - xStar‖ ^ 2 + (μ ^ 2 / L ^ 2) * ‖x₀ - xStar‖ ^ 2 =
          (1 - μ ^ 2 / L ^ 2) * ‖x₀ - xStar‖ ^ 2 by ring]
    have hnorm_le : ‖x₁ - xStar‖ ≤ Real.sqrt (1 - μ ^ 2 / L ^ 2) * ‖x₀ - xStar‖ := by
      have hrhs : 0 ≤ Real.sqrt (1 - μ ^ 2 / L ^ 2) * ‖x₀ - xStar‖ := by positivity
      nlinarith [norm_nonneg (x₁ - xStar)]
    exact (div_le_iff₀ hxp_pos).mpr hnorm_le
  · obtain ⟨u, hu_norm, hu_orth⟩ := exists_unit_ortho hd g₀
    obtain ⟨hmem, hnorm0, hnorm1⟩ :=
      gdSphere_mem_feasibleMinSet_and_norm (x₀ := x₀) hμ hμL.le hu_norm hu_orth
    have hval : ‖x₁ - (x₁ + (Real.sqrt (L ^ 2 - μ ^ 2) / L ^ 2 * ‖g₀‖) • u)‖ /
        ‖x₀ - (x₁ + (Real.sqrt (L ^ 2 - μ ^ 2) / L ^ 2 * ‖g₀‖) • u)‖ =
        Real.sqrt (1 - μ ^ 2 / L ^ 2) := by
      rw [hnorm1, hnorm0,
        show (Real.sqrt (L ^ 2 - μ ^ 2) / L ^ 2 * ‖g₀‖) / (‖g₀‖ / L) =
          Real.sqrt (L ^ 2 - μ ^ 2) / L by field_simp [hL.ne', hg₀_pos.ne'],
        sqrt_sub_sq_div_eq hμ hμL.le]
    rw [← hval]
    exact le_csSup (bddAbove_image_div_feasibleMinSet x₀ g₀ hμ hμL.le hg₀ x₁) ⟨_, hmem, rfl⟩

/-- Unique minimax optimality of `x₀ - (μ / L ^ 2) • g₀` for
`Papers.arxiv_2203_00342.oneStepWorstRatio`: for
`2 ≤ d`, `0 < μ < L`, `g₀ ≠ 0`, and any `x₁ ≠ x₀ - (μ / L ^ 2) • g₀`,
`Real.sqrt (1 - μ ^ 2 / L ^ 2) < oneStepWorstRatio x₀ g₀ μ L x₁`. -/
theorem lt_oneStepWorstRatio_of_ne_gdStep {d : ℕ} (hd : 2 ≤ d)
    {x₀ g₀ x₁ : EuclideanSpace ℝ (Fin d)} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (hg₀ : g₀ ≠ 0)
    (hx₁ : x₁ ≠ x₀ - (μ / L ^ 2) • g₀) :
    Real.sqrt (1 - μ ^ 2 / L ^ 2) < oneStepWorstRatio x₀ g₀ μ L x₁ := by
  have hL : 0 < L := hμ.trans hμL
  have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hg₀
  set c₀ := x₀ - (μ / L ^ 2) • g₀
  set r₀ := Real.sqrt (L ^ 2 - μ ^ 2) / L ^ 2 * ‖g₀‖
  have hr₀_nonneg : 0 ≤ r₀ := by dsimp only [r₀]; positivity
  obtain ⟨w, hw_norm, hw_orth, hr₀_lt⟩ :=
    exists_unit_ortho_and_lt_norm_sub hd g₀ c₀ x₁ hx₁ hr₀_nonneg
  obtain ⟨hmem, hnorm0, _⟩ :=
    gdSphere_mem_feasibleMinSet_and_norm (x₀ := x₀) hμ hμL.le hw_norm hw_orth
  have hdiv_eq : r₀ / (‖g₀‖ / L) = Real.sqrt (1 - μ ^ 2 / L ^ 2) := by
    dsimp only [r₀]
    rw [show (Real.sqrt (L ^ 2 - μ ^ 2) / L ^ 2 * ‖g₀‖) / (‖g₀‖ / L) =
        Real.sqrt (L ^ 2 - μ ^ 2) / L by field_simp [hL.ne', hg₀_pos.ne'],
      sqrt_sub_sq_div_eq hμ hμL.le]
  rw [oneStepWorstRatio_def, ← hdiv_eq]
  calc r₀ / (‖g₀‖ / L)
      < ‖x₁ - (c₀ + r₀ • w)‖ / (‖g₀‖ / L) := div_lt_div_of_pos_right hr₀_lt (div_pos hg₀_pos hL)
    _ = ‖x₁ - (c₀ + r₀ • w)‖ / ‖x₀ - (c₀ + r₀ • w)‖ := by rw [hnorm0]
    _ ≤ sSup ((fun xStar ↦ ‖x₁ - xStar‖ / ‖x₀ - xStar‖) '' feasibleMinSet x₀ g₀ μ L) :=
        le_csSup (bddAbove_image_div_feasibleMinSet x₀ g₀ hμ hμL.le hg₀ x₁) ⟨_, hmem, rfl⟩

end OneStepWorstRatio

/-! ### One-Step Worst-Case Distance & Phase Transition at $\frac{L}{\mu} = \sqrt{2}$ -/

section OneStepWorstDist

/-- Worst-case one-step Euclidean distance to optimality
$\sup_{x^* \in C_{\mathrm{RSI}} \setminus C_{\mathrm{EB}}} \|x_1 - x^*\|_2$ over all
singleton-interpolable minimizer locations compatible with `(x₀, g₀)` in
$\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$. -/
noncomputable def oneStepWorstDist {d : ℕ} (x₀ g₀ : EuclideanSpace ℝ (Fin d)) (μ L : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun xStar ↦ ‖x₁ - xStar‖) '' feasibleMinSet x₀ g₀ μ L)

/-- Definitional unfolding of `Papers.arxiv_2203_00342.oneStepWorstDist`. -/
theorem oneStepWorstDist_def {d : ℕ} (x₀ g₀ : EuclideanSpace ℝ (Fin d)) (μ L : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) :
    oneStepWorstDist x₀ g₀ μ L x₁ =
      sSup ((fun xStar ↦ ‖x₁ - xStar‖) '' feasibleMinSet x₀ g₀ μ L) :=
  rfl

/-- For `0 < μ ≤ L`, the distance image set defining `Papers.arxiv_2203_00342.oneStepWorstDist` is
nonempty. -/
theorem nonempty_image_norm_sub_feasibleMinSet {d : ℕ} (x₀ g₀ : EuclideanSpace ℝ (Fin d))
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (x₁ : EuclideanSpace ℝ (Fin d)) :
    ((fun xStar ↦ ‖x₁ - xStar‖) '' feasibleMinSet x₀ g₀ μ L).Nonempty :=
  (feasibleMinSet_nonempty x₀ g₀ hμ hμL).image _

/-- For all `x₀ g₀ x₁` and `μ L : ℝ`, the distance image set defining
`Papers.arxiv_2203_00342.oneStepWorstDist` is bounded above (`BddAbove`). -/
theorem bddAbove_image_norm_sub_feasibleMinSet {d : ℕ} (x₀ g₀ : EuclideanSpace ℝ (Fin d))
    (μ L : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun xStar ↦ ‖x₁ - xStar‖) '' feasibleMinSet x₀ g₀ μ L) := by
  set c₁ := x₀ - (1 / (2 * μ)) • g₀
  refine ⟨‖x₁ - c₁‖ + ‖g₀‖ / (2 * μ), ?_⟩
  rintro _ ⟨xStar, hx, rfl⟩
  have hball : ‖c₁ - xStar‖ ≤ ‖g₀‖ / (2 * μ) :=
    norm_rsiCenter_sub_le (mem_feasibleMinSet_iff.mp hx).1
  have htri : ‖x₁ - xStar‖ ≤ ‖x₁ - c₁‖ + ‖c₁ - xStar‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x₁ - c₁) (c₁ - xStar)
  linarith

private lemma mu_le_L_of_sqrt_two_le {μ L : ℝ} (hμ : 0 < μ) (hratio : Real.sqrt 2 ≤ L / μ) :
    μ ≤ L := by
  have h1_lt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  exact (one_le_div hμ).mp (h1_lt.le.trans hratio)

/-- In the ill-conditioned regime `Real.sqrt 2 ≤ L / μ` (`2 ≤ d`, `0 < μ`), stepping to the center
`x₁ = x₀ - (1 / (2 * μ)) • g₀` of `rsiDisk x₀ g₀ μ` achieves worst-case one-step distance
`‖g₀‖ / (2 * μ)`. -/
theorem oneStepWorstDist_halfInvStep_of_sqrt_two_le {d : ℕ} (hd : 2 ≤ d)
    {x₀ g₀ : EuclideanSpace ℝ (Fin d)} {μ L : ℝ} (hμ : 0 < μ) (hratio : Real.sqrt 2 ≤ L / μ) :
    oneStepWorstDist x₀ g₀ μ L (x₀ - (1 / (2 * μ)) • g₀) = ‖g₀‖ / (2 * μ) := by
  have hμL : μ ≤ L := mu_le_L_of_sqrt_two_le hμ hratio
  set c₁ := x₀ - (1 / (2 * μ)) • g₀
  rw [oneStepWorstDist_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_image_norm_sub_feasibleMinSet x₀ g₀ hμ hμL c₁) ?_
    rintro _ ⟨xStar, hx, rfl⟩
    exact norm_rsiCenter_sub_le (mem_feasibleMinSet_iff.mp hx).1
  · obtain ⟨u, hu_norm, hu_orth⟩ := exists_unit_ortho hd g₀
    have hmem := rsiEquator_mem_feasibleMinSet (x₀ := x₀) hμ hratio hu_norm hu_orth
    have hval : ‖c₁ - (c₁ + (‖g₀‖ / (2 * μ)) • u)‖ = ‖g₀‖ / (2 * μ) := by
      rw [show c₁ - (c₁ + (‖g₀‖ / (2 * μ)) • u) = -((‖g₀‖ / (2 * μ)) • u) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
    rw [← hval]
    exact le_csSup (bddAbove_image_norm_sub_feasibleMinSet x₀ g₀ μ L c₁) ⟨_, hmem, rfl⟩

/-- Unique minimax optimality of `x₀ - (1 / (2 * μ)) • g₀` for
`Papers.arxiv_2203_00342.oneStepWorstDist` in
the regime `Real.sqrt 2 ≤ L / μ` (`2 ≤ d`, `0 < μ`): for every `x₁ ≠ x₀ - (1 / (2 * μ)) • g₀`,
`‖g₀‖ / (2 * μ) < oneStepWorstDist x₀ g₀ μ L x₁`. -/
theorem lt_oneStepWorstDist_of_ne_halfInvStep {d : ℕ} (hd : 2 ≤ d)
    {x₀ g₀ x₁ : EuclideanSpace ℝ (Fin d)} {μ L : ℝ} (hμ : 0 < μ) (hratio : Real.sqrt 2 ≤ L / μ)
    (hx₁ : x₁ ≠ x₀ - (1 / (2 * μ)) • g₀) :
    ‖g₀‖ / (2 * μ) < oneStepWorstDist x₀ g₀ μ L x₁ := by
  set c₁ := x₀ - (1 / (2 * μ)) • g₀
  set r₁ := ‖g₀‖ / (2 * μ)
  have hr₁_nonneg : 0 ≤ r₁ := by dsimp only [r₁]; positivity
  obtain ⟨w, hw_norm, hw_orth, hr₁_lt⟩ :=
    exists_unit_ortho_and_lt_norm_sub hd g₀ c₁ x₁ hx₁ hr₁_nonneg
  have hmem := rsiEquator_mem_feasibleMinSet (x₀ := x₀) hμ hratio hw_norm hw_orth
  rw [oneStepWorstDist_def]
  exact hr₁_lt.trans_le
    (le_csSup (bddAbove_image_norm_sub_feasibleMinSet x₀ g₀ μ L x₁) ⟨_, hmem, rfl⟩)

/-- When `Real.sqrt 2 < L / μ` (`0 < μ`), the standard constant-step update
`x₁ = x₀ - (μ / L ^ 2) • g₀` has worst-case one-step distance `(1 / μ - μ / L ^ 2) * ‖g₀‖`
(attained at the antipodal pole `xStar = x₀ - (1 / μ) • g₀`). -/
theorem oneStepWorstDist_gdStep_of_sqrt_two_lt {d : ℕ} {x₀ g₀ : EuclideanSpace ℝ (Fin d)}
    {μ L : ℝ} (hμ : 0 < μ) (hratio : Real.sqrt 2 < L / μ) :
    oneStepWorstDist x₀ g₀ μ L (x₀ - (μ / L ^ 2) • g₀) = (1 / μ - μ / L ^ 2) * ‖g₀‖ := by
  have hμL : μ ≤ L := mu_le_L_of_sqrt_two_le hμ hratio.le
  have hL : 0 < L := hμ.trans_le hμL
  have h2μ2_lt : 2 * μ ^ 2 < L ^ 2 := by
    have hmul : Real.sqrt 2 * μ < L := (lt_div_iff₀ hμ).mp hratio
    have hsq := pow_lt_pow_left₀ hmul (by positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt two_pos.le] at hsq
  have hcoef_half : 0 ≤ 1 / (2 * μ) - μ / L ^ 2 := by
    rw [sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos hL) (by positivity)]; linarith
  have h2inv : 1 / μ = 2 * (1 / (2 * μ)) := by field_simp [hμ.ne']
  have hcoef_full : 0 ≤ 1 / μ - μ / L ^ 2 := by
    linarith [div_pos one_pos (by positivity : 0 < 2 * μ)]
  set x₁ := x₀ - (μ / L ^ 2) • g₀
  set c₁ := x₀ - (1 / (2 * μ)) • g₀
  rw [oneStepWorstDist_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_image_norm_sub_feasibleMinSet x₀ g₀ hμ hμL x₁) ?_
    rintro _ ⟨xStar, hx, rfl⟩
    have hball : ‖c₁ - xStar‖ ≤ ‖g₀‖ / (2 * μ) :=
      norm_rsiCenter_sub_le (mem_feasibleMinSet_iff.mp hx).1
    have hxc : ‖x₁ - c₁‖ = (1 / (2 * μ) - μ / L ^ 2) * ‖g₀‖ := by
      rw [show x₁ - c₁ = (1 / (2 * μ) - μ / L ^ 2) • g₀ by
          dsimp only [x₁, c₁]; rw [sub_smul]; abel,
        norm_smul, Real.norm_of_nonneg hcoef_half]
    have htri : ‖x₁ - xStar‖ ≤ ‖x₁ - c₁‖ + ‖c₁ - xStar‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x₁ - c₁) (c₁ - xStar)
    have hsum : (1 / (2 * μ) - μ / L ^ 2) * ‖g₀‖ + ‖g₀‖ / (2 * μ) =
        (1 / μ - μ / L ^ 2) * ‖g₀‖ := by rw [h2inv]; ring
    linarith
  · have hpole := sub_one_div_smul_mem_feasibleMinSet x₀ g₀ hμ hμL
    have hpole_dist : ‖x₁ - (x₀ - (1 / μ) • g₀)‖ = (1 / μ - μ / L ^ 2) * ‖g₀‖ := by
      rw [show x₁ - (x₀ - (1 / μ) • g₀) = (1 / μ - μ / L ^ 2) • g₀ by
          dsimp only [x₁]; rw [sub_smul]; abel,
        norm_smul, Real.norm_of_nonneg hcoef_full]
    rw [← hpole_dist]
    exact le_csSup (bddAbove_image_norm_sub_feasibleMinSet x₀ g₀ μ L x₁) ⟨_, hpole, rfl⟩

/-- When `Real.sqrt 2 < L / μ`, `0 < μ`, and `g₀ ≠ 0`, the constant-step update
`x₀ - (μ / L ^ 2) • g₀` has strictly worse one-step distance guarantee than
`x₀ - (1 / (2 * μ)) • g₀`: `‖g₀‖ / (2 * μ) < oneStepWorstDist x₀ g₀ μ L (x₀ - (μ / L ^ 2) • g₀)`. -/
theorem half_div_lt_oneStepWorstDist_gdStep_of_sqrt_two_lt {d : ℕ}
    {x₀ g₀ : EuclideanSpace ℝ (Fin d)} {μ L : ℝ} (hμ : 0 < μ) (hratio : Real.sqrt 2 < L / μ)
    (hg₀ : g₀ ≠ 0) :
    ‖g₀‖ / (2 * μ) < oneStepWorstDist x₀ g₀ μ L (x₀ - (μ / L ^ 2) • g₀) := by
  rw [oneStepWorstDist_gdStep_of_sqrt_two_lt hμ hratio]
  have hL : 0 < L := hμ.trans_le (mu_le_L_of_sqrt_two_le hμ hratio.le)
  have h2μ2_lt : 2 * μ ^ 2 < L ^ 2 := by
    have hmul : Real.sqrt 2 * μ < L := (lt_div_iff₀ hμ).mp hratio
    have hsq := pow_lt_pow_left₀ hmul (by positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt two_pos.le] at hsq
  have hdiv_lt : μ / L ^ 2 < 1 / (2 * μ) := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hL) (by positivity)]; linarith
  have h2inv : 1 / μ = 2 * (1 / (2 * μ)) := by field_simp [hμ.ne']
  have hlt_coef : 1 / (2 * μ) < 1 / μ - μ / L ^ 2 := by linarith
  calc ‖g₀‖ / (2 * μ) = (1 / (2 * μ)) * ‖g₀‖ := by ring
    _ < (1 / μ - μ / L ^ 2) * ‖g₀‖ := mul_lt_mul_of_pos_right hlt_coef (norm_pos_iff.mpr hg₀)

/-- When `2 ≤ d`, `0 < μ`, `Real.sqrt 2 < L / μ`, and `g₀ ≠ 0`, the ratio of worst-case one-step
distances between `x₀ - (1 / (2 * μ)) • g₀` and `x₀ - (μ / L ^ 2) • g₀` equals
`c = L ^ 2 / (2 * (L ^ 2 - μ ^ 2))`. -/
theorem div_halfInvStep_oneStepWorstDist_eq {d : ℕ} (hd : 2 ≤ d)
    {x₀ g₀ : EuclideanSpace ℝ (Fin d)} {μ L : ℝ} (hμ : 0 < μ) (hratio : Real.sqrt 2 < L / μ)
    (hg₀ : g₀ ≠ 0) :
    oneStepWorstDist x₀ g₀ μ L (x₀ - (1 / (2 * μ)) • g₀) /
        oneStepWorstDist x₀ g₀ μ L (x₀ - (μ / L ^ 2) • g₀) =
      L ^ 2 / (2 * (L ^ 2 - μ ^ 2)) := by
  rw [oneStepWorstDist_halfInvStep_of_sqrt_two_le hd hμ hratio.le,
    oneStepWorstDist_gdStep_of_sqrt_two_lt hμ hratio]
  have hL : 0 < L := hμ.trans_le (mu_le_L_of_sqrt_two_le hμ hratio.le)
  have h2μ2_lt : 2 * μ ^ 2 < L ^ 2 := by
    have hmul : Real.sqrt 2 * μ < L := (lt_div_iff₀ hμ).mp hratio
    have hsq := pow_lt_pow_left₀ hmul (by positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt two_pos.le] at hsq
  have hsub_ne : L ^ 2 - μ ^ 2 ≠ 0 := by linarith [sq_pos_of_pos hμ]
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hL_ne : L ≠ 0 := hL.ne'
  have hg_ne : ‖g₀‖ ≠ 0 := norm_ne_zero_iff.mpr hg₀
  field_simp

/-- In the well-conditioned regime `L / μ ≤ Real.sqrt 2` (`2 ≤ d`, `0 < μ ≤ L`), the constant-step
gradient descent update `x₁ = x₀ - (μ / L ^ 2) • g₀` achieves worst-case one-step distance
`Real.sqrt (L ^ 2 - μ ^ 2) / L ^ 2 * ‖g₀‖`. -/
theorem oneStepWorstDist_gdStep_of_le_sqrt_two {d : ℕ} (hd : 2 ≤ d)
    {x₀ g₀ : EuclideanSpace ℝ (Fin d)} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hratio : L / μ ≤ Real.sqrt 2) :
    oneStepWorstDist x₀ g₀ μ L (x₀ - (μ / L ^ 2) • g₀) =
      Real.sqrt (L ^ 2 - μ ^ 2) / L ^ 2 * ‖g₀‖ := by
  have hL : 0 < L := hμ.trans_le hμL
  have hsub_nonneg : 0 ≤ L ^ 2 - μ ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hμ.le hμL 2)
  have hL2_le : L ^ 2 ≤ 2 * μ ^ 2 := by
    have hmul : L ≤ Real.sqrt 2 * μ := (div_le_iff₀ hμ).mp hratio
    have hsq := pow_le_pow_left₀ hL.le hmul 2
    rwa [mul_pow, Real.sq_sqrt two_pos.le] at hsq
  have hcoef_nonpos : 1 - 2 * μ ^ 2 / L ^ 2 ≤ 0 := by
    rw [sub_nonpos, one_le_div (sq_pos_of_pos hL)]; exact hL2_le
  set c₀ := x₀ - (μ / L ^ 2) • g₀
  set r₀ := Real.sqrt (L ^ 2 - μ ^ 2) / L ^ 2 * ‖g₀‖
  have hr₀_nonneg : 0 ≤ r₀ := by dsimp only [r₀]; positivity
  rw [oneStepWorstDist_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_image_norm_sub_feasibleMinSet x₀ g₀ hμ hμL c₀) ?_
    rintro _ ⟨xStar, hx, rfl⟩
    obtain ⟨hx_rsi, hx_eb⟩ := mem_feasibleMinSet_iff.mp hx
    have heb_div : ‖g₀‖ ^ 2 / L ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hL)]
      exact (pow_le_pow_left₀ (norm_nonneg g₀) ((notMem_ebBall_iff hL).mp hx_eb) 2).trans_eq
        (by ring)
    have hstep2 : (1 - 2 * μ ^ 2 / L ^ 2) * ‖x₀ - xStar‖ ^ 2 ≤
        (1 - 2 * μ ^ 2 / L ^ 2) * (‖g₀‖ ^ 2 / L ^ 2) :=
      mul_le_mul_of_nonpos_left heb_div hcoef_nonpos
    have hr₀_sq : r₀ ^ 2 = (1 - 2 * μ ^ 2 / L ^ 2) * (‖g₀‖ ^ 2 / L ^ 2) +
        (μ ^ 2 / L ^ 4) * ‖g₀‖ ^ 2 := by
      dsimp only [r₀]; rw [mul_pow, div_pow, Real.sq_sqrt hsub_nonneg]; field_simp [hL.ne']; ring
    have hsq_le : ‖c₀ - xStar‖ ^ 2 ≤ r₀ ^ 2 := by
      linarith [norm_gdStep_sub_sq_le_of_mem_rsiDisk (L := L) hμ hx_rsi]
    nlinarith [norm_nonneg (c₀ - xStar)]
  · obtain ⟨u, hu_norm, hu_orth⟩ := exists_unit_ortho hd g₀
    obtain ⟨hmem, _, hnorm1⟩ :=
      gdSphere_mem_feasibleMinSet_and_norm (x₀ := x₀) hμ hμL hu_norm hu_orth
    exact (le_of_eq hnorm1.symm).trans
      (le_csSup (bddAbove_image_norm_sub_feasibleMinSet x₀ g₀ μ L c₀) ⟨_, hmem, rfl⟩)

/-- Lower bound on `Papers.arxiv_2203_00342.oneStepWorstDist` away from `x₀ - (μ / L ^ 2) • g₀`
(`2 ≤ d`,
`0 < μ ≤ L`): for every `x₁ ≠ x₀ - (μ / L ^ 2) • g₀`,
`Real.sqrt (L ^ 2 - μ ^ 2) / L ^ 2 * ‖g₀‖ < oneStepWorstDist x₀ g₀ μ L x₁` (in particular
establishing unique minimax optimality when `L / μ ≤ Real.sqrt 2`). -/
theorem lt_oneStepWorstDist_of_ne_gdStep_of_le_sqrt_two {d : ℕ} (hd : 2 ≤ d)
    {x₀ g₀ x₁ : EuclideanSpace ℝ (Fin d)} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hx₁ : x₁ ≠ x₀ - (μ / L ^ 2) • g₀) :
    Real.sqrt (L ^ 2 - μ ^ 2) / L ^ 2 * ‖g₀‖ < oneStepWorstDist x₀ g₀ μ L x₁ := by
  set c₀ := x₀ - (μ / L ^ 2) • g₀
  set r₀ := Real.sqrt (L ^ 2 - μ ^ 2) / L ^ 2 * ‖g₀‖
  have hr₀_nonneg : 0 ≤ r₀ := by dsimp only [r₀]; positivity
  obtain ⟨w, hw_norm, hw_orth, hr₀_lt⟩ :=
    exists_unit_ortho_and_lt_norm_sub hd g₀ c₀ x₁ hx₁ hr₀_nonneg
  obtain ⟨hmem, _, _⟩ :=
    gdSphere_mem_feasibleMinSet_and_norm (x₀ := x₀) hμ hμL hw_norm hw_orth
  rw [oneStepWorstDist_def]
  exact hr₀_lt.trans_le
    (le_csSup (bddAbove_image_norm_sub_feasibleMinSet x₀ g₀ μ L x₁) ⟨_, hmem, rfl⟩)

/-- Simultaneous unique minimax optimality in the regime `L / μ ≤ Real.sqrt 2`: for `2 ≤ d`,
`0 < μ < L`, and `g₀ ≠ 0`, the single update `x₁ = x₀ - (μ / L ^ 2) • g₀` is the unique global
minimizer of both `Papers.arxiv_2203_00342.oneStepWorstRatio x₀ g₀ μ L` and
`Papers.arxiv_2203_00342.oneStepWorstDist x₀ g₀ μ L`. -/
theorem gdStep_unique_min_ratio_and_dist_of_le_sqrt_two {d : ℕ} (hd : 2 ≤ d)
    {x₀ g₀ : EuclideanSpace ℝ (Fin d)} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hratio : L / μ ≤ Real.sqrt 2) (hg₀ : g₀ ≠ 0) (x₁ : EuclideanSpace ℝ (Fin d)) :
    (oneStepWorstRatio x₀ g₀ μ L x₁ ≤ oneStepWorstRatio x₀ g₀ μ L (x₀ - (μ / L ^ 2) • g₀) ↔
        x₁ = x₀ - (μ / L ^ 2) • g₀) ∧
      (oneStepWorstDist x₀ g₀ μ L x₁ ≤ oneStepWorstDist x₀ g₀ μ L (x₀ - (μ / L ^ 2) • g₀) ↔
        x₁ = x₀ - (μ / L ^ 2) • g₀) := by
  refine ⟨⟨fun hle ↦ ?_, fun h ↦ by rw [h]⟩, ⟨fun hle ↦ ?_, fun h ↦ by rw [h]⟩⟩
  · by_contra hne
    rw [oneStepWorstRatio_gdStep hd hμ hμL hg₀] at hle
    exact not_lt_of_ge hle (lt_oneStepWorstRatio_of_ne_gdStep hd hμ hμL hg₀ hne)
  · by_contra hne
    rw [oneStepWorstDist_gdStep_of_le_sqrt_two hd hμ hμL.le hratio] at hle
    exact not_lt_of_ge hle (lt_oneStepWorstDist_of_ne_gdStep_of_le_sqrt_two hd hμ hμL.le hne)

end OneStepWorstDist

end Papers.arxiv_2203_00342
