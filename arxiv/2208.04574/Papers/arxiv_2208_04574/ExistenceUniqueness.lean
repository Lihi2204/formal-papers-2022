module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Mircea Birsan,
   Patrizio Neff, "A linear isotropic Cosserat shell model including terms up to $O(h^5)$.
   Existence and uniqueness", arXiv:2208.04574, https://arxiv.org/abs/2208.04574. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_04574.WeakFormulationH3
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Section 3.3 Existence and Uniqueness for the Linearized Cosserat Shell Models

Dirichlet Poincaré inequality on `ShellH10 ω`, Korn-type estimates on `AdmissibleSpace ω`,
strain-curvature coercivity and Lax–Milgram solvability for the $O(h^5)$ and repaired truncated
$O(h^3)$ Cosserat shell models, and constitutive/thickness comparison bounds, formalized under
standard Lean axioms (`linear-models.tex`, `arXiv:2208.04574v1`,
CC0 1.0, Section 3.3, `lines 803–1016`).

## Main declarations
- `poincare_shellH10_val_le_grad`, `poincare_shellH10_norm_le_grad`.
- `linStrainMat_young_lower_bound`, `linStrainOp_young_lower_bound`, `linCurvOp_grad_lower_bound`,
  `linCurvOp_korn_lower_bound`, `cosserat_korn_grad_inequality`, `cosserat_korn_inequality`.
- `principalCurv_le_max_sSup`, `shellBilinFormH5_strain_curv_coercive`,
  `isCoercive_shellBilinFormH5`, `th100_existence_uniqueness_h5`,
  `th100_existence_uniqueness_h5_sSup`.
- `shellBilinFormH3_strain_curv_coercive`, `isCoercive_shellBilinFormH3`,
  `th1h3_existence_uniqueness_h3`, `th1h3_existence_uniqueness_h3_i`,
  `th1h3_existence_uniqueness_h3_ii`.
- `remark_3_4_branch_ii_stricter_than_h5`, `remark_3_4_branch_i_constitutive_restriction`,
  `remark_3_4_curved_h3_constitutive_failure`.

## Source correspondence
- `linear-models.tex` (`arXiv:2208.04574v1`, CC0 1.0), Section 3.3
  (`lines 803–1016`): `Theorem \ref{th100}`, `\eqref{rcondh5int1}`, `\eqref{estE}`–`\eqref{estK}`,
  `Theorem \ref{th1h3}`, and `Remark` (`lines 1014–1016`).

## Formalization Notes
In `linear-models.tex` (`arXiv:2208.04574v1`), `Theorem \ref{th1h3}` (`lines 999–1000`) prints
`c_2^+ / C_1^+` in `i)` and `C_1^+ / c_1^+` in `ii)` instead of `\max\{C_1^+, \mu_{\mathrm{c}}\}`
and `\min\{c_1^+, \mu_{\mathrm{c}}\}` from `Proposition \ref{coerh3r}` (`lines 429–430`); here we
prove the repaired statement, while `Th1h3Counterexample.lean` refutes the printed ratios.
-/

public section
noncomputable section

namespace Papers.arxiv_2208_04574

open Matrix MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {ω : Opens ℝ²} {y₀ : ℝ² → ℝ³}

/-! ### 1. Pure-Real, Abstract Measure, Empty-Domain, and `L²` Helpers -/

private lemma inv_mul_le_of_le_mul {c x y : ℝ} (hc : 0 < c) (h : x ≤ c * y) : (1 / c) * x ≤ y :=
  (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp [hc.ne'])

private lemma drop_mid_nonneg {a₁ e s k rhs : ℝ} (ha₁ : 0 ≤ a₁) (hs : 0 ≤ s)
    (h : a₁ * (e + s + k) ≤ rhs) : a₁ * (e + k) ≤ rhs :=
  (mul_le_mul_of_nonneg_left (by linarith) ha₁).trans h

private lemma coercive_step_alg {c₁ ck n m b : ℝ} (hc₁ : 0 ≤ c₁) (hk : ck * n ^ 2 ≤ m)
    (hb : c₁ * m ≤ b) : c₁ * ck * n * n ≤ b := by nlinarith

private lemma korn_curv_split_alg {B cp cK a v g k : ℝ} (hB : 0 < B) (hcp : 0 < cp) (hcK : 0 < cK)
    (ha : a ≤ B * v) (hv : cp * v ≤ g) (hg : cK * g ≤ k) :
    (cK / 2) * g + (cK * cp / (2 * B)) * a ≤ k := by
  have ha' : (cK * cp / (2 * B)) * a ≤ (cK / 2) * (cp * v) :=
    (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by field_simp [hB.ne'])
  linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ cK / 2)]

private lemma korn_eps_exists {lam₀ c₂ : ℝ} (hlam₀ : 0 < lam₀) (hc₂ : 0 < c₂) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < 1 - ε ∧ 0 ≤ lam₀ * (1 - 1 / ε) + c₂ := by
  let δ := c₂ / lam₀
  have hδ : 0 < δ := div_pos hc₂ hlam₀
  have h1δ : 0 < 1 + δ := by linarith
  have h2δ : 0 < 2 + δ := by linarith
  refine ⟨(2 + δ) / (2 * (1 + δ)), by positivity, ?_, ?_⟩
  · rw [show 1 - (2 + δ) / (2 * (1 + δ)) = δ / (2 * (1 + δ)) by field_simp [h1δ.ne']; ring]
    positivity
  · rw [show lam₀ * (1 - 1 / ((2 + δ) / (2 * (1 + δ)))) + c₂ = lam₀ * (δ * (1 + δ) / (2 + δ)) by
      dsimp only [δ]; field_simp [hlam₀.ne', h1δ.ne', h2δ.ne']; ring]
    positivity

private lemma korn_combine_alg {lam₀ c₁ c₂ ε g₁ g₂ a eSq kSq : ℝ}
    (hc_anti : 0 ≤ lam₀ * (1 - 1 / ε) + c₂) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (ha : 0 ≤ a)
    (hE : lam₀ * ((1 - ε) * g₁ + (1 - 1 / ε) * a) ≤ eSq) (hK : c₁ * g₂ + c₂ * a ≤ kSq) :
    min (lam₀ * (1 - ε)) c₁ * (g₁ + g₂) ≤ eSq + kSq := by
  linarith [mul_le_mul_of_nonneg_right (min_le_left (lam₀ * (1 - ε)) c₁) hg₁,
    mul_le_mul_of_nonneg_right (min_le_right (lam₀ * (1 - ε)) c₁) hg₂, mul_nonneg hc_anti ha]

private lemma zero_clm_coercive {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] (E K : V →L[ℝ] W) (B : V →L[ℝ] V →L[ℝ] ℝ)
    {u : V} (hu : u = 0) : 1 * (‖E u‖ ^ 2 + ‖K u‖ ^ 2) ≤ B u u := by subst hu; simp

private lemma matrix_norm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, (M i j) ^ 2 :=
  (real_inner_self_eq_norm_sq M).symm.trans ((frobenius_real_inner_eq_sum_mul M M).trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm))

private lemma aesm_anti_entry {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : Fin 3 → α → ℝ} (hg : ∀ r, AEStronglyMeasurable (g r) ν) (i k : Fin 3) :
    AEStronglyMeasurable (fun x ↦ anti (fun r ↦ g r x) i k) ν := by
  fin_cases i <;> fin_cases k <;> simp only [anti_apply]
  all_goals first | exact aestronglyMeasurable_const | exact (hg _).neg | exact hg _

private lemma integral_sum_2d {α ι κ : Type*} [MeasurableSpace α] [Fintype ι] [Fintype κ]
    {ν : Measure α} {f : ι → κ → α → ℝ} (hf : ∀ i j, Integrable (f i j) ν) :
    (∫ x, (∑ i, ∑ j, f i j x) ∂ν) = ∑ i, ∑ j, ∫ x, f i j x ∂ν :=
  (integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hf i j).trans
    (Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hf i j)

private lemma integral_young_comb {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (c a b s : ℝ) {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hs : (∫ x, f x ∂ν) = s) :
    c * (a * s + b * ∫ x, g x ∂ν) = ∫ x, c * (a * f x + b * g x) ∂ν := by
  rw [← hs, ← integral_const_mul a f, ← integral_const_mul b g,
    ← integral_add (hf.const_mul a) (hg.const_mul b), ← integral_const_mul]

private lemma admissible_eq_zero_of_not_nonempty (hne : ¬ (ω : Set ℝ²).Nonempty)
    (u : AdmissibleSpace ω) : u = 0 := by
  have hl2 : ∀ f : ShellL2 ω, f = 0 := fun f ↦ Lp.ext (by
    rw [ae_eq_bot.mpr (by rw [Set.not_nonempty_iff_eq_empty.mp hne, Measure.restrict_empty])]
    exact Filter.eventually_bot)
  have hh10 : ∀ w : ShellH10 ω, ‖w‖ ^ 2 = 0 := fun w ↦ (norm_shellH10_sq w).trans
    (Finset.sum_eq_zero fun i _ ↦ by
      rw [hl2 (shellValL i w), norm_zero, zero_pow two_ne_zero, zero_add]
      exact Finset.sum_eq_zero fun α _ ↦ by
        rw [hl2 (shellDerivL i α w), norm_zero, zero_pow two_ne_zero])
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [norm_admissible_sq, hh10 u.fst, hh10 u.snd, add_zero]))

private lemma integrable_shellL2_sq (f : ShellL2 ω) :
    Integrable (fun x ↦ (f x) ^ 2) (volume.restrict (ω : Set ℝ²)) :=
  (L2.integrable_inner (𝕜 := ℝ) f f).congr (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])

private lemma norm_shellL2_sq_eq_integral (f : ShellL2 ω) :
    ‖f‖ ^ 2 = ∫ x in (ω : Set ℝ²), (f x) ^ 2 :=
  (real_inner_self_eq_norm_sq f).symm.trans ((L2.inner_def f f).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])))

private lemma integrable_norm_shellL2MatEval_sq (A : ShellL2Mat ω) :
    Integrable (fun x ↦ ‖shellL2MatEval A x‖ ^ 2) (volume.restrict (ω : Set ℝ²)) :=
  (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_shellL2_sq (A i j)).congr
    (Filter.Eventually.of_forall fun x ↦ ((matrix_norm_sq_eq_sum (shellL2MatEval A x)).trans
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        congrArg (· ^ 2) (shellL2MatEval_apply A x i j))).symm)

private lemma integral_strain_curv_lower_bound {a₁ a₀ bval : ℝ}
    (ha₁ : 0 < a₁) (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (E K : ShellL2Mat ω) (dens : ℝ² → ℝ)
    (hi_rhs : Integrable (fun x ↦ dens x * (gradTheta0 y₀ x).det) (volume.restrict (ω : Set ℝ²)))
    (hbval : bval = ∫ x in (ω : Set ℝ²), dens x * (gradTheta0 y₀ x).det)
    (hpt : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      a₁ * (‖shellL2MatEval E x‖ ^ 2 + ‖shellL2MatEval K x‖ ^ 2) ≤ dens x) :
    (a₁ * a₀) * (‖E‖ ^ 2 + ‖K‖ ^ 2) ≤ bval := by
  have hiE := integrable_norm_shellL2MatEval_sq E; have hiK := integrable_norm_shellL2MatEval_sq K
  have hae : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      (a₁ * a₀) * (‖shellL2MatEval E x‖ ^ 2 + ‖shellL2MatEval K x‖ ^ 2) ≤
        dens x * (gradTheta0 y₀ x).det := by
    filter_upwards [ae_restrict_mem ω.isOpen.measurableSet, hpt] with x hx hpx
    exact ((mul_right_comm a₁ a₀ _).trans_le (mul_le_mul_of_nonneg_left (hdet x hx)
      (mul_nonneg ha₁.le (add_nonneg (sq_nonneg _) (sq_nonneg _))))).trans
      (mul_le_mul_of_nonneg_right hpx (ha₀.le.trans (hdet x hx)))
  have hint := integral_mono_ae ((hiE.fun_add hiK).const_mul (a₁ * a₀)) hi_rhs hae
  exact ((congrArg ((a₁ * a₀) * ·) (congrArg₂ (· + ·) (norm_shellL2Mat_sq_eq_integral E)
    (norm_shellL2Mat_sq_eq_integral K))).trans
    ((congrArg ((a₁ * a₀) * ·) (integral_add hiE hiK).symm).trans
      (integral_const_mul (a₁ * a₀) _).symm)).trans_le (hint.trans_eq hbval.symm)

/-! ### 2. Dirichlet Poincaré Inequality on `ShellH10 ω` -/

private lemma poincare_shellH10_comp {R : ℝ} (hsub : (ω : Set ℝ²) ⊆ Metric.ball 0 R)
    (w : ShellH10 ω) (i : Fin 3) :
    ‖shellValL i w‖ ^ 2 ≤ (2 * R) ^ 2 * ∑ α : Fin 2, ‖shellDerivL i α w‖ ^ 2 := by
  have hp := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball (p := 2) hsub (w i).property
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans_eq (mul_pow _ _ 2)
  have hgrad :=
    (@TauCeti.PDE.sum_norm_sq_w1pPartialDerivL_eq 2 ω (w i : TauCeti.W1p volume ω 2)).symm.trans
      (Finset.sum_congr rfl fun α _ ↦ congrArg (fun f ↦ ‖f‖ ^ 2) (shellDerivL_apply w i α).symm)
  exact (congrArg (fun f ↦ ‖f‖ ^ 2) (shellValL_apply w i)).trans_le
    (hsq.trans_eq (congrArg ((2 * R) ^ 2 * ·) hgrad))

/-- Vector-valued Dirichlet Poincaré inequality in gradient form on `ShellH10 ω`. -/
theorem poincare_shellH10_val_le_grad (hω : Bornology.IsBounded (ω : Set ℝ²)) :
    ∃ cp : ℝ, 0 < cp ∧ ∀ w : ShellH10 ω,
      cp * ∑ i : Fin 3, ‖shellValL i w‖ ^ 2 ≤
        ∑ i : Fin 3, ∑ α : Fin 2, ‖shellDerivL i α w‖ ^ 2 := by
  refine (hω.subset_ball (0 : ℝ²)).elim fun R₀ hR₀ ↦ ?_
  have hsub := hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  have hc_pos : 0 < (2 * max R₀ 1) ^ 2 :=
    sq_pos_of_pos (mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_right R₀ 1)))
  refine ⟨1 / (2 * max R₀ 1) ^ 2, one_div_pos.mpr hc_pos, fun w ↦ inv_mul_le_of_le_mul hc_pos ?_⟩
  exact (Finset.sum_le_sum fun i _ ↦ poincare_shellH10_comp hsub w i).trans_eq
    (Finset.mul_sum _ _ _).symm

/-- Full `H¹₀(ω; ℝ³)` norm Poincaré inequality on `ShellH10 ω`. -/
theorem poincare_shellH10_norm_le_grad (hω : Bornology.IsBounded (ω : Set ℝ²)) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ShellH10 ω,
      c * ‖w‖ ^ 2 ≤ ∑ i : Fin 3, ∑ α : Fin 2, ‖shellDerivL i α w‖ ^ 2 := by
  refine (poincare_shellH10_val_le_grad hω).elim fun cp hcp ↦ ?_
  have halg : ∀ n v g : ℝ, n = v + g → cp * v ≤ g → (cp / (1 + cp)) * n ≤ g := fun n v g hn hv ↦ by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hcp.1] : 0 < 1 + cp), hn]; nlinarith [hcp.1]
  exact ⟨cp / (1 + cp), div_pos hcp.1 (by linarith [hcp.1]), fun w ↦
    halg _ _ _ ((norm_shellH10_sq w).trans Finset.sum_add_distrib) (hcp.2 w)⟩

/-! ### 3. Korn-Type Intermediate Estimates and Cosserat Korn Inequality -/

private lemma frobenius_sub_young_lower_bound (A B : Matrix (Fin 3) (Fin 2) ℝ)
    {ε : ℝ} (hε : 0 < ε) : (1 - ε) * ‖A‖ ^ 2 + (1 - 1 / ε) * ‖B‖ ^ 2 ≤ ‖A - B‖ ^ 2 := by
  have hsub : ‖A - B‖ ^ 2 = ‖A‖ ^ 2 - 2 * ⟪A, B⟫_ℝ + ‖B‖ ^ 2 := norm_sub_sq_real A B
  have hcs : ⟪A, B⟫_ℝ ≤ ‖A‖ * ‖B‖ := real_inner_le_norm A B
  have hexp : ε * (ε * ‖A‖ ^ 2 + (1 / ε) * ‖B‖ ^ 2 - 2 * (‖A‖ * ‖B‖)) =
      (ε * ‖A‖ - ‖B‖) ^ 2 := by field_simp [hε.ne']; ring
  linarith [nonneg_of_mul_nonneg_right (hexp ▸ sq_nonneg (ε * ‖A‖ - ‖B‖)) hε]

/-- Pointwise Young-type Frobenius lower bound for the linearized Cosserat shell strain matrix. -/
theorem linStrainMat_young_lower_bound (gradY0 vGrad : Matrix (Fin 3) (Fin 2) ℝ)
    (ϑ : Fin 3 → ℝ) {T : Matrix (Fin 3) (Fin 3) ℝ} {M ε : ℝ}
    (hT : IsUnit T.det) (hM_pos : 0 < M) (hTM : ‖T‖ ≤ M) (hε : 0 < ε) :
    (1 / M ^ 2) * ((1 - ε) * ‖vGrad‖ ^ 2 + (1 - 1 / ε) * ‖anti ϑ * gradY0‖ ^ 2) ≤
      ‖linStrainMat gradY0 T⁻¹ vGrad ϑ‖ ^ 2 := by
  have hy := frobenius_sub_young_lower_bound vGrad (anti ϑ * gradY0) hε
  have hinv := frobenius_norm_sq_appendZero_mul_inv_ge (vGrad - anti ϑ * gradY0) hT
  rw [← linStrainMat_def] at hinv
  exact inv_mul_le_of_le_mul (sq_pos_of_pos hM_pos)
    (hy.trans (hinv.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg T) hTM 2) (sq_nonneg _))))

private lemma norm_anti_mul_gradSurfaceMat_sq_le (y₀ : ℝ² → ℝ³) (x : ℝ²) (q : Fin 3 → ℝ)
    {M : ℝ} (hΘx : ‖gradTheta0 y₀ x‖ ≤ M) :
    ‖anti q * gradSurfaceMat y₀ x‖ ^ 2 ≤ 2 * M ^ 2 * ∑ i : Fin 3, q i ^ 2 := by
  have hmul := (pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.frobenius_norm_mul (anti q) (gradSurfaceMat y₀ x)) 2).trans_eq (mul_pow _ _ 2)
  have hsurf : ‖gradSurfaceMat y₀ x‖ ^ 2 ≤ M ^ 2 := by
    refine (?_ : ‖gradSurfaceMat y₀ x‖ ^ 2 ≤ ‖gradTheta0 y₀ x‖ ^ 2).trans
      (pow_le_pow_left₀ (norm_nonneg _) hΘx 2)
    rw [gradTheta0_def, frobenius_norm_sq_appendCol]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (unitNormalVec y₀ x i)]
  exact (hmul.trans (mul_le_mul_of_nonneg_left hsurf (sq_nonneg _))).trans_eq
    (by rw [frobenius_norm_sq_anti]; ring)

private lemma integrable_and_eq_norm_gradEval_sq (w : ShellH10 ω) :
    Integrable (fun x ↦ ‖shellH10GradEval w x‖ ^ 2) (volume.restrict (ω : Set ℝ²)) ∧
      (∫ x in (ω : Set ℝ²), ‖shellH10GradEval w x‖ ^ 2) =
        ∑ i : Fin 3, ∑ α : Fin 2, ‖shellDerivL i α w‖ ^ 2 := by
  have hpt : ∀ x, ‖shellH10GradEval w x‖ ^ 2 =
      ∑ i : Fin 3, ∑ α : Fin 2, (shellDerivL i α w x) ^ 2 := fun x ↦
    (matrix_norm_sq_eq_sum (shellH10GradEval w x)).trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun α _ ↦ congrArg (· ^ 2) (shellH10GradEval_apply w x i α))
  have hint := fun i α ↦ integrable_shellL2_sq (shellDerivL i α w)
  exact ⟨(integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun α _ ↦ hint i α).congr
      (Filter.Eventually.of_forall fun x ↦ (hpt x).symm),
    (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans
      ((integral_sum_2d hint).trans (Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun α _ ↦ (norm_shellL2_sq_eq_integral (shellDerivL i α w)).symm))⟩

private lemma integrable_and_le_anti_mul_gradSurfaceMat_sq
    (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    {MΘ : ℝ} (hMΘ : ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ) (w : ShellH10 ω) :
    Integrable (fun x ↦ ‖anti (shellH10ValEval w x) * gradSurfaceMat y₀ x‖ ^ 2)
      (volume.restrict (ω : Set ℝ²)) ∧
    (∫ x in (ω : Set ℝ²), ‖anti (shellH10ValEval w x) * gradSurfaceMat y₀ x‖ ^ 2) ≤
      2 * (max MΘ 0) ^ 2 * ∑ i : Fin 3, ‖shellValL i w‖ ^ 2 := by
  have hval_aesm : ∀ r : Fin 3, AEStronglyMeasurable (fun x ↦ shellH10ValEval w x r)
      (volume.restrict (ω : Set ℝ²)) := fun r ↦
    (Lp.aestronglyMeasurable (shellValL r w)).congr
      (Filter.Eventually.of_forall fun x ↦ (shellH10ValEval_apply w x r).symm)
  have hentry_aesm : ∀ i : Fin 3, ∀ α : Fin 2,
      AEStronglyMeasurable (fun x ↦ (anti (shellH10ValEval w x) * gradSurfaceMat y₀ x) i α)
        (volume.restrict (ω : Set ℝ²)) := fun i α ↦
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      (aesm_anti_entry hval_aesm i k).mul
        (aesm_of_continuousAt fun x hx ↦ continuousAt_gradSurfaceMat (hy₀ x hx) k α)).congr
      (Filter.Eventually.of_forall fun _ ↦ Matrix.mul_apply.symm)
  have hnorm_aesm :=
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun α _ ↦ (hentry_aesm i α).pow 2).congr
      (Filter.Eventually.of_forall fun _ ↦ (matrix_norm_sq_eq_sum _).symm)
  have hmaj_int : Integrable (fun x ↦ 2 * (max MΘ 0) ^ 2 * ∑ i : Fin 3, (shellValL i w x) ^ 2)
      (volume.restrict (ω : Set ℝ²)) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_shellL2_sq (shellValL i w)).const_mul _
  have hae_le : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      ‖anti (shellH10ValEval w x) * gradSurfaceMat y₀ x‖ ^ 2 ≤
        2 * (max MΘ 0) ^ 2 * ∑ i : Fin 3, (shellValL i w x) ^ 2 := by
    filter_upwards [ae_restrict_mem ω.isOpen.measurableSet] with x hx
    exact (norm_anti_mul_gradSurfaceMat_sq_le y₀ x (shellH10ValEval w x)
      ((hMΘ x hx).trans (le_max_left MΘ 0))).trans_eq (congrArg (2 * (max MΘ 0) ^ 2 * ·)
        (Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (shellH10ValEval_apply w x i)))
  have hint := hmaj_int.mono' hnorm_aesm
    (hae_le.mono fun _ hx ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le hx)
  have hsum_eq := (integral_const_mul (2 * (max MΘ 0) ^ 2) _).trans
    (congrArg (2 * (max MΘ 0) ^ 2 * ·)
      (integral_finsetSum Finset.univ fun i _ ↦ integrable_shellL2_sq (shellValL i w)))
  exact ⟨hint, (integral_mono_ae hint hmaj_int hae_le).trans_eq
    (hsum_eq.trans (congrArg (2 * (max MΘ 0) ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦
      (norm_shellL2_sq_eq_integral (shellValL i w)).symm)))⟩

section ShellRegularity

variable (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
  (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
  {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)

/-- `L²` Young-type lower bound for the weak linearized shell strain operator `linStrainOp` in
terms of the displacement gradient and microrotation skew-coupling integral. -/
theorem linStrainOp_young_lower_bound :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ (u : AdmissibleSpace ω) {ε : ℝ}, 0 < ε →
      lam₀ * ((1 - ε) * ∑ i : Fin 3, ∑ α : Fin 2, ‖shellDerivL i α u.fst‖ ^ 2 +
        (1 - 1 / ε) * ∫ x in (ω : Set ℝ²),
          ‖anti (shellH10ValEval u.snd x) * gradSurfaceMat y₀ x‖ ^ 2) ≤
        ‖linStrainOp hy₀ hΘ ha₀ hdet u‖ ^ 2 := by
  refine hΘ.elim fun MΘ hMΘ ↦ ?_
  have hM_pos : 0 < max MΘ 1 := lt_of_lt_of_le one_pos (le_max_right MΘ 1)
  refine ⟨1 / (max MΘ 1) ^ 2, one_div_pos.mpr (sq_pos_of_pos hM_pos), fun u ε hε ↦ ?_⟩
  have hgrad := integrable_and_eq_norm_gradEval_sq u.fst
  have hi_anti := (integrable_and_le_anti_mul_gradSurfaceMat_sq hy₀ hMΘ u.snd).1
  have hi_E := integrable_norm_shellL2MatEval_sq (linStrainOp hy₀ hΘ ha₀ hdet u)
  have hi_lhs := ((hgrad.1.const_mul (1 - ε)).fun_add
    (hi_anti.const_mul (1 - 1 / ε))).const_mul (1 / (max MΘ 1) ^ 2)
  have hae : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      (1 / (max MΘ 1) ^ 2) * ((1 - ε) * ‖shellH10GradEval u.fst x‖ ^ 2 +
        (1 - 1 / ε) * ‖anti (shellH10ValEval u.snd x) * gradSurfaceMat y₀ x‖ ^ 2) ≤
      ‖shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem ω.isOpen.measurableSet,
      linStrainOp_apply_ae hy₀ hΘ ha₀ hdet u] with x hx hEx
    exact (linStrainMat_young_lower_bound (gradSurfaceMat y₀ x) (shellH10GradEval u.fst x)
      (shellH10ValEval u.snd x) (isUnit_det_gradTheta0 (nc_ne_zero_of_det ha₀ hdet hx))
      hM_pos ((hMΘ x hx).trans (le_max_left MΘ 1)) hε).trans_eq
      (congrArg (fun X ↦ ‖X‖ ^ 2) hEx.symm)
  exact (integral_young_comb (1 / (max MΘ 1) ^ 2) (1 - ε) (1 - 1 / ε) _
    hgrad.1 hi_anti hgrad.2).trans_le
    ((integral_mono_ae hi_lhs hi_E hae).trans_eq (norm_shellL2Mat_sq_eq_integral _).symm)

/-- `L²` lower bound on the weak linearized bending-curvature operator `linCurvOp` in terms of the
squared `L²` weak-gradient norm of the microrotation field. -/
theorem linCurvOp_grad_lower_bound :
    ∃ cK : ℝ, 0 < cK ∧ ∀ u : AdmissibleSpace ω,
      cK * ∑ i : Fin 3, ∑ α : Fin 2, ‖shellDerivL i α u.snd‖ ^ 2 ≤
        ‖linCurvOp hy₀ hΘ ha₀ hdet u‖ ^ 2 := by
  refine hΘ.elim fun MΘ hMΘ ↦ ?_
  have hM2_pos : 0 < (max MΘ 1) ^ 2 := sq_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right MΘ 1))
  refine ⟨1 / (max MΘ 1) ^ 2, one_div_pos.mpr hM2_pos, fun u ↦ ?_⟩
  have hgrad := integrable_and_eq_norm_gradEval_sq u.snd
  have hi_K := integrable_norm_shellL2MatEval_sq (linCurvOp hy₀ hΘ ha₀ hdet u)
  have hae : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      (1 / (max MΘ 1) ^ 2) * ‖shellH10GradEval u.snd x‖ ^ 2 ≤
        ‖shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet u) x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem ω.isOpen.measurableSet,
      linCurvOp_apply_ae hy₀ hΘ ha₀ hdet u] with x hx hKx
    have hinv := frobenius_norm_sq_appendZero_mul_inv_ge (shellH10GradEval u.snd x)
      (isUnit_det_gradTheta0 (nc_ne_zero_of_det ha₀ hdet hx))
    have hM2 := pow_le_pow_left₀ (norm_nonneg _) ((hMΘ x hx).trans (le_max_left MΘ 1)) 2
    exact (inv_mul_le_of_le_mul hM2_pos
      (hinv.trans (mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)))).trans_eq
      (congrArg (fun X ↦ ‖X‖ ^ 2) (hKx.trans (linCurvMat_def _ _)).symm)
  exact ((congrArg ((1 / (max MΘ 1) ^ 2) * ·) hgrad.2.symm).trans
    (integral_const_mul (1 / (max MΘ 1) ^ 2) _).symm).trans_le
    ((integral_mono_ae (hgrad.1.const_mul _) hi_K hae).trans_eq
      (norm_shellL2Mat_sq_eq_integral _).symm)

/-- Combined `L²` lower bound on `linCurvOp` controlling both the microrotation gradient and the
skew-coupling term `‖anti ϑ * gradSurfaceMat y₀‖²` via Dirichlet Poincaré. -/
theorem linCurvOp_korn_lower_bound (hω : Bornology.IsBounded (ω : Set ℝ²)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ u : AdmissibleSpace ω,
      c₁ * ∑ i : Fin 3, ∑ α : Fin 2, ‖shellDerivL i α u.snd‖ ^ 2 +
        c₂ * (∫ x in (ω : Set ℝ²), ‖anti (shellH10ValEval u.snd x) * gradSurfaceMat y₀ x‖ ^ 2) ≤
        ‖linCurvOp hy₀ hΘ ha₀ hdet u‖ ^ 2 := by
  refine (linCurvOp_grad_lower_bound hy₀ hΘ ha₀ hdet).elim fun cK hcK_pr ↦ ?_
  refine (poincare_shellH10_val_le_grad hω).elim fun cp hcp_pr ↦ ?_
  refine hΘ.elim fun MΘ hMΘ ↦ ?_
  have hcK := hcK_pr.1; have hcp := hcp_pr.1
  have hB_pos : 0 < max (2 * (max MΘ 0) ^ 2) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  exact ⟨cK / 2, cK * cp / (2 * max (2 * (max MΘ 0) ^ 2) 1), by positivity, by positivity,
    fun u ↦ korn_curv_split_alg hB_pos hcp hcK
      (((integrable_and_le_anti_mul_gradSurfaceMat_sq hy₀ hMΘ u.snd).2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      (hcp_pr.2 u.snd) (hcK_pr.2 u)⟩

/-- Gradient Korn-type inequality on `AdmissibleSpace ω`: the sum of squared `L²` weak gradients of
displacement and microrotation is bounded by the sum of squared `L²` strain and curvature norms. -/
theorem cosserat_korn_grad_inequality (hω : Bornology.IsBounded (ω : Set ℝ²)) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : AdmissibleSpace ω,
      c * (∑ i : Fin 3, ∑ α : Fin 2, ‖shellDerivL i α u.fst‖ ^ 2 +
        ∑ i : Fin 3, ∑ α : Fin 2, ‖shellDerivL i α u.snd‖ ^ 2) ≤
        ‖linStrainOp hy₀ hΘ ha₀ hdet u‖ ^ 2 + ‖linCurvOp hy₀ hΘ ha₀ hdet u‖ ^ 2 := by
  refine (linStrainOp_young_lower_bound hy₀ hΘ ha₀ hdet).elim fun lam₀ hE_pr ↦ ?_
  refine (linCurvOp_korn_lower_bound hy₀ hΘ ha₀ hdet hω).elim fun c₁ hc₁_pr ↦ ?_
  refine hc₁_pr.elim fun c₂ hc₂_pr ↦ ?_
  refine (korn_eps_exists hE_pr.1 hc₂_pr.2.1).elim fun ε hε_pr ↦ ?_
  exact ⟨min (lam₀ * (1 - ε)) c₁, lt_min (mul_pos hE_pr.1 hε_pr.2.1) hc₂_pr.1, fun u ↦
    korn_combine_alg hε_pr.2.2
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _) (hE_pr.2 u hε_pr.1) (hc₂_pr.2.2 u)⟩

/-- Full Hilbert-norm Cosserat shell Korn inequality on `AdmissibleSpace ω`: on any bounded open
midsurface domain `ω ⊆ ℝ²`, `‖u‖²` is controlled by `‖linStrainOp u‖² + ‖linCurvOp u‖²`. -/
theorem cosserat_korn_inequality (hω : Bornology.IsBounded (ω : Set ℝ²)) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : AdmissibleSpace ω,
      c * ‖u‖ ^ 2 ≤ ‖linStrainOp hy₀ hΘ ha₀ hdet u‖ ^ 2 + ‖linCurvOp hy₀ hΘ ha₀ hdet u‖ ^ 2 := by
  refine (cosserat_korn_grad_inequality hy₀ hΘ ha₀ hdet hω).elim fun cg hcg ↦ ?_
  refine (poincare_shellH10_norm_le_grad hω).elim fun cp hcp ↦ ?_
  have halg : ∀ n n₁ n₂ g₁ g₂ rhs : ℝ, n = n₁ + n₂ → cp * n₁ ≤ g₁ → cp * n₂ ≤ g₂ →
      cg * (g₁ + g₂) ≤ rhs → (cg * cp) * n ≤ rhs := fun n n₁ n₂ g₁ g₂ rhs hn h1 h2 hg ↦ by
    rw [hn, show (cg * cp) * (n₁ + n₂) = cg * (cp * n₁ + cp * n₂) by ring]
    exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hcg.1.le).trans hg
  exact ⟨cg * cp, mul_pos hcg.1 hcp.1, fun u ↦
    halg _ _ _ _ _ _ (norm_admissible_sq u) (hcp.2 u.fst) (hcp.2 u.snd) (hcg.2 u)⟩

private lemma isCoercive_of_strain_curv (hω : Bornology.IsBounded (ω : Set ℝ²))
    {B : AdmissibleSpace ω →L[ℝ] AdmissibleSpace ω →L[ℝ] ℝ}
    (hB : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ u : AdmissibleSpace ω,
      c₁ * (‖linStrainOp hy₀ hΘ ha₀ hdet u‖ ^ 2 + ‖linCurvOp hy₀ hΘ ha₀ hdet u‖ ^ 2) ≤ B u u) :
    IsCoercive B := by
  refine hB.elim fun c₁ hc₁ ↦ (cosserat_korn_inequality hy₀ hΘ ha₀ hdet hω).elim fun ck hck ↦ ?_
  exact ⟨c₁ * ck, mul_pos hc₁.1 hck.1, fun u ↦ coercive_step_alg hc₁.1.le (hck.2 u) (hc₁.2 u)⟩

/-! ### 4. $O(h^5)$ and Repaired Truncated $O(h^3)$ Coercivity and Existence-Uniqueness -/

/-- Uniform upper bound on principal curvatures from boundedness above of `|κ₁|` and `|κ₂|`. -/
theorem principalCurv_le_max_sSup
    (hκ1_bdd : BddAbove ((fun x ↦ |principalCurv1 y₀ x|) '' (ω : Set ℝ²)))
    (hκ2_bdd : BddAbove ((fun x ↦ |principalCurv2 y₀ x|) '' (ω : Set ℝ²))) :
    ∀ x ∈ (ω : Set ℝ²), max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤
      max (sSup ((fun x ↦ |principalCurv1 y₀ x|) '' (ω : Set ℝ²)))
        (sSup ((fun x ↦ |principalCurv2 y₀ x|) '' (ω : Set ℝ²))) := fun x hx ↦
  max_le_max (le_csSup hκ1_bdd ⟨x, hx, rfl⟩) (le_csSup hκ2_bdd ⟨x, hx, rfl⟩)

private lemma shellBilinFormH5_strain_curv_coercive_nonempty (hne : (ω : Set ℝ²).Nonempty)
    {κMax α h : ℝ}
    (hκ_bd : ∀ x ∈ (ω : Set ℝ²), max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (hrcond : h * κMax < α) (hα : α < √(2 / 3 * (29 - √761)))
    {μ lam μc Lc b₁ b₂ b₃ : ℝ} (hμ : 0 < μ) (hμc : 0 < μc) (hlm : 0 < 2 * lam + μ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hLc : 0 < Lc) (hh : 0 < h) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ u : AdmissibleSpace ω,
      c₁ * (‖linStrainOp hy₀ hΘ ha₀ hdet u‖ ^ 2 + ‖linCurvOp hy₀ hΘ ha₀ hdet u‖ ^ 2) ≤
        shellBilinFormH5 hy₀ hΘ ha₀ hdet ⟨κMax, hκ_bd⟩ μ lam μc Lc b₁ b₂ b₃ h u u := by
  refine hne.elim fun x₀ hx₀ ↦ ?_
  have hα₀ : 0 < α := lt_of_le_of_lt (mul_nonneg hh.le
    ((abs_nonneg (principalCurv1 y₀ x₀)).trans ((le_max_left _ _).trans (hκ_bd x₀ hx₀)))) hrcond
  refine (propcoerh5_coercive_h5 hμ hμc hlm hb₁ hb₂ hb₃ hLc hh hα₀ hα).elim fun a₁ ha₁_pr ↦ ?_
  refine ⟨a₁ * a₀, mul_pos ha₁_pr.1 ha₀, fun u ↦ integral_strain_curv_lower_bound ha₁_pr.1 ha₀
    hdet (linStrainOp hy₀ hΘ ha₀ hdet u) (linCurvOp hy₀ hΘ ha₀ hdet u)
    (fun x ↦ shellEnergyH5 μ lam μc Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
      (tensorB y₀ x) (tensorC y₀ x) (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x)
      (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet u) x))
    (integrable_shellEnergyH5 hy₀ hΘ ha₀ hdet ⟨κMax, hκ_bd⟩ μ lam μc Lc b₁ b₂ b₃ h u)
    (shellBilinFormH5_self_eq_integral hy₀ hΘ ha₀ hdet ⟨κMax, hκ_bd⟩ μ lam μc Lc b₁ b₂ b₃ h u) ?_⟩
  filter_upwards [ae_restrict_mem ω.isOpen.measurableSet] with x hx
  have hnc := nc_ne_zero_of_det ha₀ hdet hx
  exact drop_mid_nonneg ha₁_pr.1.le (sq_nonneg _)
    (ha₁_pr.2 (gaussCurv y₀ x) (meanCurv y₀ x) (principalCurv1 y₀ x) (principalCurv2 y₀ x)
      (tensorB y₀ x) (tensorC y₀ x) (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x)
      (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet u) x)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hκ_bd x hx) hh.le) hrcond)
      (principalCurv1_mul_principalCurv2 (hy₀ x hx) hnc).symm
      (principalCurv1_add_principalCurv2 y₀ x).symm)

/-- Strain-curvature `L²` coercivity of the $O(h^5)$ Cosserat shell bilinear form `shellBilinFormH5`
under `h * κMax < α < √(2 / 3 * (29 - √761))`. -/
theorem shellBilinFormH5_strain_curv_coercive {κMax α h : ℝ}
    (hκ_bd : ∀ x ∈ (ω : Set ℝ²), max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (hrcond : h * κMax < α) (hα : α < √(2 / 3 * (29 - √761)))
    {μ lam μc Lc b₁ b₂ b₃ : ℝ} (hμ : 0 < μ) (hμc : 0 < μc) (hlm : 0 < 2 * lam + μ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hLc : 0 < Lc) (hh : 0 < h) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ u : AdmissibleSpace ω,
      c₁ * (‖linStrainOp hy₀ hΘ ha₀ hdet u‖ ^ 2 + ‖linCurvOp hy₀ hΘ ha₀ hdet u‖ ^ 2) ≤
        shellBilinFormH5 hy₀ hΘ ha₀ hdet ⟨κMax, hκ_bd⟩ μ lam μc Lc b₁ b₂ b₃ h u u := by
  by_cases hne : (ω : Set ℝ²).Nonempty
  · exact shellBilinFormH5_strain_curv_coercive_nonempty hy₀ hΘ ha₀ hdet hne hκ_bd hrcond hα
      hμ hμc hlm hb₁ hb₂ hb₃ hLc hh
  · exact ⟨1, one_pos, fun u ↦ zero_clm_coercive _ _ _ (admissible_eq_zero_of_not_nonempty hne u)⟩

/-- Lax–Milgram coercivity of `shellBilinFormH5` on `AdmissibleSpace ω`. -/
theorem isCoercive_shellBilinFormH5 (hω : Bornology.IsBounded (ω : Set ℝ²)) {κMax α h : ℝ}
    (hκ_bd : ∀ x ∈ (ω : Set ℝ²), max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (hrcond : h * κMax < α) (hα : α < √(2 / 3 * (29 - √761)))
    {μ lam μc Lc b₁ b₂ b₃ : ℝ} (hμ : 0 < μ) (hμc : 0 < μc) (hlm : 0 < 2 * lam + μ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hLc : 0 < Lc) (hh : 0 < h) :
    IsCoercive (shellBilinFormH5 hy₀ hΘ ha₀ hdet ⟨κMax, hκ_bd⟩ μ lam μc Lc b₁ b₂ b₃ h) :=
  isCoercive_of_strain_curv hy₀ hΘ ha₀ hdet hω
    (shellBilinFormH5_strain_curv_coercive hy₀ hΘ ha₀ hdet hκ_bd hrcond hα
      hμ hμc hlm hb₁ hb₂ hb₃ hLc hh)

/-- Existence and uniqueness of weak solutions in `AdmissibleSpace ω` for the linearized $O(h^5)$
Cosserat shell variational problem under `h * κMax < α < √(2 / 3 * (29 - √761))`. -/
theorem th100_existence_uniqueness_h5 (hω : Bornology.IsBounded (ω : Set ℝ²)) {κMax α h : ℝ}
    (hκ_bd : ∀ x ∈ (ω : Set ℝ²), max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (hrcond : h * κMax < α) (hα : α < √(2 / 3 * (29 - √761)))
    {μ lam μc Lc b₁ b₂ b₃ : ℝ} (hμ : 0 < μ) (hμc : 0 < μc) (hlm : 0 < 2 * lam + μ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hLc : 0 < Lc) (hh : 0 < h)
    (PiLin : StrongDual ℝ (AdmissibleSpace ω)) :
    ∃! u : AdmissibleSpace ω, ∀ w : AdmissibleSpace ω,
      shellBilinFormH5 hy₀ hΘ ha₀ hdet ⟨κMax, hκ_bd⟩ μ lam μc Lc b₁ b₂ b₃ h u w = PiLin w :=
  (isCoercive_shellBilinFormH5 hy₀ hΘ ha₀ hdet hω hκ_bd hrcond hα
    hμ hμc hlm hb₁ hb₂ hb₃ hLc hh).existsUnique_forall_eq PiLin

/-- Supremum-form existence and uniqueness for the linearized $O(h^5)$ Cosserat shell model on a
bounded nonempty midsurface domain `ω` with principal curvatures bounded above. -/
theorem th100_existence_uniqueness_h5_sSup (hω : Bornology.IsBounded (ω : Set ℝ²))
    (hne : (ω : Set ℝ²).Nonempty)
    (hκ1_bdd : BddAbove ((fun x ↦ |principalCurv1 y₀ x|) '' (ω : Set ℝ²)))
    (hκ2_bdd : BddAbove ((fun x ↦ |principalCurv2 y₀ x|) '' (ω : Set ℝ²))) {α h : ℝ}
    (hrcond : h * max (sSup ((fun x ↦ |principalCurv1 y₀ x|) '' (ω : Set ℝ²)))
      (sSup ((fun x ↦ |principalCurv2 y₀ x|) '' (ω : Set ℝ²))) < α)
    (hα : α < √(2 / 3 * (29 - √761)))
    {μ lam μc Lc b₁ b₂ b₃ : ℝ} (hμ : 0 < μ) (hμc : 0 < μc) (hlm : 0 < 2 * lam + μ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hLc : 0 < Lc) (hh : 0 < h)
    (PiLin : StrongDual ℝ (AdmissibleSpace ω)) :
    ∃! u : AdmissibleSpace ω, ∀ w : AdmissibleSpace ω,
      shellBilinFormH5 hy₀ hΘ ha₀ hdet ⟨_, principalCurv_le_max_sSup hκ1_bdd hκ2_bdd⟩
        μ lam μc Lc b₁ b₂ b₃ h u w = PiLin w :=
  (isCoercive_of_strain_curv hy₀ hΘ ha₀ hdet hω
    (shellBilinFormH5_strain_curv_coercive_nonempty hy₀ hΘ ha₀ hdet hne
      (principalCurv_le_max_sSup hκ1_bdd hκ2_bdd) hrcond hα
      hμ hμc hlm hb₁ hb₂ hb₃ hLc hh)).existsUnique_forall_eq PiLin

private lemma linStrainMat_cayley_hamilton {x : ℝ²}
    (hy₀x : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0)
    (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) :
    let E := linStrainMat (gradSurfaceMat y₀ x) (gradTheta0 y₀ x)⁻¹ vGrad ϑ
    let B := tensorB y₀ x
    E * B * B - (2 * meanCurv y₀ x) • (E * B) + gaussCurv y₀ x • E = 0 := by
  intro E B
  have hCH := congrArg (E * ·) (tensorB_sq_sub_two_meanCurv_add_gaussCurv_eq_zero hy₀x hnc)
  simp only [Matrix.mul_zero, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
    ← Matrix.mul_assoc, E, linStrainMat_mul_tensorA hnc] at hCH
  exact hCH

/-- Strain-curvature `L²` coercivity of the truncated $O(h^3)$ Cosserat shell bilinear form
`shellBilinFormH3` under the repaired constitutive-dependent thickness conditions. -/
theorem shellBilinFormH3_strain_curv_coercive {κMax : ℝ}
    (hκ_bd : ∀ x ∈ (ω : Set ℝ²), max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    {μ lam μc Lc b₁ b₂ b₃ h : ℝ} (hμ : 0 < μ) (hμc : 0 < μc) (hlm : 0 < 2 * lam + μ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hLc : 0 < Lc) (hh : 0 < h)
    (hcond : (∃ α, 0 < α ∧ α < 2 * √3 ∧ h * κMax < α ∧
        h ^ 2 < ((5 - 2 * √6) * (α ^ 2 - 12) ^ 2 / (4 * α ^ 2)) *
          (curvMinEig μ Lc b₁ b₂ b₃ / max (shellInftyMaxEig μ lam) μc)) ∨
      (∃ a, 0 < a ∧ h * κMax < 1 / a ∧
        max (1 + √2 / 2) ((1 + √(1 + 3 * (max (shellInftyMaxEig μ lam) μc /
          min (shellInftyMinEig μ lam) μc))) / 2) < a)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ u : AdmissibleSpace ω,
      c₁ * (‖linStrainOp hy₀ hΘ ha₀ hdet u‖ ^ 2 + ‖linCurvOp hy₀ hΘ ha₀ hdet u‖ ^ 2) ≤
        shellBilinFormH3 hy₀ hΘ ha₀ hdet ⟨κMax, hκ_bd⟩ μ lam μc Lc b₁ b₂ b₃ h u u := by
  refine (coerh3r_coercive_h3 hμ hμc hlm hb₁ hb₂ hb₃ hLc hh hcond).elim fun a₁ ha₁_pr ↦ ?_
  refine ⟨a₁ * a₀, mul_pos ha₁_pr.1 ha₀, fun u ↦ integral_strain_curv_lower_bound ha₁_pr.1 ha₀
    hdet (linStrainOp hy₀ hΘ ha₀ hdet u) (linCurvOp hy₀ hΘ ha₀ hdet u)
    (fun x ↦ shellEnergyH3 μ lam μc Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
      (tensorB y₀ x) (tensorC y₀ x) (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x)
      (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet u) x))
    (integrable_shellEnergyH3 hy₀ hΘ ha₀ hdet ⟨κMax, hκ_bd⟩ μ lam μc Lc b₁ b₂ b₃ h u)
    (shellBilinFormH3_self_eq_integral hy₀ hΘ ha₀ hdet ⟨κMax, hκ_bd⟩ μ lam μc Lc b₁ b₂ b₃ h u) ?_⟩
  filter_upwards [ae_restrict_mem ω.isOpen.measurableSet,
    linStrainOp_apply_ae hy₀ hΘ ha₀ hdet u] with x hx hEx
  have hnc := nc_ne_zero_of_det ha₀ hdet hx
  have hB_op : ∀ X : Matrix (Fin 3) (Fin 3) ℝ,
      ‖X * tensorB y₀ x‖ ≤ max |principalCurv1 y₀ x| |principalCurv2 y₀ x| * ‖X‖ := fun X ↦ by
    have h := frobenius_norm_mul_tensorB_le (hy₀ x hx) hnc X; rwa [principalCurvMaxAbs_def] at h
  have hCH : shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x * tensorB y₀ x * tensorB y₀ x -
      (2 * meanCurv y₀ x) • (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x * tensorB y₀ x) +
      gaussCurv y₀ x • shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x = 0 := by
    rw [hEx]; exact linStrainMat_cayley_hamilton (hy₀ x hx) hnc _ _
  exact drop_mid_nonneg ha₁_pr.1.le (sq_nonneg _)
    (ha₁_pr.2 (gaussCurv y₀ x) (meanCurv y₀ x) (principalCurv1 y₀ x) (principalCurv2 y₀ x)
      (tensorB y₀ x) (tensorC y₀ x) (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x)
      (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet u) x)
      (hκ_bd x hx) (principalCurv1_mul_principalCurv2 (hy₀ x hx) hnc).symm
      (principalCurv1_add_principalCurv2 y₀ x).symm hB_op (frobenius_norm_tensorC_mul_le hnc) hCH)

/-- Lax–Milgram coercivity of `shellBilinFormH3` on `AdmissibleSpace ω` under the repaired
constitutive-dependent thickness conditions. -/
theorem isCoercive_shellBilinFormH3 (hω : Bornology.IsBounded (ω : Set ℝ²)) {κMax : ℝ}
    (hκ_bd : ∀ x ∈ (ω : Set ℝ²), max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    {μ lam μc Lc b₁ b₂ b₃ h : ℝ} (hμ : 0 < μ) (hμc : 0 < μc) (hlm : 0 < 2 * lam + μ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hLc : 0 < Lc) (hh : 0 < h)
    (hcond : (∃ α, 0 < α ∧ α < 2 * √3 ∧ h * κMax < α ∧
        h ^ 2 < ((5 - 2 * √6) * (α ^ 2 - 12) ^ 2 / (4 * α ^ 2)) *
          (curvMinEig μ Lc b₁ b₂ b₃ / max (shellInftyMaxEig μ lam) μc)) ∨
      (∃ a, 0 < a ∧ h * κMax < 1 / a ∧
        max (1 + √2 / 2) ((1 + √(1 + 3 * (max (shellInftyMaxEig μ lam) μc /
          min (shellInftyMinEig μ lam) μc))) / 2) < a)) :
    IsCoercive (shellBilinFormH3 hy₀ hΘ ha₀ hdet ⟨κMax, hκ_bd⟩ μ lam μc Lc b₁ b₂ b₃ h) :=
  isCoercive_of_strain_curv hy₀ hΘ ha₀ hdet hω
    (shellBilinFormH3_strain_curv_coercive hy₀ hΘ ha₀ hdet hκ_bd hμ hμc hlm hb₁ hb₂ hb₃ hLc hh
      hcond)

/-- Existence and uniqueness of weak solutions in `AdmissibleSpace ω` for the truncated $O(h^3)$
Cosserat shell variational problem under the repaired constitutive-dependent thickness bounds. -/
theorem th1h3_existence_uniqueness_h3 (hω : Bornology.IsBounded (ω : Set ℝ²)) {κMax : ℝ}
    (hκ_bd : ∀ x ∈ (ω : Set ℝ²), max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    {μ lam μc Lc b₁ b₂ b₃ h : ℝ} (hμ : 0 < μ) (hμc : 0 < μc) (hlm : 0 < 2 * lam + μ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hLc : 0 < Lc) (hh : 0 < h)
    (hcond : (∃ α, 0 < α ∧ α < 2 * √3 ∧ h * κMax < α ∧
        h ^ 2 < ((5 - 2 * √6) * (α ^ 2 - 12) ^ 2 / (4 * α ^ 2)) *
          (curvMinEig μ Lc b₁ b₂ b₃ / max (shellInftyMaxEig μ lam) μc)) ∨
      (∃ a, 0 < a ∧ h * κMax < 1 / a ∧
        max (1 + √2 / 2) ((1 + √(1 + 3 * (max (shellInftyMaxEig μ lam) μc /
          min (shellInftyMinEig μ lam) μc))) / 2) < a))
    (PiLin : StrongDual ℝ (AdmissibleSpace ω)) :
    ∃! u : AdmissibleSpace ω, ∀ w : AdmissibleSpace ω,
      shellBilinFormH3 hy₀ hΘ ha₀ hdet ⟨κMax, hκ_bd⟩ μ lam μc Lc b₁ b₂ b₃ h u w = PiLin w :=
  (isCoercive_shellBilinFormH3 hy₀ hΘ ha₀ hdet hω hκ_bd
    hμ hμc hlm hb₁ hb₂ hb₃ hLc hh hcond).existsUnique_forall_eq PiLin

/-- Branch-(i) existence and uniqueness of weak solutions in `AdmissibleSpace ω` for the repaired
truncated $O(h^3)$ Cosserat shell model. -/
theorem th1h3_existence_uniqueness_h3_i (hω : Bornology.IsBounded (ω : Set ℝ²)) {κMax α h : ℝ}
    (hκ_bd : ∀ x ∈ (ω : Set ℝ²), max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (hα₀ : 0 < α) (hα₁ : α < 2 * √3) (hrcond : h * κMax < α)
    {μ lam μc Lc b₁ b₂ b₃ : ℝ} (hμ : 0 < μ) (hμc : 0 < μc) (hlm : 0 < 2 * lam + μ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hLc : 0 < Lc) (hh : 0 < h)
    (hh_ub : h ^ 2 < ((5 - 2 * √6) * (α ^ 2 - 12) ^ 2 / (4 * α ^ 2)) *
      (curvMinEig μ Lc b₁ b₂ b₃ / max (shellInftyMaxEig μ lam) μc))
    (PiLin : StrongDual ℝ (AdmissibleSpace ω)) :
    ∃! u : AdmissibleSpace ω, ∀ w : AdmissibleSpace ω,
      shellBilinFormH3 hy₀ hΘ ha₀ hdet ⟨κMax, hκ_bd⟩ μ lam μc Lc b₁ b₂ b₃ h u w = PiLin w :=
  th1h3_existence_uniqueness_h3 hy₀ hΘ ha₀ hdet hω hκ_bd hμ hμc hlm hb₁ hb₂ hb₃ hLc hh
    (Or.inl ⟨α, hα₀, hα₁, hrcond, hh_ub⟩) PiLin

/-- Branch-(ii) existence and uniqueness of weak solutions in `AdmissibleSpace ω` for the repaired
truncated $O(h^3)$ Cosserat shell model. -/
theorem th1h3_existence_uniqueness_h3_ii (hω : Bornology.IsBounded (ω : Set ℝ²)) {κMax a h : ℝ}
    (hκ_bd : ∀ x ∈ (ω : Set ℝ²), max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    {μ lam μc Lc b₁ b₂ b₃ : ℝ} (hμ : 0 < μ) (hμc : 0 < μc) (hlm : 0 < 2 * lam + μ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hLc : 0 < Lc) (hh : 0 < h)
    (ha_lb : max (1 + √2 / 2)
      ((1 + √(1 + 3 * (max (shellInftyMaxEig μ lam) μc / min (shellInftyMinEig μ lam) μc))) / 2) <
        a)
    (hrcond : h * κMax < 1 / a) (PiLin : StrongDual ℝ (AdmissibleSpace ω)) :
    ∃! u : AdmissibleSpace ω, ∀ w : AdmissibleSpace ω,
      shellBilinFormH3 hy₀ hΘ ha₀ hdet ⟨κMax, hκ_bd⟩ μ lam μc Lc b₁ b₂ b₃ h u w = PiLin w :=
  th1h3_existence_uniqueness_h3 hy₀ hΘ ha₀ hdet hω hκ_bd hμ hμc hlm hb₁ hb₂ hb₃ hLc hh
    (Or.inr ⟨a, lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans ha_lb.le), hrcond, ha_lb⟩)
    PiLin

end ShellRegularity

/-! ### 5. Thickness Comparison and Constitutive Dependence -/

/-- Branch (ii) of the truncated $O(h^3)$ existence condition is strictly more restrictive on
`h * κMax` than the constitutive-independent $O(h^5)$ threshold `√(2 / 3 * (29 - √761))`. -/
theorem remark_3_4_branch_ii_stricter_than_h5 {μ lam μc a h κMax : ℝ}
    (hμ : 0 < μ) (hμc : 0 < μc) (hlm : 0 < 2 * lam + μ)
    (ha : max (1 + √2 / 2)
      ((1 + √(1 + 3 * (max (shellInftyMaxEig μ lam) μc / min (shellInftyMinEig μ lam) μc))) / 2) <
        a) :
    (3 / 2 : ℝ) ≤ (1 + √(1 + 3 * (max (shellInftyMaxEig μ lam) μc /
        min (shellInftyMinEig μ lam) μc))) / 2 ∧
      0 < 1 / a ∧ 1 / a < 2 - √2 ∧ 2 - √2 < √(2 / 3 * (29 - √761)) ∧
      (h * κMax < 1 / a → ∃ α, 0 < α ∧ α < √(2 / 3 * (29 - √761)) ∧ h * κMax < α) := by
  have hc_min : 0 < min (shellInftyMinEig μ lam) μc := lt_min (shellInftyMinEig_pos hμ hlm) hμc
  have hρ_ge : 1 ≤ max (shellInftyMaxEig μ lam) μc / min (shellInftyMinEig μ lam) μc :=
    (one_le_div hc_min).mpr ((min_le_left _ _).trans
      ((shellInftyMinEig_le_shellInftyMaxEig μ lam).trans (le_max_left _ _)))
  have hsqrt4 := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by linarith)).mpr
    (by linarith : (2 : ℝ) ^ 2 ≤
      1 + 3 * (max (shellInftyMaxEig μ lam) μc / min (shellInftyMinEig μ lam) μc))
  have ha1 : 1 + √2 / 2 < a := lt_of_le_of_lt (le_max_left _ _) ha
  have h2_gt : (13 / 10 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2_lt : √2 < (3 / 2 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have ha_pos : 0 < a := by linarith
  have h1a_lt : 1 / a < 2 - √2 := by
    have hprod_id : (1 + √2 / 2) * (2 - √2) = 1 := by
      have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
    rw [div_lt_iff₀ ha_pos]; linarith [mul_lt_mul_of_pos_right ha1 (by linarith : 0 < 2 - √2)]
  have h2s2_lt_h5 : 2 - √2 < √(2 / 3 * (29 - √761)) := by
    have h761_lt : √761 < (276 / 10 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact Real.lt_sqrt_of_sq_lt (by nlinarith : (2 - √2) ^ 2 < 2 / 3 * (29 - √761))
  exact ⟨by linarith, one_div_pos.mpr ha_pos, h1a_lt, h2s2_lt_h5,
    fun hκ ↦ ⟨1 / a, one_div_pos.mpr ha_pos, h1a_lt.trans h2s2_lt_h5, hκ⟩⟩

/-- Constitutive dependence of branch (i) of the truncated $O(h^3)$ model: for fixed `h > 0`,
`0 < α < 2 * √3`, and positive moduli, the branch-(i) upper bound on `h²` is positive for every
`μc > 0`, yet fails for all sufficiently large `μc ≥ μc₀`. -/
theorem remark_3_4_branch_i_constitutive_restriction {μ lam Lc b₁ b₂ b₃ h α : ℝ}
    (hh : 0 < h) (hα₀ : 0 < α) (hα₁ : α < 2 * √3) (hμ : 0 < μ) (hlm : 0 < 2 * lam + μ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hLc : 0 < Lc) :
    ∃ μc₀ : ℝ, 0 < μc₀ ∧ ∀ μc : ℝ, μc₀ ≤ μc →
      0 < ((5 - 2 * √6) * (α ^ 2 - 12) ^ 2 / (4 * α ^ 2)) *
          (curvMinEig μ Lc b₁ b₂ b₃ / max (shellInftyMaxEig μ lam) μc) ∧
      ¬ (h ^ 2 < ((5 - 2 * √6) * (α ^ 2 - 12) ^ 2 / (4 * α ^ 2)) *
          (curvMinEig μ Lc b₁ b₂ b₃ / max (shellInftyMaxEig μ lam) μc)) := by
  have h5_pos : 0 < 5 - 2 * √6 := by
    linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5 / 2)).mpr (by norm_num : (6 : ℝ) < _)]
  have hα_sq_lt : α ^ 2 < 12 := by
    have hsq : (2 * √3) ^ 2 = 12 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith [pow_lt_pow_left₀ hα₁ hα₀.le two_ne_zero]
  let Knum := ((5 - 2 * √6) * (α ^ 2 - 12) ^ 2 / (4 * α ^ 2)) * curvMinEig μ Lc b₁ b₂ b₃
  have hK_pos : 0 < Knum := mul_pos (div_pos (mul_pos h5_pos (sq_pos_of_ne_zero (by linarith)))
    (by positivity)) (curvMinEig_pos hμ hLc hb₁ hb₂ hb₃)
  have hμc₀_pos : 0 < max (shellInftyMaxEig μ lam) (Knum / h ^ 2) :=
    lt_of_lt_of_le (shellInftyMaxEig_pos hμ hlm) (le_max_left _ _)
  refine ⟨max (shellInftyMaxEig μ lam) (Knum / h ^ 2), hμc₀_pos, fun μc hμc ↦ ?_⟩
  have hμc_pos : 0 < μc := lt_of_lt_of_le hμc₀_pos hμc
  rw [max_eq_right ((le_max_left _ _).trans hμc),
    show ((5 - 2 * √6) * (α ^ 2 - 12) ^ 2 / (4 * α ^ 2)) * (curvMinEig μ Lc b₁ b₂ b₃ / μc) =
      Knum / μc by dsimp only [Knum]; ring]
  exact ⟨div_pos hK_pos hμc_pos, fun hlt ↦ by
    linarith [(div_le_iff₀ (sq_pos_of_pos hh)).mp ((le_max_right _ _).trans hμc),
      (lt_div_iff₀' hμc_pos).mp hlt]⟩

/-- On any curved shell (`0 < κMax`) at fixed thickness `h > 0`, the entire repaired truncated
$O(h^3)$ existence hypothesis fails for all sufficiently large Cosserat couple moduli `μc ≥ μc₀`. -/
theorem remark_3_4_curved_h3_constitutive_failure {μ lam Lc b₁ b₂ b₃ h κMax : ℝ}
    (hh : 0 < h) (hκ : 0 < κMax) (hμ : 0 < μ) (hlm : 0 < 2 * lam + μ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hLc : 0 < Lc) :
    ∃ μc₀ : ℝ, 0 < μc₀ ∧ ∀ μc : ℝ, μc₀ ≤ μc →
      ¬ ((∃ α, 0 < α ∧ α < 2 * √3 ∧ h * κMax < α ∧
            h ^ 2 < ((5 - 2 * √6) * (α ^ 2 - 12) ^ 2 / (4 * α ^ 2)) *
              (curvMinEig μ Lc b₁ b₂ b₃ / max (shellInftyMaxEig μ lam) μc)) ∨
          (∃ a, 0 < a ∧ h * κMax < 1 / a ∧
            max (1 + √2 / 2) ((1 + √(1 + 3 * (max (shellInftyMaxEig μ lam) μc /
              min (shellInftyMinEig μ lam) μc))) / 2) < a)) := by
  have hc1_pos : 0 < shellInftyMinEig μ lam := shellInftyMinEig_pos hμ hlm
  have hc2_pos : 0 < curvMinEig μ Lc b₁ b₂ b₃ := curvMinEig_pos hμ hLc hb₁ hb₂ hb₃
  have hhκ_pos : 0 < h * κMax := mul_pos hh hκ
  let B₁ := 180 * curvMinEig μ Lc b₁ b₂ b₃ / (h ^ 2 * (h * κMax) ^ 2)
  let B₂ := shellInftyMinEig μ lam * (2 / (h * κMax)) ^ 2
  have hμc₀_pos : 0 < max (shellInftyMaxEig μ lam) (max B₁ B₂) :=
    lt_of_lt_of_le (shellInftyMaxEig_pos hμ hlm) (le_max_left _ _)
  refine ⟨max (shellInftyMaxEig μ lam) (max B₁ B₂), hμc₀_pos, fun μc hμc hdisj ↦ ?_⟩
  have hμc_pos : 0 < μc := lt_of_lt_of_le hμc₀_pos hμc
  have hmax : max (shellInftyMaxEig μ lam) μc = μc := max_eq_right ((le_max_left _ _).trans hμc)
  have hmin : min (shellInftyMinEig μ lam) μc = shellInftyMinEig μ lam :=
    min_eq_left ((shellInftyMinEig_le_shellInftyMaxEig μ lam).trans ((le_max_left _ _).trans hμc))
  rcases hdisj with ⟨α, hα₀, hα₁, hκ_lt, hh2_lt⟩ | ⟨a, ha_pos, hκ_lt, ha_gt⟩
  · have hnum_le : (5 - 2 * √6) * (α ^ 2 - 12) ^ 2 ≤ 5 * 144 := by
      have hsq : (2 * √3) ^ 2 = 12 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hα_sq_lt : α ^ 2 < 12 := by linarith [pow_lt_pow_left₀ hα₁ hα₀.le two_ne_zero]
      nlinarith [sq_nonneg α, Real.lt_sqrt_of_sq_lt (by norm_num : (2 : ℝ) ^ 2 < 6)]
    have hfrac_le : (5 - 2 * √6) * (α ^ 2 - 12) ^ 2 / (4 * α ^ 2) ≤ 180 / (h * κMax) ^ 2 :=
      (div_le_div₀ (by norm_num) hnum_le (by positivity)
        (by linarith [pow_le_pow_left₀ hhκ_pos.le hκ_lt.le 2] :
          4 * (h * κMax) ^ 2 ≤ 4 * α ^ 2)).trans_eq (by field_simp [hhκ_pos.ne']; norm_num)
    rw [hmax] at hh2_lt
    have hB1_le : B₁ ≤ μc := (le_max_left B₁ B₂).trans ((le_max_right _ _).trans hμc)
    have hstep1 := mul_le_mul_of_nonneg_right hfrac_le (div_nonneg hc2_pos.le hμc_pos.le)
    have hstep2 : (180 / (h * κMax) ^ 2) * (curvMinEig μ Lc b₁ b₂ b₃ / μc) =
        (B₁ * h ^ 2) / μc := by dsimp only [B₁]; field_simp [hh.ne', hhκ_pos.ne', hμc_pos.ne']
    linarith [hstep1.trans (hstep2.trans_le
      ((div_le_iff₀' hμc_pos).mpr (mul_le_mul_of_nonneg_right hB1_le (sq_nonneg h))))]
  · have hrat_ge : (2 / (h * κMax)) ^ 2 ≤ μc / shellInftyMinEig μ lam :=
      (le_div_iff₀' hc1_pos).mpr ((le_max_right B₁ B₂).trans ((le_max_right _ _).trans hμc))
    have hsqrt_gt : 2 / (h * κMax) <
        √(1 + 3 * (max (shellInftyMaxEig μ lam) μc / min (shellInftyMinEig μ lam) μc)) := by
      rw [hmax, hmin]; exact Real.lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg (2 / (h * κMax))])
    have ha_gt_inv : 1 / (h * κMax) < a := by
      have ha_gt2 := lt_of_le_of_lt (le_max_right _ _) ha_gt
      linarith [show 2 / (h * κMax) = 2 * (1 / (h * κMax)) by ring]
    have hm := mul_lt_mul_of_pos_left ha_gt_inv hhκ_pos
    rw [mul_one_div_cancel hhκ_pos.ne'] at hm
    linarith [(div_lt_iff₀ ha_pos).mpr hm]

end Papers.arxiv_2208_04574

end
