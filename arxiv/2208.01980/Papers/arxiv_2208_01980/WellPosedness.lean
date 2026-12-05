module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, Bishal Chhetri, D. K. K.
   Vamsi, Swapna Muthusamy, Vijay M. Bhagat, "A Comprehensive and Detailed Within-Host Modeling
   Study involving crucial Bio markers and Optimal Drug regimen for Lepra Type-I Reaction : A
   Deterministic Approach", arXiv:2208.01980, https://arxiv.org/abs/2208.01980. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01980.Defs
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Order.LiminfLimsup
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Regularity, Positivity, Boundedness, Global Well-Posedness, and Equilibria (`Sec 3.1–3.3`)

Analytic and algebraic foundations for the uncontrolled within-host Type-I lepra reaction ODE
system `(1)–(3)` (`main.tex` Section 3.1–3.3, L209–308) under standard Lean axioms:

1. **Vector-field regularity**: `hasFDerivAt_lepraField` matching `lepraJacobian`, $C^\infty$
   smoothness `contDiff_lepraField`, and `locallyLipschitzOn_lepraField`.
2. **Positivity (`Theorem 1`, `main.tex` L213–239)**: `nonnegOrthant_invariant_on_Icc`, strict
   positivity `positivity_on_Icc`, and L224 sign-typo counterexamples
   (`susceptible_drop_lt_printed`, `lepraField_zero_lt_printed_ineq`,
   `clinical_printed_positivity_ineq_false`).
3. **Boundedness (`Theorem 2`, `main.tex` L240–273)**: `sum_susceptible_infected_bound_on_Icc`,
   `bacterial_load_bound_on_Icc`, `invariantCompactBox`, `boundedness_on_Icc`,
   `limsup_susceptible_add_infected_le`, and `limsup_bacterial_le`.
4. **Global existence and uniqueness (`Theorem 3`, `main.tex` L275–294)**:
   `existsUnique_global_lepraSol` in $\mathbb{R}_+^3$ via
   `ODE.existsUnique_globalForwardODESol_of_compact_trap`.
5. **Next-generation matrix, $\mathcal{R}_0$, and equilibria (`main.tex` L296–306)**:
   `nextGenMatrix_eq`, `nextGenMatrix_charpoly`, `spectralRadius_nextGenMatrix_eq`,
   `spectralRadius_complex_nextGenMatrix_eq`, `lepraField_eq_zero_iff`, and L301 erratum witness
   `printedDiseaseFreePoint_not_equilibrium`.

## Source correspondence

- Theorem 1 (Positivity, `main.tex` L213–239): `nonnegOrthant_invariant_on_Icc`,
  `positivity_on_Icc`.
- Theorem 2 (Boundedness, `main.tex` L240–273): `sum_susceptible_infected_bound_on_Icc`,
  `bacterial_load_bound_on_Icc`, `boundedness_on_Icc`, `invariantCompactBox`,
  `limsup_susceptible_add_infected_le`, `limsup_bacterial_le`.
- Theorem 3 (Existence and uniqueness, `main.tex` L275–294): `existsUnique_global_lepraSol`.
- Section 3.3 (`main.tex` L296–306): `nextGenMatrix_eq`, `nextGenMatrix_charpoly`,
  `spectralRadius_nextGenMatrix_eq`, `lepraField_diseaseFreeEquilibrium_eq_zero`,
  `lepraField_endemicEquilibrium_eq_zero`, `endemicEquilibrium_mem_positiveOrthant_iff`,
  `lepraField_eq_zero_iff`, `printedDiseaseFreePoint_not_equilibrium`.
-/

public section

namespace Papers.arxiv_2208_01980

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### Vector-field regularity (`hasFDerivAt`, `ContDiff`, `LocallyLipschitzOn`) -/

/-- Exact Fréchet derivative of `lepraField` at `x : EuclideanSpace ℝ (Fin 3)`, matching
`lepraJacobian`. -/
theorem hasFDerivAt_lepraField (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (lepraField ω β γ μ₁ δ α μ₂ d)
      (Matrix.toEuclideanLin (lepraJacobian β γ μ₁ δ α μ₂ d x)).toContinuousLinearMap x := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) p1 x := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) p2 x := p2.hasFDerivAt
  have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ β * z 0 * z 2)
      ((β * x 0) • p2 + x 2 • (β • p0)) x := (hp0.const_mul β).mul hp2
  have h0 := (((hasFDerivAt_const ω x).sub hmul).sub (hp0.const_mul γ)).sub (hp0.const_mul μ₁)
  have h1 := (hmul.sub (hp1.const_mul δ)).sub (hp1.const_mul μ₁)
  have h2 := ((hp1.const_mul α).sub (hp2.const_mul (cytokineRemovalSum d))).sub (hp2.const_mul μ₂)
  have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦
      ![ω - β * z 0 * z 2 - γ * z 0 - μ₁ * z 0,
        β * z 0 * z 2 - δ * z 1 - μ₁ * z 1,
        α * z 1 - cytokineRemovalSum d * z 2 - μ₂ * z 2])
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
        | 0 => (0 - ((β * x 0) • p2 + x 2 • (β • p0))) - (γ • p0) - (μ₁ • p0)
        | 1 => ((β * x 0) • p2 + x 2 • (β • p0)) - (δ • p1) - (μ₁ • p1)
        | 2 => (α • p1) - (cytokineRemovalSum d • p2) - (μ₂ • p2)) x := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have heq : lepraField ω β γ μ₁ δ α μ₂ d = fun z ↦ e
      ![ω - β * z 0 * z 2 - γ * z 0 - μ₁ * z 0,
        β * z 0 * z 2 - δ * z 1 - μ₁ * z 1,
        α * z 1 - cytokineRemovalSum d * z 2 - μ₂ * z 2] :=
    funext fun z ↦ lepraField_def ω β γ μ₁ δ α μ₂ d z
  rw [heq]
  refine (e.hasFDerivAt.comp x hpi).congr_fderiv ?_
  ext v i
  dsimp only [e]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply,
    PiLp.toLp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    lepraJacobian_def, Matrix.of_apply]
  fin_cases i <;> simp only [Fin.isValue] <;>
    simp [p0, p1, p2, EuclideanSpace.proj, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    ring

/-- Smoothness (`C^∞`) of the polynomial vector field `lepraField`. -/
theorem contDiff_lepraField (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (lepraField ω β γ μ₁ δ α μ₂ d) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have heq : lepraField ω β γ μ₁ δ α μ₂ d = fun z ↦ e
      ![ω - β * z 0 * z 2 - γ * z 0 - μ₁ * z 0,
        β * z 0 * z 2 - δ * z 1 - μ₁ * z 1,
        α * z 1 - cytokineRemovalSum d * z 2 - μ₂ * z 2] :=
    funext fun z ↦ lepraField_def ω β γ μ₁ δ α μ₂ d z
  rw [heq]
  refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have hc (j : Fin 3) :
      ContDiff ℝ (⊤ : WithTop ℕ∞) (fun z : EuclideanSpace ℝ (Fin 3) ↦ z j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  fin_cases i
  · exact (((contDiff_const.sub ((contDiff_const.mul (hc 0)).mul (hc 2))).sub
      (contDiff_const.mul (hc 0))).sub (contDiff_const.mul (hc 0)))
  · exact ((((contDiff_const.mul (hc 0)).mul (hc 2)).sub (contDiff_const.mul (hc 1))).sub
      (contDiff_const.mul (hc 1)))
  · exact (((contDiff_const.mul (hc 1)).sub (contDiff_const.mul (hc 2))).sub
      (contDiff_const.mul (hc 2)))

/-- `lepraField` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_lepraField (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    LocallyLipschitzOn Set.univ (lepraField ω β γ μ₁ δ α μ₂ d) :=
  ((contDiff_lepraField ω β γ μ₁ δ α μ₂ d).of_le le_top).locallyLipschitz.locallyLipschitzOn

/-! ### Section 3.1 Theorem 1: Positivity (`main.tex` L213–239) -/

private theorem lepraField_inward {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hα : 0 ≤ α)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ ODE.nonnegOrthant (Fin 3))
    (i : Fin 3) (hyi : y i = 0) :
    0 ≤ lepraField ω β γ μ₁ δ α μ₂ d y i := by
  fin_cases i
  · have h0 : y 0 = 0 := hyi
    change 0 ≤ lepraField ω β γ μ₁ δ α μ₂ d y 0
    rw [lepraField_apply_zero, h0]; linarith [hω]
  · have h1 : y 1 = 0 := hyi
    change 0 ≤ lepraField ω β γ μ₁ δ α μ₂ d y 1
    rw [lepraField_apply_one, h1]; nlinarith [mul_nonneg hβ (hy 0), hy 2]
  · have h2 : y 2 = 0 := hyi
    change 0 ≤ lepraField ω β γ μ₁ δ α μ₂ d y 2
    rw [lepraField_apply_two, h2]; nlinarith [mul_nonneg hα (hy 1)]

/-- Forward invariance of the nonnegative orthant for any local forward solution of `lepraField`
when `ω, β, α ≥ 0`. -/
theorem nonnegOrthant_invariant_on_Icc {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {x₀ : EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hα : 0 ≤ α) (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hx : ODE.IsLocalForwardODESol (lepraField ω β γ μ₁ δ α μ₂ d) Ω x₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 3) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hx.continuousOn).isBounded.exists_norm_le
  let u : ℝ := max M 0
  have hu : 0 ≤ u := le_max_right M 0
  have hlu : -u ≤ u := by linarith
  let vClamp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ lepraField ω β γ μ₁ δ α μ₂ d (ODE.clampCube hlu y)
  have hbox_comp : IsCompact (ODE.boxCube (Fin 3) (-u) u) := by
    refine isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 3) (-u) u)
      (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt 3 * u, fun y hy ↦ ?_⟩)
    rw [← sq_le_sq₀ (norm_nonneg y) (mul_nonneg (Real.sqrt_nonneg _) hu),
      EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num)]
    have hcoord (i : Fin 3) : y i ^ 2 ≤ u ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨(hy i).1, (hy i).2⟩) 2
    calc ∑ i : Fin 3, y i ^ 2 ≤ ∑ _ : Fin 3, u ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = 3 * u ^ 2 := by simp
  obtain ⟨L, hL⟩ := ((locallyLipschitzOn_lepraField ω β γ μ₁ δ α μ₂ d).mono
    (subset_univ _)).exists_lipschitzOnWith_of_compact hbox_comp
  have hx_box : ∀ t ∈ Icc 0 T, x t ∈ ODE.boxCube (Fin 3) (-u) u := fun t ht i ↦
    abs_le.mp <| (PiLp.norm_apply_le (x t) i).trans <|
      (hM (x t) ⟨t, ht, rfl⟩).trans (le_max_left M 0)
  have hx_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt x (vClamp (x t)) t := fun t ht ↦ by
    dsimp only [vClamp]; rw [ODE.clampCube_eq_self hlu (hx_box t (Ioo_subset_Icc_self ht))]
    exact hx.hasDerivAt ht
  refine ODE.mem_nonnegOrthant_of_inward (v := fun _ ↦ vClamp) (L := L) hx.continuousOn
    hx_deriv (hx.apply_zero.symm ▸ hx₀) (fun _ _ y z ↦ ?_) (fun _ _ y hy i hyi ↦ ?_)
  · have h1 := hL.norm_sub_le (ODE.clampCube_mem_boxCube hlu y) (ODE.clampCube_mem_boxCube hlu z)
    have h2 : ‖ODE.clampCube hlu y - ODE.clampCube hlu z‖ ≤ ‖y - z‖ := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
        (ODE.lipschitzWith_one_clampCube hlu).dist_le_mul y z
    exact h1.trans (mul_le_mul_of_nonneg_left h2 L.2)
  · have hclamp_nn : ODE.clampCube hlu y ∈ ODE.nonnegOrthant (Fin 3) := fun j ↦ by
      rw [ODE.clampCube_apply, Set.coe_projIcc]
      exact le_max_of_le_right (le_min hu (hy j))
    have hclamp_zero : ODE.clampCube hlu y i = 0 := by
      rw [ODE.clampCube_apply, hyi, Set.projIcc_of_mem hlu ⟨by linarith, hu⟩]
    exact lepraField_inward hω hβ hα hclamp_nn i hclamp_zero

private theorem coord_hasDerivAt {x : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hx : HasDerivAt x v t) (i : Fin 3) : HasDerivAt (fun s ↦ x s i) (v i) t := by
  change HasDerivAt (EuclideanSpace.proj i ∘ x) (EuclideanSpace.proj i v) t
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hx

private theorem coord_hasDerivWithinAt_Ici {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hx : HasDerivWithinAt x v (Ici t) t) (i : Fin 3) :
    HasDerivWithinAt (fun s ↦ x s i) (v i) (Ici t) t := by
  change HasDerivWithinAt (EuclideanSpace.proj i ∘ x) (EuclideanSpace.proj i v) (Ici t) t
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t hx

private theorem coord_continuousOn {x : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ}
    (hx : ContinuousOn x s) (i : Fin 3) : ContinuousOn (fun t ↦ x t i) s :=
  (EuclideanSpace.proj i).continuous.comp_continuousOn hx

/-- **Theorem 1 (Positivity, `main.tex` L213–239)**: every local forward solution of `lepraField`
starting in `positiveOrthant` remains in `positiveOrthant` on `[0, T]` when `ω, β, α ≥ 0`. -/
theorem positivity_on_Icc {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {x₀ : EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hα : 0 ≤ α) (hx₀ : x₀ ∈ positiveOrthant)
    (hx : ODE.IsLocalForwardODESol (lepraField ω β γ μ₁ δ α μ₂ d) Ω x₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ positiveOrthant := by
  have hx₀_coords := (mem_positiveOrthant_iff).mp hx₀
  have hnn := nonnegOrthant_invariant_on_Icc hω hβ hα (positiveOrthant_subset_nonnegOrthant hx₀) hx
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hx.continuousOn).isBounded.exists_norm_le
  have hB_le : ∀ t ∈ Icc 0 T, x t 2 ≤ max M 0 := fun t ht ↦
    ((le_abs_self _).trans (PiLp.norm_apply_le (x t) 2)).trans
      ((hM (x t) ⟨t, ht, rfl⟩).trans (le_max_left M 0))
  intro t ht
  have hsubIcc : Icc 0 t ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  have hsubIoo : Ioo 0 t ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_le ht.2⟩
  have pos_of_rate (i : Fin 3) (q : ℝ)
      (hineq : ∀ s ∈ Ioo 0 t, 0 ≤ lepraField ω β γ μ₁ δ α μ₂ d (x s) i + q * x s i) :
      0 < x t i := by
    have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1
      ((coord_continuousOn hx.continuousOn i).mono hsubIcc)
      (continuousOn_const : ContinuousOn (fun _ ↦ q) (Ioo 0 t)) intervalIntegrable_const
      (fun s hs ↦ coord_hasDerivAt (hx.hasDerivAt (hsubIoo hs)) i) hineq
    have hx0i : 0 < x 0 i := by rw [hx.apply_zero]; exact hx₀_coords i
    exact lt_of_lt_of_le (mul_pos hx0i (Real.exp_pos _)) hcomp
  rw [mem_positiveOrthant_iff_coords]
  refine ⟨pos_of_rate 0 (β * max M 0 + γ + μ₁) fun s hs ↦ ?_,
    pos_of_rate 1 (δ + μ₁) fun s hs ↦ ?_,
    pos_of_rate 2 (cytokineRemovalSum d + μ₂) fun s hs ↦ ?_⟩
  · have hsIcc := hsubIcc (Ioo_subset_Icc_self hs)
    simp only [lepraField_apply_zero]
    nlinarith [mul_nonneg hβ (hnn s hsIcc 0), hB_le s hsIcc]
  · have hsIcc := hsubIcc (Ioo_subset_Icc_self hs)
    simp only [lepraField_apply_one]
    nlinarith [mul_nonneg (mul_nonneg hβ (hnn s hsIcc 0)) (hnn s hsIcc 2)]
  · have hsIcc := hsubIcc (Ioo_subset_Icc_self hs)
    simp only [lepraField_apply_two]
    nlinarith [mul_nonneg hα (hnn s hsIcc 1)]

/-- Sign discrepancy in `main.tex` L224: $-\beta S B - (\gamma + \mu_1) S$ is strictly smaller
than the printed $-(\beta B - \gamma - \mu_1) S$ whenever $\gamma + \mu_1 > 0$ and $S > 0$. -/
theorem susceptible_drop_lt_printed {β γ μ₁ S B : ℝ} (hγμ₁ : 0 < γ + μ₁) (hS : 0 < S) :
    -β * S * B - γ * S - μ₁ * S < -(β * B - γ - μ₁) * S := by
  have hdiff : -(β * B - γ - μ₁) * S - (-β * S * B - γ * S - μ₁ * S) = 2 * ((γ + μ₁) * S) := by
    ring
  linarith [mul_pos hγμ₁ hS]

/-- Counterexample to `main.tex` L224:
$\omega - \beta S B - \gamma S - \mu_1 S \ge -(\beta B - \gamma - \mu_1) S$ fails whenever
$\omega < 2 (\gamma + \mu_1) S$. -/
theorem lepraField_zero_lt_printed_ineq {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (h : ω < 2 * (γ + μ₁) * x 0) :
    lepraField ω β γ μ₁ δ α μ₂ d x 0 < -(β * x 2 - γ - μ₁) * x 0 := by
  rw [lepraField_apply_zero]
  have hdiff : -(β * x 2 - γ - μ₁) * x 0 - (ω - β * x 0 * x 2 - γ * x 0 - μ₁ * x 0) =
      2 * (γ + μ₁) * x 0 - ω := by
    ring
  linarith

/-- Clinical Table 1 counterexample witnessing failure of the printed `main.tex` L224 inequality
at $x = (1, 1, 1) \in \mathbb{R}_+^3$. -/
theorem clinical_printed_positivity_ineq_false :
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    x ∈ positiveOrthant ∧
      lepraField 0.022 3.44 0.1795 0.0018 0.2681 0.063 0.57 (fun _ ↦ 0.0003 / 7) x 0 <
        -(3.44 * x 2 - 0.1795 - 0.0018) * x 0 := by
  dsimp only
  refine ⟨mem_positiveOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
    lepraField_zero_lt_printed_ineq ?_⟩
  norm_num

/-! ### Section 3.1 Theorem 2: Boundedness & Invariant Compact Box (`main.tex` L240–273) -/

private theorem affine_exp_bound_Icc {V V' : ℝ → ℝ} {T μ c : ℝ}
    (hμ : 0 < μ) (hV : ContinuousOn V (Icc 0 T))
    (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ s ∈ Ico 0 T, V' s ≤ -μ * V s + c) {t : ℝ} (ht : t ∈ Icc 0 T) :
    V t ≤ V 0 * Real.exp (-μ * t) + (c / μ) * (1 - Real.exp (-μ * t)) := by
  have hW : ContinuousOn (fun s ↦ V s - c / μ) (Icc 0 T) := hV.sub continuousOn_const
  have hWd : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun s ↦ V s - c / μ) (V' s) (Ici s) s :=
    fun s hs ↦ (hVd s hs).sub_const (c / μ)
  have hWle : ∀ s ∈ Ico 0 T, V' s ≤ -μ * (V s - c / μ) := fun s hs ↦ by
    have hc : -μ * (V s - c / μ) = -μ * V s + c := by field_simp [hμ.ne']; ring
    linarith [hle s hs]
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hW hWd hWle ht
  rw [sub_zero, ← neg_mul] at hbound; linarith

private theorem convex_exp_le_max {a b r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    a * r + b * (1 - r) ≤ max a b := by
  nlinarith [le_max_left a b, le_max_right a b]

/-- Exponential bound on total host cells $S(t) + I(t)$ on $[0, T]$ (`main.tex` L247–252). -/
theorem sum_susceptible_infected_bound_on_Icc {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {x₀ : EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hα : 0 ≤ α) (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hx : ODE.IsLocalForwardODESol (lepraField ω β γ μ₁ δ α μ₂ d) Ω x₀ T x) :
    let k := min (γ + μ₁) (δ + μ₁)
    ∀ t ∈ Icc 0 T,
      x t 0 + x t 1 ≤ (x₀ 0 + x₀ 1) * Real.exp (-k * t) + (ω / k) * (1 - Real.exp (-k * t)) := by
  intro k t ht
  have hk : 0 < k := lt_min hγμ₁ hδμ₁
  have hnn := nonnegOrthant_invariant_on_Icc hω hβ hα hx₀ hx
  have hV : ContinuousOn (fun s ↦ x s 0 + x s 1) (Icc 0 T) :=
    (coord_continuousOn hx.continuousOn 0).add (coord_continuousOn hx.continuousOn 1)
  have hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun r ↦ x r 0 + x r 1)
      (lepraField ω β γ μ₁ δ α μ₂ d (x s) 0 + lepraField ω β γ μ₁ δ α μ₂ d (x s) 1) (Ici s) s :=
    fun s hs ↦ (coord_hasDerivWithinAt_Ici (hx.hasDerivWithinAt_Ici hs) 0).add
      (coord_hasDerivWithinAt_Ici (hx.hasDerivWithinAt_Ici hs) 1)
  have hle : ∀ s ∈ Ico 0 T,
      lepraField ω β γ μ₁ δ α μ₂ d (x s) 0 + lepraField ω β γ μ₁ δ α μ₂ d (x s) 1 ≤
        -k * (x s 0 + x s 1) + ω := fun s hs ↦ by
    have hsIcc := Ico_subset_Icc_self hs
    simp only [lepraField_apply_zero, lepraField_apply_one]
    nlinarith [min_le_left (γ + μ₁) (δ + μ₁), min_le_right (γ + μ₁) (δ + μ₁),
      hnn s hsIcc 0, hnn s hsIcc 1]
  simpa only [hx.apply_zero] using affine_exp_bound_Icc hk hV hVd hle ht

/-- Uniform finite-time bound on bacterial load $B(t)$ on $[0, T]$ (`main.tex` L260–270). -/
theorem bacterial_load_bound_on_Icc {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {x₀ : EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hx : ODE.IsLocalForwardODESol (lepraField ω β γ μ₁ δ α μ₂ d) Ω x₀ T x) :
    let k := min (γ + μ₁) (δ + μ₁)
    let M_SI := max (x₀ 0 + x₀ 1) (ω / k)
    ∀ t ∈ Icc 0 T,
      x t 2 ≤ x₀ 2 * Real.exp (-(cytokineRemovalSum d + μ₂) * t) +
        (α * M_SI / (cytokineRemovalSum d + μ₂)) *
          (1 - Real.exp (-(cytokineRemovalSum d + μ₂) * t)) := by
  intro k M_SI t ht
  have hk : 0 < k := lt_min hγμ₁ hδμ₁
  have hnn := nonnegOrthant_invariant_on_Icc hω hβ hα hx₀ hx
  have hSI := sum_susceptible_infected_bound_on_Icc hω hβ hα hγμ₁ hδμ₁ hx₀ hx
  have hI_le : ∀ s ∈ Icc 0 T, x s 1 ≤ M_SI := fun s hs ↦ by
    have hexp := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) hs.1)
    have hsum := (hSI s hs).trans (convex_exp_le_max (Real.exp_pos _).le hexp)
    linarith [hnn s hs 0]
  have hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun r ↦ x r 2)
      (lepraField ω β γ μ₁ δ α μ₂ d (x s) 2) (Ici s) s :=
    fun s hs ↦ coord_hasDerivWithinAt_Ici (hx.hasDerivWithinAt_Ici hs) 2
  have hle : ∀ s ∈ Ico 0 T,
      lepraField ω β γ μ₁ δ α μ₂ d (x s) 2 ≤ -(cytokineRemovalSum d + μ₂) * x s 2 + α * M_SI :=
    fun s hs ↦ by simp only [lepraField_apply_two]; nlinarith [hI_le s (Ico_subset_Icc_self hs)]
  simpa only [hx.apply_zero] using
    affine_exp_bound_Icc hyμ₂ (coord_continuousOn hx.continuousOn 2) hVd hle ht

/-- Positively invariant compact trapping box $[0, M_{SI}] \times [0, M_{SI}] \times [0, M_B]$
for `(1)–(3)` anchored at `x₀` (`main.tex` L247–272). -/
noncomputable def invariantCompactBox (ω γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  let k := min (γ + μ₁) (δ + μ₁)
  let M_SI := max (x₀ 0 + x₀ 1) (ω / k)
  let M_B := max (x₀ 2) (α * M_SI / (cytokineRemovalSum d + μ₂))
  {x | x 0 ∈ Icc 0 M_SI ∧ x 1 ∈ Icc 0 M_SI ∧ x 2 ∈ Icc 0 M_B}

/-- Defining equality for `invariantCompactBox`. -/
theorem invariantCompactBox_def (ω γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    invariantCompactBox ω γ μ₁ δ α μ₂ d x₀ =
      let k := min (γ + μ₁) (δ + μ₁)
      let M_SI := max (x₀ 0 + x₀ 1) (ω / k)
      let M_B := max (x₀ 2) (α * M_SI / (cytokineRemovalSum d + μ₂))
      {x : EuclideanSpace ℝ (Fin 3) | x 0 ∈ Icc 0 M_SI ∧ x 1 ∈ Icc 0 M_SI ∧ x 2 ∈ Icc 0 M_B} := by
  rfl

/-- Coordinatewise membership characterization for `invariantCompactBox`. -/
theorem mem_invariantCompactBox_iff {ω γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ invariantCompactBox ω γ μ₁ δ α μ₂ d x₀ ↔
      let k := min (γ + μ₁) (δ + μ₁)
      let M_SI := max (x₀ 0 + x₀ 1) (ω / k)
      let M_B := max (x₀ 2) (α * M_SI / (cytokineRemovalSum d + μ₂))
      x 0 ∈ Icc 0 M_SI ∧ x 1 ∈ Icc 0 M_SI ∧ x 2 ∈ Icc 0 M_B := by rfl

/-- Compactness of `invariantCompactBox` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_invariantCompactBox (ω γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    IsCompact (invariantCompactBox ω γ μ₁ δ α μ₂ d x₀) := by
  let k := min (γ + μ₁) (δ + μ₁)
  let M_SI := max (x₀ 0 + x₀ 1) (ω / k)
  let M_B := max (x₀ 2) (α * M_SI / (cytokineRemovalSum d + μ₂))
  have hcl : IsClosed (invariantCompactBox ω γ μ₁ δ α μ₂ d x₀) := by
    have heq : invariantCompactBox ω γ μ₁ δ α μ₂ d x₀ =
        ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ⁻¹' Icc 0 M_SI) ∩
        ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) ⁻¹' Icc 0 M_SI) ∩
        ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) ⁻¹' Icc 0 M_B) := by
      ext x; simp only [mem_invariantCompactBox_iff, mem_inter_iff, mem_preimage, and_assoc]; rfl
    rw [heq]
    exact ((isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj 2).continuous)
  refine isCompact_of_isClosed_isBounded hcl (isBounded_iff_forall_norm_le.mpr
    ⟨Real.sqrt (M_SI ^ 2 + M_SI ^ 2 + M_B ^ 2), fun x hx ↦ ?_⟩)
  rw [mem_invariantCompactBox_iff] at hx
  have h0 : x 0 ^ 2 ≤ M_SI ^ 2 := pow_le_pow_left₀ hx.1.1 hx.1.2 2
  have h1 : x 1 ^ 2 ≤ M_SI ^ 2 := pow_le_pow_left₀ hx.2.1.1 hx.2.1.2 2
  have h2 : x 2 ^ 2 ≤ M_B ^ 2 := pow_le_pow_left₀ hx.2.2.1 hx.2.2.2 2
  rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Any initial state `x₀ ∈ ODE.nonnegOrthant (Fin 3)` lies in `invariantCompactBox`. -/
theorem mem_invariantCompactBox_self {ω γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) :
    x₀ ∈ invariantCompactBox ω γ μ₁ δ α μ₂ d x₀ := by
  rw [mem_invariantCompactBox_iff]
  exact ⟨⟨hx₀ 0, le_trans (by linarith [hx₀ 1]) (le_max_left _ _)⟩,
    ⟨hx₀ 1, le_trans (by linarith [hx₀ 0]) (le_max_left _ _)⟩, ⟨hx₀ 2, le_max_left _ _⟩⟩

/-- **Theorem 2 (Compact trapping, `main.tex` L240–273)**: any local forward solution starting in
`ODE.nonnegOrthant (Fin 3)` remains inside `invariantCompactBox` on `[0, T]`. -/
theorem invariantCompactBox_trap_on_Icc {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {x₀ : EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hx : ODE.IsLocalForwardODESol (lepraField ω β γ μ₁ δ α μ₂ d) Ω x₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ invariantCompactBox ω γ μ₁ δ α μ₂ d x₀ := fun t ht ↦ by
  have hk : 0 < min (γ + μ₁) (δ + μ₁) := lt_min hγμ₁ hδμ₁
  have hnn := nonnegOrthant_invariant_on_Icc hω hβ hα hx₀ hx t ht
  have hSI := sum_susceptible_infected_bound_on_Icc hω hβ hα hγμ₁ hδμ₁ hx₀ hx t ht
  have hB := bacterial_load_bound_on_Icc hω hβ hα hγμ₁ hδμ₁ hyμ₂ hx₀ hx t ht
  have hexp1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) ht.1)
  have hexp2 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hyμ₂.le) ht.1)
  have hsum_le := hSI.trans (convex_exp_le_max (Real.exp_pos _).le hexp1)
  have hB_le := hB.trans (convex_exp_le_max (Real.exp_pos _).le hexp2)
  rw [mem_invariantCompactBox_iff]
  exact ⟨⟨hnn 0, by linarith [hnn 1]⟩, ⟨hnn 1, by linarith [hnn 0]⟩, ⟨hnn 2, hB_le⟩⟩

/-- **Theorem 2 (Boundedness, `main.tex` L240–242)**: explicit uniform upper bounds
$S_{\max}, I_{\max}, B_{\max}$ on $[0, T]$. -/
theorem boundedness_on_Icc {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {x₀ : EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hx : ODE.IsLocalForwardODESol (lepraField ω β γ μ₁ δ α μ₂ d) Ω x₀ T x) :
    ∃ S_max I_max B_max : ℝ, ∀ t ∈ Icc 0 T,
      x t 0 ≤ S_max ∧ x t 1 ≤ I_max ∧ x t 2 ≤ B_max := by
  let k := min (γ + μ₁) (δ + μ₁)
  let M_SI := max (x₀ 0 + x₀ 1) (ω / k)
  let M_B := max (x₀ 2) (α * M_SI / (cytokineRemovalSum d + μ₂))
  refine ⟨M_SI, M_SI, M_B, fun t ht ↦ ?_⟩
  have hbox := (mem_invariantCompactBox_iff).mp
    (invariantCompactBox_trap_on_Icc hω hβ hα hγμ₁ hδμ₁ hyμ₂ hx₀ hx t ht)
  exact ⟨hbox.1.2, hbox.2.1.2, hbox.2.2.2⟩

/-! ### Section 3.2 Theorem 3: Global Existence, Uniqueness & `limsup` (`main.tex` L275–294) -/

/-- Global forward uniqueness on `[0, ∞)` for solutions of `lepraField`. -/
theorem eqOn_Ici_of_lepraField {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {x y : ℝ → EuclideanSpace ℝ (Fin 3)} (hΩ : Ω ⊆ Set.univ := Set.subset_univ Ω)
    (hx : ODE.IsGlobalForwardODESol (lepraField ω β γ μ₁ δ α μ₂ d) Ω x₀ x)
    (hy : ODE.IsGlobalForwardODESol (lepraField ω β γ μ₁ δ α μ₂ d) Ω x₀ y) :
    EqOn x y (Ici 0) :=
  ODE.eqOn_Ici_of_locallyLipschitzOn ((locallyLipschitzOn_lepraField ω β γ μ₁ δ α μ₂ d).mono hΩ)
    hx hy

/-- **Theorem 3 (Global existence & uniqueness in $\mathbb{R}_+^3$, `main.tex` L275–294)**:
every `x₀ ∈ positiveOrthant` admits a unique global forward solution on `[0, ∞)` remaining in
`positiveOrthant` and trapped in `invariantCompactBox`. -/
theorem existsUnique_global_lepraSol {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hx₀ : x₀ ∈ positiveOrthant) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsGlobalForwardODESol (lepraField ω β γ μ₁ δ α μ₂ d) positiveOrthant x₀ x ∧
      (∀ t ∈ Ici 0, x t ∈ invariantCompactBox ω γ μ₁ δ α μ₂ d x₀) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsGlobalForwardODESol (lepraField ω β γ μ₁ δ α μ₂ d) Set.univ x₀ y →
        EqOn y x (Ici 0) := by
  have hx₀_nn : x₀ ∈ ODE.nonnegOrthant (Fin 3) := positiveOrthant_subset_nonnegOrthant hx₀
  obtain ⟨x, hx_sol, hx_box, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitzOn_lepraField ω β γ μ₁ δ α μ₂ d)
    (isCompact_invariantCompactBox ω γ μ₁ δ α μ₂ d x₀) (subset_univ _)
    (mem_invariantCompactBox_self hx₀_nn)
    (fun T _ y hy t ht ↦
      invariantCompactBox_trap_on_Icc hω hβ hα hγμ₁ hδμ₁ hyμ₂ hx₀_nn hy t ht)
  have hx_pos : ∀ t ∈ Ici 0, x t ∈ positiveOrthant := fun t ht ↦
    positivity_on_Icc hω hβ hα hx₀ (hx_sol.restrict_Icc ht) t ⟨ht, le_rfl⟩
  exact ⟨x, ⟨hx_sol.apply_zero, hx_pos, hx_sol.2.2⟩, hx_box, huniq⟩

private theorem tendsto_affine_exp_atTop {a b c t₀ : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ a * Real.exp (-c * (t - t₀)) + b * (1 - Real.exp (-c * (t - t₀))))
      atTop (𝓝 b) := by
  have hsub : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
  have hlim : Tendsto (fun t : ℝ ↦ -c * (t - t₀)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) hsub
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-c * (t - t₀))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlim
  have h1 : Tendsto (fun t : ℝ ↦ a * Real.exp (-c * (t - t₀))) atTop (𝓝 (a * 0)) :=
    tendsto_const_nhds.mul hexp
  have h2 : Tendsto (fun t : ℝ ↦ b * (1 - Real.exp (-c * (t - t₀)))) atTop (𝓝 (b * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp)
  simpa using h1.add h2

/-- Global boundedness of any global forward solution starting in `ODE.nonnegOrthant (Fin 3)`. -/
theorem boundedness_global {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hx : ODE.IsGlobalForwardODESol (lepraField ω β γ μ₁ δ α μ₂ d) Ω x₀ x) :
    ∀ t ∈ Ici 0, x t ∈ invariantCompactBox ω γ μ₁ δ α μ₂ d x₀ := fun t ht ↦
  invariantCompactBox_trap_on_Icc hω hβ hα hγμ₁ hδμ₁ hyμ₂ hx₀ (hx.restrict_Icc ht) t
    ⟨ht, le_rfl⟩

/-- Asymptotic bound $\limsup_{t \to \infty} (S(t) + I(t)) \le \omega / k$ (`main.tex` L254). -/
theorem limsup_susceptible_add_infected_le {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hx : ODE.IsGlobalForwardODESol (lepraField ω β γ μ₁ δ α μ₂ d) Ω x₀ x) :
    Filter.limsup (fun t ↦ x t 0 + x t 1) atTop ≤ ω / min (γ + μ₁) (δ + μ₁) := by
  set k := min (γ + μ₁) (δ + μ₁)
  have hk : 0 < k := lt_min hγμ₁ hδμ₁
  have hbox_all (t : ℝ) (ht : 0 ≤ t) :=
    (mem_invariantCompactBox_iff).mp (boundedness_global hω hβ hα hγμ₁ hδμ₁ hyμ₂ hx₀ hx t ht)
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ x t 0 + x t 1) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop <|
      eventually_atTop.mpr ⟨0, fun t ht ↦ add_nonneg (hbox_all t ht).1.1 (hbox_all t ht).2.1.1⟩
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ x t 0 + x t 1) :=
    ⟨_, eventually_atTop.mpr ⟨0, fun t ht ↦ add_le_add (hbox_all t ht).1.2 (hbox_all t ht).2.1.2⟩⟩
  rw [Filter.limsup_le_iff' hcob hbdd]
  intro y hy
  have hlim : Tendsto (fun t : ℝ ↦
      (x₀ 0 + x₀ 1) * Real.exp (-k * (t - 0)) + (ω / k) * (1 - Real.exp (-k * (t - 0))))
      atTop (𝓝 (ω / k)) := tendsto_affine_exp_atTop hk
  filter_upwards [eventually_ge_atTop (0 : ℝ), hlim.eventually (Iic_mem_nhds hy)] with t ht hgt
  have hbound := sum_susceptible_infected_bound_on_Icc hω hβ hα hγμ₁ hδμ₁ hx₀
    (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩
  simp only [sub_zero] at hgt
  exact hbound.trans hgt

/-- Asymptotic bound $\limsup_{t \to \infty} B(t) \le \frac{\alpha \omega}{k (y + \mu_2)}$
(`main.tex` L269). -/
theorem limsup_bacterial_le {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hx : ODE.IsGlobalForwardODESol (lepraField ω β γ μ₁ δ α μ₂ d) Ω x₀ x) :
    Filter.limsup (fun t ↦ x t 2) atTop ≤
      α * ω / (min (γ + μ₁) (δ + μ₁) * (cytokineRemovalSum d + μ₂)) := by
  set k := min (γ + μ₁) (δ + μ₁)
  set y := cytokineRemovalSum d
  have hk : 0 < k := lt_min hγμ₁ hδμ₁
  have hbox_all (t : ℝ) (ht : 0 ≤ t) :=
    (mem_invariantCompactBox_iff).mp (boundedness_global hω hβ hα hγμ₁ hδμ₁ hyμ₂ hx₀ hx t ht)
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ x t 2) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop <|
      eventually_atTop.mpr ⟨0, fun t ht ↦ (hbox_all t ht).2.2.1⟩
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ x t 2) :=
    ⟨_, eventually_atTop.mpr ⟨0, fun t ht ↦ (hbox_all t ht).2.2.2⟩⟩
  rw [Filter.limsup_le_iff' hcob hbdd]
  intro r hr
  rcases hα.eq_or_lt with rfl | hα_pos
  · have hr_pos : 0 < r := by simpa using hr
    have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u ↦ x u 2)
        (lepraField ω β γ μ₁ δ 0 μ₂ d (x s) 2) (Ici s) s :=
      fun s hs ↦ coord_hasDerivWithinAt_Ici (hx.hasDerivWithinAt_Ici hs) 2
    have hle : ∀ s ∈ Ici (0 : ℝ),
        lepraField ω β γ μ₁ δ 0 μ₂ d (x s) 2 ≤ -(y + μ₂) * x s 2 + 0 := fun s _ ↦ by
      rw [lepraField_apply_two]; dsimp only [y]; ring_nf; exact le_rfl
    have hlim : Tendsto (fun t : ℝ ↦ x 0 2 * Real.exp (-(y + μ₂) * (t - 0)) +
        0 * (1 - Real.exp (-(y + μ₂) * (t - 0)))) atTop (𝓝 0) :=
      tendsto_affine_exp_atTop hyμ₂
    filter_upwards [eventually_ge_atTop (0 : ℝ), hlim.eventually (Iic_mem_nhds hr_pos)]
      with t ht hgt
    have hB := ODE.le_affine_exp_of_hasDerivWithinAt_le hyμ₂
      (coord_continuousOn hx.continuousOn 2) hVd hle ht
    rw [zero_div, zero_mul, add_zero, sub_zero] at hB
    rw [zero_mul, add_zero, sub_zero] at hgt
    exact hB.trans hgt
  · have h_lt : ω / k < r * (y + μ₂) / α := by
      have h1 : α * (ω / k) < r * (y + μ₂) := by
        rw [← div_lt_iff₀ hyμ₂, ← mul_div_assoc, div_div]; exact hr
      exact (lt_div_iff₀ hα_pos).mpr (by linarith)
    let M : ℝ := (ω / k + r * (y + μ₂) / α) / 2
    have hωM : ω / k < M := by dsimp [M]; linarith
    have hMr : α * M / (y + μ₂) < r := by
      rw [div_lt_iff₀ hyμ₂]
      have hM_lt : M < r * (y + μ₂) / α := by dsimp [M]; linarith
      calc α * M < α * (r * (y + μ₂) / α) := mul_lt_mul_of_pos_left hM_lt hα_pos
        _ = r * (y + μ₂) := by field_simp [hα_pos.ne']
    have hlim_SI : Tendsto (fun t : ℝ ↦
        (x₀ 0 + x₀ 1) * Real.exp (-k * (t - 0)) + (ω / k) * (1 - Real.exp (-k * (t - 0))))
        atTop (𝓝 (ω / k)) := tendsto_affine_exp_atTop hk
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      ((eventually_ge_atTop (0 : ℝ)).and (hlim_SI.eventually (Iic_mem_nhds hωM)))
    have hT₀0 : 0 ≤ T₀ := (hT₀ T₀ le_rfl).1
    have hI_bound : ∀ s ∈ Ici T₀, x s 1 ≤ M := fun s hs ↦ by
      have hs0 : 0 ≤ s := hT₀0.trans hs
      have hSI := sum_susceptible_infected_bound_on_Icc hω hβ hα hγμ₁ hδμ₁ hx₀
        (hx.restrict_Icc hs0) s ⟨hs0, le_rfl⟩
      have hs_exp := (hT₀ s hs).2
      simp only [sub_zero] at hs_exp
      linarith [(hbox_all s hs0).1.1]
    have hVd : ∀ s ∈ Ici T₀, HasDerivWithinAt (fun u ↦ x u 2)
        (lepraField ω β γ μ₁ δ α μ₂ d (x s) 2) (Ici s) s :=
      fun s hs ↦ coord_hasDerivWithinAt_Ici (hx.hasDerivWithinAt_Ici (hT₀0.trans hs)) 2
    have hle : ∀ s ∈ Ici T₀,
        lepraField ω β γ μ₁ δ α μ₂ d (x s) 2 ≤ -(y + μ₂) * x s 2 + α * M := fun s hs ↦ by
      simp only [lepraField_apply_two, y]; nlinarith [hI_bound s hs]
    have hlim_B : Tendsto (fun t : ℝ ↦ x T₀ 2 * Real.exp (-(y + μ₂) * (t - T₀)) +
        (α * M / (y + μ₂)) * (1 - Real.exp (-(y + μ₂) * (t - T₀))))
        atTop (𝓝 (α * M / (y + μ₂))) := tendsto_affine_exp_atTop hyμ₂
    filter_upwards [eventually_ge_atTop T₀, hlim_B.eventually (Iic_mem_nhds hMr)] with t ht hgt
    have hB := ODE.le_affine_exp_of_hasDerivWithinAt_le hyμ₂
      ((coord_continuousOn hx.continuousOn 2).mono (Ici_subset_Ici.mpr hT₀0)) hVd hle ht
    exact hB.trans hgt

/-! ### Section 3.3: Next-Generation Matrix and Equilibria (`main.tex` L296–306) -/

/-- Explicit entry formula for the next-generation matrix $K = F V^{-1}$ (`main.tex` L298–299). -/
theorem nextGenMatrix_eq {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hδμ₁ : δ + μ₁ ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) :
    nextGenMatrix ω β γ μ₁ δ α μ₂ d =
      Matrix.of ![![basicReproductionNumber ω β γ μ₁ δ α μ₂ d,
          β * ω / ((γ + μ₁) * (cytokineRemovalSum d + μ₂))],
        ![0, 0]] := by
  let V := nextGenV μ₁ δ α μ₂ d
  let Vinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(δ + μ₁)⁻¹, 0],
      ![α / ((δ + μ₁) * (cytokineRemovalSum d + μ₂)), (cytokineRemovalSum d + μ₂)⁻¹]]
  have hdet : IsUnit V.det := by
    dsimp only [V]
    rw [isUnit_iff_ne_zero, nextGenV_def, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, sub_zero]
    exact mul_ne_zero hδμ₁ hyμ₂
  have hmul : V * Vinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      simp [V, Vinv, nextGenV_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp; ring
  have hinv : V⁻¹ = Vinv :=
    ((Matrix.nonsing_inv_mul_cancel_left V Vinv hdet).symm.trans
      ((congrArg (V⁻¹ * ·) hmul).trans (Matrix.mul_one _))).symm
  rw [nextGenMatrix_def, show (nextGenV μ₁ δ α μ₂ d)⁻¹ = Vinv from hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Vinv, nextGenF_def, basicReproductionNumber_def, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.isValue, Fin.mk_one, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, add_zero, zero_add]
  · by_cases hγμ₁ : γ + μ₁ = 0 <;> [simp [hγμ₁]; field_simp]
  · by_cases hγμ₁ : γ + μ₁ = 0 <;> [simp [hγμ₁]; field_simp]

/-- Characteristic polynomial $\det(X I - K) = X (X - \mathcal{R}_0)$ of `nextGenMatrix`. -/
theorem nextGenMatrix_charpoly {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hδμ₁ : δ + μ₁ ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) :
    (nextGenMatrix ω β γ μ₁ δ α μ₂ d).charpoly =
      Polynomial.X *
        (Polynomial.X - Polynomial.C (basicReproductionNumber ω β γ μ₁ δ α μ₂ d)) := by
  rw [nextGenMatrix_eq hδμ₁ hyμ₂, Matrix.charpoly_fin_two, Matrix.trace_fin_two,
    Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, mul_zero,
    sub_zero, map_zero]
  ring

/-- Real spectrum of `nextGenMatrix` consists precisely of $0$ and $\mathcal{R}_0$. -/
theorem spectrum_nextGenMatrix {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hδμ₁ : δ + μ₁ ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) (r : ℝ) :
    r ∈ spectrum ℝ (nextGenMatrix ω β γ μ₁ δ α μ₂ d) ↔
      r = 0 ∨ r = basicReproductionNumber ω β γ μ₁ δ α μ₂ d := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, nextGenMatrix_charpoly hδμ₁ hyμ₂,
    Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero]

/-- Complex spectrum of `nextGenMatrix` consists precisely of $0$ and $\mathcal{R}_0$. -/
theorem spectrum_complex_nextGenMatrix {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hδμ₁ : δ + μ₁ ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) (z : ℂ) :
    z ∈ spectrum ℂ ((nextGenMatrix ω β γ μ₁ δ α μ₂ d).map (algebraMap ℝ ℂ)) ↔
      z = 0 ∨ z = (basicReproductionNumber ω β γ μ₁ δ α μ₂ d : ℂ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map,
    nextGenMatrix_charpoly hδμ₁ hyμ₂, Polynomial.IsRoot.def, Polynomial.map_mul,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
  rfl

/-- Complex spectral radius of `nextGenMatrix` equals $\mathcal{R}_0$
when $\mathcal{R}_0 \ge 0$ (`main.tex` L298–299). -/
theorem spectralRadius_complex_nextGenMatrix_eq {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hδμ₁ : δ + μ₁ ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0)
    (hR : 0 ≤ basicReproductionNumber ω β γ μ₁ δ α μ₂ d) :
    spectralRadius ℂ ((nextGenMatrix ω β γ μ₁ δ α μ₂ d).map (algebraMap ℝ ℂ)) =
      ENNReal.ofReal (basicReproductionNumber ω β γ μ₁ δ α μ₂ d) := by
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
  · rcases (spectrum_complex_nextGenMatrix hδμ₁ hyμ₂ z).mp hz with rfl | rfl
    · simp
    · rw [Complex.nnNorm_real, Real.nnNorm_of_nonneg hR, ENNReal.ofReal_eq_coe_nnreal hR]
  · have hmem : (basicReproductionNumber ω β γ μ₁ δ α μ₂ d : ℂ) ∈
        spectrum ℂ ((nextGenMatrix ω β γ μ₁ δ α μ₂ d).map (algebraMap ℝ ℂ)) :=
      (spectrum_complex_nextGenMatrix hδμ₁ hyμ₂ _).mpr (Or.inr rfl)
    refine le_trans ?_ (le_iSup₂ (basicReproductionNumber ω β γ μ₁ δ α μ₂ d : ℂ) hmem)
    rw [Complex.nnNorm_real, Real.nnNorm_of_nonneg hR, ENNReal.ofReal_eq_coe_nnreal hR]

/-- Real spectral radius of `nextGenMatrix` equals $\mathcal{R}_0$ when $\mathcal{R}_0 \ge 0$. -/
theorem spectralRadius_nextGenMatrix_eq {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hδμ₁ : δ + μ₁ ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0)
    (hR : 0 ≤ basicReproductionNumber ω β γ μ₁ δ α μ₂ d) :
    spectralRadius ℝ (nextGenMatrix ω β γ μ₁ δ α μ₂ d) =
      ENNReal.ofReal (basicReproductionNumber ω β γ μ₁ δ α μ₂ d) := by
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) ?_
  · rcases (spectrum_nextGenMatrix hδμ₁ hyμ₂ r).mp hr with rfl | rfl
    · simp
    · rw [Real.nnNorm_of_nonneg hR, ENNReal.ofReal_eq_coe_nnreal hR]
  · have hmem : basicReproductionNumber ω β γ μ₁ δ α μ₂ d ∈
        spectrum ℝ (nextGenMatrix ω β γ μ₁ δ α μ₂ d) :=
      (spectrum_nextGenMatrix hδμ₁ hyμ₂ _).mpr (Or.inr rfl)
    refine le_trans ?_ (le_iSup₂ (basicReproductionNumber ω β γ μ₁ δ α μ₂ d) hmem)
    rw [Real.nnNorm_of_nonneg hR, ENNReal.ofReal_eq_coe_nnreal hR]

/-- The disease-free equilibrium $E_0 = (\omega / (\gamma + \mu_1), 0, 0)$ is a zero of
`lepraField`. -/
theorem lepraField_diseaseFreeEquilibrium_eq_zero {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hγμ₁ : γ + μ₁ ≠ 0) :
    lepraField ω β γ μ₁ δ α μ₂ d (diseaseFreeEquilibrium ω γ μ₁) = 0 := by
  ext i
  fin_cases i <;> dsimp only <;>
    simp [lepraField_apply_zero, lepraField_apply_one, lepraField_apply_two,
      diseaseFreeEquilibrium_apply_zero, diseaseFreeEquilibrium_apply_one,
      diseaseFreeEquilibrium_apply_two]
  field_simp; ring

/-- The disease-free equilibrium $E_0$ belongs to `ODE.nonnegOrthant (Fin 3)` when
$\omega \ge 0$ and $\gamma + \mu_1 \ge 0$. -/
theorem diseaseFreeEquilibrium_mem_nonnegOrthant {ω γ μ₁ : ℝ}
    (hω : 0 ≤ ω) (hγμ₁ : 0 ≤ γ + μ₁) :
    diseaseFreeEquilibrium ω γ μ₁ ∈ ODE.nonnegOrthant (Fin 3) := by
  intro i
  fin_cases i
  · change 0 ≤ diseaseFreeEquilibrium ω γ μ₁ 0
    rw [diseaseFreeEquilibrium_apply_zero]; exact div_nonneg hω hγμ₁
  · change 0 ≤ diseaseFreeEquilibrium ω γ μ₁ 1; simp
  · change 0 ≤ diseaseFreeEquilibrium ω γ μ₁ 2; simp

/-- The endemic equilibrium $E^* = (S^*, I^*, B^*)$ (`main.tex` L302–306) is a zero of
`lepraField`. -/
theorem lepraField_endemicEquilibrium_eq_zero {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hβ : β ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0) (hα : α ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) :
    lepraField ω β γ μ₁ δ α μ₂ d (endemicEquilibrium ω β γ μ₁ δ α μ₂ d) = 0 := by
  ext i
  fin_cases i <;> dsimp only <;>
    simp [lepraField_apply_zero, lepraField_apply_one, lepraField_apply_two,
      endemicEquilibrium_apply_zero, endemicEquilibrium_apply_one,
      endemicEquilibrium_apply_two] <;>
    field_simp <;> ring

/-- Under positive parameters, the endemic equilibrium lies in $\mathbb{R}_+^3$ iff
$\mathcal{R}_0 > 1$. -/
theorem endemicEquilibrium_mem_positiveOrthant_iff {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hα : 0 < α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂) :
    endemicEquilibrium ω β γ μ₁ δ α μ₂ d ∈ positiveOrthant ↔
      1 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d := by
  rw [mem_positiveOrthant_iff_coords,
    endemicEquilibrium_zero_eq_div_reproduction hω.ne' hβ.ne' hγμ₁.ne' hδμ₁.ne' hα.ne' hyμ₂.ne',
    endemicEquilibrium_one_eq_reproduction hβ.ne' hγμ₁.ne' hδμ₁.ne' hα.ne' hyμ₂.ne',
    endemicEquilibrium_two_eq_reproduction hβ.ne' hγμ₁.ne' hδμ₁.ne' hyμ₂.ne']
  have hR_pos : 0 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d := by
    rw [basicReproductionNumber_def]; positivity
  refine ⟨fun ⟨_, h1, _⟩ ↦ ?_, fun hR ↦ ⟨by positivity, by positivity, by positivity⟩⟩
  have hnum : 0 < (γ + μ₁) * (cytokineRemovalSum d + μ₂) *
      (basicReproductionNumber ω β γ μ₁ δ α μ₂ d - 1) :=
    (div_pos_iff_of_pos_right (mul_pos hα hβ)).mp h1
  have hsub : 0 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d - 1 :=
    (mul_pos_iff_of_pos_left (mul_pos hγμ₁ hyμ₂)).mp hnum
  linarith

/-- Complete classification of equilibria of `lepraField`: any zero of `lepraField` in
$\mathbb{R}^3$ is either $E_0$ or $E^*$. -/
theorem lepraField_eq_zero_iff {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hβ : β ≠ 0) (hα : α ≠ 0)
    (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lepraField ω β γ μ₁ δ α μ₂ d x = 0 ↔
      x = diseaseFreeEquilibrium ω γ μ₁ ∨ x = endemicEquilibrium ω β γ μ₁ δ α μ₂ d := by
  refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
  · have h0 : ω - β * x 0 * x 2 - γ * x 0 - μ₁ * x 0 = 0 := by
      simpa only [lepraField_apply_zero, PiLp.zero_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hx
    have h1 : β * x 0 * x 2 - δ * x 1 - μ₁ * x 1 = 0 := by
      simpa only [lepraField_apply_one, PiLp.zero_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hx
    have h2 : α * x 1 - cytokineRemovalSum d * x 2 - μ₂ * x 2 = 0 := by
      simpa only [lepraField_apply_two, PiLp.zero_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hx
    have hx2 : x 2 = α * x 1 / (cytokineRemovalSum d + μ₂) := by
      rw [eq_div_iff hyμ₂]; linarith
    by_cases hx1 : x 1 = 0
    · left
      have hx2_zero : x 2 = 0 := by rw [hx2, hx1, mul_zero, zero_div]
      have hx0 : x 0 = ω / (γ + μ₁) := by
        rw [eq_div_iff hγμ₁]; rw [hx2_zero] at h0; linarith
      ext i; fin_cases i
      · change x 0 = diseaseFreeEquilibrium ω γ μ₁ 0; rwa [diseaseFreeEquilibrium_apply_zero]
      · change x 1 = diseaseFreeEquilibrium ω γ μ₁ 1; rwa [diseaseFreeEquilibrium_apply_one]
      · change x 2 = diseaseFreeEquilibrium ω γ μ₁ 2; rwa [diseaseFreeEquilibrium_apply_two]
    · right
      have hx0 : x 0 = (δ + μ₁) * (cytokineRemovalSum d + μ₂) / (α * β) := by
        have hmul : (β * x 0 * (α / (cytokineRemovalSum d + μ₂)) - (δ + μ₁)) * x 1 = 0 := by
          rw [hx2] at h1
          calc (β * x 0 * (α / (cytokineRemovalSum d + μ₂)) - (δ + μ₁)) * x 1
            _ = β * x 0 * (α * x 1 / (cytokineRemovalSum d + μ₂)) - δ * x 1 - μ₁ * x 1 := by ring
            _ = 0 := h1
        have hfac : β * x 0 * (α / (cytokineRemovalSum d + μ₂)) = δ + μ₁ :=
          sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hx1)
        rw [eq_div_iff (mul_ne_zero hα hβ)]
        field_simp [hyμ₂] at hfac
        linarith
      have hx1_eq : x 1 = (α * β * ω - (γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) /
          (α * β * (δ + μ₁)) := by
        have hsum : ω - (γ + μ₁) * x 0 - (δ + μ₁) * x 1 = 0 := by linarith
        rw [hx0] at hsum
        rw [eq_div_iff (mul_ne_zero (mul_ne_zero hα hβ) hδμ₁)]
        field_simp [hα, hβ] at hsum ⊢; linarith
      have hx2_eq : x 2 = (α * β * ω - (γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) /
          (β * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) := by
        rw [hx2, hx1_eq]; field_simp [hα, hβ, hδμ₁, hyμ₂]
      ext i; fin_cases i
      · change x 0 = endemicEquilibrium ω β γ μ₁ δ α μ₂ d 0
        rwa [endemicEquilibrium_apply_zero]
      · change x 1 = endemicEquilibrium ω β γ μ₁ δ α μ₂ d 1
        rwa [endemicEquilibrium_apply_one]
      · change x 2 = endemicEquilibrium ω β γ μ₁ δ α μ₂ d 2
        rwa [endemicEquilibrium_apply_two]
  · rcases h with rfl | rfl
    · exact lepraField_diseaseFreeEquilibrium_eq_zero hγμ₁
    · exact lepraField_endemicEquilibrium_eq_zero hβ hδμ₁ hα hyμ₂

/-- When $\mathcal{R}_0 \le 1$, $E_0$ is the unique nonnegative equilibrium of `(1)–(3)`. -/
theorem eq_diseaseFreeEquilibrium_of_mem_nonnegOrthant_of_reproduction_le_one
    {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hβ : 0 < β) (hα : 0 < α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hR : basicReproductionNumber ω β γ μ₁ δ α μ₂ d ≤ 1)
    (hx_nn : x ∈ ODE.nonnegOrthant (Fin 3))
    (hx : lepraField ω β γ μ₁ δ α μ₂ d x = 0) :
    x = diseaseFreeEquilibrium ω γ μ₁ := by
  rcases (lepraField_eq_zero_iff hβ.ne' hα.ne' hγμ₁.ne' hδμ₁.ne' hyμ₂.ne' x).mp hx with
    rfl | rfl
  · rfl
  · have hE1 := endemicEquilibrium_one_eq_reproduction hβ.ne' hγμ₁.ne' hδμ₁.ne' hα.ne' hyμ₂.ne'
      (ω := ω) (β := β) (γ := γ) (μ₁ := μ₁) (δ := δ) (α := α) (μ₂ := μ₂) (d := d)
    have h_nonpos : endemicEquilibrium ω β γ μ₁ δ α μ₂ d 1 ≤ 0 := by
      rw [hE1]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_pos hγμ₁ hyμ₂).le (sub_nonpos.mpr hR))
        (mul_pos hα hβ).le
    have h_zero : endemicEquilibrium ω β γ μ₁ δ α μ₂ d 1 = 0 :=
      le_antisymm h_nonpos (hx_nn 1)
    have h_prod : (γ + μ₁) * (cytokineRemovalSum d + μ₂) *
        (basicReproductionNumber ω β γ μ₁ δ α μ₂ d - 1) = 0 := by
      rw [hE1, div_eq_zero_iff] at h_zero
      exact h_zero.resolve_right (mul_pos hα hβ).ne'
    have hR1 : basicReproductionNumber ω β γ μ₁ δ α μ₂ d = 1 := by
      rcases mul_eq_zero.mp h_prod with h | h
      · exact absurd h (mul_pos hγμ₁ hyμ₂).ne'
      · exact sub_eq_zero.mp h
    have hω_eq : ω = (γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂) / (α * β) := by
      rw [basicReproductionNumber_def, div_eq_one_iff_eq (by positivity)] at hR1
      rw [eq_div_iff (mul_pos hα hβ).ne']; linarith
    ext i; fin_cases i
    · change endemicEquilibrium ω β γ μ₁ δ α μ₂ d 0 = diseaseFreeEquilibrium ω γ μ₁ 0
      rw [endemicEquilibrium_apply_zero, diseaseFreeEquilibrium_apply_zero, hω_eq]
      field_simp
    · change endemicEquilibrium ω β γ μ₁ δ α μ₂ d 1 = diseaseFreeEquilibrium ω γ μ₁ 1
      rw [h_zero, diseaseFreeEquilibrium_apply_one]
    · change endemicEquilibrium ω β γ μ₁ δ α μ₂ d 2 = diseaseFreeEquilibrium ω γ μ₁ 2
      rw [endemicEquilibrium_two_eq_reproduction hβ.ne' hγμ₁.ne' hδμ₁.ne' hyμ₂.ne', hR1,
        sub_self, mul_zero, zero_div, diseaseFreeEquilibrium_apply_two]

/-- When $\mathcal{R}_0 > 1$, $E^*$ is the unique equilibrium in $\mathbb{R}_+^3$. -/
theorem eq_endemicEquilibrium_of_mem_positiveOrthant
    {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hβ : 0 < β) (hα : 0 < α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hx_pos : x ∈ positiveOrthant)
    (hx : lepraField ω β γ μ₁ δ α μ₂ d x = 0) :
    x = endemicEquilibrium ω β γ μ₁ δ α μ₂ d := by
  rcases (lepraField_eq_zero_iff hβ.ne' hα.ne' hγμ₁.ne' hδμ₁.ne' hyμ₂.ne' x).mp hx with
    rfl | rfl
  · exact absurd ((mem_positiveOrthant_iff).mp hx_pos 1) (by simp)
  · rfl

/-- Exact susceptible derivative of `lepraField` at the point $(\omega / \mu_1, 0, 0)$ printed in
`main.tex` L301. -/
theorem lepraField_printedDiseaseFreePoint_zero
    (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) (hμ₁ : μ₁ ≠ 0) :
    lepraField ω β γ μ₁ δ α μ₂ d (printedDiseaseFreePoint ω μ₁) 0 = -γ * (ω / μ₁) := by
  simp only [lepraField_apply_zero, printedDiseaseFreePoint_apply_zero,
    printedDiseaseFreePoint_apply_two, mul_zero, sub_zero]
  field_simp; ring

/-- Erratum witness (`main.tex` L301): the printed point $(\omega / \mu_1, 0, 0)$ is not an
equilibrium whenever $\omega, \gamma, \mu_1 \neq 0$. -/
theorem printedDiseaseFreePoint_not_equilibrium {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hω : ω ≠ 0) (hγ : γ ≠ 0) (hμ₁ : μ₁ ≠ 0) :
    lepraField ω β γ μ₁ δ α μ₂ d (printedDiseaseFreePoint ω μ₁) ≠ 0 := by
  intro hzero
  have h0 : lepraField ω β γ μ₁ δ α μ₂ d (printedDiseaseFreePoint ω μ₁) 0 = 0 := by
    rw [hzero]; rfl
  rw [lepraField_printedDiseaseFreePoint_zero ω β γ μ₁ δ α μ₂ d hμ₁] at h0
  exact mul_ne_zero (neg_ne_zero.mpr hγ) (div_ne_zero hω hμ₁) h0

/-- Concrete clinical Table 1 counterexample witnessing that the L301 printed point
$(\omega / \mu_1, 0, 0)$ is non-equilibrium. -/
theorem clinical_printedDiseaseFreePoint_not_equilibrium :
    printedDiseaseFreePoint 0.022 0.0018 ∈ ODE.nonnegOrthant (Fin 3) ∧
      lepraField 0.022 3.44 0.1795 0.0018 0.2681 0.063 0.57 (fun _ ↦ 0.0003 / 7)
        (printedDiseaseFreePoint 0.022 0.0018) ≠ 0 := by
  refine ⟨fun i ↦ ?_, printedDiseaseFreePoint_not_equilibrium (by norm_num) (by norm_num)
    (by norm_num)⟩
  fin_cases i
  · change 0 ≤ printedDiseaseFreePoint 0.022 0.0018 0
    rw [printedDiseaseFreePoint_apply_zero]; norm_num
  · change 0 ≤ printedDiseaseFreePoint 0.022 0.0018 1; simp
  · change 0 ≤ printedDiseaseFreePoint 0.022 0.0018 2; simp

end Papers.arxiv_2208_01980
