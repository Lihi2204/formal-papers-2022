module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Abbaszadehpeivasti, Etienne de Klerk,
   Moslem Zamani, "Conditions for linear convergence of the gradient method for non-convex
   optimization", arXiv:2204.00647, https://arxiv.org/abs/2204.00647. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.CurvatureSmoothness
public import PaperLib.Optimization.FirstOrder.PolyakLojasiewiczExtra
public import Papers.arxiv_2204_00647.Defs
public import Papers.arxiv_2204_00647.PLConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Łojasiewicz Exponent Lower Bound and Necessity of the PŁ Inequality

This module formalizes the second half of Section 2 of `arXiv:2204.00647v5` under standard Lean
axioms:

- The Łojasiewicz gradient inequality
  $(f(x) - f^\star)^{2\theta} \le \frac{1}{2\mu_p}\|\nabla f(x)\|^2$ with $\theta \in (0, 1)$
  (`SatisfiesLojasiewiczOn`), together with the rescaled one-step performance-estimation contraction
  bound for $\theta \in (0, 1/2]$ (`lojasiewicz_rescaled_step_bound`) and its non-vacuity witness
  at $\theta = 1/2$ (`lojasiewicz_rescaled_step_bound_witness`).
- Theorem 4 (`lojasiewicz_exponent_ge_half`): for any function
  $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$ satisfying the Łojasiewicz inequality on a non-minimal
  sublevel set $\{x : f(x) \le f(x_1)\}$ ($f^\star < f(x_1)$), the exponent must satisfy
  $\theta \ge \frac{1}{2}$. A concrete example (`lojasiewicz_at_minimizer_counterexample`) shows
  that $f^\star < f(x_1)$ is necessary when $x_1$ is already a global minimizer.
- Theorem 5 (`IsLinearlyConvergentOnSublevel`, `IsLinearlyConvergentOnSublevel.iter_bound`,
  `pl_iff_algorithm1_linearly_convergent`): for $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$ with
  $\mu \le 0 < L$, the gradient method with step length $1/L$ is linearly convergent to $f^\star$
  on $\{x : f(x) \le f(x_1)\}$ if and only if $f$ satisfies the Polyak–Łojasiewicz inequality on
  $\{x : f(x) \le f(x_1)\}$.

## Main declarations

- `Papers.arxiv_2204_00647.SatisfiesLojasiewiczOn`,
  `Papers.arxiv_2204_00647.satisfiesLojasiewiczOn_def`,
  `Papers.arxiv_2204_00647.satisfiesLojasiewiczOn_iff`: Łojasiewicz gradient inequality.
- `Papers.arxiv_2204_00647.lojasiewicz_rescaled_step_bound`,
  `Papers.arxiv_2204_00647.lojasiewicz_rescaled_step_bound_witness`: rescaled one-step
  contraction bound for $\theta \in (0, 1/2]$ and its non-vacuity witness.
- `Papers.arxiv_2204_00647.lojasiewicz_exponent_ge_half`: lower bound $\theta \ge 1/2$ for
  smooth curvature-bounded functions.
- `Papers.arxiv_2204_00647.lojasiewicz_at_minimizer_counterexample`: non-vacuity and sharpness
  witness at a global minimizer $x_1 = 0$.
- `Papers.arxiv_2204_00647.IsLinearlyConvergentOnSublevel`,
  `Papers.arxiv_2204_00647.IsLinearlyConvergentOnSublevel.iter_bound`,
  `Papers.arxiv_2204_00647.pl_iff_algorithm1_linearly_convergent`: necessity and sufficiency
  of the PŁ inequality for linear convergence of Algorithm 1.

## Source correspondence

Formalizes Theorems 4 and 5 in Section 2 of `arXiv:2204.00647v5`
(`Linear_convergence_of_first_order_methods_for_non-convex_optimization_v5.tex`):
- Equation `\eqref{L}` (line 498): `SatisfiesLojasiewiczOn`.
- Theorem 4 (lines 502–504): `lojasiewicz_rescaled_step_bound`,
  `lojasiewicz_rescaled_step_bound_witness`, `lojasiewicz_exponent_ge_half`.
- Theorem 5 (lines 532–534): `IsLinearlyConvergentOnSublevel`,
  `IsLinearlyConvergentOnSublevel.iter_bound`, `pl_iff_algorithm1_linearly_convergent`.

## Formalization Notes

- In Theorem 4 (lines 502–504), the statement omits the hypothesis $f^\star < f(x_1)$ (used in
  the proof at line 518 as $f(x^1) = f^1 > 0$ after shifting $f^\star = 0$); if $f(x_1) = f^\star$,
  then $\{x : f(x) \le f(x_1)\}$ consists solely of global minimizers on which
  $(f(x) - f^\star)^{2\theta} = 0$ holds for every $\theta \in (0, 1)$, as witnessed by
  `lojasiewicz_at_minimizer_counterexample`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace Gradient

namespace Papers.arxiv_2204_00647

/-! ### Łojasiewicz Gradient Inequality and Rescaled Step Bound -/

/-- The Łojasiewicz inequality with constant $\mu_p > 0$ and exponent $\theta \in (0, 1)$ on
$X \subseteq \mathbb{R}^n$ relative to $f^\star$:
$(f(x) - f^\star)^{2\theta} \le \frac{1}{2\mu_p}\|g(x)\|^2$ for all $x \in X$. -/
@[expose]
def SatisfiesLojasiewiczOn {n : ℕ} (μp θ : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (fStar : ℝ) : Prop :=
  0 < μp ∧ 0 < θ ∧ θ < 1 ∧ ∀ x ∈ X, (f x - fStar) ^ (2 * θ) ≤ 1 / (2 * μp) * ‖g x‖ ^ 2

theorem satisfiesLojasiewiczOn_def {n : ℕ} (μp θ : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    SatisfiesLojasiewiczOn μp θ X f g fStar =
      (0 < μp ∧ 0 < θ ∧ θ < 1 ∧ ∀ x ∈ X, (f x - fStar) ^ (2 * θ) ≤ 1 / (2 * μp) * ‖g x‖ ^ 2) :=
  rfl

@[simp]
theorem satisfiesLojasiewiczOn_iff {n : ℕ} {μp θ : ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {fStar : ℝ} :
    SatisfiesLojasiewiczOn μp θ X f g fStar ↔
      0 < μp ∧ 0 < θ ∧ θ < 1 ∧ ∀ x ∈ X, (f x - fStar) ^ (2 * θ) ≤ 1 / (2 * μp) * ‖g x‖ ^ 2 :=
  Iff.rfl

private lemma hasGradientAt_of_hasFDerivAt_innerSL {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {y x : EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f (innerSL ℝ y) x) : HasGradientAt f y x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

/-- **Rescaled one-step contraction bound under the Łojasiewicz inequality:**
for $f \in \mathcal{F}_{-L, L}(\mathbb{R}^n)$ ($L > 0$) satisfying the Łojasiewicz inequality
with $\theta \in (0, 1/2]$ on $\{x : f(x) \le f(x_1)\}$, at any point $x$ with
$f^\star < f(x) \le f(x_1)$ and $f_1 = f(x) - f^\star$, one step with $t = 1/L$ satisfies
$f(x - \frac{1}{L}\nabla f(x)) - f^\star \le
\frac{2L - 2\mu_p f_1^{2\theta - 1}}{2L + \mu_p f_1^{2\theta - 1}}(f(x) - f^\star)$. -/
theorem lojasiewicz_rescaled_step_bound {n : ℕ} {L μp θ fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 x : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds (-L) L f (gradient f))
    (hmin : ∀ z, fStar ≤ f z)
    (hloj : SatisfiesLojasiewiczOn μp θ (Optimization.sublevelSet f x1) f (gradient f) fStar)
    (hθ_half : θ ≤ 1 / 2) (hx_sub : x ∈ Optimization.sublevelSet f x1)
    (hx_strict : fStar < f x) :
    f (x - (1 / L) • gradient f x) - fStar ≤
      ((2 * L - 2 * μp * (f x - fStar) ^ (2 * θ - 1)) /
        (2 * L + μp * (f x - fStar) ^ (2 * θ - 1))) * (f x - fStar) := by
  obtain ⟨hμp, _, _, hbound⟩ := hloj
  have hL := hf.pos_upper
  set f1 : ℝ := f x - fStar
  have hf1_pos : 0 < f1 := sub_pos.mpr hx_strict
  have hf1_ne : f1 ≠ 0 := hf1_pos.ne'
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (f z - fStar) / f1
  have hderiv : ∀ z, HasFDerivAt h (innerSL ℝ ((1 / f1) • gradient f z)) z := by
    intro z
    have hd := ((hf.hasFDerivAt z).sub_const fStar).const_mul (1 / f1)
    have hfun : (fun y ↦ 1 / f1 * (f y - fStar)) = h := by
      ext y
      dsimp only [h]
      ring
    rw [hfun] at hd
    refine hd.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_smul_left]
  have hgrad : ∀ z, gradient h z = (1 / f1) • gradient f z := fun z ↦
    (hasGradientAt_of_hasFDerivAt_innerSL (hderiv z)).gradient
  have hcurv : Optimization.HasCurvatureBounds (-(L / f1)) (L / f1) h (gradient h) := by
    rw [Optimization.hasCurvatureBounds_iff]
    refine ⟨div_pos hL hf1_pos, by have := div_pos hL hf1_pos; linarith,
      fun z ↦ by rw [hgrad z]; exact hderiv z, ?_, ?_⟩
    · have heq : (fun z ↦ h z - (-(L / f1)) / 2 * ‖z‖ ^ 2) =
          (1 / f1) • (fun z ↦ f z - (-L) / 2 * ‖z‖ ^ 2) + (fun _ ↦ -fStar / f1) := by
        ext z
        dsimp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hf1_ne]
        ring
      rw [heq]
      exact (hf.convexOn_sub_lower.smul (one_div_nonneg.mpr hf1_pos.le)).add
        (convexOn_const _ convex_univ)
    · have heq : (fun z ↦ (L / f1) / 2 * ‖z‖ ^ 2 - h z) =
          (1 / f1) • (fun z ↦ L / 2 * ‖z‖ ^ 2 - f z) + (fun _ ↦ fStar / f1) := by
        ext z
        dsimp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hf1_ne]
        ring
      rw [heq]
      exact (hf.convexOn_upper_sub.smul (one_div_nonneg.mpr hf1_pos.le)).add
        (convexOn_const _ convex_univ)
  set μp' : ℝ := μp * f1 ^ (2 * θ - 2)
  have hμp'_pos : 0 < μp' := mul_pos hμp (Real.rpow_pos_of_pos hf1_pos _)
  have hpl_h :
      Optimization.SatisfiesPolyakLojasiewiczOn μp' (Optimization.sublevelSet h x)
        h (gradient h) 0 := by
    refine ⟨hμp'_pos, fun z hz ↦ ?_⟩
    rw [Optimization.mem_sublevelSet_iff] at hz hx_sub
    have hfz_le : f z ≤ f x := by
      dsimp only [h] at hz
      have := (div_le_div_iff_of_pos_right hf1_pos).mp hz
      linarith
    have hfz_sub : z ∈ Optimization.sublevelSet f x1 :=
      (Optimization.mem_sublevelSet_iff _ _ _).mpr (hfz_le.trans hx_sub)
    have hhz_nn : 0 ≤ h z := div_nonneg (sub_nonneg.mpr (hmin z)) hf1_pos.le
    have hhz_le1 : h z ≤ 1 := by
      dsimp only [h, f1]
      exact (div_le_one hf1_pos).mpr (by linarith)
    have hpow_le : h z ≤ h z ^ (2 * θ) :=
      Real.self_le_rpow_of_le_one hhz_nn hhz_le1 (by linarith)
    have hfz_pow : (f z - fStar) ^ (2 * θ) = h z ^ (2 * θ) * f1 ^ (2 * θ) := by
      have heq : f z - fStar = h z * f1 := by
        dsimp only [h]
        field_simp [hf1_ne]
      rw [heq, Real.mul_rpow hhz_nn hf1_pos.le]
    have hgz_sq : ‖gradient h z‖ ^ 2 = (1 / f1) ^ 2 * ‖gradient f z‖ ^ 2 := by
      rw [hgrad z, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hf1_pos.le), mul_pow]
    have hloj_z := hbound z hfz_sub
    rw [hfz_pow] at hloj_z
    have hpow_split : f1 ^ (2 * θ) = f1 ^ (2 * θ - 2) * f1 ^ (2 : ℝ) := by
      rw [← Real.rpow_add hf1_pos]
      ring_nf
    have hf1_rpow2 : f1 ^ (2 : ℝ) = f1 ^ 2 := Real.rpow_two f1
    have hrpow_ne : f1 ^ (2 * θ - 2) ≠ 0 := (Real.rpow_pos_of_pos hf1_pos _).ne'
    have hμp'_ne : μp' ≠ 0 := hμp'_pos.ne'
    rw [sub_zero, hgz_sq]
    have hdiv_rpow : h z ^ (2 * θ) ≤ (1 / (2 * μp) * ‖gradient f z‖ ^ 2) / f1 ^ (2 * θ) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hf1_pos _)).mpr hloj_z
    calc h z ≤ h z ^ (2 * θ) := hpow_le
      _ ≤ (1 / (2 * μp) * ‖gradient f z‖ ^ 2) / f1 ^ (2 * θ) := hdiv_rpow
      _ = 1 / (2 * μp') * ((1 / f1) ^ 2 * ‖gradient f z‖ ^ 2) := by
        rw [hpow_split, hf1_rpow2]
        dsimp only [μp']
        field_simp [hμp.ne', hf1_ne, hrpow_ne]
  have hspec :=
    pl_pep_bound_special hcurv hpl_h
      (fun z ↦ div_nonneg (sub_nonneg.mpr (hmin z)) hf1_pos.le)
  rw [gdIter_one] at hspec
  have hstep_eq : x - (1 / (L / f1)) • gradient h x = x - (1 / L) • gradient f x := by
    rw [hgrad x, smul_smul]
    congr 2
    field_simp [hL.ne', hf1_ne]
  have hx_one : h x = 1 := by
    dsimp only [h, f1]
    exact div_self hf1_ne
  rw [hstep_eq, hx_one, sub_zero, sub_zero] at hspec
  have hcoeff :
      (2 * (L / f1) - 2 * μp') / (2 * (L / f1) + μp') =
        (2 * L - 2 * μp * f1 ^ (2 * θ - 1)) / (2 * L + μp * f1 ^ (2 * θ - 1)) := by
    have hpow_rel : f1 * f1 ^ (2 * θ - 2) = f1 ^ (2 * θ - 1) := by
      have hexp : (1 : ℝ) + (2 * θ - 2) = 2 * θ - 1 := by ring
      rw [← hexp, Real.rpow_add hf1_pos, Real.rpow_one]
    dsimp only [μp']
    calc (2 * (L / f1) - 2 * (μp * f1 ^ (2 * θ - 2))) /
          (2 * (L / f1) + μp * f1 ^ (2 * θ - 2))
        = (f1 * (2 * (L / f1) - 2 * (μp * f1 ^ (2 * θ - 2)))) /
            (f1 * (2 * (L / f1) + μp * f1 ^ (2 * θ - 2))) :=
          (mul_div_mul_left _ _ hf1_ne).symm
      _ = (2 * L - 2 * μp * (f1 * f1 ^ (2 * θ - 2))) /
            (2 * L + μp * (f1 * f1 ^ (2 * θ - 2))) := by
          have hmulL : f1 * (2 * (L / f1)) = 2 * L := by field_simp [hf1_ne]
          congr 1
          · rw [mul_sub, hmulL]; ring
          · rw [mul_add, hmulL]; ring
      _ = (2 * L - 2 * μp * f1 ^ (2 * θ - 1)) / (2 * L + μp * f1 ^ (2 * θ - 1)) := by
          rw [hpow_rel]
  rw [hcoeff] at hspec
  dsimp only [h] at hspec
  have hmul := (div_le_iff₀ hf1_pos).mp hspec
  simpa [f1, mul_comm] using hmul

/-- Non-vacuity witness for `lojasiewicz_rescaled_step_bound`: for $n \ge 1$, the quadratic
objective $f(z) = \frac{1}{2}\|z\|^2$ satisfies all hypotheses of
`lojasiewicz_rescaled_step_bound` with $L = 2$, $\mu_p = 1$, $\theta = \frac{1}{2}$,
$f^\star = 0$, and non-zero $x_1 = x$. -/
theorem lojasiewicz_rescaled_step_bound_witness {n : ℕ} [NeZero n] :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    ∃ x : EuclideanSpace ℝ (Fin n),
      Optimization.HasCurvatureBounds (-2) 2 f (gradient f) ∧
        (∀ z, 0 ≤ f z) ∧
        SatisfiesLojasiewiczOn 1 (1 / 2) (Optimization.sublevelSet f x) f (gradient f) 0 ∧
        x ∈ Optimization.sublevelSet f x ∧
        0 < f x ∧
        f (x - (1 / 2 : ℝ) • gradient f x) - 0 ≤
          ((2 * 2 - 2 * 1 * (f x - 0) ^ (2 * (1 / 2 : ℝ) - 1)) /
            (2 * 2 + 1 * (f x - 0) ^ (2 * (1 / 2 : ℝ) - 1))) * (f x - 0) := by
  intro f
  have hfderiv : ∀ z : EuclideanSpace ℝ (Fin n), HasFDerivAt f (innerSL ℝ z) z := by
    intro z
    have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ z) z := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    have hd' := hd.const_mul (1 / 2 : ℝ)
    refine hd'.congr_fderiv ?_
    ext v
    simp [two_smul]
    ring
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin n), gradient f z = z := fun z ↦
    (hasGradientAt_of_hasFDerivAt_innerSL (hfderiv z)).gradient
  have hcurv01 : Optimization.HasCurvatureBounds 0 1 f (gradient f) := by
    rw [Optimization.hasCurvatureBounds_iff]
    refine ⟨zero_lt_one, zero_lt_one, fun z ↦ by rw [hgrad z]; exact hfderiv z, ?_, ?_⟩
    · have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ f z - 0 / 2 * ‖z‖ ^ 2) =
          (1 / 2 : ℝ) • (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) := by
        ext z
        dsimp only [f, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      have hconv_sq : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) := by
        have h := strongConvexOn_zero.1
          ((TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin n)) 2).mono
            zero_le_two)
        convert h using 1
        ext z
        ring
      exact hconv_sq.smul (by norm_num)
    · have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 / 2 * ‖z‖ ^ 2 - f z) = fun _ ↦ 0 := by
        ext z
        dsimp only [f]
        ring
      rw [heq]
      exact convexOn_const 0 convex_univ
  have hcurv : Optimization.HasCurvatureBounds (-2) 2 f (gradient f) :=
    hcurv01.mono (by norm_num) (by norm_num) (by norm_num)
  have hmin : ∀ z, 0 ≤ f z := fun z ↦ mul_nonneg (by norm_num) (sq_nonneg ‖z‖)
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  have hloj :
      SatisfiesLojasiewiczOn 1 (1 / 2) (Optimization.sublevelSet f x) f (gradient f) 0 := by
    refine ⟨zero_lt_one, by norm_num, by norm_num, fun z _ ↦ ?_⟩
    rw [sub_zero, hgrad z, show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    dsimp only [f]
    linarith
  have hxsub : x ∈ Optimization.sublevelSet f x := Optimization.self_mem_sublevelSet f x
  have hxpos : 0 < f x := mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hx))
  exact ⟨x, hcurv, hmin, hloj, hxsub, hxpos,
    lojasiewicz_rescaled_step_bound hcurv hmin hloj le_rfl hxsub hxpos⟩

/-! ### Theorem 4: Lower Bound $\theta \ge 1/2$ on the Łojasiewicz Exponent -/

/-- **Łojasiewicz exponent lower bound:** if $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$
($0 < L$, $\mu < L$) has finite global infimum $f^\star$ (`IsGLB (Set.range f) fStar`) and
satisfies the Łojasiewicz inequality with exponent $\theta \in (0, 1)$ on a sublevel set
$\{x : f(x) \le f(x_1)\}$ with $f^\star < f(x_1)$, then $\theta \ge \frac{1}{2}$. -/
theorem lojasiewicz_exponent_ge_half {n : ℕ} {μ L μp θ fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f))
    (hglb : IsGLB (Set.range f) fStar)
    (hstrict : fStar < f x1)
    (hloj : SatisfiesLojasiewiczOn μp θ (Optimization.sublevelSet f x1) f (gradient f) fStar) :
    1 / 2 ≤ θ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hμp, hθ0, _, hbound⟩ := hloj
  have hL := hf.pos_upper
  have hmin : ∀ z, fStar ≤ f z := fun z ↦ hglb.1 ⟨z, rfl⟩
  have hexp_pos : 0 < 1 - 2 * θ := by linarith
  let r : ℝ := ((1 / 2 : ℝ)) ^ (1 - 2 * θ)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos
  have htend1 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htend2 : Tendsto (fun m : ℕ ↦ r ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1
  have hev1 : ∀ᶠ m : ℕ in atTop, (1 / 2 : ℝ) ^ m < f x1 - fStar :=
    (tendsto_order.mp htend1).2 (f x1 - fStar) (sub_pos.mpr hstrict)
  have hev2 : ∀ᶠ m : ℕ in atTop, r ^ m < μp / L :=
    (tendsto_order.mp htend2).2 (μp / L) (div_pos hμp hL)
  obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
  set δ : ℝ := (1 / 2 : ℝ) ^ m
  have hδ_pos : 0 < δ := pow_pos (by norm_num) m
  have hnot_lb : ¬ (fStar + δ ∈ lowerBounds (Set.range f)) := by
    intro hlb
    have hle := hglb.2 hlb
    linarith
  simp only [mem_lowerBounds, mem_range, forall_exists_index, forall_apply_eq_imp_iff, not_forall,
    not_le] at hnot_lb
  obtain ⟨y, hy⟩ := hnot_lb
  let path : ℝ → EuclideanSpace ℝ (Fin n) := fun lam ↦ (1 - lam) • y + lam • x1
  have hcont : Continuous (f ∘ path) := by
    have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦
      (hf.hasFDerivAt x).continuousAt
    have hp_cont : Continuous path := by
      dsimp only [path]
      fun_prop
    exact hf_cont.comp hp_cont
  have h0_le : (f ∘ path) 0 ≤ fStar + δ := by
    simp only [Function.comp_apply, path, sub_zero, one_smul, zero_smul, add_zero]
    exact hy.le
  have h1_ge : fStar + δ ≤ (f ∘ path) 1 := by
    simp only [Function.comp_apply, path, sub_self, zero_smul, one_smul, zero_add]
    linarith
  obtain ⟨lam, _, hval⟩ :=
    intermediate_value_Icc zero_le_one hcont.continuousOn ⟨h0_le, h1_ge⟩
  set x := path lam
  have hfx_eq : f x = fStar + δ := hval
  have hx_sub : x ∈ Optimization.sublevelSet f x1 := by
    rw [Optimization.mem_sublevelSet_iff, hfx_eq]
    linarith
  have hloj_x := hbound x hx_sub
  have hgrad_x := curvatureBounds_norm_grad_sq_le hf hmin x
  rw [hfx_eq, add_sub_cancel_left] at hloj_x hgrad_x
  have hδ_le : δ ^ (2 * θ) ≤ (L / μp) * δ := by
    have hμpne : μp ≠ 0 := hμp.ne'
    have h1 : 1 / (2 * μp) * ‖gradient f x‖ ^ 2 ≤ 1 / (2 * μp) * (2 * L * δ) :=
      mul_le_mul_of_nonneg_left hgrad_x (one_div_nonneg.mpr (by linarith))
    have h2 : 1 / (2 * μp) * (2 * L * δ) = (L / μp) * δ := by
      field_simp [hμpne]
    linarith
  have hδ_split : δ ^ (1 - 2 * θ) * δ ^ (2 * θ) = δ := by
    rw [← Real.rpow_add hδ_pos]
    ring_nf
    exact Real.rpow_one δ
  have hpow_pos : 0 < δ ^ (2 * θ) := Real.rpow_pos_of_pos hδ_pos _
  have h1_le : 1 ≤ (L / μp) * δ ^ (1 - 2 * θ) := by
    have hmul : 1 * δ ^ (2 * θ) ≤ ((L / μp) * δ ^ (1 - 2 * θ)) * δ ^ (2 * θ) := by
      calc 1 * δ ^ (2 * θ) = δ ^ (2 * θ) := one_mul _
        _ ≤ (L / μp) * δ := hδ_le
        _ = (L / μp) * (δ ^ (1 - 2 * θ) * δ ^ (2 * θ)) := by rw [hδ_split]
        _ = ((L / μp) * δ ^ (1 - 2 * θ)) * δ ^ (2 * θ) := by ring
    exact le_of_mul_le_mul_right hmul hpow_pos
  have hr_eq : δ ^ (1 - 2 * θ) = r ^ m := by
    dsimp only [δ, r]
    rw [← Real.rpow_natCast (1 / 2 : ℝ) m, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 - 2 * θ)) m, ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [hr_eq] at h1_le
  have hcontra : (L / μp) * r ^ m < (L / μp) * (μp / L) :=
    mul_lt_mul_of_pos_left hm2 (div_pos hL hμp)
  have hcancel : (L / μp) * (μp / L) = 1 := by
    field_simp [hL.ne', hμp.ne']
  linarith

/-- Non-vacuity and boundary sharpness witness for Theorem 4: for $n \ge 1$, the non-constant
objective $f(x) = \|x\|^2$ lies in $\mathcal{F}_{-2, 2}(\mathbb{R}^n)$ with global infimum
$f^\star = 0$, yet at the global minimizer $x_1 = 0$ the sublevel set $\{x : f(x) \le f(0)\}$ is
$\{0\}$, on which the Łojasiewicz inequality holds with exponent $\theta = 1/4 < 1/2$. -/
theorem lojasiewicz_at_minimizer_counterexample {n : ℕ} [NeZero n] :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ 2
    Optimization.HasCurvatureBounds (-2) 2 f (gradient f) ∧
      IsGLB (Set.range f) 0 ∧
      (∃ x y, f x ≠ f y) ∧
      SatisfiesLojasiewiczOn 1 (1 / 4) (Optimization.sublevelSet f 0) f (gradient f) 0 := by
  intro f
  have hfderiv : ∀ z : EuclideanSpace ℝ (Fin n),
      HasFDerivAt f (innerSL ℝ ((2 : ℝ) • z)) z := by
    intro z
    have hd := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    refine hd.congr_fderiv ?_
    ext v
    simp [two_smul]
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin n), gradient f z = (2 : ℝ) • z := fun z ↦
    (hasGradientAt_of_hasFDerivAt_innerSL (hfderiv z)).gradient
  have hcurv02 : Optimization.HasCurvatureBounds 0 2 f (gradient f) := by
    rw [Optimization.hasCurvatureBounds_iff]
    refine ⟨zero_lt_two, zero_lt_two,
      fun z ↦ by rw [hgrad z]; exact hfderiv z, ?_, ?_⟩
    · have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ f z - 0 / 2 * ‖z‖ ^ 2) =
          fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2 := by
        ext z
        dsimp only [f]
        ring
      rw [heq]
      have hconv_sq : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) := by
        have h := strongConvexOn_zero.1
          ((TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin n)) 2).mono
            zero_le_two)
        convert h using 1
        ext z
        ring
      exact hconv_sq
    · have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ 2 / 2 * ‖z‖ ^ 2 - f z) = fun _ ↦ 0 := by
        ext z
        dsimp only [f]
        ring
      rw [heq]
      exact convexOn_const 0 convex_univ
  have hcurv : Optimization.HasCurvatureBounds (-2) 2 f (gradient f) :=
    hcurv02.mono (by norm_num) le_rfl (by norm_num)
  have hglb : IsGLB (Set.range f) 0 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact sq_nonneg ‖x‖
    · intro b hb
      have h0 : f 0 ∈ Set.range f := ⟨0, rfl⟩
      simpa [f] using hb h0
  have hnonconst : ∃ x y, f x ≠ f y := by
    have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
    refine ⟨x, 0, ?_⟩
    have hx_pos : 0 < f x := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have h0 : f 0 = 0 := by simp [f]
    linarith
  have hloj : SatisfiesLojasiewiczOn 1 (1 / 4) (Optimization.sublevelSet f 0) f (gradient f) 0 := by
    refine ⟨zero_lt_one, by norm_num, by norm_num, fun x hx ↦ ?_⟩
    rw [Optimization.mem_sublevelSet_iff] at hx
    have hfx : f x = 0 := le_antisymm (by simpa [f] using hx) (sq_nonneg ‖x‖)
    rw [hfx, sub_zero]
    have hzero : (0 : ℝ) ^ (2 * (1 / 4 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
    rw [hzero]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  exact ⟨hcurv, hglb, hnonconst, hloj⟩

/-! ### Theorem 5: Necessity and Sufficiency of the PŁ Inequality for Linear Convergence -/

/-- One-step linear contraction of the gradient method with step length $1/L$ on the sublevel set
$\{x : f(x) \le f(x_1)\}$: there exists $\gamma \in [0, 1)$ such that
$f(x - \frac{1}{L}\nabla f(x)) - f^\star \le \gamma(f(x) - f^\star)$ for all
$x \in \{x : f(x) \le f(x_1)\}$. -/
@[expose]
def IsLinearlyConvergentOnSublevel {n : ℕ} (L : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (fStar : ℝ)
    (x1 : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ γ ∈ Set.Ico (0 : ℝ) 1, ∀ x ∈ Optimization.sublevelSet f x1,
    f (x - (1 / L) • gradient f x) - fStar ≤ γ * (f x - fStar)

theorem isLinearlyConvergentOnSublevel_def {n : ℕ} (L : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (fStar : ℝ)
    (x1 : EuclideanSpace ℝ (Fin n)) :
    IsLinearlyConvergentOnSublevel L f fStar x1 =
      ∃ γ ∈ Set.Ico (0 : ℝ) 1, ∀ x ∈ Optimization.sublevelSet f x1,
        f (x - (1 / L) • gradient f x) - fStar ≤ γ * (f x - fStar) :=
  rfl

/-- Multi-step geometric convergence along `Optimization.gdIter` with step length $1/L$ implied
by `IsLinearlyConvergentOnSublevel`. -/
theorem IsLinearlyConvergentOnSublevel.iter_bound {n : ℕ} {μ L fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f))
    (hlin : IsLinearlyConvergentOnSublevel L f fStar x1) :
    ∃ γ ∈ Set.Ico (0 : ℝ) 1, ∀ k : ℕ,
      f (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 k) - fStar ≤
        γ ^ k * (f x1 - fStar) := by
  obtain ⟨γ, hγ, hstep⟩ := hlin
  have hL := hf.pos_upper
  have ht0 : 0 ≤ 1 / L := one_div_nonneg.mpr hL.le
  have ht2 : 1 / L ≤ 2 / L := div_le_div_of_nonneg_right one_le_two hL.le
  refine ⟨γ, hγ, fun k ↦ ?_⟩
  have hmem : ∀ m : ℕ,
      Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 m ∈ Optimization.sublevelSet f x1 := by
    intro m
    induction m with
    | zero => exact Optimization.self_mem_sublevelSet f x1
    | succ m ihm =>
      have hm1 := gradientDescent_step_mem_sublevelSet hf ht0 ht2
        (x1 := Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 m)
      rw [Optimization.gdIter_succ]
      rw [gdIter_one, Optimization.mem_sublevelSet_iff] at hm1
      rw [Optimization.mem_sublevelSet_iff] at ihm ⊢
      exact hm1.trans ihm
  induction k with
  | zero => simp
  | succ k ihk =>
    rw [Optimization.gdIter_succ]
    calc
      f (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 k -
          (1 / L) • gradient f (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 k)) -
            fStar
          ≤ γ * (f (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 k) - fStar) :=
        hstep _ (hmem k)
      _ ≤ γ * (γ ^ k * (f x1 - fStar)) := mul_le_mul_of_nonneg_left ihk hγ.1
      _ = γ ^ (k + 1) * (f x1 - fStar) := by rw [pow_succ', mul_assoc]

/-- **Necessity and sufficiency of the PŁ inequality for linear convergence of Algorithm 1:**
for $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$ with $\mu \le 0 < L$ and global lower bound
$f^\star$, Algorithm 1 with step length $1/L$ is linearly convergent to $f^\star$ on
$\{x : f(x) \le f(x_1)\}$ if and only if $f$ satisfies the Polyak–Łojasiewicz inequality on
$\{x : f(x) \le f(x_1)\}$. -/
theorem pl_iff_algorithm1_linearly_convergent {n : ℕ} {μ L fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f)) (hμ : μ ≤ 0)
    (hmin : ∀ x, fStar ≤ f x) :
    IsLinearlyConvergentOnSublevel L f fStar x1 ↔
      ∃ μp, Optimization.SatisfiesPolyakLojasiewiczOn μp
        (Optimization.sublevelSet f x1) f (gradient f) fStar := by
  have hL := hf.pos_upper
  have hLne : L ≠ 0 := hL.ne'
  constructor
  · rintro ⟨γ, hγ, hstep⟩
    have hden_pos : 0 < 2 * L - μ := by linarith
    set μp : ℝ := L ^ 2 * (1 - γ) / (2 * L - μ)
    have hμp_pos : 0 < μp := div_pos (mul_pos (sq_pos_of_pos hL) (by linarith [hγ.2])) hden_pos
    refine ⟨μp, hμp_pos, fun x hx ↦ ?_⟩
    set xhat := x - (1 / L) • gradient f x
    have hlow := hf.add_inner_add_div_norm_sq_le x xhat
    have hsub : xhat - x = -((1 / L) • gradient f x) := by
      dsimp only [xhat]
      abel
    rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
      norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hL.le)] at hlow
    have hdec : f x - f xhat ≤ ((2 * L - μ) / (2 * L ^ 2)) * ‖gradient f x‖ ^ 2 := by
      have halg :
          (1 / L) * ‖gradient f x‖ ^ 2 - μ / 2 * ((1 / L) * ‖gradient f x‖) ^ 2 =
            ((2 * L - μ) / (2 * L ^ 2)) * ‖gradient f x‖ ^ 2 := by
        field_simp [hLne]
      linarith
    have hcontr : f xhat - fStar ≤ γ * (f x - fStar) := hstep x hx
    have hgap : (1 - γ) * (f x - fStar) ≤ ((2 * L - μ) / (2 * L ^ 2)) * ‖gradient f x‖ ^ 2 := by
      linarith
    have h1g_pos : 0 < 1 - γ := by linarith [hγ.2]
    have hdiv : f x - fStar ≤ (((2 * L - μ) / (2 * L ^ 2)) / (1 - γ)) * ‖gradient f x‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hgap (inv_nonneg.mpr h1g_pos.le)
      have hleft : (1 - γ)⁻¹ * ((1 - γ) * (f x - fStar)) = f x - fStar := by
        field_simp [h1g_pos.ne']
      have hright :
          (1 - γ)⁻¹ * (((2 * L - μ) / (2 * L ^ 2)) * ‖gradient f x‖ ^ 2) =
            (((2 * L - μ) / (2 * L ^ 2)) / (1 - γ)) * ‖gradient f x‖ ^ 2 := by ring
      linarith
    have hcoeff_eq :
        ((2 * L - μ) / (2 * L ^ 2)) / (1 - γ) = 1 / (2 * μp) := by
      dsimp only [μp]
      have hμpne : L ^ 2 * (1 - γ) / (2 * L - μ) ≠ 0 := hμp_pos.ne'
      field_simp [hLne, h1g_pos.ne', hden_pos.ne', hμpne]
    rwa [hcoeff_eq] at hdiv
  · rintro ⟨μp, hpl⟩
    rcases (hmin x1).eq_or_lt with hfeq | hstrict
    · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, fun x hx ↦ ?_⟩
      rw [Optimization.mem_sublevelSet_iff] at hx
      have hfx : f x = fStar := le_antisymm (hx.trans hfeq.symm.le) (hmin x)
      have hxhat_mem := gradientDescent_step_mem_sublevelSet hf
        (one_div_nonneg.mpr hL.le) (div_le_div_of_nonneg_right one_le_two hL.le) (x1 := x)
      rw [gdIter_one, Optimization.mem_sublevelSet_iff] at hxhat_mem
      have hfxhat : f (x - (1 / L) • gradient f x) = fStar :=
        le_antisymm (hxhat_mem.trans hfx.le) (hmin _)
      rw [hfx, hfxhat]
      simp
    · have hμp := hpl.pos
      have hμpL : μp ≤ L := plConst_le_upperCurvature hf hpl hmin hstrict
      have hthresh := plThresholdStep_mem_Ico hL hμ
      set γ : ℝ := plBoundMid μ L μp (1 / L)
      have hLμ : 0 < L - μ := by linarith
      have hD : 0 < L - μ + μp := by linarith
      have hMne : (L + μ - μp) * (1 / L) - 2 ≠ 0 := by
        have heq : (L + μ - μp) * (1 / L) - 2 = -(L - μ + μp) / L := by
          field_simp [hLne]
          ring
        rw [heq]
        exact div_ne_zero (neg_ne_zero.mpr hD.ne') hLne
      have hγ_eq : γ = (L - μ) * (L - μp) / (L * (L - μ + μp)) := by
        dsimp only [γ]
        rw [plBoundMid_def]
        have hM' : (L + μ - μp) * (1 / L) - 2 = -(L - μ + μp) / L := by
          field_simp [hLne]
          ring
        rw [hM']
        field_simp [hLne, hD.ne']
        ring
      have hγ_nn : 0 ≤ γ := by
        rw [hγ_eq]
        exact div_nonneg (mul_nonneg hLμ.le (by linarith)) (mul_nonneg hL.le hD.le)
      have hγ_lt1 : γ < 1 := by
        rw [hγ_eq, div_lt_one (mul_pos hL hD)]
        nlinarith
      refine ⟨γ, ⟨hγ_nn, hγ_lt1⟩, fun x hx ↦ ?_⟩
      have hsub : Optimization.sublevelSet f x ⊆ Optimization.sublevelSet f x1 := by
        intro z hz
        rw [Optimization.mem_sublevelSet_iff] at hx hz ⊢
        exact hz.trans hx
      have hmid := pl_pep_bound_mid hf hμ (hpl.mono_set hsub) hmin le_rfl hthresh.1
      rwa [gdIter_one] at hmid

end Papers.arxiv_2204_00647

end
