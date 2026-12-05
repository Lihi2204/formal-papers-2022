module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. E. Barnes, A. N. W. Hone, M.
   Senthilvelan, S. Stalin, "Similarity reductions of peakon equations: integrable cubic
   equations", arXiv:2205.14767 (v1), https://arxiv.org/abs/2205.14767v1, DOI:
   https://doi.org/10.1088/1751-8121/ac9653. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Peakon PDEs, Reciprocal Transformations, and Negative KdV / mKdV / KK / SK Flows

This module formalizes the PDE hierarchy structure from Section 1, Section 2.1, and Section 3.1 of
L. E. Barnes, A. N. W. Hone, M. Senthilvelan, and S. Stalin, *Similarity reductions of peakon
equations: integrable cubic equations* (arXiv:2205.14767v1) under standard Lean axioms:
1. **Section 1**: 1D Helmholtz momentum $m = (1 - D_x^2) u$ and $N$-peakon superposition
   $u(x, t) = \sum_{j=1}^N p_j(t) \exp(-|x - q_j(t)|)$; modified Camassa–Holm (mCH) equation in
   expanded and momentum forms with flux identity $f_x = 2 u_x m$; the $b$-family equation
   $m_t + u m_x + b u_x m = 0$, Camassa–Holm ($b = 2$), Degasperis–Procesi ($b = 3$), and exact
   ramp solution $u(x, t) = x / ((b + 1) t)$; Novikov's cubic peakon equation and its $u \mapsto -u$
   symmetry; separable scaling ansätze $t^{-1/2} U(x)$ and $t^{-1} U(x)$; Painlevé III and V ODEs.
2. **Section 2.1**: Camassa–Holm density conservation law $p_{\bar{t}} + (\bar{u} p)_{\bar{x}} = 0$
   for $m = p^2$; first negative KdV flow
   $\partial_T(p^{-1}) + \partial_X(p (\log p)_{XT} - p^2) = 0$ and potential equivalence
   $V_T + p_X = 0$ with $p p_{XX} - \tfrac{1}{2} p_X^2 + 2 V p^2 + \tfrac{1}{2} = 0$;
   first negative mKdV flow $\partial_X (v^{-1}(v_{XT} + 1)) = 4 v v_T$, velocity
   $u = v^{-1}(v_{XT} + 1)$, conservation law $(v^2)_T = \tfrac{1}{2} u_X$, Miura map
   $V = v_X - v^2$, and bidirectional Miura correspondence (Proposition 2.1).
3. **Section 3.1**: Degasperis–Procesi density conservation law
   $p_{\bar{t}} + (\bar{u} p)_{\bar{x}} = 0$ for $m = p^3$; third-order Kaup–Kupershmidt and
   Sawada–Kotera Lax operator factorizations and Miura maps; negative Kaup–Kupershmidt flow
   $\partial_T(p^{-1}) + \partial_X(p (\log p)_{XT} - p^3) = 0$ and potential form
   $V_T + \tfrac{3}{4}(p^2)_X = 0$; Novikov's conservation law $q_t + (r^2)_x = 0$ for
   $q = m^{2/3}$, $r = u m^{1/3}$; Sawada–Kotera field
   $\hat{V} = -(\sqrt{q})_{XX} / \sqrt{q} - q^{-2}$; potential conservation identity; and Riccati
   branches $v = -\tfrac{1}{2}(\log q)_X \pm q^{-1}$ solving $v_X - v^2 = \hat{V}$.

## Main declarations

* `Papers.arxiv_2205_14767.helmholtzMomentum`, `Papers.arxiv_2205_14767.peakonSuperposition`,
  `Papers.arxiv_2205_14767.spacetimeMomentum_peakonSuperposition_of_forall_ne`.
* `Papers.arxiv_2205_14767.mchFluxFactor`, `Papers.arxiv_2205_14767.deriv_mchFluxFactor`,
  `Papers.arxiv_2205_14767.mchExpandedResidual_eq_mchMomentumResidual`,
  `Papers.arxiv_2205_14767.isMCHExpandedSolOn_iff_isMCHMomentumSolOn`.
* `Papers.arxiv_2205_14767.bFamilyMomentumResidual`,
  `Papers.arxiv_2205_14767.chExpandedResidual_eq_chMomentumResidual`,
  `Papers.arxiv_2205_14767.bFamilyMomentumResidual_bFamilyRampProfile`,
  `Papers.arxiv_2205_14767.novikovExpandedResidual_eq_novikovMomentumResidual`.
* `Papers.arxiv_2205_14767.negKdVPotential`,
  `Papers.arxiv_2205_14767.negKdVConservationResidual`,
  `Papers.arxiv_2205_14767.negMKdVResidual`, `Papers.arxiv_2205_14767.negMKdVToNegKdV`,
  `Papers.arxiv_2205_14767.negKdVToNegMKdV`,
  `Papers.arxiv_2205_14767.negKdVConservationResidual_negMKdVToNegKdV_of_isNegMKdV`,
  `Papers.arxiv_2205_14767.negMKdVResidual_negKdVToNegMKdV_of_isNegKdV`.
* `Papers.arxiv_2205_14767.kkLaxOperator_factorization`,
  `Papers.arxiv_2205_14767.skLaxOperator_factorization`,
  `Papers.arxiv_2205_14767.negKKConservationResidual_eq_neg_two_mul_negKKPotentialResidual`,
  `Papers.arxiv_2205_14767.skMiuraMap_negSKModifiedField_eq_negSKPotentialVHat`.

## Source correspondence
* Section 1 (`\label{mch}`–`\label{pV}`) $\leftrightarrow$ `mchExpandedResidual`,
  `mchMomentumResidual`, `deriv_mchFluxFactor`, `mchExpandedResidual_eq_mchMomentumResidual`,
  `chExpandedResidual_eq_chMomentumResidual`, `peakonSuperposition`,
  `spacetimeMomentum_peakonSuperposition_of_forall_ne`, `bFamilyMomentumResidual`,
  `bFamilyMomentumResidual_bFamilyRampProfile`, `novikovMomentumResidual`,
  `novikovExpandedResidual_eq_novikovMomentumResidual`, `IsPainleveIIISolOn`, `IsPainleveVSolOn`.
* Section 2.1 (`\label{chbar}`–`\label{pXvXT}`, Proposition `\label{miura}`) $\leftrightarrow$
  `chMomentumResidual_sq_density`, `negKdVPotential_constraint`, `negMKdV_vsq_conservation_iff`,
  `negKdVConservationResidual_eq_neg_two_mul_negKdVPotentialResidual`,
  `negKdVToNegMKdV_negMKdVToNegKdV`, `kdvMiuraMap_negKdVToNegMKdV_eq_negKdVPotential`,
  `kdvMiuraMap_eq_negKdVPotential_negMKdVToNegKdV`,
  `negKdVConservationResidual_negMKdVToNegKdV_of_isNegMKdV`,
  `negMKdVResidual_negKdVToNegMKdV_of_isNegKdV`.
* Section 3.1 (`\label{dpbar}`–`\label{vqform}`, Remark 3.1) $\leftrightarrow$
  `dpMomentumResidual_cube_density`, `kkLaxOperator_factorization`, `skLaxOperator_factorization`,
  `negKKConservationResidual_eq_neg_two_mul_negKKPotentialResidual`,
  `negKKConservationResidual_eq_zero_iff`, `novikovConservation_q_r`,
  `novikovHelmholtz_q_r`, `negSKPotentialVHat_eq_expanded`, `negSKConservation_of_potential`,
  `skMiuraMap_negSKModifiedField_eq_negSKPotentialVHat`.

## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2205_14767
private theorem deriv_fun_neg (f : ℝ → ℝ) (x : ℝ) : deriv (fun y ↦ -f y) x = -deriv f x := by
  change deriv (-f) x = -deriv f x; exact deriv.neg
private theorem hasDerivAt_fun_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x := hf.add hg
private theorem hasDerivAt_fun_neg {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ -f y) (-f') x := hf.neg
private theorem contDiffAt_partialT {n m : WithTop ℕ∞} {f : ℝ → ℝ → ℝ} {X T : ℝ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (X, T)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (Function.uncurry fun Y S ↦ deriv (fun S' ↦ f Y S') S) (X, T) := by
  have h1 := hf.fderiv_snd_apply hmn (1 : ℝ)
  change ContDiffAt ℝ m (fun r ↦ deriv (fun z ↦ Function.uncurry f (r.1, z)) r.2) (X, T)
  simpa only [fderiv_apply_one_eq_deriv] using h1
private theorem contDiffAt_partialX {n m : WithTop ℕ∞} {f : ℝ → ℝ → ℝ} {X T : ℝ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (X, T)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (Function.uncurry fun Y S ↦ deriv (fun Y' ↦ f Y' S) Y) (X, T) := by
  have hswap_fn : ContDiff ℝ n (fun q : ℝ × ℝ ↦ (q.2, q.1)) := contDiff_snd.prodMk contDiff_fst
  have hswap : ContDiffAt ℝ n (Function.uncurry fun S Y ↦ f Y S) (T, X) := by
    change ContDiffAt ℝ n ((Function.uncurry f) ∘ fun q : ℝ × ℝ ↦ (q.2, q.1)) (T, X)
    exact hf.comp (T, X) hswap_fn.contDiffAt
  have hd : ContDiffAt ℝ m (Function.uncurry fun S Y ↦ deriv (fun Y' ↦ f Y' S) Y) (T, X) :=
    contDiffAt_partialT hswap hmn
  have hswap_m : ContDiff ℝ m (fun q : ℝ × ℝ ↦ (q.2, q.1)) := contDiff_snd.prodMk contDiff_fst
  change ContDiffAt ℝ m
    ((Function.uncurry fun S Y ↦ deriv (fun Y' ↦ f Y' S) Y) ∘ fun q : ℝ × ℝ ↦ (q.2, q.1)) (X, T)
  exact hd.comp (X, T) hswap_m.contDiffAt
private theorem diffAt_X {n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ} {X T : ℝ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (X, T)) (hn : 1 ≤ n) :
    DifferentiableAt ℝ (fun Y ↦ f Y T) X := by
  change DifferentiableAt ℝ ((Function.uncurry f) ∘ fun Y ↦ (Y, T)) X
  exact ((hf.of_le hn).differentiableAt one_ne_zero).comp X
    (differentiableAt_id.prodMk (differentiableAt_const T))
private theorem diffAt_T {n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ} {X T : ℝ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (X, T)) (hn : 1 ≤ n) :
    DifferentiableAt ℝ (fun S ↦ f X S) T := by
  change DifferentiableAt ℝ ((Function.uncurry f) ∘ fun S ↦ (X, S)) T
  exact ((hf.of_le hn).differentiableAt one_ne_zero).comp T
    ((differentiableAt_const X).prodMk differentiableAt_id)
private theorem partial_comm {n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ} {X T : ℝ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (X, T)) (hn : 2 ≤ n) :
    deriv (fun S ↦ deriv (fun Y ↦ f Y S) X) T = deriv (fun Y ↦ deriv (fun S ↦ f Y S) T) X := by
  have h2 : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry f) (X, T) := by
    simpa using hf.of_le hn
  exact (deriv_deriv_comm h2).symm
private theorem hasDerivAt_fun_sub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y - g y) (f' - g') x := hf.sub hg
private theorem hasDerivAt_fun_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x := hf.mul hg
private theorem hasDerivAt_fun_inv {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hne : f x ≠ 0) :
    HasDerivAt (fun y ↦ (f y)⁻¹) (-f' / f x ^ 2) x := hf.inv hne
private theorem hasDerivAt_fun_div {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hne : g x ≠ 0) :
    HasDerivAt (fun y ↦ f y / g y) ((f' * g x - f x * g') / g x ^ 2) x := hf.div hg hne
private theorem hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ 2) (2 * f x * f') x := by
  have hfun : (fun y ↦ f y ^ 2) = fun y ↦ f y * f y := by ext y; ring
  rw [hfun]; convert hasDerivAt_fun_mul hf hf using 1; ring
private theorem hasDerivAt_cube {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ 3) (3 * f x ^ 2 * f') x := by
  have hfun : (fun y ↦ f y ^ 3) = fun y ↦ f y ^ 2 * f y := by ext y; ring
  rw [hfun]; convert hasDerivAt_fun_mul (hasDerivAt_sq hf) hf using 1; ring
private theorem hasDerivAt_fun_sum {ι : Type*} {s : Finset ι} {A : ι → ℝ → ℝ} {A' : ι → ℝ}
    {x : ℝ} (h : ∀ i ∈ s, HasDerivAt (A i) (A' i) x) :
    HasDerivAt (fun y ↦ ∑ i ∈ s, A i y) (∑ i ∈ s, A' i) x := by
  convert HasDerivAt.sum h using 1; ext y; simp

/-! ### Section 1: Helmholtz Momentum Operator and $N$-Peakon Superposition -/
/-- The 1D Helmholtz momentum operator $m(x) = (1 - D_x^2) u(x) = u(x) - u_{xx}(x)$. -/
noncomputable def helmholtzMomentum (u : ℝ → ℝ) (x : ℝ) : ℝ := u x - deriv (deriv u) x
/-- Pointwise evaluation of `helmholtzMomentum`. -/
@[simp, grind =] theorem helmholtzMomentum_def (u : ℝ → ℝ) (x : ℝ) :
    helmholtzMomentum u x = u x - deriv (deriv u) x := rfl
/-- The spacetime Helmholtz momentum density $m(x, t) = u(x, t) - u_{xx}(x, t)$. -/
noncomputable def spacetimeMomentum (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  helmholtzMomentum (fun y ↦ u y t) x
/-- Pointwise evaluation of `spacetimeMomentum`. -/
@[simp, grind =] theorem spacetimeMomentum_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spacetimeMomentum u x t = u x t - deriv (deriv (fun y ↦ u y t)) x := rfl
/-- The 1D Helmholtz momentum operator commutes with scalar multiplication. -/
theorem helmholtzMomentum_smul (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    helmholtzMomentum (fun y ↦ c * u y) x = c * helmholtzMomentum u x := by
  have h1 : deriv (fun y ↦ c * u y) = fun y ↦ c * deriv u y := by
    ext y; exact deriv_const_mul_field c
  simp only [helmholtzMomentum, h1, deriv_const_mul_field]; ring
/-- The 1D Helmholtz momentum operator commutes with negation. -/
theorem helmholtzMomentum_neg (u : ℝ → ℝ) (x : ℝ) :
    helmholtzMomentum (fun y ↦ -u y) x = -helmholtzMomentum u x := by
  simpa using helmholtzMomentum_smul (-1) u x
/-- The spacetime Helmholtz momentum density commutes with negation $u \mapsto -u$. -/
theorem spacetimeMomentum_neg (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spacetimeMomentum (fun y s ↦ -u y s) x t = -spacetimeMomentum u x t :=
  helmholtzMomentum_neg (fun y ↦ u y t) x
/-- The 1D Helmholtz momentum operator is additive on locally differentiable functions. -/
theorem helmholtzMomentum_add {u v : ℝ → ℝ} {x : ℝ}
    (hu : ∀ᶠ y in nhds x, DifferentiableAt ℝ u y) (hv : ∀ᶠ y in nhds x, DifferentiableAt ℝ v y)
    (hu2 : DifferentiableAt ℝ (deriv u) x) (hv2 : DifferentiableAt ℝ (deriv v) x) :
    helmholtzMomentum (fun y ↦ u y + v y) x = helmholtzMomentum u x + helmholtzMomentum v x := by
  have h1 : deriv (fun y ↦ u y + v y) =ᶠ[nhds x] fun y ↦ deriv u y + deriv v y := by
    filter_upwards [hu, hv] with y hyu hyv
    exact (hasDerivAt_fun_add hyu.hasDerivAt hyv.hasDerivAt).deriv
  have h2 : deriv (deriv (fun y ↦ u y + v y)) x = deriv (deriv u) x + deriv (deriv v) x := by
    rw [h1.deriv_eq]; exact (hasDerivAt_fun_add hu2.hasDerivAt hv2.hasDerivAt).deriv
  simp only [helmholtzMomentum, h2]; ring
/-- Single peakon kernel $\exp(-|x - q|)$ centered at position $q \in \mathbb{R}$. -/
noncomputable def peakonKernel (x q : ℝ) : ℝ := Real.exp (-|x - q|)
/-- Pointwise evaluation of `peakonKernel`. -/
@[simp, grind =] theorem peakonKernel_def (x q : ℝ) : peakonKernel x q = Real.exp (-|x - q|) := rfl
/-- The peakon kernel takes value $1$ at the peak $x = q$. -/
theorem peakonKernel_self (q : ℝ) : peakonKernel q q = 1 := by simp [peakonKernel]
/-- The peakon kernel is strictly positive everywhere. -/
theorem peakonKernel_pos (x q : ℝ) : 0 < peakonKernel x q := Real.exp_pos _
/-- The peakon kernel is symmetric in $x$ and $q$. -/
theorem peakonKernel_comm (x q : ℝ) : peakonKernel x q = peakonKernel q x := by
  simp [peakonKernel, abs_sub_comm]
/-- For $x > q$, the peakon kernel locally coincides with $\exp(q - x)$. -/
theorem peakonKernel_eventuallyEq_of_gt {x q : ℝ} (h : q < x) :
    (fun y ↦ peakonKernel y q) =ᶠ[nhds x] fun y ↦ Real.exp (q - y) := by
  filter_upwards [Ioi_mem_nhds h] with y hy; simp [peakonKernel, abs_of_pos (sub_pos.mpr hy)]
/-- For $x < q$, the peakon kernel locally coincides with $\exp(x - q)$. -/
theorem peakonKernel_eventuallyEq_of_lt {x q : ℝ} (h : x < q) :
    (fun y ↦ peakonKernel y q) =ᶠ[nhds x] fun y ↦ Real.exp (y - q) := by
  filter_upwards [Iio_mem_nhds h] with y hy; simp [peakonKernel, abs_of_neg (sub_neg.mpr hy)]
private theorem hasDerivAt_exp_sub_const (q y : ℝ) :
    HasDerivAt (fun z ↦ Real.exp (z - q)) (Real.exp (y - q)) y := by
  simpa using ((hasDerivAt_id' y).sub_const q).exp
private theorem hasDerivAt_exp_const_sub (q y : ℝ) :
    HasDerivAt (fun z ↦ Real.exp (q - z)) (-Real.exp (q - y)) y := by
  simpa using (hasDerivAt_fun_sub (hasDerivAt_const y q) (hasDerivAt_id' y)).exp
/-- For $x < q$, the peakon kernel has spatial derivative equal to `peakonKernel x q`. -/
theorem hasDerivAt_peakonKernel_of_lt {x q : ℝ} (h : x < q) :
    HasDerivAt (fun y ↦ peakonKernel y q) (peakonKernel x q) x := by
  have hd := (hasDerivAt_exp_sub_const q x).congr_of_eventuallyEq
    (peakonKernel_eventuallyEq_of_lt h)
  rwa [(peakonKernel_eventuallyEq_of_lt h).eq_of_nhds]
/-- For $q < x$, the peakon kernel has spatial derivative equal to `-peakonKernel x q`. -/
theorem hasDerivAt_peakonKernel_of_gt {x q : ℝ} (h : q < x) :
    HasDerivAt (fun y ↦ peakonKernel y q) (-peakonKernel x q) x := by
  have hd := (hasDerivAt_exp_const_sub q x).congr_of_eventuallyEq
    (peakonKernel_eventuallyEq_of_gt h)
  rwa [(peakonKernel_eventuallyEq_of_gt h).eq_of_nhds]
/-- Away from the peak $x \neq q$, the first derivative of the peakon kernel has derivative
`peakonKernel x q`. -/
theorem hasDerivAt_deriv_peakonKernel_of_ne {x q : ℝ} (hne : x ≠ q) :
    HasDerivAt (deriv (fun y ↦ peakonKernel y q)) (peakonKernel x q) x := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have heq : deriv (fun y ↦ peakonKernel y q) =ᶠ[nhds x] fun y ↦ peakonKernel y q := by
      filter_upwards [Iio_mem_nhds hlt] with y hy; exact (hasDerivAt_peakonKernel_of_lt hy).deriv
    exact (hasDerivAt_peakonKernel_of_lt hlt).congr_of_eventuallyEq heq
  · have heq : deriv (fun y ↦ peakonKernel y q) =ᶠ[nhds x] fun y ↦ -peakonKernel y q := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy; exact (hasDerivAt_peakonKernel_of_gt hy).deriv
    simpa using (hasDerivAt_peakonKernel_of_gt hgt).neg.congr_of_eventuallyEq heq
/-- Away from the peak $x \neq q$, the second derivative of the peakon kernel equals itself. -/
theorem deriv_deriv_peakonKernel_of_ne {x q : ℝ} (hne : x ≠ q) :
    deriv (deriv (fun y ↦ peakonKernel y q)) x = peakonKernel x q :=
  (hasDerivAt_deriv_peakonKernel_of_ne hne).deriv
/-- Away from the peak $x \neq q$, the 1D Helmholtz momentum of the peakon kernel vanishes. -/
theorem helmholtzMomentum_peakonKernel_of_ne {x q : ℝ} (hne : x ≠ q) :
    helmholtzMomentum (fun y ↦ peakonKernel y q) x = 0 := by
  rw [helmholtzMomentum_def, deriv_deriv_peakonKernel_of_ne hne, sub_self]
/-- The $N$-peakon velocity superposition $u(x, t) = \sum_{j=1}^N p_j(t) \exp(-|x - q_j(t)|)$. -/
noncomputable def peakonSuperposition {N : ℕ} (p q : Fin N → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑ j : Fin N, p j t * peakonKernel x (q j t)
/-- Pointwise evaluation of `peakonSuperposition`. -/
@[simp, grind =] theorem peakonSuperposition_def {N : ℕ} (p q : Fin N → ℝ → ℝ) (x t : ℝ) :
    peakonSuperposition p q x t = ∑ j : Fin N, p j t * peakonKernel x (q j t) := rfl
/-- Off all peaks ($x \neq q_j(t)$), the Helmholtz momentum of `peakonSuperposition` vanishes. -/
theorem spacetimeMomentum_peakonSuperposition_of_forall_ne {N : ℕ}
    (p q : Fin N → ℝ → ℝ) (x t : ℝ) (hne : ∀ j : Fin N, x ≠ q j t) :
    spacetimeMomentum (peakonSuperposition p q) x t = 0 := by
  have hnhds : ∀ᶠ y in nhds x, ∀ j : Fin N, y ≠ q j t :=
    Filter.eventually_all.mpr fun j ↦ isOpen_ne.mem_nhds (hne j)
  have hsum1 : deriv (fun y ↦ ∑ j : Fin N, p j t * peakonKernel y (q j t)) =ᶠ[nhds x]
      fun y ↦ ∑ j : Fin N, p j t * deriv (fun z ↦ peakonKernel z (q j t)) y := by
    filter_upwards [hnhds] with y hy
    refine (hasDerivAt_fun_sum fun j _ ↦ ?_).deriv
    rcases lt_or_gt_of_ne (hy j) with hlt | hgt
    · have h1 := hasDerivAt_peakonKernel_of_lt hlt; rw [h1.deriv]; exact h1.const_mul (p j t)
    · have h1 := hasDerivAt_peakonKernel_of_gt hgt; rw [h1.deriv]; exact h1.const_mul (p j t)
  have hsum2 : deriv (deriv (fun y ↦ ∑ j : Fin N, p j t * peakonKernel y (q j t))) x =
      ∑ j : Fin N, p j t * peakonKernel x (q j t) := by
    rw [hsum1.deriv_eq]
    exact (hasDerivAt_fun_sum fun j _ ↦
      (hasDerivAt_deriv_peakonKernel_of_ne (hne j)).const_mul (p j t)).deriv
  simp only [spacetimeMomentum_def, peakonSuperposition_def, hsum2, sub_self]

/-! ### Section 1: Modified Camassa–Holm (mCH) Equation -/
/-- The mCH nonlinear flux factor $f(x, t) = u(x, t)^2 - u_x(x, t)^2$. -/
noncomputable def mchFluxFactor (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t ^ 2 - deriv (fun y ↦ u y t) x ^ 2
/-- Pointwise evaluation of `mchFluxFactor`. -/
@[simp, grind =] theorem mchFluxFactor_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    mchFluxFactor u x t = u x t ^ 2 - deriv (fun y ↦ u y t) x ^ 2 := rfl
/-- Spatial derivative identity $f_x = 2 u_x m$ relating $f = u^2 - u_x^2$ to $m = u - u_{xx}$. -/
theorem deriv_mchFluxFactor (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (huxx : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) :
    deriv (fun y ↦ mchFluxFactor u y t) x =
      2 * deriv (fun y ↦ u y t) x * spacetimeMomentum u x t := by
  have hd := hasDerivAt_fun_sub (hasDerivAt_sq hux.hasDerivAt) (hasDerivAt_sq huxx.hasDerivAt)
  change deriv (fun y ↦ u y t ^ 2 - deriv (fun z ↦ u z t) y ^ 2) x = _
  rw [hd.deriv, spacetimeMomentum_def]; ring
/-- The expanded third-order residual of the modified Camassa–Holm (mCH) equation. -/
noncomputable def mchExpandedResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  let ut := deriv (fun s ↦ u x s) t
  let uxxt := deriv (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t
  let ux := deriv (fun y ↦ u y t) x
  let uxx := deriv (deriv (fun y ↦ u y t)) x
  let uxxx := deriv (deriv (deriv (fun y ↦ u y t))) x
  ut - uxxt + 3 * u x t ^ 2 * ux + 2 * ux * uxx ^ 2 + ux ^ 2 * uxxx -
    (ux ^ 3 + 4 * u x t * ux * uxx + u x t ^ 2 * uxxx)
/-- Definitional expansion of `mchExpandedResidual`. -/
theorem mchExpandedResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : mchExpandedResidual u x t =
      deriv (fun s ↦ u x s) t - deriv (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t +
        3 * u x t ^ 2 * deriv (fun y ↦ u y t) x +
        2 * deriv (fun y ↦ u y t) x * deriv (deriv (fun y ↦ u y t)) x ^ 2 +
        deriv (fun y ↦ u y t) x ^ 2 * deriv (deriv (deriv (fun y ↦ u y t))) x -
        (deriv (fun y ↦ u y t) x ^ 3 +
          4 * u x t * deriv (fun y ↦ u y t) x * deriv (deriv (fun y ↦ u y t)) x +
          u x t ^ 2 * deriv (deriv (deriv (fun y ↦ u y t))) x) := rfl
/-- The compact momentum conservation residual of the mCH equation: $m_t + (m (u^2 - u_x^2))_x$. -/
noncomputable def mchMomentumResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ spacetimeMomentum u x s) t +
    deriv (fun y ↦ spacetimeMomentum u y t * mchFluxFactor u y t) x
/-- Definitional expansion of `mchMomentumResidual`. -/
theorem mchMomentumResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : mchMomentumResidual u x t =
      deriv (fun s ↦ spacetimeMomentum u x s) t +
        deriv (fun y ↦ spacetimeMomentum u y t * mchFluxFactor u y t) x := rfl
/-- Exact equivalence between the expanded and momentum residuals of the mCH equation. -/
theorem mchExpandedResidual_eq_mchMomentumResidual (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hut : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (huxxt : DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t)
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (huxx : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (huxxx : DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x) :
    mchExpandedResidual u x t = mchMomentumResidual u x t := by
  have hmt : deriv (fun s ↦ spacetimeMomentum u x s) t =
      deriv (fun s ↦ u x s) t - deriv (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t :=
    (hasDerivAt_fun_sub hut.hasDerivAt huxxt.hasDerivAt).deriv
  have hmx : HasDerivAt (fun y ↦ spacetimeMomentum u y t)
      (deriv (fun y ↦ u y t) x - deriv (deriv (deriv (fun y ↦ u y t))) x) x :=
    hasDerivAt_fun_sub hux.hasDerivAt huxxx.hasDerivAt
  have hfx : HasDerivAt (fun y ↦ mchFluxFactor u y t)
      (2 * u x t * deriv (fun y ↦ u y t) x -
        2 * deriv (fun y ↦ u y t) x * deriv (deriv (fun y ↦ u y t)) x) x :=
    hasDerivAt_fun_sub (hasDerivAt_sq hux.hasDerivAt) (hasDerivAt_sq huxx.hasDerivAt)
  rw [mchMomentumResidual_def, hmt, (hasDerivAt_fun_mul hmx hfx).deriv, mchExpandedResidual_def,
    spacetimeMomentum_def, mchFluxFactor_def]; ring
/-- Predicate asserting that $u$ solves the expanded mCH equation on $\Omega$. -/
def IsMCHExpandedSolOn (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, mchExpandedResidual u p.1 p.2 = 0
/-- Predicate asserting that $u$ solves the momentum-form mCH equation on $\Omega$. -/
def IsMCHMomentumSolOn (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, mchMomentumResidual u p.1 p.2 = 0
/-- Equivalence of the expanded and momentum solution predicates for the mCH equation. -/
theorem isMCHExpandedSolOn_iff_isMCHMomentumSolOn (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ))
    (hut : ∀ p ∈ Ω, DifferentiableAt ℝ (fun s ↦ u p.1 s) p.2)
    (huxxt : ∀ p ∈ Ω, DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ u y s)) p.1) p.2)
    (hux : ∀ p ∈ Ω, DifferentiableAt ℝ (fun y ↦ u y p.2) p.1)
    (huxx : ∀ p ∈ Ω, DifferentiableAt ℝ (deriv (fun y ↦ u y p.2)) p.1)
    (huxxx : ∀ p ∈ Ω, DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y p.2))) p.1) :
    IsMCHExpandedSolOn u Ω ↔ IsMCHMomentumSolOn u Ω := by
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · rw [← mchExpandedResidual_eq_mchMomentumResidual u p.1 p.2 (hut p hp) (huxxt p hp)
      (hux p hp) (huxx p hp) (huxxx p hp)]; exact h p hp
  · rw [mchExpandedResidual_eq_mchMomentumResidual u p.1 p.2 (hut p hp) (huxxt p hp)
      (hux p hp) (huxx p hp) (huxxx p hp)]; exact h p hp

/-! ### Section 1: $b$-Family, Camassa–Holm, Degasperis–Procesi, and Novikov Equations -/
/-- The momentum residual of the $b$-family peakon equation $m_t + u m_x + b u_x m = 0$. -/
noncomputable def bFamilyMomentumResidual (b : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ spacetimeMomentum u x s) t + u x t * deriv (fun y ↦ spacetimeMomentum u y t) x +
    b * deriv (fun y ↦ u y t) x * spacetimeMomentum u x t
/-- Definitional expansion of `bFamilyMomentumResidual`. -/
theorem bFamilyMomentumResidual_def (b : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    bFamilyMomentumResidual b u x t = deriv (fun s ↦ spacetimeMomentum u x s) t +
        u x t * deriv (fun y ↦ spacetimeMomentum u y t) x +
        b * deriv (fun y ↦ u y t) x * spacetimeMomentum u x t := rfl
/-- The expanded third-order residual of the Camassa–Holm (CH) equation. -/
noncomputable def chExpandedResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t - deriv (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t +
    3 * u x t * deriv (fun y ↦ u y t) x -
    (2 * deriv (fun y ↦ u y t) x * deriv (deriv (fun y ↦ u y t)) x +
      u x t * deriv (deriv (deriv (fun y ↦ u y t))) x)
/-- Definitional expansion of `chExpandedResidual`. -/
theorem chExpandedResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : chExpandedResidual u x t =
      deriv (fun s ↦ u x s) t - deriv (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t +
        3 * u x t * deriv (fun y ↦ u y t) x -
        (2 * deriv (fun y ↦ u y t) x * deriv (deriv (fun y ↦ u y t)) x +
          u x t * deriv (deriv (deriv (fun y ↦ u y t))) x) := rfl
/-- The momentum residual of the Camassa–Holm (CH) equation ($b = 2$ in the $b$-family). -/
noncomputable def chMomentumResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  bFamilyMomentumResidual 2 u x t
/-- Definitional expansion of `chMomentumResidual`. -/
theorem chMomentumResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    chMomentumResidual u x t = bFamilyMomentumResidual 2 u x t := rfl
/-- Exact equivalence between the expanded and momentum residuals of the Camassa–Holm equation. -/
theorem chExpandedResidual_eq_chMomentumResidual (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hut : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (huxxt : DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t)
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (huxxx : DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x) :
    chExpandedResidual u x t = chMomentumResidual u x t := by
  have hmt : deriv (fun s ↦ spacetimeMomentum u x s) t =
      deriv (fun s ↦ u x s) t - deriv (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t :=
    (hasDerivAt_fun_sub hut.hasDerivAt huxxt.hasDerivAt).deriv
  have hmx : deriv (fun y ↦ spacetimeMomentum u y t) x =
      deriv (fun y ↦ u y t) x - deriv (deriv (deriv (fun y ↦ u y t))) x :=
    (hasDerivAt_fun_sub hux.hasDerivAt huxxx.hasDerivAt).deriv
  rw [chMomentumResidual_def, bFamilyMomentumResidual_def, hmt, hmx, chExpandedResidual_def,
    spacetimeMomentum_def]; ring
/-- The momentum residual of the Degasperis–Procesi (DP) equation ($b = 3$ in the $b$-family). -/
noncomputable def dpMomentumResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  bFamilyMomentumResidual 3 u x t
/-- The Degasperis–Procesi momentum residual is the $b = 3$ specialization of the $b$-family. -/
theorem dpMomentumResidual_eq_bFamilyMomentumResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    dpMomentumResidual u x t = bFamilyMomentumResidual 3 u x t := rfl
/-- The exact self-similar ramp velocity profile $u(x, t) = x / ((b + 1) t)$ for $b \neq -1$. -/
noncomputable def bFamilyRampProfile (b x t : ℝ) : ℝ := x / ((b + 1) * t)
/-- Pointwise evaluation of `bFamilyRampProfile`. -/
@[simp, grind =] theorem bFamilyRampProfile_def (b x t : ℝ) :
    bFamilyRampProfile b x t = x / ((b + 1) * t) := rfl
/-- The spacetime Helmholtz momentum density of the linear ramp profile equals the ramp profile. -/
theorem spacetimeMomentum_bFamilyRampProfile (b x t : ℝ) :
    spacetimeMomentum (bFamilyRampProfile b) x t = bFamilyRampProfile b x t := by
  have hd1 : deriv (fun y ↦ bFamilyRampProfile b y t) = fun _ ↦ 1 / ((b + 1) * t) := by
    ext y; simp [bFamilyRampProfile]
  rw [spacetimeMomentum, helmholtzMomentum, hd1, deriv_const, sub_zero]
/-- For $b \neq -1$ and $t \neq 0$, the ramp profile solves the $b$-family peakon equation. -/
theorem bFamilyMomentumResidual_bFamilyRampProfile {b x t : ℝ}
    (hb : b + 1 ≠ 0) (ht : t ≠ 0) :
    bFamilyMomentumResidual b (bFamilyRampProfile b) x t = 0 := by
  have h1 : (fun s ↦ spacetimeMomentum (bFamilyRampProfile b) x s) =
      fun s ↦ (x / (b + 1)) * s⁻¹ := by
    ext s
    rw [spacetimeMomentum_bFamilyRampProfile, bFamilyRampProfile_def, div_mul_eq_div_div,
      div_eq_mul_inv]
  have hdt : deriv (fun s ↦ spacetimeMomentum (bFamilyRampProfile b) x s) t =
      -(x / (b + 1)) * (t ^ 2)⁻¹ := by
    rw [h1]; have hd := (hasDerivAt_inv ht).const_mul (x / (b + 1)); rw [hd.deriv]; ring
  have hdx : deriv (fun y ↦ bFamilyRampProfile b y t) x = 1 / ((b + 1) * t) := by
    simp [bFamilyRampProfile]
  have hdmx : deriv (fun y ↦ spacetimeMomentum (bFamilyRampProfile b) y t) x =
      1 / ((b + 1) * t) := by simpa only [spacetimeMomentum_bFamilyRampProfile] using hdx
  rw [bFamilyMomentumResidual_def, hdt, hdmx, hdx, spacetimeMomentum_bFamilyRampProfile,
    bFamilyRampProfile_def]; field_simp; ring
/-- The expanded third-order residual of Novikov's cubic peakon equation. -/
noncomputable def novikovExpandedResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t - deriv (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t +
    4 * u x t ^ 2 * deriv (fun y ↦ u y t) x - (u x t ^ 2 * deriv (deriv (deriv (fun y ↦ u y t))) x +
      3 * u x t * deriv (fun y ↦ u y t) x * deriv (deriv (fun y ↦ u y t)) x)
/-- Definitional expansion of `novikovExpandedResidual`. -/
theorem novikovExpandedResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : novikovExpandedResidual u x t =
      deriv (fun s ↦ u x s) t - deriv (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t +
        4 * u x t ^ 2 * deriv (fun y ↦ u y t) x -
        (u x t ^ 2 * deriv (deriv (deriv (fun y ↦ u y t))) x +
          3 * u x t * deriv (fun y ↦ u y t) x * deriv (deriv (fun y ↦ u y t)) x) := rfl
/-- The compact momentum residual of Novikov's cubic peakon equation:
$m_t + u^2 m_x + 3 u u_x m$. -/
noncomputable def novikovMomentumResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ spacetimeMomentum u x s) t +
    u x t ^ 2 * deriv (fun y ↦ spacetimeMomentum u y t) x +
    3 * u x t * deriv (fun y ↦ u y t) x * spacetimeMomentum u x t
/-- Definitional expansion of `novikovMomentumResidual`. -/
theorem novikovMomentumResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : novikovMomentumResidual u x t =
      deriv (fun s ↦ spacetimeMomentum u x s) t +
        u x t ^ 2 * deriv (fun y ↦ spacetimeMomentum u y t) x +
        3 * u x t * deriv (fun y ↦ u y t) x * spacetimeMomentum u x t := rfl
/-- Exact equivalence between the expanded and momentum residuals of Novikov's equation. -/
theorem novikovExpandedResidual_eq_novikovMomentumResidual (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hut : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (huxxt : DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t)
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (huxxx : DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x) :
    novikovExpandedResidual u x t = novikovMomentumResidual u x t := by
  have hmt : deriv (fun s ↦ spacetimeMomentum u x s) t =
      deriv (fun s ↦ u x s) t - deriv (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t :=
    (hasDerivAt_fun_sub hut.hasDerivAt huxxt.hasDerivAt).deriv
  have hmx : deriv (fun y ↦ spacetimeMomentum u y t) x =
      deriv (fun y ↦ u y t) x - deriv (deriv (deriv (fun y ↦ u y t))) x :=
    (hasDerivAt_fun_sub hux.hasDerivAt huxxx.hasDerivAt).deriv
  rw [novikovMomentumResidual_def, hmt, hmx, novikovExpandedResidual_def, spacetimeMomentum_def]
  ring
/-- Novikov's equation is odd under the $\mathbb{Z}_2$ reflection symmetry $u \mapsto -u$. -/
@[simp] theorem novikovMomentumResidual_neg (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    novikovMomentumResidual (fun y s ↦ -u y s) x t = -novikovMomentumResidual u x t := by
  have hmt : deriv (fun s ↦ spacetimeMomentum (fun y r ↦ -u y r) x s) t =
      -deriv (fun s ↦ spacetimeMomentum u x s) t := by
    have hfun : (fun s ↦ spacetimeMomentum (fun y r ↦ -u y r) x s) =
        fun s ↦ -spacetimeMomentum u x s := by ext s; exact spacetimeMomentum_neg u x s
    rw [hfun, deriv_fun_neg]
  have hmx : deriv (fun y ↦ spacetimeMomentum (fun z r ↦ -u z r) y t) x =
      -deriv (fun y ↦ spacetimeMomentum u y t) x := by
    have hfun : (fun y ↦ spacetimeMomentum (fun z r ↦ -u z r) y t) =
        fun y ↦ -spacetimeMomentum u y t := by ext y; exact spacetimeMomentum_neg u y t
    rw [hfun, deriv_fun_neg]
  rw [novikovMomentumResidual_def, novikovMomentumResidual_def, hmt, hmx,
    deriv_fun_neg (fun y ↦ u y t) x, spacetimeMomentum_neg]; ring

/-! ### Section 1: Separable Power-Law Scaling Ansätze and Painlevé III / V Equations -/
/-- The separable scaling ansatz $u(x, t) = t^{-1/2} U(x)$ for cubic peakon equations. -/
noncomputable def cubicSeparableAnsatz (U : ℝ → ℝ) (x t : ℝ) : ℝ := t ^ (-(1 / 2 : ℝ)) * U x
/-- Pointwise evaluation of `cubicSeparableAnsatz`. -/
@[simp, grind =] theorem cubicSeparableAnsatz_def (U : ℝ → ℝ) (x t : ℝ) :
    cubicSeparableAnsatz U x t = t ^ (-(1 / 2 : ℝ)) * U x := rfl
/-- The spacetime Helmholtz momentum of the cubic separable ansatz factors as $t^{-1/2} M(x)$. -/
theorem spacetimeMomentum_cubicSeparableAnsatz (U : ℝ → ℝ) (x t : ℝ) :
    spacetimeMomentum (cubicSeparableAnsatz U) x t = t ^ (-(1 / 2 : ℝ)) * helmholtzMomentum U x :=
  helmholtzMomentum_smul (t ^ (-(1 / 2 : ℝ))) U x
/-- Under $u(x, t) = t^{-1/2} U(x)$ ($t > 0$), Novikov's residual factors as $t^{-3/2}$ times an
autonomous spatial ODE residual. -/
theorem novikovMomentumResidual_cubicSeparableAnsatz (U : ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    novikovMomentumResidual (cubicSeparableAnsatz U) x t = t ^ (-(3 / 2 : ℝ)) *
        (-(1 / 2 : ℝ) * helmholtzMomentum U x + U x ^ 2 * deriv (helmholtzMomentum U) x +
          3 * U x * deriv U x * helmholtzMomentum U x) := by
  have hmt : deriv (fun s ↦ spacetimeMomentum (cubicSeparableAnsatz U) x s) t =
      -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * helmholtzMomentum U x := by
    have hfun : (fun s ↦ spacetimeMomentum (cubicSeparableAnsatz U) x s) =
        fun s ↦ s ^ (-(1 / 2 : ℝ)) * helmholtzMomentum U x := by
      ext s; exact spacetimeMomentum_cubicSeparableAnsatz U x s
    rw [hfun]
    have hd := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht.ne')).mul_const
      (helmholtzMomentum U x)
    rw [hd.deriv]; congr 2; norm_num
  have hmx : deriv (fun y ↦ spacetimeMomentum (cubicSeparableAnsatz U) y t) x =
      t ^ (-(1 / 2 : ℝ)) * deriv (helmholtzMomentum U) x := by
    have hfun : (fun y ↦ spacetimeMomentum (cubicSeparableAnsatz U) y t) =
        fun y ↦ t ^ (-(1 / 2 : ℝ)) * helmholtzMomentum U y := by
      ext y; exact spacetimeMomentum_cubicSeparableAnsatz U y t
    rw [hfun, deriv_const_mul_field]
  have hux : deriv (fun y ↦ cubicSeparableAnsatz U y t) x = t ^ (-(1 / 2 : ℝ)) * deriv U x :=
    deriv_const_mul_field (t ^ (-(1 / 2 : ℝ)))
  have hpow : (t ^ (-(1 / 2 : ℝ))) ^ 3 = t ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast (t ^ (-(1 / 2 : ℝ))) 3, ← Real.rpow_mul ht.le]; norm_num
  rw [novikovMomentumResidual_def, hmt, hmx, hux, spacetimeMomentum_cubicSeparableAnsatz,
    cubicSeparableAnsatz_def]
  have halg : -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * helmholtzMomentum U x +
      (t ^ (-(1 / 2 : ℝ)) * U x) ^ 2 * (t ^ (-(1 / 2 : ℝ)) * deriv (helmholtzMomentum U) x) +
      3 * (t ^ (-(1 / 2 : ℝ)) * U x) * (t ^ (-(1 / 2 : ℝ)) * deriv U x) *
        (t ^ (-(1 / 2 : ℝ)) * helmholtzMomentum U x) =
      -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * helmholtzMomentum U x +
        (t ^ (-(1 / 2 : ℝ))) ^ 3 * (U x ^ 2 * deriv (helmholtzMomentum U) x +
          3 * U x * deriv U x * helmholtzMomentum U x) := by ring
  rw [halg, hpow]; ring
/-- The separable scaling ansatz $u(x, t) = t^{-1} U(x)$ for quadratic peakon equations. -/
noncomputable def quadraticSeparableAnsatz (U : ℝ → ℝ) (x t : ℝ) : ℝ := t⁻¹ * U x
/-- Pointwise evaluation of `quadraticSeparableAnsatz`. -/
@[simp, grind =] theorem quadraticSeparableAnsatz_def (U : ℝ → ℝ) (x t : ℝ) :
    quadraticSeparableAnsatz U x t = t⁻¹ * U x := rfl
/-- The spacetime Helmholtz momentum of the quadratic separable ansatz factors as $t^{-1} M(x)$. -/
theorem spacetimeMomentum_quadraticSeparableAnsatz (U : ℝ → ℝ) (x t : ℝ) :
    spacetimeMomentum (quadraticSeparableAnsatz U) x t = t⁻¹ * helmholtzMomentum U x :=
  helmholtzMomentum_smul t⁻¹ U x
/-- Under $u(x, t) = t^{-1} U(x)$ ($t \neq 0$), the $b$-family residual factors as $t^{-2}$ times
an autonomous spatial ODE residual. -/
theorem bFamilyMomentumResidual_quadraticSeparableAnsatz (b : ℝ) (U : ℝ → ℝ) (x : ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    bFamilyMomentumResidual b (quadraticSeparableAnsatz U) x t = (t ^ 2)⁻¹ *
        (-helmholtzMomentum U x + U x * deriv (helmholtzMomentum U) x +
          b * deriv U x * helmholtzMomentum U x) := by
  have hmt : deriv (fun s ↦ spacetimeMomentum (quadraticSeparableAnsatz U) x s) t =
      -(t ^ 2)⁻¹ * helmholtzMomentum U x := by
    have hfun : (fun s ↦ spacetimeMomentum (quadraticSeparableAnsatz U) x s) =
        fun s ↦ s⁻¹ * helmholtzMomentum U x := by
      ext s; exact spacetimeMomentum_quadraticSeparableAnsatz U x s
    rw [hfun]; exact ((hasDerivAt_inv ht).mul_const (helmholtzMomentum U x)).deriv
  have hmx : deriv (fun y ↦ spacetimeMomentum (quadraticSeparableAnsatz U) y t) x =
      t⁻¹ * deriv (helmholtzMomentum U) x := by
    have hfun : (fun y ↦ spacetimeMomentum (quadraticSeparableAnsatz U) y t) =
        fun y ↦ t⁻¹ * helmholtzMomentum U y := by
      ext y; exact spacetimeMomentum_quadraticSeparableAnsatz U y t
    rw [hfun, deriv_const_mul_field]
  have hux : deriv (fun y ↦ quadraticSeparableAnsatz U y t) x = t⁻¹ * deriv U x :=
    deriv_const_mul_field t⁻¹
  rw [bFamilyMomentumResidual_def, hmt, hmx, hux, spacetimeMomentum_quadraticSeparableAnsatz,
    quadraticSeparableAnsatz_def]; field_simp
/-- Right-hand side of the general four-parameter third Painlevé equation (Painlevé III). -/
noncomputable def painleveIIIRHS (αtilde βtilde γtilde δtilde : ℝ) (w : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  deriv w ζ ^ 2 / w ζ - deriv w ζ / ζ + (αtilde * w ζ ^ 2 + βtilde) / ζ +
    γtilde * w ζ ^ 3 + δtilde / w ζ
/-- Pointwise evaluation of `painleveIIIRHS`. -/
@[simp, grind =] theorem painleveIIIRHS_def (αtilde βtilde γtilde δtilde : ℝ) (w : ℝ → ℝ) (ζ : ℝ) :
    painleveIIIRHS αtilde βtilde γtilde δtilde w ζ =
      deriv w ζ ^ 2 / w ζ - deriv w ζ / ζ + (αtilde * w ζ ^ 2 + βtilde) / ζ +
        γtilde * w ζ ^ 3 + δtilde / w ζ := rfl
/-- Predicate asserting that $w : \mathbb{R} \to \mathbb{R}$ solves Painlevé III on $S$. -/
def IsPainleveIIISolOn (αtilde βtilde γtilde δtilde : ℝ) (w : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ζ ∈ S, ζ ≠ 0 ∧ w ζ ≠ 0 ∧ DifferentiableAt ℝ w ζ ∧ DifferentiableAt ℝ (deriv w) ζ ∧
    deriv (deriv w) ζ = painleveIIIRHS αtilde βtilde γtilde δtilde w ζ
/-- Unfolding characterization of `IsPainleveIIISolOn`. -/
theorem isPainleveIIISolOn_iff (αtilde βtilde γtilde δtilde : ℝ) (w : ℝ → ℝ) (S : Set ℝ) :
    IsPainleveIIISolOn αtilde βtilde γtilde δtilde w S ↔
      ∀ ζ ∈ S, ζ ≠ 0 ∧ w ζ ≠ 0 ∧ DifferentiableAt ℝ w ζ ∧ DifferentiableAt ℝ (deriv w) ζ ∧
        deriv (deriv w) ζ = painleveIIIRHS αtilde βtilde γtilde δtilde w ζ := Iff.rfl
/-- Right-hand side of the general four-parameter fifth Painlevé equation (Painlevé V). -/
noncomputable def painleveVRHS (αtilde βtilde γtilde δtilde : ℝ) (w : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  (1 / (2 * w ζ) + 1 / (w ζ - 1)) * deriv w ζ ^ 2 - deriv w ζ / ζ +
    (w ζ - 1) ^ 2 / ζ ^ 2 * (αtilde * w ζ + βtilde / w ζ) +
    γtilde * w ζ / ζ + δtilde * w ζ * (w ζ + 1) / (w ζ - 1)
/-- Pointwise evaluation of `painleveVRHS`. -/
@[simp, grind =] theorem painleveVRHS_def (αtilde βtilde γtilde δtilde : ℝ) (w : ℝ → ℝ) (ζ : ℝ) :
    painleveVRHS αtilde βtilde γtilde δtilde w ζ =
      (1 / (2 * w ζ) + 1 / (w ζ - 1)) * deriv w ζ ^ 2 - deriv w ζ / ζ +
        (w ζ - 1) ^ 2 / ζ ^ 2 * (αtilde * w ζ + βtilde / w ζ) +
        γtilde * w ζ / ζ + δtilde * w ζ * (w ζ + 1) / (w ζ - 1) := rfl
/-- Predicate asserting that $w : \mathbb{R} \to \mathbb{R}$ solves Painlevé V on $S$. -/
def IsPainleveVSolOn (αtilde βtilde γtilde δtilde : ℝ) (w : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ζ ∈ S, ζ ≠ 0 ∧ w ζ ≠ 0 ∧ w ζ ≠ 1 ∧ DifferentiableAt ℝ w ζ ∧ DifferentiableAt ℝ (deriv w) ζ ∧
    deriv (deriv w) ζ = painleveVRHS αtilde βtilde γtilde δtilde w ζ
/-- Unfolding characterization of `IsPainleveVSolOn`. -/
theorem isPainleveVSolOn_iff (αtilde βtilde γtilde δtilde : ℝ) (w : ℝ → ℝ) (S : Set ℝ) :
    IsPainleveVSolOn αtilde βtilde γtilde δtilde w S ↔
      ∀ ζ ∈ S, ζ ≠ 0 ∧ w ζ ≠ 0 ∧ w ζ ≠ 1 ∧ DifferentiableAt ℝ w ζ ∧
        DifferentiableAt ℝ (deriv w) ζ ∧
        deriv (deriv w) ζ = painleveVRHS αtilde βtilde γtilde δtilde w ζ := Iff.rfl

/-! ### Section 2.1: Reciprocal Transformations and Miura Map Between Negative Flows -/
/-- For $m = p^2$, the CH momentum balance $m_t + u m_x + 2 u_x m$ factors as
$2 p (p_t + (u p)_x)$. -/
theorem chMomentumResidual_sq_density (u p : ℝ → ℝ → ℝ) (x t : ℝ)
    (hpt : DifferentiableAt ℝ (fun s ↦ p x s) t) (hpx : DifferentiableAt ℝ (fun y ↦ p y t) x)
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x) :
    deriv (fun s ↦ p x s ^ 2) t + u x t * deriv (fun y ↦ p y t ^ 2) x +
        2 * deriv (fun y ↦ u y t) x * p x t ^ 2 =
      2 * p x t * (deriv (fun s ↦ p x s) t + deriv (fun y ↦ u y t * p y t) x) := by
  rw [(hasDerivAt_sq hpt.hasDerivAt).deriv, (hasDerivAt_sq hpx.hasDerivAt).deriv,
    (hasDerivAt_fun_mul hux.hasDerivAt hpx.hasDerivAt).deriv]; ring
/-- The KdV Schrödinger potential $V = -p_{XX} / (2 p) + (p_X^2 - 1) / (4 p^2)$. -/
noncomputable def negKdVPotential (p : ℝ → ℝ → ℝ) (X T : ℝ) : ℝ :=
  -deriv (deriv (fun Y ↦ p Y T)) X / (2 * p X T) +
    (deriv (fun Y ↦ p Y T) X ^ 2 - 1) / (4 * p X T ^ 2)
/-- Pointwise evaluation of `negKdVPotential`. -/
@[simp, grind =] theorem negKdVPotential_def (p : ℝ → ℝ → ℝ) (X T : ℝ) : negKdVPotential p X T =
      -deriv (deriv (fun Y ↦ p Y T)) X / (2 * p X T) +
        (deriv (fun Y ↦ p Y T) X ^ 2 - 1) / (4 * p X T ^ 2) := rfl
/-- The potential `negKdVPotential p X T` satisfies
$p p_{XX} - \tfrac{1}{2} p_X^2 + 2 V p^2 + \tfrac{1}{2} = 0$ whenever $p(X, T) \neq 0$. -/
theorem negKdVPotential_constraint (p : ℝ → ℝ → ℝ) (X T : ℝ) (hp : p X T ≠ 0) :
    p X T * deriv (deriv (fun Y ↦ p Y T)) X - 1 / 2 * deriv (fun Y ↦ p Y T) X ^ 2 +
        2 * negKdVPotential p X T * p X T ^ 2 + 1 / 2 = 0 := by
  rw [negKdVPotential_def]; field_simp; ring
/-- The potential-form conservation residual $V_T + p_X$ of the first negative KdV flow. -/
noncomputable def negKdVPotentialResidual (p : ℝ → ℝ → ℝ) (X T : ℝ) : ℝ :=
  deriv (fun S ↦ negKdVPotential p X S) T + deriv (fun Y ↦ p Y T) X
/-- Definitional expansion of `negKdVPotentialResidual`. -/
theorem negKdVPotentialResidual_def (p : ℝ → ℝ → ℝ) (X T : ℝ) : negKdVPotentialResidual p X T =
      deriv (fun S ↦ negKdVPotential p X S) T + deriv (fun Y ↦ p Y T) X := rfl
/-- The third-order conservation residual of the first negative KdV flow:
$\partial_T (p^{-1}) + \partial_X \big(p (\log p)_{XT} - p^2\big)$. -/
noncomputable def negKdVConservationResidual (p : ℝ → ℝ → ℝ) (X T : ℝ) : ℝ :=
  deriv (fun S ↦ (p X S)⁻¹) T +
    deriv (fun Y ↦ p Y T * deriv (fun S ↦ deriv (fun Z ↦ Real.log (p Z S)) Y) T - p Y T ^ 2) X
/-- Definitional expansion of `negKdVConservationResidual`. -/
theorem negKdVConservationResidual_def (p : ℝ → ℝ → ℝ) (X T : ℝ) :
    negKdVConservationResidual p X T = deriv (fun S ↦ (p X S)⁻¹) T +
      deriv (fun Y ↦ p Y T * deriv (fun S ↦ deriv (fun Z ↦ Real.log (p Z S)) Y) T - p Y T ^ 2) X :=
  rfl
private theorem negKdV_potential_time_identity (p : ℝ → ℝ → ℝ) (X T : ℝ) (hp : p X T ≠ 0)
    (hp2 : ContDiffAt ℝ 2 (Function.uncurry p) (X, T))
    (hpX2 : ContDiffAt ℝ 2 (Function.uncurry fun Y S ↦ deriv (fun Z ↦ p Z S) Y) (X, T)) :
    deriv (fun S ↦ (p X S)⁻¹) T +
        deriv (fun Y ↦ p Y T * deriv (fun S ↦ deriv (fun Z ↦ Real.log (p Z S)) Y) T) X =
      -2 * p X T * deriv (fun S ↦ negKdVPotential p X S) T := by
  let q : ℝ → ℝ → ℝ := fun Y S ↦ deriv (fun Z ↦ p Z S) Y
  have hq2 : ContDiffAt ℝ 2 (Function.uncurry q) (X, T) := hpX2
  have hev : ∀ᶠ r in nhds (X, T), ContDiffAt ℝ 2 (Function.uncurry p) r ∧
      ContDiffAt ℝ 2 (Function.uncurry q) r ∧ p r.1 r.2 ≠ 0 :=
    (hp2.eventually (by simp)).and
      ((hq2.eventually (by simp)).and (hp2.continuousAt.eventually_ne hp))
  rcases mem_nhds_prod_iff.mp hev with ⟨u, hu, w, hw, huw⟩
  rcases mem_nhds_iff.mp hu with ⟨u₀, hu₀u, hu₀o, hXu₀⟩
  rcases mem_nhds_iff.mp hw with ⟨w₀, hw₀w, hw₀o, hTw₀⟩
  have hlogT : ∀ Y ∈ u₀,
      p Y T * deriv (fun S ↦ deriv (fun Z ↦ Real.log (p Z S)) Y) T =
        deriv (fun S ↦ q Y S) T - q Y T * deriv (fun S ↦ p Y S) T / p Y T := by
    intro Y hY
    have hlog_ev : (fun S ↦ deriv (fun Z ↦ Real.log (p Z S)) Y) =ᶠ[nhds T]
        fun S ↦ q Y S / p Y S := by
      filter_upwards [hw₀o.mem_nhds hTw₀] with S hS
      obtain ⟨hpYS, _, hpneYS⟩ := @huw (Y, S) ⟨hu₀u hY, hw₀w hS⟩
      exact ((diffAt_X hpYS one_le_two).hasDerivAt.log hpneYS).deriv
    obtain ⟨hpYT, hqYT, hpneYT⟩ := @huw (Y, T) ⟨hu₀u hY, hw₀w hTw₀⟩
    have hdiv := (hasDerivAt_fun_div (diffAt_T hqYT one_le_two).hasDerivAt
      (diffAt_T hpYT one_le_two).hasDerivAt hpneYT).deriv
    rw [hlog_ev.deriv_eq, hdiv]; field_simp
  have hfunX : (fun Y ↦ p Y T * deriv (fun S ↦ deriv (fun Z ↦ Real.log (p Z S)) Y) T) =ᶠ[nhds X]
      fun Y ↦ deriv (fun S ↦ q Y S) T - q Y T * deriv (fun S ↦ p Y S) T / p Y T := by
    filter_upwards [hu₀o.mem_nhds hXu₀] with Y hY; exact hlogT Y hY
  have hqT1 : ContDiffAt ℝ 1 (Function.uncurry (fun Y S ↦ deriv (fun S' ↦ q Y S') S)) (X, T) :=
    contDiffAt_partialT hq2 (by norm_num)
  have hpT1 : ContDiffAt ℝ 1 (Function.uncurry (fun Y S ↦ deriv (fun S' ↦ p Y S') S)) (X, T) :=
    contDiffAt_partialT hp2 (by norm_num)
  have hdqTX : HasDerivAt (fun Y ↦ deriv (fun S ↦ q Y S) T)
      (deriv (fun S ↦ deriv (fun Y ↦ q Y S) X) T) X := by
    rw [partial_comm hq2 le_rfl]; exact (diffAt_X hqT1 le_rfl).hasDerivAt
  have hdpTX : HasDerivAt (fun Y ↦ deriv (fun S ↦ p Y S) T) (deriv (fun S ↦ q X S) T) X := by
    change HasDerivAt _ (deriv (fun S ↦ deriv (fun Y ↦ p Y S) X) T) X
    rw [partial_comm hp2 le_rfl]; exact (diffAt_X hpT1 le_rfl).hasDerivAt
  have hd_lhs2 := (hasDerivAt_fun_sub hdqTX (hasDerivAt_fun_div (hasDerivAt_fun_mul
    (diffAt_X hq2 one_le_two).hasDerivAt hdpTX)
    (diffAt_X hp2 one_le_two).hasDerivAt hp)).deriv
  have hd_inv := (hasDerivAt_fun_inv (diffAt_T hp2 one_le_two).hasDerivAt hp).deriv
  have hqX1 : ContDiffAt ℝ 1 (Function.uncurry (fun Y S ↦ deriv (fun Z ↦ q Z S) Y)) (X, T) :=
    contDiffAt_partialX hq2 (by norm_num)
  have hd_qXT : HasDerivAt (fun S ↦ deriv (deriv (fun Z ↦ p Z S)) X)
      (deriv (fun S ↦ deriv (fun Y ↦ q Y S) X) T) T := (diffAt_T hqX1 le_rfl).hasDerivAt
  have hd_pT : HasDerivAt (fun S ↦ p X S) (deriv (fun S ↦ p X S) T) T :=
    (diffAt_T hp2 one_le_two).hasDerivAt
  have hd_qT : HasDerivAt (fun S ↦ q X S) (deriv (fun S ↦ q X S) T) T :=
    (diffAt_T hq2 one_le_two).hasDerivAt
  have h2p : 2 * p X T ≠ 0 := mul_ne_zero two_ne_zero hp
  have h4p2 : 4 * p X T ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hp)
  have hd_V1 := hasDerivAt_fun_div (hasDerivAt_fun_neg hd_qXT) (hd_pT.const_mul 2) h2p
  have hd_V2 := hasDerivAt_fun_div ((hasDerivAt_sq hd_qT).sub_const 1)
    ((hasDerivAt_sq hd_pT).const_mul 4) h4p2
  have hd_VT : deriv (fun S ↦ negKdVPotential p X S) T = _ :=
    (hasDerivAt_fun_add hd_V1 hd_V2).deriv
  rw [hd_inv, hfunX.deriv_eq, hd_lhs2, hd_VT]
  dsimp only [q]
  change _ = -2 * p X T * _
  field_simp; ring
private theorem diffAt_negKdV_log_flux (p : ℝ → ℝ → ℝ) (X T : ℝ) (hp : p X T ≠ 0)
    (hp2 : ContDiffAt ℝ 2 (Function.uncurry p) (X, T))
    (hpX2 : ContDiffAt ℝ 2 (Function.uncurry fun Y S ↦ deriv (fun Z ↦ p Z S) Y) (X, T)) :
    DifferentiableAt ℝ
      (fun Y ↦ p Y T * deriv (fun S ↦ deriv (fun Z ↦ Real.log (p Z S)) Y) T) X := by
  let q : ℝ → ℝ → ℝ := fun Y S ↦ deriv (fun Z ↦ p Z S) Y
  have hq2 : ContDiffAt ℝ 2 (Function.uncurry q) (X, T) := hpX2
  have hev : ∀ᶠ r in nhds (X, T), ContDiffAt ℝ 2 (Function.uncurry p) r ∧
      ContDiffAt ℝ 2 (Function.uncurry q) r ∧ p r.1 r.2 ≠ 0 :=
    (hp2.eventually (by simp)).and
      ((hq2.eventually (by simp)).and (hp2.continuousAt.eventually_ne hp))
  rcases mem_nhds_prod_iff.mp hev with ⟨u, hu, w, hw, huw⟩
  rcases mem_nhds_iff.mp hu with ⟨u₀, hu₀u, hu₀o, hXu₀⟩
  rcases mem_nhds_iff.mp hw with ⟨w₀, hw₀w, hw₀o, hTw₀⟩
  have hfunX : (fun Y ↦ p Y T * deriv (fun S ↦ deriv (fun Z ↦ Real.log (p Z S)) Y) T) =ᶠ[nhds X]
      fun Y ↦ deriv (fun S ↦ q Y S) T - q Y T * deriv (fun S ↦ p Y S) T / p Y T := by
    filter_upwards [hu₀o.mem_nhds hXu₀] with Y hY
    have hlog_ev : (fun S ↦ deriv (fun Z ↦ Real.log (p Z S)) Y) =ᶠ[nhds T]
        fun S ↦ q Y S / p Y S := by
      filter_upwards [hw₀o.mem_nhds hTw₀] with S hS
      obtain ⟨hpYS, _, hpneYS⟩ := @huw (Y, S) ⟨hu₀u hY, hw₀w hS⟩
      exact ((diffAt_X hpYS one_le_two).hasDerivAt.log hpneYS).deriv
    obtain ⟨hpYT, hqYT, hpneYT⟩ := @huw (Y, T) ⟨hu₀u hY, hw₀w hTw₀⟩
    rw [hlog_ev.deriv_eq, (hasDerivAt_fun_div (diffAt_T hqYT one_le_two).hasDerivAt
      (diffAt_T hpYT one_le_two).hasDerivAt hpneYT).deriv]; field_simp
  have hqT1 := contDiffAt_partialT hq2 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hpT1 := contDiffAt_partialT hp2 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  exact ((diffAt_X hqT1 le_rfl).sub (((diffAt_X hq2 one_le_two).mul
    (diffAt_X hpT1 le_rfl)).div (diffAt_X hp2 one_le_two) hp)).congr_of_eventuallyEq hfunX
/-- Equivalence identity between the third-order negative KdV conservation law and
its potential form:
$\partial_T(p^{-1}) + \partial_X(p (\log p)_{XT} - p^2) = -2 p (V_T + p_X)$. -/
theorem negKdVConservationResidual_eq_neg_two_mul_negKdVPotentialResidual
    (p : ℝ → ℝ → ℝ) (X T : ℝ) (hp : p X T ≠ 0)
    (hp_reg : ContDiffAt ℝ 3 (Function.uncurry p) (X, T)) :
    negKdVConservationResidual p X T = -2 * p X T * negKdVPotentialResidual p X T := by
  have hp2 : ContDiffAt ℝ 2 (Function.uncurry p) (X, T) := hp_reg.of_le (by norm_num)
  have hpX2 : ContDiffAt ℝ 2 (fun r : ℝ × ℝ ↦ deriv (fun Y ↦ p Y r.2) r.1) (X, T) :=
    contDiffAt_partialX hp_reg (by norm_num)
  have hcore := negKdV_potential_time_identity p X T hp hp2 hpX2
  have hsub := (hasDerivAt_fun_sub (diffAt_negKdV_log_flux p X T hp hp2 hpX2).hasDerivAt
    (hasDerivAt_sq (diffAt_X hp2 one_le_two).hasDerivAt)).deriv
  rw [negKdVConservationResidual_def, hsub, negKdVPotentialResidual_def]; linarith
/-- For a $C^3$ field $p$ with $p(X, T) \neq 0$, the third-order negative KdV conservation law
$\partial_T(p^{-1}) + \partial_X(p (\log p)_{XT} - p^2) = 0$ holds iff $V_T + p_X = 0$. -/
theorem negKdVConservationResidual_eq_zero_iff (p : ℝ → ℝ → ℝ) (X T : ℝ) (hp : p X T ≠ 0)
    (hp_reg : ContDiffAt ℝ 3 (Function.uncurry p) (X, T)) :
    negKdVConservationResidual p X T = 0 ↔ negKdVPotentialResidual p X T = 0 := by
  rw [negKdVConservationResidual_eq_neg_two_mul_negKdVPotentialResidual p X T hp hp_reg,
    mul_eq_zero]
  have h2p : -2 * p X T ≠ 0 := mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hp
  exact ⟨fun h ↦ h.resolve_left h2p, fun h ↦ Or.inr h⟩
/-- The reciprocally transformed velocity field $u = v^{-1}(v_{XT} + 1)$ for negative mKdV. -/
noncomputable def negMKdVVelocity (v : ℝ → ℝ → ℝ) (X T : ℝ) : ℝ :=
  (v X T)⁻¹ * (deriv (fun Y ↦ deriv (fun S ↦ v Y S) T) X + 1)
/-- Pointwise evaluation of `negMKdVVelocity`. -/
@[simp, grind =] theorem negMKdVVelocity_def (v : ℝ → ℝ → ℝ) (X T : ℝ) :
    negMKdVVelocity v X T = (v X T)⁻¹ * (deriv (fun Y ↦ deriv (fun S ↦ v Y S) T) X + 1) := rfl
/-- The third-order residual $\partial_X (v^{-1}(v_{XT} + 1)) - 4 v v_T$ of negative mKdV. -/
noncomputable def negMKdVResidual (v : ℝ → ℝ → ℝ) (X T : ℝ) : ℝ :=
  deriv (fun Y ↦ negMKdVVelocity v Y T) X - 4 * v X T * deriv (fun S ↦ v X S) T
/-- Definitional expansion of `negMKdVResidual`. -/
theorem negMKdVResidual_def (v : ℝ → ℝ → ℝ) (X T : ℝ) : negMKdVResidual v X T =
      deriv (fun Y ↦ negMKdVVelocity v Y T) X - 4 * v X T * deriv (fun S ↦ v X S) T := rfl
/-- Equivalence between $\partial_T (v^2) = \tfrac{1}{2} u_X$ and `negMKdVResidual v X T = 0`. -/
theorem negMKdV_vsq_conservation_iff (v : ℝ → ℝ → ℝ) (X T : ℝ)
    (hvT : DifferentiableAt ℝ (fun S ↦ v X S) T) :
    deriv (fun S ↦ v X S ^ 2) T = 1 / 2 * deriv (fun Y ↦ negMKdVVelocity v Y T) X ↔
      negMKdVResidual v X T = 0 := by
  rw [(hasDerivAt_sq hvT.hasDerivAt).deriv, negMKdVResidual_def]
  constructor <;> intro h <;> linarith
/-- The standard KdV / Sawada–Kotera Miura map $V = v_X - v^2$. -/
noncomputable def kdvMiuraMap (v : ℝ → ℝ) (X : ℝ) : ℝ := deriv v X - v X ^ 2
/-- Pointwise evaluation of `kdvMiuraMap`. -/
@[simp, grind =] theorem kdvMiuraMap_def (v : ℝ → ℝ) (X : ℝ) :
    kdvMiuraMap v X = deriv v X - v X ^ 2 := rfl
/-- The forward Miura transformation $p = \tfrac{1}{2} v^{-1}(v_{XT} + 1) - v_T$. -/
noncomputable def negMKdVToNegKdV (v : ℝ → ℝ → ℝ) (X T : ℝ) : ℝ :=
  1 / 2 * (v X T)⁻¹ * (deriv (fun Y ↦ deriv (fun S ↦ v Y S) T) X + 1) - deriv (fun S ↦ v X S) T
/-- Pointwise evaluation of `negMKdVToNegKdV`. -/
@[simp, grind =] theorem negMKdVToNegKdV_def (v : ℝ → ℝ → ℝ) (X T : ℝ) : negMKdVToNegKdV v X T =
      1 / 2 * (v X T)⁻¹ * (deriv (fun Y ↦ deriv (fun S ↦ v Y S) T) X + 1) -
        deriv (fun S ↦ v X S) T := rfl
/-- The inverse Miura transformation $v = -\tfrac{1}{2} p^{-1}(p_X - 1)$. -/
noncomputable def negKdVToNegMKdV (p : ℝ → ℝ → ℝ) (X T : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (p X T)⁻¹ * (deriv (fun Y ↦ p Y T) X - 1)
/-- Pointwise evaluation of `negKdVToNegMKdV`. -/
@[simp, grind =] theorem negKdVToNegMKdV_def (p : ℝ → ℝ → ℝ) (X T : ℝ) :
    negKdVToNegMKdV p X T = -(1 / 2 : ℝ) * (p X T)⁻¹ * (deriv (fun Y ↦ p Y T) X - 1) := rfl
/-- Expression of the forward Miura map in terms of the velocity $u$: $p = \tfrac{1}{2} u - v_T$. -/
theorem negMKdVToNegKdV_eq_half_velocity_sub (v : ℝ → ℝ → ℝ) (X T : ℝ) :
    negMKdVToNegKdV v X T = 1 / 2 * negMKdVVelocity v X T - deriv (fun S ↦ v X S) T := by
  rw [negMKdVToNegKdV_def, negMKdVVelocity_def]; ring
/-- If $v$ solves the first negative mKdV flow, then $p_X = 2 v v_T - v_{XT}$. -/
theorem deriv_negMKdVToNegKdV_of_isNegMKdV (v : ℝ → ℝ → ℝ) (X T : ℝ)
    (huX : DifferentiableAt ℝ (fun Y ↦ negMKdVVelocity v Y T) X)
    (hvTX : DifferentiableAt ℝ (fun Y ↦ deriv (fun S ↦ v Y S) T) X)
    (hsol : negMKdVResidual v X T = 0) :
    deriv (fun Y ↦ negMKdVToNegKdV v Y T) X =
      2 * v X T * deriv (fun S ↦ v X S) T - deriv (fun Y ↦ deriv (fun S ↦ v Y S) T) X := by
  have hfun : (fun Y ↦ negMKdVToNegKdV v Y T) =
      fun Y ↦ 1 / 2 * negMKdVVelocity v Y T - deriv (fun S ↦ v Y S) T := by
    ext Y; exact negMKdVToNegKdV_eq_half_velocity_sub v Y T
  rw [hfun, (hasDerivAt_fun_sub (huX.hasDerivAt.const_mul (1 / 2 : ℝ)) hvTX.hasDerivAt).deriv]
  rw [negMKdVResidual_def] at hsol; linarith
/-- For any $v(X, T) \neq 0$, $p = \mathrm{negMKdVToNegKdV}(v)$ satisfies
$2 v p - 1 = v_{XT} - 2 v v_T$. -/
theorem two_mul_mul_negMKdVToNegKdV_sub_one (v : ℝ → ℝ → ℝ) (X T : ℝ) (hv : v X T ≠ 0) :
    2 * v X T * negMKdVToNegKdV v X T - 1 =
      deriv (fun Y ↦ deriv (fun S ↦ v Y S) T) X - 2 * v X T * deriv (fun S ↦ v X S) T := by
  rw [negMKdVToNegKdV_def]; field_simp; ring
/-- If $v(X, T) \neq 0$ solves the first negative mKdV flow and its Miura image $p$ is nonvanishing,
then $-\tfrac{1}{2} p^{-1}(p_X - 1) = v$. -/
theorem negKdVToNegMKdV_negMKdVToNegKdV (v : ℝ → ℝ → ℝ) (X T : ℝ)
    (hv : v X T ≠ 0) (hp : negMKdVToNegKdV v X T ≠ 0)
    (huX : DifferentiableAt ℝ (fun Y ↦ negMKdVVelocity v Y T) X)
    (hvTX : DifferentiableAt ℝ (fun Y ↦ deriv (fun S ↦ v Y S) T) X)
    (hsol : negMKdVResidual v X T = 0) :
    negKdVToNegMKdV (negMKdVToNegKdV v) X T = v X T := by
  have hpX := deriv_negMKdVToNegKdV_of_isNegMKdV v X T huX hvTX hsol
  have hvp := two_mul_mul_negMKdVToNegKdV_sub_one v X T hv
  have hrel : deriv (fun Y ↦ negMKdVToNegKdV v Y T) X - 1 =
      -2 * v X T * negMKdVToNegKdV v X T := by linarith
  rw [negKdVToNegMKdV_def, hrel]; field_simp
/-- Fundamental Miura potential identity: for any twice-differentiable $p(X, T) \neq 0$,
substituting $v = -\tfrac{1}{2} p^{-1}(p_X - 1)$ into $v_X - v^2$ yields `negKdVPotential p X T`. -/
theorem kdvMiuraMap_negKdVToNegMKdV_eq_negKdVPotential (p : ℝ → ℝ → ℝ) (X T : ℝ)
    (hp : p X T ≠ 0) (hpX : DifferentiableAt ℝ (fun Y ↦ p Y T) X)
    (hpXX : DifferentiableAt ℝ (deriv (fun Y ↦ p Y T)) X) :
    kdvMiuraMap (fun Y ↦ negKdVToNegMKdV p Y T) X = negKdVPotential p X T := by
  have hinv := hpX.hasDerivAt.inv hp; have hsub := hpXX.hasDerivAt.sub_const 1
  have hmul : HasDerivAt (fun Y ↦ negKdVToNegMKdV p Y T)
      (-(1 / 2 : ℝ) * ((-deriv (fun Y ↦ p Y T) X / (p X T ^ 2)) * (deriv (fun Y ↦ p Y T) X - 1) +
        (p X T)⁻¹ * deriv (deriv (fun Y ↦ p Y T)) X)) X := by
    have hfun : (fun Y ↦ negKdVToNegMKdV p Y T) =
        fun Y ↦ -(1 / 2 : ℝ) * ((p Y T)⁻¹ * (deriv (fun Z ↦ p Z T) Y - 1)) := by
      ext Y; rw [negKdVToNegMKdV_def]; ring
    rw [hfun]; exact (hasDerivAt_fun_mul hinv hsub).const_mul (-(1 / 2 : ℝ))
  rw [kdvMiuraMap_def, hmul.deriv, negKdVToNegMKdV_def, negKdVPotential_def]; field_simp; ring
/-- Time derivative of the Miura map $V = v_X - v^2$: $\partial_T V = v_{XT} - 2 v v_T$. -/
theorem deriv_kdvMiuraMap_T (v : ℝ → ℝ → ℝ) (X T : ℝ)
    (hvXT : DifferentiableAt ℝ (fun S ↦ deriv (fun Y ↦ v Y S) X) T)
    (hvT : DifferentiableAt ℝ (fun S ↦ v X S) T)
    (hcomm : deriv (fun S ↦ deriv (fun Y ↦ v Y S) X) T =
      deriv (fun Y ↦ deriv (fun S ↦ v Y S) T) X) :
    deriv (fun S ↦ kdvMiuraMap (fun Y ↦ v Y S) X) T =
      deriv (fun Y ↦ deriv (fun S ↦ v Y S) T) X - 2 * v X T * deriv (fun S ↦ v X S) T := by
  have hd := hasDerivAt_fun_sub hvXT.hasDerivAt (hasDerivAt_sq hvT.hasDerivAt)
  change deriv (fun S ↦ deriv (fun Y ↦ v Y S) X - v X S ^ 2) T = _; rw [hd.deriv, hcomm]
private theorem contDiffAt_negMKdVVelocity {m : WithTop ℕ∞} {v : ℝ → ℝ → ℝ} {X T : ℝ}
    (hv : v X T ≠ 0) (hv_reg : ContDiffAt ℝ (m + 2) (Function.uncurry v) (X, T)) :
    ContDiffAt ℝ m (Function.uncurry (negMKdVVelocity v)) (X, T) := by
  have hvT : ContDiffAt ℝ (m + 1) (Function.uncurry (fun Y S ↦ deriv (fun S' ↦ v Y S') S))
      (X, T) := contDiffAt_partialT hv_reg (by rw [add_assoc]; norm_num)
  have hvTX : ContDiffAt ℝ m
      (Function.uncurry fun Y S ↦ deriv (fun Y' ↦ deriv (fun S' ↦ v Y' S') S) Y) (X, T) :=
    contDiffAt_partialX hvT le_rfl
  exact ((hv_reg.of_le (le_self_add)).inv hv).mul (hvTX.add contDiffAt_const)
private theorem contDiffAt_negMKdVToNegKdV {m : WithTop ℕ∞} {v : ℝ → ℝ → ℝ} {X T : ℝ}
    (hv : v X T ≠ 0) (hv_reg : ContDiffAt ℝ (m + 2) (Function.uncurry v) (X, T)) :
    ContDiffAt ℝ m (Function.uncurry (negMKdVToNegKdV v)) (X, T) := by
  have hu := contDiffAt_negMKdVVelocity hv hv_reg
  have hvT : ContDiffAt ℝ m (Function.uncurry fun Y S ↦ deriv (fun S' ↦ v Y S') S) (X, T) :=
    (contDiffAt_partialT hv_reg (by rw [add_assoc]; norm_num : (m + 1) + 1 ≤ m + 2)).of_le
      le_self_add
  have hfun : Function.uncurry (negMKdVToNegKdV v) =
      fun r : ℝ × ℝ ↦ (1 / 2 : ℝ) * Function.uncurry (negMKdVVelocity v) r -
        deriv (fun S ↦ v r.1 S) r.2 := by
    ext ⟨Y, S⟩; exact negMKdVToNegKdV_eq_half_velocity_sub v Y S
  rw [hfun]; exact (contDiffAt_const.mul hu).sub hvT
/-- Proposition 2.1 (`\label{miura}`, Miura map consequence `\label{Vv}`): for any local $C^3$
solution $v$ of the first negative mKdV flow with $v(X, T) \neq 0$ and
$p(X, T) = \mathrm{negMKdVToNegKdV}(v)(X, T) \neq 0$, the KdV potential `negKdVPotential p X T`
equals the Miura map $v_X - v^2$. -/
theorem kdvMiuraMap_eq_negKdVPotential_negMKdVToNegKdV (v : ℝ → ℝ → ℝ) (X T : ℝ)
    (hv : v X T ≠ 0) (hp : negMKdVToNegKdV v X T ≠ 0)
    (hv_reg : ContDiffAt ℝ 3 (Function.uncurry v) (X, T))
    (hsol : ∀ᶠ r in nhds (X, T), negMKdVResidual v r.1 r.2 = 0) :
    kdvMiuraMap (fun Y ↦ v Y T) X = negKdVPotential (negMKdVToNegKdV v) X T := by
  have hu1 : ContDiffAt ℝ 1 (Function.uncurry (negMKdVVelocity v)) (X, T) :=
    contDiffAt_negMKdVVelocity hv (hv_reg.of_le (by norm_num))
  have hp1 : ContDiffAt ℝ 1 (Function.uncurry (negMKdVToNegKdV v)) (X, T) :=
    contDiffAt_negMKdVToNegKdV hv (hv_reg.of_le (by norm_num))
  have hvT2 := contDiffAt_partialT hv_reg (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hvTX1 := contDiffAt_partialX hvT2 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hev : ∀ᶠ Y in nhds X, v Y T ≠ 0 ∧ negMKdVToNegKdV v Y T ≠ 0 ∧
      DifferentiableAt ℝ (fun Z ↦ negMKdVVelocity v Z T) Y ∧
      DifferentiableAt ℝ (fun Z ↦ deriv (fun S ↦ v Z S) T) Y ∧ negMKdVResidual v Y T = 0 := by
    have h2d := (hv_reg.continuousAt.eventually_ne hv).and ((hp1.continuousAt.eventually_ne hp).and
      ((hu1.eventually (by simp)).and ((hvT2.eventually (by simp)).and hsol)))
    filter_upwards [(continuous_id'.prodMk continuous_const).continuousAt.eventually h2d] with Y hY
    exact ⟨hY.1, hY.2.1, diffAt_X hY.2.2.1 le_rfl, diffAt_X hY.2.2.2.1 one_le_two, hY.2.2.2.2⟩
  have hv_rec : (fun Y ↦ negKdVToNegMKdV (negMKdVToNegKdV v) Y T) =ᶠ[nhds X] fun Y ↦ v Y T := by
    filter_upwards [hev] with Y ⟨hvY, hpY, huY, hvTXY, hsolY⟩
    exact negKdVToNegMKdV_negMKdVToNegKdV v Y T hvY hpY huY hvTXY hsolY
  have hpX_ev : deriv (fun Y ↦ negMKdVToNegKdV v Y T) =ᶠ[nhds X]
      fun Y ↦ 2 * v Y T * deriv (fun S ↦ v Y S) T - deriv (fun Z ↦ deriv (fun S ↦ v Z S) T) Y := by
    filter_upwards [hev] with Y ⟨_, _, huY, hvTXY, hsolY⟩
    exact deriv_negMKdVToNegKdV_of_isNegMKdV v Y T huY hvTXY hsolY
  have hpXX : DifferentiableAt ℝ (deriv (fun Y ↦ negMKdVToNegKdV v Y T)) X :=
    (((diffAt_X hv_reg (by norm_num)).const_mul 2 |>.mul (diffAt_X hvT2 one_le_two)).sub
      (diffAt_X hvTX1 le_rfl)).congr_of_eventuallyEq hpX_ev
  have hmiura := kdvMiuraMap_negKdVToNegMKdV_eq_negKdVPotential (negMKdVToNegKdV v) X T hp
    (diffAt_X hp1 le_rfl) hpXX
  have hv_pt : negKdVToNegMKdV (negMKdVToNegKdV v) X T = v X T := hv_rec.self_of_nhds
  rw [kdvMiuraMap_def, ← hv_rec.deriv_eq, ← hv_pt, ← kdvMiuraMap_def, hmiura]
/-- Proposition 2.1 (`\label{miura}`, potential form `\label{VT}`): if $v$ is a local $C^3$
solution of the first negative mKdV flow with $v(X, T) \neq 0$ and
$p(X, T) = \mathrm{negMKdVToNegKdV}(v)(X, T) \neq 0$, then $p$ solves $V_T + p_X = 0$. -/
theorem negKdVPotentialResidual_negMKdVToNegKdV_of_isNegMKdV (v : ℝ → ℝ → ℝ) (X T : ℝ)
    (hv : v X T ≠ 0) (hp : negMKdVToNegKdV v X T ≠ 0)
    (hv_reg : ContDiffAt ℝ 3 (Function.uncurry v) (X, T))
    (hsol : ∀ᶠ r in nhds (X, T), negMKdVResidual v r.1 r.2 = 0) :
    negKdVPotentialResidual (negMKdVToNegKdV v) X T = 0 := by
  have hp1 : ContDiffAt ℝ 1 (Function.uncurry (negMKdVToNegKdV v)) (X, T) :=
    contDiffAt_negMKdVToNegKdV hv (hv_reg.of_le (by norm_num))
  have hu1 : ContDiffAt ℝ 1 (Function.uncurry (negMKdVVelocity v)) (X, T) :=
    contDiffAt_negMKdVVelocity hv (hv_reg.of_le (by norm_num))
  have hvT2 := contDiffAt_partialT hv_reg (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hvX2 := contDiffAt_partialX hv_reg (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have h2d := (hv_reg.eventually (by simp)).and
    ((hv_reg.continuousAt.eventually_ne hv).and ((hp1.continuousAt.eventually_ne hp).and hsol))
  rcases mem_nhds_prod_iff.mp h2d with ⟨u, hu, w, hw, huw⟩
  rcases mem_nhds_iff.mp hu with ⟨u₀, hu₀u, hu₀o, hXu₀⟩
  rcases mem_nhds_iff.mp hw with ⟨w₀, hw₀w, hw₀o, hTw₀⟩
  have hV : (fun S ↦ negKdVPotential (negMKdVToNegKdV v) X S) =ᶠ[nhds T]
      fun S ↦ kdvMiuraMap (fun Y ↦ v Y S) X := by
    filter_upwards [hw₀o.mem_nhds hTw₀] with S hS
    obtain ⟨hvXS, hvneXS, hpneXS, _⟩ := @huw (X, S) ⟨hu₀u hXu₀, hw₀w hS⟩
    have hsolXS : ∀ᶠ r in nhds (X, S), negMKdVResidual v r.1 r.2 = 0 := by
      filter_upwards [(hu₀o.prod hw₀o).mem_nhds ⟨hXu₀, hS⟩] with r hr
      exact (@huw r ⟨hu₀u hr.1, hw₀w hr.2⟩).2.2.2
    exact (kdvMiuraMap_eq_negKdVPotential_negMKdVToNegKdV v X S hvneXS hpneXS hvXS hsolXS).symm
  rw [negKdVPotentialResidual_def, hV.deriv_eq,
    deriv_kdvMiuraMap_T v X T (diffAt_T hvX2 one_le_two) (diffAt_T hv_reg (by norm_num))
      (partial_comm hv_reg (by norm_num)),
    deriv_negMKdVToNegKdV_of_isNegMKdV v X T (diffAt_X hu1 le_rfl) (diffAt_X hvT2 one_le_two)
      hsol.self_of_nhds]; ring
/-- Proposition 2.1 (`\label{miura}`, forward third-order PDE `\label{p3rd}`): if $v$ is a local
$C^4$ solution of the first negative mKdV flow with $v(X, T) \neq 0$ and
$p(X, T) = \mathrm{negMKdVToNegKdV}(v)(X, T) \neq 0$, then $p$ solves the third-order negative KdV
conservation PDE $\partial_T(p^{-1}) + \partial_X(p (\log p)_{XT} - p^2) = 0$. -/
theorem negKdVConservationResidual_negMKdVToNegKdV_of_isNegMKdV (v : ℝ → ℝ → ℝ) (X T : ℝ)
    (hv : v X T ≠ 0) (hp : negMKdVToNegKdV v X T ≠ 0)
    (hv_reg : ContDiffAt ℝ 4 (Function.uncurry v) (X, T))
    (hsol : ∀ᶠ r in nhds (X, T), negMKdVResidual v r.1 r.2 = 0) :
    negKdVConservationResidual (negMKdVToNegKdV v) X T = 0 := by
  set p := negMKdVToNegKdV v
  have hp2 : ContDiffAt ℝ 2 (Function.uncurry p) (X, T) :=
    contDiffAt_negMKdVToNegKdV hv (hv_reg.of_le (by norm_num))
  have hu2 : ContDiffAt ℝ 2 (Function.uncurry (negMKdVVelocity v)) (X, T) :=
    contDiffAt_negMKdVVelocity hv (hv_reg.of_le (by norm_num))
  have hvT3 := contDiffAt_partialT hv_reg (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)
  have hvTX2 := contDiffAt_partialX hvT3 (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hpX_ev : (Function.uncurry fun Y S ↦ deriv (fun Z ↦ p Z S) Y) =ᶠ[nhds (X, T)]
      fun r : ℝ × ℝ ↦ 2 * v r.1 r.2 * deriv (fun S ↦ v r.1 S) r.2 -
        deriv (fun Y ↦ deriv (fun S ↦ v Y S) r.2) r.1 := by
    filter_upwards [hu2.eventually (by simp), hvT3.eventually (by simp), hsol] with
      ⟨Y, S⟩ huYS hvT3YS hsolYS
    exact deriv_negMKdVToNegKdV_of_isNegMKdV v Y S (diffAt_X huYS one_le_two)
      (diffAt_X hvT3YS (by norm_num)) hsolYS
  have hpX2 : ContDiffAt ℝ 2 (Function.uncurry fun Y S ↦ deriv (fun Z ↦ p Z S) Y) (X, T) :=
    (((contDiffAt_const.mul (hv_reg.of_le (by norm_num))).mul (hvT3.of_le (by norm_num))).sub
      hvTX2).congr_of_eventuallyEq hpX_ev
  have hcore := negKdV_potential_time_identity p X T hp hp2 hpX2
  have hpot : negKdVPotentialResidual p X T = 0 :=
    negKdVPotentialResidual_negMKdVToNegKdV_of_isNegMKdV v X T hv hp
      (hv_reg.of_le (by norm_num)) hsol
  have hsub := (hasDerivAt_fun_sub (diffAt_negKdV_log_flux p X T hp hp2 hpX2).hasDerivAt
    (hasDerivAt_sq (diffAt_X hp2 one_le_two).hasDerivAt)).deriv
  rw [negKdVConservationResidual_def, hsub]
  rw [negKdVPotentialResidual_def] at hpot
  have hpot2 : 2 * p X T * (deriv (fun S ↦ negKdVPotential p X S) T + deriv (fun Y ↦ p Y T) X) =
      0 := by rw [hpot, mul_zero]
  linarith
private theorem contDiffAt_negKdVToNegMKdV {p : ℝ → ℝ → ℝ} {X T : ℝ}
    (hp : p X T ≠ 0) (hp_reg : ContDiffAt ℝ 3 (Function.uncurry p) (X, T)) :
    ContDiffAt ℝ 2 (Function.uncurry (negKdVToNegMKdV p)) (X, T) := by
  have hpX2 := contDiffAt_partialX hp_reg (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  exact (contDiffAt_const.mul ((hp_reg.of_le (by norm_num)).inv hp)).mul
    (hpX2.sub contDiffAt_const)
/-- Converse recovery identity (`\label{vpXT}`–`\label{pv}`): if $p$ is a local $C^3$ solution of
$V_T + p_X = 0$ with $p(X, T) \neq 0$ and $v(X, T) = -\tfrac{1}{2} p^{-1}(p_X - 1) \neq 0$, then
$p = \tfrac{1}{2} v^{-1}(v_{XT} + 1) - v_T$ at $(X, T)$. -/
theorem negMKdVToNegKdV_negKdVToNegMKdV (p : ℝ → ℝ → ℝ) (X T : ℝ)
    (hp : p X T ≠ 0) (hv : negKdVToNegMKdV p X T ≠ 0)
    (hp_reg : ContDiffAt ℝ 3 (Function.uncurry p) (X, T))
    (hsol : negKdVPotentialResidual p X T = 0) :
    negMKdVToNegKdV (negKdVToNegMKdV p) X T = p X T := by
  have hv2 : ContDiffAt ℝ 2 (Function.uncurry (negKdVToNegMKdV p)) (X, T) :=
    contDiffAt_negKdVToNegMKdV hp hp_reg
  have hvX1 := contDiffAt_partialX hv2 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hV : (fun S ↦ negKdVPotential p X S) =ᶠ[nhds T]
      fun S ↦ kdvMiuraMap (fun Y ↦ negKdVToNegMKdV p Y S) X := by
    have hev := (hp_reg.eventually (by simp)).and (hp_reg.continuousAt.eventually_ne hp)
    filter_upwards [(continuous_const.prodMk continuous_id').continuousAt.eventually hev] with S
      ⟨hpS, hpne⟩
    have hpX2S := contDiffAt_partialX hpS (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    have hdiff2 : DifferentiableAt ℝ (deriv (fun Y ↦ p Y S)) X :=
      diffAt_X (f := fun Y S' ↦ deriv (fun Y' ↦ p Y' S') Y) hpX2S one_le_two
    exact (kdvMiuraMap_negKdVToNegMKdV_eq_negKdVPotential p X S hpne
      (diffAt_X hpS (by norm_num)) hdiff2).symm
  have hVT : deriv (fun S ↦ negKdVPotential p X S) T =
      deriv (fun Y ↦ deriv (fun S ↦ negKdVToNegMKdV p Y S) T) X -
        2 * negKdVToNegMKdV p X T * deriv (fun S ↦ negKdVToNegMKdV p X S) T := by
    rw [hV.deriv_eq]
    exact deriv_kdvMiuraMap_T (negKdVToNegMKdV p) X T (diffAt_T hvX1 le_rfl)
      (diffAt_T hv2 one_le_two) (partial_comm hv2 le_rfl)
  rw [negKdVPotentialResidual_def, hVT] at hsol
  have hvdef : 2 * p X T * negKdVToNegMKdV p X T = 1 - deriv (fun Y ↦ p Y T) X := by
    rw [negKdVToNegMKdV_def]; field_simp; ring
  have hvXT_eq : deriv (fun Y ↦ deriv (fun S ↦ negKdVToNegMKdV p Y S) T) X + 1 =
      2 * negKdVToNegMKdV p X T * (p X T + deriv (fun S ↦ negKdVToNegMKdV p X S) T) := by linarith
  rw [negMKdVToNegKdV_def, hvXT_eq]; field_simp; ring
/-- Proposition 2.1 (`\label{miura}`, converse from potential form `\label{VT}`): if $p$ is a local
$C^3$ solution of $V_T + p_X = 0$ with $p(X, T) \neq 0$ and
$v(X, T) = -\tfrac{1}{2} p^{-1}(p_X - 1) \neq 0$, then $v$ satisfies the first negative mKdV PDE
$\partial_X(v^{-1}(v_{XT} + 1)) = 4 v v_T$. -/
theorem negMKdVResidual_negKdVToNegMKdV_of_isNegKdVPotential (p : ℝ → ℝ → ℝ) (X T : ℝ)
    (hp : p X T ≠ 0) (hv : negKdVToNegMKdV p X T ≠ 0)
    (hp_reg : ContDiffAt ℝ 3 (Function.uncurry p) (X, T))
    (hsol : ∀ᶠ Y in nhds X, negKdVPotentialResidual p Y T = 0) :
    negMKdVResidual (negKdVToNegMKdV p) X T = 0 := by
  let v := negKdVToNegMKdV p
  have hv2 : ContDiffAt ℝ 2 (Function.uncurry v) (X, T) := contDiffAt_negKdVToNegMKdV hp hp_reg
  have hvX1 := contDiffAt_partialX hv2 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hvT1 := contDiffAt_partialT hv2 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hpv : (fun Y ↦ negMKdVVelocity v Y T) =ᶠ[nhds X]
      fun Y ↦ 2 * (p Y T + deriv (fun S ↦ v Y S) T) := by
    have hev2d := (hp_reg.eventually (by simp)).and
      ((hp_reg.continuousAt.eventually_ne hp).and (hv2.continuousAt.eventually_ne hv))
    filter_upwards [(continuous_id'.prodMk continuous_const).continuousAt.eventually hev2d, hsol]
      with Y ⟨hpY, hpneY, hvneY⟩ hsolY
    have hrec := negMKdVToNegKdV_negKdVToNegMKdV p Y T hpneY hvneY hpY hsolY
    rw [negMKdVToNegKdV_eq_half_velocity_sub] at hrec; linarith
  have hV : (fun S ↦ negKdVPotential p X S) =ᶠ[nhds T] fun S ↦ kdvMiuraMap (fun Y ↦ v Y S) X := by
    have hev := (hp_reg.eventually (by simp)).and (hp_reg.continuousAt.eventually_ne hp)
    filter_upwards [(continuous_const.prodMk continuous_id').continuousAt.eventually hev] with S
      ⟨hpS, hpne⟩
    have hpX2S := contDiffAt_partialX hpS (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    have hdiff2 : DifferentiableAt ℝ (deriv (fun Y ↦ p Y S)) X :=
      diffAt_X (f := fun Y S' ↦ deriv (fun Y' ↦ p Y' S') Y) hpX2S one_le_two
    exact (kdvMiuraMap_negKdVToNegMKdV_eq_negKdVPotential p X S hpne
      (diffAt_X hpS (by norm_num)) hdiff2).symm
  have hVT : deriv (fun S ↦ negKdVPotential p X S) T =
      deriv (fun Y ↦ deriv (fun S ↦ v Y S) T) X - 2 * v X T * deriv (fun S ↦ v X S) T := by
    rw [hV.deriv_eq]
    exact deriv_kdvMiuraMap_T v X T (diffAt_T hvX1 le_rfl) (diffAt_T hv2 one_le_two)
      (partial_comm hv2 le_rfl)
  have hsolX := hsol.self_of_nhds
  rw [negKdVPotentialResidual_def, hVT] at hsolX
  have huX : deriv (fun Y ↦ negMKdVVelocity v Y T) X =
      2 * (deriv (fun Y ↦ p Y T) X + deriv (fun Y ↦ deriv (fun S ↦ v Y S) T) X) := by
    rw [hpv.deriv_eq]
    exact ((hasDerivAt_fun_add (diffAt_X hp_reg (by norm_num)).hasDerivAt
      (diffAt_X hvT1 le_rfl).hasDerivAt).const_mul 2).deriv
  rw [negMKdVResidual_def, huX]; linarith
/-- Proposition 2.1 (`\label{miura}`, converse from third-order PDE `\label{p3rd}`): if $p$ is a
local $C^3$ solution of $\partial_T(p^{-1}) + \partial_X(p (\log p)_{XT} - p^2) = 0$ with
$p(X, T) \neq 0$ and $v(X, T) = -\tfrac{1}{2} p^{-1}(p_X - 1) \neq 0$, then $v$ satisfies the first
negative mKdV PDE $\partial_X(v^{-1}(v_{XT} + 1)) = 4 v v_T$. -/
theorem negMKdVResidual_negKdVToNegMKdV_of_isNegKdV (p : ℝ → ℝ → ℝ) (X T : ℝ)
    (hp : p X T ≠ 0) (hv : negKdVToNegMKdV p X T ≠ 0)
    (hp_reg : ContDiffAt ℝ 3 (Function.uncurry p) (X, T))
    (hsol : ∀ᶠ Y in nhds X, negKdVConservationResidual p Y T = 0) :
    negMKdVResidual (negKdVToNegMKdV p) X T = 0 := by
  have hpot : ∀ᶠ Y in nhds X, negKdVPotentialResidual p Y T = 0 := by
    have hev := (hp_reg.eventually (by simp)).and (hp_reg.continuousAt.eventually_ne hp)
    filter_upwards [(continuous_id'.prodMk continuous_const).continuousAt.eventually hev, hsol] with
      Y ⟨hpY, hpneY⟩ hsolY
    exact (negKdVConservationResidual_eq_zero_iff p Y T hpneY hpY).mp hsolY
  exact negMKdVResidual_negKdVToNegMKdV_of_isNegKdVPotential p X T hp hv hp_reg hpot

/-! ### Section 3.1: Negative Kaup–Kupershmidt and Sawada–Kotera Flows -/
/-- For $m = p^3$, the DP momentum balance $m_t + u m_x + 3 u_x m$ factors as
$3 p^2 (p_t + (u p)_x)$. -/
theorem dpMomentumResidual_cube_density (u p : ℝ → ℝ → ℝ) (x t : ℝ)
    (hpt : DifferentiableAt ℝ (fun s ↦ p x s) t) (hpx : DifferentiableAt ℝ (fun y ↦ p y t) x)
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x) :
    deriv (fun s ↦ p x s ^ 3) t + u x t * deriv (fun y ↦ p y t ^ 3) x +
        3 * deriv (fun y ↦ u y t) x * p x t ^ 3 =
      3 * p x t ^ 2 * (deriv (fun s ↦ p x s) t + deriv (fun y ↦ u y t * p y t) x) := by
  rw [(hasDerivAt_cube hpt.hasDerivAt).deriv, (hasDerivAt_cube hpx.hasDerivAt).deriv,
    (hasDerivAt_fun_mul hux.hasDerivAt hpx.hasDerivAt).deriv]; ring
/-- The Kaup–Kupershmidt Miura map $V = -\tfrac{1}{2} v_X - \tfrac{1}{4} v^2$. -/
noncomputable def kkMiuraMap (v : ℝ → ℝ) (X : ℝ) : ℝ := -(1 / 2 : ℝ) * deriv v X - 1 / 4 * v X ^ 2
/-- Pointwise evaluation of `kkMiuraMap`. -/
@[simp, grind =] theorem kkMiuraMap_def (v : ℝ → ℝ) (X : ℝ) :
    kkMiuraMap v X = -(1 / 2 : ℝ) * deriv v X - 1 / 4 * v X ^ 2 := rfl
/-- The Sawada–Kotera Miura map $\hat{V} = v_X - v^2$. -/
noncomputable def skMiuraMap (v : ℝ → ℝ) (X : ℝ) : ℝ := deriv v X - v X ^ 2
/-- Pointwise evaluation of `skMiuraMap`. -/
@[simp, grind =] theorem skMiuraMap_def (v : ℝ → ℝ) (X : ℝ) :
    skMiuraMap v X = deriv v X - v X ^ 2 := rfl
/-- Linear relation $V = \tfrac{1}{4} \hat{V} - \tfrac{3}{4} v_X$ between KK and SK Miura maps. -/
theorem kkMiuraMap_eq_quarter_skMiuraMap_sub (v : ℝ → ℝ) (X : ℝ) :
    kkMiuraMap v X = 1 / 4 * skMiuraMap v X - 3 / 4 * deriv v X := by
  rw [kkMiuraMap_def, skMiuraMap_def]; ring
/-- Action of the factored Kaup–Kupershmidt Lax operator $(D_X + v) D_X (D_X - v)$ on $\psi$. -/
noncomputable def kkLaxFactoredOp (v ψ : ℝ → ℝ) (X : ℝ) : ℝ :=
  deriv (deriv (fun Y ↦ deriv ψ Y - v Y * ψ Y)) X + v X * deriv (fun Y ↦ deriv ψ Y - v Y * ψ Y) X
/-- Definitional expansion of `kkLaxFactoredOp`. -/
theorem kkLaxFactoredOp_def (v ψ : ℝ → ℝ) (X : ℝ) : kkLaxFactoredOp v ψ X =
      deriv (deriv (fun Y ↦ deriv ψ Y - v Y * ψ Y)) X +
        v X * deriv (fun Y ↦ deriv ψ Y - v Y * ψ Y) X := rfl
/-- Action of the expanded Kaup–Kupershmidt Lax operator $D_X^3 + 4 V D_X + 2 V_X$ on $\psi$. -/
noncomputable def kkLaxExpandedOp (V ψ : ℝ → ℝ) (X : ℝ) : ℝ :=
  deriv (deriv (deriv ψ)) X + 4 * V X * deriv ψ X + 2 * deriv V X * ψ X
/-- Definitional expansion of `kkLaxExpandedOp`. -/
theorem kkLaxExpandedOp_def (V ψ : ℝ → ℝ) (X : ℝ) : kkLaxExpandedOp V ψ X =
      deriv (deriv (deriv ψ)) X + 4 * V X * deriv ψ X + 2 * deriv V X * ψ X := rfl
/-- Third-order Kaup–Kupershmidt Lax operator factorization:
$(D_X + v) D_X (D_X - v) \psi = (D_X^3 + 4 V D_X + 2 V_X) \psi$ for $V = \mathrm{kkMiuraMap}(v)$. -/
theorem kkLaxOperator_factorization (v ψ : ℝ → ℝ) (X : ℝ)
    (hv1 : ∀ᶠ Y in nhds X, DifferentiableAt ℝ v Y) (hv2 : DifferentiableAt ℝ (deriv v) X)
    (hψ1 : ∀ᶠ Y in nhds X, DifferentiableAt ℝ ψ Y)
    (hψ2 : ∀ᶠ Y in nhds X, DifferentiableAt ℝ (deriv ψ) Y)
    (hψ3 : DifferentiableAt ℝ (deriv (deriv ψ)) X) :
    kkLaxFactoredOp v ψ X = kkLaxExpandedOp (kkMiuraMap v) ψ X := by
  have hvX : DifferentiableAt ℝ v X := hv1.self_of_nhds
  have hψX : DifferentiableAt ℝ ψ X := hψ1.self_of_nhds
  have hψ2X : DifferentiableAt ℝ (deriv ψ) X := hψ2.self_of_nhds
  have hd1 : deriv (fun Y ↦ deriv ψ Y - v Y * ψ Y) =ᶠ[nhds X]
      fun Y ↦ deriv (deriv ψ) Y - (deriv v Y * ψ Y + v Y * deriv ψ Y) := by
    filter_upwards [hv1, hψ1, hψ2] with Y hvy hψy hψ2y
    exact (hasDerivAt_fun_sub hψ2y.hasDerivAt
      (hasDerivAt_fun_mul hvy.hasDerivAt hψy.hasDerivAt)).deriv
  have hd2X : deriv (deriv (fun Y ↦ deriv ψ Y - v Y * ψ Y)) X = deriv (deriv (deriv ψ)) X -
        ((deriv (deriv v) X * ψ X + deriv v X * deriv ψ X) +
          (deriv v X * deriv ψ X + v X * deriv (deriv ψ) X)) := by
    rw [hd1.deriv_eq]
    exact (hasDerivAt_fun_sub hψ3.hasDerivAt
      (hasDerivAt_fun_add (hasDerivAt_fun_mul hv2.hasDerivAt hψX.hasDerivAt)
        (hasDerivAt_fun_mul hvX.hasDerivAt hψ2X.hasDerivAt))).deriv
  have hdV : deriv (kkMiuraMap v) X =
      -(1 / 2 : ℝ) * deriv (deriv v) X - 1 / 2 * v X * deriv v X := by
    have h12 := hasDerivAt_fun_sub (hv2.hasDerivAt.const_mul (-(1 / 2 : ℝ)))
      ((hasDerivAt_sq hvX.hasDerivAt).const_mul (1 / 4 : ℝ))
    change deriv (fun Y ↦ -(1 / 2 : ℝ) * deriv v Y - 1 / 4 * v Y ^ 2) X = _
    rw [h12.deriv]; ring
  rw [kkLaxFactoredOp_def, hd2X, hd1.self_of_nhds, kkLaxExpandedOp_def, kkMiuraMap_def, hdV]; ring
/-- Action of the factored Sawada–Kotera Lax operator $(D_X - v)(D_X + v) D_X$ on $\psi$. -/
noncomputable def skLaxFactoredOp (v ψ : ℝ → ℝ) (X : ℝ) : ℝ :=
  deriv (fun Y ↦ deriv (deriv ψ) Y + v Y * deriv ψ Y) X -
    v X * (deriv (deriv ψ) X + v X * deriv ψ X)
/-- Definitional expansion of `skLaxFactoredOp`. -/
theorem skLaxFactoredOp_def (v ψ : ℝ → ℝ) (X : ℝ) : skLaxFactoredOp v ψ X =
      deriv (fun Y ↦ deriv (deriv ψ) Y + v Y * deriv ψ Y) X -
        v X * (deriv (deriv ψ) X + v X * deriv ψ X) := rfl
/-- Action of the expanded Sawada–Kotera Lax operator $D_X^3 + \hat{V} D_X$ on $\psi$. -/
noncomputable def skLaxExpandedOp (Vhat ψ : ℝ → ℝ) (X : ℝ) : ℝ :=
  deriv (deriv (deriv ψ)) X + Vhat X * deriv ψ X
/-- Definitional expansion of `skLaxExpandedOp`. -/
theorem skLaxExpandedOp_def (Vhat ψ : ℝ → ℝ) (X : ℝ) :
    skLaxExpandedOp Vhat ψ X = deriv (deriv (deriv ψ)) X + Vhat X * deriv ψ X := rfl
/-- Third-order Sawada–Kotera Lax operator factorization:
$(D_X - v)(D_X + v) D_X \psi = (D_X^3 + \hat{V} D_X) \psi$ where $\hat{V} = v_X - v^2$. -/
theorem skLaxOperator_factorization (v ψ : ℝ → ℝ) (X : ℝ)
    (hv : DifferentiableAt ℝ v X) (hψ2 : DifferentiableAt ℝ (deriv ψ) X)
    (hψ3 : DifferentiableAt ℝ (deriv (deriv ψ)) X) :
    skLaxFactoredOp v ψ X = skLaxExpandedOp (skMiuraMap v) ψ X := by
  have hd := hasDerivAt_fun_add hψ3.hasDerivAt (hasDerivAt_fun_mul hv.hasDerivAt hψ2.hasDerivAt)
  rw [skLaxFactoredOp_def, hd.deriv, skLaxExpandedOp_def, skMiuraMap_def]; ring
/-- The potential-form conservation residual $V_T + \tfrac{3}{4}(p^2)_X$ of negative KK. -/
noncomputable def negKKPotentialResidual (p : ℝ → ℝ → ℝ) (X T : ℝ) : ℝ :=
  deriv (fun S ↦ negKdVPotential p X S) T + 3 / 4 * deriv (fun Y ↦ p Y T ^ 2) X
/-- Definitional expansion of `negKKPotentialResidual`. -/
theorem negKKPotentialResidual_def (p : ℝ → ℝ → ℝ) (X T : ℝ) : negKKPotentialResidual p X T =
      deriv (fun S ↦ negKdVPotential p X S) T + 3 / 4 * deriv (fun Y ↦ p Y T ^ 2) X := rfl
/-- The third-order conservation residual of negative KK:
$\partial_T (p^{-1}) + \partial_X \big(p (\log p)_{XT} - p^3\big)$. -/
noncomputable def negKKConservationResidual (p : ℝ → ℝ → ℝ) (X T : ℝ) : ℝ :=
  deriv (fun S ↦ (p X S)⁻¹) T +
    deriv (fun Y ↦ p Y T * deriv (fun S ↦ deriv (fun Z ↦ Real.log (p Z S)) Y) T - p Y T ^ 3) X
/-- Definitional expansion of `negKKConservationResidual`. -/
theorem negKKConservationResidual_def (p : ℝ → ℝ → ℝ) (X T : ℝ) :
    negKKConservationResidual p X T = deriv (fun S ↦ (p X S)⁻¹) T +
      deriv (fun Y ↦ p Y T * deriv (fun S ↦ deriv (fun Z ↦ Real.log (p Z S)) Y) T - p Y T ^ 3) X :=
  rfl
/-- Equivalence identity between the third-order negative KK conservation law and
its potential form:
$\partial_T(p^{-1}) + \partial_X(p (\log p)_{XT} - p^3) = -2 p (V_T + \tfrac{3}{4}(p^2)_X)$. -/
theorem negKKConservationResidual_eq_neg_two_mul_negKKPotentialResidual
    (p : ℝ → ℝ → ℝ) (X T : ℝ) (hp : p X T ≠ 0)
    (hp_reg : ContDiffAt ℝ 3 (Function.uncurry p) (X, T)) :
    negKKConservationResidual p X T = -2 * p X T * negKKPotentialResidual p X T := by
  have hp2 : ContDiffAt ℝ 2 (Function.uncurry p) (X, T) := hp_reg.of_le (by norm_num)
  have hpX2 : ContDiffAt ℝ 2 (fun r : ℝ × ℝ ↦ deriv (fun Y ↦ p Y r.2) r.1) (X, T) :=
    contDiffAt_partialX hp_reg (by norm_num)
  have hcore := negKdV_potential_time_identity p X T hp hp2 hpX2
  have hdpX := (diffAt_X hp2 one_le_two).hasDerivAt
  have hsub := (hasDerivAt_fun_sub (diffAt_negKdV_log_flux p X T hp hp2 hpX2).hasDerivAt
    (hasDerivAt_cube hdpX)).deriv
  rw [negKKConservationResidual_def, hsub, negKKPotentialResidual_def,
    (hasDerivAt_sq hdpX).deriv]; linarith
/-- For a $C^3$ field $p$ with $p(X, T) \neq 0$, the third-order negative KK conservation law
$\partial_T(p^{-1}) + \partial_X(p (\log p)_{XT} - p^3) = 0$ holds iff
$V_T + \tfrac{3}{4}(p^2)_X = 0$. -/
theorem negKKConservationResidual_eq_zero_iff (p : ℝ → ℝ → ℝ) (X T : ℝ) (hp : p X T ≠ 0)
    (hp_reg : ContDiffAt ℝ 3 (Function.uncurry p) (X, T)) :
    negKKConservationResidual p X T = 0 ↔ negKKPotentialResidual p X T = 0 := by
  rw [negKKConservationResidual_eq_neg_two_mul_negKKPotentialResidual p X T hp hp_reg,
    mul_eq_zero]
  have h2p : -2 * p X T ≠ 0 := mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hp
  exact ⟨fun h ↦ h.resolve_left h2p, fun h ↦ Or.inr h⟩
/-- For $m = q^{3/2}$ ($q > 0$) and $r = u q^{1/2}$, the conservation density residual
$q_t + (r^2)_x$ is proportional to Novikov's momentum residual $m_t + u^2 m_x + 3 u u_x m$. -/
theorem novikovConservation_q_r (u q : ℝ → ℝ → ℝ) (x t : ℝ) (hq : 0 < q x t)
    (hqt : DifferentiableAt ℝ (fun s ↦ q x s) t) (hqx : DifferentiableAt ℝ (fun y ↦ q y t) x)
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x) :
    3 / 2 * Real.sqrt (q x t) * (deriv (fun s ↦ q x s) t + deriv (fun y ↦ u y t ^ 2 * q y t) x) =
      deriv (fun s ↦ q x s ^ (3 / 2 : ℝ)) t + u x t ^ 2 * deriv (fun y ↦ q y t ^ (3 / 2 : ℝ)) x +
        3 * u x t * deriv (fun y ↦ u y t) x * q x t ^ (3 / 2 : ℝ) := by
  have hpow : q x t ^ (3 / 2 : ℝ) = q x t * Real.sqrt (q x t) := by
    rw [Real.sqrt_eq_rpow, (by norm_num : (3 / 2 : ℝ) = 1 + 1 / 2), Real.rpow_add hq, Real.rpow_one]
  have hpow' : q x t ^ ((3 / 2 : ℝ) - 1) = Real.sqrt (q x t) := by
    rw [(by norm_num : (3 / 2 : ℝ) - 1 = 1 / 2), Real.sqrt_eq_rpow]
  have hdt := (HasDerivAt.rpow_const (p := (3 / 2 : ℝ)) hqt.hasDerivAt (Or.inl hq.ne')).deriv
  have hdx := (HasDerivAt.rpow_const (p := (3 / 2 : ℝ)) hqx.hasDerivAt (Or.inl hq.ne')).deriv
  have hdr2 := (hasDerivAt_fun_mul (hasDerivAt_sq hux.hasDerivAt) hqx.hasDerivAt).deriv
  rw [hdt, hdx, hdr2, hpow', hpow]; ring
/-- For $r(x, t) = u(x, t) \sqrt{q(x, t)}$ with $q(x, t) > 0$, the Helmholtz momentum relation
$q^2 = r - q^{1/2} \partial_x^2 (q^{-1/2} r)$ reduces identically to $q^{1/2}(u - u_{xx})$. -/
theorem novikovHelmholtz_q_r (u q : ℝ → ℝ → ℝ) (x t : ℝ)
    (hq : ∀ᶠ y in nhds x, 0 < q y t) :
    u x t * Real.sqrt (q x t) - Real.sqrt (q x t) *
          deriv (deriv (fun y ↦ (Real.sqrt (q y t))⁻¹ * (u y t * Real.sqrt (q y t)))) x =
      Real.sqrt (q x t) * spacetimeMomentum u x t := by
  have heq : (fun y ↦ (Real.sqrt (q y t))⁻¹ * (u y t * Real.sqrt (q y t))) =ᶠ[nhds x]
      fun y ↦ u y t := by
    filter_upwards [hq] with y hy
    have hne : Real.sqrt (q y t) ≠ 0 := (Real.sqrt_pos.mpr hy).ne'; field_simp
  rw [heq.deriv.deriv_eq, spacetimeMomentum_def]; ring
/-- The Sawada–Kotera field $\hat{V}(X) = -(\sqrt{q})_{XX} / \sqrt{q} - 1 / q^2$. -/
noncomputable def negSKPotentialVHat (q : ℝ → ℝ) (X : ℝ) : ℝ :=
  -deriv (deriv (fun Y ↦ Real.sqrt (q Y))) X / Real.sqrt (q X) - 1 / q X ^ 2
/-- Pointwise evaluation of `negSKPotentialVHat`. -/
@[simp, grind =] theorem negSKPotentialVHat_def (q : ℝ → ℝ) (X : ℝ) : negSKPotentialVHat q X =
      -deriv (deriv (fun Y ↦ Real.sqrt (q Y))) X / Real.sqrt (q X) - 1 / q X ^ 2 := rfl
/-- Explicit rational-differential expansion of $\hat{V} = -(\sqrt{q})_{XX} / \sqrt{q} - q^{-2}$
for $q(X) > 0$: $\hat{V} = -\frac{q_{XX}}{2 q} + \frac{q_X^2}{4 q^2} - \frac{1}{q^2}$. -/
theorem negSKPotentialVHat_eq_expanded (q : ℝ → ℝ) (X : ℝ)
    (hq : ∀ᶠ Y in nhds X, 0 < q Y) (hq1 : ∀ᶠ Y in nhds X, DifferentiableAt ℝ q Y)
    (hq2 : DifferentiableAt ℝ (deriv q) X) :
    negSKPotentialVHat q X =
      -deriv (deriv q) X / (2 * q X) + deriv q X ^ 2 / (4 * q X ^ 2) - 1 / q X ^ 2 := by
  have hqX : 0 < q X := hq.self_of_nhds
  have hq1X : DifferentiableAt ℝ q X := hq1.self_of_nhds
  have hd1 : deriv (fun Y ↦ Real.sqrt (q Y)) =ᶠ[nhds X]
      fun Y ↦ deriv q Y / (2 * Real.sqrt (q Y)) := by
    filter_upwards [hq, hq1] with Y hy hy1; exact (hy1.hasDerivAt.sqrt hy.ne').deriv
  have hne : 2 * Real.sqrt (q X) ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hqX).ne'
  have hd2 : HasDerivAt (fun Y ↦ deriv q Y / (2 * Real.sqrt (q Y))) _ X :=
    hq2.hasDerivAt.div ((hq1X.hasDerivAt.sqrt hqX.ne').const_mul 2) hne
  have hsqrt_sq : Real.sqrt (q X) ^ 2 = q X := Real.sq_sqrt hqX.le
  have hsqrt_ne : Real.sqrt (q X) ≠ 0 := (Real.sqrt_pos.mpr hqX).ne'
  have hq_ne : q X ≠ 0 := hqX.ne'; rw [negSKPotentialVHat_def, hd1.deriv_eq, hd2.deriv]
  have halg : -(((deriv (deriv q) X * (2 * Real.sqrt (q X)) -
      deriv q X * (2 * (deriv q X / (2 * Real.sqrt (q X))))) /
      (2 * Real.sqrt (q X)) ^ 2)) / Real.sqrt (q X) =
      (-deriv (deriv q) X * (2 * Real.sqrt (q X) ^ 2) + deriv q X ^ 2) /
        (4 * Real.sqrt (q X) ^ 2 * Real.sqrt (q X) ^ 2) := by field_simp; ring
  rw [halg, hsqrt_sq]; field_simp; ring
/-- Potential representation of the negative Sawada–Kotera conservation law: if $q^{-1} = \Phi_X$
and $r^2 = \Phi_T / \Phi_X$ with $\Phi_{XT} = \Phi_{TX}$, then
$\partial_T (q^{-1}) = \partial_X (q^{-1} r^2)$. -/
theorem negSKConservation_of_potential (Φ q r : ℝ → ℝ → ℝ) (X T : ℝ)
    (hq : (fun S ↦ (q X S)⁻¹) =ᶠ[nhds T] fun S ↦ deriv (fun Y ↦ Φ Y S) X)
    (hr : (fun Y ↦ (q Y T)⁻¹ * r Y T ^ 2) =ᶠ[nhds X] fun Y ↦ deriv (fun S ↦ Φ Y S) T)
    (hcomm : deriv (fun S ↦ deriv (fun Y ↦ Φ Y S) X) T =
      deriv (fun Y ↦ deriv (fun S ↦ Φ Y S) T) X) :
    deriv (fun S ↦ (q X S)⁻¹) T = deriv (fun Y ↦ (q Y T)⁻¹ * r Y T ^ 2) X := by
  rw [hq.deriv_eq, hr.deriv_eq, hcomm]
/-- The modified hierarchy field $v_\varepsilon(X) = -\frac{q_X}{2 q} + \frac{\varepsilon}{q}$
with sign branch $\varepsilon \in \{-1, 1\}$. -/
noncomputable def negSKModifiedField (ε : ℝ) (q : ℝ → ℝ) (X : ℝ) : ℝ :=
  -deriv q X / (2 * q X) + ε / q X
/-- Pointwise evaluation of `negSKModifiedField`. -/
@[simp, grind =] theorem negSKModifiedField_def (ε : ℝ) (q : ℝ → ℝ) (X : ℝ) :
    negSKModifiedField ε q X = -deriv q X / (2 * q X) + ε / q X := rfl
/-- The positive-branch modified field $v_+(X) = -\frac{q_X}{2 q} + \frac{1}{q}$. -/
noncomputable abbrev negSKModifiedFieldPlus (q : ℝ → ℝ) (X : ℝ) : ℝ := negSKModifiedField 1 q X
/-- The negative-branch modified field $v_-(X) = -\frac{q_X}{2 q} - \frac{1}{q}$. -/
noncomputable abbrev negSKModifiedFieldMinus (q : ℝ → ℝ) (X : ℝ) : ℝ := negSKModifiedField (-1) q X
/-- Both Riccati branches $v_\varepsilon = -\tfrac{1}{2}(\log q)_X + \varepsilon q^{-1}$ with
$\varepsilon^2 = 1$ map under $\hat{V} = v_X - v^2$ to `negSKPotentialVHat q X`. -/
theorem skMiuraMap_negSKModifiedField_eq_negSKPotentialVHat (ε : ℝ) (q : ℝ → ℝ) (X : ℝ)
    (hε : ε ^ 2 = 1) (hq : ∀ᶠ Y in nhds X, 0 < q Y)
    (hq1 : ∀ᶠ Y in nhds X, DifferentiableAt ℝ q Y) (hq2 : DifferentiableAt ℝ (deriv q) X) :
    skMiuraMap (negSKModifiedField ε q) X = negSKPotentialVHat q X := by
  have hqX : 0 < q X := hq.self_of_nhds; have hq_ne : q X ≠ 0 := hqX.ne'
  have h2q_ne : 2 * q X ≠ 0 := mul_ne_zero two_ne_zero hq_ne
  have hfun : negSKModifiedField ε q = fun Y ↦ (-deriv q Y + 2 * ε) / (2 * q Y) := by
    ext Y; rw [negSKModifiedField_def]; ring
  have hdv : deriv (negSKModifiedField ε q) X =
      ((-deriv (deriv q) X) * (2 * q X) - (-deriv q X + 2 * ε) * (2 * deriv q X)) /
        (2 * q X) ^ 2 := by
    rw [hfun]
    exact (((hq2.hasDerivAt.neg).add_const (2 * ε)).div
      (hq1.self_of_nhds.hasDerivAt.const_mul 2) h2q_ne).deriv
  rw [skMiuraMap_def, hdv, negSKModifiedField_def, negSKPotentialVHat_eq_expanded q X hq hq1 hq2]
  field_simp
  have hsq : (-deriv q X + 2 * ε) ^ 2 = deriv q X ^ 2 - 4 * ε * deriv q X + 4 * ε ^ 2 := by ring
  rw [hsq, hε]; ring

end Papers.arxiv_2205_14767
