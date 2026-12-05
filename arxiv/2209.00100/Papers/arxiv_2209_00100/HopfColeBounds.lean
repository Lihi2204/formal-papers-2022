module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00100.FullSystemMassBounds
public import Papers.arxiv_2209_00100.HopfColeBoundaryAndUpper

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine
import Papers.arxiv_2209_00100.HopfColeVelSmooth

/-!
# Viscous Eikonal Equation and Uniform Hopf--Cole Estimates

Viscous Eikonal PDE (`\eqref{eq:phieps}`) and uniform a priori estimates for the Hopf--Cole phase
$\varphi_\varepsilon(t, x) = \varepsilon \ln u_\varepsilon(t, x)$ (`\label{lm:bdphieps}`,
`\eqref{bd:dtphi}`, `\eqref{bd:dxphi}`, `\eqref{bd:phiup}`), together with the uniform space-time
modulus of continuity on compact sets (`arXiv:2209.00100`, Section 3).

## Main declarations

- `IsSmoothHopfColeSol`: classical full-system solution (`IsClassicalFullSol`) whose Hopf--Cole
  velocity $\psi = \partial_t \varphi_\varepsilon$ is continuous on $[0, \infty) \times \mathbb{R}$,
  spatially $C^2$ and $t$-differentiable on $(0, \infty) \times \mathbb{R}$, bounded above on
  $[0, T] \times \mathbb{R}$, and solves the differentiated viscous Eikonal equation.
- `IsDiffSol.isSmoothHopfColeSol_smoothPastExtend`, `exists_isSmoothHopfColeSol`: bridge from
  `IsDiffSol` under `IsFullInitAssump` to `IsSmoothHopfColeSol` via `smoothPastExtend`, and global
  existence of smooth Hopf--Cole solutions.
- `IsClassicalFullSol.fullHopfCole_eikonal_pde`,
  `IsDiffSol.fullHopfCole_eikonal_pde_of_initAssump`: viscous Eikonal equation (`\eqref{eq:phieps}`)
  $\partial_t \varphi_\varepsilon = \varepsilon \partial_{xx}^2 \varphi_\varepsilon +
  |\partial_x \varphi_\varepsilon|^2 + v_\varepsilon - \mu$.
- `IsSmoothHopfColeSol.fullHopfCole_lower_bound`,
  `IsDiffSol.fullHopfCole_lower_bound_of_initAssump`: linear-in-$|x|$ lower bound
  (`\eqref{bd:phiup}` LHS)
  $-(\mu + \varepsilon C_0) t - C_0 \sqrt{1 + x^2} - C_0 \le \varphi_\varepsilon(t, x)$.
- `IsSmoothHopfColeSol.fullHopfCole_deriv_t_le`, `IsDiffSol.fullHopfCole_deriv_t_le_of_initAssump`:
  uniform upper bound on $\partial_t \varphi_\varepsilon$ (`\eqref{bd:dtphi}`).
- `IsSmoothHopfColeSol.fullHopfCole_abs_deriv_x_le`,
  `IsDiffSol.fullHopfCole_abs_deriv_x_le_of_initAssump`: uniform spatial Lipschitz bound
  $|\partial_x \varphi_\varepsilon(t, x)| \le \sqrt{C_1 + \mu}$ (`\eqref{bd:dxphi}` /
  `\eqref{est:phiLip}`) via 1D Riccati blowup comparison.
- `IsSmoothHopfColeSol.fullHopfCole_deriv_t_l1_bound`,
  `IsDiffSol.fullHopfCole_deriv_t_l1_bound_of_initAssump`: uniform $L^1((0, T) \times (-R, R))$
  bound on $\partial_t \varphi_\varepsilon$ (`\eqref{bd:dxphi}`).
- `IsClassicalFullSol.fullHopfCole_upper_bound_of_lipschitz`,
  `IsSmoothHopfColeSol.fullHopfCole_upper_bound`,
  `IsDiffSol.fullHopfCole_upper_bound_of_initAssump`: logarithmic upper bound (`\eqref{bd:phiup}`
  RHS) $\varphi_\varepsilon(t, x) \le 2\varepsilon \ln(1/\varepsilon) + C\,\varepsilon$
  uniformly in $t \ge 0$, $x \in \mathbb{R}$, and $0 < \varepsilon \le 1$.
- `IsSmoothHopfColeSol.fullHopfCole_modulus_le`,
  `IsDiffSol.fullHopfCole_modulus_le_of_initAssump`: uniform space-time modulus of continuity of
  $\varphi_\varepsilon$ on $[0, T] \times \mathbb{R}$.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`),
Section 3 (`\label{sec:full}`, lines 403--453):
- `\eqref{eq:phieps}` — `IsClassicalFullSol.fullHopfCole_eikonal_pde`,
  `IsDiffSol.fullHopfCole_eikonal_pde_of_initAssump`.
- `\label{lm:bdphieps}`, `\eqref{bd:dtphi}` — `IsSmoothHopfColeSol.fullHopfCole_deriv_t_le`,
  `IsDiffSol.fullHopfCole_deriv_t_le_of_initAssump`.
- `\eqref{bd:dxphi}`, `\eqref{est:phiLip}` — `IsSmoothHopfColeSol.fullHopfCole_abs_deriv_x_le`,
  `IsSmoothHopfColeSol.fullHopfCole_deriv_t_l1_bound`,
  `IsDiffSol.fullHopfCole_abs_deriv_x_le_of_initAssump`,
  `IsDiffSol.fullHopfCole_deriv_t_l1_bound_of_initAssump` (see `HopfColeDerivTLp.lean` for
  uniform $L^p_{\mathrm{loc}}$ up to $p \le 2$, fixed-$\varepsilon$ $L^p_{\mathrm{loc}}$ for all
  $1 \le p < \infty$, and Case-1 counterexamples for global $L^p$ and local $p \ge 3$).
- `\eqref{bd:phiup}` — `IsSmoothHopfColeSol.fullHopfCole_lower_bound`,
  `IsSmoothHopfColeSol.fullHopfCole_upper_bound`,
  `IsDiffSol.fullHopfCole_lower_bound_of_initAssump`,
  `IsDiffSol.fullHopfCole_upper_bound_of_initAssump`.

## Formalization notes

- Line 420 (`\eqref{bd:dxphi}`) asserts $\|\partial_t \varphi_\varepsilon\|_{L^p_{t,x}} \le C(p)$
  for all $p \in [1, \infty)$ under `\eqref{assumption2}`--`\eqref{assumption1}`. Globally on
  $(0, T) \times \mathbb{R}$ this fails for all $p \in [1, \infty)$, and locally on
  $(0, T) \times (-R, R)$ it fails uniformly for all $p \ge 3$ because `\eqref{assumption3}`
  bounds $\varepsilon \partial_{xx}^2 \varphi_\varepsilon^0$ only from above. This module proves
  the $p = 1$ local bound (`fullHopfCole_deriv_t_l1_bound`), while `HopfColeDerivTLp.lean` proves
  the sharp $1 \le p \le 2$ uniform local bounds, fixed-$\varepsilon$ local $L^p$ integrability
  ($1 \le p < \infty$), and both Case-1 counterexamples.
-/

public section


namespace Papers.arxiv_2209_00100

open Filter Function MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ENNReal Interval NNReal Topology

noncomputable section

/-- Classical solution of `\eqref{eq:full}` whose Hopf--Cole phase
$\varphi_\varepsilon(t, x) = \varepsilon \ln u_\varepsilon(t, x)$ has a $C^{1,2}$ time derivative
$\psi = \partial_t \varphi_\varepsilon$ satisfying the differentiated viscous Eikonal equation
$\partial_t \psi = \varepsilon \partial_{xx}^2 \psi +
2 \partial_x \varphi_\varepsilon \partial_x \psi - u_\varepsilon v_\varepsilon$ on
$(0, \infty) \times \mathbb{R}$. -/
@[expose]
def IsSmoothHopfColeSol (ε μ : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  let φ := fullHopfCole ε u
  let ψ : ℝ → ℝ → ℝ := fun t x ↦ deriv (fun s ↦ φ s x) t
  IsClassicalFullSol ε μ u₀ v₀ u v ∧
  ContinuousOn (Function.uncurry ψ) (Ici 0 ×ˢ univ) ∧
  (∀ t > 0, ContDiff ℝ 2 (ψ t)) ∧
  (∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ ψ s x) t) ∧
  (∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ψ t x ≤ M) ∧
  (∀ t > 0, ∀ x, deriv (fun s ↦ ψ s x) t =
    ε * deriv (deriv (ψ t)) x + 2 * deriv (φ t) x * deriv (ψ t) x - u t x * v t x)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.IsSmoothHopfColeSol`. -/
lemma isSmoothHopfColeSol_def (ε μ : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) :
    IsSmoothHopfColeSol ε μ u₀ v₀ u v ↔
      let φ := fullHopfCole ε u
      let ψ : ℝ → ℝ → ℝ := fun t x ↦ deriv (fun s ↦ φ s x) t
      IsClassicalFullSol ε μ u₀ v₀ u v ∧
      ContinuousOn (Function.uncurry ψ) (Ici 0 ×ˢ univ) ∧
      (∀ t > 0, ContDiff ℝ 2 (ψ t)) ∧
      (∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ ψ s x) t) ∧
      (∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ψ t x ≤ M) ∧
      (∀ t > 0, ∀ x, deriv (fun s ↦ ψ s x) t =
        ε * deriv (deriv (ψ t)) x + 2 * deriv (φ t) x * deriv (ψ t) x - u t x * v t x) :=
  Iff.rfl

/-- Every global classical solution `IsDiffSol` arising from `IsFullInitAssump` yields a smooth
Hopf--Cole solution `IsSmoothHopfColeSol` via `smoothPastExtend`. -/
theorem IsDiffSol.isSmoothHopfColeSol_smoothPastExtend {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v) (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    IsSmoothHopfColeSol ε μ u₀ v₀ (Papers.arxiv_2209_00100.smoothPastExtend ε μ u₀ v₀ u) v := by
  let u_ext := Papers.arxiv_2209_00100.smoothPastExtend ε μ u₀ v₀ u
  have hfull := h.isClassicalFullSol_of_initAssump hAssump
  obtain ⟨hcd2, hdiff_t, hpde⟩ := h.hopfCole_interior_smooth_of_initAssump hAssump
  have hφ_ev {t : ℝ} (ht : 0 < t) (x : ℝ) :
      (fun s ↦ fullHopfCole ε u_ext s x) =ᶠ[𝓝 t] fun s ↦ fullHopfCole ε u s x :=
    Eventually.mono (isOpen_Ioi.mem_nhds ht) fun s hs ↦ by
      simp [u_ext, fullHopfCole_def, smoothPastExtend_eq_of_nonneg hs.le x]
  have hψ_eq {t : ℝ} (ht : 0 < t) :
      (fun x ↦ deriv (fun s ↦ fullHopfCole ε u_ext s x) t) =
        fun x ↦ deriv (fun s ↦ fullHopfCole ε u s x) t := funext fun x ↦ (hφ_ev ht x).deriv_eq
  have hψ_ev {t : ℝ} (ht : 0 < t) (x : ℝ) :
      (fun s ↦ deriv (fun r ↦ fullHopfCole ε u_ext r x) s) =ᶠ[𝓝 t]
        fun s ↦ deriv (fun r ↦ fullHopfCole ε u r x) s :=
    Eventually.mono (isOpen_Ioi.mem_nhds ht) fun s hs ↦ (hφ_ev hs x).deriv_eq
  refine ⟨hfull.smoothPastExtend, continuousOn_deriv_t_fullHopfCole_smoothPastExtend hfull hAssump,
    fun t ht ↦ by rw [show (fun r x ↦ deriv (fun s ↦ fullHopfCole ε u_ext s x) r) t =
      fun x ↦ deriv (fun s ↦ fullHopfCole ε u s x) t from hψ_eq ht]; exact hcd2 t ht,
    fun t ht x ↦ (hdiff_t t ht x).congr_of_eventuallyEq (hψ_ev ht x),
    fun T _ ↦ ⟨C₀ + C₀ ^ 2 + Real.exp C₀, fun t ht x ↦
      hopfCole_deriv_t_upper_bound_smoothPastExtend h hAssump ht.1 x⟩, fun t ht x ↦ ?_⟩
  have hφ_slice : fullHopfCole ε u_ext t = fullHopfCole ε u t :=
    funext fun y ↦ by simp [u_ext, fullHopfCole_def, smoothPastExtend_eq_of_nonneg ht.le y]
  change deriv (fun s ↦ deriv (fun r ↦ fullHopfCole ε u_ext r x) s) t =
    ε * deriv (deriv (fun y ↦ deriv (fun r ↦ fullHopfCole ε u_ext r y) t)) x +
      2 * deriv (fullHopfCole ε u_ext t) x *
        deriv (fun y ↦ deriv (fun r ↦ fullHopfCole ε u_ext r y) t) x - u_ext t x * v t x
  rw [(hψ_ev ht x).deriv_eq, hψ_eq ht, hφ_slice]
  simpa only [u_ext, smoothPastExtend_eq_of_nonneg ht.le x] using hpde t ht x

/-- Global existence of a smooth Hopf--Cole solution `IsSmoothHopfColeSol` for any initial data
satisfying `IsFullInitAssump`. -/
theorem exists_isSmoothHopfColeSol {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    ∃ u v : ℝ → ℝ → ℝ, IsSmoothHopfColeSol ε μ u₀ v₀ u v :=
  let ⟨u, v, hfull⟩ := exists_isClassicalFullSol hAssump
  ⟨Papers.arxiv_2209_00100.smoothPastExtend ε μ u₀ v₀ u, v,
    hfull.1.isSmoothHopfColeSol_smoothPastExtend hAssump⟩

/-! ### Smooth regularized absolute value $\sqrt{\delta^2 + x^2}$ -/

private def regAbs (δ x : ℝ) : ℝ := Real.sqrt (δ ^ 2 + x ^ 2)

private lemma regAbs_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 < regAbs δ x :=
  Real.sqrt_pos.mpr (by positivity)

private lemma abs_le_regAbs (δ x : ℝ) : |x| ≤ regAbs δ x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])

private lemma regAbs_le_add {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : regAbs δ x ≤ δ + |x| := by
  rw [regAbs, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [← sq_abs x]
  nlinarith [abs_nonneg x]

private lemma hasDerivAt_regAbs {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (regAbs δ) (x / regAbs δ x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ δ ^ 2 + y ^ 2) (2 * x) x :=
    (((hasDerivAt_id x).pow 2).const_add (δ ^ 2)).congr_deriv (by dsimp; ring)
  have h2 := h1.sqrt (by positivity : δ ^ 2 + x ^ 2 ≠ 0)
  refine h2.congr_deriv ?_
  dsimp only [regAbs]
  have hne : Real.sqrt (δ ^ 2 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hne]

private lemma deriv_regAbs_eq {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    deriv (regAbs δ) x = x / regAbs δ x :=
  (hasDerivAt_regAbs hδ x).deriv

private lemma deriv_regAbs_sq_le_one {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (deriv (regAbs δ) x) ^ 2 ≤ 1 := by
  rw [deriv_regAbs_eq hδ x, div_pow, regAbs, Real.sq_sqrt (by positivity),
    div_le_one (by positivity)]
  linarith [sq_nonneg δ]

private lemma abs_deriv_regAbs_le_one {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |deriv (regAbs δ) x| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  exact deriv_regAbs_sq_le_one hδ x

private lemma hasDerivAt_deriv_regAbs {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (deriv (regAbs δ)) (δ ^ 2 / (regAbs δ x) ^ 3) x := by
  have h1 := (hasDerivAt_id x).div (hasDerivAt_regAbs hδ x) (regAbs_pos hδ x).ne'
  have h2 : HasDerivAt (fun y ↦ y / regAbs δ y) (δ ^ 2 / (regAbs δ x) ^ 3) x := by
    refine h1.congr_deriv ?_
    have hpos : 0 < regAbs δ x := regAbs_pos hδ x
    have hsq : regAbs δ x ^ 2 = δ ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
    dsimp only [id_eq]
    field_simp [hpos.ne']
    nlinarith
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ deriv_regAbs_eq hδ y)

private lemma deriv2_regAbs_eq {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    deriv (deriv (regAbs δ)) x = δ ^ 2 / (regAbs δ x) ^ 3 :=
  (hasDerivAt_deriv_regAbs hδ x).deriv

private lemma deriv2_regAbs_bounds {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ deriv (deriv (regAbs δ)) x ∧ deriv (deriv (regAbs δ)) x ≤ 1 / δ := by
  rw [deriv2_regAbs_eq hδ x]
  have hpos : 0 < regAbs δ x := regAbs_pos hδ x
  refine ⟨by positivity, ?_⟩
  have hle : δ ≤ regAbs δ x := by
    rw [regAbs, Real.le_sqrt (by positivity) (by positivity)]
    linarith [sq_nonneg x]
  have hcube : δ ^ 3 ≤ (regAbs δ x) ^ 3 := pow_le_pow_left₀ hδ.le hle 3
  rw [div_le_div_iff₀ (pow_pos hpos 3) hδ]
  calc δ ^ 2 * δ = δ ^ 3 := by ring
    _ ≤ 1 * (regAbs δ x) ^ 3 := by linarith

/-! ### Derivatives and viscous Eikonal PDE (`\eqref{eq:phieps}`) -/

private lemma contDiff_two_deriv1 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) := by
  have hf' : ContDiff ℝ (1 + 1) f := hf
  exact (contDiff_succ_iff_deriv.mp hf').2.2

/-- Time derivative $\partial_t \varphi_\varepsilon = \varepsilon \partial_t u_\varepsilon /
u_\varepsilon$. -/
lemma IsDiffSol.hasDerivAt_fullHopfCole_t {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) (hε : 0 < ε) (hu₀ : ∀ x, 0 < u₀ x)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ fullHopfCole ε u s x)
      (ε * deriv (fun s ↦ u s x) t / u t x) t := by
  have hupos : u t x ≠ 0 := (h.pos_u hε hu₀ t ht.le x).ne'
  have hd := ((h.differentiableAt_u_t ht x).hasDerivAt.log hupos).const_mul ε
  refine hd.congr_deriv ?_
  field_simp [hupos]

/-- First spatial derivative $\partial_x \varphi_\varepsilon = \varepsilon \partial_x u_\varepsilon
/ u_\varepsilon$. -/
lemma IsClassicalFullSol.hasDerivAt_fullHopfCole_x {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsClassicalFullSol ε μ u₀ v₀ u v) (hε : 0 < ε) (hu₀ : ∀ x, 0 < u₀ x)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fullHopfCole ε u t) (ε * deriv (u t) x / u t x) x := by
  have hupos : u t x ≠ 0 := (h.1.pos_u hε hu₀ t ht x).ne'
  have hudiff : DifferentiableAt ℝ (u t) x :=
    ((h.2.1 t ht).differentiable (by norm_num)).differentiableAt
  have hd := (hudiff.hasDerivAt.log hupos).const_mul ε
  refine hd.congr_deriv ?_
  field_simp [hupos]

/-- Second spatial derivative $\partial_{xx}^2 \varphi_\varepsilon =
\varepsilon \partial_{xx}^2 u_\varepsilon / u_\varepsilon -
\varepsilon (\partial_x u_\varepsilon / u_\varepsilon)^2$. -/
lemma IsClassicalFullSol.hasDerivAt_deriv_fullHopfCole_x {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v) (hε : 0 < ε)
    (hu₀ : ∀ x, 0 < u₀ x) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (deriv (fullHopfCole ε u t))
      (ε * deriv (deriv (u t)) x / u t x - ε * (deriv (u t) x / u t x) ^ 2) x := by
  have hupos : u t x ≠ 0 := (h.1.pos_u hε hu₀ t ht x).ne'
  have hudiff1 : DifferentiableAt ℝ (u t) x :=
    ((h.2.1 t ht).differentiable (by norm_num)).differentiableAt
  have hudiff2 : DifferentiableAt ℝ (deriv (u t)) x :=
    ((contDiff_two_deriv1 (h.2.1 t ht)).differentiable one_ne_zero).differentiableAt
  have hd_num : HasDerivAt (fun y ↦ ε * deriv (u t) y) (ε * deriv (deriv (u t)) x) x :=
    hudiff2.hasDerivAt.const_mul ε
  have hd_quot := hd_num.div hudiff1.hasDerivAt hupos
  have hd_eq : HasDerivAt (fun y ↦ ε * deriv (u t) y / u t y)
      (ε * deriv (deriv (u t)) x / u t x - ε * (deriv (u t) x / u t x) ^ 2) x := by
    refine hd_quot.congr_deriv ?_
    field_simp [hupos]
  exact hd_eq.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (h.hasDerivAt_fullHopfCole_x hε hu₀ ht y).deriv)

/-- Spatial $C^2$ smoothness of $\varphi_\varepsilon(t, \cdot)$ for every $t \ge 0$. -/
lemma IsClassicalFullSol.contDiff_fullHopfCole_x {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsClassicalFullSol ε μ u₀ v₀ u v) (hε : 0 < ε) (hu₀ : ∀ x, 0 < u₀ x)
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ 2 (fullHopfCole ε u t) := by
  have h2 : ContDiff ℝ (1 + 1) (fullHopfCole ε u t) := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (h.hasDerivAt_fullHopfCole_x hε hu₀ ht x).differentiableAt, ?_, ?_⟩
    · simp
    · rw [contDiff_one_iff_deriv]
      refine ⟨fun x ↦ (h.hasDerivAt_deriv_fullHopfCole_x hε hu₀ ht x).differentiableAt, ?_⟩
      have heq : deriv (deriv (fullHopfCole ε u t)) = fun x ↦
          ε * deriv (deriv (u t)) x / u t x - ε * (deriv (u t) x / u t x) ^ 2 :=
        funext fun x ↦ (h.hasDerivAt_deriv_fullHopfCole_x hε hu₀ ht x).deriv
      rw [heq]
      have hc0 : Continuous (u t) := (h.2.1 t ht).continuous
      have hc1 : Continuous (deriv (u t)) := (contDiff_two_deriv1 (h.2.1 t ht)).continuous
      have hc2 : Continuous (deriv (deriv (u t))) :=
        contDiff_zero.mp (contDiff_succ_iff_deriv.mp (contDiff_two_deriv1 (h.2.1 t ht))).2.2
      have hne : ∀ x, u t x ≠ 0 := fun x ↦ (h.1.pos_u hε hu₀ t ht x).ne'
      exact ((continuous_const.mul hc2).div hc0 hne).sub
        (continuous_const.mul ((hc1.div hc0 hne).pow 2))
  exact h2

/-- Viscous Eikonal equation (`\eqref{eq:phieps}`):
$\partial_t \varphi_\varepsilon = \varepsilon \partial_{xx}^2 \varphi_\varepsilon +
|\partial_x \varphi_\varepsilon|^2 + v_\varepsilon - \mu$ for all $t > 0$ and $x \in \mathbb{R}$. -/
theorem IsClassicalFullSol.fullHopfCole_eikonal_pde {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v) (hε : 0 < ε)
    (hu₀ : ∀ x, 0 < u₀ x) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ fullHopfCole ε u s x) t =
      ε * deriv (deriv (fullHopfCole ε u t)) x +
        (deriv (fullHopfCole ε u t) x) ^ 2 + v t x - μ := by
  have hupos : 0 < u t x := h.1.pos_u hε hu₀ t ht.le x
  have hune : u t x ≠ 0 := hupos.ne'
  rw [(h.1.hasDerivAt_fullHopfCole_t hε hu₀ ht x).deriv,
    (h.hasDerivAt_deriv_fullHopfCole_x hε hu₀ ht.le x).deriv,
    (h.hasDerivAt_fullHopfCole_x hε hu₀ ht.le x).deriv]
  have hpde := congr_arg (fun z ↦ ε * z) (h.1.u_pde ht x)
  have h1 : ε * (ε⁻¹ * u t x * (v t x - μ)) = u t x * (v t x - μ) := by field_simp [hε.ne']
  have h2 : ε * deriv (fun s ↦ u s x) t =
      ε * (ε * deriv (deriv (u t)) x) + u t x * (v t x - μ) := by linear_combination hpde + h1
  have h3 : u t x * (ε * deriv (fun s ↦ u s x) t) =
      u t x * (ε * (ε * deriv (deriv (u t)) x) + u t x * (v t x - μ)) :=
    congr_arg (fun z ↦ u t x * z) h2
  field_simp [hune]
  linear_combination h3

/-! ### Uniform upper bound on $\partial_t \varphi_\varepsilon$ (`\eqref{bd:dtphi}`) -/

/-- Uniform upper bound on the time derivative of the Hopf--Cole phase (`\eqref{bd:dtphi}`):
$\partial_t \varphi_\varepsilon(t, x) \le C_0 + C_0^2 + e^{C_0}$ for all $t \ge 0$ and
$x \in \mathbb{R}$. -/
theorem IsSmoothHopfColeSol.fullHopfCole_deriv_t_le {ε μ C₀ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    deriv (fun s ↦ fullHopfCole ε u s x) t ≤ C₀ + C₀ ^ 2 + Real.exp C₀ := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hmap : Tendsto (fun s : ℝ ↦ (s, x)) (𝓝[>] 0) (𝓝[Ici (0 : ℝ) ×ˢ univ] (0, x)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ ⟨hs.le, mem_univ x⟩⟩
    have hlim : Tendsto (fun s : ℝ ↦ deriv (fun r ↦ fullHopfCole ε u r x) s)
        (𝓝[>] 0) (𝓝 (deriv (fun r ↦ fullHopfCole ε u r x) 0)) :=
      (h.2.1 (0, x) ⟨le_rfl, mem_univ x⟩).tendsto.comp hmap
    exact le_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦
      hopfCole_deriv_t_upper_bound_of_initAssump h.1.1 hAssump hs x)
  · exact hopfCole_deriv_t_upper_bound_of_initAssump h.1.1 hAssump ht_pos x

/-! ### Uniform spatial Lipschitz bound (`\eqref{bd:dxphi}` / `\eqref{est:phiLip}`) -/

private lemma riccati_le_of_deriv_add_sq_le {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    {g_in : ℝ → ℝ} (hg_in : ContDiff ℝ 1 g_in)
    (hineq_in : ∀ s : ℝ, ε * deriv g_in s + (g_in s) ^ 2 ≤ M ^ 2) :
    g_in 0 ≤ M := by
  let g : ℝ → ℝ := fun r ↦ g_in (-r)
  have hg : ContDiff ℝ 1 g := hg_in.comp contDiff_neg
  have hineq : ∀ r : ℝ, g r ^ 2 - M ^ 2 ≤ ε * deriv g r := fun r ↦ by
    have hd : HasDerivAt (g_in ∘ Neg.neg) (-deriv g_in (-r)) r := by
      simpa using ((hg_in.differentiable one_ne_zero).differentiableAt.hasDerivAt (x := -r)).comp r
        (hasDerivAt_neg r)
    change HasDerivAt g (-deriv g_in (-r)) r at hd
    rw [hd.deriv]
    have h0 := hineq_in (-r)
    dsimp only [g]
    linarith
  by_contra hgt_in
  push Not at hgt_in
  have hgt : M < g 0 := by simpa [g] using hgt_in
  let F : ℝ → ℝ := fun y ↦ (ε / (2 * M)) * Real.log ((y - M) / (y + M))
  have hasDerivAt_F : ∀ {y : ℝ}, M < y → HasDerivAt F (ε / (y ^ 2 - M ^ 2)) y := fun {y} hy ↦ by
    have hyM : y - M ≠ 0 := by linarith
    have hyP : y + M ≠ 0 := by linarith
    have hy2M2 : y ^ 2 - M ^ 2 ≠ 0 := by
      have hfac : y ^ 2 - M ^ 2 = (y - M) * (y + M) := by ring
      rw [hfac]
      exact mul_ne_zero hyM hyP
    have hq : HasDerivAt (fun z ↦ (z - M) / (z + M))
        ((1 * (y + M) - (y - M) * 1) / (y + M) ^ 2) y :=
      ((hasDerivAt_id y).sub_const M).div ((hasDerivAt_id y).add_const M) hyP
    have hlog := (hq.log (div_ne_zero hyM hyP)).const_mul (ε / (2 * M))
    refine hlog.congr_deriv ?_
    field_simp [hyM, hyP, hM.ne', hy2M2]
    ring
  have hF_mono : StrictMonoOn F (Ioi M) :=
    strictMonoOn_of_deriv_pos (convex_Ioi M)
      (fun y hy ↦ (hasDerivAt_F hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        rw [(hasDerivAt_F hy).deriv]
        have hpos1 : 0 < y - M := sub_pos.mpr hy
        have hpos2 : 0 < y + M := by linarith
        have hfac : y ^ 2 - M ^ 2 = (y - M) * (y + M) := by ring
        rw [hfac]
        positivity)
  have hF_neg : ∀ {y : ℝ}, M < y → F y < 0 := fun {y} hy ↦ by
    have hpos : 0 < (y - M) / (y + M) := div_pos (by linarith) (by linarith)
    have hlt1 : (y - M) / (y + M) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact mul_neg_of_pos_of_neg (by positivity) (Real.log_neg hpos hlt1)
  let s_star : ℝ := 1 - F (g 0)
  have hs_star_pos : 0 < s_star := by linarith [hF_neg hgt]
  have h_ge_g0 : ∀ s ∈ Icc 0 s_star, g 0 ≤ g s := by
    have hmono_on_Icc : ∀ {b : ℝ}, 0 < b → (∀ r ∈ Icc 0 b, M < g r) →
        ∀ s ∈ Icc 0 b, g 0 ≤ g s := fun {b} hb hpos_all s hs ↦ by
      let H : ℝ → ℝ := fun r ↦ F (g r) - r
      have hH_at : ∀ r ∈ Ioo 0 b, HasDerivAt H (ε / (g r ^ 2 - M ^ 2) * deriv g r - 1) r :=
        fun r hr ↦ by
          have hdF := hasDerivAt_F (hpos_all r ⟨hr.1.le, hr.2.le⟩)
          have hdg := (hg.differentiable one_ne_zero).differentiableAt.hasDerivAt (x := r)
          exact ((hdF.comp r hdg).sub (hasDerivAt_id r)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
      have hH_mono : MonotoneOn H (Icc 0 b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
          (fun r hr ↦ (((hasDerivAt_F (hpos_all r hr)).continuousAt.comp
            hg.continuous.continuousAt).sub continuousAt_id).continuousWithinAt)
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            exact (hH_at r hr).differentiableAt.differentiableWithinAt)
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            rw [(hH_at r hr).deriv]
            have hgr := hpos_all r ⟨hr.1.le, hr.2.le⟩
            have hpos1 : 0 < g r - M := sub_pos.mpr hgr
            have hpos2 : 0 < g r + M := by linarith
            have hfac : g r ^ 2 - M ^ 2 = (g r - M) * (g r + M) := by ring
            have hsq_pos : 0 < g r ^ 2 - M ^ 2 := by rw [hfac]; positivity
            have hineq_r := hineq r
            rw [sub_nonneg, div_mul_eq_mul_div, le_div_iff₀ hsq_pos, one_mul]
            linarith)
      have hHs := hH_mono ⟨le_rfl, hb.le⟩ hs hs.1
      dsimp only [H] at hHs
      have hF_le : F (g 0) ≤ F (g s) := by linarith [hs.1]
      exact (hF_mono.le_iff_le hgt (hpos_all s hs)).mp hF_le
    let K : Set ℝ := Icc 0 s_star ∩ {r | g r ≤ M}
    rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
    · refine hmono_on_Icc hs_star_pos fun r hr ↦ ?_
      by_contra hle; push Not at hle
      have : r ∈ K := ⟨hr, hle⟩
      rw [hK_empty] at this
      exact this
    · have hK_comp : IsCompact K :=
        isCompact_Icc.inter_right (isClosed_le hg.continuous continuous_const)
      have hs1_mem : sInf K ∈ K := hK_comp.sInf_mem hK_ne
      set s₁ : ℝ := sInf K
      have hs1_pos : 0 < s₁ := by
        rcases eq_or_lt_of_le hs1_mem.1.1 with h0 | hpos
        · exfalso
          have hleM : g s₁ ≤ M := hs1_mem.2
          rw [← h0] at hleM
          linarith
        · exact hpos
      have hpos_lt_s1 : ∀ r ∈ Ico 0 s₁, M < g r := fun r hr ↦ by
        by_contra hle; push Not at hle
        have hrK : r ∈ K := ⟨⟨hr.1, hr.2.le.trans hs1_mem.1.2⟩, hle⟩
        exact hr.2.not_ge (csInf_le hK_comp.bddBelow hrK)
      have h_on_Ico : ∀ r ∈ Ico 0 s₁, g 0 ≤ g r := fun r hr ↦ by
        rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
        · exact le_rfl
        · exact hmono_on_Icc hr_pos (fun z hz ↦ hpos_lt_s1 z ⟨hz.1, hz.2.trans_lt hr.2⟩)
            r ⟨hr_pos.le, le_rfl⟩
      have htend_Iio : Tendsto g (𝓝[<] s₁) (𝓝 (g s₁)) :=
        hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ r in 𝓝[<] s₁, g 0 ≤ g r := by
        filter_upwards [Ioo_mem_nhdsLT hs1_pos] with r hr
        exact h_on_Ico r ⟨hr.1.le, hr.2⟩
      have hgs1 : g 0 ≤ g s₁ := ge_of_tendsto htend_Iio hev
      exfalso
      have hleM : g s₁ ≤ M := hs1_mem.2
      linarith
  have hstar_gt : M < g s_star := hgt.trans_le (h_ge_g0 s_star ⟨hs_star_pos.le, le_rfl⟩)
  let H : ℝ → ℝ := fun r ↦ F (g r) - r
  have hH_at : ∀ r ∈ Ioo 0 s_star, HasDerivAt H (ε / (g r ^ 2 - M ^ 2) * deriv g r - 1) r :=
    fun r hr ↦ by
      have hdF := hasDerivAt_F (hgt.trans_le (h_ge_g0 r ⟨hr.1.le, hr.2.le⟩))
      have hdg := (hg.differentiable one_ne_zero).differentiableAt.hasDerivAt (x := r)
      exact ((hdF.comp r hdg).sub (hasDerivAt_id r)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
  have hH_mono : MonotoneOn H (Icc 0 s_star) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 s_star)
      (fun r hr ↦ (((hasDerivAt_F (hgt.trans_le (h_ge_g0 r hr))).continuousAt.comp
        hg.continuous.continuousAt).sub continuousAt_id).continuousWithinAt)
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact (hH_at r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        rw [(hH_at r hr).deriv]
        have hgr := hgt.trans_le (h_ge_g0 r ⟨hr.1.le, hr.2.le⟩)
        have hpos1 : 0 < g r - M := sub_pos.mpr hgr
        have hpos2 : 0 < g r + M := by linarith
        have hfac : g r ^ 2 - M ^ 2 = (g r - M) * (g r + M) := by ring
        have hsq_pos : 0 < g r ^ 2 - M ^ 2 := by rw [hfac]; positivity
        have hineq_r := hineq r
        rw [sub_nonneg, div_mul_eq_mul_div, le_div_iff₀ hsq_pos, one_mul]
        linarith)
  have hH_end := hH_mono ⟨le_rfl, hs_star_pos.le⟩ ⟨hs_star_pos.le, le_rfl⟩ hs_star_pos.le
  dsimp only [H, s_star] at hH_end
  linarith [hF_neg hstar_gt]

/-- Uniform spatial Lipschitz bound (`\eqref{bd:dxphi}` first bound / `\eqref{est:phiLip}`):
$|\partial_x \varphi_\varepsilon(t, x)| \le \sqrt{C_0 + C_0^2 + e^{C_0} + \mu}$ for all
$t \ge 0$ and $x \in \mathbb{R}$. -/
theorem IsSmoothHopfColeSol.fullHopfCole_abs_deriv_x_le {ε μ C₀ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |deriv (fullHopfCole ε u t) x| ≤ Real.sqrt (C₀ + C₀ ^ 2 + Real.exp C₀ + μ) := by
  have hdt_le : ∀ y, deriv (fun s ↦ fullHopfCole ε u s y) t ≤ C₀ + C₀ ^ 2 + Real.exp C₀ :=
    fun y ↦ h.fullHopfCole_deriv_t_le hAssump ht y
  obtain ⟨hε, hμ, hC₀, _, _, hu₀_bd, _, _, hv₀_pos, _, hd1φ₀, _, _, _⟩ := hAssump
  let C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
  let M : ℝ := Real.sqrt (C₁ + μ)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hM_sq : M ^ 2 = C₁ + μ := Real.sq_sqrt (by positivity)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hφ₀_eq : fullHopfCole ε u 0 = fun y ↦ ε * Real.log (u₀ y) :=
      funext fun y ↦ by simp [fullHopfCole_def, h.1.1.u_zero y]
    rw [hφ₀_eq]
    have h1 : |deriv (fun y ↦ ε * Real.log (u₀ y)) x| ≤ C₀ := hd1φ₀ x
    have h2 : C₀ ≤ M := by
      rw [← Real.sqrt_sq hC₀.le]
      apply Real.sqrt_le_sqrt
      dsimp only [C₁]
      nlinarith [Real.exp_pos C₀]
    exact h1.trans h2
  · let p : ℝ → ℝ := deriv (fullHopfCole ε u t)
    have hp_cd : ContDiff ℝ 1 p :=
      contDiff_two_deriv1 (h.1.contDiff_fullHopfCole_x hε (fun z ↦ (hu₀_bd z).1) ht)
    have hp_riccati : ∀ y : ℝ, ε * deriv p y + (p y) ^ 2 ≤ M ^ 2 := fun y ↦ by
      have hpde := h.1.fullHopfCole_eikonal_pde hε (fun z ↦ (hu₀_bd z).1) ht_pos y
      have hv_pos : 0 < v t y := h.1.1.v_pos hv₀_pos t ht y
      have hdt := hdt_le y
      dsimp only [p, C₁] at hpde hdt ⊢
      linarith
    have h_upper : p x ≤ M := by
      let g : ℝ → ℝ := fun s ↦ p (x + s)
      have hg_cd : ContDiff ℝ 1 g := hp_cd.comp (contDiff_const.add contDiff_id)
      have hderiv_g : ∀ s : ℝ, deriv g s = deriv p (x + s) := fun s ↦ by
        have h1 : HasDerivAt (fun r ↦ p (x + r)) (deriv p (x + s) * (0 + 1)) s :=
          ((hp_cd.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp s
            ((hasDerivAt_const s x).add (hasDerivAt_id s))
        exact h1.deriv.trans (by ring)
      have hg0 : g 0 ≤ M := riccati_le_of_deriv_add_sq_le hε hM_pos hg_cd fun s ↦ by
        rw [hderiv_g s]
        have hr := hp_riccati (x + s)
        dsimp only [g]
        linarith
      simpa [g] using hg0
    have h_lower : -p x ≤ M := by
      let g : ℝ → ℝ := fun s ↦ -p (x - s)
      have hg_cd : ContDiff ℝ 1 g := (hp_cd.comp (contDiff_const.sub contDiff_id)).neg
      have hderiv_g : ∀ s : ℝ, deriv g s = deriv p (x - s) := fun s ↦ by
        have h1 : HasDerivAt (fun r ↦ p (x - r)) (deriv p (x - s) * (0 - 1)) s :=
          ((hp_cd.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp s
            ((hasDerivAt_const s x).sub (hasDerivAt_id s))
        exact h1.neg.deriv.trans (by ring)
      have hg0 : g 0 ≤ M := riccati_le_of_deriv_add_sq_le hε hM_pos hg_cd fun s ↦ by
        rw [hderiv_g s]
        have hr := hp_riccati (x - s)
        dsimp only [g]
        nlinarith [sq_nonneg (p (x - s))]
      simpa [g] using hg0
    exact abs_le.mpr ⟨by linarith, h_upper⟩

/-! ### Global linear-in-$|x|$ lower bound (`\eqref{bd:phiup}` LHS) -/

/-- Global subsolution lower bound (`\eqref{bd:phiup}` LHS): for every $t \ge 0$ and
$x \in \mathbb{R}$,
$-(\mu + \varepsilon C_0) t - C_0 \sqrt{1 + x^2} - C_0 \le \varphi_\varepsilon(t, x)$. -/
theorem IsSmoothHopfColeSol.fullHopfCole_lower_bound {ε μ C₀ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    -(μ + ε * C₀) * t - C₀ * Real.sqrt (1 + x ^ 2) - C₀ ≤ fullHopfCole ε u t x := by
  have hdx_all : ∀ s, 0 ≤ s → ∀ y,
      |deriv (fullHopfCole ε u s) y| ≤ Real.sqrt (C₀ + C₀ ^ 2 + Real.exp C₀ + μ) :=
    fun s hs y ↦ h.fullHopfCole_abs_deriv_x_le hAssump hs y
  obtain ⟨hFull, _, _, _, _, _⟩ := h
  obtain ⟨hε, hμ, hC₀, _, _, hu₀_bd, _, _, hv₀_pos, _, _, hφ₀_lo, _, _⟩ := hAssump
  let T : ℝ := t + 1
  have hT : 0 < T := by positivity
  obtain ⟨β, hβ⟩ := hFull.2.2.2.2.2.2 T hT
  let φ : ℝ → ℝ → ℝ := fullHopfCole ε u
  let L_x : ℝ := Real.sqrt (C₀ + C₀ ^ 2 + Real.exp C₀ + μ)
  have hφ_cont : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ) := by
    have hu_pos : ∀ p ∈ Icc 0 T ×ˢ univ, u p.1 p.2 ≠ 0 :=
      fun p hp ↦ (hFull.1.pos_u hε (fun y ↦ (hu₀_bd y).1) p.1 hp.1.1 p.2).ne'
    exact continuousOn_const.mul ((hFull.1.continuousOn_u.mono
      (prod_mono Icc_subset_Ici_self Subset.rfl)).log hu_pos)
  have hφ_x_bd : ∀ s ∈ Icc 0 T, ∀ y, |φ s y| ≤ |φ s 0| + L_x * |y| := fun s hs y ↦ by
    have hcd := hFull.contDiff_fullHopfCole_x hε (fun z ↦ (hu₀_bd z).1) hs.1
    have hdiff : Differentiable ℝ (φ s) := hcd.differentiable (by norm_num)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hdiff.differentiableAt)
      (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hdx_all s hs.1 z)
      (convex_segment 0 y) (left_mem_segment ℝ 0 y) (right_mem_segment ℝ 0 y)
    simp only [Real.norm_eq_abs, sub_zero] at hmvt
    have habs : |φ s y| ≤ |φ s 0| + |φ s y - φ s 0| := by
      linarith [abs_sub_abs_le_abs_sub (φ s y) (φ s 0)]
    linarith
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hφ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc 0 T) fun s hs ↦ ⟨hs, mem_univ 0⟩)
  let K₁ : ℝ := μ + ε * C₀
  let K₂ : ℝ := 2 * ε + 1
  have hK₂ : 0 < K₂ := by positivity
  suffices hα_all : ∀ α > 0,
      -K₁ * t - C₀ * regAbs 1 x - C₀ - α * Real.exp (K₂ * t) * (1 + x ^ 2) ≤ φ t x by
    have hlim : Tendsto (fun n : ℕ ↦ -K₁ * t - C₀ * regAbs 1 x - C₀ -
        (1 / ((n : ℝ) + 1)) * Real.exp (K₂ * t) * (1 + x ^ 2)) atTop
        (𝓝 (-K₁ * t - C₀ * regAbs 1 x - C₀)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (Real.exp (K₂ * t) * (1 + x ^ 2)))
          atTop (𝓝 0) := by
        simpa using hdiv.mul_const (Real.exp (K₂ * t) * (1 + x ^ 2))
      simpa [mul_assoc] using tendsto_const_nhds.sub h0
    have hle := le_of_tendsto' hlim fun n ↦ hα_all (1 / ((n : ℝ) + 1)) (by positivity)
    simpa [K₁, regAbs] using hle
  intro α hα
  let w : ℝ → ℝ → ℝ := fun s y ↦
    -K₁ * s - C₀ * regAbs 1 y - C₀ - α * Real.exp (K₂ * s) * (1 + y ^ 2)
  let b : ℝ → ℝ → ℝ := fun s y ↦ deriv (w s) y + deriv (φ s) y
  have hw_dt : ∀ s y, HasDerivAt (fun r ↦ w r y)
      (-K₁ - α * K₂ * Real.exp (K₂ * s) * (1 + y ^ 2)) s := fun s y ↦ by
    have hd1 : HasDerivAt (fun r ↦ -K₁ * r - C₀ * regAbs 1 y - C₀) (-K₁) s := by
      simpa using (((hasDerivAt_id s).const_mul (-K₁)).sub_const (C₀ * regAbs 1 y)).sub_const C₀
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (K₂ * r)) (K₂ * Real.exp (K₂ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul K₂).exp
    have hd2 : HasDerivAt (fun r ↦ α * Real.exp (K₂ * r) * (1 + y ^ 2))
        (α * K₂ * Real.exp (K₂ * s) * (1 + y ^ 2)) s :=
      ((hexp.const_mul α).mul_const (1 + y ^ 2)).congr_deriv (by ring)
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hw_dx : ∀ s y, HasDerivAt (w s)
      (-C₀ * deriv (regAbs 1) y - 2 * α * Real.exp (K₂ * s) * y) y := fun s y ↦ by
    have hd1 : HasDerivAt (fun z ↦ -K₁ * s - C₀ * regAbs 1 z - C₀)
        (-C₀ * deriv (regAbs 1) y) y := by
      have h1 := ((hasDerivAt_regAbs zero_lt_one y).const_mul C₀).const_sub (-K₁ * s)
      rw [deriv_regAbs_eq zero_lt_one y]
      exact (h1.sub_const C₀).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun z ↦ α * Real.exp (K₂ * s) * (1 + z ^ 2))
        (2 * α * Real.exp (K₂ * s) * y) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * y) y := by
        simpa using ((hasDerivAt_pow 2 y).const_add (1 : ℝ))
      exact (h1.const_mul (α * Real.exp (K₂ * s))).congr_deriv (by ring)
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hw_dx2 : ∀ s y, HasDerivAt (deriv (w s))
      (-C₀ * deriv (deriv (regAbs 1)) y - 2 * α * Real.exp (K₂ * s)) y := fun s y ↦ by
    have hd_sub := ((hasDerivAt_deriv_regAbs zero_lt_one y).const_mul (-C₀)).sub
      ((hasDerivAt_id y).const_mul (2 * α * Real.exp (K₂ * s)))
    have hd1 : HasDerivAt (fun z ↦ -C₀ * deriv (regAbs 1) z - 2 * α * Real.exp (K₂ * s) * z)
        (-C₀ * deriv (deriv (regAbs 1)) y - 2 * α * Real.exp (K₂ * s)) y :=
      (hd_sub.congr_deriv (by rw [deriv2_regAbs_eq zero_lt_one y, mul_one])).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp only [Pi.sub_apply, id_eq])
    exact hd1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (hw_dx s z).deriv)
  have hw_cd : ∀ s y, ContDiffAt ℝ 2 (w s) y := fun s y ↦ by
    have h2 : ContDiff ℝ (1 + 1) (w s) := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun z ↦ (hw_dx s z).differentiableAt, by simp, ?_⟩
      rw [contDiff_one_iff_deriv]
      refine ⟨fun z ↦ (hw_dx2 s z).differentiableAt, ?_⟩
      have heq : deriv (deriv (w s)) = fun z ↦
          -C₀ * deriv (deriv (regAbs 1)) z - 2 * α * Real.exp (K₂ * s) :=
        funext fun z ↦ (hw_dx2 s z).deriv
      rw [heq]
      have hd2_eq : deriv (deriv (regAbs 1)) = fun z ↦ 1 ^ 2 / (regAbs 1 z) ^ 3 :=
        funext fun z ↦ deriv2_regAbs_eq zero_lt_one z
      rw [hd2_eq]
      have hc : Continuous (regAbs 1) := by unfold regAbs; fun_prop
      exact (continuous_const.mul (continuous_const.div (hc.pow 3)
        fun z ↦ (pow_pos (regAbs_pos zero_lt_one z) 3).ne')).sub continuous_const
    exact h2.contDiffAt
  have hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ univ) := by
    have hc1 : Continuous (fun p : ℝ × ℝ ↦ -K₁ * p.1 - C₀ * regAbs 1 p.2 - C₀) := by
      dsimp only [regAbs]; fun_prop
    have hc2 : Continuous (fun p : ℝ × ℝ ↦ α * Real.exp (K₂ * p.1) * (1 + p.2 ^ 2)) := by
      fun_prop
    exact (hc1.sub hc2).continuousOn
  have hcomp := TauCeti.PDE.le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ ε) (b := b) (c := fun _ _ ↦ 0) (u := w) (v := φ) (T := T)
    (Lam := ε) (β := C₀ + 2 * α * Real.exp (K₂ * T) + |β|) (γ := 0)
    (fun _ _ _ ↦ hε.le)
    (fun _ _ y ↦ by nlinarith [sq_nonneg y])
    (fun s hs y ↦ by
      dsimp only [b]
      rw [(hw_dx s y).deriv]
      have h1 : |-C₀ * deriv (regAbs 1) y - 2 * α * Real.exp (K₂ * s) * y| ≤
          C₀ + 2 * α * Real.exp (K₂ * T) * |y| := by
        have ha1 : |-C₀ * deriv (regAbs 1) y| ≤ C₀ := by
          rw [abs_mul, abs_neg, abs_of_pos hC₀]
          nlinarith [abs_deriv_regAbs_le_one zero_lt_one y]
        have ha2 : |2 * α * Real.exp (K₂ * s) * y| ≤ 2 * α * Real.exp (K₂ * T) * |y| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * α * Real.exp (K₂ * s))]
          have hexp : Real.exp (K₂ * s) ≤ Real.exp (K₂ * T) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hK₂.le)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp (by positivity)) (abs_nonneg y)
        linarith [abs_sub (-C₀ * deriv (regAbs 1) y) (2 * α * Real.exp (K₂ * s) * y)]
      have h2 : |deriv (φ s) y| ≤ |β| * (1 + |y|) :=
        (hβ s ⟨hs.1.le, hs.2.le⟩ y).trans
          (mul_le_mul_of_nonneg_right (le_abs_self β) (by positivity))
      calc |-C₀ * deriv (regAbs 1) y - 2 * α * Real.exp (K₂ * s) * y + deriv (φ s) y|
          ≤ |-C₀ * deriv (regAbs 1) y - 2 * α * Real.exp (K₂ * s) * y| + |deriv (φ s) y| :=
            abs_add_le _ _
        _ ≤ (C₀ + 2 * α * Real.exp (K₂ * T) * |y|) + |β| * (1 + |y|) := add_le_add h1 h2
        _ ≤ (C₀ + 2 * α * Real.exp (K₂ * T) + |β|) * (1 + |y|) := by
            nlinarith [abs_nonneg y, Real.exp_pos (K₂ * T)])
    (fun _ _ _ ↦ le_rfl)
    hw_cont hφ_cont
    (by
      refine ⟨M₀ + L_x ^ 2 / (4 * α), ?_⟩
      rintro _ ⟨⟨s, y⟩, ⟨hs, _⟩, rfl⟩
      simp only [Pi.sub_apply, Function.uncurry_apply_pair]
      have hφ_bd := hφ_x_bd s hs y
      have hM : |φ s 0| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ s hs
      have hφ_lo : -(M₀ + L_x * |y|) ≤ φ s y := by linarith [(abs_le.mp hφ_bd).1]
      have hw_hi : w s y ≤ -α * (1 + y ^ 2) := by
        have hs0 : 0 ≤ s := hs.1
        have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; positivity
        have h1 : 0 ≤ K₁ * s := mul_nonneg hK₁_nn hs0
        have h2 : 0 ≤ C₀ * regAbs 1 y := mul_nonneg hC₀.le (regAbs_pos zero_lt_one y).le
        have hexp1 : 1 ≤ Real.exp (K₂ * s) := Real.one_le_exp (mul_nonneg hK₂.le hs0)
        have h3 : α * (1 + y ^ 2) ≤ α * Real.exp (K₂ * s) * (1 + y ^ 2) := by
          calc α * (1 + y ^ 2) = α * 1 * (1 + y ^ 2) := by ring
            _ ≤ α * Real.exp (K₂ * s) * (1 + y ^ 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hα.le) (by positivity)
        dsimp only [w]
        linarith
      have hlin_quad : L_x * |y| - α * y ^ 2 ≤ L_x ^ 2 / (4 * α) := by
        rw [le_div_iff₀ (by positivity)]
        have hid : (L_x * |y| - α * y ^ 2) * (4 * α) = L_x ^ 2 - 4 * (α * |y| - L_x / 2) ^ 2 := by
          rw [← sq_abs y]; ring
        linarith [sq_nonneg (α * |y| - L_x / 2)]
      have hα_nn : 0 ≤ α := hα.le
      linarith)
    (fun s _ y ↦ hw_cd s y)
    (fun s hs y ↦ (hFull.contDiff_fullHopfCole_x hε (fun z ↦ (hu₀_bd z).1) hs.1.le).contDiffAt)
    (fun s _ y ↦ (hw_dt s y).differentiableAt)
    (fun s hs y ↦
      (hFull.1.hasDerivAt_fullHopfCole_t hε (fun z ↦ (hu₀_bd z).1) hs.1 y).differentiableAt)
    (fun s hs y ↦ by
      rw [(hw_dt s y).deriv, (hw_dx2 s y).deriv, (hw_dx s y).deriv, zero_mul, add_zero, zero_mul,
        add_zero]
      have hpde := hFull.fullHopfCole_eikonal_pde hε (fun z ↦ (hu₀_bd z).1) hs.1 y
      have hv_pos : 0 < v s y := hFull.1.v_pos hv₀_pos s hs.1.le y
      have hd2_le : deriv (deriv (regAbs 1)) y ≤ 1 := by
        simpa using (deriv2_regAbs_bounds zero_lt_one y).2
      have hdiff_sq : (deriv (w s) y) ^ 2 - (deriv (φ s) y) ^ 2 =
          b s y * (deriv (w s) y - deriv (φ s) y) := by
        dsimp only [b]; ring
      rw [(hw_dx s y).deriv] at hdiff_sq
      have hsub_eq : deriv (fun r ↦ φ r y) s - ε * deriv (deriv (φ s)) y =
          (deriv (φ s) y) ^ 2 + v s y - μ := by linarith
      have hexp1 : 1 ≤ Real.exp (K₂ * s) := Real.one_le_exp (mul_nonneg hK₂.le hs.1.le)
      have h1 : α * Real.exp (K₂ * s) * (2 * ε - K₂ * (1 + y ^ 2)) ≤ 0 := by
        have : 2 * ε - K₂ * (1 + y ^ 2) ≤ 0 := by dsimp only [K₂]; nlinarith [sq_nonneg y]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.le (Real.exp_pos _).le) this
      have h2 : -K₁ + ε * C₀ ≤ -μ := by dsimp only [K₁]; linarith
      have h3 : -ε * C₀ - 2 * ε * α * Real.exp (K₂ * s) ≤
          ε * (-C₀ * deriv (deriv (regAbs 1)) y - 2 * α * Real.exp (K₂ * s)) := by
        have hd2_mul : ε * C₀ * deriv (deriv (regAbs 1)) y ≤ ε * C₀ * 1 :=
          mul_le_mul_of_nonneg_left hd2_le (by positivity)
        linarith [show ε * (-C₀ * deriv (deriv (regAbs 1)) y - 2 * α * Real.exp (K₂ * s)) =
          -(ε * C₀ * deriv (deriv (regAbs 1)) y) - 2 * ε * α * Real.exp (K₂ * s) by ring]
      nlinarith [sq_nonneg (deriv (w s) y)])
    (fun y ↦ by
      dsimp only [w, φ]
      have h1 : |y| ≤ regAbs 1 y := abs_le_regAbs 1 y
      have h2 : 0 ≤ α * Real.exp (K₂ * 0) * (1 + y ^ 2) := by positivity
      have h3 : -C₀ * (1 + |y|) ≤ fullHopfCole ε u 0 y := by
        simpa [fullHopfCole_def, hFull.1.u_zero y] using hφ₀_lo y
      nlinarith)
  exact hcomp ⟨ht, by linarith⟩ x

/-! ### Uniform $L^1((0, T) \times (-R, R))$ bound on $\partial_t \varphi_\varepsilon$
(`\eqref{bd:dxphi}`) -/

/-- Uniform $L^1((0, T) \times (-R, R))$ bound on $\partial_t \varphi_\varepsilon$
(`\eqref{bd:dxphi}`, $p = 1$). -/
theorem IsSmoothHopfColeSol.fullHopfCole_deriv_t_l1_bound {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    let C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
    (∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole ε u s x) t|) ≤
      (2 * R) * (2 * C₁ * T + C₀ + (μ + C₀) * T + C₀ * Real.sqrt (1 + R ^ 2) + C₀) := by
  intro C₁
  have hdt_le_all : ∀ s, 0 ≤ s → ∀ y,
      deriv (fun r ↦ fullHopfCole ε u r y) s ≤ C₀ + C₀ ^ 2 + Real.exp C₀ :=
    fun s hs y ↦ h.fullHopfCole_deriv_t_le hAssump hs y
  have hlo_all := fun x ↦ h.fullHopfCole_lower_bound hAssump hT x
  obtain ⟨hFull, hdt_cont, _, _, _, _⟩ := h
  obtain ⟨hε, hμ, hC₀, _, _, hu₀_bd, _, _, _, _, _, _, _, _⟩ := hAssump
  let φ : ℝ → ℝ → ℝ := fullHopfCole ε u
  have h_inner : ∀ x ∈ Icc (-R) R,
      (∫ t in (0 : ℝ)..T, |deriv (fun s ↦ φ s x) t|) ≤
        2 * C₁ * T + C₀ + (μ + C₀) * T + C₀ * Real.sqrt (1 + R ^ 2) + C₀ := fun x hx ↦ by
    have hpt : ∀ t ∈ Icc (0 : ℝ) T,
        |deriv (fun s ↦ φ s x) t| ≤ 2 * C₁ - deriv (fun s ↦ φ s x) t := fun t ht ↦ by
      have h1 := hdt_le_all t ht.1 x
      have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
      rw [abs_le]
      constructor <;> linarith
    have hdt_uc : ContinuousOn (fun t ↦ deriv (fun s ↦ φ s x) t) (Icc 0 T) :=
      hdt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (s := Icc 0 T) fun t ht ↦ ⟨ht.1, mem_univ x⟩
    have hφ_uc : ContinuousOn (fun t ↦ φ t x) (Icc 0 T) := by
      have hu_pos : ∀ p ∈ Icc 0 T ×ˢ univ, u p.1 p.2 ≠ 0 :=
        fun p hp ↦ (hFull.1.pos_u hε (fun z ↦ (hu₀_bd z).1) p.1 hp.1.1 p.2).ne'
      have hjoint : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ) :=
        continuousOn_const.mul ((hFull.1.continuousOn_u.mono
          (prod_mono Icc_subset_Ici_self Subset.rfl)).log hu_pos)
      exact hjoint.comp (continuous_id.prodMk continuous_const).continuousOn
        (s := Icc 0 T) fun t ht ↦ ⟨⟨ht.1, ht.2⟩, mem_univ x⟩
    have hftc : (∫ t in (0 : ℝ)..T, deriv (fun s ↦ φ s x) t) = φ T x - φ 0 x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hφ_uc
        (fun t ht ↦ by
          have hd := hFull.1.hasDerivAt_fullHopfCole_t hε (fun z ↦ (hu₀_bd z).1) ht.1 x
          exact hd.deriv ▸ hd)
        (hdt_uc.intervalIntegrable_of_Icc hT)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hT
      (hdt_uc.abs.intervalIntegrable_of_Icc hT)
      ((continuousOn_const.sub hdt_uc).intervalIntegrable_of_Icc hT) hpt
    change (∫ t in (0 : ℝ)..T, |deriv (fun s ↦ φ s x) t|) ≤
      ∫ t in (0 : ℝ)..T, ((2 * C₁) - deriv (fun s ↦ φ s x) t) at hmono
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hdt_uc.intervalIntegrable_of_Icc hT),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, hftc] at hmono
    have hφ₀_le : φ 0 x ≤ C₀ := by
      have hu₀_pos := (hu₀_bd x).1
      have hεu₀_le : ε * u₀ x ≤ C₀ := (hu₀_bd x).2
      have hlog_le : Real.log (u₀ x) ≤ Real.log (C₀ / ε) :=
        Real.log_le_log hu₀_pos ((le_div_iff₀' hε).mpr hεu₀_le)
      have hC₀_div : ε * Real.log (C₀ / ε) ≤ C₀ := by
        have h1 : Real.log (C₀ / ε) ≤ C₀ / ε := (Real.log_le_sub_one_of_pos (div_pos hC₀ hε)).trans
          (by linarith)
        calc ε * Real.log (C₀ / ε) ≤ ε * (C₀ / ε) := mul_le_mul_of_nonneg_left h1 hε.le
          _ = C₀ := mul_div_cancel₀ C₀ hε.ne'
      have h0 : φ 0 x = ε * Real.log (u₀ x) := by simp [φ, fullHopfCole_def, hFull.1.u_zero x]
      nlinarith
    have hφT_lo : -(μ + C₀) * T - C₀ * Real.sqrt (1 + R ^ 2) - C₀ ≤ φ T x := by
      have h1 := hlo_all x
      have hsq : Real.sqrt (1 + x ^ 2) ≤ Real.sqrt (1 + R ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
      have hepsC₀ : ε * C₀ * T ≤ C₀ * T := by
        rw [mul_assoc]
        simpa using mul_le_mul_of_nonneg_right hε1 (mul_nonneg hC₀.le hT)
      dsimp only [φ]
      nlinarith
    linarith
  have h_inner_cont : Continuous (fun x ↦ ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ φ s x) t|) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T) |>.prod
      (isCompact_Icc (a := x - 1) (b := x + 1))).exists_bound_of_continuousOn
      (hdt_cont.abs.mono fun p hp ↦ ⟨hp.1.1, mem_univ p.2⟩)
    exact intervalIntegral.continuousAt_of_dominated_interval
      (F := fun y t ↦ |deriv (fun s ↦ φ s y) t|)
      (Eventually.of_forall fun y ↦ by
        rw [Set.uIoc_of_le hT]
        exact ((hdt_cont.abs.comp (continuous_id.prodMk continuous_const).continuousOn
          (s := Icc 0 T) fun t ht ↦ ⟨ht.1, mem_univ y⟩).aestronglyMeasurable
            measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (Filter.eventually_of_mem (Metric.ball_mem_nhds x zero_lt_one) fun y hy ↦
        ae_of_all _ fun t ht ↦ by
          rw [Set.uIoc_of_le hT] at ht
          rw [Real.norm_eq_abs, abs_abs]
          have hy_mem : y ∈ Icc (x - 1) (x + 1) := by
            have hd := abs_lt.mp (by simpa [Real.dist_eq] using hy)
            exact ⟨by linarith, by linarith⟩
          simpa [Real.norm_eq_abs] using hM (t, y) ⟨⟨ht.1.le, ht.2⟩, hy_mem⟩)
      intervalIntegrable_const
      (ae_of_all _ fun t ht ↦ by
        rw [Set.uIoc_of_le hT] at ht
        have hslice : Continuous (fun y ↦ |deriv (fun s ↦ φ s y) t|) :=
          continuousOn_univ.mp
            (hdt_cont.abs.comp (continuous_const.prodMk continuous_id).continuousOn
              (s := univ) fun y _ ↦ ⟨ht.1.le, mem_univ y⟩)
        exact hslice.continuousAt)
  have h_outer := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ R)
    (h_inner_cont.intervalIntegrable (-R) R) intervalIntegrable_const h_inner
  rw [intervalIntegral.integral_const, smul_eq_mul] at h_outer
  linarith [show (R - -R) * (2 * C₁ * T + C₀ + (μ + C₀) * T + C₀ * Real.sqrt (1 + R ^ 2) + C₀) =
    (2 * R) * (2 * C₁ * T + C₀ + (μ + C₀) * T + C₀ * Real.sqrt (1 + R ^ 2) + C₀) by ring]

/-! ### Logarithmic upper bound on $\varphi_\varepsilon$ (`\eqref{bd:phiup}` RHS) -/

/-- Logarithmic upper bound on $\varphi_\varepsilon(t, x)$ (`\eqref{bd:phiup}` RHS) from any
spatial Lipschitz constant $L$ and the local mass bound `\eqref{bd:epsu}`:
$\varphi_\varepsilon(t, x) \le 2 \varepsilon \ln(1 / \varepsilon) + C\,\varepsilon$
uniformly in $x \in \mathbb{R}$, $t \ge 0$, and $0 < \varepsilon \le 1$. -/
theorem IsClassicalFullSol.fullHopfCole_upper_bound_of_lipschitz {ε μ C₀ L : ℝ}
    (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {t : ℝ} (ht : 0 ≤ t)
    (hlip : ∀ y, |deriv (fullHopfCole ε u t) y| ≤ L) (x : ℝ) :
    let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
    let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
    let K_mass : ℝ := 3 * C₀ + 12 * Real.exp (M₁ + 2 * C₀) + 60 * (C₀ + M₁)
    fullHopfCole ε u t x ≤
      2 * ε * Real.log (1 / ε) + ε * Real.log (Real.exp 1 * max L 1 * K_mass) := by
  intro B₀ M₁ K_mass
  have hmass := h.eps_integral_u_shifted_interval_le hε1 hAssump ht zero_lt_one x
  obtain ⟨hε, hμ, hC₀, _, _, hu₀_bd, _, _, _, _, _, _, _, _⟩ := hAssump
  have hM₁_nn : 0 ≤ M₁ := hC₀.le.trans (le_max_left _ _)
  have hK_pos : 0 < K_mass := by dsimp only [K_mass]; positivity
  let L' : ℝ := max L 1
  have hL'_ge1 : 1 ≤ L' := le_max_right L 1
  have hL'_pos : 0 < L' := by positivity
  let b : ℝ := x + ε / L'
  have hab : x ≤ b := by dsimp only [b]; linarith [div_pos hε hL'_pos]
  have hsub_le1 : ε / L' ≤ 1 := (div_le_one hL'_pos).mpr (hε1.trans hL'_ge1)
  have hcd := h.contDiff_fullHopfCole_x hε (fun z ↦ (hu₀_bd z).1) ht
  have hdiff : Differentiable ℝ (fullHopfCole ε u t) := hcd.differentiable (by norm_num)
  have hptwise : ∀ y ∈ Icc x b,
      Real.exp (-1) * Real.exp (fullHopfCole ε u t x / ε) ≤ u t y := fun y hy ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hdiff.differentiableAt)
      (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hlip z)
      (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    rw [Real.norm_eq_abs] at hmvt
    have hyx_nn : 0 ≤ y - x := sub_nonneg.mpr hy.1
    have hyx_le : y - x ≤ ε / L' := by dsimp only [b] at hy; linarith [hy.2]
    have hφ_ge : fullHopfCole ε u t x - ε ≤ fullHopfCole ε u t y := by
      have h1 : |fullHopfCole ε u t y - fullHopfCole ε u t x| ≤ L * (y - x) := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hyx_nn] using hmvt
      have h2 : L * (y - x) ≤ L' * (ε / L') :=
        mul_le_mul (le_max_left L 1) hyx_le hyx_nn hL'_pos.le
      have h3 : L' * (ε / L') = ε := mul_div_cancel₀ ε hL'_pos.ne'
      linarith [(abs_le.mp h1).1]
    have hdiv_ge : fullHopfCole ε u t x / ε - 1 ≤ fullHopfCole ε u t y / ε := by
      rw [sub_le_iff_le_add]
      have := div_le_div_of_nonneg_right hφ_ge hε.le
      have h1 : (fullHopfCole ε u t x - ε) / ε = fullHopfCole ε u t x / ε - 1 := by
        field_simp [hε.ne']
      linarith
    have hu_eq : u t y = Real.exp (fullHopfCole ε u t y / ε) := by
      rw [fullHopfCole_def, mul_div_cancel_left₀ _ hε.ne',
        Real.exp_log (h.1.pos_u hε (fun z ↦ (hu₀_bd z).1) t ht y)]
    rw [hu_eq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hint_sub : (ε / L') * (Real.exp (-1) * Real.exp (fullHopfCole ε u t x / ε)) ≤
      ∫ y in x..b, u t y := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hab
      intervalIntegrable_const ((h.2.1 t ht).continuous.intervalIntegrable x b) hptwise
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hb_sub : b - x = ε / L' := by dsimp only [b]; ring
    rwa [hb_sub] at h1
  have hint_R : (∫ y in x..b, u t y) ≤ ∫ y in (x - 1)..(x + 1), u t y := by
    rw [intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le (by linarith : x - 1 ≤ x + 1)]
    exact setIntegral_mono_set
      ((h.2.1 t ht).continuous.integrableOn_Ioc (μ := volume))
      (ae_of_all _ fun y ↦ h.1.nonneg_u hε (fun z ↦ (hu₀_bd z).1.le) t ht y)
      (Eventually.of_forall fun y hy ↦ by
        dsimp only [b] at hy
        exact ⟨by linarith [hy.1], by linarith [hy.2, hsub_le1]⟩)
  have h1_mass : (ε ^ 2 / L') * Real.exp (-1) * Real.exp (fullHopfCole ε u t x / ε) ≤ K_mass := by
    have h2 := mul_le_mul_of_nonneg_left (hint_sub.trans hint_R) hε.le
    have h2' : (ε ^ 2 / L') * Real.exp (-1) * Real.exp (fullHopfCole ε u t x / ε) ≤
        ε * ∫ y in (x - 1)..(x + 1), u t y := by
      linarith [show ε * (ε / L' * (Real.exp (-1) * Real.exp (fullHopfCole ε u t x / ε))) =
        (ε ^ 2 / L') * Real.exp (-1) * Real.exp (fullHopfCole ε u t x / ε) by ring]
    dsimp only [K_mass, M₁, B₀] at hmass ⊢
    simp only [mul_one, div_one] at hmass
    exact h2'.trans hmass
  have hexp_le : Real.exp (fullHopfCole ε u t x / ε) ≤ Real.exp 1 * L' * K_mass / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε)]
    have h3 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have h4 : Real.exp (fullHopfCole ε u t x / ε) * ε ^ 2 =
        Real.exp 1 * L' * ((ε ^ 2 / L') * Real.exp (-1) * Real.exp (fullHopfCole ε u t x / ε)) := by
      calc Real.exp (fullHopfCole ε u t x / ε) * ε ^ 2
          = (Real.exp 1 * Real.exp (-1)) * Real.exp (fullHopfCole ε u t x / ε) * ε ^ 2 := by
              rw [h3, one_mul]
        _ = Real.exp 1 * L' *
              ((ε ^ 2 / L') * Real.exp (-1) * Real.exp (fullHopfCole ε u t x / ε)) := by
              field_simp [hL'_pos.ne']
    rw [h4]
    exact mul_le_mul_of_nonneg_left h1_mass (by positivity)
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp, div_le_iff₀' hε] at hlog
  have hlog_split : Real.log (Real.exp 1 * L' * K_mass / ε ^ 2) =
      2 * Real.log (1 / ε) + Real.log (Real.exp 1 * L' * K_mass) := by
    rw [div_eq_mul_inv, Real.log_mul (by positivity) (inv_ne_zero (sq_pos_of_pos hε).ne'),
      Real.log_inv, Real.log_pow, one_div, Real.log_inv]
    ring
  rw [hlog_split] at hlog
  linarith [show ε * (2 * Real.log (1 / ε) + Real.log (Real.exp 1 * L' * K_mass)) =
    2 * ε * Real.log (1 / ε) + ε * Real.log (Real.exp 1 * L' * K_mass) by ring]

/-- Logarithmic upper bound on $\varphi_\varepsilon(t, x)$ (`\eqref{bd:phiup}` RHS) for smooth
solutions of `\eqref{eq:full}`:
$\varphi_\varepsilon(t, x) \le 2 \varepsilon \ln(1 / \varepsilon) + C\,\varepsilon$
uniformly in $x \in \mathbb{R}$, $t \ge 0$, and $0 < \varepsilon \le 1$. -/
theorem IsSmoothHopfColeSol.fullHopfCole_upper_bound {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
    let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
    let L : ℝ := Real.sqrt (C₀ + C₀ ^ 2 + Real.exp C₀ + μ)
    let K_mass : ℝ := 3 * C₀ + 12 * Real.exp (M₁ + 2 * C₀) + 60 * (C₀ + M₁)
    fullHopfCole ε u t x ≤
      2 * ε * Real.log (1 / ε) + ε * Real.log (Real.exp 1 * max L 1 * K_mass) :=
  h.1.fullHopfCole_upper_bound_of_lipschitz hε1 hAssump ht
    (fun y ↦ h.fullHopfCole_abs_deriv_x_le hAssump ht y) x

private lemma fullHopfCole_time_ordered_le {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T s₁ s₂ : ℝ} (hT : 0 < T)
    (hs₁ : s₁ ∈ Icc 0 T) (hs₂ : s₂ ∈ Icc 0 T) (hs_le : s₁ ≤ s₂) (y : ℝ) :
    let C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
    let L : ℝ := Real.sqrt (C₁ + μ)
    |fullHopfCole ε u s₂ y - fullHopfCole ε u s₁ y| ≤
      (C₁ + μ) * (s₂ - s₁) + 3 * L * Real.sqrt (s₂ - s₁) := by
  intro C₁ L
  rcases eq_or_lt_of_le hs_le with rfl | hs_lt
  · simp
  have hdt_le_all : ∀ s, 0 ≤ s → ∀ z,
      deriv (fun r ↦ fullHopfCole ε u r z) s ≤ C₀ + C₀ ^ 2 + Real.exp C₀ :=
    fun s hs z ↦ h.fullHopfCole_deriv_t_le hAssump hs z
  have hdx_le_all : ∀ s, 0 ≤ s → ∀ z,
      |deriv (fullHopfCole ε u s) z| ≤ Real.sqrt (C₀ + C₀ ^ 2 + Real.exp C₀ + μ) :=
    fun s hs z ↦ h.fullHopfCole_abs_deriv_x_le hAssump hs z
  obtain ⟨hFull, hdt_cont, _, _, _, _⟩ := h
  obtain ⟨hε, hμ, hC₀, _, _, hu₀_bd, _, _, hv₀_pos, _, _, _, _, _⟩ := hAssump
  let φ : ℝ → ℝ → ℝ := fullHopfCole ε u
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by dsimp only [C₁]; positivity)
  have h_space : ∀ s ∈ Icc (0 : ℝ) T, ∀ y₁ y₂ : ℝ, |φ s y₂ - φ s y₁| ≤ L * |y₂ - y₁| :=
    fun s hs y₁ y₂ ↦ by
      have hdiff : Differentiable ℝ (φ s) :=
        (hFull.contDiff_fullHopfCole_x hε (fun z ↦ (hu₀_bd z).1) hs.1).differentiable (by norm_num)
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ hdiff.differentiableAt)
        (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hdx_le_all s hs.1 z)
        (convex_segment y₁ y₂) (left_mem_segment ℝ y₁ y₂) (right_mem_segment ℝ y₁ y₂)
      simpa [Real.norm_eq_abs, dist_eq_norm] using hmvt
  have hdt_uc : ContinuousOn (fun s ↦ deriv (fun r ↦ φ r y) s) (Icc s₁ s₂) :=
    hdt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc s₁ s₂) fun s hs ↦ ⟨hs₁.1.trans hs.1, mem_univ y⟩
  have hφ_uc : ContinuousOn (fun s ↦ φ s y) (Icc s₁ s₂) := by
    have hu_pos : ∀ p ∈ Icc 0 T ×ˢ univ, u p.1 p.2 ≠ 0 :=
      fun p hp ↦ (hFull.1.pos_u hε (fun z ↦ (hu₀_bd z).1) p.1 hp.1.1 p.2).ne'
    have hjoint : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ) :=
      continuousOn_const.mul ((hFull.1.continuousOn_u.mono
        (prod_mono Icc_subset_Ici_self Subset.rfl)).log hu_pos)
    exact hjoint.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc s₁ s₂) fun s hs ↦ ⟨⟨hs₁.1.trans hs.1, hs.2.trans hs₂.2⟩, mem_univ y⟩
  have hftc : (∫ s in s₁..s₂, deriv (fun r ↦ φ r y) s) = φ s₂ y - φ s₁ y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_le hφ_uc
      (fun s hs ↦ by
        have hd := hFull.1.hasDerivAt_fullHopfCole_t hε (fun z ↦ (hu₀_bd z).1)
          (hs₁.1.trans_lt hs.1) y
        exact hd.deriv ▸ hd)
      (hdt_uc.intervalIntegrable_of_Icc hs_le)
  have h_up : φ s₂ y - φ s₁ y ≤ C₁ * (s₂ - s₁) := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hs_le
      (hdt_uc.intervalIntegrable_of_Icc hs_le) intervalIntegrable_const
      fun s hs ↦ hdt_le_all s (hs₁.1.trans hs.1) y
    rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  let τ : ℝ := s₂ - s₁
  have hτ : 0 < τ := sub_pos.mpr hs_lt
  let δ : ℝ := Real.sqrt (ε * τ)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : δ ^ 2 = ε * τ := Real.sq_sqrt (by positivity)
  let K_cone : ℝ := μ + ε * L / δ
  let K₂ : ℝ := 2 * ε + 1
  have hK₂ : 0 < K₂ := by positivity
  have hφ_cont_all : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ) := by
    have hu_pos : ∀ p ∈ Icc 0 T ×ˢ univ, u p.1 p.2 ≠ 0 :=
      fun p hp ↦ (hFull.1.pos_u hε (fun z ↦ (hu₀_bd z).1) p.1 hp.1.1 p.2).ne'
    exact continuousOn_const.mul ((hFull.1.continuousOn_u.mono
      (prod_mono Icc_subset_Ici_self Subset.rfl)).log hu_pos)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hφ_cont_all.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc 0 T) fun s hs ↦ ⟨hs, mem_univ y⟩)
  suffices h_lo : φ s₁ y - L * δ - K_cone * τ ≤ φ s₂ y by
    have hδ_le : δ ≤ Real.sqrt τ := by
      dsimp only [δ]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h_eps_div : ε * τ / δ ≤ Real.sqrt τ := by
      rw [div_le_iff₀ hδ]
      have h1 : ε * τ ≤ Real.sqrt τ * δ := by
        have hε2 : ε * τ ≤ τ := by nlinarith
        calc ε * τ = Real.sqrt (ε * τ) * Real.sqrt (ε * τ) :=
              (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ Real.sqrt τ * Real.sqrt (ε * τ) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hε2) (Real.sqrt_nonneg _)
          _ = Real.sqrt τ * δ := rfl
      exact h1
    have h_3L : L * δ + (ε * L / δ) * τ ≤ 3 * L * Real.sqrt τ := by
      have h1 : (ε * L / δ) * τ = L * (ε * τ / δ) := by ring
      rw [h1]
      nlinarith [Real.sqrt_nonneg τ]
    rw [abs_le]
    dsimp only [τ, K_cone] at h_lo h_3L
    have hC₁_nn : 0 ≤ C₁ * (s₂ - s₁) := mul_nonneg (by dsimp only [C₁]; positivity) hτ.le
    have hμ_nn : 0 ≤ μ * (s₂ - s₁) := mul_nonneg hμ.le hτ.le
    have h3L_nn : 0 ≤ 3 * L * Real.sqrt (s₂ - s₁) := by positivity
    refine ⟨by linarith, by linarith⟩
  suffices hα_all : ∀ α > 0,
      φ s₁ y - L * regAbs δ (y - y) - K_cone * τ - α * Real.exp (K₂ * τ) * (1 + y ^ 2) ≤
        φ (s₁ + τ) y by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun n : ℕ ↦
        φ s₁ y - L * δ - K_cone * τ -
          (1 / ((n : ℝ) + 1)) * Real.exp (K₂ * τ) * (1 + y ^ 2)) atTop
        (𝓝 (φ s₁ y - L * δ - K_cone * τ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (Real.exp (K₂ * τ) * (1 + y ^ 2)))
          atTop (𝓝 0) := by
        simpa using hdiv.mul_const (Real.exp (K₂ * τ) * (1 + y ^ 2))
      simpa [mul_assoc] using tendsto_const_nhds.sub h0
    exact le_of_tendsto' hlim fun n ↦ by
      have h1 := hα_all (1 / ((n : ℝ) + 1)) (by positivity)
      have hreg0 : regAbs δ (y - y) = δ := by
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          regAbs]
        exact Real.sqrt_sq hδ.le
      rwa [hreg0, show s₁ + τ = s₂ by dsimp only [τ]; ring] at h1
  intro α hα
  let w : ℝ → ℝ → ℝ := fun r z ↦
    φ s₁ y - L * regAbs δ (z - y) - K_cone * r - α * Real.exp (K₂ * r) * (1 + z ^ 2)
  let φs : ℝ → ℝ → ℝ := fun r z ↦ φ (s₁ + r) z
  let b : ℝ → ℝ → ℝ := fun r z ↦ deriv (w r) z + deriv (φs r) z
  have hw_dt : ∀ r z, HasDerivAt (fun s ↦ w s z)
      (-K_cone - α * K₂ * Real.exp (K₂ * r) * (1 + z ^ 2)) r := fun r z ↦ by
    have hd1 : HasDerivAt (fun s ↦ φ s₁ y - L * regAbs δ (z - y) - K_cone * s) (-K_cone) r := by
      simpa using ((hasDerivAt_id r).const_mul K_cone).const_sub (φ s₁ y - L * regAbs δ (z - y))
    have hd2 : HasDerivAt (fun s ↦ α * Real.exp (K₂ * s) * (1 + z ^ 2))
        (α * (Real.exp (K₂ * r) * K₂) * (1 + z ^ 2)) r :=
      ((((hasDerivAt_id r).const_mul K₂).exp.congr_deriv (by dsimp; ring)).const_mul α).mul_const _
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hw_dx : ∀ r z, HasDerivAt (w r)
      (-L * deriv (regAbs δ) (z - y) - 2 * α * Real.exp (K₂ * r) * z) z := fun r z ↦ by
    have hreg_z : HasDerivAt (fun x' ↦ regAbs δ (x' - y)) (deriv (regAbs δ) (z - y)) z := by
      rw [deriv_regAbs_eq hδ (z - y)]
      change HasDerivAt (regAbs δ ∘ fun x' ↦ x' - y) ((z - y) / regAbs δ (z - y)) z
      simpa using (hasDerivAt_regAbs hδ (z - y)).comp z ((hasDerivAt_id z).sub_const y)
    have hd1 : HasDerivAt (fun x' ↦ φ s₁ y - L * regAbs δ (x' - y) - K_cone * r)
        (-L * deriv (regAbs δ) (z - y)) z := by
      convert ((hreg_z.const_mul L).const_sub (φ s₁ y)).sub_const (K_cone * r) using 1
      ring
    have hd2 : HasDerivAt (fun x' ↦ α * Real.exp (K₂ * r) * (1 + x' ^ 2))
        (α * Real.exp (K₂ * r) * (2 * z)) z :=
      (((hasDerivAt_id z).pow 2).const_add (1 : ℝ)).const_mul (α * Real.exp (K₂ * r))
        |>.congr_deriv (by dsimp; ring)
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hw_dx2 : ∀ r z, HasDerivAt (deriv (w r))
      (-L * deriv (deriv (regAbs δ)) (z - y) - 2 * α * Real.exp (K₂ * r)) z := fun r z ↦ by
    have hreg2 : HasDerivAt (fun x' ↦ deriv (regAbs δ) (x' - y))
        (deriv (deriv (regAbs δ)) (z - y)) z := by
      rw [deriv2_regAbs_eq hδ (z - y)]
      change HasDerivAt (deriv (regAbs δ) ∘ fun x' ↦ x' - y) (δ ^ 2 / (regAbs δ (z - y)) ^ 3) z
      simpa using (hasDerivAt_deriv_regAbs hδ (z - y)).comp z ((hasDerivAt_id z).sub_const y)
    have hd1 : HasDerivAt (fun x' ↦ -L * deriv (regAbs δ) (x' - y) - 2 * α * Real.exp (K₂ * r) * x')
        (-L * deriv (deriv (regAbs δ)) (z - y) - 2 * α * Real.exp (K₂ * r)) z := by
      have hd_sub := (hreg2.const_mul (-L)).sub
        ((hasDerivAt_id z).const_mul (2 * α * Real.exp (K₂ * r)))
      refine (hd_sub.congr_deriv (by simp only [mul_one])).congr_of_eventuallyEq
        (Eventually.of_forall fun x' ↦ by simp only [Pi.sub_apply, id_eq])
    exact hd1.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ (hw_dx r x').deriv)
  have hw_cd : ∀ r z, ContDiffAt ℝ 2 (w r) z := fun r z ↦ by
    have h2 : ContDiff ℝ (1 + 1) (w r) := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun x' ↦ (hw_dx r x').differentiableAt, by simp, ?_⟩
      rw [contDiff_one_iff_deriv]
      refine ⟨fun x' ↦ (hw_dx2 r x').differentiableAt, ?_⟩
      have heq : deriv (deriv (w r)) = fun x' ↦
          -L * deriv (deriv (regAbs δ)) (x' - y) - 2 * α * Real.exp (K₂ * r) :=
        funext fun x' ↦ (hw_dx2 r x').deriv
      rw [heq]
      have hd2_eq : deriv (deriv (regAbs δ)) = fun x' ↦ δ ^ 2 / (regAbs δ x') ^ 3 :=
        funext fun x' ↦ deriv2_regAbs_eq hδ x'
      rw [hd2_eq]
      have hc : Continuous (fun x' ↦ regAbs δ (x' - y)) := by dsimp only [regAbs]; fun_prop
      exact (continuous_const.mul (continuous_const.div (hc.pow 3)
        fun x' ↦ (pow_pos (regAbs_pos hδ (x' - y)) 3).ne')).sub continuous_const
    exact h2.contDiffAt
  have hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 τ ×ˢ univ) := by
    have hc1 : Continuous (fun p : ℝ × ℝ ↦
        φ s₁ y - L * regAbs δ (p.2 - y) - K_cone * p.1) := by
      dsimp only [regAbs]; fun_prop
    have hc2 : Continuous (fun p : ℝ × ℝ ↦ α * Real.exp (K₂ * p.1) * (1 + p.2 ^ 2)) := by
      fun_prop
    exact (hc1.sub hc2).continuousOn
  have hφs_cont : ContinuousOn (Function.uncurry φs) (Icc 0 τ ×ˢ univ) := by
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (s₁ + p.1, p.2)) :=
      (continuous_const.add continuous_fst).prodMk continuous_snd
    exact hφ_cont_all.comp hmap.continuousOn (s := Icc 0 τ ×ˢ univ) fun p hp ↦
      ⟨⟨by linarith [hs₁.1, hp.1.1], by dsimp only [τ] at hp; linarith [hp.1.2, hs₂.2]⟩,
        mem_univ p.2⟩
  have hcomp := TauCeti.PDE.le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ ε) (b := b) (c := fun _ _ ↦ 0) (u := w) (v := φs) (T := τ)
    (Lam := ε) (β := L + 2 * α * Real.exp (K₂ * τ) + L) (γ := 0)
    (fun _ _ _ ↦ hε.le)
    (fun _ _ z ↦ by nlinarith [sq_nonneg z])
    (fun r hr z ↦ by
      dsimp only [b, φs]
      rw [(hw_dx r z).deriv]
      have hrT : s₁ + r ∈ Icc 0 T :=
        ⟨by linarith [hs₁.1, hr.1], by dsimp only [τ] at hr; linarith [hr.2, hs₂.2]⟩
      have ha1 : |-L * deriv (regAbs δ) (z - y)| ≤ L := by
        rw [abs_mul, abs_neg, abs_of_pos hL_pos]
        nlinarith [abs_deriv_regAbs_le_one hδ (z - y)]
      have ha2 : |2 * α * Real.exp (K₂ * r) * z| ≤ 2 * α * Real.exp (K₂ * τ) * |z| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * α * Real.exp (K₂ * r))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hr.2])) (by positivity))
          (abs_nonneg z)
      have ha3 : |deriv (fun z' ↦ φ (s₁ + r) z') z| ≤ L := hdx_le_all (s₁ + r) hrT.1 z
      have htri1 := abs_add_le (-L * deriv (regAbs δ) (z - y) - 2 * α * Real.exp (K₂ * r) * z)
        (deriv (fun z' ↦ φ (s₁ + r) z') z)
      have htri2 := abs_sub (-L * deriv (regAbs δ) (z - y)) (2 * α * Real.exp (K₂ * r) * z)
      have hL_nn : 0 ≤ L := hL_pos.le
      have hK_nn : 0 ≤ 2 * α * Real.exp (K₂ * τ) := by positivity
      nlinarith [abs_nonneg z])
    (fun _ _ _ ↦ le_rfl)
    hw_cont hφs_cont
    (by
      have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (φ 0 y)).trans
        (by simpa [Real.norm_eq_abs] using hM₀ 0 ⟨le_rfl, hT.le⟩)
      refine ⟨|φ s₁ y| + (M₀ + L * |y|) + L ^ 2 / α, ?_⟩
      rintro _ ⟨⟨r, z⟩, ⟨hr, _⟩, rfl⟩
      simp only [Pi.sub_apply, Function.uncurry_apply_pair, φs]
      have hrT : s₁ + r ∈ Icc 0 T :=
        ⟨by linarith [hs₁.1, hr.1], by dsimp only [τ] at hr; linarith [hr.2, hs₂.2]⟩
      have hsp := h_space (s₁ + r) hrT 0 z
      rw [sub_zero] at hsp
      have hM : |φ (s₁ + r) 0| ≤ M₀ + L * |y| := by
        have hy0 := h_space (s₁ + r) hrT 0 y
        rw [sub_zero] at hy0
        have hMy : |φ (s₁ + r) y| ≤ M₀ := by
          simpa [Real.norm_eq_abs] using hM₀ (s₁ + r) hrT
        have habs0 : |φ (s₁ + r) 0| ≤ |φ (s₁ + r) y - φ (s₁ + r) 0| + |φ (s₁ + r) y| := by
          simpa [abs_sub_comm] using abs_sub_le (φ (s₁ + r) 0) (φ (s₁ + r) y) 0
        linarith
      have hφ_lo : -(M₀ + L * |y| + L * |z|) ≤ φ (s₁ + r) z := by
        linarith [(abs_le.mp hsp).1, (abs_le.mp hM).1]
      have hw_hi : w r z ≤ |φ s₁ y| - α * (1 + z ^ 2) := by
        have h1 : 0 ≤ L * regAbs δ (z - y) := mul_nonneg hL_pos.le (regAbs_pos hδ (z - y)).le
        have h2 : 0 ≤ K_cone * r := mul_nonneg (by dsimp only [K_cone]; positivity) hr.1
        have hexp1 : 1 ≤ Real.exp (K₂ * r) :=
          Real.one_le_exp (mul_nonneg (by dsimp only [K₂]; positivity) hr.1)
        have hpos_az : 0 < α * (1 + z ^ 2) := by positivity
        have h3 : α * (1 + z ^ 2) ≤ α * Real.exp (K₂ * r) * (1 + z ^ 2) := by
          nlinarith
        dsimp only [w]
        linarith [le_abs_self (φ s₁ y)]
      have hquad : L * |z| - α * z ^ 2 ≤ L ^ 2 / α := by
        have hsq : 0 ≤ (α * |z| - L) ^ 2 := sq_nonneg _
        rw [le_div_iff₀ hα, ← sq_abs z]
        nlinarith [abs_nonneg z]
      linarith)
    (fun r _ z ↦ hw_cd r z)
    (fun r hr z ↦ (hFull.contDiff_fullHopfCole_x hε (fun x' ↦ (hu₀_bd x').1)
      (by linarith [hs₁.1, hr.1])).contDiffAt)
    (fun r _ z ↦ (hw_dt r z).differentiableAt)
    (fun r hr z ↦ by
      have hsr_pos : 0 < s₁ + r := by linarith [hs₁.1, hr.1]
      have hd := (hFull.1.hasDerivAt_fullHopfCole_t hε (fun x' ↦ (hu₀_bd x').1)
        hsr_pos z).comp r ((hasDerivAt_id r).const_add s₁)
      exact hd.differentiableAt)
    (fun r hr z ↦ by
      have hsr_pos : 0 < s₁ + r := by linarith [hs₁.1, hr.1]
      have hφs_dt : deriv (fun s ↦ φs s z) r = deriv (fun s ↦ φ s z) (s₁ + r) := by
        have hd := (hFull.1.hasDerivAt_fullHopfCole_t hε (fun x' ↦ (hu₀_bd x').1)
          hsr_pos z).comp r ((hasDerivAt_id r).const_add s₁)
        exact hd.deriv.trans (by
          rw [(hFull.1.hasDerivAt_fullHopfCole_t hε (fun x' ↦ (hu₀_bd x').1) hsr_pos z).deriv]
          ring)
      rw [(hw_dt r z).deriv, (hw_dx2 r z).deriv, (hw_dx r z).deriv, hφs_dt,
        zero_mul, add_zero, zero_mul, add_zero]
      have hpde := hFull.fullHopfCole_eikonal_pde hε (fun x' ↦ (hu₀_bd x').1) hsr_pos z
      have hv_pos : 0 < v (s₁ + r) z := hFull.1.v_pos hv₀_pos (s₁ + r) hsr_pos.le z
      have hd2_le : deriv (deriv (regAbs δ)) (z - y) ≤ 1 / δ :=
        (deriv2_regAbs_bounds hδ (z - y)).2
      have hdiff_sq : (deriv (w r) z) ^ 2 - (deriv (φ (s₁ + r)) z) ^ 2 =
          b r z * (deriv (w r) z - deriv (φ (s₁ + r)) z) := by
        dsimp only [b, φs]; ring
      rw [(hw_dx r z).deriv] at hdiff_sq
      have hsub_eq : deriv (fun s ↦ φ s z) (s₁ + r) - ε * deriv (deriv (φ (s₁ + r))) z =
          (deriv (φ (s₁ + r)) z) ^ 2 + v (s₁ + r) z - μ := by linarith
      have hexp1 : 1 ≤ Real.exp (K₂ * r) :=
        Real.one_le_exp (mul_nonneg (by dsimp only [K₂]; positivity) hr.1.le)
      have hαe_nn : 0 ≤ α * Real.exp (K₂ * r) := mul_nonneg hα.le (Real.exp_pos _).le
      have h1 : α * Real.exp (K₂ * r) * (2 * ε - K₂ * (1 + z ^ 2)) ≤ 0 := by
        have hneg_fac : 2 * ε - K₂ * (1 + z ^ 2) ≤ 0 := by
          dsimp only [K₂]; nlinarith [sq_nonneg z]
        exact mul_nonpos_of_nonneg_of_nonpos hαe_nn hneg_fac
      have h2 : -K_cone + ε * L * (1 / δ) ≤ -μ := by
        dsimp only [K_cone]; linarith [show ε * L * (1 / δ) = ε * L / δ by ring]
      have h3 : ε * (-L * deriv (deriv (regAbs δ)) (z - y) - 2 * α * Real.exp (K₂ * r)) ≥
          -ε * L * (1 / δ) - 2 * ε * α * Real.exp (K₂ * r) := by
        have hinner : -L * (1 / δ) - 2 * α * Real.exp (K₂ * r) ≤
            -L * deriv (deriv (regAbs δ)) (z - y) - 2 * α * Real.exp (K₂ * r) := by
          have := mul_le_mul_of_nonneg_left hd2_le hL_pos.le
          linarith
        calc -ε * L * (1 / δ) - 2 * ε * α * Real.exp (K₂ * r)
            = ε * (-L * (1 / δ) - 2 * α * Real.exp (K₂ * r)) := by ring
          _ ≤ ε * (-L * deriv (deriv (regAbs δ)) (z - y) - 2 * α * Real.exp (K₂ * r)) :=
              mul_le_mul_of_nonneg_left hinner hε.le
      have hsq_w : 0 ≤ (-L * deriv (regAbs δ) (z - y) - 2 * α * Real.exp (K₂ * r) * z) ^ 2 :=
        sq_nonneg _
      dsimp only [φs]
      linarith)
    (fun z ↦ by
      dsimp only [w, φs]
      rw [add_zero]
      have h1 : |z - y| ≤ regAbs δ (z - y) := abs_le_regAbs δ (z - y)
      have h2 : 0 ≤ α * Real.exp (K₂ * 0) * (1 + z ^ 2) := by positivity
      have hsp := h_space s₁ hs₁ y z
      nlinarith [hL_pos, (abs_le.mp hsp).1])
  exact hcomp ⟨hτ.le, le_rfl⟩ y

/-! ### Uniform space-time modulus of continuity of $\varphi_\varepsilon$ on
$[0, T] \times \mathbb{R}$ -/

/-- Uniform space-time modulus of continuity of $\varphi_\varepsilon$ on $[0, T] \times \mathbb{R}$
(used to extract locally uniform limits via Arzel\`a--Ascoli in Section 3):
$|\varphi_\varepsilon(t_2, x_2) - \varphi_\varepsilon(t_1, x_1)| \le
L |x_2 - x_1| + (C_1 + \mu) |t_2 - t_1| + 3 L \sqrt{|t_2 - t_1|}$
for all $0 \le t_1, t_2 \le T$ and $x_1, x_2 \in \mathbb{R}$,
uniformly in $0 < \varepsilon \le 1$. -/
theorem IsSmoothHopfColeSol.fullHopfCole_modulus_le {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T : ℝ} (hT : 0 < T)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (x₁ x₂ : ℝ) :
    let C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
    let L : ℝ := Real.sqrt (C₁ + μ)
    |fullHopfCole ε u t₂ x₂ - fullHopfCole ε u t₁ x₁| ≤
      L * |x₂ - x₁| + (C₁ + μ) * |t₂ - t₁| + 3 * L * Real.sqrt |t₂ - t₁| := by
  intro C₁ L
  have hdt_le_all : ∀ s, 0 ≤ s → ∀ y,
      deriv (fun r ↦ fullHopfCole ε u r y) s ≤ C₀ + C₀ ^ 2 + Real.exp C₀ :=
    fun s hs y ↦ h.fullHopfCole_deriv_t_le hAssump hs y
  have hdx_le_all : ∀ s, 0 ≤ s → ∀ y,
      |deriv (fullHopfCole ε u s) y| ≤ Real.sqrt (C₀ + C₀ ^ 2 + Real.exp C₀ + μ) :=
    fun s hs y ↦ h.fullHopfCole_abs_deriv_x_le hAssump hs y
  have hε : 0 < ε := hAssump.1
  have hμ : 0 < μ := hAssump.2.1
  have hC₀ : 0 < C₀ := hAssump.2.2.1
  have hu₀_pos : ∀ z, 0 < u₀ z := fun z ↦ (hAssump.2.2.2.2.2.1 z).1
  let φ : ℝ → ℝ → ℝ := fullHopfCole ε u
  have hL_pos : 0 < L :=
    Real.sqrt_pos.mpr (by dsimp only [L, C₁]; exact add_pos (by positivity) hμ)
  have h_space : ∀ s ∈ Icc (0 : ℝ) T, ∀ y₁ y₂ : ℝ, |φ s y₂ - φ s y₁| ≤ L * |y₂ - y₁| :=
    fun s hs y₁ y₂ ↦ by
      have hdiff : Differentiable ℝ (φ s) :=
        (h.1.contDiff_fullHopfCole_x hε hu₀_pos hs.1).differentiable (by norm_num)
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ hdiff.differentiableAt)
        (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hdx_le_all s hs.1 z)
        (convex_segment y₁ y₂) (left_mem_segment ℝ y₁ y₂) (right_mem_segment ℝ y₁ y₂)
      simpa [Real.norm_eq_abs, dist_eq_norm] using hmvt
  have h_time : |φ t₂ x₁ - φ t₁ x₁| ≤ (C₁ + μ) * |t₂ - t₁| + 3 * L * Real.sqrt |t₂ - t₁| := by
    rcases le_total t₁ t₂ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact fullHopfCole_time_ordered_le hε1 h hAssump hT ht₁ ht₂ hle x₁
    · rw [abs_sub_comm (φ t₂ x₁) (φ t₁ x₁), abs_sub_comm t₂ t₁,
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact fullHopfCole_time_ordered_le hε1 h hAssump hT ht₂ ht₁ hle x₁
  have htri := abs_sub_le (φ t₂ x₂) (φ t₂ x₁) (φ t₁ x₁)
  have hsp2 := h_space t₂ ht₂ x₁ x₂
  dsimp only [φ] at htri hsp2 h_time
  linarith

/-! ### Direct Hopf--Cole bounds from `IsDiffSol` and `IsFullInitAssump` -/

/-- Viscous Eikonal equation (`\eqref{eq:phieps}`) from `IsDiffSol` and `IsFullInitAssump`. -/
theorem IsDiffSol.fullHopfCole_eikonal_pde_of_initAssump {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ fullHopfCole ε u s x) t =
      ε * deriv (deriv (fullHopfCole ε u t)) x +
        (deriv (fullHopfCole ε u t) x) ^ 2 + v t x - μ :=
  (h.isClassicalFullSol_of_initAssump hAssump).fullHopfCole_eikonal_pde hAssump.1
    (fun z ↦ (hAssump.2.2.2.2.2.1 z).1) ht x

/-- Uniform upper bound on $\partial_t \varphi_\varepsilon$ (`\eqref{bd:dtphi}`), `IsDiffSol`. -/
theorem IsDiffSol.fullHopfCole_deriv_t_le_of_initAssump {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ fullHopfCole ε u s x) t ≤ C₀ + C₀ ^ 2 + Real.exp C₀ :=
  hopfCole_deriv_t_upper_bound_of_initAssump h hAssump ht x

/-- Uniform spatial Lipschitz bound (`\eqref{bd:dxphi}` / `\eqref{est:phiLip}`) from `IsDiffSol`. -/
theorem IsDiffSol.fullHopfCole_abs_deriv_x_le_of_initAssump {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |deriv (fullHopfCole ε u t) x| ≤ Real.sqrt (C₀ + C₀ ^ 2 + Real.exp C₀ + μ) := by
  have h1 := (h.isSmoothHopfColeSol_smoothPastExtend hAssump).fullHopfCole_abs_deriv_x_le
    hAssump ht x
  have hslice : fullHopfCole ε (Papers.arxiv_2209_00100.smoothPastExtend ε μ u₀ v₀ u) t =
      fullHopfCole ε u t :=
    funext fun y ↦ by simp [fullHopfCole_def, smoothPastExtend_eq_of_nonneg ht y]
  rwa [hslice] at h1

/-- Global subsolution lower bound (`\eqref{bd:phiup}` LHS) from `IsDiffSol`. -/
theorem IsDiffSol.fullHopfCole_lower_bound_of_initAssump {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    -(μ + ε * C₀) * t - C₀ * Real.sqrt (1 + x ^ 2) - C₀ ≤ fullHopfCole ε u t x := by
  simpa [fullHopfCole_def, smoothPastExtend_eq_of_nonneg ht x] using
    (h.isSmoothHopfColeSol_smoothPastExtend hAssump).fullHopfCole_lower_bound hAssump ht x

/-- Uniform $L^1((0, T) \times (-R, R))$ bound on $\partial_t \varphi_\varepsilon$
(`\eqref{bd:dxphi}`) from `IsDiffSol`. -/
theorem IsDiffSol.fullHopfCole_deriv_t_l1_bound_of_initAssump {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    let C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
    (∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole ε u s x) t|) ≤
      (2 * R) * (2 * C₁ * T + C₀ + (μ + C₀) * T + C₀ * Real.sqrt (1 + R ^ 2) + C₀) := by
  let u_ext := Papers.arxiv_2209_00100.smoothPastExtend ε μ u₀ v₀ u
  have h1 := (h.isSmoothHopfColeSol_smoothPastExtend hAssump).fullHopfCole_deriv_t_l1_bound
    hε1 hAssump hT hR
  have hinner (x : ℝ) : (∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole ε u s x) t|) =
      ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole ε u_ext s x) t| := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [Set.uIoc_of_le hT] at ht
    have hev : (fun s ↦ fullHopfCole ε u s x) =ᶠ[𝓝 t] fun s ↦ fullHopfCole ε u_ext s x :=
      Eventually.mono (isOpen_Ioi.mem_nhds ht.1) fun s hs ↦ by
        simp [u_ext, fullHopfCole_def, smoothPastExtend_eq_of_nonneg hs.le x]
    rw [hev.deriv_eq]
  simpa only [hinner] using h1

/-- Logarithmic upper bound on $\varphi_\varepsilon(t, x)$ (`\eqref{bd:phiup}` RHS) from
`IsDiffSol`:
$\varphi_\varepsilon(t, x) \le 2 \varepsilon \ln(1 / \varepsilon) + C\,\varepsilon$
uniformly in $x \in \mathbb{R}$, $t \ge 0$, and $0 < \varepsilon \le 1$. -/
theorem IsDiffSol.fullHopfCole_upper_bound_of_initAssump {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
    let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
    let L : ℝ := Real.sqrt (C₀ + C₀ ^ 2 + Real.exp C₀ + μ)
    let K_mass : ℝ := 3 * C₀ + 12 * Real.exp (M₁ + 2 * C₀) + 60 * (C₀ + M₁)
    fullHopfCole ε u t x ≤
      2 * ε * Real.log (1 / ε) + ε * Real.log (Real.exp 1 * max L 1 * K_mass) :=
  (h.isClassicalFullSol_of_initAssump hAssump).fullHopfCole_upper_bound_of_lipschitz
    hε1 hAssump ht (fun y ↦ h.fullHopfCole_abs_deriv_x_le_of_initAssump hAssump ht y) x

/-- Uniform space-time modulus of continuity on $[0, T] \times \mathbb{R}$ from `IsDiffSol`. -/
theorem IsDiffSol.fullHopfCole_modulus_le_of_initAssump {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T : ℝ} (hT : 0 < T)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (x₁ x₂ : ℝ) :
    let C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
    let L : ℝ := Real.sqrt (C₁ + μ)
    |fullHopfCole ε u t₂ x₂ - fullHopfCole ε u t₁ x₁| ≤
      L * |x₂ - x₁| + (C₁ + μ) * |t₂ - t₁| + 3 * L * Real.sqrt |t₂ - t₁| := by
  simpa [fullHopfCole_def, smoothPastExtend_eq_of_nonneg ht₁.1 x₁,
    smoothPastExtend_eq_of_nonneg ht₂.1 x₂] using
    (h.isSmoothHopfColeSol_smoothPastExtend hAssump).fullHopfCole_modulus_le
      hε1 hAssump hT ht₁ ht₂ x₁ x₂

end

end Papers.arxiv_2209_00100
