module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Zhang, Jiyuan Zhang, Zhi-zhong Sun,
   "Optimal convergence rate of the explicit Euler method for convection-diffusion equations II:
   high dimensional cases", arXiv:2205.05864v1, https://arxiv.org/abs/2205.05864. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2205_05864.CrossDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 4: Nonlinear 2D Convection-Diffusion Schemes and Truncation Error

This module formalizes Section 4 of `arXiv:2205.05864v1` under standard Lean axioms:

* The 2D nonlinear convection-diffusion IBVP (`SatisfiesNonlinearPDE2D`,
  `SatisfiesNonlinearIBVP2D`) and its density extension to `closedCylinder2D`.
* Exact second temporal derivative identity `nonlinear2D_second_time_deriv_eq` (`\eqref{eqn4.2}`
  with the two compiled-source corrections) and Note 4 counterexamples
  (`erratum4_counterexample_utt`, `erratum4_counterexample_trunc`).
* Corrected explicit scheme `\eqref{eqn4.3}` (`nonlinearCorrectedStep2D`,
  `IsNonlinearCorrectedSol`), quantitative truncation error expansion
  (`nonlinearLocalTruncErr2D_expansion`), fourth-order consistency at `r_x = r_y = 1/6`
  (`nonlinearLocalTruncErr2D_order4`), and second-order consistency for bounded step-ratios
  (`nonlinearLocalTruncErr2D_order2`).

## Source correspondence

* `Optimal_convergence_rate_high_dimension.tex`, Section 1 (lines 129--138) and Section 4
  (lines 400--498), `arXiv:2205.05864v1`.

## Formalization notes

See `Papers/arxiv_2205_05864/README.md` (`## Formalization Notes`, Note 4, `\eqref{eqn4.2}` and
lines 448--449).
-/

public section

namespace Papers.arxiv_2205_05864

open Set Filter
open scoped Topology ContDiff

/-! ### Section 4: Nonlinear 2D Convection-Diffusion IBVP and Second Time Derivative -/

/-- The 2D nonlinear convection-diffusion PDE
$u_t + f'(u) u_x + g'(u) u_y = a u_{xx} + b u_{yy} + r(u)$ on $\Omega \times (0, T]$. -/
def SatisfiesNonlinearPDE2D (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (u : (ℝ × ℝ) → ℝ → ℝ) : Prop :=
  ∀ xy ∈ rectDomain2D L₁ R₁ L₂ R₂, ∀ t ∈ Ioc 0 T,
    wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u xy t +
      deriv f (u xy t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u xy t +
      deriv g (u xy t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u xy t =
    a * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u xy t +
      b * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u xy t + r (u xy t)

theorem satisfiesNonlinearPDE2D_def (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (u : (ℝ × ℝ) → ℝ → ℝ) :
    SatisfiesNonlinearPDE2D L₁ R₁ L₂ R₂ T a b f g r u =
      (∀ xy ∈ rectDomain2D L₁ R₁ L₂ R₂, ∀ t ∈ Ioc 0 T,
        wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u xy t +
          deriv f (u xy t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u xy t +
          deriv g (u xy t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u xy t =
        a * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u xy t +
          b * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u xy t + r (u xy t)) := by rfl

/-- The 2D nonlinear Dirichlet initial-boundary value problem. -/
def SatisfiesNonlinearIBVP2D (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α : (ℝ × ℝ) → ℝ → ℝ) (u : (ℝ × ℝ) → ℝ → ℝ) : Prop :=
  SatisfiesNonlinearPDE2D L₁ R₁ L₂ R₂ T a b f g r u ∧
    (∀ xy ∈ Icc L₁ R₁ ×ˢ Icc L₂ R₂, u xy 0 = φ xy) ∧
    (∀ xy ∈ frontier (rectDomain2D L₁ R₁ L₂ R₂), ∀ t ∈ Ioc 0 T, u xy t = α xy t)

theorem satisfiesNonlinearIBVP2D_def (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α : (ℝ × ℝ) → ℝ → ℝ) (u : (ℝ × ℝ) → ℝ → ℝ) :
    SatisfiesNonlinearIBVP2D L₁ R₁ L₂ R₂ T a b f g r φ α u =
      (SatisfiesNonlinearPDE2D L₁ R₁ L₂ R₂ T a b f g r u ∧
        (∀ xy ∈ Icc L₁ R₁ ×ˢ Icc L₂ R₂, u xy 0 = φ xy) ∧
        (∀ xy ∈ frontier (rectDomain2D L₁ R₁ L₂ R₂), ∀ t ∈ Ioc 0 T, u xy t = α xy t)) := by rfl

/-- Density extension of the 2D nonlinear PDE from $\Omega \times (0, T]$ to
$\bar{\Omega} \times [0, T]$. -/
theorem satisfiesNonlinearPDE2D_on_closedCylinder2D {L₁ R₁ L₂ R₂ T a b : ℝ} {f g r : ℝ → ℝ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T 2 2 1 u)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hr : Continuous r)
    (hpde : SatisfiesNonlinearPDE2D L₁ R₁ L₂ R₂ T a b f g r u) :
    ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u q.1 q.2 +
        deriv f (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2 +
        deriv g (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2 =
      a * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u q.1 q.2 +
        b * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u q.1 q.2 + r (u q.1 q.2) := by
  rw [memSmooth2D_def] at hu
  let S : Set ((ℝ × ℝ) × ℝ) := rectDomain2D L₁ R₁ L₂ R₂ ×ˢ Ioc 0 T
  let K : Set ((ℝ × ℝ) × ℝ) := closedCylinder2D L₁ R₁ L₂ R₂ T
  have hsub : S ⊆ K := by
    rintro ⟨⟨x, y⟩, t⟩ ⟨hxy, ⟨ht1, ht2⟩⟩
    rcases mem_rectDomain2D_iff.mp hxy with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    exact mem_closedCylinder2D_iff.mpr ⟨⟨⟨hx1.le, hx2.le⟩, ⟨hy1.le, hy2.le⟩⟩, ⟨ht1.le, ht2⟩⟩
  have hcl : closure S = K := by
    simp only [S, K, closedCylinder2D_def, closure_prod_eq, closure_rectDomain2D h₁ h₂,
      closure_Ioc hT.ne]
  have hc0 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ u q.1 q.2) K := by
    have h0 := (hu [] (by decide) (by decide) (by decide)).1
    rw [wordDeriv2D_nil] at h0
    exact h0
  have hct : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u q.1 q.2) K :=
    (hu [.t] (by decide) (by decide) (by decide)).1
  have hcx : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2) K :=
    (hu [.x] (by decide) (by decide) (by decide)).1
  have hcy : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2) K :=
    (hu [.y] (by decide) (by decide) (by decide)).1
  have hcxx : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦
      wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u q.1 q.2) K :=
    (hu [.x, .x] (by decide) (by decide) (by decide)).1
  have hcyy : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦
      wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u q.1 q.2) K :=
    (hu [.y, .y] (by decide) (by decide) (by decide)).1
  have hcL : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦
      wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u q.1 q.2 +
        deriv f (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2 +
        deriv g (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2) K :=
    (hct.add (((hf.continuous_deriv le_rfl).comp_continuousOn hc0).mul hcx)).add
      (((hg.continuous_deriv le_rfl).comp_continuousOn hc0).mul hcy)
  have hcR : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦
      a * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u q.1 q.2 +
        b * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u q.1 q.2 + r (u q.1 q.2)) K :=
    ((continuousOn_const.mul hcxx).add (continuousOn_const.mul hcyy)).add
      (hr.comp_continuousOn hc0)
  intro q hq
  have hne : (𝓝[S] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl.symm ▸ hq)
  have heq : ∀ p ∈ S,
      wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u p.1 p.2 +
        deriv f (u p.1 p.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u p.1 p.2 +
        deriv g (u p.1 p.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u p.1 p.2 =
      a * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u p.1 p.2 +
        b * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u p.1 p.2 + r (u p.1 p.2) :=
    fun p hp ↦ hpde p.1 hp.1 p.2 hp.2
  exact tendsto_nhds_unique ((hcL q hq).mono hsub).tendsto
    (((hcR q hq).mono hsub).tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun _ hp ↦ (heq _ hp).symm))

/-- Repaired right-hand side of the second temporal derivative identity for the 2D nonlinear
convection-diffusion PDE (fixing the missing $u$ in $-2 b g'(u) u_{yyy}$ and the coefficient
$-2 b f''(u) u_y u_{xy}$). -/
noncomputable def nonlinear2DSecondTimeDerivRHS (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (u : (ℝ × ℝ) → ℝ → ℝ) (xy : ℝ × ℝ) (t : ℝ) : ℝ :=
  let v := u xy t
  let ux := wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u xy t
  let uy := wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u xy t
  let uxx := wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u xy t
  let uyy := wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u xy t
  let uxy := wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x] u xy t
  let uxxx := wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x] u xy t
  let uyyy := wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y] u xy t
  let uxxy := wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x, .x] u xy t
  let uxyy := wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .y, .y] u xy t
  let uxxxx := wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x, .x] u xy t
  let uyyyy := wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y, .y] u xy t
  let uxxyy := wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .x, .x] u xy t
  a ^ 2 * uxxxx + b ^ 2 * uyyyy + 2 * a * b * uxxyy -
    2 * a * deriv f v * uxxx - 2 * b * deriv g v * uyyy -
    2 * b * deriv f v * uxyy - 2 * a * deriv g v * uxxy -
    4 * a * iteratedDeriv 2 f v * ux * uxx - 4 * b * iteratedDeriv 2 g v * uy * uyy -
    2 * a * iteratedDeriv 2 g v * uy * uxx - 2 * b * iteratedDeriv 2 f v * ux * uyy -
    2 * a * iteratedDeriv 2 g v * ux * uxy - 2 * b * iteratedDeriv 2 f v * uy * uxy +
    (deriv f v ^ 2 + 2 * a * deriv r v) * uxx +
    (deriv g v ^ 2 + 2 * b * deriv r v) * uyy + 2 * deriv f v * deriv g v * uxy -
    a * iteratedDeriv 3 f v * ux ^ 3 - b * iteratedDeriv 3 g v * uy ^ 3 -
    a * iteratedDeriv 3 g v * uy * ux ^ 2 - b * iteratedDeriv 3 f v * ux * uy ^ 2 +
    (2 * deriv f v * iteratedDeriv 2 f v + a * iteratedDeriv 2 r v) * ux ^ 2 +
    (2 * deriv g v * iteratedDeriv 2 g v + b * iteratedDeriv 2 r v) * uy ^ 2 +
    2 * (iteratedDeriv 2 f v * deriv g v + deriv f v * iteratedDeriv 2 g v) * ux * uy -
    (iteratedDeriv 2 f v * r v + 2 * deriv f v * deriv r v) * ux -
    (iteratedDeriv 2 g v * r v + 2 * deriv g v * deriv r v) * uy + deriv r v * r v

theorem nonlinear2DSecondTimeDerivRHS_def (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (u : (ℝ × ℝ) → ℝ → ℝ) (xy : ℝ × ℝ) (t : ℝ) :
    nonlinear2DSecondTimeDerivRHS L₁ R₁ L₂ R₂ T a b f g r u xy t =
      let v := u xy t
      let ux := wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u xy t
      let uy := wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u xy t
      let uxx := wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u xy t
      let uyy := wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u xy t
      let uxy := wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x] u xy t
      let uxxx := wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x] u xy t
      let uyyy := wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y] u xy t
      let uxxy := wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x, .x] u xy t
      let uxyy := wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .y, .y] u xy t
      let uxxxx := wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x, .x] u xy t
      let uyyyy := wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y, .y] u xy t
      let uxxyy := wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .x, .x] u xy t
      a ^ 2 * uxxxx + b ^ 2 * uyyyy + 2 * a * b * uxxyy -
        2 * a * deriv f v * uxxx - 2 * b * deriv g v * uyyy -
        2 * b * deriv f v * uxyy - 2 * a * deriv g v * uxxy -
        4 * a * iteratedDeriv 2 f v * ux * uxx - 4 * b * iteratedDeriv 2 g v * uy * uyy -
        2 * a * iteratedDeriv 2 g v * uy * uxx - 2 * b * iteratedDeriv 2 f v * ux * uyy -
        2 * a * iteratedDeriv 2 g v * ux * uxy - 2 * b * iteratedDeriv 2 f v * uy * uxy +
        (deriv f v ^ 2 + 2 * a * deriv r v) * uxx +
        (deriv g v ^ 2 + 2 * b * deriv r v) * uyy + 2 * deriv f v * deriv g v * uxy -
        a * iteratedDeriv 3 f v * ux ^ 3 - b * iteratedDeriv 3 g v * uy ^ 3 -
        a * iteratedDeriv 3 g v * uy * ux ^ 2 - b * iteratedDeriv 3 f v * ux * uy ^ 2 +
        (2 * deriv f v * iteratedDeriv 2 f v + a * iteratedDeriv 2 r v) * ux ^ 2 +
        (2 * deriv g v * iteratedDeriv 2 g v + b * iteratedDeriv 2 r v) * uy ^ 2 +
        2 * (iteratedDeriv 2 f v * deriv g v + deriv f v * iteratedDeriv 2 g v) * ux * uy -
        (iteratedDeriv 2 f v * r v + 2 * deriv f v * deriv r v) * ux -
        (iteratedDeriv 2 g v * r v + 2 * deriv g v * deriv r v) * uy + deriv r v * r v := by rfl

private lemma hasDerivWithinAt_wordX {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u)
    (ds : List Coord2D) (hx : ds.count .x < px) (hy : ds.count .y ≤ py) (ht : ds.count .t ≤ pt)
    {x y t : ℝ} (hx_mem : x ∈ Icc L₁ R₁) (hy_mem : y ∈ Icc L₂ R₂) (ht_mem : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (s, y) t)
      (wordDeriv2D L₁ R₁ L₂ R₂ T (.x :: ds) u (x, y) t) (Icc L₁ R₁) x := by
  rw [memSmooth2D_def] at hu
  simpa only [wordDeriv2D_cons_x, pderivX_apply] using
    ((hu ds hx.le hy ht).2.1 hx y hy_mem t ht_mem x hx_mem).hasDerivWithinAt

private lemma hasDerivWithinAt_wordY {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u)
    (ds : List Coord2D) (hx : ds.count .x ≤ px) (hy : ds.count .y < py) (ht : ds.count .t ≤ pt)
    {x y t : ℝ} (hx_mem : x ∈ Icc L₁ R₁) (hy_mem : y ∈ Icc L₂ R₂) (ht_mem : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, s) t)
      (wordDeriv2D L₁ R₁ L₂ R₂ T (.y :: ds) u (x, y) t) (Icc L₂ R₂) y := by
  rw [memSmooth2D_def] at hu
  simpa only [wordDeriv2D_cons_y, pderivY_apply] using
    ((hu ds hx hy.le ht).2.2.1 hy x hx_mem t ht_mem y hy_mem).hasDerivWithinAt

private lemma hasDerivWithinAt_wordT {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u)
    (ds : List Coord2D) (hx : ds.count .x ≤ px) (hy : ds.count .y ≤ py) (ht : ds.count .t < pt)
    {x y t : ℝ} (hx_mem : x ∈ Icc L₁ R₁) (hy_mem : y ∈ Icc L₂ R₂) (ht_mem : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) s)
      (wordDeriv2D L₁ R₁ L₂ R₂ T (.t :: ds) u (x, y) t) (Icc 0 T) t := by
  rw [memSmooth2D_def] at hu
  simpa only [wordDeriv2D_cons_t, pderivT_apply] using
    ((hu ds hx hy ht.le).2.2.2 ht x hx_mem y hy_mem t ht_mem).hasDerivWithinAt

private lemma hasDerivAt_iteratedDeriv_succ {h : ℝ → ℝ} {k : ℕ}
    (hh : ContDiff ℝ (k + 1) h) (z : ℝ) :
    HasDerivAt (iteratedDeriv k h) (iteratedDeriv (k + 1) h z) z := by
  rw [iteratedDeriv_succ]
  exact (hh.differentiable_iteratedDeriv k (by norm_cast; omega) z).hasDerivAt

private lemma eq_of_hasDerivWithinAt_congr {a b x f' g' : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hx : x ∈ Icc a b)
    (hf : HasDerivWithinAt f f' (Icc a b) x) (hg : HasDerivWithinAt g g' (Icc a b) x)
    (heq : EqOn f g (Icc a b)) : f' = g' := by
  have hu := uniqueDiffOn_Icc hab x hx
  rw [← hf.derivWithin hu, ← hg.derivWithin hu]
  exact derivWithin_congr heq (heq hx)

private lemma memSmooth2D_of_memC664 {L₁ R₁ L₂ R₂ T : ℝ} {u : (ℝ × ℝ) → ℝ → ℝ}
    (hu : MemC664 L₁ R₁ L₂ R₂ T u) : MemSmooth2D L₁ R₁ L₂ R₂ T 2 2 1 u := by
  rw [memC664_iff, memSmooth2D_def] at hu
  rw [memSmooth2D_def]
  intro ds hx hy ht
  have h := hu ds (by omega) (by omega) (by omega)
  exact ⟨h.1, fun hx' ↦ h.2.1 (by omega), fun hy' ↦ h.2.2.1 (by omega),
    fun ht' ↦ h.2.2.2 (by omega)⟩

/-- Exact second temporal derivative identity `\eqref{eqn4.2}` (repaired) for the 2D nonlinear
convection-diffusion PDE on $\bar{\Omega} \times [0, T]$. -/
theorem nonlinear2D_second_time_deriv_eq {L₁ R₁ L₂ R₂ T a b : ℝ} {f g r : ℝ → ℝ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemC664 L₁ R₁ L₂ R₂ T u)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (hr : ContDiff ℝ 2 r)
    (hpde : SatisfiesNonlinearPDE2D L₁ R₁ L₂ R₂ T a b f g r u) :
    ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      wordDeriv2D L₁ R₁ L₂ R₂ T [.t, .t] u q.1 q.2 =
        nonlinear2DSecondTimeDerivRHS L₁ R₁ L₂ R₂ T a b f g r u q.1 q.2 := by
  have hu' : MemSmooth2D L₁ R₁ L₂ R₂ T 6 6 4 u := memC664_iff.mp hu
  have hpde_cl := satisfiesNonlinearPDE2D_on_closedCylinder2D h₁ h₂ hT
    (memSmooth2D_of_memC664 hu) (hf.of_le (by norm_num)) (hg.of_le (by norm_num))
    hr.continuous hpde
  have hut_eq : ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u q.1 q.2 =
        a * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u q.1 q.2 +
        b * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u q.1 q.2 + r (u q.1 q.2) -
        deriv f (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2 -
        deriv g (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2 := by
    intro q hq
    linarith [hpde_cl q hq]
  have hdf1 : ∀ z, HasDerivAt (deriv f) (iteratedDeriv 2 f z) z := fun z ↦ by
    simpa only [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_succ (k := 1) (hf.of_le (by norm_num)) z
  have hdf2 : ∀ z, HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f z) z :=
    hasDerivAt_iteratedDeriv_succ (k := 2) hf
  have hdg1 : ∀ z, HasDerivAt (deriv g) (iteratedDeriv 2 g z) z := fun z ↦ by
    simpa only [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_succ (k := 1) (hg.of_le (by norm_num)) z
  have hdg2 : ∀ z, HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g z) z :=
    hasDerivAt_iteratedDeriv_succ (k := 2) hg
  have hdr0 : ∀ z, HasDerivAt r (deriv r z) z :=
    fun z ↦ (hr.differentiable (by norm_num) z).hasDerivAt
  have hdr1 : ∀ z, HasDerivAt (deriv r) (iteratedDeriv 2 r z) z := by
    intro z
    simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_succ (k := 1) hr z
  -- Helper: compute `u_{tx}` on the closed cylinder by differentiating `hut_eq` in `x`.
  have hutx_eq : ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .t] u q.1 q.2 =
        a * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x] u q.1 q.2 +
        b * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .y, .y] u q.1 q.2 +
        deriv r (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2 -
        (iteratedDeriv 2 f (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2 ^ 2 +
          deriv f (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u q.1 q.2) -
        (iteratedDeriv 2 g (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2 *
            wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2 +
          deriv g (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .y] u q.1 q.2) := by
    rintro ⟨⟨x, y⟩, t⟩ hq
    rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, ht⟩
    have hd_lhs := hasDerivWithinAt_wordX hu' [.t] (by decide) (by decide) (by decide) hx hy ht
    have hdu := hasDerivWithinAt_wordX hu' [] (by decide) (by decide) (by decide) hx hy ht
    rw [wordDeriv2D_nil] at hdu
    have hdux := hasDerivWithinAt_wordX hu' [.x] (by decide) (by decide) (by decide) hx hy ht
    have hduy := hasDerivWithinAt_wordX hu' [.y] (by decide) (by decide) (by decide) hx hy ht
    have hduxx := hasDerivWithinAt_wordX hu' [.x, .x] (by decide) (by decide) (by decide) hx hy ht
    have hduyy := hasDerivWithinAt_wordX hu' [.y, .y] (by decide) (by decide) (by decide) hx hy ht
    have hd_rhs := (((hduxx.const_mul a).add (hduyy.const_mul b)).add
      ((hdr0 (u (x, y) t)).comp_hasDerivWithinAt x hdu)).sub
      (((hdf1 (u (x, y) t)).comp_hasDerivWithinAt x hdu).mul hdux) |>.sub
      (((hdg1 (u (x, y) t)).comp_hasDerivWithinAt x hdu).mul hduy)
    have hcongr : EqOn (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u (s, y) t)
        (fun s ↦ a * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u (s, y) t +
          b * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u (s, y) t + r (u (s, y) t) -
          deriv f (u (s, y) t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u (s, y) t -
          deriv g (u (s, y) t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u (s, y) t) (Icc L₁ R₁) :=
      fun s hs ↦ hut_eq ((s, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hs, hy⟩, ht⟩)
    have huniq := eq_of_hasDerivWithinAt_congr h₁ hx hd_lhs hd_rhs hcongr
    simp only [Function.comp_apply] at huniq
    linarith [huniq]
  -- Compute `u_{ty}` on the closed cylinder by differentiating `hut_eq` in `y`.
  have huty_eq : ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .t] u q.1 q.2 =
        a * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x, .x] u q.1 q.2 +
        b * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y] u q.1 q.2 +
        deriv r (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2 -
        (iteratedDeriv 2 f (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2 *
            wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2 +
          deriv f (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x] u q.1 q.2) -
        (iteratedDeriv 2 g (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2 ^ 2 +
          deriv g (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u q.1 q.2) := by
    rintro ⟨⟨x, y⟩, t⟩ hq
    rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, ht⟩
    have hd_lhs := hasDerivWithinAt_wordY hu' [.t] (by decide) (by decide) (by decide) hx hy ht
    have hdu := hasDerivWithinAt_wordY hu' [] (by decide) (by decide) (by decide) hx hy ht
    rw [wordDeriv2D_nil] at hdu
    have hdux := hasDerivWithinAt_wordY hu' [.x] (by decide) (by decide) (by decide) hx hy ht
    have hduy := hasDerivWithinAt_wordY hu' [.y] (by decide) (by decide) (by decide) hx hy ht
    have hduxx := hasDerivWithinAt_wordY hu' [.x, .x] (by decide) (by decide) (by decide) hx hy ht
    have hduyy := hasDerivWithinAt_wordY hu' [.y, .y] (by decide) (by decide) (by decide) hx hy ht
    have hd_rhs := (((hduxx.const_mul a).add (hduyy.const_mul b)).add
      ((hdr0 (u (x, y) t)).comp_hasDerivWithinAt y hdu)).sub
      (((hdf1 (u (x, y) t)).comp_hasDerivWithinAt y hdu).mul hdux) |>.sub
      (((hdg1 (u (x, y) t)).comp_hasDerivWithinAt y hdu).mul hduy)
    have hcongr : EqOn (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u (x, s) t)
        (fun s ↦ a * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u (x, s) t +
          b * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u (x, s) t + r (u (x, s) t) -
          deriv f (u (x, s) t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u (x, s) t -
          deriv g (u (x, s) t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u (x, s) t) (Icc L₂ R₂) :=
      fun s hs ↦ hut_eq ((x, s), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hs⟩, ht⟩)
    have huniq := eq_of_hasDerivWithinAt_congr h₂ hy hd_lhs hd_rhs hcongr
    simp only [Function.comp_apply] at huniq
    linarith [huniq]
  -- Compute `u_{txx}` on the closed cylinder by differentiating `hutx_eq` in `x`.
  have hutxx_eq : ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .t] u q.1 q.2 =
        a * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x, .x] u q.1 q.2 +
        b * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .y, .y] u q.1 q.2 +
        (iteratedDeriv 2 r (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2 ^ 2 +
          deriv r (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u q.1 q.2) -
        (iteratedDeriv 3 f (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2 ^ 3 +
          3 * iteratedDeriv 2 f (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2 *
            wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u q.1 q.2 +
          deriv f (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x] u q.1 q.2) -
        (iteratedDeriv 3 g (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2 ^ 2 *
            wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2 +
          iteratedDeriv 2 g (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u q.1 q.2 *
            wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2 +
          2 * iteratedDeriv 2 g (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2 *
            wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .y] u q.1 q.2 +
          deriv g (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .y] u q.1 q.2) := by
    rintro ⟨⟨x, y⟩, t⟩ hq
    rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, ht⟩
    have hd_lhs := hasDerivWithinAt_wordX hu' [.x, .t] (by decide) (by decide) (by decide) hx hy ht
    have hdu := hasDerivWithinAt_wordX hu' [] (by decide) (by decide) (by decide) hx hy ht
    rw [wordDeriv2D_nil] at hdu
    have hdux := hasDerivWithinAt_wordX hu' [.x] (by decide) (by decide) (by decide) hx hy ht
    have hduy := hasDerivWithinAt_wordX hu' [.y] (by decide) (by decide) (by decide) hx hy ht
    have hduxx := hasDerivWithinAt_wordX hu' [.x, .x] (by decide) (by decide) (by decide) hx hy ht
    have hduxy := hasDerivWithinAt_wordX hu' [.x, .y] (by decide) (by decide) (by decide) hx hy ht
    have hduxxx := hasDerivWithinAt_wordX hu' [.x, .x, .x] (by decide) (by decide) (by decide)
      hx hy ht
    have hduxyy := hasDerivWithinAt_wordX hu' [.x, .y, .y] (by decide) (by decide) (by decide)
      hx hy ht
    have hd_rhs := (((hduxxx.const_mul a).add (hduxyy.const_mul b)).add
      (((hdr1 (u (x, y) t)).comp_hasDerivWithinAt x hdu).mul hdux)).sub
      ((((hdf2 (u (x, y) t)).comp_hasDerivWithinAt x hdu).mul (hdux.pow 2)).add
        (((hdf1 (u (x, y) t)).comp_hasDerivWithinAt x hdu).mul hduxx)) |>.sub
      (((((hdg2 (u (x, y) t)).comp_hasDerivWithinAt x hdu).mul hdux).mul hduy).add
        (((hdg1 (u (x, y) t)).comp_hasDerivWithinAt x hdu).mul hduxy))
    have hcongr : EqOn (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .t] u (s, y) t)
        (fun s ↦ a * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x] u (s, y) t +
          b * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .y, .y] u (s, y) t +
          deriv r (u (s, y) t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u (s, y) t -
          (iteratedDeriv 2 f (u (s, y) t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u (s, y) t ^ 2 +
            deriv f (u (s, y) t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u (s, y) t) -
          (iteratedDeriv 2 g (u (s, y) t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u (s, y) t *
              wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u (s, y) t +
            deriv g (u (s, y) t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .y] u (s, y) t)) (Icc L₁ R₁) :=
      fun s hs ↦ hutx_eq ((s, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hs, hy⟩, ht⟩)
    have huniq := eq_of_hasDerivWithinAt_congr h₁ hx hd_lhs hd_rhs hcongr
    simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply] at huniq
    rw [huniq]
    ring
  -- Compute `u_{tyy}` on the closed cylinder by differentiating `huty_eq` in `y`.
  have hutyy_eq : ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .t] u q.1 q.2 =
        a * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .x, .x] u q.1 q.2 +
        b * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y, .y] u q.1 q.2 +
        (iteratedDeriv 2 r (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2 ^ 2 +
          deriv r (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u q.1 q.2) -
        (iteratedDeriv 3 f (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2 ^ 2 *
            wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2 +
          iteratedDeriv 2 f (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u q.1 q.2 *
            wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2 +
          2 * iteratedDeriv 2 f (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2 *
            wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x] u q.1 q.2 +
          deriv f (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .x] u q.1 q.2) -
        (iteratedDeriv 3 g (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2 ^ 3 +
          3 * iteratedDeriv 2 g (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2 *
            wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u q.1 q.2 +
          deriv g (u q.1 q.2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y] u q.1 q.2) := by
    rintro ⟨⟨x, y⟩, t⟩ hq
    rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, ht⟩
    have hd_lhs := hasDerivWithinAt_wordY hu' [.y, .t] (by decide) (by decide) (by decide) hx hy ht
    have hdu := hasDerivWithinAt_wordY hu' [] (by decide) (by decide) (by decide) hx hy ht
    rw [wordDeriv2D_nil] at hdu
    have hdux := hasDerivWithinAt_wordY hu' [.x] (by decide) (by decide) (by decide) hx hy ht
    have hduy := hasDerivWithinAt_wordY hu' [.y] (by decide) (by decide) (by decide) hx hy ht
    have hduyy := hasDerivWithinAt_wordY hu' [.y, .y] (by decide) (by decide) (by decide) hx hy ht
    have hduyx := hasDerivWithinAt_wordY hu' [.y, .x] (by decide) (by decide) (by decide) hx hy ht
    have hduyxx := hasDerivWithinAt_wordY hu' [.y, .x, .x] (by decide) (by decide) (by decide)
      hx hy ht
    have hduyyy := hasDerivWithinAt_wordY hu' [.y, .y, .y] (by decide) (by decide) (by decide)
      hx hy ht
    have hd_rhs := (((hduyxx.const_mul a).add (hduyyy.const_mul b)).add
      (((hdr1 (u (x, y) t)).comp_hasDerivWithinAt y hdu).mul hduy)).sub
      (((((hdf2 (u (x, y) t)).comp_hasDerivWithinAt y hdu).mul hduy).mul hdux).add
        (((hdf1 (u (x, y) t)).comp_hasDerivWithinAt y hdu).mul hduyx)) |>.sub
      ((((hdg2 (u (x, y) t)).comp_hasDerivWithinAt y hdu).mul (hduy.pow 2)).add
        (((hdg1 (u (x, y) t)).comp_hasDerivWithinAt y hdu).mul hduyy))
    have hcongr : EqOn (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .t] u (x, s) t)
        (fun s ↦ a * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x, .x] u (x, s) t +
          b * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y] u (x, s) t +
          deriv r (u (x, s) t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u (x, s) t -
          (iteratedDeriv 2 f (u (x, s) t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u (x, s) t *
              wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u (x, s) t +
            deriv f (u (x, s) t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x] u (x, s) t) -
          (iteratedDeriv 2 g (u (x, s) t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u (x, s) t ^ 2 +
            deriv g (u (x, s) t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u (x, s) t)) (Icc L₂ R₂) :=
      fun s hs ↦ huty_eq ((x, s), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hs⟩, ht⟩)
    have huniq := eq_of_hasDerivWithinAt_congr h₂ hy hd_lhs hd_rhs hcongr
    simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply] at huniq
    rw [huniq]
    ring
  -- Differentiate `hut_eq` in `t` and apply Schwarz symmetry.
  rintro ⟨⟨x, y⟩, t⟩ hq
  rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, ht⟩
  have hd_lhs := hasDerivWithinAt_wordT hu' [.t] (by decide) (by decide) (by decide) hx hy ht
  have hdu := hasDerivWithinAt_wordT hu' [] (by decide) (by decide) (by decide) hx hy ht
  rw [wordDeriv2D_nil] at hdu
  have hdux := hasDerivWithinAt_wordT hu' [.x] (by decide) (by decide) (by decide) hx hy ht
  have hduy := hasDerivWithinAt_wordT hu' [.y] (by decide) (by decide) (by decide) hx hy ht
  have hduxx := hasDerivWithinAt_wordT hu' [.x, .x] (by decide) (by decide) (by decide) hx hy ht
  have hduyy := hasDerivWithinAt_wordT hu' [.y, .y] (by decide) (by decide) (by decide) hx hy ht
  have hd_rhs := (((hduxx.const_mul a).add (hduyy.const_mul b)).add
    ((hdr0 (u (x, y) t)).comp_hasDerivWithinAt t hdu)).sub
    (((hdf1 (u (x, y) t)).comp_hasDerivWithinAt t hdu).mul hdux) |>.sub
    (((hdg1 (u (x, y) t)).comp_hasDerivWithinAt t hdu).mul hduy)
  have hcongr : EqOn (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u (x, y) s)
      (fun s ↦ a * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u (x, y) s +
        b * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u (x, y) s + r (u (x, y) s) -
        deriv f (u (x, y) s) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u (x, y) s -
        deriv g (u (x, y) s) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u (x, y) s) (Icc 0 T) :=
    fun s hs ↦ hut_eq ((x, y), s) (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hy⟩, hs⟩)
  have hutt := eq_of_hasDerivWithinAt_congr hT ht hd_lhs hd_rhs hcongr
  have hp : ∀ {ds₁ ds₂ : List Coord2D}, ds₁.Perm ds₂ → ds₁.count .x ≤ 6 → ds₁.count .y ≤ 6 →
      ds₁.count .t ≤ 4 →
      wordDeriv2D L₁ R₁ L₂ R₂ T ds₁ u (x, y) t = wordDeriv2D L₁ R₁ L₂ R₂ T ds₂ u (x, y) t :=
    fun hpm hx hy ht ↦ wordDeriv2D_perm h₁ h₂ hT hu' hpm hx hy ht _ hq
  have h1 := hut_eq ((x, y), t) hq; have h2 := hutx_eq ((x, y), t) hq
  have h3 := huty_eq ((x, y), t) hq; have h4 := hutxx_eq ((x, y), t) hq
  have h5 := hutyy_eq ((x, y), t) hq
  rw [nonlinear2DSecondTimeDerivRHS_def]; dsimp only
  simp only [Function.comp_apply] at hutt
  rw [hp (ds₁ := [.t, .x]) (ds₂ := [.x, .t]) (by decide) (by decide) (by decide) (by decide),
    hp (ds₁ := [.t, .y]) (ds₂ := [.y, .t]) (by decide) (by decide) (by decide) (by decide),
    hp (ds₁ := [.t, .x, .x]) (ds₂ := [.x, .x, .t]) (by decide) (by decide) (by decide) (by decide),
    hp (ds₁ := [.t, .y, .y]) (ds₂ := [.y, .y, .t])
      (by decide) (by decide) (by decide) (by decide)] at hutt
  rw [hp (ds₁ := [.x, .y]) (ds₂ := [.y, .x]) (by decide) (by decide) (by decide) (by decide)] at h2
  rw [hp (ds₁ := [.x, .y]) (ds₂ := [.y, .x]) (by decide) (by decide) (by decide) (by decide),
    hp (ds₁ := [.x, .x, .y]) (ds₂ := [.y, .x, .x]) (by decide) (by decide) (by decide) (by decide),
    hp (ds₁ := [.x, .x, .y, .y]) (ds₂ := [.y, .y, .x, .x])
      (by decide) (by decide) (by decide) (by decide)] at h4
  rw [hp (ds₁ := [.y, .y, .x]) (ds₂ := [.x, .y, .y])
    (by decide) (by decide) (by decide) (by decide)] at h5
  rw [h1, h2, h3, h4, h5] at hutt; rw [hutt]; ring

/-! #### Smoothness Bridge and Erratum 4 Counterexamples -/

private lemma hasDerivAt_exp_linear (cx cy ct x y t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (cx * s + cy * y + ct * t))
      (cx * Real.exp (cx * x + cy * y + ct * t)) x := by
  have h1 : HasDerivAt (fun s ↦ cx * s + cy * y + ct * t) cx x := by
    simpa using ((hasDerivAt_id x).const_mul cx |>.add_const (cy * y)).add_const (ct * t)
  simpa [mul_comm] using h1.exp

private lemma wordDeriv2D_exp_linear {L₁ R₁ L₂ R₂ T : ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T) (cx cy ct : ℝ) (ds : List Coord2D) :
    ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      wordDeriv2D L₁ R₁ L₂ R₂ T ds (fun xy t ↦ Real.exp (cx * xy.1 + cy * xy.2 + ct * t)) q.1 q.2 =
        cx ^ ds.count .x * cy ^ ds.count .y * ct ^ ds.count .t *
          Real.exp (cx * q.1.1 + cy * q.1.2 + ct * q.2) := by
  induction ds with
  | nil => intro q _; simp
  | cons d ds ih =>
    rintro ⟨⟨x, y⟩, t⟩ hq
    rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, ht⟩
    set K := cx ^ ds.count .x * cy ^ ds.count .y * ct ^ ds.count .t
    cases d with
    | x =>
      simp only [wordDeriv2D_cons_x, pderivX_apply]
      have hcongr : EqOn (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds
          (fun xy t ↦ Real.exp (cx * xy.1 + cy * xy.2 + ct * t)) (s, y) t)
          (fun s ↦ K * Real.exp (cx * s + cy * y + ct * t)) (Icc L₁ R₁) :=
        fun s hs ↦ ih ((s, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hs, hy⟩, ht⟩)
      rw [derivWithin_congr hcongr (hcongr hx)]
      have hd := (hasDerivAt_exp_linear cx cy ct x y t).const_mul K
      rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h₁ x hx)]
      simp only [K, List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq, pow_succ]
      ring
    | y =>
      simp only [wordDeriv2D_cons_y, pderivY_apply]
      have hcongr : EqOn (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds
          (fun xy t ↦ Real.exp (cx * xy.1 + cy * xy.2 + ct * t)) (x, s) t)
          (fun s ↦ K * Real.exp (cx * x + cy * s + ct * t)) (Icc L₂ R₂) :=
        fun s hs ↦ ih ((x, s), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hs⟩, ht⟩)
      rw [derivWithin_congr hcongr (hcongr hy)]
      have h1 : HasDerivAt (fun s ↦ cx * x + cy * s + ct * t) cy y := by
        simpa using (((hasDerivAt_id y).const_mul cy).const_add (cx * x)).add_const (ct * t)
      have hd := h1.exp.const_mul K
      rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h₂ y hy)]
      simp only [K, List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq, pow_succ]
      ring
    | t =>
      simp only [wordDeriv2D_cons_t, pderivT_apply]
      have hcongr : EqOn (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds
          (fun xy t ↦ Real.exp (cx * xy.1 + cy * xy.2 + ct * t)) (x, y) s)
          (fun s ↦ K * Real.exp (cx * x + cy * y + ct * s)) (Icc 0 T) :=
        fun s hs ↦ ih ((x, y), s) (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hy⟩, hs⟩)
      rw [derivWithin_congr hcongr (hcongr ht)]
      have h1 : HasDerivAt (fun s ↦ cx * x + cy * y + ct * s) ct t := by
        simpa using ((hasDerivAt_id t).const_mul ct).const_add (cx * x + cy * y)
      have hd := h1.exp.const_mul K
      rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)]
      simp only [K, List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq, pow_succ]
      ring

/-- Erratum 4, part 1: for $a = 1, b = 2, f(v) = v^2 / 2, g(v) = 0, r(v) = v^2$ and
$u(x, y, t) = e^{x + y + 3 t}$ on $(0, 1)^2 \times (0, 1]$, the PDE holds, $u_{tt}(0, 0, 0) = 9$,
whereas replacing $-2 b f''(u) u_y u_{xy}$ by $-2 a f''(u) u_y u_{xy}$ yields $11 \ne 9$. -/
theorem erratum4_counterexample_utt :
    let u : (ℝ × ℝ) → ℝ → ℝ := fun xy t ↦ Real.exp (xy.1 + xy.2 + 3 * t)
    let f : ℝ → ℝ := fun v ↦ v ^ 2 / 2
    let g : ℝ → ℝ := fun _ ↦ 0
    let r : ℝ → ℝ := fun v ↦ v ^ 2
    SatisfiesNonlinearPDE2D 0 1 0 1 1 1 2 f g r u ∧
      wordDeriv2D 0 1 0 1 1 [.t, .t] u (0, 0) 0 = 9 ∧
      nonlinear2DSecondTimeDerivRHS 0 1 0 1 1 1 2 f g r u (0, 0) 0 = 9 ∧
      nonlinear2DSecondTimeDerivRHS 0 1 0 1 1 1 2 f g r u (0, 0) 0 +
        2 * (2 - 1) * iteratedDeriv 2 f (u (0, 0) 0) *
          wordDeriv2D 0 1 0 1 1 [.y] u (0, 0) 0 *
          wordDeriv2D 0 1 0 1 1 [.y, .x] u (0, 0) 0 = 11 := by
  intro u f g r
  have hu_eq : u = fun xy t ↦ Real.exp (1 * xy.1 + 1 * xy.2 + 3 * t) := by
    ext ⟨x, y⟩ t; simp [u]
  have hw : ∀ ds : List Coord2D, ∀ q ∈ closedCylinder2D 0 1 0 1 1,
      wordDeriv2D 0 1 0 1 1 ds u q.1 q.2 =
        (3 : ℝ) ^ ds.count .t * Real.exp (q.1.1 + q.1.2 + 3 * q.2) := fun ds q hq ↦ by
    rw [hu_eq, wordDeriv2D_exp_linear zero_lt_one zero_lt_one zero_lt_one 1 1 3 ds q hq]; simp
  have hf1 : ∀ v, deriv f v = v := fun v ↦
    (by simpa [f] using ((hasDerivAt_pow 2 v).div_const 2) : HasDerivAt f v v).deriv
  have hf2 : ∀ v, iteratedDeriv 2 f v = 1 := fun v ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv f = id from funext hf1]; simp
  have hf3 : ∀ v, iteratedDeriv 3 f v = 0 := fun v ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 2 f = fun _ ↦ 1 from funext hf2]; simp
  have hg1 : ∀ v, deriv g v = 0 := fun _ ↦ by simp [g]
  have hg2 : ∀ v, iteratedDeriv 2 g v = 0 := fun _ ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hg1]; simp
  have hg3 : ∀ v, iteratedDeriv 3 g v = 0 := fun _ ↦ by rw [iteratedDeriv_succ, funext hg2]; simp
  have hr1 : ∀ v, deriv r v = 2 * v := fun v ↦
    (by simpa [r] using hasDerivAt_pow 2 v : HasDerivAt r (2 * v) v).deriv
  have hr2 : ∀ v, iteratedDeriv 2 r v = 2 := fun v ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hr1]
    exact (by simpa using (hasDerivAt_id v).const_mul (2 : ℝ) :
      HasDerivAt (fun z ↦ 2 * z) 2 v).deriv
  have h0 : ((0, 0), 0) ∈ closedCylinder2D 0 1 0 1 1 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro xy hxy t ht
    rcases mem_rectDomain2D_iff.mp hxy with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hq : (xy, t) ∈ closedCylinder2D 0 1 0 1 1 :=
      mem_closedCylinder2D_iff.mpr ⟨⟨⟨hx1.le, hx2.le⟩, ⟨hy1.le, hy2.le⟩⟩, ⟨ht.1.le, ht.2⟩⟩
    rw [hw [.t] _ hq, hw [.x] _ hq, hw [.y] _ hq, hw [.x, .x] _ hq, hw [.y, .y] _ hq, hf1, hg1]
    simp [u, r]
    ring
  · rw [hw [.t, .t] _ h0]; norm_num
  · rw [nonlinear2DSecondTimeDerivRHS_def]; dsimp only
    simp only [hw _ _ h0, hf1, hf2, hf3, hg1, hg2, hg3, hr1, hr2, u, r]
    norm_num
  · rw [nonlinear2DSecondTimeDerivRHS_def]; dsimp only
    simp only [hw _ _ h0, hf1, hf2, hf3, hg1, hg2, hg3, hr1, hr2, u, r]
    norm_num

/-- Erratum 4, part 2: for $a = b = 1, f(v) = 2 v, g(v) = 0, r(v) = 0$ and $u(x, y, t) = e^{x - t}$
on $(0, 1)^2 \times (0, 1]$, the PDE holds and the true leading spatial error coefficient
$(a / 2) u_{xxxx} - f'(u) u_{xxx}$ equals $-3 / 2$ at $(0, 0, 0)$, whereas dropping $f'(u)$ gives
$-1 / 2 \ne -3 / 2$. -/
theorem erratum4_counterexample_trunc :
    let u : (ℝ × ℝ) → ℝ → ℝ := fun xy t ↦ Real.exp (xy.1 - t)
    let f : ℝ → ℝ := fun v ↦ 2 * v
    let g : ℝ → ℝ := fun _ ↦ 0
    let r : ℝ → ℝ := fun _ ↦ 0
    SatisfiesNonlinearPDE2D 0 1 0 1 1 1 1 f g r u ∧
      (1 / 2 : ℝ) * wordDeriv2D 0 1 0 1 1 [.x, .x, .x, .x] u (0, 0) 0 -
        deriv f (u (0, 0) 0) * wordDeriv2D 0 1 0 1 1 [.x, .x, .x] u (0, 0) 0 = -3 / 2 ∧
      (1 / 2 : ℝ) * wordDeriv2D 0 1 0 1 1 [.x, .x, .x, .x] u (0, 0) 0 -
        wordDeriv2D 0 1 0 1 1 [.x, .x, .x] u (0, 0) 0 = -1 / 2 := by
  intro u f g r
  have hu_eq : u = fun xy t ↦ Real.exp (1 * xy.1 + 0 * xy.2 + (-1) * t) := by
    ext ⟨x, y⟩ t; simp [u, sub_eq_add_neg]
  have hw : ∀ ds : List Coord2D, ∀ q ∈ closedCylinder2D 0 1 0 1 1,
      wordDeriv2D 0 1 0 1 1 ds u q.1 q.2 =
        (0 : ℝ) ^ ds.count .y * (-1 : ℝ) ^ ds.count .t * Real.exp (q.1.1 - q.2) := by
    intro ds q hq
    rw [hu_eq, wordDeriv2D_exp_linear zero_lt_one zero_lt_one zero_lt_one 1 0 (-1) ds q hq]
    simp [sub_eq_add_neg]
  have hf1 : ∀ v, deriv f v = 2 := fun v ↦
    (by simpa [f] using (hasDerivAt_id v).const_mul (2 : ℝ) : HasDerivAt f 2 v).deriv
  have hg1 : ∀ v, deriv g v = 0 := fun v ↦ by simp [g]
  have h0 : ((0, 0), 0) ∈ closedCylinder2D 0 1 0 1 1 := by simp
  refine ⟨?_, ?_, ?_⟩
  · intro xy hxy t ht
    rcases mem_rectDomain2D_iff.mp hxy with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hq : (xy, t) ∈ closedCylinder2D 0 1 0 1 1 :=
      mem_closedCylinder2D_iff.mpr ⟨⟨⟨hx1.le, hx2.le⟩, ⟨hy1.le, hy2.le⟩⟩, ⟨ht.1.le, ht.2⟩⟩
    rw [hw [.t] _ hq, hw [.x] _ hq, hw [.y] _ hq, hw [.x, .x] _ hq, hw [.y, .y] _ hq, hf1, hg1]
    simp [r]
    ring
  · rw [hw [.x, .x, .x, .x] _ h0, hw [.x, .x, .x] _ h0, hf1]; norm_num
  · rw [hw [.x, .x, .x, .x] _ h0, hw [.x, .x, .x] _ h0]; norm_num

/-! ### Corrected Nonlinear Difference Scheme and Local Truncation Error -/

/-- One-step spatial right-hand side of the corrected explicit difference scheme `\eqref{eqn4.3a}`
for the 2D nonlinear convection-diffusion equation. -/
noncomputable def nonlinearCorrectedStep2D (a b : ℝ) (f g r : ℝ → ℝ) (hx hy τ : ℝ)
    (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  let v := w ij
  let dx := ΔxCentered hx w ij
  let dy := ΔyCentered hy w ij
  let dxx := δxSq hx w ij
  let dyy := δySq hy w ij
  let dxy := ΔxCentered hx (fun p ↦ ΔyCentered hy w p) ij
  let dxxy := ΔyCentered hy (fun p ↦ δxSq hx w p) ij
  let dxyy := ΔxCentered hx (fun p ↦ δySq hy w p) ij
  let dxxyy := δxSq hx (fun p ↦ δySq hy w p) ij
  (a + (τ / 2) * (deriv f v ^ 2 + 2 * a * deriv r v) -
      2 * a * τ * iteratedDeriv 2 f v * dx - a * τ * iteratedDeriv 2 g v * dy) * dxx +
    (b + (τ / 2) * (deriv g v ^ 2 + 2 * b * deriv r v) -
      2 * b * τ * iteratedDeriv 2 g v * dy - b * τ * iteratedDeriv 2 f v * dx) * dyy -
    (deriv f v + (τ / 2) * (iteratedDeriv 2 f v * r v + 2 * deriv f v * deriv r v)) * dx -
    (deriv g v + (τ / 2) * (iteratedDeriv 2 g v * r v + 2 * deriv g v * deriv r v)) * dy + r v +
    τ * a * b * dxxyy - b * τ * deriv f v * dxyy - a * τ * deriv g v * dxxy +
    (τ / 2) * (2 * deriv f v * iteratedDeriv 2 f v + a * iteratedDeriv 2 r v -
      a * iteratedDeriv 3 f v * dx - a * iteratedDeriv 3 g v * dy) * dx ^ 2 +
    (τ / 2) * (2 * deriv g v * iteratedDeriv 2 g v + b * iteratedDeriv 2 r v -
      b * iteratedDeriv 3 g v * dy - b * iteratedDeriv 3 f v * dx) * dy ^ 2 +
    τ * (deriv f v * deriv g v - a * iteratedDeriv 2 g v * dx -
      b * iteratedDeriv 2 f v * dy) * dxy +
    τ * (iteratedDeriv 2 f v * deriv g v + deriv f v * iteratedDeriv 2 g v) * dx * dy +
    (τ / 2) * deriv r v * r v

theorem nonlinearCorrectedStep2D_def (a b : ℝ) (f g r : ℝ → ℝ) (hx hy τ : ℝ)
    (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    nonlinearCorrectedStep2D a b f g r hx hy τ w ij =
      let v := w ij
      let dx := ΔxCentered hx w ij
      let dy := ΔyCentered hy w ij
      let dxx := δxSq hx w ij
      let dyy := δySq hy w ij
      let dxy := ΔxCentered hx (fun p ↦ ΔyCentered hy w p) ij
      let dxxy := ΔyCentered hy (fun p ↦ δxSq hx w p) ij
      let dxyy := ΔxCentered hx (fun p ↦ δySq hy w p) ij
      let dxxyy := δxSq hx (fun p ↦ δySq hy w p) ij
      (a + (τ / 2) * (deriv f v ^ 2 + 2 * a * deriv r v) -
          2 * a * τ * iteratedDeriv 2 f v * dx - a * τ * iteratedDeriv 2 g v * dy) * dxx +
        (b + (τ / 2) * (deriv g v ^ 2 + 2 * b * deriv r v) -
          2 * b * τ * iteratedDeriv 2 g v * dy - b * τ * iteratedDeriv 2 f v * dx) * dyy -
        (deriv f v + (τ / 2) * (iteratedDeriv 2 f v * r v + 2 * deriv f v * deriv r v)) * dx -
        (deriv g v + (τ / 2) * (iteratedDeriv 2 g v * r v + 2 * deriv g v * deriv r v)) * dy + r v +
        τ * a * b * dxxyy - b * τ * deriv f v * dxyy - a * τ * deriv g v * dxxy +
        (τ / 2) * (2 * deriv f v * iteratedDeriv 2 f v + a * iteratedDeriv 2 r v -
          a * iteratedDeriv 3 f v * dx - a * iteratedDeriv 3 g v * dy) * dx ^ 2 +
        (τ / 2) * (2 * deriv g v * iteratedDeriv 2 g v + b * iteratedDeriv 2 r v -
          b * iteratedDeriv 3 g v * dy - b * iteratedDeriv 3 f v * dx) * dy ^ 2 +
        τ * (deriv f v * deriv g v - a * iteratedDeriv 2 g v * dx -
          b * iteratedDeriv 2 f v * dy) * dxy +
        τ * (iteratedDeriv 2 f v * deriv g v + deriv f v * iteratedDeriv 2 g v) * dx * dy +
        (τ / 2) * deriv r v * r v := by rfl

/-- Solution predicate for the corrected nonlinear Dirichlet difference scheme `\eqref{eqn4.3}`. -/
def IsNonlinearCorrectedSol (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n : ℕ)
    (v : ℕ → (ℤ × ℤ) → ℝ) : Prop :=
  (∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
    δtFwd (tauStep T n) v k ij =
      nonlinearCorrectedStep2D a b f g r (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
        (tauStep T n) (v k) ij) ∧
  (∀ ij ∈ barOmega2D m₁ m₂, v 0 ij = φ (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij)) ∧
  (∀ k, 1 ≤ k → k ≤ n → ∀ ij ∈ gamma2D m₁ m₂,
    v k ij = α (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k))

theorem isNonlinearCorrectedSol_def (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n : ℕ) (v : ℕ → (ℤ × ℤ) → ℝ) :
    IsNonlinearCorrectedSol L₁ R₁ L₂ R₂ T a b f g r φ α m₁ m₂ n v =
      ((∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
        δtFwd (tauStep T n) v k ij =
          nonlinearCorrectedStep2D a b f g r (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
            (tauStep T n) (v k) ij) ∧
      (∀ ij ∈ barOmega2D m₁ m₂, v 0 ij = φ (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij)) ∧
      (∀ k, 1 ≤ k → k ≤ n → ∀ ij ∈ gamma2D m₁ m₂,
        v k ij = α (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k))) := by rfl

/-- Local truncation error of the corrected nonlinear scheme `\eqref{eqn4.3a}` evaluated on the
grid restriction $U = \text{sampleGrid2D}\,u$. -/
noncomputable def nonlinearLocalTruncErr2D (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (u : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) (ij : ℤ × ℤ) : ℝ :=
  let U := sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u
  δtFwd (tauStep T n) U k ij -
    nonlinearCorrectedStep2D a b f g r (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
      (tauStep T n) (U k) ij

theorem nonlinearLocalTruncErr2D_def (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (u : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) (ij : ℤ × ℤ) :
    nonlinearLocalTruncErr2D L₁ R₁ L₂ R₂ T a b f g r u m₁ m₂ n k ij =
      δtFwd (tauStep T n) (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u) k ij -
        nonlinearCorrectedStep2D a b f g r (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
          (tauStep T n) (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) ij := by rfl

private lemma Δy_δxSq_comm (hx hy : ℝ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    ΔyCentered hy (fun p ↦ δxSq hx w p) ij = δxSq hx (fun p ↦ ΔyCentered hy w p) ij := by
  rcases ij with ⟨i, j⟩
  simp only [ΔyCentered_apply, δxSq_apply]
  ring

private lemma Δx_δySq_comm (hx hy : ℝ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    ΔxCentered hx (fun p ↦ δySq hy w p) ij = δySq hy (fun p ↦ ΔxCentered hx w p) ij := by
  rcases ij with ⟨i, j⟩
  simp only [ΔxCentered_apply, δySq_apply]
  ring

private lemma abs_mul_sub_mul_le {A B a b M : ℝ} (hA : |A| ≤ M) (hb : |b| ≤ M) :
    |A * B - a * b| ≤ M * |B - b| + M * |A - a| := by
  have heq : A * B - a * b = A * (B - b) + (A - a) * b := by ring
  rw [heq]
  calc |A * (B - b) + (A - a) * b| ≤ |A * (B - b)| + |(A - a) * b| := abs_add_le _ _
    _ = |A| * |B - b| + |A - a| * |b| := by rw [abs_mul, abs_mul]
    _ ≤ M * |B - b| + |A - a| * M := by gcongr
    _ = M * |B - b| + M * |A - a| := by ring

private lemma abs_mul3_sub_mul3_le {A B C a b c M : ℝ}
    (hA : |A| ≤ M) (hB : |B| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (hM : 0 ≤ M) :
    |A * B * C - a * b * c| ≤ M ^ 2 * |C - c| + M ^ 2 * |B - b| + M ^ 2 * |A - a| := by
  have h1 : |A * B| ≤ M ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hA hB (abs_nonneg _) hM
  have heq : A * B * C - a * b * c = (A * B) * (C - c) + (A * B - a * b) * c := by ring
  rw [heq]
  calc |(A * B) * (C - c) + (A * B - a * b) * c|
      ≤ |(A * B) * (C - c)| + |(A * B - a * b) * c| := abs_add_le _ _
    _ = |A * B| * |C - c| + |A * B - a * b| * |c| := by rw [abs_mul (A * B), abs_mul (A * B - _)]
    _ ≤ M ^ 2 * |C - c| + (M * |B - b| + M * |A - a|) * M := by
        gcongr; exact abs_mul_sub_mul_le hA hb
    _ = M ^ 2 * |C - c| + M ^ 2 * |B - b| + M ^ 2 * |A - a| := by ring

private lemma bnd_prod1 {c1 c2 u d M δ : ℝ} (h1 : |c1| ≤ M) (h2 : |c2| ≤ M)
    (he : |d - u| ≤ δ) (hM : 1 ≤ M) : |c1 * c2 * (u - d)| ≤ M ^ 4 * δ := by
  have hM0 : 0 ≤ M := by linarith
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) he
  have h24 : M ^ 2 ≤ M ^ 4 := by
    have : 1 ≤ M ^ 2 := by nlinarith
    calc M ^ 2 = M ^ 2 * 1 := by ring
      _ ≤ M ^ 2 * M ^ 2 := by gcongr
      _ = M ^ 4 := by ring
  rw [abs_mul, abs_mul, abs_sub_comm]
  calc |c1| * |c2| * |d - u| ≤ M * M * δ := by gcongr
    _ = M ^ 2 * δ := by ring
    _ ≤ M ^ 4 * δ := by gcongr

private lemma bnd_prod2 {c1 c2 u1 u2 d1 d2 M δ : ℝ} (hc1 : |c1| ≤ M) (hc2 : |c2| ≤ M)
    (hd1 : |d1| ≤ M) (hu2 : |u2| ≤ M) (he1 : |d1 - u1| ≤ δ) (he2 : |d2 - u2| ≤ δ)
    (hM : 1 ≤ M) : |c1 * c2 * (u1 * u2 - d1 * d2)| ≤ 2 * M ^ 4 * δ := by
  have hM0 : 0 ≤ M := by linarith
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) he1
  have h34 : M ^ 3 ≤ M ^ 4 := by
    calc M ^ 3 ≤ M ^ 3 * M := le_mul_of_one_le_right (by positivity) hM
      _ = M ^ 4 := by ring
  have hdiff : |d1 * d2 - u1 * u2| ≤ 2 * M * δ := by
    have h := abs_mul_sub_mul_le (B := d2) (a := u1) hd1 hu2
    calc |d1 * d2 - u1 * u2| ≤ M * |d2 - u2| + M * |d1 - u1| := h
      _ ≤ M * δ + M * δ := by gcongr
      _ = 2 * M * δ := by ring
  rw [abs_mul, abs_mul, abs_sub_comm]
  calc |c1| * |c2| * |d1 * d2 - u1 * u2| ≤ M * M * (2 * M * δ) := by gcongr
    _ = 2 * M ^ 3 * δ := by ring
    _ ≤ 2 * M ^ 4 * δ := by gcongr

private lemma bnd_prod3 {c1 c2 u1 u2 u3 d1 d2 d3 M δ : ℝ} (hc1 : |c1| ≤ M) (hc2 : |c2| ≤ M)
    (hd1 : |d1| ≤ M) (hd2 : |d2| ≤ M) (hu2 : |u2| ≤ M) (hu3 : |u3| ≤ M)
    (he1 : |d1 - u1| ≤ δ) (he2 : |d2 - u2| ≤ δ) (he3 : |d3 - u3| ≤ δ) (hM : 1 ≤ M) :
    |(c1 / 2) * c2 * (u1 * u2 * u3 - d1 * d2 * d3)| ≤ 2 * M ^ 4 * δ := by
  have hM0 : 0 ≤ M := by linarith
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) he1
  have hdiff : |d1 * d2 * d3 - u1 * u2 * u3| ≤ 3 * M ^ 2 * δ := by
    have h := abs_mul3_sub_mul3_le (A := d1) (B := d2) (C := d3) (a := u1) hd1 hd2 hu2 hu3 hM0
    calc |d1 * d2 * d3 - u1 * u2 * u3|
        ≤ M ^ 2 * |d3 - u3| + M ^ 2 * |d2 - u2| + M ^ 2 * |d1 - u1| := h
      _ ≤ M ^ 2 * δ + M ^ 2 * δ + M ^ 2 * δ := by gcongr
      _ = 3 * M ^ 2 * δ := by ring
  have h34 : M ^ 3 ≤ M ^ 4 := by
    calc M ^ 3 ≤ M ^ 3 * M := le_mul_of_one_le_right (by positivity) hM
      _ = M ^ 4 := by ring
  rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
  calc |c1| / 2 * |c2| * |d1 * d2 * d3 - u1 * u2 * u3|
      ≤ (M / 2) * M * (3 * M ^ 2 * δ) := by gcongr
    _ = (3 / 2) * M ^ 4 * δ := by ring
    _ ≤ 2 * M ^ 4 * δ := by nlinarith [pow_nonneg hM0 4]

private lemma bnd_sum2 {p q e B M δ : ℝ} (hp : |p| ≤ 2 * M ^ 2) (hq : |q| ≤ 2 * M ^ 2)
    (he : |e| ≤ B * δ) (hM : 1 ≤ M) : |((p + q) / 2) * e| ≤ 2 * M ^ 2 * B * δ := by
  have hM0 : 0 ≤ M := by linarith
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcoef : |p + q| / 2 ≤ 2 * M ^ 2 := by linarith [abs_add_le p q]
  calc |p + q| / 2 * |e| ≤ (2 * M ^ 2) * (B * δ) := by gcongr
    _ = 2 * M ^ 2 * B * δ := by ring

private lemma bnd_sum2_4 {p q e M δ : ℝ} (hp : |p| ≤ 2 * M ^ 2) (hq : |q| ≤ 2 * M ^ 2)
    (he : |e| ≤ δ) (hM : 1 ≤ M) : |((p + q) / 2) * e| ≤ 2 * M ^ 4 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans he
  have h24 : M ^ 2 ≤ M ^ 4 := by
    have : 0 ≤ M ^ 2 * (M ^ 2 - 1) := mul_nonneg (sq_nonneg M) (by nlinarith)
    linarith
  calc |((p + q) / 2) * e| ≤ 2 * M ^ 2 * 1 * δ := bnd_sum2 hp hq (by simpa using he) hM
    _ = 2 * M ^ 2 * δ := by ring
    _ ≤ 2 * M ^ 4 * δ := by gcongr

private noncomputable def nonlinearTauRem (a b f1 f2 f3 g1 g2 g3 r0 r1 r2
    ux uy uxx uyy uxy uxxy uxyy uxxyy dx dy dxx dyy dxy dxxy dxyy dxxyy : ℝ) : ℝ :=
  a * b * (uxxyy - dxxyy) - b * f1 * (uxyy - dxyy) - a * g1 * (uxxy - dxxy) -
    2 * a * f2 * (ux * uxx - dx * dxx) - 2 * b * g2 * (uy * uyy - dy * dyy) -
    a * g2 * (uy * uxx - dy * dxx) - b * f2 * (ux * uyy - dx * dyy) -
    a * g2 * (ux * uxy - dx * dxy) - b * f2 * (uy * uxy - dy * dxy) +
    ((f1 ^ 2 + 2 * a * r1) / 2) * (uxx - dxx) + ((g1 ^ 2 + 2 * b * r1) / 2) * (uyy - dyy) +
    f1 * g1 * (uxy - dxy) - (a / 2) * f3 * (ux ^ 3 - dx ^ 3) -
    (b / 2) * g3 * (uy ^ 3 - dy ^ 3) - (a / 2) * g3 * (uy * ux ^ 2 - dy * dx ^ 2) -
    (b / 2) * f3 * (ux * uy ^ 2 - dx * dy ^ 2) +
    ((2 * f1 * f2 + a * r2) / 2) * (ux ^ 2 - dx ^ 2) +
    ((2 * g1 * g2 + b * r2) / 2) * (uy ^ 2 - dy ^ 2) +
    (f2 * g1 + f1 * g2) * (ux * uy - dx * dy) -
    ((f2 * r0 + 2 * f1 * r1) / 2) * (ux - dx) -
    ((g2 * r0 + 2 * g1 * r1) / 2) * (uy - dy)

private lemma nonlinear_err_alg {a b hx hy τ f1 f2 f3 g1 g2 g3 r0 r1 r2
    dt ut utt ux uy uxx uyy uxy uxxx uyyy uxxy uxyy uxxxx uyyyy uxxyy
    dx dy dxx dyy dxy dxxy dxyy dxxyy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (hpde : ut + f1 * ux + g1 * uy = a * uxx + b * uyy + r0)
    (hutt : utt = a ^ 2 * uxxxx + b ^ 2 * uyyyy + 2 * a * b * uxxyy - 2 * a * f1 * uxxx -
      2 * b * g1 * uyyy - 2 * b * f1 * uxyy - 2 * a * g1 * uxxy - 4 * a * f2 * ux * uxx -
      4 * b * g2 * uy * uyy - 2 * a * g2 * uy * uxx - 2 * b * f2 * ux * uyy -
      2 * a * g2 * ux * uxy - 2 * b * f2 * uy * uxy + (f1 ^ 2 + 2 * a * r1) * uxx +
      (g1 ^ 2 + 2 * b * r1) * uyy + 2 * f1 * g1 * uxy - a * f3 * ux ^ 3 - b * g3 * uy ^ 3 -
      a * g3 * uy * ux ^ 2 - b * f3 * ux * uy ^ 2 + (2 * f1 * f2 + a * r2) * ux ^ 2 +
      (2 * g1 * g2 + b * r2) * uy ^ 2 + 2 * (f2 * g1 + f1 * g2) * ux * uy -
      (f2 * r0 + 2 * f1 * r1) * ux - (g2 * r0 + 2 * g1 * r1) * uy + r1 * r0) :
    dt - ((a + (τ / 2) * (f1 ^ 2 + 2 * a * r1) - 2 * a * τ * f2 * dx - a * τ * g2 * dy) * dxx +
        (b + (τ / 2) * (g1 ^ 2 + 2 * b * r1) - 2 * b * τ * g2 * dy - b * τ * f2 * dx) * dyy -
        (f1 + (τ / 2) * (f2 * r0 + 2 * f1 * r1)) * dx -
        (g1 + (τ / 2) * (g2 * r0 + 2 * g1 * r1)) * dy + r0 +
        τ * a * b * dxxyy - b * τ * f1 * dxyy - a * τ * g1 * dxxy +
        (τ / 2) * (2 * f1 * f2 + a * r2 - a * f3 * dx - a * g3 * dy) * dx ^ 2 +
        (τ / 2) * (2 * g1 * g2 + b * r2 - b * g3 * dy - b * f3 * dx) * dy ^ 2 +
        τ * (f1 * g1 - a * g2 * dx - b * f2 * dy) * dxy +
        τ * (f2 * g1 + f1 * g2) * dx * dy + (τ / 2) * r1 * r0) -
      (hx ^ 2 * (a * τ / hx ^ 2 - 1 / 6) * ((a / 2) * uxxxx - f1 * uxxx) +
        hy ^ 2 * (b * τ / hy ^ 2 - 1 / 6) * ((b / 2) * uyyyy - g1 * uyyy)) =
      (dt - (ut + (τ / 2) * utt)) - a * (dxx - (uxx + (hx ^ 2 / 12) * uxxxx)) -
        b * (dyy - (uyy + (hy ^ 2 / 12) * uyyyy)) + f1 * (dx - (ux + (hx ^ 2 / 6) * uxxx)) +
        g1 * (dy - (uy + (hy ^ 2 / 6) * uyyy)) +
        τ * nonlinearTauRem a b f1 f2 f3 g1 g2 g3 r0 r1 r2 ux uy uxx uyy uxy uxxy uxyy uxxyy
          dx dy dxx dyy dxy dxxy dxyy dxxyy := by
  have hut' : ut = a * uxx + b * uyy + r0 - f1 * ux - g1 * uy := by linarith
  rw [hut', hutt]; dsimp only [nonlinearTauRem]; field_simp; ring

private lemma nonlinear_delta_tau_bound {a b f1 f2 f3 g1 g2 g3 r0 r1 r2
    ux uy uxx uyy uxy uxxy uxyy uxxyy dx dy dxx dyy dxy dxxy dxyy dxxyy M δ : ℝ}
    (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hf1 : |f1| ≤ M) (hf2 : |f2| ≤ M) (hf3 : |f3| ≤ M)
    (hg1 : |g1| ≤ M) (hg2 : |g2| ≤ M) (hg3 : |g3| ≤ M)
    (hr0 : |r0| ≤ M) (hr1 : |r1| ≤ M) (hr2 : |r2| ≤ M)
    (hux : |ux| ≤ M) (huy : |uy| ≤ M) (huxx : |uxx| ≤ M) (huyy : |uyy| ≤ M) (huxy : |uxy| ≤ M)
    (hdx : |dx| ≤ M) (hdy : |dy| ≤ M)
    (edx : |dx - ux| ≤ δ) (edy : |dy - uy| ≤ δ) (edxx : |dxx - uxx| ≤ δ)
    (edyy : |dyy - uyy| ≤ δ) (edxy : |dxy - uxy| ≤ δ) (edxxy : |dxxy - uxxy| ≤ δ)
    (edxyy : |dxyy - uxyy| ≤ δ) (edxxyy : |dxxyy - uxxyy| ≤ δ) :
    |nonlinearTauRem a b f1 f2 f3 g1 g2 g3 r0 r1 r2 ux uy uxx uyy uxy uxxy uxyy uxxyy
      dx dy dxx dyy dxy dxxy dxyy dxxyy| ≤ 64 * M ^ 4 * δ := by
  dsimp only [nonlinearTauRem]
  have hM0 : 0 ≤ M := by linarith
  have hM24 : M ^ 2 ≤ M ^ 4 := by
    have : 1 ≤ M ^ 2 := by nlinarith
    calc M ^ 2 = M ^ 2 * 1 := by ring
      _ ≤ M ^ 2 * M ^ 2 := by gcongr
      _ = M ^ 4 := by ring
  have hM34 : M ^ 3 ≤ M ^ 4 := by
    calc M ^ 3 ≤ M ^ 3 * M := le_mul_of_one_le_right (by positivity) hM
      _ = M ^ 4 := by ring
  have hpr : ∀ {x y : ℝ}, |x| ≤ M → |y| ≤ M → |x * y| ≤ 2 * M ^ 2 := fun {x y} hx hy ↦ by
    have h1 := mul_le_mul hx hy (abs_nonneg _) hM0
    have h2 : M ^ 2 ≤ 2 * M ^ 2 := by nlinarith [sq_nonneg M]
    rw [abs_mul]; linarith only [h1, h2]
  have hpr2 : ∀ {x y : ℝ}, |x| ≤ M → |y| ≤ M → |2 * x * y| ≤ 2 * M ^ 2 := fun {x y} hx hy ↦ by
    have h1 := mul_le_mul hx hy (abs_nonneg _) hM0
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1]
  have hsq : ∀ {x : ℝ}, |x| ≤ M → |x ^ 2| ≤ 2 * M ^ 2 := fun {x} hx ↦ by
    have h1 : |x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h2 : M ^ 2 ≤ 2 * M ^ 2 := by nlinarith [sq_nonneg M]
    rw [abs_pow]; linarith only [h1, h2]
  have hdx2 : |ux ^ 2 - dx ^ 2| ≤ 2 * M * δ := by
    rw [abs_sub_comm, sq, sq]
    calc |dx * dx - ux * ux| ≤ M * |dx - ux| + M * |dx - ux| :=
          abs_mul_sub_mul_le (B := dx) (a := ux) hdx hux
      _ ≤ M * δ + M * δ := by gcongr
      _ = 2 * M * δ := by ring
  have hdy2 : |uy ^ 2 - dy ^ 2| ≤ 2 * M * δ := by
    rw [abs_sub_comm, sq, sq]
    calc |dy * dy - uy * uy| ≤ M * |dy - uy| + M * |dy - uy| :=
          abs_mul_sub_mul_le (B := dy) (a := uy) hdy huy
      _ ≤ M * δ + M * δ := by gcongr
      _ = 2 * M * δ := by ring
  have hdxdy : |ux * uy - dx * dy| ≤ 2 * M * δ := by
    rw [abs_sub_comm]
    calc |dx * dy - ux * uy| ≤ M * |dy - uy| + M * |dx - ux| :=
          abs_mul_sub_mul_le (B := dy) (a := ux) hdx huy
      _ ≤ M * δ + M * δ := by gcongr
      _ = 2 * M * δ := by ring
  have b1 := bnd_prod1 ha hb edxxyy hM
  have b2 := bnd_prod1 hb hf1 edxyy hM
  have b3 := bnd_prod1 ha hg1 edxxy hM
  have b4 : |2 * a * f2 * (ux * uxx - dx * dxx)| ≤ 4 * M ^ 4 * δ := by
    rw [show 2 * a * f2 * (ux * uxx - dx * dxx) = 2 * (a * f2 * (ux * uxx - dx * dxx)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [bnd_prod2 ha hf2 hdx huxx edx edxx hM]
  have b5 : |2 * b * g2 * (uy * uyy - dy * dyy)| ≤ 4 * M ^ 4 * δ := by
    rw [show 2 * b * g2 * (uy * uyy - dy * dyy) = 2 * (b * g2 * (uy * uyy - dy * dyy)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [bnd_prod2 hb hg2 hdy huyy edy edyy hM]
  have b6 := bnd_prod2 ha hg2 hdy huxx edy edxx hM
  have b7 := bnd_prod2 hb hf2 hdx huyy edx edyy hM
  have b8 := bnd_prod2 ha hg2 hdx huxy edx edxy hM
  have b9 := bnd_prod2 hb hf2 hdy huxy edy edxy hM
  have b10 := bnd_sum2_4 (hsq hf1) (hpr2 ha hr1) ((abs_sub_comm _ _).trans_le edxx) hM
  have b11 := bnd_sum2_4 (hsq hg1) (hpr2 hb hr1) ((abs_sub_comm _ _).trans_le edyy) hM
  have b12 := bnd_prod1 hf1 hg1 edxy hM
  have b13 : |(a / 2) * f3 * (ux ^ 3 - dx ^ 3)| ≤ 2 * M ^ 4 * δ := by
    simpa [pow_succ] using bnd_prod3 ha hf3 hdx hdx hux hux edx edx edx hM
  have b14 : |(b / 2) * g3 * (uy ^ 3 - dy ^ 3)| ≤ 2 * M ^ 4 * δ := by
    simpa [pow_succ] using bnd_prod3 hb hg3 hdy hdy huy huy edy edy edy hM
  have b15 : |(a / 2) * g3 * (uy * ux ^ 2 - dy * dx ^ 2)| ≤ 2 * M ^ 4 * δ := by
    have heq : uy * ux ^ 2 - dy * dx ^ 2 = uy * ux * ux - dy * dx * dx := by ring
    rw [heq]; exact bnd_prod3 ha hg3 hdy hdx hux hux edy edx edx hM
  have b16 : |(b / 2) * f3 * (ux * uy ^ 2 - dx * dy ^ 2)| ≤ 2 * M ^ 4 * δ := by
    have heq : ux * uy ^ 2 - dx * dy ^ 2 = ux * uy * uy - dx * dy * dy := by ring
    rw [heq]; exact bnd_prod3 hb hf3 hdx hdy huy huy edx edy edy hM
  have b17 : |((2 * f1 * f2 + a * r2) / 2) * (ux ^ 2 - dx ^ 2)| ≤ 4 * M ^ 4 * δ := by
    calc _ ≤ 2 * M ^ 2 * (2 * M) * δ := bnd_sum2 (hpr2 hf1 hf2) (hpr ha hr2) hdx2 hM
      _ = 4 * M ^ 3 * δ := by ring
      _ ≤ 4 * M ^ 4 * δ := by gcongr
  have b18 : |((2 * g1 * g2 + b * r2) / 2) * (uy ^ 2 - dy ^ 2)| ≤ 4 * M ^ 4 * δ := by
    calc _ ≤ 2 * M ^ 2 * (2 * M) * δ := bnd_sum2 (hpr2 hg1 hg2) (hpr hb hr2) hdy2 hM
      _ = 4 * M ^ 3 * δ := by ring
      _ ≤ 4 * M ^ 4 * δ := by gcongr
  have b19 : |(f2 * g1 + f1 * g2) * (ux * uy - dx * dy)| ≤ 4 * M ^ 4 * δ := by
    have hc : |f2 * g1 + f1 * g2| ≤ 2 * M ^ 2 := by
      have h1 : |f2 * g1| ≤ M ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hf2 hg1 (abs_nonneg _) hM0
      have h2 : |f1 * g2| ≤ M ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hf1 hg2 (abs_nonneg _) hM0
      linarith only [abs_add_le (f2 * g1) (f1 * g2), h1, h2]
    rw [abs_mul]
    calc |f2 * g1 + f1 * g2| * |ux * uy - dx * dy| ≤ (2 * M ^ 2) * (2 * M * δ) := by gcongr
      _ = 4 * M ^ 3 * δ := by ring
      _ ≤ 4 * M ^ 4 * δ := by gcongr
  have b20 := bnd_sum2_4 (hpr hf2 hr0) (hpr2 hf1 hr1) ((abs_sub_comm _ _).trans_le edx) hM
  have b21 := bnd_sum2_4 (hpr hg2 hr0) (hpr2 hg1 hr1) ((abs_sub_comm _ _).trans_le edy) hM
  have hadd : ∀ {x y A B : ℝ}, |x| ≤ A → |y| ≤ B → |x + y| ≤ A + B := fun hx hy ↦
    (abs_add_le _ _).trans (add_le_add hx hy)
  have hsub : ∀ {x y A B : ℝ}, |x| ≤ A → |y| ≤ B → |x - y| ≤ A + B := fun hx hy ↦
    (abs_sub _ _).trans (add_le_add hx hy)
  have s5 := hsub (hsub (hsub (hsub b1 b2) b3) b4) b5
  have s10 := hadd (hsub (hsub (hsub (hsub s5 b6) b7) b8) b9) b10
  have s15 := hsub (hsub (hsub (hadd (hadd s10 b11) b12) b13) b14) b15
  have s21 := hsub (hsub (hadd (hadd (hadd (hsub s15 b16) b17) b18) b19) b20) b21
  have hM4δ : 0 ≤ M ^ 4 * δ := by positivity
  calc _ ≤ _ := s21
    _ ≤ 64 * M ^ 4 * δ := by linarith only [hM4δ]

private lemma exists_comp_bound2D {L₁ R₁ L₂ R₂ T : ℝ} {u : (ℝ × ℝ) → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (closedCylinder2D L₁ R₁ L₂ R₂ T))
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∃ M ≥ 0, ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T, |φ (u q.1 q.2)| ≤ M :=
  exists_bound_on_closedCylinder2D (hφ.comp_continuousOn hu)

private lemma tau_mul_sq_le (τ hx hy : ℝ) :
    τ * (hx ^ 2 + hy ^ 2) ≤ τ ^ 2 + hx ^ 4 + hy ^ 4 := by
  nlinarith [sq_nonneg (τ - hx ^ 2), sq_nonneg (τ - hy ^ 2), sq_nonneg hx, sq_nonneg hy]

private lemma nonlinear_trunc_combine {a b f1 g1 hx hy τ M E Mttt Mx5 My5 Mx6 My6
    err lead_x lead_y d_t d_xx d_yy d_x d_y rem : ℝ}
    (hτ : 0 < τ) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hMttt : 0 ≤ Mttt) (hMx5 : 0 ≤ Mx5) (hMy5 : 0 ≤ My5) (hMx6 : 0 ≤ Mx6) (hMy6 : 0 ≤ My6)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hf1 : |f1| ≤ M) (hg1 : |g1| ≤ M)
    (hdecomp : err - (lead_x + lead_y) = d_t - a * d_xx - b * d_yy + f1 * d_x + g1 * d_y + τ * rem)
    (ht : |d_t| ≤ Mttt / 2 * τ ^ 2)
    (hxx : |d_xx| ≤ Mx6 / 60 * hx ^ 4) (hyy : |d_yy| ≤ My6 / 60 * hy ^ 4)
    (hx_ : |d_x| ≤ Mx5 / 24 * hx ^ 4) (hy_ : |d_y| ≤ My5 / 24 * hy ^ 4)
    (hrem : |rem| ≤ 64 * M ^ 4 * (E * (hx ^ 2 + hy ^ 2))) :
    |err - (lead_x + lead_y)| ≤
      (Mttt / 2 + M * Mx6 / 60 + M * My6 / 60 + M * Mx5 / 24 + M * My5 / 24 + 64 * M ^ 4 * E) *
        (τ ^ 2 + hx ^ 4 + hy ^ 4) := by
  rw [hdecomp]
  have hTxx : |a * d_xx| ≤ (M * Mx6 / 60) * hx ^ 4 := by
    rw [abs_mul]; exact (mul_le_mul ha hxx (abs_nonneg _) hM).trans_eq (by ring)
  have hTyy : |b * d_yy| ≤ (M * My6 / 60) * hy ^ 4 := by
    rw [abs_mul]; exact (mul_le_mul hb hyy (abs_nonneg _) hM).trans_eq (by ring)
  have hTx : |f1 * d_x| ≤ (M * Mx5 / 24) * hx ^ 4 := by
    rw [abs_mul]; exact (mul_le_mul hf1 hx_ (abs_nonneg _) hM).trans_eq (by ring)
  have hTy : |g1 * d_y| ≤ (M * My5 / 24) * hy ^ 4 := by
    rw [abs_mul]; exact (mul_le_mul hg1 hy_ (abs_nonneg _) hM).trans_eq (by ring)
  have hτΔ : |τ * rem| ≤ 64 * M ^ 4 * E * (τ ^ 2 + hx ^ 4 + hy ^ 4) := by
    rw [abs_mul, abs_of_pos hτ]
    calc τ * |rem| ≤ τ * (64 * M ^ 4 * (E * (hx ^ 2 + hy ^ 2))) :=
          mul_le_mul_of_nonneg_left hrem hτ.le
      _ = 64 * M ^ 4 * E * (τ * (hx ^ 2 + hy ^ 2)) := by ring
      _ ≤ 64 * M ^ 4 * E * (τ ^ 2 + hx ^ 4 + hy ^ 4) :=
          mul_le_mul_of_nonneg_left (tau_mul_sq_le τ hx hy) (by positivity)
  have h6 : |d_t - a * d_xx - b * d_yy + f1 * d_x + g1 * d_y + τ * rem| ≤
      |d_t| + |a * d_xx| + |b * d_yy| + |f1 * d_x| + |g1 * d_y| + |τ * rem| := by
    have h1 := abs_sub d_t (a * d_xx); have h2 := abs_sub (d_t - a * d_xx) (b * d_yy)
    have h3 := abs_add_le (d_t - a * d_xx - b * d_yy) (f1 * d_x)
    have h4 := abs_add_le (d_t - a * d_xx - b * d_yy + f1 * d_x) (g1 * d_y)
    have h5 := abs_add_le (d_t - a * d_xx - b * d_yy + f1 * d_x + g1 * d_y) (τ * rem)
    linarith only [h1, h2, h3, h4, h5]
  have hτ2 : 0 ≤ τ ^ 2 := sq_nonneg _; have hx4_0 : 0 ≤ hx ^ 4 := by positivity
  have hy4_0 : 0 ≤ hy ^ 4 := by positivity
  have hs_t := mul_le_mul_of_nonneg_left (by linarith only [hx4_0, hy4_0] :
    τ ^ 2 ≤ τ ^ 2 + hx ^ 4 + hy ^ 4) (by positivity : 0 ≤ Mttt / 2)
  have hs_xx := mul_le_mul_of_nonneg_left (by linarith only [hτ2, hy4_0] :
    hx ^ 4 ≤ τ ^ 2 + hx ^ 4 + hy ^ 4) (by positivity : 0 ≤ M * Mx6 / 60)
  have hs_yy := mul_le_mul_of_nonneg_left (by linarith only [hτ2, hx4_0] :
    hy ^ 4 ≤ τ ^ 2 + hx ^ 4 + hy ^ 4) (by positivity : 0 ≤ M * My6 / 60)
  have hs_x := mul_le_mul_of_nonneg_left (by linarith only [hτ2, hy4_0] :
    hx ^ 4 ≤ τ ^ 2 + hx ^ 4 + hy ^ 4) (by positivity : 0 ≤ M * Mx5 / 24)
  have hs_y := mul_le_mul_of_nonneg_left (by linarith only [hτ2, hx4_0] :
    hy ^ 4 ≤ τ ^ 2 + hx ^ 4 + hy ^ 4) (by positivity : 0 ≤ M * My5 / 24)
  have hcomb : Mttt / 2 * (τ ^ 2 + hx ^ 4 + hy ^ 4) +
      (M * Mx6 / 60) * (τ ^ 2 + hx ^ 4 + hy ^ 4) + (M * My6 / 60) * (τ ^ 2 + hx ^ 4 + hy ^ 4) +
      (M * Mx5 / 24) * (τ ^ 2 + hx ^ 4 + hy ^ 4) + (M * My5 / 24) * (τ ^ 2 + hx ^ 4 + hy ^ 4) +
      64 * M ^ 4 * E * (τ ^ 2 + hx ^ 4 + hy ^ 4) =
      (Mttt / 2 + M * Mx6 / 60 + M * My6 / 60 + M * Mx5 / 24 + M * My5 / 24 + 64 * M ^ 4 * E) *
        (τ ^ 2 + hx ^ 4 + hy ^ 4) := by ring
  linarith only [h6, ht, hTxx, hTyy, hTx, hTy, hτΔ, hs_t, hs_xx, hs_yy, hs_x, hs_y, hcomb]

/-- Quantitative local truncation error expansion of the corrected nonlinear scheme
`\eqref{eqn4.3a}`: the residual equals the two leading $(r_x - 1/6)$ and $(r_y - 1/6)$ spatial
terms plus $O(\tau^2 + h_x^4 + h_y^4)$. -/
theorem nonlinearLocalTruncErr2D_expansion {L₁ R₁ L₂ R₂ T a b : ℝ} {f g r : ℝ → ℝ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemC664 L₁ R₁ L₂ R₂ T u)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (hr : ContDiff ℝ 2 r)
    (hpde : SatisfiesNonlinearPDE2D L₁ R₁ L₂ R₂ T a b f g r u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
      ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
        let hx := gridStep L₁ R₁ m₁
        let hy := gridStep L₂ R₂ m₂
        let τ := tauStep T n
        let p := gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij
        let t := gridTime T n k
        |nonlinearLocalTruncErr2D L₁ R₁ L₂ R₂ T a b f g r u m₁ m₂ n k ij -
          (hx ^ 2 * (stepRatio a τ hx - 1 / 6) *
              ((a / 2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x, .x] u p t -
                deriv f (u p t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x] u p t) +
            hy ^ 2 * (stepRatio b τ hy - 1 / 6) *
              ((b / 2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y, .y] u p t -
                deriv g (u p t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y] u p t))| ≤
          C * (τ ^ 2 + hx ^ 4 + hy ^ 4) := by
  have hu' : MemSmooth2D L₁ R₁ L₂ R₂ T 6 6 4 u := memC664_iff.mp hu
  have hpde_cl := satisfiesNonlinearPDE2D_on_closedCylinder2D h₁ h₂ hT
    (memSmooth2D_of_memC664 hu) (hf.of_le (by norm_num)) (hg.of_le (by norm_num))
    hr.continuous hpde
  have hutt_eq := nonlinear2D_second_time_deriv_eq h₁ h₂ hT hu hf hg hr hpde
  have hcu : ContinuousOn (Function.uncurry u) (closedCylinder2D L₁ R₁ L₂ R₂ T) := by
    have hu_un :=
      (memSmooth2D_def L₁ R₁ L₂ R₂ T 6 6 4 u ▸ hu') [] (by decide) (by decide) (by decide)
    rw [wordDeriv2D_nil] at hu_un; exact hu_un.1
  obtain ⟨Mf1, hMf1_0, hMf1⟩ := exists_comp_bound2D hcu (hf.continuous_deriv (by norm_num))
  obtain ⟨Mf2, hMf2_0, hMf2⟩ :=
    exists_comp_bound2D hcu (hf.continuous_iteratedDeriv 2 (by norm_num))
  obtain ⟨Mf3, hMf3_0, hMf3⟩ := exists_comp_bound2D hcu (hf.continuous_iteratedDeriv 3 le_rfl)
  obtain ⟨Mg1, hMg1_0, hMg1⟩ := exists_comp_bound2D hcu (hg.continuous_deriv (by norm_num))
  obtain ⟨Mg2, hMg2_0, hMg2⟩ :=
    exists_comp_bound2D hcu (hg.continuous_iteratedDeriv 2 (by norm_num))
  obtain ⟨Mg3, hMg3_0, hMg3⟩ := exists_comp_bound2D hcu (hg.continuous_iteratedDeriv 3 le_rfl)
  obtain ⟨Mr0, hMr0_0, hMr0⟩ := exists_comp_bound2D hcu hr.continuous
  obtain ⟨Mr1, hMr1_0, hMr1⟩ := exists_comp_bound2D hcu (hr.continuous_deriv (by norm_num))
  obtain ⟨Mr2, hMr2_0, hMr2⟩ := exists_comp_bound2D hcu (hr.continuous_iteratedDeriv 2 le_rfl)
  have wb := fun ds hx hy ht ↦ wordDeriv2D_bound hu' ds hx hy ht
  obtain ⟨Mttt, hMttt_0, hMttt⟩ := wb [.t, .t, .t] (by decide) (by decide) (by decide)
  obtain ⟨Mx1, hMx1_0, hMx1⟩ := wb [.x] (by decide) (by decide) (by decide)
  obtain ⟨My1, hMy1_0, hMy1⟩ := wb [.y] (by decide) (by decide) (by decide)
  obtain ⟨Mx2, hMx2_0, hMx2⟩ := wb [.x, .x] (by decide) (by decide) (by decide)
  obtain ⟨My2, hMy2_0, hMy2⟩ := wb [.y, .y] (by decide) (by decide) (by decide)
  obtain ⟨Mxy, hMxy_0, hMxy⟩ := wb [.y, .x] (by decide) (by decide) (by decide)
  obtain ⟨Mx3, hMx3_0, hMx3⟩ := wb [.x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨My3, hMy3_0, hMy3⟩ := wb [.y, .y, .y] (by decide) (by decide) (by decide)
  obtain ⟨Mx4, hMx4_0, hMx4⟩ := wb [.x, .x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨My4, hMy4_0, hMy4⟩ := wb [.y, .y, .y, .y] (by decide) (by decide) (by decide)
  obtain ⟨Mx5, hMx5_0, hMx5⟩ := wb [.x, .x, .x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨My5, hMy5_0, hMy5⟩ := wb [.y, .y, .y, .y, .y] (by decide) (by decide) (by decide)
  obtain ⟨Mx6, hMx6_0, hMx6⟩ := wb [.x, .x, .x, .x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨My6, hMy6_0, hMy6⟩ := wb [.y, .y, .y, .y, .y, .y] (by decide) (by decide) (by decide)
  obtain ⟨Cxxyy, hCxxyy_0, hCxxyy⟩ := crossDiff2D_δxSq_δySq_bound h₁ h₂ hT hu
  obtain ⟨Cxxy, hCxxy_0, hCxxy⟩ := crossDiff2D_δxSq_Δy_bound h₁ h₂ hT hu
  obtain ⟨Cxyy, hCxyy_0, hCxyy⟩ := crossDiff2D_δySq_Δx_bound h₁ h₂ hT hu
  obtain ⟨Cxy, hCxy_0, hCxy⟩ := crossDiff2D_Δx_Δy_bound h₁ h₂ hT hu
  obtain ⟨M, hM_eq⟩ : ∃ x, x = Mf1 + Mf2 + Mf3 + Mg1 + Mg2 + Mg3 + Mr0 + Mr1 + Mr2 +
    Mx1 + My1 + 2 * Mx2 + 2 * My2 + Mxy + |a| + |b| + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    have := abs_nonneg a; have := abs_nonneg b; rw [hM_eq]; linarith
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨E, hE_eq⟩ : ∃ x, x = Mx3 / 2 + My3 / 2 + Mx4 / 3 + My4 / 3 +
    Cxxyy + Cxxy + Cxyy + Cxy := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE_eq]; positivity
  refine ⟨Mttt / 2 + M * Mx6 / 60 + M * My6 / 60 + M * Mx5 / 24 + M * My5 / 24 +
    64 * M ^ 4 * E, by positivity, ?_⟩
  rintro m₁ m₂ n hm₁ hm₂ hn k hk ⟨i, j⟩ hij
  dsimp only
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂; set τ := tauStep T n
  set x := gridCoord L₁ R₁ m₁ i; set y := gridCoord L₂ R₂ m₂ j; set t := gridTime T n k
  set U := sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u
  have hhx : 0 < hx := gridStep_pos h₁ hm₁; have hhy : 0 < hy := gridStep_pos h₂ hm₂
  have hτ : 0 < τ := tauStep_pos hT hn
  have hmem_omega := mem_omega2D_iff.mp hij
  obtain ⟨hxm, hx0, hxp⟩ := interior_gridCoord_triple h₁.le hmem_omega.1.1 hmem_omega.1.2
  obtain ⟨hym, hy0, hyp⟩ := interior_gridCoord_triple h₂.le hmem_omega.2.1 hmem_omega.2.2
  have ht0 : t ∈ Icc 0 T := gridTime_mem_Icc hT.le hn hk.le
  have ht1 : t + τ ∈ Icc 0 T := by rw [← gridTime_succ]; exact gridTime_mem_Icc hT.le hn hk
  have hq : ((x, y), t) ∈ closedCylinder2D L₁ R₁ L₂ R₂ T :=
    mem_closedCylinder2D_iff.mpr ⟨⟨hx0, hy0⟩, ht0⟩
  have hp_eq : gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ (i, j) = (x, y) := gridPoint2D_def _ _ _ _ _ _ _
  have ht_cd := memSmooth2D_contDiffOn_t hT hu' (ds := []) (m := 3)
    (by decide) (by decide) (by decide) hx0 hy0
  have ht_iter : ∀ d ≤ 3, ∀ s ∈ Icc 0 T,
      iteratedDerivWithin d (fun z ↦ u (x, y) z) (Icc 0 T) s =
        wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate d Coord2D.t) u (x, y) s := fun d hd s hs ↦ by
    have h := ht_cd.2 d hd s hs; simp only [wordDeriv2D_nil, List.append_nil] at h; exact h
  have ht_tay := forwardTimeTaylor_bound hτ ht0 ht1
    (ht_cd.1.congr fun s _ ↦ (congrFun (congrFun (wordDeriv2D_nil L₁ R₁ L₂ R₂ T u) (x, y)) s).symm)
    (fun s hs ↦ by
      rw [ht_iter 3 le_rfl s hs]
      exact hMttt ((x, y), s) (mem_closedCylinder2D_iff.mpr ⟨⟨hx0, hy0⟩, hs⟩))
  have hδt_eq : δtFwd τ U k (i, j) = (u (x, y) (t + τ) - u (x, y) t) / τ := by
    simp only [δtFwd_apply, U, sampleGrid2D_apply, hp_eq, t, τ, gridTime_succ]
  rw [← hδt_eq, ht_iter 1 (by decide) t ht0, ht_iter 2 (by decide) t ht0] at ht_tay
  have hx_cd := memSmooth2D_contDiffOn_x h₁ hu' (ds := []) (m := 6)
    (by decide) (by decide) (by decide) hy0 ht0
  have hx_cd6 : ContDiffOn ℝ 6 (fun s ↦ u (s, y) t) (Icc L₁ R₁) :=
    hx_cd.1.congr fun s _ ↦ (congrFun (congrFun (wordDeriv2D_nil L₁ R₁ L₂ R₂ T u) (s, y)) t).symm
  have hx_iter : ∀ d ≤ 6, ∀ s ∈ Icc L₁ R₁,
      iteratedDerivWithin d (fun z ↦ u (z, y) t) (Icc L₁ R₁) s =
        wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate d Coord2D.x) u (s, y) t := fun d hd s hs ↦ by
    have h := hx_cd.2 d hd s hs; simp only [wordDeriv2D_nil, List.append_nil] at h; exact h
  have hx_sh : gridCoord L₁ R₁ m₁ (i - 1) = x - hx ∧ gridCoord L₁ R₁ m₁ (i + 1) = x + hx := by
    refine ⟨?_, ?_⟩
    · rw [show (i - 1 : ℤ) = i + (-1 : ℤ) by ring, gridCoord_add_int]; simp [x, hx]; ring
    · rw [show (i + 1 : ℤ) = i + (1 : ℤ) by ring, gridCoord_add_int]; simp [x, hx]
  have hδxx_eq : δxSq hx (U k) (i, j) =
      (u (x + hx, y) t - 2 * u (x, y) t + u (x - hx, y) t) / hx ^ 2 := by
    simp only [δxSq_apply, U, sampleGrid2D_apply, gridPoint2D_def, hx_sh.1, hx_sh.2, x, y, t]
  have hΔx_eq : ΔxCentered hx (U k) (i, j) = (u (x + hx, y) t - u (x - hx, y) t) / (2 * hx) := by
    simp only [ΔxCentered_apply, U, sampleGrid2D_apply, gridPoint2D_def, hx_sh.1, hx_sh.2, x, y, t]
  have hxx4 := centeredSecondDiff_order4_bound hhx hxm hx0 hxp hx_cd6 (fun s hs ↦ by
    rw [hx_iter 6 le_rfl s hs]
    exact hMx6 ((s, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hs, hy0⟩, ht0⟩))
  rw [← hδxx_eq, hx_iter 2 (by decide) x hx0, hx_iter 4 (by decide) x hx0] at hxx4
  have hxx2 := centeredSecondDiff_order2_bound hhx hxm hx0 hxp (hx_cd6.of_le (by norm_num))
    (fun s hs ↦ by
      rw [hx_iter 4 (by decide) s hs]
      exact hMx4 ((s, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hs, hy0⟩, ht0⟩))
  rw [← hδxx_eq, hx_iter 2 (by decide) x hx0] at hxx2
  have hx4 := centeredFirstDiff_order4_bound hhx hxm hx0 hxp (hx_cd6.of_le (by norm_num))
    (fun s hs ↦ by
      rw [hx_iter 5 (by decide) s hs]
      exact hMx5 ((s, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hs, hy0⟩, ht0⟩))
  rw [← hΔx_eq, hx_iter 1 (by decide) x hx0, hx_iter 3 (by decide) x hx0] at hx4
  have hx2 := centeredFirstDiff_order2_bound hhx hxm hx0 hxp (hx_cd6.of_le (by norm_num))
    (fun s hs ↦ by
      rw [hx_iter 3 (by decide) s hs]
      exact hMx3 ((s, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hs, hy0⟩, ht0⟩))
  rw [← hΔx_eq, hx_iter 1 (by decide) x hx0] at hx2
  have hΔx_abs : |ΔxCentered hx (U k) (i, j)| ≤ M := by
    rw [hΔx_eq]
    have h := deltaXCentered_abs_le hhx hxm hxp (hx_cd6.of_le (by norm_num)) (fun s hs ↦ by
      rw [hx_iter 1 (by decide) s hs]
      exact hMx1 ((s, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hs, hy0⟩, ht0⟩))
    have := abs_nonneg a; have := abs_nonneg b; rw [hM_eq]; linarith
  have hy_cd := memSmooth2D_contDiffOn_y h₂ hu' (ds := []) (m := 6)
    (by decide) (by decide) (by decide) hx0 ht0
  have hy_cd6 : ContDiffOn ℝ 6 (fun s ↦ u (x, s) t) (Icc L₂ R₂) :=
    hy_cd.1.congr fun s _ ↦ (congrFun (congrFun (wordDeriv2D_nil L₁ R₁ L₂ R₂ T u) (x, s)) t).symm
  have hy_iter : ∀ d ≤ 6, ∀ s ∈ Icc L₂ R₂,
      iteratedDerivWithin d (fun z ↦ u (x, z) t) (Icc L₂ R₂) s =
        wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate d Coord2D.y) u (x, s) t := fun d hd s hs ↦ by
    have h := hy_cd.2 d hd s hs; simp only [wordDeriv2D_nil, List.append_nil] at h; exact h
  have hy_sh : gridCoord L₂ R₂ m₂ (j - 1) = y - hy ∧ gridCoord L₂ R₂ m₂ (j + 1) = y + hy := by
    refine ⟨?_, ?_⟩
    · rw [show (j - 1 : ℤ) = j + (-1 : ℤ) by ring, gridCoord_add_int]; simp [y, hy]; ring
    · rw [show (j + 1 : ℤ) = j + (1 : ℤ) by ring, gridCoord_add_int]; simp [y, hy]
  have hδyy_eq : δySq hy (U k) (i, j) =
      (u (x, y + hy) t - 2 * u (x, y) t + u (x, y - hy) t) / hy ^ 2 := by
    simp only [δySq_apply, U, sampleGrid2D_apply, gridPoint2D_def, hy_sh.1, hy_sh.2, x, y, t]
  have hΔy_eq : ΔyCentered hy (U k) (i, j) = (u (x, y + hy) t - u (x, y - hy) t) / (2 * hy) := by
    simp only [ΔyCentered_apply, U, sampleGrid2D_apply, gridPoint2D_def, hy_sh.1, hy_sh.2, x, y, t]
  have hyy4 := centeredSecondDiff_order4_bound hhy hym hy0 hyp hy_cd6 (fun s hs ↦ by
    rw [hy_iter 6 le_rfl s hs]
    exact hMy6 ((x, s), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx0, hs⟩, ht0⟩))
  rw [← hδyy_eq, hy_iter 2 (by decide) y hy0, hy_iter 4 (by decide) y hy0] at hyy4
  have hyy2 := centeredSecondDiff_order2_bound hhy hym hy0 hyp (hy_cd6.of_le (by norm_num))
    (fun s hs ↦ by
      rw [hy_iter 4 (by decide) s hs]
      exact hMy4 ((x, s), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx0, hs⟩, ht0⟩))
  rw [← hδyy_eq, hy_iter 2 (by decide) y hy0] at hyy2
  have hy4 := centeredFirstDiff_order4_bound hhy hym hy0 hyp (hy_cd6.of_le (by norm_num))
    (fun s hs ↦ by
      rw [hy_iter 5 (by decide) s hs]
      exact hMy5 ((x, s), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx0, hs⟩, ht0⟩))
  rw [← hΔy_eq, hy_iter 1 (by decide) y hy0, hy_iter 3 (by decide) y hy0] at hy4
  have hy2 := centeredFirstDiff_order2_bound hhy hym hy0 hyp (hy_cd6.of_le (by norm_num))
    (fun s hs ↦ by
      rw [hy_iter 3 (by decide) s hs]
      exact hMy3 ((x, s), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx0, hs⟩, ht0⟩))
  rw [← hΔy_eq, hy_iter 1 (by decide) y hy0] at hy2
  have hΔy_abs : |ΔyCentered hy (U k) (i, j)| ≤ M := by
    rw [hΔy_eq]
    have h := deltaXCentered_abs_le hhy hym hyp (hy_cd6.of_le (by norm_num)) (fun s hs ↦ by
      rw [hy_iter 1 (by decide) s hs]
      exact hMy1 ((x, s), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx0, hs⟩, ht0⟩))
    have := abs_nonneg a; have := abs_nonneg b; rw [hM_eq]; linarith
  have hS2_0 : 0 ≤ hx ^ 2 + hy ^ 2 := by positivity
  have hhx2_0 : 0 ≤ hx ^ 2 := sq_nonneg hx; have hhy2_0 : 0 ≤ hy ^ 2 := sq_nonneg hy
  have hS2_le : ∀ {val uval B s : ℝ}, 0 ≤ B → B ≤ E → 0 ≤ s → s ≤ hx ^ 2 + hy ^ 2 →
      |val - uval| ≤ B * s → |val - uval| ≤ E * (hx ^ 2 + hy ^ 2) := fun _ hBE hs0 hsS h ↦
    h.trans ((mul_le_mul_of_nonneg_right hBE hs0).trans (mul_le_mul_of_nonneg_left hsS hE0))
  have h_cxy : |ΔxCentered hx (fun p ↦ ΔyCentered hy (U k) p) (i, j) -
      wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x] u (x, y) t| ≤ E * (hx ^ 2 + hy ^ 2) :=
    hS2_le hCxy_0 (by rw [hE_eq]; linarith) hS2_0 le_rfl
      (by simpa only [hp_eq] using hCxy m₁ m₂ n hm₁ hm₂ hn k hk.le (i, j) hij)
  have h_cxxy : |ΔyCentered hy (fun p ↦ δxSq hx (U k) p) (i, j) -
      wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x, .x] u (x, y) t| ≤ E * (hx ^ 2 + hy ^ 2) :=
    hS2_le hCxxy_0 (by rw [hE_eq]; linarith) hS2_0 le_rfl
      (by rw [Δy_δxSq_comm, ← hp_eq]; exact hCxxy m₁ m₂ n hm₁ hm₂ hn k hk.le (i, j) hij)
  have h_cxyy : |ΔxCentered hx (fun p ↦ δySq hy (U k) p) (i, j) -
      wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .y, .y] u (x, y) t| ≤ E * (hx ^ 2 + hy ^ 2) :=
    hS2_le hCxyy_0 (by rw [hE_eq]; linarith) hS2_0 le_rfl
      (by rw [Δx_δySq_comm, ← hp_eq]; exact hCxyy m₁ m₂ n hm₁ hm₂ hn k hk.le (i, j) hij)
  have h_cxxyy : |δxSq hx (fun p ↦ δySq hy (U k) p) (i, j) -
      wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .x, .x] u (x, y) t| ≤ E * (hx ^ 2 + hy ^ 2) :=
    hS2_le hCxxyy_0 (by rw [hE_eq]; linarith) hS2_0 le_rfl
      (by simpa only [hp_eq] using hCxxyy m₁ m₂ n hm₁ hm₂ hn k hk.le (i, j) hij)
  have hpa := abs_nonneg a; have hpb := abs_nonneg b
  have ha_le : |a| ≤ M := by rw [hM_eq]; linarith
  have hb_le : |b| ≤ M := by rw [hM_eq]; linarith
  have hM_le : ∀ {v B : ℝ}, |v| ≤ B → B + |a| + |b| ≤ M → |v| ≤ M :=
    fun h1 h2 ↦ by linarith only [h1, h2, hpa, hpb]
  have hf1_le : |deriv f (u (x, y) t)| ≤ M := hM_le (hMf1 _ hq) (by rw [hM_eq]; linarith)
  have hg1_le : |deriv g (u (x, y) t)| ≤ M := hM_le (hMg1 _ hq) (by rw [hM_eq]; linarith)
  simp only [List.replicate] at ht_tay hxx4 hyy4 hx4 hy4 hx2 hy2 hxx2 hyy2
  have hΔ_bound := nonlinear_delta_tau_bound hM1 (mul_nonneg hE0 hS2_0) ha_le hb_le hf1_le
    (hM_le (hMf2 _ hq) (by rw [hM_eq]; linarith)) (hM_le (hMf3 _ hq) (by rw [hM_eq]; linarith))
    hg1_le (hM_le (hMg2 _ hq) (by rw [hM_eq]; linarith))
    (hM_le (hMg3 _ hq) (by rw [hM_eq]; linarith)) (hM_le (hMr0 _ hq) (by rw [hM_eq]; linarith))
    (hM_le (hMr1 _ hq) (by rw [hM_eq]; linarith)) (hM_le (hMr2 _ hq) (by rw [hM_eq]; linarith))
    (hM_le (hMx1 _ hq) (by rw [hM_eq]; linarith)) (hM_le (hMy1 _ hq) (by rw [hM_eq]; linarith))
    (hM_le (hMx2 _ hq) (by rw [hM_eq]; linarith)) (hM_le (hMy2 _ hq) (by rw [hM_eq]; linarith))
    (hM_le (hMxy _ hq) (by rw [hM_eq]; linarith)) hΔx_abs hΔy_abs
    (hS2_le (by positivity) (by rw [hE_eq]; linarith) hhx2_0 (by linarith) hx2)
    (hS2_le (by positivity) (by rw [hE_eq]; linarith) hhy2_0 (by linarith) hy2)
    (hS2_le (by positivity) (by rw [hE_eq]; linarith) hhx2_0 (by linarith) hxx2)
    (hS2_le (by positivity) (by rw [hE_eq]; linarith) hhy2_0 (by linarith) hyy2)
    h_cxy h_cxxy h_cxyy h_cxxyy
  rw [hp_eq]
  refine nonlinear_trunc_combine hτ hM0 hE0 hMttt_0 hMx5_0 hMy5_0 hMx6_0 hMy6_0
    ha_le hb_le hf1_le hg1_le ?_ ht_tay hxx4 hyy4 hx4 hy4 hΔ_bound
  have hUij : sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k (i, j) = u (x, y) t := by
    simp [sampleGrid2D_apply, hp_eq, t]
  have hpde0 := hpde_cl ((x, y), t) hq; have hutt0 := hutt_eq ((x, y), t) hq
  rw [nonlinear2DSecondTimeDerivRHS_def] at hutt0; dsimp only at hpde0 hutt0
  rw [nonlinearLocalTruncErr2D_def, nonlinearCorrectedStep2D_def, stepRatio_def, stepRatio_def]
  dsimp only [nonlinearTauRem, U]; rw [hUij]
  have hrx : hx ^ 2 * (a * τ / hx ^ 2 - 1 / 6) = a * τ - hx ^ 2 / 6 := by field_simp
  have hry : hy ^ 2 * (b * τ / hy ^ 2 - 1 / 6) = b * τ - hy ^ 2 / 6 := by field_simp
  rw [hrx, hry]; linear_combination (1 : ℝ) * hpde0 + (τ / 2) * hutt0

/-- Fourth-order consistency of the corrected nonlinear scheme `\eqref{eqn4.3a}` when the optimal
step-ratios $r_x = 1/6$ and $r_y = 1/6$ are chosen. -/
theorem nonlinearLocalTruncErr2D_order4 {L₁ R₁ L₂ R₂ T a b : ℝ} {f g r : ℝ → ℝ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemC664 L₁ R₁ L₂ R₂ T u)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (hr : ContDiff ℝ 2 r)
    (hpde : SatisfiesNonlinearPDE2D L₁ R₁ L₂ R₂ T a b f g r u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
      stepRatio a (tauStep T n) (gridStep L₁ R₁ m₁) = 1 / 6 →
      stepRatio b (tauStep T n) (gridStep L₂ R₂ m₂) = 1 / 6 →
      ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
        |nonlinearLocalTruncErr2D L₁ R₁ L₂ R₂ T a b f g r u m₁ m₂ n k ij| ≤
          C * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 4 + gridStep L₂ R₂ m₂ ^ 4) := by
  obtain ⟨C, hC0, hC⟩ := nonlinearLocalTruncErr2D_expansion h₁ h₂ hT hu hf hg hr hpde
  refine ⟨C, hC0, fun m₁ m₂ n hm₁ hm₂ hn hrx hry k hk ij hij ↦ ?_⟩
  have h := hC m₁ m₂ n hm₁ hm₂ hn k hk ij hij; dsimp only at h; rw [hrx, hry] at h; simpa using h

/-- Second-order consistency of the corrected nonlinear scheme `\eqref{eqn4.3a}` for general bounded
step-ratios $|r_x| \le R_{\max}$ and $|r_y| \le R_{\max}$. -/
theorem nonlinearLocalTruncErr2D_order2 {L₁ R₁ L₂ R₂ T a b Rmax : ℝ} {f g r : ℝ → ℝ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hRmax : 0 ≤ Rmax) (hu : MemC664 L₁ R₁ L₂ R₂ T u)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (hr : ContDiff ℝ 2 r)
    (hpde : SatisfiesNonlinearPDE2D L₁ R₁ L₂ R₂ T a b f g r u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
      |stepRatio a (tauStep T n) (gridStep L₁ R₁ m₁)| ≤ Rmax →
      |stepRatio b (tauStep T n) (gridStep L₂ R₂ m₂)| ≤ Rmax →
      ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
        |nonlinearLocalTruncErr2D L₁ R₁ L₂ R₂ T a b f g r u m₁ m₂ n k ij| ≤
          C * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) := by
  have hu' : MemSmooth2D L₁ R₁ L₂ R₂ T 6 6 4 u := memC664_iff.mp hu
  have hcu : ContinuousOn (Function.uncurry u) (closedCylinder2D L₁ R₁ L₂ R₂ T) := by
    have hu_un :=
      (memSmooth2D_def L₁ R₁ L₂ R₂ T 6 6 4 u ▸ hu') [] (by decide) (by decide) (by decide)
    rw [wordDeriv2D_nil] at hu_un; exact hu_un.1
  obtain ⟨C, hC0, hC⟩ := nonlinearLocalTruncErr2D_expansion h₁ h₂ hT hu hf hg hr hpde
  obtain ⟨Mf1, hMf1_0, hMf1⟩ := exists_comp_bound2D hcu (hf.continuous_deriv (by norm_num))
  obtain ⟨Mg1, hMg1_0, hMg1⟩ := exists_comp_bound2D hcu (hg.continuous_deriv (by norm_num))
  have wb := fun ds hx hy ht ↦ wordDeriv2D_bound hu' ds hx hy ht
  obtain ⟨Mx3, hMx3_0, hMx3⟩ := wb [.x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨My3, hMy3_0, hMy3⟩ := wb [.y, .y, .y] (by decide) (by decide) (by decide)
  obtain ⟨Mx4, hMx4_0, hMx4⟩ := wb [.x, .x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨My4, hMy4_0, hMy4⟩ := wb [.y, .y, .y, .y] (by decide) (by decide) (by decide)
  let D : ℝ := 1 + (R₁ - L₁) ^ 2 + (R₂ - L₂) ^ 2
  let Bx : ℝ := (Rmax + 1 / 6) * ((|a| / 2) * Mx4 + Mf1 * Mx3)
  let By : ℝ := (Rmax + 1 / 6) * ((|b| / 2) * My4 + Mg1 * My3)
  refine ⟨C * D + Bx + By, by positivity, fun m₁ m₂ n hm₁ hm₂ hn hrx hry k hk ij hij ↦ ?_⟩
  have h := hC m₁ m₂ n hm₁ hm₂ hn k hk ij hij; dsimp only at h
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂; set τ := tauStep T n
  set p := gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij; set t := gridTime T n k
  have hhx : 0 < hx := gridStep_pos h₁ hm₁; have hhy : 0 < hy := gridStep_pos h₂ hm₂
  have hbar := mem_barOmega2D_iff.mp (omega2D_subset_barOmega2D m₁ m₂ hij)
  have hq : (p, t) ∈ closedCylinder2D L₁ R₁ L₂ R₂ T := by
    rw [mem_closedCylinder2D_iff, gridPoint2D_fst, gridPoint2D_snd]
    exact ⟨⟨gridCoord_mem_Icc h₁.le hbar.1.1 hbar.1.2,
      gridCoord_mem_Icc h₂.le hbar.2.1 hbar.2.2⟩, gridTime_mem_Icc hT.le hn hk.le⟩
  have hhx_le : hx ^ 2 ≤ D := (pow_le_pow_left₀ hhx.le (gridStep_le_length h₁.le hm₁) 2).trans
    (by dsimp only [D]; linarith [sq_nonneg (R₂ - L₂)])
  have hhy_le : hy ^ 2 ≤ D := (pow_le_pow_left₀ hhy.le (gridStep_le_length h₂.le hm₂) 2).trans
    (by dsimp only [D]; linarith [sq_nonneg (R₁ - L₁)])
  have h1D : 1 ≤ D := by dsimp only [D]; linarith [sq_nonneg (R₁ - L₁), sq_nonneg (R₂ - L₂)]
  set Rx : ℝ := hx ^ 2 * (stepRatio a τ hx - 1 / 6) *
    ((a / 2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x, .x] u p t -
      deriv f (u p t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x] u p t)
  set Ry : ℝ := hy ^ 2 * (stepRatio b τ hy - 1 / 6) *
    ((b / 2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y, .y] u p t -
      deriv g (u p t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y] u p t)
  have hlead_x : |Rx| ≤ Bx * hx ^ 2 := by
    dsimp only [Rx, Bx]; rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg hx)]
    have h1 : |stepRatio a τ hx - 1 / 6| ≤ Rmax + 1 / 6 := by
      have := abs_sub (stepRatio a τ hx) (1 / 6 : ℝ)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at this; linarith
    have h2 : |(a / 2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x, .x] u p t -
        deriv f (u p t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x] u p t| ≤
        (|a| / 2) * Mx4 + Mf1 * Mx3 := calc
      _ ≤ |(a / 2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x, .x] u p t| +
          |deriv f (u p t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x] u p t| := abs_sub _ _
      _ = (|a| / 2) * |wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x, .x] u p t| +
          |deriv f (u p t)| * |wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x] u p t| := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      _ ≤ (|a| / 2) * Mx4 + Mf1 * Mx3 := by
        gcongr <;> [exact hMx4 _ hq; exact hMf1 _ hq; exact hMx3 _ hq]
    calc hx ^ 2 * |stepRatio a τ hx - 1 / 6| * |_ - _|
        ≤ hx ^ 2 * (Rmax + 1 / 6) * ((|a| / 2) * Mx4 + Mf1 * Mx3) := by gcongr
      _ = _ := by ring
  have hlead_y : |Ry| ≤ By * hy ^ 2 := by
    dsimp only [Ry, By]; rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg hy)]
    have h1 : |stepRatio b τ hy - 1 / 6| ≤ Rmax + 1 / 6 := by
      have := abs_sub (stepRatio b τ hy) (1 / 6 : ℝ)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at this; linarith
    have h2 : |(b / 2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y, .y] u p t -
        deriv g (u p t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y] u p t| ≤
        (|b| / 2) * My4 + Mg1 * My3 := calc
      _ ≤ |(b / 2) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y, .y] u p t| +
          |deriv g (u p t) * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y] u p t| := abs_sub _ _
      _ = (|b| / 2) * |wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y, .y] u p t| +
          |deriv g (u p t)| * |wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y] u p t| := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      _ ≤ (|b| / 2) * My4 + Mg1 * My3 := by
        gcongr <;> [exact hMy4 _ hq; exact hMg1 _ hq; exact hMy3 _ hq]
    calc hy ^ 2 * |stepRatio b τ hy - 1 / 6| * |_ - _|
        ≤ hy ^ 2 * (Rmax + 1 / 6) * ((|b| / 2) * My4 + Mg1 * My3) := by gcongr
      _ = _ := by ring
  have hsplit : |nonlinearLocalTruncErr2D L₁ R₁ L₂ R₂ T a b f g r u m₁ m₂ n k ij| ≤
      C * (τ ^ 2 + hx ^ 4 + hy ^ 4) + Bx * hx ^ 2 + By * hy ^ 2 := by
    have htri := abs_add_le
      (nonlinearLocalTruncErr2D L₁ R₁ L₂ R₂ T a b f g r u m₁ m₂ n k ij - (Rx + Ry)) (Rx + Ry)
    rw [sub_add_cancel] at htri
    linarith only [htri, h, hlead_x, hlead_y, abs_add_le Rx Ry]
  have hx4 : hx ^ 4 ≤ D * hx ^ 2 := (by ring : hx ^ 4 = hx ^ 2 * hx ^ 2) ▸
    mul_le_mul_of_nonneg_right hhx_le (sq_nonneg hx)
  have hy4 : hy ^ 4 ≤ D * hy ^ 2 := (by ring : hy ^ 4 = hy ^ 2 * hy ^ 2) ▸
    mul_le_mul_of_nonneg_right hhy_le (sq_nonneg hy)
  have hτ2 : τ ^ 2 ≤ D * τ ^ 2 := le_mul_of_one_le_left (sq_nonneg τ) h1D
  have hpoly : τ ^ 2 + hx ^ 4 + hy ^ 4 ≤ D * (τ ^ 2 + hx ^ 2 + hy ^ 2) := by
    have hD_dist : D * (τ ^ 2 + hx ^ 2 + hy ^ 2) = D * τ ^ 2 + D * hx ^ 2 + D * hy ^ 2 := by ring
    linarith only [hτ2, hx4, hy4, hD_dist]
  have hCpow : C * (τ ^ 2 + hx ^ 4 + hy ^ 4) ≤ C * D * (τ ^ 2 + hx ^ 2 + hy ^ 2) :=
    (mul_le_mul_of_nonneg_left hpoly hC0).trans_eq (by ring)
  have hbx : Bx * hx ^ 2 ≤ Bx * (τ ^ 2 + hx ^ 2 + hy ^ 2) :=
    mul_le_mul_of_nonneg_left
      (by linarith only [sq_nonneg τ, sq_nonneg hy] : hx ^ 2 ≤ τ ^ 2 + hx ^ 2 + hy ^ 2)
      (by positivity)
  have hby : By * hy ^ 2 ≤ By * (τ ^ 2 + hx ^ 2 + hy ^ 2) :=
    mul_le_mul_of_nonneg_left
      (by linarith only [sq_nonneg τ, sq_nonneg hx] : hy ^ 2 ≤ τ ^ 2 + hx ^ 2 + hy ^ 2)
      (by positivity)
  have hcomb : C * D * (τ ^ 2 + hx ^ 2 + hy ^ 2) + Bx * (τ ^ 2 + hx ^ 2 + hy ^ 2) +
      By * (τ ^ 2 + hx ^ 2 + hy ^ 2) = (C * D + Bx + By) * (τ ^ 2 + hx ^ 2 + hy ^ 2) := by ring
  linarith only [hsplit, hCpow, hbx, hby, hcomb]

end Papers.arxiv_2205_05864
