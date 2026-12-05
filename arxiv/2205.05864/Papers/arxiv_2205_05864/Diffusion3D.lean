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
public import Papers.arxiv_2205_05864.CrossDiff3D
import Mathlib.Topology.Separation.Hausdorff

/-!
# Section 6: Three-Dimensional Diffusion, Constant-Convection Schemes, and Stability

This module formalizes the 3D PDE/scheme definitions, $u_{tt}$ identity, and $L^\infty$ a priori
stability estimates from Section 6 of `arXiv:2205.05864v1`, proved under standard Lean axioms:

* The 3D linear convection-diffusion IBVP (`SatisfiesLinearPDE3D`, `SatisfiesLinearIBVP3D`), its
  closure extension to `closedCylinder3D`, and the second temporal derivative identity $u_{tt}$.
* The 3D corrected pure-diffusion scheme (`correctedScheme3DOp`, `IsCorrectedScheme3DSol`),
  3D constant-convection corrected scheme (`constConvCorrectedScheme3DOp`,
  `IsConstConvCorrectedScheme3DSol`), and classical 3D Euler scheme (`classicalEuler3DOp`,
  `IsClassicalEuler3DSol`).
* The 19-point stencil decomposition with nonnegative weights summing to $1$ under the 3D CFL
  conditions (`CFL3DPureDiff`, `CFL3DConstConv`) and a priori $L^\infty$ stability estimates
  (`apriori_estimate_3D`, `apriori_estimate_3D_constConv`).

## Main declarations

* `Papers.arxiv_2205_05864.SatisfiesLinearPDE3D`,
  `Papers.arxiv_2205_05864.SatisfiesLinearIBVP3D`,
  `Papers.arxiv_2205_05864.CFL3DPureDiff`, `Papers.arxiv_2205_05864.ClassicalCFL3D`,
  `Papers.arxiv_2205_05864.CFL3DConstConv`
* `Papers.arxiv_2205_05864.apriori_estimate_3D`,
  `Papers.arxiv_2205_05864.apriori_estimate_3D_constConv`

## Source correspondence

* `Optimal_convergence_rate_high_dimension.tex`, Section 6 (lines 588--697), `arXiv:2205.05864v1`.

## Formalization notes

See `Papers/arxiv_2205_05864/README.md` (`### Minor Typographical Notes`, Section 6,
lines 604, 627, 677).
-/

public section

namespace Papers.arxiv_2205_05864

open Set Filter
open scoped Topology

/-! ### 3D Linear Convection-Diffusion PDE, Closure Extension, and $u_{tt}$ Identity -/

/-- Three-dimensional linear convection-diffusion PDE `\eqref{3Deqn2a}` on $\Omega \times (0, T]$:
$u_t = \kappa_1 u_{xx} + \kappa_2 u_{yy} + \kappa_3 u_{zz} + \lambda_1 u_x + \lambda_2 u_y +
\lambda_3 u_z + f(\mathbf{x}, t)$. -/
def SatisfiesLinearPDE3D (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ)
    (f u : (ℝ × ℝ × ℝ) → ℝ → ℝ) : Prop :=
  ∀ p ∈ rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃, ∀ t ∈ Ioc 0 T,
    pderivT3 T u p t =
      κ₁ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x, .x] u p t +
      κ₂ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y] u p t +
      κ₃ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .z] u p t +
      lam₁ * pderivX3 L₁ R₁ u p t + lam₂ * pderivY3 L₂ R₂ u p t +
      lam₃ * pderivZ3 L₃ R₃ u p t + f p t

theorem satisfiesLinearPDE3D_def (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ)
    (f u : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    SatisfiesLinearPDE3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ f u =
      ∀ p ∈ rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃, ∀ t ∈ Ioc 0 T,
        pderivT3 T u p t =
          κ₁ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x, .x] u p t +
          κ₂ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y] u p t +
          κ₃ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .z] u p t +
          lam₁ * pderivX3 L₁ R₁ u p t + lam₂ * pderivY3 L₂ R₂ u p t +
          lam₃ * pderivZ3 L₃ R₃ u p t + f p t := by rfl

/-- Three-dimensional initial-boundary value problem `\eqref{3D_diffu1}`. -/
def SatisfiesLinearIBVP3D (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ)
    (φ : (ℝ × ℝ × ℝ) → ℝ) (α f u : (ℝ × ℝ × ℝ) → ℝ → ℝ) : Prop :=
  SatisfiesLinearPDE3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ f u ∧
    (∀ p ∈ closure (rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃), u p 0 = φ p) ∧
    (∀ p ∈ frontier (rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃), ∀ t ∈ Ioc 0 T, u p t = α p t)

theorem satisfiesLinearIBVP3D_def (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ)
    (φ : (ℝ × ℝ × ℝ) → ℝ) (α f u : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    SatisfiesLinearIBVP3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ φ α f u =
      (SatisfiesLinearPDE3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ f u ∧
        (∀ p ∈ closure (rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃), u p 0 = φ p) ∧
        (∀ p ∈ frontier (rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃), ∀ t ∈ Ioc 0 T, u p t = α p t)) := by
  rfl

/-- Monotonicity of `MemSmooth3D` in spatial and temporal differentiation orders. -/
theorem memSmooth3D_mono {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt px' py' pz' pt' : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u)
    (hx : px' ≤ px) (hy : py' ≤ py) (hz : pz' ≤ pz) (ht : pt' ≤ pt) :
    MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px' py' pz' pt' u := by
  rw [memSmooth3D_def] at hu ⊢
  intro ds _ _ _ _
  have h := hu ds (by omega) (by omega) (by omega) (by omega)
  exact ⟨h.1, fun _ ↦ h.2.1 (by omega), fun _ ↦ h.2.2.1 (by omega),
    fun _ ↦ h.2.2.2.1 (by omega), fun _ ↦ h.2.2.2.2 (by omega)⟩

/-- By continuity on `closedCylinder3D`, a smooth solution of `SatisfiesLinearPDE3D` satisfies the
PDE everywhere on $\bar{\Omega} \times [0, T]$. -/
theorem satisfiesLinearPDE3D_on_closedCylinder3D {L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ}
    {f u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 2 2 2 1 u)
    (hf : ContinuousOn (Function.uncurry f) (closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T))
    (hpde : SatisfiesLinearPDE3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ f u) :
    ∀ q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T,
      pderivT3 T u q.1 q.2 =
        κ₁ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x, .x] u q.1 q.2 +
        κ₂ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y] u q.1 q.2 +
        κ₃ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .z] u q.1 q.2 +
        lam₁ * pderivX3 L₁ R₁ u q.1 q.2 + lam₂ * pderivY3 L₂ R₂ u q.1 q.2 +
        lam₃ * pderivZ3 L₃ R₃ u q.1 q.2 + f q.1 q.2 := by
  let S := rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃ ×ˢ Ioc 0 T
  let K := closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T
  have hcl : K ⊆ closure S := by
    intro q hq
    have : closure S = K := by
      rw [show S = rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃ ×ˢ Ioc 0 T from rfl, closure_prod_eq,
        closure_rectDomain3D h₁ h₂ h₃, closure_Ioc hT.ne, ← closedCylinder3D_def]
    exact this ▸ hq
  have hsub : S ⊆ K := by
    rintro ⟨⟨x, y, z⟩, t⟩ ⟨hxyz, ⟨ht1, ht2⟩⟩
    rcases mem_rectDomain3D_iff.mp hxyz with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩
    exact mem_closedCylinder3D_iff.mpr ⟨⟨⟨hx1.le, hx2.le⟩, ⟨hy1.le, hy2.le⟩, ⟨hz1.le, hz2.le⟩⟩,
      ⟨ht1.le, ht2⟩⟩
  rw [memSmooth3D_def] at hu
  let lhs : ((ℝ × ℝ × ℝ) × ℝ) → ℝ := fun q ↦ pderivT3 T u q.1 q.2
  let rhs : ((ℝ × ℝ × ℝ) × ℝ) → ℝ := fun q ↦
    κ₁ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x, .x] u q.1 q.2 +
    κ₂ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y] u q.1 q.2 +
    κ₃ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .z] u q.1 q.2 +
    lam₁ * pderivX3 L₁ R₁ u q.1 q.2 + lam₂ * pderivY3 L₂ R₂ u q.1 q.2 +
    lam₃ * pderivZ3 L₃ R₃ u q.1 q.2 + f q.1 q.2
  have hl : ContinuousOn lhs K :=
    (hu [.t] (by decide) (by decide) (by decide) (by decide)).1.congr fun ⟨p, s⟩ _ ↦ by
      simp only [lhs, Function.uncurry, wordDeriv3D_cons_t, wordDeriv3D_nil]
  have hr : ContinuousOn rhs K := by
    have hxx := (hu [.x, .x] (by decide) (by decide) (by decide) (by decide)).1
    have hyy := (hu [.y, .y] (by decide) (by decide) (by decide) (by decide)).1
    have hzz := (hu [.z, .z] (by decide) (by decide) (by decide) (by decide)).1
    have hx := (hu [.x] (by decide) (by decide) (by decide) (by decide)).1
    have hy := (hu [.y] (by decide) (by decide) (by decide) (by decide)).1
    have hz := (hu [.z] (by decide) (by decide) (by decide) (by decide)).1
    have hsum : ContinuousOn
        (fun q ↦ κ₁ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x, .x] u q.1 q.2 +
          κ₂ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y] u q.1 q.2 +
          κ₃ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .z] u q.1 q.2 +
          lam₁ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x] u q.1 q.2 +
          lam₂ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y] u q.1 q.2 +
          lam₃ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z] u q.1 q.2 + f q.1 q.2) K :=
      ((((((continuousOn_const.mul hxx).add (continuousOn_const.mul hyy)).add
        (continuousOn_const.mul hzz)).add (continuousOn_const.mul hx)).add
        (continuousOn_const.mul hy)).add (continuousOn_const.mul hz)).add hf
    exact hsum.congr fun ⟨p, s⟩ _ ↦ by
      simp only [rhs, wordDeriv3D_cons_x, wordDeriv3D_cons_y,
        wordDeriv3D_cons_z, wordDeriv3D_nil]
  intro q hq
  have hne : (𝓝[S] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl hq)
  exact tendsto_nhds_unique ((hl q hq).mono hsub).tendsto
    ((((hr q hq).mono hsub).tendsto).congr'
      (eventually_mem_nhdsWithin.mono fun p hp ↦ (hpde p.1 hp.1 p.2 hp.2).symm))

private lemma hasDerivWithinAt_pde3D_rhs {a b : ℝ} {s : ℝ} (hs : s ∈ Icc a b)
    (hab : a < b) {κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ} {g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ : ℝ → ℝ}
    {d₁ d₂ d₃ d₄ d₅ d₆ d₇ : ℝ}
    (heq : ∀ r ∈ Icc a b,
      g₀ r = κ₁ * g₁ r + κ₂ * g₂ r + κ₃ * g₃ r + lam₁ * g₄ r + lam₂ * g₅ r + lam₃ * g₆ r + g₇ r)
    (h₁ : HasDerivWithinAt g₁ d₁ (Icc a b) s) (h₂ : HasDerivWithinAt g₂ d₂ (Icc a b) s)
    (h₃ : HasDerivWithinAt g₃ d₃ (Icc a b) s) (h₄ : HasDerivWithinAt g₄ d₄ (Icc a b) s)
    (h₅ : HasDerivWithinAt g₅ d₅ (Icc a b) s) (h₆ : HasDerivWithinAt g₆ d₆ (Icc a b) s)
    (h₇ : HasDerivWithinAt g₇ d₇ (Icc a b) s) :
    derivWithin g₀ (Icc a b) s =
      κ₁ * d₁ + κ₂ * d₂ + κ₃ * d₃ + lam₁ * d₄ + lam₂ * d₅ + lam₃ * d₆ + d₇ := by
  have hd : HasDerivWithinAt
      (fun r ↦ κ₁ * g₁ r + κ₂ * g₂ r + κ₃ * g₃ r + lam₁ * g₄ r + lam₂ * g₅ r + lam₃ * g₆ r + g₇ r)
      (κ₁ * d₁ + κ₂ * d₂ + κ₃ * d₃ + lam₁ * d₄ + lam₂ * d₅ + lam₃ * d₆ + d₇) (Icc a b) s :=
    ((((((h₁.const_mul κ₁).add (h₂.const_mul κ₂)).add (h₃.const_mul κ₃)).add
      (h₄.const_mul lam₁)).add (h₅.const_mul lam₂)).add (h₆.const_mul lam₃)).add h₇
  rw [derivWithin_congr heq (heq s hs)]
  exact hd.derivWithin (uniqueDiffOn_Icc hab s hs)

private lemma memSmooth3D_hasDeriv_step {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u)
    (d : Coord3D) (ds : List Coord3D) (hx : (d :: ds).count .x ≤ px) (hy : (d :: ds).count .y ≤ py)
    (hz : (d :: ds).count .z ≤ pz) (ht : (d :: ds).count .t ≤ pt) {x y z t : ℝ}
    (hx_m : x ∈ Icc L₁ R₁) (hy_m : y ∈ Icc L₂ R₂) (hz_m : z ∈ Icc L₃ R₃) (ht_m : t ∈ Icc 0 T) :
    match d with
    | .x => HasDerivWithinAt (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (s, y, z) t)
        (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.x :: ds) u (x, y, z) t) (Icc L₁ R₁) x
    | .y => HasDerivWithinAt (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, s, z) t)
        (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.y :: ds) u (x, y, z) t) (Icc L₂ R₂) y
    | .z => HasDerivWithinAt (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, s) t)
        (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.z :: ds) u (x, y, z) t) (Icc L₃ R₃) z
    | .t => HasDerivWithinAt (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) s)
        (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.t :: ds) u (x, y, z) t) (Icc 0 T) t := by
  rw [memSmooth3D_def] at hu
  cases d <;>
    simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero] at hx hy hz ht
  · rw [wordDeriv3D_cons_x, pderivX3_apply]
    exact ((hu ds (by omega) hy hz ht).2.1 (by omega) y hy_m z hz_m t ht_m x hx_m).hasDerivWithinAt
  · rw [wordDeriv3D_cons_y, pderivY3_apply]
    exact ((hu ds hx (by omega) hz ht).2.2.1
      (by omega) x hx_m z hz_m t ht_m y hy_m).hasDerivWithinAt
  · rw [wordDeriv3D_cons_z, pderivZ3_apply]
    exact ((hu ds hx hy (by omega) ht).2.2.2.1 (by omega) x hx_m y hy_m t ht_m z
      hz_m).hasDerivWithinAt
  · rw [wordDeriv3D_cons_t, pderivT3_apply]
    exact ((hu ds hx hy hz (by omega)).2.2.2.2 (by omega) x hx_m y hy_m z hz_m t
      ht_m).hasDerivWithinAt

private lemma diff_pde3D_step {L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ}
    {f u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u)
    (hf : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 2 2 2 1 f) (d : Coord3D) (ds : List Coord3D)
    (hux : (d :: ds).count .x + 2 ≤ 6) (huy : (d :: ds).count .y + 2 ≤ 6)
    (huz : (d :: ds).count .z + 2 ≤ 6) (hut : (d :: ds).count .t + 1 ≤ 4)
    (hfx : (d :: ds).count .x ≤ 2) (hfy : (d :: ds).count .y ≤ 2)
    (hfz : (d :: ds).count .z ≤ 2) (hft : (d :: ds).count .t ≤ 1)
    (hprev : ∀ q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T,
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds ++ [.t]) u q.1 q.2 =
        κ₁ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds ++ [.x, .x]) u q.1 q.2 +
        κ₂ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds ++ [.y, .y]) u q.1 q.2 +
        κ₃ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds ++ [.z, .z]) u q.1 q.2 +
        lam₁ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds ++ [.x]) u q.1 q.2 +
        lam₂ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds ++ [.y]) u q.1 q.2 +
        lam₃ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds ++ [.z]) u q.1 q.2 +
        wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds f q.1 q.2) :
    ∀ q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T,
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ((d :: ds) ++ [.t]) u q.1 q.2 =
        κ₁ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ((d :: ds) ++ [.x, .x]) u q.1 q.2 +
        κ₂ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ((d :: ds) ++ [.y, .y]) u q.1 q.2 +
        κ₃ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ((d :: ds) ++ [.z, .z]) u q.1 q.2 +
        lam₁ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ((d :: ds) ++ [.x]) u q.1 q.2 +
        lam₂ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ((d :: ds) ++ [.y]) u q.1 q.2 +
        lam₃ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ((d :: ds) ++ [.z]) u q.1 q.2 +
        wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (d :: ds) f q.1 q.2 := by
  have hu' := memC6664_iff.mp hu
  rintro ⟨⟨x, y, z⟩, t⟩ hq
  rcases mem_closedCylinder3D_iff.mp hq with ⟨⟨hx, hy, hz⟩, ht⟩
  have hdu : ∀ suf : List Coord3D, suf.count .x ≤ 2 → suf.count .y ≤ 2 → suf.count .z ≤ 2 →
      suf.count .t = 0 →
      (d :: (ds ++ suf)).count .x ≤ 6 ∧ (d :: (ds ++ suf)).count .y ≤ 6 ∧
        (d :: (ds ++ suf)).count .z ≤ 6 ∧ (d :: (ds ++ suf)).count .t ≤ 4 := by
    intro suf s1 s2 s3 s4
    simp only [List.count_cons, List.count_append] at hux huy huz hut ⊢
    omega
  have hstep : ∀ (d' : Coord3D) (suf : List Coord3D), d' = d → suf.count .x ≤ 2 → suf.count .y ≤ 2 →
      suf.count .z ≤ 2 → suf.count .t = 0 →
      match d' with
      | .x => HasDerivWithinAt (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds ++ suf) u (s, y, z) t)
          (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.x :: (ds ++ suf)) u (x, y, z) t) (Icc L₁ R₁) x
      | .y => HasDerivWithinAt (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds ++ suf) u (x, s, z) t)
          (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.y :: (ds ++ suf)) u (x, y, z) t) (Icc L₂ R₂) y
      | .z => HasDerivWithinAt (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds ++ suf) u (x, y, s) t)
          (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.z :: (ds ++ suf)) u (x, y, z) t) (Icc L₃ R₃) z
      | .t => HasDerivWithinAt (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds ++ suf) u (x, y, z) s)
          (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.t :: (ds ++ suf)) u (x, y, z) t) (Icc 0 T) t := by
    rintro d' suf rfl s1 s2 s3 s4
    have hc := hdu suf s1 s2 s3 s4
    exact memSmooth3D_hasDeriv_step hu' d' (ds ++ suf) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hx hy hz ht
  cases d
  · rw [List.cons_append, wordDeriv3D_cons_x, pderivX3_apply]
    exact hasDerivWithinAt_pde3D_rhs hx h₁
      (fun r hr ↦ hprev ((r, y, z), t) (mem_closedCylinder3D_iff.mpr ⟨⟨hr, hy, hz⟩, ht⟩))
      (hstep .x [.x, .x] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .x [.y, .y] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .x [.z, .z] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .x [.x] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .x [.y] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .x [.z] rfl (by decide) (by decide) (by decide) (by decide))
      (memSmooth3D_hasDeriv_step hf .x ds hfx hfy hfz hft hx hy hz ht)
  · rw [List.cons_append, wordDeriv3D_cons_y, pderivY3_apply]
    exact hasDerivWithinAt_pde3D_rhs hy h₂
      (fun r hr ↦ hprev ((x, r, z), t) (mem_closedCylinder3D_iff.mpr ⟨⟨hx, hr, hz⟩, ht⟩))
      (hstep .y [.x, .x] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .y [.y, .y] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .y [.z, .z] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .y [.x] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .y [.y] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .y [.z] rfl (by decide) (by decide) (by decide) (by decide))
      (memSmooth3D_hasDeriv_step hf .y ds hfx hfy hfz hft hx hy hz ht)
  · rw [List.cons_append, wordDeriv3D_cons_z, pderivZ3_apply]
    exact hasDerivWithinAt_pde3D_rhs hz h₃
      (fun r hr ↦ hprev ((x, y, r), t) (mem_closedCylinder3D_iff.mpr ⟨⟨hx, hy, hr⟩, ht⟩))
      (hstep .z [.x, .x] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .z [.y, .y] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .z [.z, .z] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .z [.x] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .z [.y] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .z [.z] rfl (by decide) (by decide) (by decide) (by decide))
      (memSmooth3D_hasDeriv_step hf .z ds hfx hfy hfz hft hx hy hz ht)
  · rw [List.cons_append, wordDeriv3D_cons_t, pderivT3_apply]
    exact hasDerivWithinAt_pde3D_rhs ht hT
      (fun r hr ↦ hprev ((x, y, z), r) (mem_closedCylinder3D_iff.mpr ⟨⟨hx, hy, hz⟩, hr⟩))
      (hstep .t [.x, .x] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .t [.y, .y] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .t [.z, .z] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .t [.x] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .t [.y] rfl (by decide) (by decide) (by decide) (by decide))
      (hstep .t [.z] rfl (by decide) (by decide) (by decide) (by decide))
      (memSmooth3D_hasDeriv_step hf .t ds hfx hfy hfz hft hx hy hz ht)

/-- Second temporal derivative identity $u_{tt} = L^2 u + L f + f_t$ for the 3D constant-coefficient
convection-diffusion PDE on `closedCylinder3D`. -/
theorem wordDeriv3D_tt_linearPDE3D {L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ}
    {f u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) (hf : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 2 2 2 1 f)
    (hpde : SatisfiesLinearPDE3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ f u) :
    ∀ q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T,
      let D := fun ds w ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds w q.1 q.2
      D [.t, .t] u =
        κ₁ ^ 2 * D [.x, .x, .x, .x] u + κ₂ ^ 2 * D [.y, .y, .y, .y] u +
        κ₃ ^ 2 * D [.z, .z, .z, .z] u +
        2 * κ₁ * lam₁ * D [.x, .x, .x] u + 2 * κ₂ * lam₂ * D [.y, .y, .y] u +
        2 * κ₃ * lam₃ * D [.z, .z, .z] u +
        lam₁ ^ 2 * D [.x, .x] u + lam₂ ^ 2 * D [.y, .y] u + lam₃ ^ 2 * D [.z, .z] u +
        2 * κ₁ * κ₂ * D [.y, .y, .x, .x] u + 2 * κ₂ * κ₃ * D [.z, .z, .y, .y] u +
        2 * κ₁ * κ₃ * D [.z, .z, .x, .x] u +
        2 * κ₁ * lam₂ * D [.y, .x, .x] u + 2 * κ₁ * lam₃ * D [.z, .x, .x] u +
        2 * κ₂ * lam₁ * D [.x, .y, .y] u + 2 * κ₂ * lam₃ * D [.z, .y, .y] u +
        2 * κ₃ * lam₁ * D [.x, .z, .z] u + 2 * κ₃ * lam₂ * D [.y, .z, .z] u +
        2 * lam₁ * lam₂ * D [.y, .x] u + 2 * lam₂ * lam₃ * D [.z, .y] u +
        2 * lam₁ * lam₃ * D [.z, .x] u +
        κ₁ * D [.x, .x] f + κ₂ * D [.y, .y] f + κ₃ * D [.z, .z] f +
        lam₁ * D [.x] f + lam₂ * D [.y] f + lam₃ * D [.z] f + D [.t] f := by
  have hu' := memC6664_iff.mp hu
  have hu2221 : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 2 2 2 1 u := by
    rw [memSmooth3D_def] at hu' ⊢
    intro ds hx hy hz ht
    have h := hu' ds (by omega) (by omega) (by omega) (by omega)
    exact ⟨h.1, fun _ ↦ h.2.1 (by omega), fun _ ↦ h.2.2.1 (by omega),
      fun _ ↦ h.2.2.2.1 (by omega), fun _ ↦ h.2.2.2.2 (by omega)⟩
  have hf0 : ContinuousOn (Function.uncurry f) (closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T) := by
    rw [memSmooth3D_def] at hf
    simpa only [wordDeriv3D_nil] using (hf [] (by decide) (by decide) (by decide) (by decide)).1
  have h0raw := satisfiesLinearPDE3D_on_closedCylinder3D h₁ h₂ h₃ hT hu2221 hf0 hpde
  have h0 : ∀ q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T,
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ([] ++ [.t]) u q.1 q.2 =
        κ₁ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ([] ++ [.x, .x]) u q.1 q.2 +
        κ₂ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ([] ++ [.y, .y]) u q.1 q.2 +
        κ₃ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ([] ++ [.z, .z]) u q.1 q.2 +
        lam₁ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ([] ++ [.x]) u q.1 q.2 +
        lam₂ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ([] ++ [.y]) u q.1 q.2 +
        lam₃ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ([] ++ [.z]) u q.1 q.2 +
        wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [] f q.1 q.2 := fun q hq ↦ by
    simpa only [List.nil_append, wordDeriv3D_cons_x, wordDeriv3D_cons_y, wordDeriv3D_cons_z,
      wordDeriv3D_cons_t, wordDeriv3D_nil] using h0raw q hq
  have ht := diff_pde3D_step h₁ h₂ h₃ hT hu hf .t [] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have hx := diff_pde3D_step h₁ h₂ h₃ hT hu hf .x [] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have hy := diff_pde3D_step h₁ h₂ h₃ hT hu hf .y [] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have hz := diff_pde3D_step h₁ h₂ h₃ hT hu hf .z [] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have hxx := diff_pde3D_step h₁ h₂ h₃ hT hu hf .x [.x] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hx
  have hyy := diff_pde3D_step h₁ h₂ h₃ hT hu hf .y [.y] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hy
  have hzz := diff_pde3D_step h₁ h₂ h₃ hT hu hf .z [.z] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz
  intro q hq
  have P : ∀ ds₁ ds₂ : List Coord3D, ds₁.Perm ds₂ → ds₁.count .x ≤ 6 → ds₁.count .y ≤ 6 →
      ds₁.count .z ≤ 6 → ds₁.count .t ≤ 4 →
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds₁ u q.1 q.2 =
        wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds₂ u q.1 q.2 :=
    fun _ _ hp h1 h2 h3 h4 ↦ wordDeriv3D_perm h₁ h₂ h₃ hT hu' hp h1 h2 h3 h4 q hq
  have h1 := ht q hq; have h2 := hxx q hq; have h3 := hyy q hq; have h4 := hzz q hq
  have h5 := hx q hq; have h6 := hy q hq; have h7 := hz q hq
  simp only [List.cons_append, List.nil_append] at h1 h2 h3 h4 h5 h6 h7
  dsimp only
  rw [h1,
    P [.t, .x, .x] [.x, .x, .t] (by decide) (by decide) (by decide) (by decide) (by decide),
    P [.t, .y, .y] [.y, .y, .t] (by decide) (by decide) (by decide) (by decide) (by decide),
    P [.t, .z, .z] [.z, .z, .t] (by decide) (by decide) (by decide) (by decide) (by decide),
    P [.t, .x] [.x, .t] (by decide) (by decide) (by decide) (by decide) (by decide),
    P [.t, .y] [.y, .t] (by decide) (by decide) (by decide) (by decide) (by decide),
    P [.t, .z] [.z, .t] (by decide) (by decide) (by decide) (by decide) (by decide),
    h2, h3, h4, h5, h6, h7,
    P [.x, .x, .y, .y] [.y, .y, .x, .x] (by decide) (by decide) (by decide) (by decide) (by decide),
    P [.x, .x, .z, .z] [.z, .z, .x, .x] (by decide) (by decide) (by decide) (by decide) (by decide),
    P [.y, .y, .z, .z] [.z, .z, .y, .y] (by decide) (by decide) (by decide) (by decide) (by decide),
    P [.x, .x, .y] [.y, .x, .x] (by decide) (by decide) (by decide) (by decide) (by decide),
    P [.x, .x, .z] [.z, .x, .x] (by decide) (by decide) (by decide) (by decide) (by decide),
    P [.y, .y, .x] [.x, .y, .y] (by decide) (by decide) (by decide) (by decide) (by decide),
    P [.y, .y, .z] [.z, .y, .y] (by decide) (by decide) (by decide) (by decide) (by decide),
    P [.z, .z, .x] [.x, .z, .z] (by decide) (by decide) (by decide) (by decide) (by decide),
    P [.z, .z, .y] [.y, .z, .z] (by decide) (by decide) (by decide) (by decide) (by decide),
    P [.x, .y] [.y, .x] (by decide) (by decide) (by decide) (by decide) (by decide),
    P [.x, .z] [.z, .x] (by decide) (by decide) (by decide) (by decide) (by decide),
    P [.y, .z] [.z, .y] (by decide) (by decide) (by decide) (by decide) (by decide)]
  ring

/-- Second temporal derivative identity $u_{tt}$ for 3D pure diffusion ($\lambda_1=\lambda_2=
\lambda_3=0$). -/
theorem wordDeriv3D_tt_pureDiff3D {L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ}
    {f u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) (hf : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 2 2 2 1 f)
    (hpde : SatisfiesLinearPDE3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ 0 0 0 f u) :
    ∀ q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T,
      let D := fun ds w ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds w q.1 q.2
      D [.t, .t] u =
        κ₁ ^ 2 * D [.x, .x, .x, .x] u + κ₂ ^ 2 * D [.y, .y, .y, .y] u +
        κ₃ ^ 2 * D [.z, .z, .z, .z] u +
        2 * κ₁ * κ₂ * D [.y, .y, .x, .x] u + 2 * κ₂ * κ₃ * D [.z, .z, .y, .y] u +
        2 * κ₁ * κ₃ * D [.z, .z, .x, .x] u +
        κ₁ * D [.x, .x] f + κ₂ * D [.y, .y] f + κ₃ * D [.z, .z] f + D [.t] f := by
  intro q hq
  have h := wordDeriv3D_tt_linearPDE3D h₁ h₂ h₃ hT hu hf hpde q hq
  dsimp only at h ⊢; linarith

/-! ### 3D Schemes, CFL Conditions, 19-Point Stencil, and A Priori Estimates -/

/-- Corrected source term $p_{ijl}^k$ for 3D pure diffusion (Section 6, line 627). -/
noncomputable def source3D (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ) (m₁ m₂ m₃ n : ℕ)
    (f : (ℝ × ℝ × ℝ) → ℝ → ℝ) (k : ℕ) (ijl : ℤ × ℤ × ℤ) : ℝ :=
  let p := gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl
  let t := gridTime T n k
  f p t + (tauStep T n / 2) * (κ₁ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x, .x] f p t +
    κ₂ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y] f p t +
    κ₃ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .z] f p t + pderivT3 T f p t)

/-- Corrected source term $p_{ijl}^k$ for 3D constant-coefficient convection-diffusion. -/
noncomputable def source3DConstConv (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ)
    (m₁ m₂ m₃ n : ℕ) (f : (ℝ × ℝ × ℝ) → ℝ → ℝ) (k : ℕ) (ijl : ℤ × ℤ × ℤ) : ℝ :=
  let p := gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl
  let t := gridTime T n k
  f p t + (tauStep T n / 2) * (κ₁ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x, .x] f p t +
    κ₂ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y] f p t +
    κ₃ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .z] f p t +
    lam₁ * pderivX3 L₁ R₁ f p t + lam₂ * pderivY3 L₂ R₂ f p t +
    lam₃ * pderivZ3 L₃ R₃ f p t + pderivT3 T f p t)

theorem source3D_def (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ) (m₁ m₂ m₃ n : ℕ)
    (f : (ℝ × ℝ × ℝ) → ℝ → ℝ) (k : ℕ) (ijl : ℤ × ℤ × ℤ) :
    source3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n f k ijl =
      let p := gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl
      let t := gridTime T n k
      f p t + (tauStep T n / 2) * (κ₁ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x, .x] f p t +
        κ₂ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y] f p t +
        κ₃ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .z] f p t + pderivT3 T f p t) := by rfl

theorem source3DConstConv_def (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ)
    (m₁ m₂ m₃ n : ℕ) (f : (ℝ × ℝ × ℝ) → ℝ → ℝ) (k : ℕ) (ijl : ℤ × ℤ × ℤ) :
    source3DConstConv L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ m₁ m₂ m₃ n f k ijl =
      let p := gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl
      let t := gridTime T n k
      f p t + (tauStep T n / 2) * (κ₁ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x, .x] f p t +
        κ₂ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y] f p t +
        κ₃ * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .z] f p t +
        lam₁ * pderivX3 L₁ R₁ f p t + lam₂ * pderivY3 L₂ R₂ f p t +
        lam₃ * pderivZ3 L₃ R₃ f p t + pderivT3 T f p t) := by rfl

theorem source3D_eq_constConv_zero (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ) (m₁ m₂ m₃ n : ℕ)
    (f : (ℝ × ℝ × ℝ) → ℝ → ℝ) (k : ℕ) (ijl : ℤ × ℤ × ℤ) :
    source3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n f k ijl =
      source3DConstConv L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ 0 0 0 m₁ m₂ m₃ n f k ijl := by
  simp [source3D, source3DConstConv]

/-- Spatial operator of the 3D corrected pure-diffusion scheme `\eqref{3D_diffu2}`. -/
noncomputable def correctedScheme3DOp (hx hy hz τ κ₁ κ₂ κ₃ : ℝ)
    (w : (ℤ × ℤ × ℤ) → ℝ) (ijl : ℤ × ℤ × ℤ) : ℝ :=
  κ₁ * δxSq3D hx w ijl + κ₂ * δySq3D hy w ijl + κ₃ * δzSq3D hz w ijl +
    τ * κ₁ * κ₂ * δxSq3D hx (fun q ↦ δySq3D hy w q) ijl +
    τ * κ₂ * κ₃ * δySq3D hy (fun q ↦ δzSq3D hz w q) ijl +
    τ * κ₁ * κ₃ * δxSq3D hx (fun q ↦ δzSq3D hz w q) ijl

/-- Spatial operator of the 3D constant-convection corrected scheme (Remark 6.3). -/
noncomputable def constConvCorrectedScheme3DOp (hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ)
    (w : (ℤ × ℤ × ℤ) → ℝ) (ijl : ℤ × ℤ × ℤ) : ℝ :=
  (κ₁ + (τ / 2) * lam₁ ^ 2) * δxSq3D hx w ijl +
  (κ₂ + (τ / 2) * lam₂ ^ 2) * δySq3D hy w ijl +
  (κ₃ + (τ / 2) * lam₃ ^ 2) * δzSq3D hz w ijl +
  lam₁ * ΔxCentered3D hx w ijl + lam₂ * ΔyCentered3D hy w ijl + lam₃ * ΔzCentered3D hz w ijl +
  τ * (κ₁ * κ₂ * δxSq3D hx (fun q ↦ δySq3D hy w q) ijl +
       κ₂ * κ₃ * δySq3D hy (fun q ↦ δzSq3D hz w q) ijl +
       κ₁ * κ₃ * δxSq3D hx (fun q ↦ δzSq3D hz w q) ijl +
       κ₁ * lam₂ * δxSq3D hx (fun q ↦ ΔyCentered3D hy w q) ijl +
       κ₁ * lam₃ * δxSq3D hx (fun q ↦ ΔzCentered3D hz w q) ijl +
       κ₂ * lam₁ * δySq3D hy (fun q ↦ ΔxCentered3D hx w q) ijl +
       κ₂ * lam₃ * δySq3D hy (fun q ↦ ΔzCentered3D hz w q) ijl +
       κ₃ * lam₁ * δzSq3D hz (fun q ↦ ΔxCentered3D hx w q) ijl +
       κ₃ * lam₂ * δzSq3D hz (fun q ↦ ΔyCentered3D hy w q) ijl +
       lam₁ * lam₂ * ΔxCentered3D hx (fun q ↦ ΔyCentered3D hy w q) ijl +
       lam₂ * lam₃ * ΔyCentered3D hy (fun q ↦ ΔzCentered3D hz w q) ijl +
       lam₁ * lam₃ * ΔxCentered3D hx (fun q ↦ ΔzCentered3D hz w q) ijl)

theorem correctedScheme3DOp_def (hx hy hz τ κ₁ κ₂ κ₃ : ℝ)
    (w : (ℤ × ℤ × ℤ) → ℝ) (ijl : ℤ × ℤ × ℤ) :
    correctedScheme3DOp hx hy hz τ κ₁ κ₂ κ₃ w ijl =
      κ₁ * δxSq3D hx w ijl + κ₂ * δySq3D hy w ijl + κ₃ * δzSq3D hz w ijl +
        τ * κ₁ * κ₂ * δxSq3D hx (fun q ↦ δySq3D hy w q) ijl +
        τ * κ₂ * κ₃ * δySq3D hy (fun q ↦ δzSq3D hz w q) ijl +
        τ * κ₁ * κ₃ * δxSq3D hx (fun q ↦ δzSq3D hz w q) ijl := by rfl

theorem constConvCorrectedScheme3DOp_def (hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ)
    (w : (ℤ × ℤ × ℤ) → ℝ) (ijl : ℤ × ℤ × ℤ) :
    constConvCorrectedScheme3DOp hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ w ijl =
      (κ₁ + (τ / 2) * lam₁ ^ 2) * δxSq3D hx w ijl +
      (κ₂ + (τ / 2) * lam₂ ^ 2) * δySq3D hy w ijl +
      (κ₃ + (τ / 2) * lam₃ ^ 2) * δzSq3D hz w ijl +
      lam₁ * ΔxCentered3D hx w ijl + lam₂ * ΔyCentered3D hy w ijl +
      lam₃ * ΔzCentered3D hz w ijl +
      τ * (κ₁ * κ₂ * δxSq3D hx (fun q ↦ δySq3D hy w q) ijl +
           κ₂ * κ₃ * δySq3D hy (fun q ↦ δzSq3D hz w q) ijl +
           κ₁ * κ₃ * δxSq3D hx (fun q ↦ δzSq3D hz w q) ijl +
           κ₁ * lam₂ * δxSq3D hx (fun q ↦ ΔyCentered3D hy w q) ijl +
           κ₁ * lam₃ * δxSq3D hx (fun q ↦ ΔzCentered3D hz w q) ijl +
           κ₂ * lam₁ * δySq3D hy (fun q ↦ ΔxCentered3D hx w q) ijl +
           κ₂ * lam₃ * δySq3D hy (fun q ↦ ΔzCentered3D hz w q) ijl +
           κ₃ * lam₁ * δzSq3D hz (fun q ↦ ΔxCentered3D hx w q) ijl +
           κ₃ * lam₂ * δzSq3D hz (fun q ↦ ΔyCentered3D hy w q) ijl +
           lam₁ * lam₂ * ΔxCentered3D hx (fun q ↦ ΔyCentered3D hy w q) ijl +
           lam₂ * lam₃ * ΔyCentered3D hy (fun q ↦ ΔzCentered3D hz w q) ijl +
           lam₁ * lam₃ * ΔxCentered3D hx (fun q ↦ ΔzCentered3D hz w q) ijl) := by rfl

theorem constConvCorrectedScheme3DOp_sub (hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ)
    (u v : (ℤ × ℤ × ℤ) → ℝ) (ijl : ℤ × ℤ × ℤ) :
    constConvCorrectedScheme3DOp hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ (fun q ↦ u q - v q) ijl =
      constConvCorrectedScheme3DOp hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ u ijl -
        constConvCorrectedScheme3DOp hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ v ijl := by
  rcases ijl with ⟨i, j, l⟩
  simp only [constConvCorrectedScheme3DOp, δxSq3D_apply, δySq3D_apply, δzSq3D_apply,
    ΔxCentered3D_apply, ΔyCentered3D_apply, ΔzCentered3D_apply]
  ring

theorem correctedScheme3DOp_eq_constConv_zero (hx hy hz τ κ₁ κ₂ κ₃ : ℝ)
    (w : (ℤ × ℤ × ℤ) → ℝ) (ijl : ℤ × ℤ × ℤ) :
    correctedScheme3DOp hx hy hz τ κ₁ κ₂ κ₃ w ijl =
      constConvCorrectedScheme3DOp hx hy hz τ κ₁ κ₂ κ₃ 0 0 0 w ijl := by
  simp only [correctedScheme3DOp, constConvCorrectedScheme3DOp]; ring

/-- Spatial operator of the classical 3D explicit Euler scheme `\eqref{scheme_3D_class}`. -/
noncomputable def classicalEuler3DOp (hx hy hz κ₁ κ₂ κ₃ : ℝ)
    (w : (ℤ × ℤ × ℤ) → ℝ) (ijl : ℤ × ℤ × ℤ) : ℝ :=
  κ₁ * δxSq3D hx w ijl + κ₂ * δySq3D hy w ijl + κ₃ * δzSq3D hz w ijl

theorem correctedScheme3DOp_sub (hx hy hz τ κ₁ κ₂ κ₃ : ℝ)
    (u v : (ℤ × ℤ × ℤ) → ℝ) (ijl : ℤ × ℤ × ℤ) :
    correctedScheme3DOp hx hy hz τ κ₁ κ₂ κ₃ (fun q ↦ u q - v q) ijl =
      correctedScheme3DOp hx hy hz τ κ₁ κ₂ κ₃ u ijl -
        correctedScheme3DOp hx hy hz τ κ₁ κ₂ κ₃ v ijl := by
  simp only [correctedScheme3DOp_eq_constConv_zero, constConvCorrectedScheme3DOp_sub]

theorem classicalEuler3DOp_def (hx hy hz κ₁ κ₂ κ₃ : ℝ) (w : (ℤ × ℤ × ℤ) → ℝ)
    (ijl : ℤ × ℤ × ℤ) :
    classicalEuler3DOp hx hy hz κ₁ κ₂ κ₃ w ijl =
      κ₁ * δxSq3D hx w ijl + κ₂ * δySq3D hy w ijl + κ₃ * δzSq3D hz w ijl := by rfl

/-- Solution predicate for the 3D corrected pure-diffusion scheme `\eqref{3D_diffu2}`. -/
def IsCorrectedScheme3DSol (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ) (m₁ m₂ m₃ n : ℕ)
    (φ : (ℝ × ℝ × ℝ) → ℝ) (α f : (ℝ × ℝ × ℝ) → ℝ → ℝ) (v : ℕ → (ℤ × ℤ × ℤ) → ℝ) : Prop :=
  (∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
    δtFwd (tauStep T n) v k ijl =
      correctedScheme3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (gridStep L₃ R₃ m₃)
        (tauStep T n) κ₁ κ₂ κ₃ (v k) ijl +
      source3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n f k ijl) ∧
  (∀ ijl ∈ barOmega3D m₁ m₂ m₃, v 0 ijl = φ (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl)) ∧
  (∀ k, 1 ≤ k → k ≤ n → ∀ ijl ∈ gamma3D m₁ m₂ m₃,
    v k ijl = α (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k))

/-- Solution predicate for the 3D constant-convection corrected scheme (Remark 6.3). -/
def IsConstConvCorrectedScheme3DSol (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ)
    (m₁ m₂ m₃ n : ℕ) (φ : (ℝ × ℝ × ℝ) → ℝ) (α f : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (v : ℕ → (ℤ × ℤ × ℤ) → ℝ) : Prop :=
  (∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
    δtFwd (tauStep T n) v k ijl =
      constConvCorrectedScheme3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (gridStep L₃ R₃ m₃)
        (tauStep T n) κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ (v k) ijl +
      source3DConstConv L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ m₁ m₂ m₃ n f k ijl) ∧
  (∀ ijl ∈ barOmega3D m₁ m₂ m₃, v 0 ijl = φ (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl)) ∧
  (∀ k, 1 ≤ k → k ≤ n → ∀ ijl ∈ gamma3D m₁ m₂ m₃,
    v k ijl = α (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k))

/-- Solution predicate for the classical 3D Euler scheme `\eqref{scheme_3D_class}`. -/
def IsClassicalEuler3DSol (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ) (m₁ m₂ m₃ n : ℕ)
    (φ : (ℝ × ℝ × ℝ) → ℝ) (α : (ℝ × ℝ × ℝ) → ℝ → ℝ) (p : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (v : ℕ → (ℤ × ℤ × ℤ) → ℝ) : Prop :=
  (∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
    δtFwd (tauStep T n) v k ijl =
      classicalEuler3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (gridStep L₃ R₃ m₃)
        κ₁ κ₂ κ₃ (v k) ijl + p k ijl) ∧
  (∀ ijl ∈ barOmega3D m₁ m₂ m₃, v 0 ijl = φ (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl)) ∧
  (∀ k, 1 ≤ k → k ≤ n → ∀ ijl ∈ gamma3D m₁ m₂ m₃,
    v k ijl = α (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k))

theorem isCorrectedScheme3DSol_def (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ) (m₁ m₂ m₃ n : ℕ)
    (φ : (ℝ × ℝ × ℝ) → ℝ) (α f : (ℝ × ℝ × ℝ) → ℝ → ℝ) (v : ℕ → (ℤ × ℤ × ℤ) → ℝ) :
    IsCorrectedScheme3DSol L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n φ α f v =
      ((∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
        δtFwd (tauStep T n) v k ijl =
          correctedScheme3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (gridStep L₃ R₃ m₃)
            (tauStep T n) κ₁ κ₂ κ₃ (v k) ijl +
          source3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n f k ijl) ∧
      (∀ ijl ∈ barOmega3D m₁ m₂ m₃, v 0 ijl = φ (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl)) ∧
      (∀ k, 1 ≤ k → k ≤ n → ∀ ijl ∈ gamma3D m₁ m₂ m₃,
        v k ijl = α (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k))) := by rfl

theorem isConstConvCorrectedScheme3DSol_def
    (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ)
    (m₁ m₂ m₃ n : ℕ) (φ : (ℝ × ℝ × ℝ) → ℝ) (α f : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (v : ℕ → (ℤ × ℤ × ℤ) → ℝ) :
    IsConstConvCorrectedScheme3DSol L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ m₁ m₂ m₃ n
        φ α f v =
      ((∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
        δtFwd (tauStep T n) v k ijl =
          constConvCorrectedScheme3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
            (gridStep L₃ R₃ m₃) (tauStep T n) κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ (v k) ijl +
          source3DConstConv L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ m₁ m₂ m₃ n f k ijl) ∧
      (∀ ijl ∈ barOmega3D m₁ m₂ m₃, v 0 ijl = φ (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl)) ∧
      (∀ k, 1 ≤ k → k ≤ n → ∀ ijl ∈ gamma3D m₁ m₂ m₃,
        v k ijl = α (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k))) := by rfl

theorem isClassicalEuler3DSol_def (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ) (m₁ m₂ m₃ n : ℕ)
    (φ : (ℝ × ℝ × ℝ) → ℝ) (α : (ℝ × ℝ × ℝ) → ℝ → ℝ) (p : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (v : ℕ → (ℤ × ℤ × ℤ) → ℝ) :
    IsClassicalEuler3DSol L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n φ α p v =
      ((∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
        δtFwd (tauStep T n) v k ijl =
          classicalEuler3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (gridStep L₃ R₃ m₃)
            κ₁ κ₂ κ₃ (v k) ijl + p k ijl) ∧
      (∀ ijl ∈ barOmega3D m₁ m₂ m₃, v 0 ijl = φ (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl)) ∧
      (∀ k, 1 ≤ k → k ≤ n → ∀ ijl ∈ gamma3D m₁ m₂ m₃,
        v k ijl = α (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k))) := by rfl

/-- 3D corrected pure-diffusion CFL condition `\eqref{3d_CFL}`: $\max\{r_x, r_y, r_z\} \le 1/4$. -/
def CFL3DPureDiff (rx ry rz : ℝ) : Prop := max rx (max ry rz) ≤ 1 / 4

theorem cfl3DPureDiff_def (rx ry rz : ℝ) :
    CFL3DPureDiff rx ry rz = (max rx (max ry rz) ≤ 1 / 4) := by rfl

@[simp]
theorem cfl3DPureDiff_iff {rx ry rz : ℝ} :
    CFL3DPureDiff rx ry rz ↔ rx ≤ 1 / 4 ∧ ry ≤ 1 / 4 ∧ rz ≤ 1 / 4 := by
  simp [cfl3DPureDiff_def, max_le_iff]

/-- Classical 3D Euler CFL condition (Remark 6.3): $r_x + r_y + r_z \le 1/2$. -/
def ClassicalCFL3D (rx ry rz : ℝ) : Prop := rx + ry + rz ≤ 1 / 2

theorem classicalCFL3D_def (rx ry rz : ℝ) :
    ClassicalCFL3D rx ry rz = (rx + ry + rz ≤ 1 / 2) := by rfl

/-- 3D constant-convection CFL condition (Remark 6.3, lines 686--689). -/
def CFL3DConstConv (hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ) : Prop :=
  let rx := stepRatio κ₁ τ hx; let ry := stepRatio κ₂ τ hy; let rz := stepRatio κ₃ τ hz
  let S := Real.sqrt ((1 - 2 * rx) * (1 - 2 * ry) * (1 - 2 * rz) / 3)
  CFL3DPureDiff rx ry rz ∧ |lam₁| * hx ≤ κ₁ * min 2 (S / rx) ∧
    |lam₂| * hy ≤ κ₂ * min 2 (S / ry) ∧ |lam₃| * hz ≤ κ₃ * min 2 (S / rz)

theorem cfl3DConstConv_def (hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ) :
    CFL3DConstConv hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ =
      (let rx := stepRatio κ₁ τ hx; let ry := stepRatio κ₂ τ hy; let rz := stepRatio κ₃ τ hz
       let S := Real.sqrt ((1 - 2 * rx) * (1 - 2 * ry) * (1 - 2 * rz) / 3)
       CFL3DPureDiff rx ry rz ∧ |lam₁| * hx ≤ κ₁ * min 2 (S / rx) ∧
         |lam₂| * hy ≤ κ₂ * min 2 (S / ry) ∧ |lam₃| * hz ≤ κ₃ * min 2 (S / rz)) := by rfl

theorem cfl3DConstConv_cfl3DPureDiff {hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ}
    (h : CFL3DConstConv hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃) :
    CFL3DPureDiff (stepRatio κ₁ τ hx) (stepRatio κ₂ τ hy) (stepRatio κ₃ τ hz) := h.1

theorem cfl3DConstConv_of_pureDiff {hx hy hz τ κ₁ κ₂ κ₃ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hhx : 0 < hx) (hhy : 0 < hy) (hhz : 0 < hz) (hτ : 0 < τ)
    (hcfl : CFL3DPureDiff (stepRatio κ₁ τ hx) (stepRatio κ₂ τ hy) (stepRatio κ₃ τ hz)) :
    CFL3DConstConv hx hy hz τ κ₁ κ₂ κ₃ 0 0 0 := by
  have hrx := stepRatio_pos hκ₁ hτ hhx; have hry := stepRatio_pos hκ₂ hτ hhy
  have hrz := stepRatio_pos hκ₃ hτ hhz
  refine ⟨hcfl, ?_, ?_, ?_⟩
  all_goals
    simp only [abs_zero, zero_mul]
    exact mul_nonneg (by positivity)
      (le_min (by norm_num) (div_nonneg (Real.sqrt_nonneg _) (by positivity)))

private lemma abs_list_weighted_sum_le {B : ℝ} (xs : List (ℝ × ℝ))
    (hw : ∀ p ∈ xs, 0 ≤ p.1) (hval : ∀ p ∈ xs, |p.2| ≤ B) :
    |(xs.map fun p ↦ p.1 * p.2).sum| ≤ (xs.map Prod.fst).sum * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha1 := hw a (by simp)
    have h1 : |a.1 * a.2| ≤ a.1 * B := by
      rw [abs_mul, abs_of_nonneg ha1]; exact mul_le_mul_of_nonneg_left (hval a (by simp)) ha1
    have h2 := ih (fun p hp ↦ hw p (by simp [hp])) (fun p hp ↦ hval p (by simp [hp]))
    linarith [abs_add_le (a.1 * a.2) (xs.map fun p ↦ p.1 * p.2).sum]

private lemma constConv_weights19 {hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hhx : 0 < hx) (hhy : 0 < hy) (hhz : 0 < hz) (hτ : 0 < τ)
    (hcfl : CFL3DConstConv hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃)
    (w : (ℤ × ℤ × ℤ) → ℝ) (i j l : ℤ) :
    let rx := stepRatio κ₁ τ hx; let ry := stepRatio κ₂ τ hy; let rz := stepRatio κ₃ τ hz
    let ax := lam₁ * hx / (2 * κ₁); let ay := lam₂ * hy / (2 * κ₂); let az := lam₃ * hz / (2 * κ₃)
    let W₀ := (1 - 2 * rx) * (1 - 2 * ry) * (1 - 2 * rz) + 8 * rx * ry * rz -
      (lam₁ * τ / hx) ^ 2 - (lam₂ * τ / hy) ^ 2 - (lam₃ * τ / hz) ^ 2
    let Wxp := rx * (1 + ax) * (1 - 2 * ry - 2 * rz) + (lam₁ * τ / hx) ^ 2 / 2
    let Wxm := rx * (1 - ax) * (1 - 2 * ry - 2 * rz) + (lam₁ * τ / hx) ^ 2 / 2
    let Wyp := ry * (1 + ay) * (1 - 2 * rx - 2 * rz) + (lam₂ * τ / hy) ^ 2 / 2
    let Wym := ry * (1 - ay) * (1 - 2 * rx - 2 * rz) + (lam₂ * τ / hy) ^ 2 / 2
    let Wzp := rz * (1 + az) * (1 - 2 * rx - 2 * ry) + (lam₃ * τ / hz) ^ 2 / 2
    let Wzm := rz * (1 - az) * (1 - 2 * rx - 2 * ry) + (lam₃ * τ / hz) ^ 2 / 2
    let terms : List (ℝ × (ℤ × ℤ × ℤ)) :=
      [(W₀, (0, 0, 0)), (Wxp, (1, 0, 0)), (Wxm, (-1, 0, 0)), (Wyp, (0, 1, 0)),
       (Wym, (0, -1, 0)), (Wzp, (0, 0, 1)), (Wzm, (0, 0, -1)),
       (rx * ry * (1 + ax) * (1 + ay), (1, 1, 0)), (rx * ry * (1 + ax) * (1 - ay), (1, -1, 0)),
       (rx * ry * (1 - ax) * (1 + ay), (-1, 1, 0)), (rx * ry * (1 - ax) * (1 - ay), (-1, -1, 0)),
       (ry * rz * (1 + ay) * (1 + az), (0, 1, 1)), (ry * rz * (1 + ay) * (1 - az), (0, 1, -1)),
       (ry * rz * (1 - ay) * (1 + az), (0, -1, 1)), (ry * rz * (1 - ay) * (1 - az), (0, -1, -1)),
       (rx * rz * (1 + ax) * (1 + az), (1, 0, 1)), (rx * rz * (1 + ax) * (1 - az), (1, 0, -1)),
       (rx * rz * (1 - ax) * (1 + az), (-1, 0, 1)), (rx * rz * (1 - ax) * (1 - az), (-1, 0, -1))]
    w (i, j, l) + τ * constConvCorrectedScheme3DOp hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ w (i, j, l) =
        (terms.map fun p ↦ p.1 * w (i + p.2.1, j + p.2.2.1, l + p.2.2.2)).sum ∧
      (terms.map Prod.fst).sum = 1 ∧
      (∀ p ∈ terms, 0 ≤ p.1 ∧ |p.2.1| ≤ 1 ∧ |p.2.2.1| ≤ 1 ∧ |p.2.2.2| ≤ 1) := by
  have hrx := stepRatio_pos hκ₁ hτ hhx; have hry := stepRatio_pos hκ₂ hτ hhy
  have hrz := stepRatio_pos hκ₃ hτ hhz
  rcases hcfl with ⟨hcfl0, hl1, hl2, hl3⟩
  rcases cfl3DPureDiff_iff.mp hcfl0 with ⟨hrx_le, hry_le, hrz_le⟩
  have hP_nn : 0 ≤ (1 - 2 * stepRatio κ₁ τ hx) * (1 - 2 * stepRatio κ₂ τ hy) *
      (1 - 2 * stepRatio κ₃ τ hz) / 3 :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by norm_num)
  have ha : ∀ {lam h κ S : ℝ}, 0 < h → 0 < κ → |lam| * h ≤ κ * min 2 S →
      0 ≤ 1 + lam * h / (2 * κ) ∧ 0 ≤ 1 - lam * h / (2 * κ) := by
    intro lam h κ S hh hκ hle
    have hab : |lam * h / (2 * κ)| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos (by linarith : 0 < 2 * κ),
        div_le_one (by linarith : 0 < 2 * κ)]
      linarith [le_trans hle (mul_le_mul_of_nonneg_left (min_le_left _ _) hκ.le)]
    rcases abs_le.mp hab with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hsq : ∀ {lam h κ r S : ℝ}, 0 < h → 0 < κ → 0 < r → 0 ≤ S → r = κ * τ / h ^ 2 →
      |lam| * h ≤ κ * min 2 (Real.sqrt S / r) → (lam * τ / h) ^ 2 ≤ S := by
    intro lam h κ r S hh hκ hr hS hreq hle
    have hle' := le_trans hle (mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le)
    have h1 : |lam * τ / h| ≤ Real.sqrt S := by
      have heq : |lam * τ / h| = |lam| * h * (r / κ) := by
        rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos hτ, hreq]; field_simp
      rw [heq]; calc _ ≤ (κ * (Real.sqrt S / r)) * (r / κ) :=
            mul_le_mul_of_nonneg_right hle' (by positivity)
        _ = Real.sqrt S := by field_simp
    calc (lam * τ / h) ^ 2 = |lam * τ / h| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt S) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (lam * τ / h)]) h1
      _ = S := Real.sq_sqrt hS
  obtain ⟨haxp, haxm⟩ := ha hhx hκ₁ hl1; obtain ⟨hayp, haym⟩ := ha hhy hκ₂ hl2
  obtain ⟨hazp, hazm⟩ := ha hhz hκ₃ hl3
  have hs1 := hsq hhx hκ₁ hrx hP_nn (stepRatio_def _ _ _) hl1
  have hs2 := hsq hhy hκ₂ hry hP_nn (stepRatio_def _ _ _) hl2
  have hs3 := hsq hhz hκ₃ hrz hP_nn (stepRatio_def _ _ _) hl3
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      show ∀ a : ℤ, a + (-1 : ℤ) = a - 1 from fun _ ↦ by ring,
      constConvCorrectedScheme3DOp, δxSq3D_apply, δySq3D_apply, δzSq3D_apply,
      ΔxCentered3D_apply, ΔyCentered3D_apply, ΔzCentered3D_apply, stepRatio_def]
    field_simp; ring
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
    · have : 0 ≤ 8 * stepRatio κ₁ τ hx * stepRatio κ₂ τ hy * stepRatio κ₃ τ hz := by positivity
      linarith
    all_goals first
      | exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) (by assumption)) (by linarith))
          (by positivity)
      | exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by assumption))
          (by assumption)

/-- Discrete $L^\infty$ a priori stability estimate for the 3D constant-convection corrected scheme
under `CFL3DConstConv` (Remark 6.3). -/
theorem apriori_estimate_3D_constConv {hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ}
    {m₁ m₂ m₃ n : ℕ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hhx : 0 < hx) (hhy : 0 < hy) (hhz : 0 < hz) (hτ : 0 < τ)
    (hcfl : CFL3DConstConv hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃)
    {φ : (ℤ × ℤ × ℤ) → ℝ} {p v : ℕ → (ℤ × ℤ × ℤ) → ℝ}
    (hint : ∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
      δtFwd τ v k ijl =
        constConvCorrectedScheme3DOp hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ (v k) ijl + p k ijl)
    (hinit : ∀ ijl ∈ barOmega3D m₁ m₂ m₃, v 0 ijl = φ ijl)
    (hbd : ∀ k, 1 ≤ k → k ≤ n → ∀ ijl ∈ gamma3D m₁ m₂ m₃, v k ijl = 0) :
    ∀ k ≤ n, gridSupNorm3D m₁ m₂ m₃ (v k) ≤
      gridSupNorm3D m₁ m₂ m₃ φ + τ * ∑ l ∈ Finset.range k, gridSupNorm3D m₁ m₂ m₃ (p l) := by
  intro k hk
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, gridSupNorm3D_le_iff]
    exact fun ijl hijl ↦ by rw [hinit ijl hijl]; exact abs_le_gridSupNorm3D φ hijl
  | succ k ih =>
    have hstep : gridSupNorm3D m₁ m₂ m₃ (v (k + 1)) ≤
        gridSupNorm3D m₁ m₂ m₃ (v k) + τ * gridSupNorm3D m₁ m₂ m₃ (p k) := by
      rw [gridSupNorm3D_le_iff]; intro ijl hijl
      by_cases hom : ijl ∈ omega3D m₁ m₂ m₃
      · rcases ijl with ⟨i, j, l⟩
        have heq := hint k (by omega) (i, j, l) hom; rw [δtFwd_apply, div_eq_iff hτ.ne'] at heq
        have hv1 : v (k + 1) (i, j, l) =
            (v k (i, j, l) + τ * constConvCorrectedScheme3DOp hx hy hz τ κ₁ κ₂ κ₃
              lam₁ lam₂ lam₃ (v k) (i, j, l)) + τ * p k (i, j, l) := by linarith
        obtain ⟨hcomb, hsum1, hnn⟩ :=
          constConv_weights19 hκ₁ hκ₂ hκ₃ hhx hhy hhz hτ hcfl (v k) i j l
        rw [hv1, hcomb]
        have hwbound := abs_list_weighted_sum_le
          (List.map (fun q : ℝ × (ℤ × ℤ × ℤ) ↦
            (q.1, v k (i + q.2.1, j + q.2.2.1, l + q.2.2.2))) _)
          (fun q hq ↦ by rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩; exact (hnn r hr).1)
          (fun q hq ↦ by
            rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩; have hr' := (hnn r hr).2
            exact abs_le_gridSupNorm3D (v k)
              (shift_mem_barOmega3D_of_mem_omega3D hom hr'.1 hr'.2.1 hr'.2.2))
        simp only [List.map_map, Function.comp_def] at hwbound; rw [hsum1, one_mul] at hwbound
        have hp_le : |τ * p k (i, j, l)| ≤ τ * gridSupNorm3D m₁ m₂ m₃ (p k) := by
          rw [abs_mul, abs_of_pos hτ]
          exact mul_le_mul_of_nonneg_left (abs_le_gridSupNorm3D (p k) hijl) hτ.le
        exact (abs_add_le _ _).trans (add_le_add hwbound hp_le)
      · rw [hbd (k + 1) (Nat.succ_pos k) hk ijl (mem_gamma3D_iff.mpr ⟨hijl, hom⟩), abs_zero]
        exact add_nonneg (gridSupNorm3D_nonneg m₁ m₂ m₃ (v k))
          (mul_nonneg hτ.le (gridSupNorm3D_nonneg m₁ m₂ m₃ (p k)))
    rw [Finset.sum_range_succ, mul_add]; linarith [ih (by omega)]

/-- Discrete $L^\infty$ a priori stability estimate for the 3D pure-diffusion corrected scheme
`\eqref{3D_diffu2}` under `\eqref{3d_CFL}` ($\max\{r_x, r_y, r_z\} \le 1/4$). -/
theorem apriori_estimate_3D {hx hy hz τ κ₁ κ₂ κ₃ : ℝ} {m₁ m₂ m₃ n : ℕ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hhx : 0 < hx) (hhy : 0 < hy) (hhz : 0 < hz) (hτ : 0 < τ)
    (hcfl : CFL3DPureDiff (stepRatio κ₁ τ hx) (stepRatio κ₂ τ hy) (stepRatio κ₃ τ hz))
    {φ : (ℤ × ℤ × ℤ) → ℝ} {p v : ℕ → (ℤ × ℤ × ℤ) → ℝ}
    (hint : ∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
      δtFwd τ v k ijl = correctedScheme3DOp hx hy hz τ κ₁ κ₂ κ₃ (v k) ijl + p k ijl)
    (hinit : ∀ ijl ∈ barOmega3D m₁ m₂ m₃, v 0 ijl = φ ijl)
    (hbd : ∀ k, 1 ≤ k → k ≤ n → ∀ ijl ∈ gamma3D m₁ m₂ m₃, v k ijl = 0) :
    ∀ k ≤ n, gridSupNorm3D m₁ m₂ m₃ (v k) ≤
      gridSupNorm3D m₁ m₂ m₃ φ + τ * ∑ l ∈ Finset.range k, gridSupNorm3D m₁ m₂ m₃ (p l) :=
  apriori_estimate_3D_constConv hκ₁ hκ₂ hκ₃ hhx hhy hhz hτ
    (cfl3DConstConv_of_pureDiff hκ₁ hκ₂ hκ₃ hhx hhy hhz hτ hcfl)
    (fun k hk ijl hijl ↦ by rw [← correctedScheme3DOp_eq_constConv_zero]; exact hint k hk ijl hijl)
    hinit hbd

end Papers.arxiv_2205_05864
