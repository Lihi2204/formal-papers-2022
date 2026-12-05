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

/-!
# Section 2: Linear 2D Convection-Diffusion PDEs, `u_tt` Identity, and Schemes

Formalizes Section 2 (lines 157--219 and 241--307) and `\eqref{eqn2}` (lines 312--320) of
`arXiv:2205.05864v1` under standard Lean axioms: continuous 2D linear PDE/IBVP predicates and
closed-cylinder density extension; the second temporal derivative identity `\eqref{2Deqn2}` and
Note 1 (`erratum1_counterexample`, line 185); and the corrected and classical explicit schemes
`\eqref{2Deqn1}`, `\eqref{2Deqn5}`--`\eqref{2Deqn8}` and exact reductions. Local truncation error
bounds (`\eqref{2Deqn4}`, `\eqref{Local_err}`, Note 2) live in `LinearTrunc2D`.

## Source correspondence

* `Optimal_convergence_rate_high_dimension.tex`, Section 1 (lines 119--128), Section 2
  (lines 157--219, 241--307), and Section 3 (lines 312--320), `arXiv:2205.05864v1`.

## Formalization notes

See `Papers/arxiv_2205_05864/README.md` (`## Formalization Notes`, Note 1, line 185).
-/

public section

namespace Papers.arxiv_2205_05864

open Set Filter
open scoped Topology ContDiff

/-! ### Continuous Linear 2D Convection-Diffusion Problems and Density Extension -/

/-- The 2D linear convection-diffusion PDE `\eqref{eqn1a}` on $\Omega \times (0, T]$. -/
def SatisfiesLinearPDE2D (L₁ R₁ L₂ R₂ T a b : ℝ) (c d : (ℝ × ℝ) → ℝ)
    (f u : (ℝ × ℝ) → ℝ → ℝ) : Prop :=
  ∀ xy ∈ rectDomain2D L₁ R₁ L₂ R₂, ∀ t ∈ Ioc 0 T,
    wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u xy t =
      a * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u xy t +
      b * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u xy t +
      c xy * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u xy t +
      d xy * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u xy t + f xy t

theorem satisfiesLinearPDE2D_def (L₁ R₁ L₂ R₂ T a b : ℝ) (c d : (ℝ × ℝ) → ℝ)
    (f u : (ℝ × ℝ) → ℝ → ℝ) :
    SatisfiesLinearPDE2D L₁ R₁ L₂ R₂ T a b c d f u =
      ∀ xy ∈ rectDomain2D L₁ R₁ L₂ R₂, ∀ t ∈ Ioc 0 T,
        wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u xy t =
          a * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u xy t +
          b * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u xy t +
          c xy * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u xy t +
          d xy * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u xy t + f xy t := by rfl

/-- Full 2D linear convection-diffusion IBVP `\eqref{eqn1}`. -/
def SatisfiesLinearIBVP2D (L₁ R₁ L₂ R₂ T a b : ℝ) (c d : (ℝ × ℝ) → ℝ)
    (f : (ℝ × ℝ) → ℝ → ℝ) (φ : (ℝ × ℝ) → ℝ) (α u : (ℝ × ℝ) → ℝ → ℝ) : Prop :=
  SatisfiesLinearPDE2D L₁ R₁ L₂ R₂ T a b c d f u ∧
    (∀ xy ∈ Icc L₁ R₁ ×ˢ Icc L₂ R₂, u xy 0 = φ xy) ∧
    (∀ xy ∈ frontier (rectDomain2D L₁ R₁ L₂ R₂), ∀ t ∈ Ioc 0 T, u xy t = α xy t)

theorem satisfiesLinearIBVP2D_def (L₁ R₁ L₂ R₂ T a b : ℝ) (c d : (ℝ × ℝ) → ℝ)
    (f : (ℝ × ℝ) → ℝ → ℝ) (φ : (ℝ × ℝ) → ℝ) (α u : (ℝ × ℝ) → ℝ → ℝ) :
    SatisfiesLinearIBVP2D L₁ R₁ L₂ R₂ T a b c d f φ α u =
      (SatisfiesLinearPDE2D L₁ R₁ L₂ R₂ T a b c d f u ∧
        (∀ xy ∈ Icc L₁ R₁ ×ˢ Icc L₂ R₂, u xy 0 = φ xy) ∧
        (∀ xy ∈ frontier (rectDomain2D L₁ R₁ L₂ R₂), ∀ t ∈ Ioc 0 T, u xy t = α xy t)) := by rfl

/-- Constant-convection 2D linear PDE `\eqref{eqn2a}`. -/
def SatisfiesConstLinearPDE2D (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ) (f u : (ℝ × ℝ) → ℝ → ℝ) : Prop :=
  SatisfiesLinearPDE2D L₁ R₁ L₂ R₂ T a b (fun _ ↦ c₀) (fun _ ↦ d₀) f u

theorem satisfiesConstLinearPDE2D_def (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ) (f u : (ℝ × ℝ) → ℝ → ℝ) :
    SatisfiesConstLinearPDE2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f u =
      SatisfiesLinearPDE2D L₁ R₁ L₂ R₂ T a b (fun _ ↦ c₀) (fun _ ↦ d₀) f u := by rfl

@[simp]
theorem satisfiesConstLinearPDE2D_iff {L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ} {f u : (ℝ × ℝ) → ℝ → ℝ} :
    SatisfiesConstLinearPDE2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f u ↔
      SatisfiesLinearPDE2D L₁ R₁ L₂ R₂ T a b (fun _ ↦ c₀) (fun _ ↦ d₀) f u := by rfl

/-- Constant-convection 2D linear IBVP `\eqref{eqn2}`. -/
def SatisfiesConstLinearIBVP2D (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ)
    (f : (ℝ × ℝ) → ℝ → ℝ) (φ : (ℝ × ℝ) → ℝ) (α u : (ℝ × ℝ) → ℝ → ℝ) : Prop :=
  SatisfiesLinearIBVP2D L₁ R₁ L₂ R₂ T a b (fun _ ↦ c₀) (fun _ ↦ d₀) f φ α u

theorem satisfiesConstLinearIBVP2D_def (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ)
    (f : (ℝ × ℝ) → ℝ → ℝ) (φ : (ℝ × ℝ) → ℝ) (α u : (ℝ × ℝ) → ℝ → ℝ) :
    SatisfiesConstLinearIBVP2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f φ α u =
      SatisfiesLinearIBVP2D L₁ R₁ L₂ R₂ T a b (fun _ ↦ c₀) (fun _ ↦ d₀) f φ α u := by rfl

@[simp]
theorem satisfiesConstLinearIBVP2D_iff {L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ}
    {f : (ℝ × ℝ) → ℝ → ℝ} {φ : (ℝ × ℝ) → ℝ} {α u : (ℝ × ℝ) → ℝ → ℝ} :
    SatisfiesConstLinearIBVP2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f φ α u ↔
      SatisfiesLinearIBVP2D L₁ R₁ L₂ R₂ T a b (fun _ ↦ c₀) (fun _ ↦ d₀) f φ α u := by rfl

/-- Continuous extension of `\eqref{eqn1a}` to $\bar{\Omega} \times [0, T]$ by density. -/
theorem satisfiesLinearPDE2D_on_closedCylinder2D {L₁ R₁ L₂ R₂ T a b : ℝ}
    {c d : (ℝ × ℝ) → ℝ} {f u : (ℝ × ℝ) → ℝ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T) (hu : MemSmooth2D L₁ R₁ L₂ R₂ T 2 2 1 u)
    (hc : ContinuousOn c (Icc L₁ R₁ ×ˢ Icc L₂ R₂))
    (hd : ContinuousOn d (Icc L₁ R₁ ×ˢ Icc L₂ R₂))
    (hf : ContinuousOn (Function.uncurry f) (closedCylinder2D L₁ R₁ L₂ R₂ T))
    (hpde : SatisfiesLinearPDE2D L₁ R₁ L₂ R₂ T a b c d f u) :
    ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u q.1 q.2 =
        a * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u q.1 q.2 +
        b * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u q.1 q.2 +
        c q.1 * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2 +
        d q.1 * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2 + f q.1 q.2 := by
  let S := rectDomain2D L₁ R₁ L₂ R₂ ×ˢ Ioc 0 T; let K := closedCylinder2D L₁ R₁ L₂ R₂ T
  have hcl : closure S = K := by
    rw [show S = rectDomain2D L₁ R₁ L₂ R₂ ×ˢ Ioc 0 T from rfl, closure_prod_eq,
      closure_rectDomain2D h₁ h₂, closure_Ioc hT.ne, ← closedCylinder2D_def]
  have hsub : S ⊆ K := fun ⟨⟨_, _⟩, _⟩ hp ↦ by
    rw [mem_prod, mem_rectDomain2D_iff] at hp
    exact mem_closedCylinder2D_iff.mpr
      ⟨⟨⟨hp.1.1.1.le, hp.1.1.2.le⟩, ⟨hp.1.2.1.le, hp.1.2.2.le⟩⟩, ⟨hp.2.1.le, hp.2.2⟩⟩
  rw [memSmooth2D_def] at hu
  have hc' : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ c q.1) K :=
    hc.comp continuous_fst.continuousOn fun q hq ↦ (mem_closedCylinder2D_iff.mp hq).1
  have hd' : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ d q.1) K :=
    hd.comp continuous_fst.continuousOn fun q hq ↦ (mem_closedCylinder2D_iff.mp hq).1
  have hR : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦
      a * wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u q.1 q.2 +
      b * wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u q.1 q.2 +
      c q.1 * wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u q.1 q.2 +
      d q.1 * wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u q.1 q.2 + f q.1 q.2) K :=
    ((((continuousOn_const.mul (hu [.x, .x] (by decide) (by decide) (by decide)).1).add
      (continuousOn_const.mul (hu [.y, .y] (by decide) (by decide) (by decide)).1)).add
      (hc'.mul (hu [.x] (by decide) (by decide) (by decide)).1)).add
      (hd'.mul (hu [.y] (by decide) (by decide) (by decide)).1)).add hf
  intro q hq
  have hne : (𝓝[S] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl.symm ▸ hq)
  exact tendsto_nhds_unique
    (((hu [.t] (by decide) (by decide) (by decide)).1 q hq).mono hsub).tendsto
    (((hR q hq).mono hsub).tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun p hp ↦ (hpde p.1 hp.1 p.2 hp.2).symm))

/-! ### Regularity and Derivative Extraction Helpers -/

/-- Monotonicity of `MemSmooth2D` in spatial and temporal differentiation orders. -/
theorem memSmooth2D_mono {L₁ R₁ L₂ R₂ T : ℝ} {px py pt px' py' pt' : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u)
    (hx : px' ≤ px) (hy : py' ≤ py) (ht : pt' ≤ pt) : MemSmooth2D L₁ R₁ L₂ R₂ T px' py' pt' u := by
  rw [memSmooth2D_def] at hu ⊢; intro ds _ _ _
  have h := hu ds (by omega) (by omega) (by omega)
  exact ⟨h.1, fun _ ↦ h.2.1 (by omega), fun _ ↦ h.2.2.1 (by omega), fun _ ↦ h.2.2.2 (by omega)⟩

/-- Continuity of an uncurried function on the closed space-time cylinder from `MemSmooth2D`. -/
theorem memSmooth2D_cont_nil {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ} {u : (ℝ × ℝ) → ℝ → ℝ}
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u) :
    ContinuousOn (Function.uncurry u) (closedCylinder2D L₁ R₁ L₂ R₂ T) := by
  rw [memSmooth2D_def] at hu
  simpa only [wordDeriv2D_nil] using (hu [] (by simp) (by simp) (by simp)).1

private lemma memSmooth2D_dX {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ} {u : (ℝ × ℝ) → ℝ → ℝ}
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u) (ds : List Coord2D)
    (hx : ds.count .x < px) (hy : ds.count .y ≤ py) (ht : ds.count .t ≤ pt)
    {x y t : ℝ} (hxm : x ∈ Icc L₁ R₁) (hym : y ∈ Icc L₂ R₂) (htm : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (s, y) t)
      (wordDeriv2D L₁ R₁ L₂ R₂ T (.x :: ds) u (x, y) t) (Icc L₁ R₁) x := by
  rw [memSmooth2D_def] at hu
  simpa only [wordDeriv2D_cons_x, pderivX_apply] using
    ((hu ds (by omega) hy ht).2.1 hx y hym t htm x hxm).hasDerivWithinAt

private lemma memSmooth2D_dY {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ} {u : (ℝ × ℝ) → ℝ → ℝ}
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u) (ds : List Coord2D)
    (hx : ds.count .x ≤ px) (hy : ds.count .y < py) (ht : ds.count .t ≤ pt)
    {x y t : ℝ} (hxm : x ∈ Icc L₁ R₁) (hym : y ∈ Icc L₂ R₂) (htm : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, s) t)
      (wordDeriv2D L₁ R₁ L₂ R₂ T (.y :: ds) u (x, y) t) (Icc L₂ R₂) y := by
  rw [memSmooth2D_def] at hu
  simpa only [wordDeriv2D_cons_y, pderivY_apply] using
    ((hu ds hx (by omega) ht).2.2.1 hy x hxm t htm y hym).hasDerivWithinAt

private lemma memSmooth2D_dT {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ} {u : (ℝ × ℝ) → ℝ → ℝ}
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u) (ds : List Coord2D)
    (hx : ds.count .x ≤ px) (hy : ds.count .y ≤ py) (ht : ds.count .t < pt)
    {x y t : ℝ} (hxm : x ∈ Icc L₁ R₁) (hym : y ∈ Icc L₂ R₂) (htm : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) s)
      (wordDeriv2D L₁ R₁ L₂ R₂ T (.t :: ds) u (x, y) t) (Icc 0 T) t := by
  rw [memSmooth2D_def] at hu
  simpa only [wordDeriv2D_cons_t, pderivT_apply] using
    ((hu ds hx hy (by omega)).2.2.2 ht x hxm y hym t htm).hasDerivWithinAt

/-- Continuity of a spatially smooth coefficient on $\bar{\Omega}$. -/
theorem memSpatial_cont {L₁ R₁ L₂ R₂ : ℝ} {px py : ℕ} {c : (ℝ × ℝ) → ℝ}
    (hc : MemSpatialSmooth2D L₁ R₁ L₂ R₂ px py c) : ContinuousOn c (Icc L₁ R₁ ×ˢ Icc L₂ R₂) := by
  rw [memSpatialSmooth2D_def] at hc
  exact (memSmooth2D_cont_nil hc).comp
    (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).continuousOn
    fun _ hxy ↦ mem_closedCylinder2D_iff.mpr ⟨hxy, by norm_num⟩

private lemma memSpatial_dX {L₁ R₁ L₂ R₂ : ℝ} {px py : ℕ} {c : (ℝ × ℝ) → ℝ}
    (hc : MemSpatialSmooth2D L₁ R₁ L₂ R₂ px py c) (hpx : 0 < px)
    {x y : ℝ} (hx : x ∈ Icc L₁ R₁) (hy : y ∈ Icc L₂ R₂) :
    HasDerivWithinAt (fun s ↦ c (s, y)) (sderivX L₁ R₁ c (x, y)) (Icc L₁ R₁) x := by
  rw [memSpatialSmooth2D_def] at hc
  simpa only [wordDeriv2D_cons_x, wordDeriv2D_nil, pderivX_apply, sderivX_apply] using
    memSmooth2D_dX hc [] (by simpa) (by simp) (by simp) hx hy (t := 0) (by norm_num)

private lemma memSpatial_dY {L₁ R₁ L₂ R₂ : ℝ} {px py : ℕ} {c : (ℝ × ℝ) → ℝ}
    (hc : MemSpatialSmooth2D L₁ R₁ L₂ R₂ px py c) (hpy : 0 < py)
    {x y : ℝ} (hx : x ∈ Icc L₁ R₁) (hy : y ∈ Icc L₂ R₂) :
    HasDerivWithinAt (fun s ↦ c (x, s)) (sderivY L₂ R₂ c (x, y)) (Icc L₂ R₂) y := by
  rw [memSpatialSmooth2D_def] at hc
  simpa only [wordDeriv2D_cons_y, wordDeriv2D_nil, pderivY_apply, sderivY_apply] using
    memSmooth2D_dY hc [] (by simp) (by simpa) (by simp) hx hy (t := 0) (by norm_num)

private lemma memSpatial_dXX {L₁ R₁ L₂ R₂ : ℝ} {px py : ℕ} {c : (ℝ × ℝ) → ℝ}
    (hc : MemSpatialSmooth2D L₁ R₁ L₂ R₂ px py c) (hpx : 1 < px)
    {x y : ℝ} (hx : x ∈ Icc L₁ R₁) (hy : y ∈ Icc L₂ R₂) :
    HasDerivWithinAt (fun s ↦ sderivX L₁ R₁ c (s, y))
      (sderivX L₁ R₁ (sderivX L₁ R₁ c) (x, y)) (Icc L₁ R₁) x := by
  rw [memSpatialSmooth2D_def] at hc
  simpa only [wordDeriv2D_cons_x, wordDeriv2D_nil, pderivX_apply, sderivX_apply] using
    memSmooth2D_dX hc [.x] (by simpa) (by simp) (by simp) hx hy (t := 0) (by norm_num)

private lemma memSpatial_dYY {L₁ R₁ L₂ R₂ : ℝ} {px py : ℕ} {c : (ℝ × ℝ) → ℝ}
    (hc : MemSpatialSmooth2D L₁ R₁ L₂ R₂ px py c) (hpy : 1 < py)
    {x y : ℝ} (hx : x ∈ Icc L₁ R₁) (hy : y ∈ Icc L₂ R₂) :
    HasDerivWithinAt (fun s ↦ sderivY L₂ R₂ c (x, s))
      (sderivY L₂ R₂ (sderivY L₂ R₂ c) (x, y)) (Icc L₂ R₂) y := by
  rw [memSpatialSmooth2D_def] at hc
  simpa only [wordDeriv2D_cons_y, wordDeriv2D_nil, pderivY_apply, sderivY_apply] using
    memSmooth2D_dY hc [.y] (by simp) (by simpa) (by simp) hx hy (t := 0) (by norm_num)

private lemma sderiv_const_zero {L₁ R₁ L₂ R₂ : ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (c₀ : ℝ)
    {xy : ℝ × ℝ} (hx : xy.1 ∈ Icc L₁ R₁) (hy : xy.2 ∈ Icc L₂ R₂) :
    sderivX L₁ R₁ (fun _ ↦ c₀) xy = 0 ∧ sderivY L₂ R₂ (fun _ ↦ c₀) xy = 0 ∧
    sderivX L₁ R₁ (sderivX L₁ R₁ (fun _ ↦ c₀)) xy = 0 ∧
    sderivY L₂ R₂ (sderivY L₂ R₂ (fun _ ↦ c₀)) xy = 0 := by
  have hx1 : ∀ s ∈ Icc L₁ R₁, ∀ y, sderivX L₁ R₁ (fun _ ↦ c₀) (s, y) = 0 := fun s hs y ↦ by
    rw [sderivX_apply]; exact (hasDerivWithinAt_const s (Icc L₁ R₁) c₀).derivWithin
      (uniqueDiffOn_Icc h₁ s hs)
  have hy1 : ∀ x, ∀ s ∈ Icc L₂ R₂, sderivY L₂ R₂ (fun _ ↦ c₀) (x, s) = 0 := fun x s hs ↦ by
    rw [sderivY_apply]; exact (hasDerivWithinAt_const s (Icc L₂ R₂) c₀).derivWithin
      (uniqueDiffOn_Icc h₂ s hs)
  rcases xy with ⟨x, y⟩
  refine ⟨hx1 x hx y, hy1 x y hy, ?_, ?_⟩
  · rw [sderivX_apply, derivWithin_congr (fun s hs ↦ hx1 s hs y) (hx1 x hx y)]
    exact (hasDerivWithinAt_const x (Icc L₁ R₁) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc h₁ x hx)
  · rw [sderivY_apply, derivWithin_congr (fun s hs ↦ hy1 x s hs) (hy1 x y hy)]
    exact (hasDerivWithinAt_const y (Icc L₂ R₂) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc h₂ y hy)

/-- Smoothness criterion via global `ContDiff ℝ ∞` regularity of the uncurried function. -/
theorem memSmooth2D_of_contDiff {L₁ R₁ L₂ R₂ T : ℝ} (px py pt : ℕ)
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u := by
  have hstep : ∀ (F : ((ℝ × ℝ) × ℝ) → ℝ) (a b s₀ : ℝ) (g : ℝ → (ℝ × ℝ) × ℝ)
      (v : (ℝ × ℝ) × ℝ) (w : ℝ → ℝ), a < b → s₀ ∈ Icc a b → ContDiff ℝ ∞ F →
      EqOn w (F ∘ g) (Icc a b) → HasDerivAt g v s₀ →
      derivWithin w (Icc a b) s₀ = fderiv ℝ F (g s₀) v := fun F a b s₀ g v w hab hs₀ hF hEq hg ↦ by
    rw [derivWithin_congr hEq (hEq hs₀)]
    exact ((hF.differentiable (by simp) (g s₀)).hasFDerivAt.comp_hasDerivAt s₀ hg
      |>.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab s₀ hs₀)
  have hex : ∀ ds : List Coord2D, ∃ F : ((ℝ × ℝ) × ℝ) → ℝ, ContDiff ℝ ∞ F ∧
      EqOn (Function.uncurry (wordDeriv2D L₁ R₁ L₂ R₂ T ds u)) F
        (closedCylinder2D L₁ R₁ L₂ R₂ T) := by
    intro ds; induction ds with
    | nil => exact ⟨Function.uncurry u, hu, fun q _ ↦ by simp [wordDeriv2D_nil]⟩
    | cons d ds ih =>
      obtain ⟨F, hF, hEq⟩ := ih
      have hFc : ∀ v, ContDiff ℝ ∞ (fun q ↦ fderiv ℝ F q v) :=
        fun v ↦ (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      cases d with
      | x =>
        refine ⟨_, hFc ((1, 0), 0), fun ⟨⟨x, y⟩, t⟩ hq ↦ ?_⟩
        rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, ht⟩
        simpa only [Function.uncurry, wordDeriv2D_cons_x, pderivX_apply] using
          hstep F L₁ R₁ x (fun s ↦ ((s, y), t)) ((1, 0), 0) _ h₁ hx hF
            (fun s hs ↦ hEq (mem_closedCylinder2D_iff.mpr ⟨⟨hs, hy⟩, ht⟩))
            (((hasDerivAt_id x).prodMk (hasDerivAt_const x y)).prodMk (hasDerivAt_const x t))
      | y =>
        refine ⟨_, hFc ((0, 1), 0), fun ⟨⟨x, y⟩, t⟩ hq ↦ ?_⟩
        rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, ht⟩
        simpa only [Function.uncurry, wordDeriv2D_cons_y, pderivY_apply] using
          hstep F L₂ R₂ y (fun s ↦ ((x, s), t)) ((0, 1), 0) _ h₂ hy hF
            (fun s hs ↦ hEq (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hs⟩, ht⟩))
            (((hasDerivAt_const y x).prodMk (hasDerivAt_id y)).prodMk (hasDerivAt_const y t))
      | t =>
        refine ⟨_, hFc ((0, 0), 1), fun ⟨⟨x, y⟩, t⟩ hq ↦ ?_⟩
        rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, ht⟩
        simpa only [Function.uncurry, wordDeriv2D_cons_t, pderivT_apply] using
          hstep F 0 T t (fun s ↦ ((x, y), s)) ((0, 0), 1) _ hT ht hF
            (fun s hs ↦ hEq (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hy⟩, hs⟩))
            ((hasDerivAt_const t (x, y)).prodMk (hasDerivAt_id t))
  rw [memSmooth2D_def]; intro ds _ _ _; obtain ⟨F, hF, hEq⟩ := hex ds
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  refine ⟨hF.continuous.continuousOn.congr hEq, ?_, ?_, ?_⟩
  · intro _ y hy t ht
    exact (hFd.comp ((differentiable_id.prodMk (differentiable_const y)).prodMk
      (differentiable_const t))).differentiableOn.congr fun x hx ↦
        @hEq ((x, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hy⟩, ht⟩)
  · intro _ x hx t ht
    exact (hFd.comp (((differentiable_const x).prodMk differentiable_id).prodMk
      (differentiable_const t))).differentiableOn.congr fun y hy ↦
        @hEq ((x, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hy⟩, ht⟩)
  · intro _ x hx y hy
    exact (hFd.comp ((differentiable_const (x, y)).prodMk differentiable_id)).differentiableOn.congr
      fun t ht ↦ @hEq ((x, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hy⟩, ht⟩)

/-- Any constant spatial coefficient belongs to `MemSpatialSmooth2D L₁ R₁ L₂ R₂ px py`. -/
theorem memSpatialSmooth2D_const {L₁ R₁ L₂ R₂ : ℝ} (px py : ℕ) (c₀ : ℝ)
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) : MemSpatialSmooth2D L₁ R₁ L₂ R₂ px py (fun _ ↦ c₀) := by
  rw [memSpatialSmooth2D_def]
  exact memSmooth2D_of_contDiff px py 0 h₁ h₂ zero_lt_one contDiff_const

/-! ### Second Temporal Derivative Identity `\eqref{2Deqn2}` and Erratum 1 -/

/-- Repaired right-hand side of `\eqref{2Deqn2}` expressing $u_{tt}(\mathbf{x}, t)$. -/
noncomputable def linear2DSecondTimeDerivRHS (L₁ R₁ L₂ R₂ T a b : ℝ)
    (c d : (ℝ × ℝ) → ℝ) (f u : (ℝ × ℝ) → ℝ → ℝ) (xy : ℝ × ℝ) (t : ℝ) : ℝ :=
  let D := wordDeriv2D L₁ R₁ L₂ R₂ T
  a ^ 2 * D [.x, .x, .x, .x] u xy t + 2 * a * b * D [.y, .y, .x, .x] u xy t +
  b ^ 2 * D [.y, .y, .y, .y] u xy t + 2 * a * c xy * D [.x, .x, .x] u xy t +
  2 * a * d xy * D [.y, .x, .x] u xy t + 2 * b * c xy * D [.y, .y, .x] u xy t +
  2 * b * d xy * D [.y, .y, .y] u xy t +
  (2 * a * sderivX L₁ R₁ c xy + c xy ^ 2) * D [.x, .x] u xy t +
  (2 * b * sderivY L₂ R₂ d xy + d xy ^ 2) * D [.y, .y] u xy t +
  (2 * a * sderivX L₁ R₁ d xy + 2 * b * sderivY L₂ R₂ c xy + 2 * c xy * d xy) * D [.y, .x] u xy t +
  (a * sderivX L₁ R₁ (sderivX L₁ R₁ c) xy + b * sderivY L₂ R₂ (sderivY L₂ R₂ c) xy +
    c xy * sderivX L₁ R₁ c xy + d xy * sderivY L₂ R₂ c xy) * D [.x] u xy t +
  (a * sderivX L₁ R₁ (sderivX L₁ R₁ d) xy + b * sderivY L₂ R₂ (sderivY L₂ R₂ d) xy +
    c xy * sderivX L₁ R₁ d xy + d xy * sderivY L₂ R₂ d xy) * D [.y] u xy t +
  a * D [.x, .x] f xy t + b * D [.y, .y] f xy t + c xy * D [.x] f xy t +
  d xy * D [.y] f xy t + D [.t] f xy t

theorem linear2DSecondTimeDerivRHS_def (L₁ R₁ L₂ R₂ T a b : ℝ) (c d : (ℝ × ℝ) → ℝ)
    (f u : (ℝ × ℝ) → ℝ → ℝ) : linear2DSecondTimeDerivRHS L₁ R₁ L₂ R₂ T a b c d f u = fun xy t ↦
      let D := wordDeriv2D L₁ R₁ L₂ R₂ T
      a ^ 2 * D [.x, .x, .x, .x] u xy t + 2 * a * b * D [.y, .y, .x, .x] u xy t +
      b ^ 2 * D [.y, .y, .y, .y] u xy t + 2 * a * c xy * D [.x, .x, .x] u xy t +
      2 * a * d xy * D [.y, .x, .x] u xy t + 2 * b * c xy * D [.y, .y, .x] u xy t +
      2 * b * d xy * D [.y, .y, .y] u xy t +
      (2 * a * sderivX L₁ R₁ c xy + c xy ^ 2) * D [.x, .x] u xy t +
      (2 * b * sderivY L₂ R₂ d xy + d xy ^ 2) * D [.y, .y] u xy t +
      (2 * a * sderivX L₁ R₁ d xy + 2 * b * sderivY L₂ R₂ c xy + 2 * c xy * d xy) *
        D [.y, .x] u xy t +
      (a * sderivX L₁ R₁ (sderivX L₁ R₁ c) xy + b * sderivY L₂ R₂ (sderivY L₂ R₂ c) xy +
        c xy * sderivX L₁ R₁ c xy + d xy * sderivY L₂ R₂ c xy) * D [.x] u xy t +
      (a * sderivX L₁ R₁ (sderivX L₁ R₁ d) xy + b * sderivY L₂ R₂ (sderivY L₂ R₂ d) xy +
        c xy * sderivX L₁ R₁ d xy + d xy * sderivY L₂ R₂ d xy) * D [.y] u xy t +
      a * D [.x, .x] f xy t + b * D [.y, .y] f xy t + c xy * D [.x] f xy t +
      d xy * D [.y] f xy t + D [.t] f xy t := by rfl

/-- Exact second temporal derivative identity `\eqref{2Deqn2}` (repaired $d^2$ term). -/
theorem linear2D_second_time_deriv_eq {L₁ R₁ L₂ R₂ T a b : ℝ} {c d : (ℝ × ℝ) → ℝ}
    {f u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemC664 L₁ R₁ L₂ R₂ T u)
    (hc : MemSpatialSmooth2D L₁ R₁ L₂ R₂ 2 2 c) (hd : MemSpatialSmooth2D L₁ R₁ L₂ R₂ 2 2 d)
    (hf : MemSmooth2D L₁ R₁ L₂ R₂ T 2 2 1 f)
    (hpde : SatisfiesLinearPDE2D L₁ R₁ L₂ R₂ T a b c d f u) :
    ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      wordDeriv2D L₁ R₁ L₂ R₂ T [.t, .t] u q.1 q.2 =
        linear2DSecondTimeDerivRHS L₁ R₁ L₂ R₂ T a b c d f u q.1 q.2 := by
  let D := wordDeriv2D L₁ R₁ L₂ R₂ T
  have hu' : MemSmooth2D L₁ R₁ L₂ R₂ T 6 6 4 u := memC664_iff.mp hu
  have dX := memSmooth2D_dX hu'; have dY := memSmooth2D_dY hu'; have dT := memSmooth2D_dT hu'
  have hpde_cl := satisfiesLinearPDE2D_on_closedCylinder2D h₁ h₂ hT
    (memSmooth2D_mono hu' (by decide) (by decide) (by decide))
    (memSpatial_cont hc) (memSpatial_cont hd) (memSmooth2D_cont_nil hf) hpde
  have hxt : ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      D [.x, .t] u q.1 q.2 = a * D [.x, .x, .x] u q.1 q.2 + b * D [.x, .y, .y] u q.1 q.2 +
        (sderivX L₁ R₁ c q.1 * D [.x] u q.1 q.2 + c q.1 * D [.x, .x] u q.1 q.2) +
        (sderivX L₁ R₁ d q.1 * D [.y] u q.1 q.2 + d q.1 * D [.x, .y] u q.1 q.2) +
        D [.x] f q.1 q.2 := by
    rintro ⟨⟨x, y⟩, t⟩ hq; rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, ht⟩
    rw [show D [.x, .t] u (x, y) t = derivWithin (fun s ↦ D [.t] u (s, y) t) (Icc L₁ R₁) x by
      simp [D]]
    have hEq : EqOn (fun s ↦ D [.t] u (s, y) t) (fun s ↦ a * D [.x, .x] u (s, y) t +
        b * D [.y, .y] u (s, y) t + c (s, y) * D [.x] u (s, y) t +
        d (s, y) * D [.y] u (s, y) t + f (s, y) t) (Icc L₁ R₁) :=
      fun s hs ↦ hpde_cl ((s, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hs, hy⟩, ht⟩)
    rw [derivWithin_congr hEq (hEq hx)]
    exact (((((dX [.x, .x] (by decide) (by decide) (by decide) hx hy ht).const_mul a
      |>.add ((dX [.y, .y] (by decide) (by decide) (by decide) hx hy ht).const_mul b))
      |>.add ((memSpatial_dX hc (by decide) hx hy).mul
        (dX [.x] (by decide) (by decide) (by decide) hx hy ht)))
      |>.add ((memSpatial_dX hd (by decide) hx hy).mul
        (dX [.y] (by decide) (by decide) (by decide) hx hy ht)))
      |>.add (by simpa only [wordDeriv2D_nil] using
        memSmooth2D_dX hf [] (by decide) (by decide) (by decide) hx hy ht)).derivWithin
      (uniqueDiffOn_Icc h₁ x hx)
  have hyt : ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      D [.y, .t] u q.1 q.2 = a * D [.y, .x, .x] u q.1 q.2 + b * D [.y, .y, .y] u q.1 q.2 +
        (sderivY L₂ R₂ c q.1 * D [.x] u q.1 q.2 + c q.1 * D [.y, .x] u q.1 q.2) +
        (sderivY L₂ R₂ d q.1 * D [.y] u q.1 q.2 + d q.1 * D [.y, .y] u q.1 q.2) +
        D [.y] f q.1 q.2 := by
    rintro ⟨⟨x, y⟩, t⟩ hq; rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, ht⟩
    rw [show D [.y, .t] u (x, y) t = derivWithin (fun s ↦ D [.t] u (x, s) t) (Icc L₂ R₂) y by
      simp [D]]
    have hEq : EqOn (fun s ↦ D [.t] u (x, s) t) (fun s ↦ a * D [.x, .x] u (x, s) t +
        b * D [.y, .y] u (x, s) t + c (x, s) * D [.x] u (x, s) t +
        d (x, s) * D [.y] u (x, s) t + f (x, s) t) (Icc L₂ R₂) :=
      fun s hs ↦ hpde_cl ((x, s), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hs⟩, ht⟩)
    rw [derivWithin_congr hEq (hEq hy)]
    exact (((((dY [.x, .x] (by decide) (by decide) (by decide) hx hy ht).const_mul a
      |>.add ((dY [.y, .y] (by decide) (by decide) (by decide) hx hy ht).const_mul b))
      |>.add ((memSpatial_dY hc (by decide) hx hy).mul
        (dY [.x] (by decide) (by decide) (by decide) hx hy ht)))
      |>.add ((memSpatial_dY hd (by decide) hx hy).mul
        (dY [.y] (by decide) (by decide) (by decide) hx hy ht)))
      |>.add (by simpa only [wordDeriv2D_nil] using
        memSmooth2D_dY hf [] (by decide) (by decide) (by decide) hx hy ht)).derivWithin
      (uniqueDiffOn_Icc h₂ y hy)
  rintro ⟨⟨x, y⟩, t⟩ hq; rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, ht⟩
  have htt : D [.t, .t] u (x, y) t = a * D [.t, .x, .x] u (x, y) t + b * D [.t, .y, .y] u (x, y) t +
      c (x, y) * D [.t, .x] u (x, y) t + d (x, y) * D [.t, .y] u (x, y) t + D [.t] f (x, y) t := by
    rw [show D [.t, .t] u (x, y) t = derivWithin (fun s ↦ D [.t] u (x, y) s) (Icc 0 T) t by
      simp [D]]
    have hEq : EqOn (fun s ↦ D [.t] u (x, y) s) (fun s ↦ a * D [.x, .x] u (x, y) s +
        b * D [.y, .y] u (x, y) s + c (x, y) * D [.x] u (x, y) s +
        d (x, y) * D [.y] u (x, y) s + f (x, y) s) (Icc 0 T) :=
      fun s hs ↦ hpde_cl ((x, y), s) (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hy⟩, hs⟩)
    rw [derivWithin_congr hEq (hEq ht)]
    exact (((((dT [.x, .x] (by decide) (by decide) (by decide) hx hy ht).const_mul a
      |>.add ((dT [.y, .y] (by decide) (by decide) (by decide) hx hy ht).const_mul b))
      |>.add ((dT [.x] (by decide) (by decide) (by decide) hx hy ht).const_mul _))
      |>.add ((dT [.y] (by decide) (by decide) (by decide) hx hy ht).const_mul _))
      |>.add (by simpa only [wordDeriv2D_nil] using
        memSmooth2D_dT hf [] (by decide) (by decide) (by decide) hx hy ht)).derivWithin
      (uniqueDiffOn_Icc hT t ht)
  have hxxt : D [.x, .x, .t] u (x, y) t = a * D [.x, .x, .x, .x] u (x, y) t +
      b * D [.x, .x, .y, .y] u (x, y) t +
      ((sderivX L₁ R₁ (sderivX L₁ R₁ c) (x, y) * D [.x] u (x, y) t +
        sderivX L₁ R₁ c (x, y) * D [.x, .x] u (x, y) t) +
       (sderivX L₁ R₁ c (x, y) * D [.x, .x] u (x, y) t + c (x, y) * D [.x, .x, .x] u (x, y) t)) +
      ((sderivX L₁ R₁ (sderivX L₁ R₁ d) (x, y) * D [.y] u (x, y) t +
        sderivX L₁ R₁ d (x, y) * D [.x, .y] u (x, y) t) +
       (sderivX L₁ R₁ d (x, y) * D [.x, .y] u (x, y) t + d (x, y) * D [.x, .x, .y] u (x, y) t)) +
      D [.x, .x] f (x, y) t := by
    rw [show D [.x, .x, .t] u (x, y) t =
      derivWithin (fun s ↦ D [.x, .t] u (s, y) t) (Icc L₁ R₁) x by simp [D]]
    have hEq : EqOn (fun s ↦ D [.x, .t] u (s, y) t) _ (Icc L₁ R₁) :=
      fun s hs ↦ hxt ((s, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hs, hy⟩, ht⟩)
    rw [derivWithin_congr hEq (hEq hx)]
    have h1 := (dX [.x, .x, .x] (by decide) (by decide) (by decide) hx hy ht).const_mul a
    have h2 := (dX [.x, .y, .y] (by decide) (by decide) (by decide) hx hy ht).const_mul b
    have h3 := ((memSpatial_dXX hc (by decide) hx hy).mul
        (dX [.x] (by decide) (by decide) (by decide) hx hy ht)).add
      ((memSpatial_dX hc (by decide) hx hy).mul
        (dX [.x, .x] (by decide) (by decide) (by decide) hx hy ht))
    have h4 := ((memSpatial_dXX hd (by decide) hx hy).mul
        (dX [.y] (by decide) (by decide) (by decide) hx hy ht)).add
      ((memSpatial_dX hd (by decide) hx hy).mul
        (dX [.x, .y] (by decide) (by decide) (by decide) hx hy ht))
    have h5 := memSmooth2D_dX hf [.x] (by decide) (by decide) (by decide) hx hy ht
    exact ((((h1.add h2).add h3).add h4).add h5).derivWithin (uniqueDiffOn_Icc h₁ x hx)
  have hyyt : D [.y, .y, .t] u (x, y) t = a * D [.y, .y, .x, .x] u (x, y) t +
      b * D [.y, .y, .y, .y] u (x, y) t +
      ((sderivY L₂ R₂ (sderivY L₂ R₂ c) (x, y) * D [.x] u (x, y) t +
        sderivY L₂ R₂ c (x, y) * D [.y, .x] u (x, y) t) +
       (sderivY L₂ R₂ c (x, y) * D [.y, .x] u (x, y) t + c (x, y) * D [.y, .y, .x] u (x, y) t)) +
      ((sderivY L₂ R₂ (sderivY L₂ R₂ d) (x, y) * D [.y] u (x, y) t +
        sderivY L₂ R₂ d (x, y) * D [.y, .y] u (x, y) t) +
       (sderivY L₂ R₂ d (x, y) * D [.y, .y] u (x, y) t + d (x, y) * D [.y, .y, .y] u (x, y) t)) +
      D [.y, .y] f (x, y) t := by
    rw [show D [.y, .y, .t] u (x, y) t =
      derivWithin (fun s ↦ D [.y, .t] u (x, s) t) (Icc L₂ R₂) y by simp [D]]
    have hEq : EqOn (fun s ↦ D [.y, .t] u (x, s) t) _ (Icc L₂ R₂) :=
      fun s hs ↦ hyt ((x, s), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hs⟩, ht⟩)
    rw [derivWithin_congr hEq (hEq hy)]
    have h1 := (dY [.y, .x, .x] (by decide) (by decide) (by decide) hx hy ht).const_mul a
    have h2 := (dY [.y, .y, .y] (by decide) (by decide) (by decide) hx hy ht).const_mul b
    have h3 := ((memSpatial_dYY hc (by decide) hx hy).mul
        (dY [.x] (by decide) (by decide) (by decide) hx hy ht)).add
      ((memSpatial_dY hc (by decide) hx hy).mul
        (dY [.y, .x] (by decide) (by decide) (by decide) hx hy ht))
    have h4 := ((memSpatial_dYY hd (by decide) hx hy).mul
        (dY [.y] (by decide) (by decide) (by decide) hx hy ht)).add
      ((memSpatial_dY hd (by decide) hx hy).mul
        (dY [.y, .y] (by decide) (by decide) (by decide) hx hy ht))
    have h5 := memSmooth2D_dY hf [.y] (by decide) (by decide) (by decide) hx hy ht
    exact ((((h1.add h2).add h3).add h4).add h5).derivWithin (uniqueDiffOn_Icc h₂ y hy)
  have hp : ∀ ds₁ ds₂ : List Coord2D, ds₁.Perm ds₂ → ds₁.count .x ≤ 6 → ds₁.count .y ≤ 6 →
      ds₁.count .t ≤ 4 → D ds₁ u (x, y) t = D ds₂ u (x, y) t :=
    fun _ _ hpm cx cy ct ↦ wordDeriv2D_perm h₁ h₂ hT hu' hpm cx cy ct ((x, y), t) hq
  dsimp only
  change D [.t, .t] u (x, y) t = _
  rw [htt, hp [.t, .x, .x] [.x, .x, .t] (by decide) (by decide) (by decide) (by decide),
    hp [.t, .y, .y] [.y, .y, .t] (by decide) (by decide) (by decide) (by decide),
    hp [.t, .x] [.x, .t] (by decide) (by decide) (by decide) (by decide),
    hp [.t, .y] [.y, .t] (by decide) (by decide) (by decide) (by decide),
    hxxt, hyyt, hxt ((x, y), t) hq, hyt ((x, y), t) hq,
    hp [.x, .x, .y, .y] [.y, .y, .x, .x] (by decide) (by decide) (by decide) (by decide),
    hp [.x, .y, .y] [.y, .y, .x] (by decide) (by decide) (by decide) (by decide),
    hp [.x, .x, .y] [.y, .x, .x] (by decide) (by decide) (by decide) (by decide),
    hp [.x, .y] [.y, .x] (by decide) (by decide) (by decide) (by decide),
    linear2DSecondTimeDerivRHS_def]
  dsimp only [D]; ring

/-- Constant-convection specialization of `\eqref{2Deqn2}`. -/
theorem constLinear2D_second_time_deriv_eq {L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ}
    {f u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemC664 L₁ R₁ L₂ R₂ T u) (hf : MemSmooth2D L₁ R₁ L₂ R₂ T 2 2 1 f)
    (hpde : SatisfiesConstLinearPDE2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f u) :
    ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      let D := wordDeriv2D L₁ R₁ L₂ R₂ T
      D [.t, .t] u q.1 q.2 =
        a ^ 2 * D [.x, .x, .x, .x] u q.1 q.2 + 2 * a * b * D [.y, .y, .x, .x] u q.1 q.2 +
        b ^ 2 * D [.y, .y, .y, .y] u q.1 q.2 + 2 * a * c₀ * D [.x, .x, .x] u q.1 q.2 +
        2 * a * d₀ * D [.y, .x, .x] u q.1 q.2 + 2 * b * c₀ * D [.y, .y, .x] u q.1 q.2 +
        2 * b * d₀ * D [.y, .y, .y] u q.1 q.2 + c₀ ^ 2 * D [.x, .x] u q.1 q.2 +
        d₀ ^ 2 * D [.y, .y] u q.1 q.2 + 2 * c₀ * d₀ * D [.y, .x] u q.1 q.2 +
        a * D [.x, .x] f q.1 q.2 + b * D [.y, .y] f q.1 q.2 + c₀ * D [.x] f q.1 q.2 +
        d₀ * D [.y] f q.1 q.2 + D [.t] f q.1 q.2 := by
  intro q hq; dsimp only
  have h := linear2D_second_time_deriv_eq h₁ h₂ hT hu
    (memSpatialSmooth2D_const 2 2 c₀ h₁ h₂) (memSpatialSmooth2D_const 2 2 d₀ h₁ h₂)
    hf (satisfiesConstLinearPDE2D_iff.mp hpde) q hq
  rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, _⟩
  obtain ⟨h1, h2, h3, h4⟩ := sderiv_const_zero h₁ h₂ c₀ hx hy
  obtain ⟨k1, k2, k3, k4⟩ := sderiv_const_zero h₁ h₂ d₀ hx hy
  rw [h, linear2DSecondTimeDerivRHS_def]; dsimp only
  rw [h1, h2, h3, h4, k1, k2, k3, k4]; ring

/-- Counterexample witnessing Erratum 1 (`Optimal_convergence_rate_high_dimension.tex`, line 185):
on $(0, 1)^2 \times (0, 1]$ with $a = b = 1$, $c = 0$, $d = 1$, $f = 0$, and smooth exact solution
$u(x, y, t) = e^{y + 2t}$, $u_{tt}(0, 0, 0) = 4$, whereas the source's verbatim
$(2 b d_y + b d_{yy}) u_{yy}$ variant evaluates to $3 \neq 4$. -/
theorem erratum1_counterexample :
    let u : (ℝ × ℝ) → ℝ → ℝ := fun xy t ↦ Real.exp (xy.2 + 2 * t)
    let c : (ℝ × ℝ) → ℝ := fun _ ↦ 0; let d : (ℝ × ℝ) → ℝ := fun _ ↦ 1
    let f : (ℝ × ℝ) → ℝ → ℝ := fun _ _ ↦ 0
    let verbatimRHS := linear2DSecondTimeDerivRHS 0 1 0 1 1 1 1 c d f u (0, 0) 0 +
      (1 * sderivY 0 1 (sderivY 0 1 d) (0, 0) - d (0, 0) ^ 2) *
        wordDeriv2D 0 1 0 1 1 [.y, .y] u (0, 0) 0
    MemC664 0 1 0 1 1 u ∧ SatisfiesLinearPDE2D 0 1 0 1 1 1 1 c d f u ∧
      wordDeriv2D 0 1 0 1 1 [.t, .t] u (0, 0) 0 = 4 ∧
      linear2DSecondTimeDerivRHS 0 1 0 1 1 1 1 c d f u (0, 0) 0 = 4 ∧
      verbatimRHS = 3 ∧ verbatimRHS ≠ wordDeriv2D 0 1 0 1 1 [.t, .t] u (0, 0) 0 := by
  intro u c d f verbatimRHS
  have hu_mem : MemC664 0 1 0 1 1 u := memC664_iff.mpr (memSmooth2D_of_contDiff 6 6 4
    zero_lt_one zero_lt_one zero_lt_one (Real.contDiff_exp.comp
      ((contDiff_snd.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))))
  have dw : ∀ {g : ℝ → ℝ} {v x : ℝ}, x ∈ Icc (0 : ℝ) 1 → HasDerivAt g v x →
      derivWithin g (Icc 0 1) x = v :=
    fun hx hg ↦ hg.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one _ hx)
  have hux : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y t, wordDeriv2D 0 1 0 1 1 [.x] u (x, y) t = 0 :=
    fun x hx y t ↦ by
      rw [wordDeriv2D_cons_x, wordDeriv2D_nil, pderivX_apply]
      exact dw hx (hasDerivAt_const x (Real.exp (y + 2 * t)))
  have huxx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y t, wordDeriv2D 0 1 0 1 1 [.x, .x] u (x, y) t = 0 :=
    fun x hx y t ↦ by
      rw [wordDeriv2D_cons_x, pderivX_apply, derivWithin_congr (fun s hs ↦ hux s hs y t)
        (hux x hx y t)]; exact dw hx (hasDerivAt_const x (0 : ℝ))
  have huy : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x t,
      wordDeriv2D 0 1 0 1 1 [.y] u (x, y) t = Real.exp (y + 2 * t) := fun y hy _ t ↦ by
    rw [wordDeriv2D_cons_y, wordDeriv2D_nil, pderivY_apply]
    exact dw hy (by simpa using ((hasDerivAt_id y).add_const (2 * t)).exp)
  have huyy : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x t,
      wordDeriv2D 0 1 0 1 1 [.y, .y] u (x, y) t = Real.exp (y + 2 * t) := fun y hy x t ↦ by
    rw [wordDeriv2D_cons_y, pderivY_apply, derivWithin_congr (fun s hs ↦ huy s hs x t)
      (huy y hy x t)]; exact dw hy (by simpa using ((hasDerivAt_id y).add_const (2 * t)).exp)
  have hut : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y,
      wordDeriv2D 0 1 0 1 1 [.t] u (x, y) t = 2 * Real.exp (y + 2 * t) := fun t ht _ y ↦ by
    rw [wordDeriv2D_cons_t, wordDeriv2D_nil, pderivT_apply]; dsimp only [u]
    exact dw ht (((((hasDerivAt_id' t).const_mul 2).const_add y).exp).congr_deriv (by ring))
  have hutt : wordDeriv2D 0 1 0 1 1 [.t, .t] u (0, 0) 0 = 4 := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    rw [wordDeriv2D_cons_t, pderivT_apply, derivWithin_congr (fun s hs ↦ hut s hs 0 0)
      (hut 0 h0 0 0)]
    refine dw h0 ?_
    convert (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add (0 : ℝ)).exp.const_mul 2 using 1
    norm_num
  have hpde : SatisfiesLinearPDE2D 0 1 0 1 1 1 1 c d f u := by
    rintro ⟨x, y⟩ hxy t ht; rcases mem_rectDomain2D_iff.mp hxy with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    rw [hut t ⟨ht.1.le, ht.2⟩ x y, huxx x ⟨hx1.le, hx2.le⟩ y t, huyy y ⟨hy1.le, hy2.le⟩ x t,
      hux x ⟨hx1.le, hx2.le⟩ y t, huy y ⟨hy1.le, hy2.le⟩ x t]
    simp only [c, d, f]; ring
  have hrhs : linear2DSecondTimeDerivRHS 0 1 0 1 1 1 1 c d f u (0, 0) 0 = 4 := by
    rw [← linear2D_second_time_deriv_eq zero_lt_one zero_lt_one zero_lt_one hu_mem
      (memSpatialSmooth2D_const 2 2 0 zero_lt_one zero_lt_one)
      (memSpatialSmooth2D_const 2 2 1 zero_lt_one zero_lt_one)
      (memSmooth2D_of_contDiff 2 2 1 zero_lt_one zero_lt_one zero_lt_one contDiff_const)
      hpde ((0, 0), 0) (by rw [mem_closedCylinder2D_iff]; norm_num), hutt]
  have hver : verbatimRHS = 3 := by
    have hdyy := (sderiv_const_zero zero_lt_one zero_lt_one (1 : ℝ) (xy := (0, 0))
      (by norm_num) (by norm_num)).2.2.2
    have huyy0 : wordDeriv2D 0 1 0 1 1 [.y, .y] u (0, 0) 0 = 1 := by
      simpa using huyy 0 (by norm_num) 0 0
    simp only [verbatimRHS, hrhs, hdyy, huyy0, d]; norm_num
  exact ⟨hu_mem, hpde, hutt, hrhs, hver, by rw [hver, hutt]; norm_num⟩

/-! ### Corrected and Classical Explicit 2D Difference Schemes -/

/-- Corrected source term $p_{ij}^k$ for `\eqref{2Deqn1}` (line 217). -/
noncomputable def correctedSource2D (L₁ R₁ L₂ R₂ T a b : ℝ) (c d : (ℝ × ℝ) → ℝ)
    (f : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) (ij : ℤ × ℤ) : ℝ :=
  let xy := gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij; let t := gridTime T n k
  let D := wordDeriv2D L₁ R₁ L₂ R₂ T
  f xy t + (tauStep T n / 2) * (a * D [.x, .x] f xy t + b * D [.y, .y] f xy t +
    c xy * D [.x] f xy t + d xy * D [.y] f xy t + D [.t] f xy t)

theorem correctedSource2D_def (L₁ R₁ L₂ R₂ T a b : ℝ) (c d : (ℝ × ℝ) → ℝ)
    (f : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) :
    correctedSource2D L₁ R₁ L₂ R₂ T a b c d f m₁ m₂ n k = fun ij ↦
      let xy := gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij; let t := gridTime T n k
      let D := wordDeriv2D L₁ R₁ L₂ R₂ T
      f xy t + (tauStep T n / 2) * (a * D [.x, .x] f xy t + b * D [.y, .y] f xy t +
        c xy * D [.x] f xy t + d xy * D [.y] f xy t + D [.t] f xy t) := by rfl

/-- Pure-diffusion corrected source term $q_{ij}^k$ for `\eqref{2Deqn5}` (line 262). -/
noncomputable def pureDiffSource2D (L₁ R₁ L₂ R₂ T a b : ℝ) (f : (ℝ × ℝ) → ℝ → ℝ)
    (m₁ m₂ n k : ℕ) (ij : ℤ × ℤ) : ℝ :=
  let xy := gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij; let t := gridTime T n k
  let D := wordDeriv2D L₁ R₁ L₂ R₂ T
  f xy t + (tauStep T n / 2) * (a * D [.x, .x] f xy t + b * D [.y, .y] f xy t + D [.t] f xy t)

theorem pureDiffSource2D_def (L₁ R₁ L₂ R₂ T a b : ℝ) (f : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) :
    pureDiffSource2D L₁ R₁ L₂ R₂ T a b f m₁ m₂ n k = fun ij ↦
      let xy := gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij; let t := gridTime T n k
      let D := wordDeriv2D L₁ R₁ L₂ R₂ T
      f xy t + (tauStep T n / 2) *
        (a * D [.x, .x] f xy t + b * D [.y, .y] f xy t + D [.t] f xy t) := by rfl

/-- Constant-convection corrected source term $r_{ij}^k$ for `\eqref{2Deqn7}` (line 290). -/
noncomputable def constConvSource2D (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ) (f : (ℝ × ℝ) → ℝ → ℝ)
    (m₁ m₂ n k : ℕ) (ij : ℤ × ℤ) : ℝ :=
  correctedSource2D L₁ R₁ L₂ R₂ T a b (fun _ ↦ c₀) (fun _ ↦ d₀) f m₁ m₂ n k ij

theorem constConvSource2D_def (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ) (f : (ℝ × ℝ) → ℝ → ℝ)
    (m₁ m₂ n k : ℕ) : constConvSource2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n k =
      correctedSource2D L₁ R₁ L₂ R₂ T a b (fun _ ↦ c₀) (fun _ ↦ d₀) f m₁ m₂ n k := by rfl

/-- Generic discrete IBVP solution predicate on $\bar{\omega} \times \{0, \dots, n\}$ for an
explicit 2D interior update operator `rhs`. -/
def IsGridIBVP2DSol (L₁ R₁ L₂ R₂ T : ℝ) (φ : (ℝ × ℝ) → ℝ) (α : (ℝ × ℝ) → ℝ → ℝ)
    (m₁ m₂ n : ℕ) (rhs : ℕ → (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (u : ℕ → ℤ × ℤ → ℝ) : Prop :=
  (∀ k < n, ∀ ij ∈ omega2D m₁ m₂, δtFwd (tauStep T n) u k ij = rhs k (u k) ij) ∧
  (∀ ij ∈ barOmega2D m₁ m₂, u 0 ij = φ (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij)) ∧
  (∀ k, 1 ≤ k → k ≤ n → ∀ ij ∈ gamma2D m₁ m₂,
    u k ij = α (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k))

theorem isGridIBVP2DSol_def (L₁ R₁ L₂ R₂ T : ℝ) (φ : (ℝ × ℝ) → ℝ) (α : (ℝ × ℝ) → ℝ → ℝ)
    (m₁ m₂ n : ℕ) (rhs : ℕ → (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (u : ℕ → ℤ × ℤ → ℝ) :
    IsGridIBVP2DSol L₁ R₁ L₂ R₂ T φ α m₁ m₂ n rhs u =
      ((∀ k < n, ∀ ij ∈ omega2D m₁ m₂, δtFwd (tauStep T n) u k ij = rhs k (u k) ij) ∧
      (∀ ij ∈ barOmega2D m₁ m₂, u 0 ij = φ (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij)) ∧
      (∀ k, 1 ≤ k → k ≤ n → ∀ ij ∈ gamma2D m₁ m₂,
        u k ij = α (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k))) := by rfl

/-- Interior RHS of the corrected scheme `\eqref{2Deqn1a}` (with repaired $a d_{ij}$ term). -/
noncomputable def correctedScheme2D (L₁ R₁ L₂ R₂ T a b : ℝ) (c d : (ℝ × ℝ) → ℝ)
    (f : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  let hx := gridStep L₁ R₁ m₁; let hy := gridStep L₂ R₂ m₂; let τ := tauStep T n
  let xy := gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij
  (a + (τ / 2) * (2 * a * sderivX L₁ R₁ c xy + c xy ^ 2)) * δxSq hx w ij +
  (b + (τ / 2) * (2 * b * sderivY L₂ R₂ d xy + d xy ^ 2)) * δySq hy w ij +
  (c xy + (τ / 2) * (a * sderivX L₁ R₁ (sderivX L₁ R₁ c) xy +
    b * sderivY L₂ R₂ (sderivY L₂ R₂ c) xy + c xy * sderivX L₁ R₁ c xy +
    d xy * sderivY L₂ R₂ c xy)) * ΔxCentered hx w ij +
  (d xy + (τ / 2) * (a * sderivX L₁ R₁ (sderivX L₁ R₁ d) xy +
    b * sderivY L₂ R₂ (sderivY L₂ R₂ d) xy + c xy * sderivX L₁ R₁ d xy +
    d xy * sderivY L₂ R₂ d xy)) * ΔyCentered hy w ij +
  (τ / 2) * (2 * a * sderivX L₁ R₁ d xy + 2 * b * sderivY L₂ R₂ c xy + 2 * c xy * d xy) *
    ΔxCentered hx (fun p ↦ ΔyCentered hy w p) ij +
  τ * (a * b * δxSq hx (fun p ↦ δySq hy w p) ij +
    a * d xy * δxSq hx (fun p ↦ ΔyCentered hy w p) ij +
    b * c xy * δySq hy (fun p ↦ ΔxCentered hx w p) ij) +
  correctedSource2D L₁ R₁ L₂ R₂ T a b c d f m₁ m₂ n k ij

theorem correctedScheme2D_def (L₁ R₁ L₂ R₂ T a b : ℝ) (c d : (ℝ × ℝ) → ℝ)
    (f : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ) :
    correctedScheme2D L₁ R₁ L₂ R₂ T a b c d f m₁ m₂ n k w = fun ij ↦
      let hx := gridStep L₁ R₁ m₁; let hy := gridStep L₂ R₂ m₂; let τ := tauStep T n
      let xy := gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij
      (a + (τ / 2) * (2 * a * sderivX L₁ R₁ c xy + c xy ^ 2)) * δxSq hx w ij +
      (b + (τ / 2) * (2 * b * sderivY L₂ R₂ d xy + d xy ^ 2)) * δySq hy w ij +
      (c xy + (τ / 2) * (a * sderivX L₁ R₁ (sderivX L₁ R₁ c) xy +
        b * sderivY L₂ R₂ (sderivY L₂ R₂ c) xy + c xy * sderivX L₁ R₁ c xy +
        d xy * sderivY L₂ R₂ c xy)) * ΔxCentered hx w ij +
      (d xy + (τ / 2) * (a * sderivX L₁ R₁ (sderivX L₁ R₁ d) xy +
        b * sderivY L₂ R₂ (sderivY L₂ R₂ d) xy + c xy * sderivX L₁ R₁ d xy +
        d xy * sderivY L₂ R₂ d xy)) * ΔyCentered hy w ij +
      (τ / 2) * (2 * a * sderivX L₁ R₁ d xy + 2 * b * sderivY L₂ R₂ c xy + 2 * c xy * d xy) *
        ΔxCentered hx (fun p ↦ ΔyCentered hy w p) ij +
      τ * (a * b * δxSq hx (fun p ↦ δySq hy w p) ij +
        a * d xy * δxSq hx (fun p ↦ ΔyCentered hy w p) ij +
        b * c xy * δySq hy (fun p ↦ ΔxCentered hx w p) ij) +
      correctedSource2D L₁ R₁ L₂ R₂ T a b c d f m₁ m₂ n k ij := by rfl

/-- Discrete IBVP solution predicate for `\eqref{2Deqn1}`. -/
def IsCorrectedScheme2DSol (L₁ R₁ L₂ R₂ T a b : ℝ) (c d : (ℝ × ℝ) → ℝ)
    (f : (ℝ × ℝ) → ℝ → ℝ) (φ : (ℝ × ℝ) → ℝ) (α : (ℝ × ℝ) → ℝ → ℝ)
    (m₁ m₂ n : ℕ) (u : ℕ → ℤ × ℤ → ℝ) : Prop :=
  IsGridIBVP2DSol L₁ R₁ L₂ R₂ T φ α m₁ m₂ n (correctedScheme2D L₁ R₁ L₂ R₂ T a b c d f m₁ m₂ n) u

@[simp]
theorem isCorrectedScheme2DSol_iff {L₁ R₁ L₂ R₂ T a b : ℝ} {c d : (ℝ × ℝ) → ℝ}
    {f : (ℝ × ℝ) → ℝ → ℝ} {φ : (ℝ × ℝ) → ℝ} {α : (ℝ × ℝ) → ℝ → ℝ} {m₁ m₂ n : ℕ}
    {u : ℕ → ℤ × ℤ → ℝ} : IsCorrectedScheme2DSol L₁ R₁ L₂ R₂ T a b c d f φ α m₁ m₂ n u ↔
      IsGridIBVP2DSol L₁ R₁ L₂ R₂ T φ α m₁ m₂ n
        (correctedScheme2D L₁ R₁ L₂ R₂ T a b c d f m₁ m₂ n) u := by rfl

/-- Interior RHS of the pure-diffusion corrected scheme `\eqref{2Deqn5a}`. -/
noncomputable def pureDiffCorrectedScheme2D (L₁ R₁ L₂ R₂ T a b : ℝ) (f : (ℝ × ℝ) → ℝ → ℝ)
    (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  a * δxSq (gridStep L₁ R₁ m₁) w ij + b * δySq (gridStep L₂ R₂ m₂) w ij +
    tauStep T n * a * b * δxSq (gridStep L₁ R₁ m₁) (fun p ↦ δySq (gridStep L₂ R₂ m₂) w p) ij +
    pureDiffSource2D L₁ R₁ L₂ R₂ T a b f m₁ m₂ n k ij

theorem pureDiffCorrectedScheme2D_def (L₁ R₁ L₂ R₂ T a b : ℝ) (f : (ℝ × ℝ) → ℝ → ℝ)
    (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ) :
    pureDiffCorrectedScheme2D L₁ R₁ L₂ R₂ T a b f m₁ m₂ n k w = fun ij ↦
      a * δxSq (gridStep L₁ R₁ m₁) w ij + b * δySq (gridStep L₂ R₂ m₂) w ij +
        tauStep T n * a * b * δxSq (gridStep L₁ R₁ m₁) (fun p ↦ δySq (gridStep L₂ R₂ m₂) w p) ij +
        pureDiffSource2D L₁ R₁ L₂ R₂ T a b f m₁ m₂ n k ij := by rfl

/-- Discrete IBVP solution predicate for `\eqref{2Deqn5}`. -/
def IsPureDiffCorrectedSol (L₁ R₁ L₂ R₂ T a b : ℝ) (f : (ℝ × ℝ) → ℝ → ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n : ℕ) (u : ℕ → ℤ × ℤ → ℝ) : Prop :=
  IsGridIBVP2DSol L₁ R₁ L₂ R₂ T φ α m₁ m₂ n
    (pureDiffCorrectedScheme2D L₁ R₁ L₂ R₂ T a b f m₁ m₂ n) u

@[simp]
theorem isPureDiffCorrectedSol_iff {L₁ R₁ L₂ R₂ T a b : ℝ} {f : (ℝ × ℝ) → ℝ → ℝ}
    {φ : (ℝ × ℝ) → ℝ} {α : (ℝ × ℝ) → ℝ → ℝ} {m₁ m₂ n : ℕ} {u : ℕ → ℤ × ℤ → ℝ} :
    IsPureDiffCorrectedSol L₁ R₁ L₂ R₂ T a b f φ α m₁ m₂ n u ↔
      IsGridIBVP2DSol L₁ R₁ L₂ R₂ T φ α m₁ m₂ n
        (pureDiffCorrectedScheme2D L₁ R₁ L₂ R₂ T a b f m₁ m₂ n) u := by rfl

/-- Interior RHS of the classical pure-diffusion Euler scheme `\eqref{2Deqn6a}`. -/
noncomputable def classicalEuler2D (L₁ R₁ L₂ R₂ T a b : ℝ) (f : (ℝ × ℝ) → ℝ → ℝ)
    (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  a * δxSq (gridStep L₁ R₁ m₁) w ij + b * δySq (gridStep L₂ R₂ m₂) w ij +
    f (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k)

theorem classicalEuler2D_def (L₁ R₁ L₂ R₂ T a b : ℝ) (f : (ℝ × ℝ) → ℝ → ℝ)
    (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ) :
    classicalEuler2D L₁ R₁ L₂ R₂ T a b f m₁ m₂ n k w = fun ij ↦
      a * δxSq (gridStep L₁ R₁ m₁) w ij + b * δySq (gridStep L₂ R₂ m₂) w ij +
        f (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k) := by rfl

/-- Discrete IBVP solution predicate for `\eqref{2Deqn6}`. -/
def IsClassicalEuler2DSol (L₁ R₁ L₂ R₂ T a b : ℝ) (f : (ℝ × ℝ) → ℝ → ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n : ℕ) (u : ℕ → ℤ × ℤ → ℝ) : Prop :=
  IsGridIBVP2DSol L₁ R₁ L₂ R₂ T φ α m₁ m₂ n (classicalEuler2D L₁ R₁ L₂ R₂ T a b f m₁ m₂ n) u

@[simp]
theorem isClassicalEuler2DSol_iff {L₁ R₁ L₂ R₂ T a b : ℝ} {f : (ℝ × ℝ) → ℝ → ℝ}
    {φ : (ℝ × ℝ) → ℝ} {α : (ℝ × ℝ) → ℝ → ℝ} {m₁ m₂ n : ℕ} {u : ℕ → ℤ × ℤ → ℝ} :
    IsClassicalEuler2DSol L₁ R₁ L₂ R₂ T a b f φ α m₁ m₂ n u ↔
      IsGridIBVP2DSol L₁ R₁ L₂ R₂ T φ α m₁ m₂ n
        (classicalEuler2D L₁ R₁ L₂ R₂ T a b f m₁ m₂ n) u := by rfl

/-- Interior RHS of the constant-convection corrected scheme `\eqref{2Deqn7a}`. -/
noncomputable def constConvCorrectedScheme2D (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ)
    (f : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  let hx := gridStep L₁ R₁ m₁; let hy := gridStep L₂ R₂ m₂; let τ := tauStep T n
  (a + (τ / 2) * c₀ ^ 2) * δxSq hx w ij + (b + (τ / 2) * d₀ ^ 2) * δySq hy w ij +
  c₀ * ΔxCentered hx w ij + d₀ * ΔyCentered hy w ij +
  τ * c₀ * d₀ * ΔxCentered hx (fun p ↦ ΔyCentered hy w p) ij +
  τ * (a * b * δxSq hx (fun p ↦ δySq hy w p) ij + a * d₀ * δxSq hx (fun p ↦ ΔyCentered hy w p) ij +
    b * c₀ * δySq hy (fun p ↦ ΔxCentered hx w p) ij) +
  constConvSource2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n k ij

theorem constConvCorrectedScheme2D_def (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ)
    (f : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ) :
    constConvCorrectedScheme2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n k w = fun ij ↦
      let hx := gridStep L₁ R₁ m₁; let hy := gridStep L₂ R₂ m₂; let τ := tauStep T n
      (a + (τ / 2) * c₀ ^ 2) * δxSq hx w ij + (b + (τ / 2) * d₀ ^ 2) * δySq hy w ij +
      c₀ * ΔxCentered hx w ij + d₀ * ΔyCentered hy w ij +
      τ * c₀ * d₀ * ΔxCentered hx (fun p ↦ ΔyCentered hy w p) ij +
      τ * (a * b * δxSq hx (fun p ↦ δySq hy w p) ij +
        a * d₀ * δxSq hx (fun p ↦ ΔyCentered hy w p) ij +
        b * c₀ * δySq hy (fun p ↦ ΔxCentered hx w p) ij) +
      constConvSource2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n k ij := by rfl

/-- Discrete IBVP solution predicate for `\eqref{2Deqn7}`. -/
def IsConstConvCorrectedSol (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ) (f : (ℝ × ℝ) → ℝ → ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n : ℕ) (u : ℕ → ℤ × ℤ → ℝ) : Prop :=
  IsGridIBVP2DSol L₁ R₁ L₂ R₂ T φ α m₁ m₂ n
    (constConvCorrectedScheme2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n) u

@[simp]
theorem isConstConvCorrectedSol_iff {L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ} {f : (ℝ × ℝ) → ℝ → ℝ}
    {φ : (ℝ × ℝ) → ℝ} {α : (ℝ × ℝ) → ℝ → ℝ} {m₁ m₂ n : ℕ} {u : ℕ → ℤ × ℤ → ℝ} :
    IsConstConvCorrectedSol L₁ R₁ L₂ R₂ T a b c₀ d₀ f φ α m₁ m₂ n u ↔
      IsGridIBVP2DSol L₁ R₁ L₂ R₂ T φ α m₁ m₂ n
        (constConvCorrectedScheme2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n) u := by rfl

/-- Interior RHS of the classical constant-convection Euler scheme `\eqref{2Deqn8a}`. -/
noncomputable def constConvClassicalEuler2D (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ)
    (f : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  a * δxSq (gridStep L₁ R₁ m₁) w ij + b * δySq (gridStep L₂ R₂ m₂) w ij +
  c₀ * ΔxCentered (gridStep L₁ R₁ m₁) w ij + d₀ * ΔyCentered (gridStep L₂ R₂ m₂) w ij +
  f (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k)

theorem constConvClassicalEuler2D_def (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ)
    (f : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ) :
    constConvClassicalEuler2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n k w = fun ij ↦
      a * δxSq (gridStep L₁ R₁ m₁) w ij + b * δySq (gridStep L₂ R₂ m₂) w ij +
      c₀ * ΔxCentered (gridStep L₁ R₁ m₁) w ij + d₀ * ΔyCentered (gridStep L₂ R₂ m₂) w ij +
      f (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k) := by rfl

/-- Discrete IBVP solution predicate for `\eqref{2Deqn8}`. -/
def IsConstConvClassicalSol (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ) (f : (ℝ × ℝ) → ℝ → ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n : ℕ) (u : ℕ → ℤ × ℤ → ℝ) : Prop :=
  (∀ k < n, ∀ ij ∈ omega2D m₁ m₂, δtFwd (tauStep T n) u k ij =
      constConvClassicalEuler2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n k (u k) ij) ∧
  (∀ ij ∈ barOmega2D m₁ m₂, u 0 ij = φ (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij)) ∧
  (∀ k ≤ n, ∀ ij ∈ gamma2D m₁ m₂, u k ij = α (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k))

theorem isConstConvClassicalSol_def (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ) (f : (ℝ × ℝ) → ℝ → ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n : ℕ) (u : ℕ → ℤ × ℤ → ℝ) :
    IsConstConvClassicalSol L₁ R₁ L₂ R₂ T a b c₀ d₀ f φ α m₁ m₂ n u =
      ((∀ k < n, ∀ ij ∈ omega2D m₁ m₂, δtFwd (tauStep T n) u k ij =
          constConvClassicalEuler2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n k (u k) ij) ∧
      (∀ ij ∈ barOmega2D m₁ m₂, u 0 ij = φ (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij)) ∧
      (∀ k ≤ n, ∀ ij ∈ gamma2D m₁ m₂,
        u k ij = α (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k))) := by rfl

/-- Exact reduction of `\eqref{2Deqn1a}` to `\eqref{2Deqn7a}` when $c, d$ are constants. -/
theorem correctedScheme2D_eq_constConv_when_const {L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ}
    {f : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂)
    {m₁ m₂ n k : ℕ} (w : ℤ × ℤ → ℝ) {ij : ℤ × ℤ} (hij : ij ∈ barOmega2D m₁ m₂) :
    correctedScheme2D L₁ R₁ L₂ R₂ T a b (fun _ ↦ c₀) (fun _ ↦ d₀) f m₁ m₂ n k w ij =
      constConvCorrectedScheme2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n k w ij := by
  rw [mem_barOmega2D_iff] at hij
  have hx : (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij).1 ∈ Icc L₁ R₁ := by
    rw [gridPoint2D_fst]; exact gridCoord_mem_Icc h₁.le hij.1.1 hij.1.2
  have hy : (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij).2 ∈ Icc L₂ R₂ := by
    rw [gridPoint2D_snd]; exact gridCoord_mem_Icc h₂.le hij.2.1 hij.2.2
  obtain ⟨h1, h2, h3, h4⟩ := sderiv_const_zero h₁ h₂ c₀ hx hy
  obtain ⟨k1, k2, k3, k4⟩ := sderiv_const_zero h₁ h₂ d₀ hx hy
  rw [correctedScheme2D_def, constConvCorrectedScheme2D_def, constConvSource2D_def]
  dsimp only; rw [h1, h2, h3, h4, k1, k2, k3, k4]; ring

/-- Exact reduction of `\eqref{2Deqn1a}` to `\eqref{2Deqn5a}` when $c = d = 0$. -/
theorem correctedScheme2D_eq_pureDiff_when_zero {L₁ R₁ L₂ R₂ T a b : ℝ}
    {f : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂)
    {m₁ m₂ n k : ℕ} (w : ℤ × ℤ → ℝ) {ij : ℤ × ℤ} (hij : ij ∈ barOmega2D m₁ m₂) :
    correctedScheme2D L₁ R₁ L₂ R₂ T a b (fun _ ↦ 0) (fun _ ↦ 0) f m₁ m₂ n k w ij =
      pureDiffCorrectedScheme2D L₁ R₁ L₂ R₂ T a b f m₁ m₂ n k w ij := by
  rw [correctedScheme2D_eq_constConv_when_const h₁ h₂ w hij,
    constConvCorrectedScheme2D_def, pureDiffCorrectedScheme2D_def,
    constConvSource2D_def, correctedSource2D_def, pureDiffSource2D_def]
  dsimp only; ring

end Papers.arxiv_2205_05864

