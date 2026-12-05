module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weishi Liu, Hamid Mofidi, "Local
   Hard-Sphere Poisson-Nernst-Planck Models for Ionic Channels with Permanent Charges",
   arXiv:2203.09113 (v1), https://arxiv.org/abs/2203.09113. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2203_09113.BoundaryLayerExpansion
public import Papers.arxiv_2203_09113.Defs
public import Papers.arxiv_2203_09113.FastSystem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Hom.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Heteroclinic Fast Orbits, Transversality, and Unified Boundary-Layer Theorem

Construction of exact heteroclinic trajectories of the limiting fast system connecting boundary
sections $B_k$ to the slow manifold $\mathscr{Z}$ along $W^s(\mathscr{Z})$ and
$W^u(\mathscr{Z})$, together with $\omega$- and $\alpha$-limit matching, transversality with $B_k$,
and the unified general-$Q$ master boundary-layer theorem (`arXiv:2203.09113v1`, Section 3).

## Main declarations

* `isFastOrbitToSlow`, `fastOrbitToSlow_matching`, `exists_fastOrbitToSlow`: exact heteroclinic
  fast orbits and conserved-quantity matching across the boundary layer.
* `boundaryTangent`, `boundarySet_eq_affine_and_finrank`, `fastManifold_transverse_boundary`:
  three-dimensional tangent space to $B_k$ and transversality of $W^{s/u}(\mathscr{Z})$ with $B_k$.
* `fastLayer_master`: unified general-$Q$ boundary-layer and internal-layer theorem combining the
  full-$d$ IFT expansion, exact heteroclinic trajectories, and transversality.

## Source correspondence

* Source: `arXiv:2203.09113v1`, `main.tex`, Section 3:
  heteroclinic orbits and transversality underlying  (lines 500–540),
   (lines 852–913), and  (lines 1174–1214).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_09113

open Filter MeasureTheory Set Topology
open scoped NNReal

/-! ### Part 3: Heteroclinic fast orbits, transversality, and unified master theorem -/

/-- Exact heteroclinic trajectory of `limitingFastField z₁ z₂ lam Q d` from $x_0$ at $\xi = 0$ to
an equilibrium $p^* \in \mathscr{Z}$ as $\xi \to +\infty$ (`dir = 1`, stable manifold
$W^s(\mathscr{Z})$) or $\xi \to -\infty$ (`dir = -1`, unstable manifold $W^u(\mathscr{Z})$). -/
def isFastOrbitToSlow (z₁ z₂ lam Q d : ℝ) (x₀ pStar : Fin 7 → ℝ) (dir : ℝ) : Prop :=
  pStar ∈ slowManifold z₁ z₂ Q ∧
    ∃ γ : ℝ → Fin 7 → ℝ, γ 0 = x₀ ∧
      (∀ ξ, (if dir = 1 then 0 ≤ ξ else ξ ≤ 0) →
        HasDerivAt γ (limitingFastField z₁ z₂ lam Q d (γ ξ)) ξ ∧
        0 < γ ξ 2 ∧ 0 < γ ξ 3 ∧ 0 < 1 - d * γ ξ 2 - lam * d * γ ξ 3) ∧
      Tendsto γ (if dir = 1 then atTop else atBot) (nhds pStar)

/-- Definitional equation for `isFastOrbitToSlow`. -/
lemma isFastOrbitToSlow_def (z₁ z₂ lam Q d : ℝ) (x₀ pStar : Fin 7 → ℝ) (dir : ℝ) :
    isFastOrbitToSlow z₁ z₂ lam Q d x₀ pStar dir ↔
      pStar ∈ slowManifold z₁ z₂ Q ∧
        ∃ γ : ℝ → Fin 7 → ℝ, γ 0 = x₀ ∧
          (∀ ξ, (if dir = 1 then 0 ≤ ξ else ξ ≤ 0) →
            HasDerivAt γ (limitingFastField z₁ z₂ lam Q d (γ ξ)) ξ ∧
            0 < γ ξ 2 ∧ 0 < γ ξ 3 ∧ 0 < 1 - d * γ ξ 2 - lam * d * γ ξ 3) ∧
          Tendsto γ (if dir = 1 then atTop else atBot) (nhds pStar) := by rfl

/-- Along any heteroclinic fast orbit `isFastOrbitToSlow`, all six full-$d$ first integrals match
between the initial state $x_0$ and the limit equilibrium $p^* \in \mathscr{Z}$. -/
theorem fastOrbitToSlow_matching {z₁ z₂ lam Q d : ℝ} {x₀ pStar : Fin 7 → ℝ} {dir : ℝ}
    (horb : isFastOrbitToSlow z₁ z₂ lam Q d x₀ pStar dir)
    (hc₁ : 0 < pStar 2) (hc₂ : 0 < pStar 3) (hD : 0 < 1 - d * pStar 2 - lam * d * pStar 3) :
    psi1Full z₁ lam d (pStar 0) (pStar 2) (pStar 3) =
        psi1Full z₁ lam d (x₀ 0) (x₀ 2) (x₀ 3) ∧
      psi2Full z₂ lam d (pStar 0) (pStar 2) (pStar 3) =
        psi2Full z₂ lam d (x₀ 0) (x₀ 2) (x₀ 3) ∧
      z₁ * pStar 2 + z₂ * pStar 3 + Q = 0 ∧
      energyFull lam Q d (x₀ 0) (x₀ 1) (x₀ 2) (x₀ 3) =
        energyFull lam Q d (pStar 0) 0 (pStar 2) (pStar 3) ∧
      pStar 4 = x₀ 4 ∧ pStar 5 = x₀ 5 ∧ pStar 6 = x₀ 6 := by
  obtain ⟨hpZ, γ, hγ0, hγ, htend⟩ := horb
  have hp1 : pStar 1 = 0 := (mem_slowManifold_iff.mp hpZ).1
  set l := if dir = 1 then (atTop : Filter ℝ) else atBot
  have hl_ne : l.NeBot := by dsimp only [l]; split_ifs <;> infer_instance
  set s : Set ℝ := {ξ : ℝ | if dir = 1 then 0 ≤ ξ else ξ ≤ 0}
  have hs_conv : Convex ℝ s := by
    dsimp only [s]; by_cases hd : dir = 1 <;> simp only [hd, ↓reduceIte]
    exacts [convex_Ici 0, convex_Iic 0]
  have h0s : (0 : ℝ) ∈ s := by change (if dir = 1 then (0 : ℝ) ≤ 0 else 0 ≤ 0); split_ifs <;> rfl
  have hev_s : ∀ᶠ ξ in l, ξ ∈ s := by
    dsimp only [l, s]; by_cases hd : dir = 1 <;> simp only [hd, ↓reduceIte]
    exacts [eventually_ge_atTop 0, eventually_le_atBot 0]
  have hconst : ∀ ξ ∈ s,
      psi1Full z₁ lam d (γ ξ 0) (γ ξ 2) (γ ξ 3) = psi1Full z₁ lam d (x₀ 0) (x₀ 2) (x₀ 3) ∧
      psi2Full z₂ lam d (γ ξ 0) (γ ξ 2) (γ ξ 3) = psi2Full z₂ lam d (x₀ 0) (x₀ 2) (x₀ 3) ∧
      energyFull lam Q d (γ ξ 0) (γ ξ 1) (γ ξ 2) (γ ξ 3) =
        energyFull lam Q d (x₀ 0) (x₀ 1) (x₀ 2) (x₀ 3) ∧
      γ ξ 4 = x₀ 4 ∧ γ ξ 5 = x₀ 5 ∧ γ ξ 6 = x₀ 6 := fun ξ hξ ↦ by
    simpa only [hγ0] using limitingFast_firstIntegrals_constOn hs_conv (fun r hr ↦ (hγ r hr).1)
      (fun r hr ↦ (hγ r hr).2.1.ne') (fun r hr ↦ (hγ r hr).2.2.1.ne')
      (fun r hr ↦ (hγ r hr).2.2.2.ne') hξ h0s
  have ht_k : ∀ k : Fin 7, Tendsto (fun ξ ↦ γ ξ k) l (nhds (pStar k)) :=
    fun k ↦ (continuous_apply k).continuousAt.tendsto.comp htend
  have htD : Tendsto (fun ξ ↦ 1 - d * γ ξ 2 - lam * d * γ ξ 3) l
      (nhds (1 - d * pStar 2 - lam * d * pStar 3)) :=
    (tendsto_const_nhds.sub ((ht_k 2).const_mul d)).sub ((ht_k 3).const_mul (lam * d))
  have ht_mu : ∀ α : ℝ, Tendsto (fun ξ ↦ muHS d (lam * d) (α * d) (γ ξ 2) (γ ξ 3)) l
      (nhds (muHS d (lam * d) (α * d) (pStar 2) (pStar 3))) := fun α ↦ by
    simp only [muHS_def]
    exact ((Real.continuousAt_log hD.ne').tendsto.comp htD).neg.add
      ((((ht_k 2).add (ht_k 3)).const_mul (α * d)).div htD hD.ne')
  have huniq : ∀ {y c : ℝ} {f : ℝ → ℝ},
      Tendsto f l (nhds y) → (∀ ξ ∈ s, f ξ = c) → y = c := fun ht hc ↦
    tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev_s.mono fun _ h ↦ (hc _ h).symm))
  have ht1 : Tendsto (fun ξ ↦ psi1Full z₁ lam d (γ ξ 0) (γ ξ 2) (γ ξ 3)) l
      (nhds (psi1Full z₁ lam d (pStar 0) (pStar 2) (pStar 3))) := by
    simpa only [psi1Full_def, one_mul, Function.comp_def] using
      (((ht_k 0).const_mul z₁).add
        ((Real.continuousAt_log hc₁.ne').tendsto.comp (ht_k 2))).add (ht_mu 1)
  have ht2 : Tendsto (fun ξ ↦ psi2Full z₂ lam d (γ ξ 0) (γ ξ 2) (γ ξ 3)) l
      (nhds (psi2Full z₂ lam d (pStar 0) (pStar 2) (pStar 3))) := by
    simpa only [psi2Full_def, Function.comp_def] using
      (((ht_k 0).const_mul z₂).add
        ((Real.continuousAt_log hc₂.ne').tendsto.comp (ht_k 3))).add (ht_mu lam)
  have htE : Tendsto (fun ξ ↦ energyFull lam Q d (γ ξ 0) (γ ξ 1) (γ ξ 2) (γ ξ 3)) l
      (nhds (energyFull lam Q d (pStar 0) 0 (pStar 2) (pStar 3))) := by
    rw [← hp1]; simp only [energyFull_def]
    exact ((((ht_k 2).add (ht_k 3)).div htD hD.ne').sub
      (((ht_k 1).pow 2).div_const 2)).sub ((ht_k 0).const_mul Q)
  refine ⟨huniq ht1 (fun _ h ↦ (hconst _ h).1),
    huniq ht2 (fun _ h ↦ (hconst _ h).2.1),
    (mem_slowManifold_iff.mp hpZ).2,
    (huniq htE (fun _ h ↦ (hconst _ h).2.2.1)).symm,
    huniq (ht_k 4) (fun _ h ↦ (hconst _ h).2.2.2.1),
    huniq (ht_k 5) (fun _ h ↦ (hconst _ h).2.2.2.2.1),
    huniq (ht_k 6) (fun _ h ↦ (hconst _ h).2.2.2.2.2)⟩

private lemma exists_clamped_conc_ode (z₁ z₂ lam m₁ M₁ m₂ M₂ d φStar c₁s c₂s : ℝ) :
    ∃ C : ℝ → ℝ × ℝ, C φStar = (c₁s, c₂s) ∧
      (∀ φ, HasDerivAt C
        (-f1 z₁ z₂ lam (max m₁ (min M₁ (C φ).1)) (max m₂ (min M₂ (C φ).2)) d,
         -f2 z₁ z₂ lam (max m₁ (min M₁ (C φ).1)) (max m₂ (min M₂ (C φ).2)) d) φ) ∧
      ∀ a b, a ≤ φStar → φStar ≤ b →
        (∀ φ ∈ Icc a b, m₁ ≤ (C φ).1 ∧ (C φ).1 ≤ M₁ ∧ m₂ ≤ (C φ).2 ∧ (C φ).2 ≤ M₂) →
        ∀ φ ∈ Icc a b,
          HasDerivAt (fun s ↦ (C s).1) (-f1 z₁ z₂ lam (C φ).1 (C φ).2 d) φ ∧
          HasDerivAt (fun s ↦ (C s).2) (-f2 z₁ z₂ lam (C φ).1 (C φ).2 d) φ := by
  let cl₁ : ℝ × ℝ → ℝ := fun p ↦ max m₁ (min M₁ p.1)
  let cl₂ : ℝ × ℝ → ℝ := fun p ↦ max m₂ (min M₂ p.2)
  let v : ℝ × ℝ → ℝ × ℝ :=
    fun p ↦ (-f1 z₁ z₂ lam (cl₁ p) (cl₂ p) d, -f2 z₁ z₂ lam (cl₁ p) (cl₂ p) d)
  let box : Set (ℝ × ℝ) := Icc (min m₁ M₁) (max m₁ M₁) ×ˢ Icc (min m₂ M₂) (max m₂ M₂)
  have hcl_mem : ∀ p, (cl₁ p, cl₂ p) ∈ box := fun _ ↦
    ⟨⟨(min_le_left _ _).trans (le_max_left _ _),
      max_le (le_max_left _ _) ((min_le_left _ _).trans (le_max_right _ _))⟩,
     ⟨(min_le_left _ _).trans (le_max_left _ _),
      max_le (le_max_left _ _) ((min_le_left _ _).trans (le_max_right _ _))⟩⟩
  have hcl_lip : LipschitzWith 1 (fun p : ℝ × ℝ ↦ (cl₁ p, cl₂ p)) := by
    simpa only [max_self] using
      (((LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).const_min M₁).const_max m₁).prodMk
        (((LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).const_min M₂).const_max m₂)
  let Fpoly : ℝ × ℝ → ℝ × ℝ := fun q ↦ (-f1 z₁ z₂ lam q.1 q.2 d, -f2 z₁ z₂ lam q.1 q.2 d)
  have hF_diff : ContDiff ℝ 1 Fpoly := by
    rw [show Fpoly = fun q : ℝ × ℝ ↦
      (-(z₁ * q.1 - (2 * z₁ * q.1 + (1 + lam) * z₂ * q.2) * q.1 * d +
          (q.1 + lam ^ 2 * q.2) * (z₁ * q.1 + z₂ * q.2) * q.1 * d ^ 2),
       -(z₂ * q.2 - (2 * lam * z₂ * q.2 + (1 + lam) * z₁ * q.1) * q.2 * d +
          (q.1 + lam ^ 2 * q.2) * (z₁ * q.1 + z₂ * q.2) * q.2 * d ^ 2)) by
      ext q <;> simp [Fpoly, f1_def, f2_def]]
    fun_prop
  obtain ⟨K, hK_lip⟩ := hF_diff.contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc) (s := box)
  have hv_lip : LipschitzWith K v := LipschitzWith.of_dist_le_mul fun p q ↦
    (hK_lip.dist_le_mul _ (hcl_mem p) _ (hcl_mem q)).trans
      (by simpa using mul_le_mul_of_nonneg_left (hcl_lip.dist_le_mul p q) K.2)
  let C : ℝ → ℝ × ℝ := fun φ ↦ ODE.globalSolution v hv_lip (c₁s, c₂s) (φ - φStar)
  have hC_deriv : ∀ φ, HasDerivAt C (v (C φ)) φ := fun φ ↦ by
    simpa only [C, Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (ODE.hasDerivAt_globalSolution v hv_lip (c₁s, c₂s) (φ - φStar)).hasFDerivAt.comp_hasDerivAt φ
        ((hasDerivAt_id' φ).sub_const φStar)
  refine ⟨C, by simp [C], hC_deriv, fun a b _ _ hbox φ hφ ↦ ?_⟩
  obtain ⟨hm1, hM1, hm2, hM2⟩ := hbox φ hφ
  have hcl_eq : cl₁ (C φ) = (C φ).1 ∧ cl₂ (C φ) = (C φ).2 :=
    ⟨by simp [cl₁, min_eq_right hM1, max_eq_right hm1],
     by simp [cl₂, min_eq_right hM2, max_eq_right hm2]⟩
  exact ⟨hcl_eq.1 ▸ hcl_eq.2 ▸ (hC_deriv φ).fst, hcl_eq.1 ▸ hcl_eq.2 ▸ (hC_deriv φ).snd⟩

private lemma quadratic_sandwich_of_deriv2 {W W' W'' : ℝ → ℝ} {φB φStar mω Mω x : ℝ}
    (hI_deriv : ∀ φ ∈ uIcc φB φStar, HasDerivAt W (W' φ) φ ∧ HasDerivAt W' (W'' φ) φ)
    (hW0 : W φStar = 0) (hW'0 : W' φStar = 0) (hmω : 0 < mω) (hMω : 0 < Mω)
    (hW''_ge : ∀ φ ∈ uIcc φB φStar, mω ≤ W'' φ) (hW''_le : ∀ φ ∈ uIcc φB φStar, W'' φ ≤ Mω)
    (hx : x ∈ uIcc φB φStar) (hx_ne : x ≠ φStar) :
    0 < W x ∧ Real.sqrt (2 * W x) ≤ Real.sqrt Mω * |x - φStar| := by
  have hsub : uIcc x φStar ⊆ uIcc φB φStar := uIcc_subset_uIcc hx right_mem_uIcc
  have hstep : ∀ {F F' F'' : ℝ → ℝ},
      (∀ s ∈ uIcc x φStar, HasDerivAt F (F' s) s ∧ HasDerivAt F' (F'' s) s ∧ 0 ≤ F'' s) →
      F φStar = 0 → F' φStar = 0 → 0 ≤ F x := fun {F F' F''} hF hF0 hF'0 ↦ by
    have hm1 : MonotoneOn F' (uIcc x φStar) := monotoneOn_of_hasDerivWithinAt_nonneg
      (convex_uIcc x φStar) (fun r hr ↦ (hF r hr).2.1.continuousAt.continuousWithinAt)
      (fun r hr ↦ (hF r (interior_subset hr)).2.1.hasDerivWithinAt)
      (fun r hr ↦ (hF r (interior_subset hr)).2.2)
    rcases hx_ne.lt_or_gt with hlt | hgt
    · have ha0 : AntitoneOn F (Icc x φStar) := antitoneOn_of_hasDerivWithinAt_nonpos
        (convex_Icc x φStar)
        (fun r hr ↦ (hF r (uIcc_of_le hlt.le ▸ hr)).1.continuousAt.continuousWithinAt)
        (fun r hr ↦ (hF r (uIcc_of_le hlt.le ▸ interior_subset hr)).1.hasDerivWithinAt)
        (fun r hr ↦ by
          have hr' : r ∈ uIcc x φStar := uIcc_of_le hlt.le ▸ interior_subset hr
          simpa [hF'0] using hm1 hr' right_mem_uIcc (interior_subset hr).2)
      simpa [hF0] using ha0 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    · have hm0 : MonotoneOn F (Icc φStar x) := monotoneOn_of_hasDerivWithinAt_nonneg
        (convex_Icc φStar x)
        (fun r hr ↦ (hF r (uIcc_of_ge hgt.le ▸ hr)).1.continuousAt.continuousWithinAt)
        (fun r hr ↦ (hF r (uIcc_of_ge hgt.le ▸ interior_subset hr)).1.hasDerivWithinAt)
        (fun r hr ↦ by
          have hr' : r ∈ uIcc x φStar := uIcc_of_ge hgt.le ▸ interior_subset hr
          simpa [hF'0] using hm1 right_mem_uIcc hr' (interior_subset hr).1)
      simpa [hF0] using hm0 ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
  have hqd : ∀ c s, HasDerivAt (fun r ↦ c / 2 * (r - φStar) ^ 2) (c * (s - φStar)) s :=
    fun c s ↦ ((((hasDerivAt_id' s).sub_const φStar).pow 2).const_mul (c / 2)).congr_deriv (by ring)
  have hld : ∀ c s, HasDerivAt (fun r ↦ c * (r - φStar)) c s :=
    fun c s ↦ (((hasDerivAt_id' s).sub_const φStar).const_mul c).congr_deriv (by ring)
  have hlo : 0 ≤ W x - mω / 2 * (x - φStar) ^ 2 :=
    hstep (fun s hs ↦ ⟨(hI_deriv s (hsub hs)).1.fun_sub (hqd mω s),
      (hI_deriv s (hsub hs)).2.fun_sub (hld mω s), sub_nonneg.mpr (hW''_ge s (hsub hs))⟩)
      (by simp [hW0]) (by simp [hW'0])
  have hup : 0 ≤ Mω / 2 * (x - φStar) ^ 2 - W x :=
    hstep (fun s hs ↦ ⟨(hqd Mω s).fun_sub (hI_deriv s (hsub hs)).1,
      (hld Mω s).fun_sub (hI_deriv s (hsub hs)).2, sub_nonneg.mpr (hW''_le s (hsub hs))⟩)
      (by simp [hW0]) (by simp [hW'0])
  have hsq_pos : 0 < mω / 2 * (x - φStar) ^ 2 :=
    mul_pos (half_pos hmω) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx_ne))
  refine ⟨by linarith, ?_⟩
  calc Real.sqrt (2 * W x) ≤ Real.sqrt (Mω * (x - φStar) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt Mω * |x - φStar| := by rw [Real.sqrt_mul hMω.le, Real.sqrt_sq_eq_abs]

private lemma exists_quadrature_heteroclinic {W W' W'' : ℝ → ℝ} {φB φStar dir mω : ℝ}
    (hI_deriv : ∀ φ ∈ uIcc φB φStar, HasDerivAt W (W' φ) φ ∧ HasDerivAt W' (W'' φ) φ)
    (hW''_cont : ContinuousOn W'' (uIcc φB φStar))
    (hW0 : W φStar = 0) (hW'0 : W' φStar = 0) (hmω : 0 < mω)
    (hW''_ge : ∀ φ ∈ uIcc φB φStar, mω ≤ W'' φ) (hne : φB ≠ φStar) (hdir : dir = 1 ∨ dir = -1) :
    ∃ φ : ℝ → ℝ, φ 0 = φB ∧
      (∀ ξ, (if dir = 1 then 0 ≤ ξ else ξ ≤ 0) →
        φ ξ ∈ uIcc φB φStar ∧ φ ξ ≠ φStar ∧
        HasDerivAt φ (dir * Real.sign (φStar - φB) * Real.sqrt (2 * W (φ ξ))) ξ) ∧
      Tendsto φ (if dir = 1 then atTop else atBot) (nhds φStar) := by
  obtain ⟨xMax, hxMax_mem, hxMax_le⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hW''_cont
  set Mω : ℝ := W'' xMax
  have hMω_pos : 0 < Mω := lt_of_lt_of_le hmω (hW''_ge xMax hxMax_mem)
  have hsq_pos : 0 < Real.sqrt Mω := Real.sqrt_pos.mpr hMω_pos
  have hW_bounds : ∀ x ∈ uIcc φB φStar, x ≠ φStar →
      0 < W x ∧ Real.sqrt (2 * W x) ≤ Real.sqrt Mω * |x - φStar| :=
    fun x hx hx_ne ↦ quadratic_sandwich_of_deriv2 hI_deriv hW0 hW'0 hmω hMω_pos hW''_ge
      (fun y hy ↦ hxMax_le hy) hx hx_ne
  set L : ℝ := |φStar - φB|
  have hL_pos : 0 < L := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  set σ : ℝ := Real.sign (φStar - φB)
  have hσ_abs : σ * (φStar - φB) = L ∧ σ ^ 2 = 1 ∧ |σ| = 1 := by
    dsimp only [σ, L]; rcases (sub_ne_zero.mpr hne.symm).lt_or_gt with hlt | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; norm_num
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; norm_num
  let xMap : ℝ → ℝ := fun s ↦ φB + σ * s
  have hx_end : xMap L = φStar := by
    dsimp only [xMap]; rw [← hσ_abs.1]; linear_combination (φStar - φB) * hσ_abs.2.1
  have hx_mem : ∀ s ∈ Ico 0 L, xMap s ∈ uIcc φB φStar ∧ xMap s ≠ φStar ∧ |xMap s - φStar| = L - s :=
    fun s hs ↦ by
      have habs : |xMap s - φStar| = L - s := by
        rw [show xMap s - φStar = -σ * (L - s) by rw [← hx_end]; dsimp only [xMap]; ring,
          abs_mul, abs_neg, hσ_abs.2.2, one_mul, abs_of_pos (sub_pos.mpr hs.2)]
      have hu : xMap s ∈ uIcc φB φStar := by
        rw [← hx_end, show φB = xMap 0 by simp [xMap],
          show xMap s = (1 - s / L) • xMap 0 + (s / L) • xMap L by
            dsimp only [xMap, smul_eq_mul]; field_simp [hL_pos.ne']; ring]
        exact (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
          (by linarith [div_le_one_of_le₀ hs.2.le hL_pos.le]) (div_nonneg hs.1 hL_pos.le) (by ring)
      exact ⟨hu, sub_ne_zero.mp (abs_pos.mp (habs ▸ sub_pos.mpr hs.2)), habs⟩
  let g : ℝ → ℝ := fun s ↦ (Real.sqrt (2 * W (xMap s)))⁻¹
  have hg_pos : ∀ s ∈ Ico 0 L, 0 < g s := fun s hs ↦
    inv_pos.mpr (Real.sqrt_pos.mpr
      (by linarith [(hW_bounds _ (hx_mem s hs).1 (hx_mem s hs).2.1).1]))
  have hg_cont : ContinuousOn g (Ico 0 L) :=
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul ((ContinuousOn.comp
      (fun y hy ↦ (hI_deriv y hy).1.continuousAt.continuousWithinAt)
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun s hs ↦ (hx_mem s hs).1)))).inv₀ fun s hs ↦
      (Real.sqrt_pos.mpr (by
        change 0 < 2 * W (xMap s)
        linarith [(hW_bounds _ (hx_mem s hs).1 (hx_mem s hs).2.1).1])).ne'
  let Tmap : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  have hT0 : Tmap 0 = 0 := intervalIntegral.integral_same
  have hT_int : ∀ s ∈ Ico 0 L, IntervalIntegrable g volume 0 s := fun s hs ↦
    (hg_cont.mono (by
      rw [uIcc_of_le hs.1]; exact fun r hr ↦ ⟨hr.1, hr.2.trans_lt hs.2⟩)).intervalIntegrable
  have hT_str_pos : ∀ s ∈ Ioo 0 L, HasStrictDerivAt Tmap (g s) s := fun s hs ↦
    intervalIntegral.integral_hasStrictDerivAt_right (hT_int s ⟨hs.1.le, hs.2⟩)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg_cont.mono Ioo_subset_Ico_self) s hs)
      (hg_cont.continuousAt (Ico_mem_nhds hs.1 hs.2))
  have hT_deriv0 : HasDerivWithinAt Tmap (g 0) (Ici 0) 0 :=
    intervalIntegral.integral_hasDerivWithinAt_right (s := Ici 0) (t := Ioi 0)
      IntervalIntegrable.refl
      ((hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ico 0).filter_mono
        (nhdsWithin_le_iff.mpr (Ico_mem_nhdsGT hL_pos)))
      ((hg_cont 0 ⟨le_rfl, hL_pos⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGT hL_pos))
  have hT_cont : ContinuousOn Tmap (Ico 0 L) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · exact hT_deriv0.continuousWithinAt.mono Ico_subset_Ici_self
    · exact (hT_str_pos s ⟨hpos, hs.2⟩).hasDerivAt.continuousAt.continuousWithinAt
  have hT_mono : StrictMonoOn Tmap (Ico 0 L) := strictMonoOn_of_hasDerivWithinAt_pos
    (convex_Ico 0 L) hT_cont
    (fun s hs ↦ (hT_str_pos s (by rwa [interior_Ico] at hs)).hasDerivAt.hasDerivWithinAt)
    (fun s hs ↦ by rw [interior_Ico] at hs; exact hg_pos s ⟨hs.1.le, hs.2⟩)
  have hT_top : Tendsto Tmap (𝓝[<] L) atTop := by
    rw [tendsto_atTop]; intro B
    have hs_B_lt : max 0 (L - L * Real.exp (-Real.sqrt Mω * max B 0)) < L :=
      max_lt hL_pos (sub_lt_self L (mul_pos hL_pos (Real.exp_pos _)))
    filter_upwards [Ioo_mem_nhdsLT hs_B_lt] with s hs
    have hs_mem : s ∈ Ico 0 L := ⟨(le_max_left _ _).trans hs.1.le, hs.2⟩
    have hcont_lo : ContinuousOn (fun r ↦ (Real.sqrt Mω * (L - r))⁻¹) (uIcc 0 s) :=
      ContinuousOn.inv₀ (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        fun r hr ↦ by
          rw [uIcc_of_le hs_mem.1] at hr
          exact mul_ne_zero hsq_pos.ne' (by linarith [hr.2, hs.2])
    have hint_lo : ∫ r in (0 : ℝ)..s, (Real.sqrt Mω * (L - r))⁻¹ =
        (Real.sqrt Mω)⁻¹ * Real.log (L / (L - s)) := by
      have hd_prim : ∀ r ∈ uIcc 0 s,
          HasDerivAt (fun u ↦ -(Real.sqrt Mω)⁻¹ * Real.log (L - u))
            ((Real.sqrt Mω * (L - r))⁻¹) r := fun r hr ↦ by
        rw [uIcc_of_le hs_mem.1] at hr; have hLr : 0 < L - r := by linarith [hr.2, hs.2]
        exact ((((hasDerivAt_const r L).fun_sub (hasDerivAt_id' r)).log hLr.ne').const_mul
          (-(Real.sqrt Mω)⁻¹)).congr_deriv (by field_simp [hLr.ne', hsq_pos.ne']; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prim hcont_lo.intervalIntegrable,
        sub_zero, Real.log_div hL_pos.ne' (sub_pos.mpr hs.2).ne']; ring
    have hmono_int := intervalIntegral.integral_mono_on hs_mem.1 hcont_lo.intervalIntegrable
      (hT_int s hs_mem) fun r hr ↦ by
        have hr_mem : r ∈ Ico 0 L := ⟨hr.1, hr.2.trans_lt hs.2⟩
        have hb := hW_bounds _ (hx_mem r hr_mem).1 (hx_mem r hr_mem).2.1
        rw [(hx_mem r hr_mem).2.2] at hb
        exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith [hb.1])) hb.2
    have hgt_exp : L - L * Real.exp (-Real.sqrt Mω * max B 0) < s :=
      lt_of_le_of_lt (le_max_right _ _) hs.1
    have hdiv_gt : Real.exp (Real.sqrt Mω * max B 0) ≤ L / (L - s) := by
      rw [le_div_iff₀ (sub_pos.mpr hs.2)]
      calc Real.exp (Real.sqrt Mω * max B 0) * (L - s)
          ≤ Real.exp (Real.sqrt Mω * max B 0) * (L * Real.exp (-Real.sqrt Mω * max B 0)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = L * (Real.exp (Real.sqrt Mω * max B 0) *
              Real.exp (-(Real.sqrt Mω * max B 0))) := by rw [neg_mul]; ring
        _ = L := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hB_le : max B 0 ≤ (Real.sqrt Mω)⁻¹ * Real.log (L / (L - s)) :=
      (by rw [Real.log_exp]; field_simp [hsq_pos.ne'] :
        max B 0 = (Real.sqrt Mω)⁻¹ * Real.log (Real.exp (Real.sqrt Mω * max B 0))) ▸
        mul_le_mul_of_nonneg_left (Real.log_le_log (Real.exp_pos _) hdiv_gt)
          (inv_nonneg.mpr hsq_pos.le)
    exact (le_max_left B 0).trans (hB_le.trans (hint_lo ▸ hmono_int))
  have himg : Tmap '' Ico 0 L = Ici 0 := by
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩; rcases eq_or_lt_of_le hs.1 with rfl | hpos
      · simp [hT0]
      · exact hT0 ▸ (hT_mono ⟨le_rfl, hL_pos⟩ hs hpos).le
    · simpa only [hT0] using isPreconnected_Ico.intermediate_value_Ici (a := (0 : ℝ)) (l := 𝓝[<] L)
        ⟨le_rfl, hL_pos⟩
        (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hL_pos) fun r hr ↦ ⟨hr.1.le, hr.2⟩))
        hT_cont hT_top
  let iso : Ico (0 : ℝ) L ≃o Ici (0 : ℝ) :=
    (hT_mono.orderIso Tmap (Ico 0 L)).trans (Set.orderIsoOfEq _ _ himg)
  let sInv : ℝ → ℝ := fun τ ↦ (iso.symm ⟨max τ 0, le_max_right τ 0⟩ : ℝ)
  have hsInv0 : sInv 0 = 0 := by
    have h0 : iso ⟨0, ⟨le_rfl, hL_pos⟩⟩ = ⟨0, le_rfl⟩ := Subtype.ext hT0
    simp only [sInv, max_self]; exact congrArg Subtype.val (iso.symm_apply_eq.mpr h0.symm)
  have hsInv_mem : ∀ τ ≥ 0, sInv τ ∈ Ico 0 L ∧ Tmap (sInv τ) = τ := fun τ hτ ↦
    ⟨(iso.symm ⟨max τ 0, le_max_right τ 0⟩).2,
     (show Tmap (sInv τ) = max τ 0 from
       congrArg Subtype.val (iso.apply_symm_apply ⟨max τ 0, le_max_right τ 0⟩)).trans
       (max_eq_left hτ)⟩
  have hsInv_cont : Continuous sInv :=
    continuous_subtype_val.comp
      (iso.symm.continuous.comp ((continuous_id.max continuous_const).subtype_mk _))
  have hsInv_pos : ∀ τ > 0, 0 < sInv τ := fun τ hτ ↦ by
    by_contra hle; have heq0 : sInv τ = 0 := le_antisymm (not_lt.mp hle) (hsInv_mem τ hτ.le).1.1
    have := (hsInv_mem τ hτ.le).2; rw [heq0, hT0] at this; linarith
  have hsInv_deriv_pos : ∀ τ > 0, HasDerivAt sInv ((g (sInv τ))⁻¹) τ := fun τ hτ ↦
    (hT_str_pos (sInv τ) ⟨hsInv_pos τ hτ, (hsInv_mem τ hτ.le).1.2⟩).hasDerivAt.of_local_left_inverse
      hsInv_cont.continuousAt (hg_pos _ (hsInv_mem τ hτ.le).1).ne'
      (Filter.eventually_of_mem (Ioi_mem_nhds hτ) fun y hy ↦ (hsInv_mem y (le_of_lt hy)).2)
  have hsInv_deriv_0 : HasDerivWithinAt sInv ((g 0)⁻¹) (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hne_ev : ∀ᶠ τ in 𝓝[Ici (0 : ℝ) \ {0}] 0, 0 < τ ∧ 0 < sInv τ := by
      filter_upwards [self_mem_nhdsWithin] with τ ⟨hτ0, hτ_ne⟩
      have hpos := lt_of_le_of_ne hτ0 (Ne.symm hτ_ne); exact ⟨hpos, hsInv_pos τ hpos⟩
    have hst : Tendsto sInv (𝓝[Ici (0 : ℝ) \ {0}] 0) (𝓝[Ici (0 : ℝ) \ {0}] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have hc := hsInv_cont.continuousWithinAt (s := Ici (0 : ℝ) \ {0}) (x := 0)
        rwa [ContinuousWithinAt, hsInv0] at hc, hne_ev.mono fun τ hτ ↦ ⟨hτ.2.le, hτ.2.ne'⟩⟩
    exact (((hasDerivWithinAt_iff_tendsto_slope.mp hT_deriv0).comp hst).inv₀
      (hg_pos 0 ⟨le_rfl, hL_pos⟩).ne').congr' (hne_ev.mono fun τ ⟨hτ_pos, _⟩ ↦ by
        simp only [Function.comp_apply, slope_def_field, hsInv0, hT0, sub_zero,
          (hsInv_mem τ hτ_pos.le).2, inv_div])
  let sExt : ℝ → ℝ := fun τ ↦ if 0 ≤ τ then sInv τ else (g 0)⁻¹ * τ
  have hsExt_deriv : ∀ τ ≥ 0, HasDerivAt sExt (Real.sqrt (2 * W (xMap (sExt τ)))) τ := by
    intro τ hτ; rw [show Real.sqrt (2 * W (xMap (sExt τ))) = (g (sExt τ))⁻¹ by simp [sExt, hτ, g]]
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · have hR : HasDerivWithinAt sExt (g 0)⁻¹ (Ici 0) 0 :=
        hsInv_deriv_0.congr (fun y (hy : 0 ≤ y) ↦ by simp only [sExt, hy, ↓reduceIte])
          (by simp only [sExt, le_rfl, ↓reduceIte])
      have hL : HasDerivWithinAt sExt (g 0)⁻¹ (Iic 0) 0 :=
        (by simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (g 0)⁻¹).hasDerivWithinAt :
          HasDerivWithinAt (fun y : ℝ ↦ (g 0)⁻¹ * y) ((g 0)⁻¹) (Iic 0) 0).congr
          (fun y (hy : y ≤ 0) ↦ by
            rcases hy.lt_or_eq with hlt | rfl
            · simp only [sExt, not_le.mpr hlt, ↓reduceIte]
            · simp only [sExt, le_rfl, ↓reduceIte, hsInv0, mul_zero])
          (by simp only [sExt, le_rfl, ↓reduceIte, hsInv0, mul_zero])
      have hun := hR.union hL
      rw [show Ici (0 : ℝ) ∪ Iic 0 = univ from eq_univ_of_forall fun y ↦ le_total 0 y,
        hasDerivWithinAt_univ] at hun
      simpa only [sExt, le_rfl, ↓reduceIte, hsInv0] using hun
    · simpa only [sExt, hτ, ↓reduceIte] using (hsInv_deriv_pos τ hτ_pos).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hτ_pos) fun y hy ↦ by
          simp only [le_of_lt hy, ↓reduceIte])
  have hsExt_lim : Tendsto sExt atTop (nhds L) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let s₀ : ℝ := max 0 (L - ε / 2)
    have hs₀_mem : s₀ ∈ Ico 0 L := ⟨le_max_left _ _, max_lt hL_pos (by linarith)⟩
    refine ⟨max 1 (Tmap s₀), fun τ hτ ↦ ?_⟩
    have hτ0 : 0 ≤ τ := by linarith [le_max_left 1 (Tmap s₀)]
    have hmem := hsInv_mem τ hτ0
    have hge_s₀ : s₀ ≤ sInv τ := by
      by_contra hlt; have := hT_mono hmem.1 hs₀_mem (not_le.mp hlt)
      linarith [hmem.2, le_max_right 1 (Tmap s₀)]
    rw [Real.dist_eq, show sExt τ = sInv τ by simp [sExt, hτ0], abs_of_neg (sub_neg.mpr hmem.1.2)]
    linarith [le_max_right 0 (L - ε / 2)]
  refine ⟨fun ξ ↦ xMap (sExt (dir * ξ)), by simp [xMap, sExt, hsInv0], ?_, ?_⟩
  · intro ξ hξ
    have hdir_ξ : 0 ≤ dir * ξ := by
      rcases hdir with rfl | rfl
      · simpa using hξ
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hξ; linarith
    have hs_eq : sExt (dir * ξ) = sInv (dir * ξ) := by simp [sExt, hdir_ξ]
    have hx := hx_mem (sInv (dir * ξ)) (hsInv_mem (dir * ξ) hdir_ξ).1
    refine ⟨by simpa only [hs_eq] using hx.1, by simpa only [hs_eq] using hx.2.1, ?_⟩
    exact ((((hsExt_deriv (dir * ξ) hdir_ξ).comp ξ
      ((hasDerivAt_id' ξ).const_mul dir)).const_mul σ).const_add φB).congr_deriv
      (by dsimp only [σ]; ring)
  · have ht_x : Tendsto (fun τ ↦ xMap (sExt τ)) atTop (nhds φStar) :=
      hx_end ▸ (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
        hsExt_lim
    rcases hdir with rfl | rfl
    · simpa using ht_x
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      have hneg : (fun ξ : ℝ ↦ xMap (sExt (-1 * ξ))) = fun ξ ↦ xMap (sExt (-ξ)) := by ext ξ; simp
      rw [hneg]; exact ht_x.comp tendsto_neg_atBot_atTop

private lemma conc_ode_psi_const {z₁ z₂ lam d a b : ℝ} {C : ℝ → ℝ × ℝ} (hab : a ≤ b)
    (hC : ∀ φ ∈ Icc a b,
      HasDerivAt (fun s ↦ (C s).1) (-f1 z₁ z₂ lam (C φ).1 (C φ).2 d) φ ∧
      HasDerivAt (fun s ↦ (C s).2) (-f2 z₁ z₂ lam (C φ).1 (C φ).2 d) φ ∧
      0 < (C φ).1 ∧ 0 < (C φ).2 ∧ 0 < 1 - d * (C φ).1 - lam * d * (C φ).2) :
    ∀ φ ∈ Icc a b,
      psi1Full z₁ lam d φ (C φ).1 (C φ).2 = psi1Full z₁ lam d b (C b).1 (C b).2 ∧
      psi2Full z₂ lam d φ (C φ).1 (C φ).2 = psi2Full z₂ lam d b (C b).1 (C b).2 := by
  have hd_zero : ∀ φ ∈ Icc a b,
      HasDerivAt (fun s ↦ psi1Full z₁ lam d s (C s).1 (C s).2) 0 φ ∧
      HasDerivAt (fun s ↦ psi2Full z₂ lam d s (C s).1 (C s).2) 0 φ := fun φ hφ ↦ by
    obtain ⟨hc1, hc2, hp1, hp2, hDpos⟩ := hC φ hφ
    have hD : HasDerivAt (fun s ↦ 1 - d * (C s).1 - lam * d * (C s).2)
        (d * f1 z₁ z₂ lam (C φ).1 (C φ).2 d + lam * d * f2 z₁ z₂ lam (C φ).1 (C φ).2 d) φ :=
      (((hasDerivAt_const φ (1 : ℝ)).fun_sub (hc1.const_mul d)).fun_sub
        (hc2.const_mul (lam * d))).congr_deriv (by ring)
    set D := 1 - d * (C φ).1 - lam * d * (C φ).2 with hD_def
    refine ⟨?_, ?_⟩
    · rw [show (fun s ↦ psi1Full z₁ lam d s (C s).1 (C s).2) = fun s ↦ z₁ * s + Real.log (C s).1 +
          (-Real.log (1 - d * (C s).1 - lam * d * (C s).2) +
            d * ((C s).1 + (C s).2) / (1 - d * (C s).1 - lam * d * (C s).2)) by
        ext s; rw [psi1Full_def, muHS_def]]
      exact ((((hasDerivAt_id' φ).const_mul z₁).fun_add (hc1.log hp1.ne')).fun_add
        ((hD.log hDpos.ne').fun_neg.fun_add
          (((hc1.fun_add hc2).const_mul d).fun_div hD hDpos.ne'))).congr_deriv
        (by
          rw [f1_def, f2_def, ← hD_def]; field_simp [hp1.ne', hDpos.ne', pow_ne_zero 2 hDpos.ne']
          rw [hD_def]; ring)
    · rw [show (fun s ↦ psi2Full z₂ lam d s (C s).1 (C s).2) = fun s ↦ z₂ * s + Real.log (C s).2 +
          (-Real.log (1 - d * (C s).1 - lam * d * (C s).2) +
            lam * d * ((C s).1 + (C s).2) / (1 - d * (C s).1 - lam * d * (C s).2)) by
        ext s; rw [psi2Full_def, muHS_def]]
      exact ((((hasDerivAt_id' φ).const_mul z₂).fun_add (hc2.log hp2.ne')).fun_add
        ((hD.log hDpos.ne').fun_neg.fun_add
          (((hc1.fun_add hc2).const_mul (lam * d)).fun_div hD hDpos.ne'))).congr_deriv
        (by
          rw [f1_def, f2_def, ← hD_def]; field_simp [hp2.ne', hDpos.ne', pow_ne_zero 2 hDpos.ne']
          rw [hD_def]; ring)
  have hzero_eq : ∀ {F : ℝ → ℝ} {φ : ℝ}, φ ∈ Icc a b →
      (∀ s ∈ Icc a b, HasDerivAt F 0 s) → F φ = F b := fun {F φ} hφ hF ↦ by
    rcases eq_or_lt_of_le hφ.2 with rfl | hlt
    · rfl
    · obtain ⟨_, _, hsl⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hlt
        (fun s hs ↦ (hF s (Icc_subset_Icc_left hφ.1 hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ hF s (Icc_subset_Icc_left hφ.1 (Ioo_subset_Icc_self hs)))
      linarith [(div_eq_zero_iff.mp hsl.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]
  exact fun φ hφ ↦
    ⟨hzero_eq hφ fun s hs ↦ (hd_zero s hs).1, hzero_eq hφ fun s hs ↦ (hd_zero s hs).2⟩

private lemma muMap_injective_near_zero {lam c₁B0 c₂B0 : ℝ} (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0) :
    ∃ r_inj > 0, ∀ d c₁ c₂ c₁' c₂' : ℝ,
      |d| < r_inj → dist (c₁, c₂) (c₁B0, c₂B0) < r_inj → dist (c₁', c₂') (c₁B0, c₂B0) < r_inj →
      Real.log c₁ + muHS d (lam * d) (1 * d) c₁ c₂ =
        Real.log c₁' + muHS d (lam * d) (1 * d) c₁' c₂' →
      Real.log c₂ + muHS d (lam * d) (lam * d) c₁ c₂ =
        Real.log c₂' + muHS d (lam * d) (lam * d) c₁' c₂' →
      (c₁, c₂) = (c₁', c₂') := by
  let muMap : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p ↦
    (p.1, (Real.log p.2.1 + muHS p.1 (lam * p.1) (1 * p.1) p.2.1 p.2.2,
           Real.log p.2.2 + muHS p.1 (lam * p.1) (lam * p.1) p.2.1 p.2.2))
  let qB0 : ℝ × (ℝ × ℝ) := (0, (c₁B0, c₂B0))
  let pF := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let pS1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let pS2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let a1 : ℝ := 2 * c₁B0 + (lam + 1) * c₂B0; let a2 : ℝ := (1 + lam) * c₁B0 + 2 * lam * c₂B0
  let L_eq : (ℝ × (ℝ × ℝ)) ≃L[ℝ] (ℝ × (ℝ × ℝ)) := ContinuousLinearEquiv.equivOfInverse
    (pF.prod ((c₁B0⁻¹ • pS1 + a1 • pF).prod (c₂B0⁻¹ • pS2 + a2 • pF)))
    (pF.prod ((c₁B0 • (pS1 - a1 • pF)).prod (c₂B0 • (pS2 - a2 • pF))))
    (fun x ↦ by
      refine Prod.ext (by simp [pF]) (Prod.ext ?_ ?_) <;>
        (simp [pF, pS1, pS2]; field_simp [hc₁.ne', hc₂.ne']))
    (fun y ↦ by
      refine Prod.ext (by simp [pF]) (Prod.ext ?_ ?_) <;>
        (simp [pF, pS1, pS2]; field_simp [hc₁.ne', hc₂.ne']; ring))
  have hfderiv : HasStrictFDerivAt muMap (L_eq : _ →L[ℝ] _) qB0 := by
    let emb : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × (Fin 3 → ℝ) := pF.prod (ContinuousLinearMap.pi ![0, pS1, pS2])
    have he0 : emb qB0 = (0, ![0, c₁B0, c₂B0]) :=
      Prod.ext rfl (by ext i; fin_cases i <;> simp [emb, qB0, pS1, pS2])
    have hm1 := he0 ▸ hasStrictFDerivAt_muHS_zero lam 1 ![0, c₁B0, c₂B0]
    have hm2 := he0 ▸ hasStrictFDerivAt_muHS_zero lam lam ![0, c₁B0, c₂B0]
    exact ((pF.hasStrictFDerivAt.prodMk
      (((((Real.hasStrictDerivAt_log hc₁.ne').comp_hasStrictFDerivAt
            qB0 pS1.hasStrictFDerivAt).fun_add
          (hm1.comp qB0 emb.hasStrictFDerivAt)).prodMk
        (((Real.hasStrictDerivAt_log hc₂.ne').comp_hasStrictFDerivAt
            qB0 pS2.hasStrictFDerivAt).fun_add
          (hm2.comp qB0 emb.hasStrictFDerivAt))))).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by simp [muMap, emb, pF, pS1, pS2])).congr_fderiv
      (ContinuousLinearMap.ext fun x ↦ by
        refine Prod.ext (by simp [L_eq, pF]) (Prod.ext ?_ ?_) <;>
          (simp [L_eq, a1, a2, emb, pF, pS1, pS2, -mul_eq_mul_right_iff]; ring))
  obtain ⟨r_inj, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
    (hfderiv.toOpenPartialHomeomorph muMap).open_source qB0
    hfderiv.mem_toOpenPartialHomeomorph_source
  refine ⟨r_inj, hr_pos, fun d c₁ c₂ c₁' c₂' hd hc hc' he1 he2 ↦ ?_⟩
  have hm : ∀ u₁ u₂, dist (u₁, u₂) (c₁B0, c₂B0) < r_inj → (d, (u₁, u₂)) ∈
      (hfderiv.toOpenPartialHomeomorph muMap).source := fun u₁ u₂ hu ↦ hr_sub <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [qB0, Real.dist_eq] using hd, hu⟩
  exact congrArg Prod.snd ((hfderiv.toOpenPartialHomeomorph muMap).injOn
    (hm c₁ c₂ hc) (hm c₁' c₂' hc') (Prod.ext rfl (Prod.ext he1 he2)))

private lemma hs_rhs_pert_bound {z₁ z₂ lam m₁ M₁ m₂ M₂ : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hM₁ : m₁ < M₁) (hM₂ : m₂ < M₂) :
    ∃ R_pert ≥ 0, ∀ d : ℝ, |d| ≤ 1 → ∀ q₁ q₂ : ℝ,
      m₁ ≤ q₁ → q₁ ≤ M₁ → m₂ ≤ q₂ → q₂ ≤ M₂ →
      ‖(-f1 z₁ z₂ lam q₁ q₂ d, -f2 z₁ z₂ lam q₁ q₂ d) - (-z₁ * q₁, -z₂ * q₂)‖ ≤ R_pert * |d| := by
  have hM₁_pos : 0 < M₁ := hm₁.trans hM₁; have hM₂_pos : 0 < M₂ := hm₂.trans hM₂
  have hnz₂ : 0 < -z₂ := neg_pos.mpr hz₂
  let B₁ : ℝ := 2 * z₁ * M₁ + |1 + lam| * (-z₂) * M₂
  let B₂ : ℝ := 2 * |lam| * (-z₂) * M₂ + |1 + lam| * z₁ * M₁
  let B₃ : ℝ := (M₁ + lam ^ 2 * M₂) * (z₁ * M₁ + (-z₂) * M₂)
  have hB₁_nn : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hB₃_nn : 0 ≤ B₃ := by dsimp only [B₃]; positivity
  refine ⟨max (B₁ * M₁ + B₃ * M₁) (B₂ * M₂ + B₃ * M₂), le_max_of_le_left (by positivity),
    fun d hd1 q₁ q₂ hq1lo hq1hi hq2lo hq2hi ↦ ?_⟩
  have hq1_nn : 0 ≤ q₁ := hm₁.le.trans hq1lo; have hq2_nn : 0 ≤ q₂ := hm₂.le.trans hq2lo
  have hd_sq : d ^ 2 ≤ |d| := by rw [← sq_abs]; nlinarith [abs_nonneg d]
  have hquad : (q₁ + lam ^ 2 * q₂) * |z₁ * q₁ + z₂ * q₂| ≤ B₃ := by
    have ha2 : |z₁ * q₁ + z₂ * q₂| ≤ z₁ * M₁ + (-z₂) * M₂ := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_pos hz₁, abs_of_nonneg hq1_nn, abs_of_neg hz₂,
        abs_of_nonneg hq2_nn]
      exact add_le_add (mul_le_mul_of_nonneg_left hq1hi hz₁.le)
        (mul_le_mul_of_nonneg_left hq2hi hnz₂.le))
    exact mul_le_mul (add_le_add hq1hi (mul_le_mul_of_nonneg_left hq2hi (sq_nonneg lam))) ha2
      (abs_nonneg _) (by positivity)
  have hstep : ∀ {L B q M : ℝ}, 0 ≤ B → 0 ≤ q → q ≤ M → 0 < M → |L| ≤ B →
      |L * q * d - (q₁ + lam ^ 2 * q₂) * (z₁ * q₁ + z₂ * q₂) * q * d ^ 2| ≤
        (B * M + B₃ * M) * |d| := fun {L B q M} hB hq hqM hM hL ↦ by
    have hs := abs_sub (L * q * d) ((q₁ + lam ^ 2 * q₂) * (z₁ * q₁ + z₂ * q₂) * q * d ^ 2)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hq,
      abs_of_nonneg (by positivity : 0 ≤ q₁ + lam ^ 2 * q₂), sq_abs] at hs
    exact hs.trans ((add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul hL hqM hq hB) (abs_nonneg d))
      (mul_le_mul (mul_le_mul hquad hqM hq (by positivity)) hd_sq (sq_nonneg d)
        (by positivity))).trans (by rw [← add_mul]))
  rw [Prod.norm_mk, max_le_iff]; refine ⟨?_, ?_⟩
  · change |-(f1 z₁ z₂ lam q₁ q₂ d) - (-z₁ * q₁)| ≤ _
    rw [show -(f1 z₁ z₂ lam q₁ q₂ d) - (-z₁ * q₁) = (2 * z₁ * q₁ + (1 + lam) * z₂ * q₂) * q₁ * d -
      (q₁ + lam ^ 2 * q₂) * (z₁ * q₁ + z₂ * q₂) * q₁ * d ^ 2 by rw [f1_def]; ring]
    have ha1 : |2 * z₁ * q₁ + (1 + lam) * z₂ * q₂| ≤ B₁ := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hz₁,
        abs_of_nonneg hq1_nn, abs_of_neg hz₂, abs_of_nonneg hq2_nn]
      exact add_le_add (mul_le_mul_of_nonneg_left hq1hi (by positivity))
        (mul_le_mul_of_nonneg_left hq2hi (by positivity)))
    exact (hstep hB₁_nn hq1_nn hq1hi hM₁_pos ha1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg d))
  · change |-(f2 z₁ z₂ lam q₁ q₂ d) - (-z₂ * q₂)| ≤ _
    rw [show -(f2 z₁ z₂ lam q₁ q₂ d) - (-z₂ * q₂) =
        (2 * lam * z₂ * q₂ + (1 + lam) * z₁ * q₁) * q₂ * d -
      (q₁ + lam ^ 2 * q₂) * (z₁ * q₁ + z₂ * q₂) * q₂ * d ^ 2 by rw [f2_def]; ring]
    have hb1 : |2 * lam * z₂ * q₂ + (1 + lam) * z₁ * q₁| ≤ B₂ := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
        abs_of_pos hz₁, abs_of_nonneg hq1_nn, abs_of_neg hz₂, abs_of_nonneg hq2_nn]
      exact add_le_add (mul_le_mul_of_nonneg_left hq2hi (by positivity))
        (mul_le_mul_of_nonneg_left hq1hi (by positivity)))
    exact (hstep hB₂_nn hq2_nn hq2hi hM₂_pos hb1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg d))

private lemma abs_clamp_sub_le {m M x y : ℝ} (hm : m ≤ y) (hM : y ≤ M) :
    |max m (min M x) - y| ≤ |x - y| := by
  rcases le_total x m with hxm | hmx
  · rw [min_eq_right (hxm.trans (hm.trans hM)), max_eq_left hxm,
      abs_of_nonpos (sub_nonpos.mpr hm), abs_of_nonpos (sub_nonpos.mpr (hxm.trans hm))]; linarith
  · rcases le_total x M with hxM | hMx
    · rw [min_eq_right hxM, max_eq_right hmx]
    · rw [min_eq_left hMx, max_eq_right (hm.trans hM),
        abs_of_nonneg (sub_nonneg.mpr hM), abs_of_nonneg (sub_nonneg.mpr (hM.trans hMx))]; linarith

private lemma clamped_conc_ode_close {z₁ z₂ lam a₀ b₀ m₁ M₁ m₂ M₂ R_pert ε : ℝ}
    {C_sol : ℝ → ℝ → ℝ × ℝ} {C0 : ℝ → ℝ × ℝ} {φStar : ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hM₁ : m₁ < M₁) (hM₂ : m₂ < M₂)
    (hR : 0 ≤ R_pert) (hε : 0 < ε)
    (hC0_box : ∀ φ ∈ Icc a₀ b₀, 2 * m₁ ≤ (C0 φ).1 ∧ (C0 φ).1 ≤ M₁ / 2 ∧
      2 * m₂ ≤ (C0 φ).2 ∧ (C0 φ).2 ≤ M₂ / 2)
    (hC0_deriv : ∀ φ, HasDerivAt C0 (-z₁ * (C0 φ).1, -z₂ * (C0 φ).2) φ)
    (hpert_bd : ∀ d : ℝ, |d| ≤ 1 → ∀ q₁ q₂ : ℝ, m₁ ≤ q₁ → q₁ ≤ M₁ → m₂ ≤ q₂ → q₂ ≤ M₂ →
      ‖(-f1 z₁ z₂ lam q₁ q₂ d, -f2 z₁ z₂ lam q₁ q₂ d) - (-z₁ * q₁, -z₂ * q₂)‖ ≤ R_pert * |d|)
    (hC_clamped : ∀ d φ, HasDerivAt (C_sol d)
      (-f1 z₁ z₂ lam (max m₁ (min M₁ (C_sol d φ).1)) (max m₂ (min M₂ (C_sol d φ).2)) d,
       -f2 z₁ z₂ lam (max m₁ (min M₁ (C_sol d φ).1)) (max m₂ (min M₂ (C_sol d φ).2)) d) φ)
    (hφS_in : ∀ᶠ d in nhds 0, φStar d ∈ Icc a₀ b₀)
    (hinit_lim : Tendsto (fun d ↦ C_sol d (φStar d) - C0 (φStar d)) (nhds 0) (nhds 0)) :
    ∀ᶠ d in nhds 0, ∀ φ ∈ Icc a₀ b₀, ‖C_sol d φ - C0 φ‖ < ε := by
  set K₀ : ℝ := max z₁ (-z₂); have hK₀_pos : 0 < K₀ := lt_max_of_lt_left hz₁
  set E_max : ℝ := Real.exp (K₀ * (b₀ - a₀)); have hE_pos : 0 < E_max := Real.exp_pos _
  have hd_small : ∀ᶠ d in nhds 0, |d| ≤ 1 ∧ R_pert * |d| * (b₀ - a₀) * E_max < ε / 2 := by
    have hc2 : Continuous (fun d : ℝ ↦ R_pert * |d| * (b₀ - a₀) * E_max) := by fun_prop
    filter_upwards [(continuous_abs.continuousAt (x := 0)).eventually
        (Iio_mem_nhds (by simpa only [abs_zero] using zero_lt_one)),
      (hc2.continuousAt (x := 0)).eventually
        (Iio_mem_nhds (by simpa only [abs_zero, mul_zero, zero_mul] using half_pos hε))] with
      d hd1 hd2
    exact ⟨hd1.le, hd2⟩
  have hinit_small : ∀ᶠ d in nhds 0, ‖C_sol d (φStar d) - C0 (φStar d)‖ < ε / (2 * E_max) :=
    (continuous_norm.continuousAt.tendsto.comp hinit_lim).eventually
      (Iio_mem_nhds (by simpa only [norm_zero] using div_pos hε (mul_pos two_pos hE_pos)))
  filter_upwards [hd_small, hinit_small, hφS_in] with d ⟨hd1, hdR⟩ hinit hdφS φ hφ
  have hbd_rhs : ∀ s ∈ Icc a₀ b₀,
      ‖(-f1 z₁ z₂ lam (max m₁ (min M₁ (C_sol d s).1)) (max m₂ (min M₂ (C_sol d s).2)) d,
        -f2 z₁ z₂ lam (max m₁ (min M₁ (C_sol d s).1)) (max m₂ (min M₂ (C_sol d s).2)) d) -
       (-z₁ * (C0 s).1, -z₂ * (C0 s).2)‖ ≤ K₀ * ‖C_sol d s - C0 s‖ + R_pert * |d| := by
    intro s hs; set p₁ := max m₁ (min M₁ (C_sol d s).1); set p₂ := max m₂ (min M₂ (C_sol d s).2)
    have htri := norm_add_le
      ((-f1 z₁ z₂ lam p₁ p₂ d, -f2 z₁ z₂ lam p₁ p₂ d) - (-z₁ * p₁, -z₂ * p₂))
      ((-z₁ * p₁, -z₂ * p₂) - (-z₁ * (C0 s).1, -z₂ * (C0 s).2))
    rw [sub_add_sub_cancel] at htri
    have hp1 := hpert_bd d hd1 p₁ p₂ (le_max_left _ _) (max_le hM₁.le (min_le_left _ _))
      (le_max_left _ _) (max_le hM₂.le (min_le_left _ _))
    have hb0 := hC0_box s hs
    have hcl1 := abs_clamp_sub_le (m := m₁) (M := M₁) (x := (C_sol d s).1) (y := (C0 s).1)
      (by linarith only [hb0.1, hm₁]) (by linarith only [hb0.2.1, hm₁, hM₁])
    have hcl2 := abs_clamp_sub_le (m := m₂) (M := M₂) (x := (C_sol d s).2) (y := (C0 s).2)
      (by linarith only [hb0.2.2.1, hm₂]) (by linarith only [hb0.2.2.2, hm₂, hM₂])
    have hp2 : ‖(-z₁ * p₁, -z₂ * p₂) - (-z₁ * (C0 s).1, -z₂ * (C0 s).2)‖ ≤
        K₀ * ‖C_sol d s - C0 s‖ := by
      rw [show C_sol d s - C0 s = ((C_sol d s).1 - (C0 s).1, (C_sol d s).2 - (C0 s).2) from rfl,
        show (-z₁ * p₁, -z₂ * p₂) - (-z₁ * (C0 s).1, -z₂ * (C0 s).2) =
          ((-z₁ * p₁) - (-z₁ * (C0 s).1), (-z₂ * p₂) - (-z₂ * (C0 s).2)) from rfl,
        Prod.norm_mk, Prod.norm_mk, max_le_iff]
      simp only [Real.norm_eq_abs]; constructor
      · rw [show (-z₁ * p₁) - (-z₁ * (C0 s).1) = -z₁ * (p₁ - (C0 s).1) by ring,
          abs_mul, abs_neg, abs_of_pos hz₁]
        exact mul_le_mul (le_max_left z₁ (-z₂))
          (hcl1.trans (le_max_left _ _)) (abs_nonneg _) hK₀_pos.le
      · rw [show (-z₂ * p₂) - (-z₂ * (C0 s).2) = -z₂ * (p₂ - (C0 s).2) by ring,
          abs_mul, abs_neg, abs_of_neg hz₂]
        exact mul_le_mul (le_max_right z₁ (-z₂))
          (hcl2.trans (le_max_right _ _)) (abs_nonneg _) hK₀_pos.le
    linarith only [htri, hp1, hp2]
  have hlen : |φ - φStar d| ≤ b₀ - a₀ := by
    rw [abs_le]; constructor <;> linarith only [hφ.1, hφ.2, hdφS.1, hdφS.2]
  have h2 : gronwallBound (ε / (2 * E_max)) K₀ (R_pert * |d|) (b₀ - a₀) =
      (ε / (2 * E_max)) * E_max + gronwallBound 0 K₀ (R_pert * |d|) (b₀ - a₀) := by
    rw [gronwallBound_of_K_ne_0 hK₀_pos.ne', gronwallBound_of_K_ne_0 hK₀_pos.ne']
    dsimp only [E_max]; ring
  calc ‖C_sol d φ - C0 φ‖
      ≤ gronwallBound (ε / (2 * E_max)) K₀ (R_pert * |d|) |φ - φStar d| :=
        TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le hdφS
          (fun s _ ↦ ((hC_clamped d s).sub (hC0_deriv s)).hasDerivWithinAt) hinit.le hbd_rhs φ hφ
    _ ≤ gronwallBound (ε / (2 * E_max)) K₀ (R_pert * |d|) (b₀ - a₀) :=
        gronwallBound_mono (by positivity) (mul_nonneg hR (abs_nonneg d)) hK₀_pos.le hlen
    _ < ε := by
        have h3 := TauCeti.gronwallBound_zero_le_mul_exp hK₀_pos.le (mul_nonneg hR (abs_nonneg d))
          (x := b₀ - a₀)
        have hcancel : (ε / (2 * E_max)) * E_max = ε / 2 := by field_simp [hE_pos.ne']
        linarith only [h2, h3, hcancel, hdR]

private lemma exists_conc_ode_uniform {z₁ z₂ lam Q φB0 c₁B0 c₂B0 φ₀Star : ℝ}
    {φB c₁B c₂B φStar c₁Star c₂Star : ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0)
    (hφB0 : φB 0 = φB0) (hc₁B0 : c₁B 0 = c₁B0) (hc₂B0 : c₂B 0 = c₂B0)
    (hφB_c : ContinuousAt φB 0) (hc₁B_c : ContinuousAt c₁B 0) (hc₂B_c : ContinuousAt c₂B 0)
    (hφS0 : φStar 0 = φ₀Star)
    (hc₁S0 : c₁Star 0 = c₁B0 * Real.exp (z₁ * (φB0 - φ₀Star)))
    (hc₂S0 : c₂Star 0 = c₂B0 * Real.exp (z₂ * (φB0 - φ₀Star)))
    (hφS_c : ContinuousAt φStar 0) (hc₁S_c : ContinuousAt c₁Star 0)
    (hc₂S_c : ContinuousAt c₂Star 0)
    (hmatch : ∀ᶠ d in nhds 0,
      psi1Full z₁ lam d (φStar d) (c₁Star d) (c₂Star d) =
        psi1Full z₁ lam d (φB d) (c₁B d) (c₂B d) ∧
      psi2Full z₂ lam d (φStar d) (c₁Star d) (c₂Star d) =
        psi2Full z₂ lam d (φB d) (c₁B d) (c₂B d) ∧
      z₁ * c₁Star d + z₂ * c₂Star d + Q = 0) :
    let a₀ := min φB0 φ₀Star - 1; let b₀ := max φB0 φ₀Star + 1
    ∃ (C_sol : ℝ → ℝ → ℝ × ℝ) (m₁ M₁ m₂ M₂ : ℝ),
      0 < m₁ ∧ m₁ < M₁ ∧ 0 < m₂ ∧ m₂ < M₂ ∧
      ∀ᶠ d in nhds 0,
        φB d ∈ Icc a₀ b₀ ∧ φStar d ∈ Icc a₀ b₀ ∧
        C_sol d (φStar d) = (c₁Star d, c₂Star d) ∧ C_sol d (φB d) = (c₁B d, c₂B d) ∧
        (∀ φ ∈ Icc a₀ b₀, m₁ ≤ (C_sol d φ).1 ∧ (C_sol d φ).1 ≤ M₁ ∧
          m₂ ≤ (C_sol d φ).2 ∧ (C_sol d φ).2 ≤ M₂ ∧
          0 < 1 - d * (C_sol d φ).1 - lam * d * (C_sol d φ).2) ∧
        (∀ φ ∈ Icc a₀ b₀,
          HasDerivAt (fun s ↦ (C_sol d s).1) (-f1 z₁ z₂ lam (C_sol d φ).1 (C_sol d φ).2 d) φ ∧
          HasDerivAt (fun s ↦ (C_sol d s).2) (-f2 z₁ z₂ lam (C_sol d φ).1 (C_sol d φ).2 d) φ) := by
  intro a₀ b₀
  set c₁₀Star := c₁B0 * Real.exp (z₁ * (φB0 - φ₀Star))
  set c₂₀Star := c₂B0 * Real.exp (z₂ * (φB0 - φ₀Star))
  have hc₁₀ : 0 < c₁₀Star := mul_pos hc₁ (Real.exp_pos _)
  have hc₂₀ : 0 < c₂₀Star := mul_pos hc₂ (Real.exp_pos _)
  have haB : a₀ < φB0 := lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (min_le_left _ _)
  have hbB : φB0 < b₀ := lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ zero_lt_one)
  have haS : a₀ < φ₀Star := lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (min_le_right _ _)
  have hbS : φ₀Star < b₀ := lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right _ zero_lt_one)
  let C0 : ℝ → ℝ × ℝ := fun φ ↦
    (c₁₀Star * Real.exp (z₁ * (φ₀Star - φ)), c₂₀Star * Real.exp (z₂ * (φ₀Star - φ)))
  have hC0_B : C0 φB0 = (c₁B0, c₂B0) := by
    ext <;> dsimp only [C0, c₁₀Star, c₂₀Star] <;>
      rw [mul_assoc, ← Real.exp_add]
    · rw [show z₁ * (φB0 - φ₀Star) + z₁ * (φ₀Star - φB0) = 0 by ring, Real.exp_zero, mul_one]
    · rw [show z₂ * (φB0 - φ₀Star) + z₂ * (φ₀Star - φB0) = 0 by ring, Real.exp_zero, mul_one]
  have hC0_deriv : ∀ φ, HasDerivAt C0 (-z₁ * (C0 φ).1, -z₂ * (C0 φ).2) φ := fun φ ↦
    (((((hasDerivAt_const φ φ₀Star).fun_sub (hasDerivAt_id' φ)).const_mul z₁).exp).const_mul
        c₁₀Star |>.congr_deriv (by dsimp only [C0]; ring)).prodMk
      (((((hasDerivAt_const φ φ₀Star).fun_sub (hasDerivAt_id' φ)).const_mul z₂).exp).const_mul
        c₂₀Star |>.congr_deriv (by dsimp only [C0]; ring))
  set m₁ := c₁₀Star * Real.exp (z₁ * (φ₀Star - b₀)) / 2
  set M₁ := 2 * (c₁₀Star * Real.exp (z₁ * (φ₀Star - a₀)))
  set m₂ := c₂₀Star * Real.exp (z₂ * (φ₀Star - a₀)) / 2
  set M₂ := 2 * (c₂₀Star * Real.exp (z₂ * (φ₀Star - b₀)))
  have hm₁_pos : 0 < m₁ := half_pos (mul_pos hc₁₀ (Real.exp_pos _))
  have hm₂_pos : 0 < m₂ := half_pos (mul_pos hc₂₀ (Real.exp_pos _))
  have hC0_box : ∀ φ ∈ Icc a₀ b₀,
      2 * m₁ ≤ (C0 φ).1 ∧ (C0 φ).1 ≤ M₁ / 2 ∧ 2 * m₂ ≤ (C0 φ).2 ∧ (C0 φ).2 ≤ M₂ / 2 := fun φ hφ ↦ by
    have h1 : c₁₀Star * Real.exp (z₁ * (φ₀Star - b₀)) ≤ c₁₀Star * Real.exp (z₁ * (φ₀Star - φ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hφ.2])) hc₁₀.le
    have h2 : c₁₀Star * Real.exp (z₁ * (φ₀Star - φ)) ≤ c₁₀Star * Real.exp (z₁ * (φ₀Star - a₀)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hφ.1])) hc₁₀.le
    have h3 : c₂₀Star * Real.exp (z₂ * (φ₀Star - a₀)) ≤ c₂₀Star * Real.exp (z₂ * (φ₀Star - φ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hφ.1])) hc₂₀.le
    have h4 : c₂₀Star * Real.exp (z₂ * (φ₀Star - φ)) ≤ c₂₀Star * Real.exp (z₂ * (φ₀Star - b₀)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hφ.2])) hc₂₀.le
    dsimp only [C0, m₁, M₁, m₂, M₂]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hM₁_gt : m₁ < M₁ := by have := hC0_box φB0 ⟨haB.le, hbB.le⟩; linarith
  have hM₂_gt : m₂ < M₂ := by have := hC0_box φB0 ⟨haB.le, hbB.le⟩; linarith
  obtain ⟨R_pert, hR_nn, hpert_bd⟩ :=
    hs_rhs_pert_bound (lam := lam) hz₁ hz₂ hm₁_pos hm₂_pos hM₁_gt hM₂_gt
  obtain ⟨r_inj, hr_pos, hmu_inj⟩ := muMap_injective_near_zero (lam := lam) hc₁ hc₂
  choose C_sol hC_init hC_clamped hC_unclamped using fun d : ℝ ↦
    exists_clamped_conc_ode z₁ z₂ lam m₁ M₁ m₂ M₂ d (φStar d) (c₁Star d) (c₂Star d)
  refine ⟨C_sol, m₁, M₁, m₂, M₂, hm₁_pos, hM₁_gt, hm₂_pos, hM₂_gt, ?_⟩
  have hC0_cont : Continuous C0 := by dsimp only [C0]; fun_prop
  have hφB_in : ∀ᶠ d in nhds 0, φB d ∈ Icc a₀ b₀ :=
    (hφB_c.eventually (Ioo_mem_nhds (hφB0.symm ▸ haB) (hφB0.symm ▸ hbB))).mono
      fun _ hd ↦ ⟨hd.1.le, hd.2.le⟩
  have hφS_in : ∀ᶠ d in nhds 0, φStar d ∈ Icc a₀ b₀ :=
    (hφS_c.eventually (Ioo_mem_nhds (hφS0.symm ▸ haS) (hφS0.symm ▸ hbS))).mono
      fun _ hd ↦ ⟨hd.1.le, hd.2.le⟩
  have hev_conv := clamped_conc_ode_close hz₁ hz₂ hm₁_pos hm₂_pos hM₁_gt hM₂_gt hR_nn
    (lt_min (lt_min (half_pos hm₁_pos) (half_pos hm₂_pos)) (half_pos hr_pos))
    hC0_box hC0_deriv hpert_bd hC_clamped hφS_in (by
      have h1 : Tendsto (fun d ↦ C_sol d (φStar d)) (nhds 0) (nhds (c₁₀Star, c₂₀Star)) := by
        simp only [hC_init]; rw [nhds_prod_eq]
        exact (hc₁S0 ▸ hc₁S_c.tendsto).prodMk (hc₂S0 ▸ hc₂S_c.tendsto)
      have h2 : Tendsto (fun d ↦ C0 (φStar d)) (nhds 0) (nhds (c₁₀Star, c₂₀Star)) :=
        (by simp [C0] : C0 φ₀Star = (c₁₀Star, c₂₀Star)) ▸
          (hC0_cont.continuousAt.tendsto.comp (hφS0 ▸ hφS_c.tendsto))
      simpa only [sub_self] using h1.sub h2)
  have hd_pack : ∀ᶠ d in nhds (0 : ℝ), |d| * M₁ + |lam| * |d| * M₂ < 1 / 2 ∧ |d| < r_inj / 2 := by
    have hc1 : Continuous (fun d : ℝ ↦ |d| * M₁ + |lam| * |d| * M₂) := by fun_prop
    filter_upwards [(hc1.continuousAt (x := 0)).eventually
        (Iio_mem_nhds (show |(0 : ℝ)| * M₁ + |lam| * |(0 : ℝ)| * M₂ < 1 / 2 by simp)),
      (continuous_abs.continuousAt (x := 0)).eventually
        (Iio_mem_nhds (show |(0 : ℝ)| < r_inj / 2 by simpa using half_pos hr_pos))] with d hd1 hd2
    exact ⟨hd1, hd2⟩
  have hCB_near : ∀ᶠ d in nhds 0, dist (c₁B d, c₂B d) (c₁B0, c₂B0) < r_inj := by
    have h := (hc₁B_c.prodMk hc₂B_c).tendsto; rw [hc₁B0, hc₂B0] at h
    exact h (Metric.ball_mem_nhds (c₁B0, c₂B0) hr_pos)
  have hC0_B_near : ∀ᶠ d in nhds 0, dist (C0 (φB d)) (c₁B0, c₂B0) < r_inj / 2 := by
    have h : Tendsto (fun d ↦ C0 (φB d)) (nhds 0) (nhds (C0 (φB 0))) :=
      (hC0_cont.continuousAt.comp hφB_c).tendsto
    rw [hφB0, hC0_B] at h; exact h (Metric.ball_mem_nhds (c₁B0, c₂B0) (half_pos hr_pos))
  filter_upwards [hev_conv, hφB_in, hφS_in, hd_pack, hCB_near, hC0_B_near, hmatch] with
    d hconv hφB_mem hφS_mem ⟨hd_D, hd_r⟩ hCB_dist hC0_dist ⟨hpsi1_m, hpsi2_m, _⟩
  have hbox_d : ∀ φ ∈ Icc a₀ b₀,
      m₁ ≤ (C_sol d φ).1 ∧ (C_sol d φ).1 ≤ M₁ ∧
      m₂ ≤ (C_sol d φ).2 ∧ (C_sol d φ).2 ≤ M₂ ∧
      0 < 1 - d * (C_sol d φ).1 - lam * d * (C_sol d φ).2 := fun φ hφ ↦ by
    have hnorm := hconv φ hφ; rw [Prod.norm_mk] at hnorm
    have hn1 : |(C_sol d φ).1 - (C0 φ).1| < m₁ / 2 :=
      (lt_of_le_of_lt (le_max_left _ _) hnorm).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hn2 : |(C_sol d φ).2 - (C0 φ).2| < m₂ / 2 :=
      (lt_of_le_of_lt (le_max_right _ _) hnorm).trans_le
        ((min_le_left _ _).trans (min_le_right _ _))
    have hb0 := hC0_box φ hφ; rw [abs_lt] at hn1 hn2
    have hc1_lo : m₁ ≤ (C_sol d φ).1 := by linarith only [hb0.1, hn1.1, hm₁_pos]
    have hc1_hi : (C_sol d φ).1 ≤ M₁ := by linarith only [hb0.2.1, hn1.2, hm₁_pos, hM₁_gt]
    have hc2_lo : m₂ ≤ (C_sol d φ).2 := by linarith only [hb0.2.2.1, hn2.1, hm₂_pos]
    have hc2_hi : (C_sol d φ).2 ≤ M₂ := by linarith only [hb0.2.2.2, hn2.2, hm₂_pos, hM₂_gt]
    have habs1 : |d * (C_sol d φ).1| ≤ |d| * M₁ := by
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le hm₁_pos hc1_lo)]
      exact mul_le_mul_of_nonneg_left hc1_hi (abs_nonneg d)
    have habs2 : |lam * d * (C_sol d φ).2| ≤ |lam| * |d| * M₂ := by
      rw [abs_mul, abs_mul, abs_of_pos (lt_of_lt_of_le hm₂_pos hc2_lo)]
      exact mul_le_mul_of_nonneg_left hc2_hi (mul_nonneg (abs_nonneg lam) (abs_nonneg d))
    exact ⟨hc1_lo, hc1_hi, hc2_lo, hc2_hi,
      by
        linarith only [le_abs_self (d * (C_sol d φ).1),
          le_abs_self (lam * d * (C_sol d φ).2), habs1, habs2, hd_D]⟩
  have hC_ode := hC_unclamped d a₀ b₀ hφS_mem.1 hφS_mem.2
    (fun φ hφ ↦ ⟨(hbox_d φ hφ).1, (hbox_d φ hφ).2.1, (hbox_d φ hφ).2.2.1, (hbox_d φ hφ).2.2.2.1⟩)
  have hpsi_const := conc_ode_psi_const (haB.le.trans hbB.le) fun φ hφ ↦
    ⟨(hC_ode φ hφ).1, (hC_ode φ hφ).2, lt_of_lt_of_le hm₁_pos (hbox_d φ hφ).1,
      lt_of_lt_of_le hm₂_pos (hbox_d φ hφ).2.2.1, (hbox_d φ hφ).2.2.2.2⟩
  have hCB_eq : C_sol d (φB d) = (c₁B d, c₂B d) := by
    have hdist_C : dist (C_sol d (φB d)) (c₁B0, c₂B0) < r_inj :=
      (dist_triangle _ (C0 (φB d)) _).trans_lt (by
        rw [dist_eq_norm]; linarith only [hconv (φB d) hφB_mem, hC0_dist,
          min_le_right (min (m₁ / 2) (m₂ / 2)) (r_inj / 2)])
    have hB := hpsi_const (φB d) hφB_mem
    have hS := hpsi_const (φStar d) hφS_mem; rw [hC_init d] at hS
    have e1 := hB.1.trans (hS.1.symm.trans hpsi1_m)
    have e2 := hB.2.trans (hS.2.symm.trans hpsi2_m)
    simp only [psi1Full_def, psi2Full_def, add_assoc] at e1 e2
    exact hmu_inj d (C_sol d (φB d)).1 (C_sol d (φB d)).2 (c₁B d) (c₂B d)
      (hd_r.trans (half_lt_self hr_pos)) hdist_C hCB_dist
      (by rw [one_mul]; exact add_left_cancel e1) (add_left_cancel e2)
  exact ⟨hφB_mem, hφS_mem, hC_init d, hCB_eq, hbox_d, hC_ode⟩

/-- Existence of the exact heteroclinic fast orbit `isFastOrbitToSlow` for small $d$ along smooth
boundary and IFT-matched slow-manifold curves. -/
theorem exists_fastOrbitToSlow {z₁ z₂ lam Q φB0 c₁B0 c₂B0 φ₀Star dir : ℝ}
    {φB c₁B c₂B φStar c₁Star c₂Star uB J₁ J₂ : ℝ → ℝ} (τ₀ : ℝ)
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0)
    (hφB0 : φB 0 = φB0) (hc₁B0 : c₁B 0 = c₁B0) (hc₂B0 : c₂B 0 = c₂B0)
    (hφB_c : ContinuousAt φB 0) (hc₁B_c : ContinuousAt c₁B 0) (hc₂B_c : ContinuousAt c₂B 0)
    (hφS0 : φStar 0 = φ₀Star)
    (hc₁S0 : c₁Star 0 = c₁B0 * Real.exp (z₁ * (φB0 - φ₀Star)))
    (hc₂S0 : c₂Star 0 = c₂B0 * Real.exp (z₂ * (φB0 - φ₀Star)))
    (hφS_c : ContinuousAt φStar 0) (hc₁S_c : ContinuousAt c₁Star 0)
    (hc₂S_c : ContinuousAt c₂Star 0)
    (hφ₀ : fastEquilFunc z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star = 0)
    (hq : z₁ * c₁B0 + z₂ * c₂B0 + Q ≠ 0) (hdir : dir = 1 ∨ dir = -1)
    (hmatch : ∀ᶠ d in nhds 0,
      psi1Full z₁ lam d (φStar d) (c₁Star d) (c₂Star d) =
        psi1Full z₁ lam d (φB d) (c₁B d) (c₂B d) ∧
      psi2Full z₂ lam d (φStar d) (c₁Star d) (c₂Star d) =
        psi2Full z₂ lam d (φB d) (c₁B d) (c₂B d) ∧
      z₁ * c₁Star d + z₂ * c₂Star d + Q = 0 ∧
      energyFull lam Q d (φB d) (uB d) (c₁B d) (c₂B d) =
        energyFull lam Q d (φStar d) 0 (c₁Star d) (c₂Star d) ∧
      Real.sign (uB d) = dir * Real.sign (z₁ * c₁B d + z₂ * c₂B d + Q)) :
    ∀ᶠ d in nhds 0,
      isFastOrbitToSlow z₁ z₂ lam Q d
        (stateVec (φB d) (uB d) (c₁B d) (c₂B d) (J₁ d) (J₂ d) τ₀)
        (stateVec (φStar d) 0 (c₁Star d) (c₂Star d) (J₁ d) (J₂ d) τ₀) dir := by
  have hsign0 := fastEquilPhi0_sub_sign hz₁ hz₂ hc₁ hc₂ hφ₀
  have hne0 : φB0 ≠ φ₀Star := fun h ↦ by
    rw [h, sub_self, Real.sign_zero, eq_comm, Real.sign_eq_zero_iff] at hsign0; exact hq hsign0
  obtain ⟨C_sol, m₁, M₁, m₂, M₂, hm₁_pos, _, hm₂_pos, _, hev_ode⟩ :=
    exists_conc_ode_uniform (Q := Q) hz₁ hz₂ hc₁ hc₂ hφB0 hc₁B0 hc₂B0 hφB_c hc₁B_c hc₂B_c
      hφS0 hc₁S0 hc₂S0 hφS_c hc₁S_c hc₂S_c (hmatch.mono fun _ hd ↦ ⟨hd.1, hd.2.1, hd.2.2.1⟩)
  have hsign_ev : ∀ {g : ℝ → ℝ} {g₀ : ℝ}, g 0 = g₀ → ContinuousAt g 0 → g₀ ≠ 0 →
      ∀ᶠ d in nhds 0, Real.sign (g d) = Real.sign g₀ ∧ g d ≠ 0 := fun {g g₀} hg0 hgc hgne ↦ by
    rcases hgne.lt_or_gt with hlt | hgt
    · exact (hgc.eventually (isOpen_Iio.mem_nhds (hg0.symm ▸ hlt))).mono
        fun _ hd ↦ ⟨by rw [Real.sign_of_neg hd, Real.sign_of_neg hlt], hd.ne⟩
    · exact (hgc.eventually (isOpen_Ioi.mem_nhds (hg0.symm ▸ hgt))).mono
        fun _ hd ↦ ⟨by rw [Real.sign_of_pos hd, Real.sign_of_pos hgt], hd.ne'⟩
  have hφ_sign_ev := hsign_ev (by simp [hφS0, hφB0]) (hφS_c.sub hφB_c) (sub_ne_zero.mpr hne0.symm)
  have hq_sign_ev := hsign_ev (g := fun d ↦ z₁ * c₁B d + z₂ * c₂B d + Q)
    (by simp [hc₁B0, hc₂B0])
    (((continuousAt_const.mul hc₁B_c).add
      (continuousAt_const.mul hc₂B_c)).add continuousAt_const) hq
  set a₀ := min φB0 φ₀Star - 1; set b₀ := max φB0 φ₀Star + 1
  filter_upwards [hev_ode, hφ_sign_ev, hq_sign_ev, hmatch] with
    d ⟨hφB_mem, hφS_mem, hC_init, hCB_eq, hbox_d, hC_ode⟩ ⟨hφ_sgn, hφ_sub_ne⟩ ⟨hq_sgn, _⟩
    ⟨_, _, hneut_S, hE_m, hu_sgn⟩
  have hφ_ne : φB d ≠ φStar d := fun h ↦ hφ_sub_ne (sub_eq_zero.mpr h.symm)
  have hu_sub : uIcc (φB d) (φStar d) ⊆ Icc a₀ b₀ :=
    (convex_Icc a₀ b₀).ordConnected.uIcc_subset hφB_mem hφS_mem
  let EStar : ℝ := (c₁Star d + c₂Star d) / (1 - d * c₁Star d - lam * d * c₂Star d) - Q * φStar d
  let W_d : ℝ → ℝ := fun φ ↦
    ((C_sol d φ).1 + (C_sol d φ).2) / (1 - d * (C_sol d φ).1 - lam * d * (C_sol d φ).2) -
      Q * φ - EStar
  let W_d' : ℝ → ℝ := fun φ ↦ -(z₁ * (C_sol d φ).1 + z₂ * (C_sol d φ).2 + Q)
  let W_d'' : ℝ → ℝ := fun φ ↦
    z₁ * f1 z₁ z₂ lam (C_sol d φ).1 (C_sol d φ).2 d +
      z₂ * f2 z₁ z₂ lam (C_sol d φ).1 (C_sol d φ).2 d
  have hWd_S : W_d (φStar d) = 0 := by simp [W_d, EStar, hC_init]
  have hWd'_S : W_d' (φStar d) = 0 := by dsimp only [W_d']; rw [hC_init]; linarith only [hneut_S]
  have hWd_derivs : ∀ φ ∈ uIcc (φB d) (φStar d),
      HasDerivAt W_d (W_d' φ) φ ∧ HasDerivAt W_d' (W_d'' φ) φ := fun φ hφ ↦ by
    have hφ0 := hu_sub hφ; obtain ⟨hc1, hc2⟩ := hC_ode φ hφ0; have hDpos := (hbox_d φ hφ0).2.2.2.2
    have hD : HasDerivAt (fun s ↦ 1 - d * (C_sol d s).1 - lam * d * (C_sol d s).2)
        (d * f1 z₁ z₂ lam (C_sol d φ).1 (C_sol d φ).2 d +
          lam * d * f2 z₁ z₂ lam (C_sol d φ).1 (C_sol d φ).2 d) φ :=
      (((hasDerivAt_const φ (1 : ℝ)).fun_sub (hc1.const_mul d)).fun_sub
        (hc2.const_mul (lam * d))).congr_deriv (by ring)
    refine ⟨(((hc1.fun_add hc2).fun_div hD hDpos.ne').fun_sub
      ((hasDerivAt_id' φ).const_mul Q)).sub_const EStar |>.congr_deriv (by
        dsimp only [W_d']; set D := 1 - d * (C_sol d φ).1 - lam * d * (C_sol d φ).2 with hD_def
        rw [f1_def, f2_def]; field_simp [hDpos.ne', pow_ne_zero 2 hDpos.ne']; rw [hD_def]; ring),
      (((hc1.const_mul z₁).fun_add (hc2.const_mul z₂)).add_const Q).fun_neg.congr_deriv
        (by dsimp only [W_d'']; ring)⟩
  have hWd''_cont : ContinuousOn W_d'' (uIcc (φB d) (φStar d)) := by
    have hpoly :
        Continuous (fun q : ℝ × ℝ ↦ z₁ * f1 z₁ z₂ lam q.1 q.2 d + z₂ * f2 z₁ z₂ lam q.1 q.2 d) := by
      rw [show (fun q : ℝ × ℝ ↦ z₁ * f1 z₁ z₂ lam q.1 q.2 d + z₂ * f2 z₁ z₂ lam q.1 q.2 d) =
        fun q ↦ z₁ * (q.1 * z₁ - (2 * z₁ * q.1 + (1 + lam) * z₂ * q.2) * q.1 * d +
            (q.1 + lam ^ 2 * q.2) * (z₁ * q.1 + z₂ * q.2) * q.1 * d ^ 2) +
          z₂ * (q.2 * z₂ - (2 * lam * z₂ * q.2 + (1 + lam) * z₁ * q.1) * q.2 * d +
            (q.1 + lam ^ 2 * q.2) * (z₁ * q.1 + z₂ * q.2) * q.2 * d ^ 2) by
        ext q; rw [f1_def, f2_def]; ring]
      fun_prop
    exact hpoly.comp_continuousOn (ContinuousOn.prodMk
      (fun φ hφ ↦ (hC_ode φ (hu_sub hφ)).1.continuousAt.continuousWithinAt)
      (fun φ hφ ↦ (hC_ode φ (hu_sub hφ)).2.continuousAt.continuousWithinAt))
  have hWd''_pos : ∀ φ ∈ uIcc (φB d) (φStar d), 0 < W_d'' φ := fun φ hφ ↦ by
    have hb := hbox_d φ (hu_sub hφ)
    exact z1_f1_add_z2_f2_pos (lt_of_lt_of_le hm₁_pos hb.1)
      (lt_of_lt_of_le hm₂_pos hb.2.2.1) hb.2.2.2.2.ne' (Or.inl hz₁.ne')
  obtain ⟨φ_min, hφ_min_mem, hφ_min_le⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc hWd''_cont
  obtain ⟨φ_max, hφ_max_mem, hφ_max_le⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hWd''_cont
  obtain ⟨φ_orb, hφ_orb0, hφ_orb_step, hφ_orb_lim⟩ := exists_quadrature_heteroclinic
    hWd_derivs hWd''_cont hWd_S hWd'_S (hWd''_pos φ_min hφ_min_mem)
    (fun φ hφ ↦ hφ_min_le hφ) hφ_ne hdir
  let sgn_u : ℝ := dir * Real.sign (φStar d - φB d)
  have hsgn_sq : sgn_u ^ 2 = 1 := by
    rcases (sub_ne_zero.mpr hφ_ne.symm).lt_or_gt with hlt | hgt <;>
      rcases hdir with rfl | rfl <;> simp [sgn_u, Real.sign_of_neg, Real.sign_of_pos, *]
  let u_orb : ℝ → ℝ := fun ξ ↦ sgn_u * Real.sqrt (2 * W_d (φ_orb ξ))
  let γ : ℝ → Fin 7 → ℝ := fun ξ ↦
    stateVec (φ_orb ξ) (u_orb ξ) (C_sol d (φ_orb ξ)).1 (C_sol d (φ_orb ξ)).2 (J₁ d) (J₂ d) τ₀
  have hW_pos_of : ∀ φ ∈ uIcc (φB d) (φStar d), φ ≠ φStar d → 0 < W_d φ := fun φ hφ hne ↦
    (quadratic_sandwich_of_deriv2 hWd_derivs hWd_S hWd'_S (hWd''_pos φ_min hφ_min_mem)
      (lt_of_lt_of_le (hWd''_pos φ_min hφ_min_mem) (hφ_max_le hφ_min_mem))
      (fun r hr ↦ hφ_min_le hr) (fun r hr ↦ hφ_max_le hr) hφ hne).1
  refine ⟨mem_slowManifold_iff.mpr ⟨by simp, by simpa using hneut_S⟩, γ, ?_, ?_, ?_⟩
  · have hu0_sq : uB d ^ 2 = 2 * W_d (φB d) := by
      have hE' := hE_m; simp only [energyFull_def] at hE'
      have hWB : W_d (φB d) =
          (c₁B d + c₂B d) / (1 - d * c₁B d - lam * d * c₂B d) - Q * φB d - EStar := by
        simp [W_d, hCB_eq]
      rw [hWB]; dsimp only [EStar]; linarith
    have hWB_pos := hW_pos_of (φB d) left_mem_uIcc hφ_ne
    have hu_sgn_eq : Real.sign (uB d) = sgn_u := by
      rw [hu_sgn, hq_sgn, ← hsign0, ← hφ_sgn]; rfl
    have hu0_eq : u_orb 0 = uB d := by
      dsimp only [u_orb]; rw [hφ_orb0, ← hu0_sq, Real.sqrt_sq_eq_abs, ← hu_sgn_eq]
      have huB_ne : uB d ≠ 0 := fun h ↦ by rw [h] at hu0_sq; linarith
      rcases huB_ne.lt_or_gt with hlt | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
    ext i; fin_cases i <;> simp [γ, hφ_orb0, hu0_eq, hCB_eq]
  · intro ξ hξ; obtain ⟨hφ_in, hφ_neS, hφ_d⟩ := hφ_orb_step ξ hξ
    have hb := hbox_d (φ_orb ξ) (hu_sub hφ_in); have hW_pos := hW_pos_of (φ_orb ξ) hφ_in hφ_neS
    have hsq_ne : Real.sqrt (2 * W_d (φ_orb ξ)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hu_d : HasDerivAt u_orb (-z₁ * (C_sol d (φ_orb ξ)).1 - z₂ * (C_sol d (φ_orb ξ)).2 - Q) ξ :=
      (((((hWd_derivs (φ_orb ξ) hφ_in).1.comp ξ hφ_d).const_mul 2).sqrt
        (by change 2 * W_d (φ_orb ξ) ≠ 0; linarith)).const_mul sgn_u).congr_deriv (by
          dsimp only [W_d', Function.comp_apply, sgn_u] at *
          field_simp [hsq_ne]
          linear_combination
            -(z₁ * (C_sol d (φ_orb ξ)).1 + z₂ * (C_sol d (φ_orb ξ)).2 + Q) * hsgn_sq)
    have hc_ode := hC_ode (φ_orb ξ) (hu_sub hφ_in)
    have hγ_pi : HasFDerivAt γ (ContinuousLinearMap.pi fun i : Fin 7 ↦
        ContinuousLinearMap.toSpanSingleton ℝ (limitingFastField z₁ z₂ lam Q d (γ ξ) i)) ξ := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · change HasFDerivAt (fun t ↦ γ t 0)
          (ContinuousLinearMap.toSpanSingleton ℝ (limitingFastField z₁ z₂ lam Q d (γ ξ) 0)) ξ
        simpa only [γ, stateVec_zero, limitingFastField_zero, stateVec_one, u_orb, sgn_u]
          using hφ_d.hasFDerivAt
      · change HasFDerivAt (fun t ↦ γ t 1)
          (ContinuousLinearMap.toSpanSingleton ℝ (limitingFastField z₁ z₂ lam Q d (γ ξ) 1)) ξ
        simpa only [γ, stateVec_one, limitingFastField_one, stateVec_two, stateVec_three]
          using hu_d.hasFDerivAt
      · change HasFDerivAt (fun t ↦ γ t 2)
          (ContinuousLinearMap.toSpanSingleton ℝ (limitingFastField z₁ z₂ lam Q d (γ ξ) 2)) ξ
        simpa only [γ, stateVec_two, limitingFastField_two, stateVec_one, stateVec_three, u_orb,
          sgn_u, Function.comp_def] using (hc_ode.1.comp ξ hφ_d).hasFDerivAt
      · change HasFDerivAt (fun t ↦ γ t 3)
          (ContinuousLinearMap.toSpanSingleton ℝ (limitingFastField z₁ z₂ lam Q d (γ ξ) 3)) ξ
        simpa only [γ, stateVec_three, limitingFastField_three, stateVec_one, stateVec_two, u_orb,
          sgn_u, Function.comp_def] using (hc_ode.2.comp ξ hφ_d).hasFDerivAt
      · change HasFDerivAt (fun t ↦ γ t 4)
          (ContinuousLinearMap.toSpanSingleton ℝ (limitingFastField z₁ z₂ lam Q d (γ ξ) 4)) ξ
        simpa only [γ, stateVec_four, limitingFastField_four]
          using (hasDerivAt_const ξ (J₁ d)).hasFDerivAt
      · change HasFDerivAt (fun t ↦ γ t 5)
          (ContinuousLinearMap.toSpanSingleton ℝ (limitingFastField z₁ z₂ lam Q d (γ ξ) 5)) ξ
        simpa only [γ, stateVec_five, limitingFastField_five]
          using (hasDerivAt_const ξ (J₂ d)).hasFDerivAt
      · change HasFDerivAt (fun t ↦ γ t 6)
          (ContinuousLinearMap.toSpanSingleton ℝ (limitingFastField z₁ z₂ lam Q d (γ ξ) 6)) ξ
        simpa only [γ, stateVec_six, limitingFastField_six]
          using (hasDerivAt_const ξ τ₀).hasFDerivAt
    refine ⟨hγ_pi.hasDerivAt.congr_deriv (by ext i; fin_cases i <;> simp),
      by simpa only [γ, stateVec_two] using lt_of_lt_of_le hm₁_pos hb.1,
      by simpa only [γ, stateVec_three] using lt_of_lt_of_le hm₂_pos hb.2.2.1,
      by simpa only [γ, stateVec_two, stateVec_three] using hb.2.2.2.2⟩
  · set l := if dir = 1 then (atTop : Filter ℝ) else atBot
    have hC_cont_S : ContinuousAt (C_sol d) (φStar d) :=
      (hC_ode (φStar d) hφS_mem).1.continuousAt.prodMk (hC_ode (φStar d) hφS_mem).2.continuousAt
    have ht_C : Tendsto (fun ξ ↦ C_sol d (φ_orb ξ)) l (nhds (c₁Star d, c₂Star d)) :=
      hC_init ▸ (hC_cont_S.tendsto.comp hφ_orb_lim)
    have ht_W : Tendsto (fun ξ ↦ W_d (φ_orb ξ)) l (nhds 0) := by
      have hD_ne : 1 - d * (C_sol d (φStar d)).1 - lam * d * (C_sol d (φStar d)).2 ≠ 0 :=
        (hbox_d (φStar d) hφS_mem).2.2.2.2.ne'
      have hD_c :
          ContinuousAt (fun φ ↦ 1 - d * (C_sol d φ).1 - lam * d * (C_sol d φ).2) (φStar d) :=
        (continuousAt_const.sub (continuousAt_const.mul hC_cont_S.fst)).sub
          (continuousAt_const.mul hC_cont_S.snd)
      exact hWd_S ▸ (((((hC_cont_S.fst.add hC_cont_S.snd).div hD_c hD_ne).sub
        (continuousAt_const.mul continuousAt_id)).sub continuousAt_const).tendsto.comp hφ_orb_lim)
    have ht_u : Tendsto u_orb l (nhds 0) := by
      have hc_u : Continuous (fun w : ℝ ↦ sgn_u * Real.sqrt (2 * w)) := by fun_prop
      simpa [u_orb, Function.comp_def] using hc_u.continuousAt.tendsto.comp ht_W
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    exacts [by simpa [γ] using hφ_orb_lim, by simpa [γ] using ht_u,
      by simpa [γ, Function.comp_def] using continuous_fst.continuousAt.tendsto.comp ht_C,
      by simpa [γ, Function.comp_def] using continuous_snd.continuousAt.tendsto.comp ht_C,
      by simpa [γ] using tendsto_const_nhds, by simpa [γ] using tendsto_const_nhds,
      by simpa [γ] using tendsto_const_nhds]

/-- Three-dimensional tangent space to any boundary manifold $B_k = \{\phi = \phi_0, c_1 = c_{10},
c_2 = c_{20}, \tau = \tau_0\}$ in $\mathbb{R}^7$: $\{v \mid v_0 = v_2 = v_3 = v_6 = 0\}$. -/
def boundaryTangent : Submodule ℝ (Fin 7 → ℝ) where
  carrier := {v | v 0 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 6 = 0}
  add_mem' := by rintro v w ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩; simp [h1, h2, h3, h4, k1, k2, k3, k4]
  zero_mem' := by simp
  smul_mem' := by rintro a v ⟨h1, h2, h3, h4⟩; simp [h1, h2, h3, h4]

/-- Membership characterization for `boundaryTangent`. -/
@[simp] lemma mem_boundaryTangent_iff {v : Fin 7 → ℝ} :
    v ∈ boundaryTangent ↔ v 0 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 6 = 0 := by rfl

/-- Characterization of `boundarySet` as an affine translate of `boundaryTangent`, together with
$\dim \text{`boundaryTangent`} = 3$. -/
theorem boundarySet_eq_affine_and_finrank (φ₀ c₁₀ c₂₀ τ₀ : ℝ) :
    (∀ x : Fin 7 → ℝ, x ∈ boundarySet φ₀ c₁₀ c₂₀ τ₀ ↔
      x - stateVec φ₀ 0 c₁₀ c₂₀ 0 0 τ₀ ∈ boundaryTangent) ∧
    Module.finrank ℝ boundaryTangent = 3 := by
  refine ⟨fun x ↦ by simp [mem_boundarySet_iff, sub_eq_zero], ?_⟩
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] boundaryTangent := LinearEquiv.ofLinearMap
    { toFun := fun w ↦ ⟨stateVec 0 (w 0) 0 0 (w 1) (w 2) 0, by simp⟩
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun a u ↦ by ext i; fin_cases i <;> simp }
    { toFun := fun v ↦ ![v.1 1, v.1 4, v.1 5]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun a u ↦ by ext i; fin_cases i <;> rfl }
    (LinearMap.ext fun v ↦ by
      obtain ⟨v, h0, h2, h3, h6⟩ := v; ext i; fin_cases i <;> simp [h0, h2, h3, h6])
    (LinearMap.ext fun w ↦ by ext i; fin_cases i <;> simp)
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- Transversality of the stable or unstable manifold $W^{s/u}(\mathscr{Z})$ with a boundary
manifold $B_k$: near any intersection point $x_0 \in B_k$ with $u_0 = x_0(1) \neq 0$ and
$c_1, c_2, 1 - d c_1 - \lambda d c_2 > 0$, any scalar defining function
$G(x) = \mathcal{E}(x) - E^*(x_0, x_2, x_3)$ of the fast energy sheet (where $E^*$ depends smoothly
only on $(\phi, c_1, c_2)$) has nonzero partial derivative $-u_0 \neq 0$ along $e_1 \in T_{x_0} B_k$
and hence $\ker(DG(x_0)) + T_{x_0} B_k = \mathbb{R}^7$. -/
theorem fastManifold_transverse_boundary {lam Q d : ℝ} {x₀ : Fin 7 → ℝ}
    {EStar : (Fin 3 → ℝ) → ℝ} {LStar : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hu₀ : x₀ 1 ≠ 0) (hD : 1 - d * x₀ 2 - lam * d * x₀ 3 ≠ 0)
    (hEStar : HasFDerivAt EStar LStar ![x₀ 0, x₀ 2, x₀ 3]) :
    let G : (Fin 7 → ℝ) → ℝ := fun x ↦
      energyFull lam Q d (x 0) (x 1) (x 2) (x 3) - EStar ![x 0, x 2, x 3]
    ∃ LG : (Fin 7 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt G LG x₀ ∧ LG (stateVec 0 1 0 0 0 0 0) = -x₀ 1 ∧
      LG (stateVec 0 1 0 0 0 0 0) ≠ 0 ∧ stateVec 0 1 0 0 0 0 0 ∈ boundaryTangent ∧
      LinearMap.ker LG.toLinearMap ⊔ boundaryTangent = ⊤ := by
  intro G
  let pr : Fin 7 → (Fin 7 → ℝ) →L[ℝ] ℝ := fun k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) k
  have hpr : ∀ k, HasFDerivAt (fun x : Fin 7 → ℝ ↦ x k) (pr k) x₀ := fun k ↦ (pr k).hasFDerivAt
  have hD_f : HasFDerivAt (fun x : Fin 7 → ℝ ↦ 1 - d * x 2 - lam * d * x 3)
      (-(d • pr 2) - (lam * d) • pr 3) x₀ :=
    (((hasFDerivAt_const (1 : ℝ) x₀).fun_sub ((hpr 2).const_mul d)).fun_sub
      ((hpr 3).const_mul (lam * d))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [pr])
  let LE : (Fin 7 → ℝ) →L[ℝ] ℝ :=
    ((x₀ 2 + x₀ 3) •
        (-((1 - d * x₀ 2 - lam * d * x₀ 3) ^ 2)⁻¹ • (-(d • pr 2) - (lam * d) • pr 3)) +
      (1 - d * x₀ 2 - lam * d * x₀ 3)⁻¹ • (pr 2 + pr 3)) - (x₀ 1) • pr 1 - Q • pr 0
  have hE_f : HasFDerivAt (fun x : Fin 7 → ℝ ↦ energyFull lam Q d (x 0) (x 1) (x 2) (x 3))
      LE x₀ := by
    rw [show (fun x : Fin 7 → ℝ ↦ energyFull lam Q d (x 0) (x 1) (x 2) (x 3)) =
      fun x ↦ (x 2 + x 3) * (1 - d * x 2 - lam * d * x 3)⁻¹ - (2⁻¹ : ℝ) * x 1 ^ 2 - Q * x 0 by
      ext x; rw [energyFull_def, div_eq_mul_inv]; ring]
    exact ((((hpr 2).fun_add (hpr 3)).fun_mul
      ((hasStrictDerivAt_inv hD).hasDerivAt.comp_hasFDerivAt x₀ hD_f)).fun_sub
      ((((hpr 1).pow 2).const_mul (2⁻¹ : ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [pr]; ring))).fun_sub ((hpr 0).const_mul Q)
  let proj023 : (Fin 7 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi ![pr 0, pr 2, pr 3]
  have hproj_val : proj023 x₀ = ![x₀ 0, x₀ 2, x₀ 3] := by ext i; fin_cases i <;> rfl
  have hES_comp :
      HasFDerivAt (fun x : Fin 7 → ℝ ↦ EStar ![x 0, x 2, x 3]) (LStar.comp proj023) x₀ := by
    convert (hproj_val ▸ hEStar).comp x₀ proj023.hasFDerivAt using 1
    ext x; dsimp only [Function.comp_def]; congr 1; ext i; fin_cases i <;> rfl
  let LG : (Fin 7 → ℝ) →L[ℝ] ℝ := LE - LStar.comp proj023
  have he1_val : LG (stateVec 0 1 0 0 0 0 0) = -x₀ 1 := by
    have h0 : proj023 (stateVec 0 1 0 0 0 0 0) = 0 := by ext i; fin_cases i <;> simp [proj023, pr]
    simp [LG, LE, pr, h0]
  refine ⟨LG, hE_f.fun_sub hES_comp, he1_val, he1_val ▸ neg_ne_zero.mpr hu₀, by simp, ?_⟩
  rw [eq_top_iff]; intro w _; rw [Submodule.mem_sup]
  let c : ℝ := -(LG w / x₀ 1)
  refine ⟨w - c • stateVec 0 1 0 0 0 0 0, ?_, c • stateVec 0 1 0 0 0 0 0,
    Submodule.smul_mem _ c (by simp), sub_add_cancel _ _⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul, he1_val, smul_eq_mul]
  dsimp only [c]; field_simp [hu₀]; ring

/-- Unified general-$Q$ boundary-layer and internal-layer theorem: combines full-$d$ IFT matching,
$o(d)$ expansions of $(\phi^*(d), c_1^*(d), c_2^*(d), u_B(d))$, existence of the heteroclinic
trajectory on $W^s(\mathscr{Z})$ (`dir = 1`) or $W^u(\mathscr{Z})$ (`dir = -1`) for arbitrary
$J_1(d), J_2(d)$, $\omega$- and $\alpha$-limit uniqueness via `fastOrbitToSlow_matching`, and
transversality with $B_k$ via `fastManifold_transverse_boundary`. -/
theorem fastLayer_master {z₁ z₂ lam Q φB0 φB1 c₁B0 c₁B1 c₂B0 c₂B1 φ₀Star dir : ℝ}
    {φB c₁B c₂B : ℝ → ℝ} (J₁ J₂ : ℝ → ℝ) (τ₀ : ℝ)
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0)
    (hφB0 : φB 0 = φB0) (hc₁B0 : c₁B 0 = c₁B0) (hc₂B0 : c₂B 0 = c₂B0)
    (hφB : HasStrictDerivAt φB φB1 0) (hc₁B : HasStrictDerivAt c₁B c₁B1 0)
    (hc₂B : HasStrictDerivAt c₂B c₂B1 0)
    (hφ₀ : fastEquilFunc z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star = 0)
    (hq : z₁ * c₁B0 + z₂ * c₂B0 + Q ≠ 0) (hdir : dir = 1 ∨ dir = -1) :
    let c₁₀Star := c₁B0 * Real.exp (z₁ * (φB0 - φ₀Star))
    let c₂₀Star := c₂B0 * Real.exp (z₂ * (φB0 - φ₀Star))
    let φ₁Star := fastPhi1 z₁ z₂ lam Q φB1 c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star c₂₀Star
    let c₁₁Star := fastC11 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star
    let c₂₁Star := fastC21 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star
    let u₀Star := fastU0 z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star dir
    let u₁Star :=
      fastU1 lam Q φB1 c₁B0 c₁B1 c₂B0 c₂B1 φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀Star
    ∃ φStar c₁Star c₂Star uB : ℝ → ℝ,
      φStar 0 = φ₀Star ∧ c₁Star 0 = c₁₀Star ∧ c₂Star 0 = c₂₀Star ∧ uB 0 = u₀Star ∧
      HasStrictDerivAt φStar φ₁Star 0 ∧ HasStrictDerivAt c₁Star c₁₁Star 0 ∧
      HasStrictDerivAt c₂Star c₂₁Star 0 ∧ HasStrictDerivAt uB u₁Star 0 ∧
      ((fun d ↦ φStar d - (φ₀Star + φ₁Star * d)) =o[nhds 0] id) ∧
      ((fun d ↦ c₁Star d - (c₁₀Star + c₁₁Star * d)) =o[nhds 0] id) ∧
      ((fun d ↦ c₂Star d - (c₂₀Star + c₂₁Star * d)) =o[nhds 0] id) ∧
      ((fun d ↦ uB d - (u₀Star + u₁Star * d)) =o[nhds 0] id) ∧
      ∀ᶠ d in nhds 0,
        let x₀ := stateVec (φB d) (uB d) (c₁B d) (c₂B d) (J₁ d) (J₂ d) τ₀
        let pStar := stateVec (φStar d) 0 (c₁Star d) (c₂Star d) (J₁ d) (J₂ d) τ₀
        x₀ ∈ boundarySet (φB d) (c₁B d) (c₂B d) τ₀ ∧ pStar ∈ slowManifold z₁ z₂ Q ∧
        isFastOrbitToSlow z₁ z₂ lam Q d x₀ pStar dir ∧
        uB d ≠ 0 ∧ 0 < 1 - d * c₁B d - lam * d * c₂B d ∧
        (∀ EStar : (Fin 3 → ℝ) → ℝ, ∀ LStar : (Fin 3 → ℝ) →L[ℝ] ℝ,
          HasFDerivAt EStar LStar ![x₀ 0, x₀ 2, x₀ 3] →
          ∃ LG : (Fin 7 → ℝ) →L[ℝ] ℝ,
            HasFDerivAt (fun x ↦ energyFull lam Q d (x 0) (x 1) (x 2) (x 3) -
              EStar ![x 0, x 2, x 3]) LG x₀ ∧
            LinearMap.ker LG.toLinearMap ⊔ boundaryTangent = ⊤) := by
  intro c₁₀Star c₂₀Star φ₁Star c₁₁Star c₂₁Star u₀Star u₁Star
  obtain ⟨φStar, c₁Star, c₂Star, uB, hφ0_eq, hc10_eq, hc20_eq, huB0,
    hφd, hc1d, hc2d, huBd, ho_φ, ho_c1, ho_c2, ho_u, hev_ift⟩ :=
    fastLayer_ift_expansion (lam := lam) hz₁ hz₂ hc₁ hc₂ hφB0 hc₁B0 hc₂B0 hφB hc₁B hc₂B hφ₀ hq hdir
  have hev_orb := exists_fastOrbitToSlow (J₁ := J₁) (J₂ := J₂) τ₀ hz₁ hz₂ hc₁ hc₂
    hφB0 hc₁B0 hc₂B0 hφB.hasDerivAt.continuousAt hc₁B.hasDerivAt.continuousAt
    hc₂B.hasDerivAt.continuousAt hφ0_eq hc10_eq hc20_eq
    hφd.hasDerivAt.continuousAt hc1d.hasDerivAt.continuousAt hc2d.hasDerivAt.continuousAt
    hφ₀ hq hdir (hev_ift.mono fun _ hd ↦
      ⟨hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1,
       hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2⟩)
  refine ⟨φStar, c₁Star, c₂Star, uB, hφ0_eq, hc10_eq, hc20_eq, huB0,
    hφd, hc1d, hc2d, huBd, ho_φ, ho_c1, ho_c2, ho_u, ?_⟩
  filter_upwards [hev_ift, hev_orb] with d hd horb
  refine ⟨by simp, ?_, horb, hd.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.1, fun EStar LStar hES ↦ ?_⟩
  · rw [mem_slowManifold_iff]; simp only [stateVec_one, stateVec_two, stateVec_three]
    exact ⟨trivial, hd.2.2.2.2.2.2.2.2.1⟩
  · obtain ⟨LG, hLG, -, -, -, hsup⟩ := fastManifold_transverse_boundary
      (lam := lam) (Q := Q) (d := d)
      (x₀ := stateVec (φB d) (uB d) (c₁B d) (c₂B d) (J₁ d) (J₂ d) τ₀)
      (by simpa using hd.2.2.2.2.2.2.2.2.2.2.1) (by simpa using hd.2.2.1.ne') hES
    exact ⟨LG, hLG, hsup⟩


end Papers.arxiv_2203_09113
