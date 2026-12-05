module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Huy, Peter E. Kloeden, Christian
   Pötzsche, "Forward and Pullback Dynamics of Nonautonomous Integrodifference Equations: Basic
   Constructions", arXiv:2205.05556 (v1), https://arxiv.org/abs/2205.05556, DOI:
   https://doi.org/10.1007/s10884-020-09887-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05556.AttractorDefs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Kernel Hypotheses and Nemytskii and Urysohn Operators for Integrodifference Equations

Continuous-function state spaces, hypotheses $(H_1)$--$(H_4)$, Nemytskii superposition operators,
and Urysohn integral operators from Section 5 of `arXiv:2205.05556v1`, formalized under standard
Lean axioms.

## Main declarations

* `EucSpace`, `ideStateSet`: Euclidean space $\mathbb{R}^d$ and continuous-map state set
  $U = \{u \in C(\Omega, \mathbb{R}^d) : \forall x, u(x) \in Z\}$.
* `HypH1`, `HypH2`, `HypH3`, `urysohnBound`, `HypH4At`, `HypH4`: kernel and nonlinearity
  hypotheses $(H_1)$--$(H_4)$ and uniform majorant integral bound $\rho$.
* `nemytskiiOp`, `norm_nemytskiiOp_le`, `norm_nemytskiiOp_sub_le`, `hasDarboWith_nemytskiiOp`,
  `darboConst_nemytskiiOp_le`: Nemytskii operator $\mathscr{G}$ and its supremum-norm, Lipschitz,
  and Darbo-constant bounds.
* `urysohnOp`, `norm_urysohnOp_le`, `continuousOn_urysohnOp`, `hasDarboWith_urysohnOp`,
  `isCompletelyContinuousOn_urysohnOp`, `norm_urysohnOp_sub_le`: Urysohn integral operator
  $\mathscr{K}$, complete continuity via Arzelà--Ascoli, and local Lipschitz bounds.

## Source correspondence

* `ForwardPullbackDynamics.tex`, Section 5:
  * State space and operators (L1157--1170): `EucSpace`, `ideStateSet`, `nemytskiiOp`,
    `urysohnOp`.
  * Hypotheses $(H_1)$--$(H_3)$ (L1210--1230) and $(H_4)$ (L1336--1344): `HypH1`, `HypH2`,
    `HypH3`, `urysohnBound`, `HypH4At`, `HypH4`.
  * Nemytskii estimates (, L1231--1237, L1285): `norm_nemytskiiOp_le`,
    `norm_nemytskiiOp_sub_le`, `hasDarboWith_nemytskiiOp`, `darboConst_nemytskiiOp_le`.
  * Urysohn estimates and complete continuity (, L1238--1243) and local Lipschitz
    estimate (L1398--1405): `norm_urysohnOp_le`, `continuousOn_urysohnOp`,
    `hasDarboWith_urysohnOp`, `isCompletelyContinuousOn_urysohnOp`, `norm_urysohnOp_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology MeasureTheory
open scoped NNReal ENNReal BoundedContinuousFunction

/-! ### Euclidean state space and kernel hypotheses -/

/-- Canonical $d$-dimensional Euclidean space $\mathbb{R}^d$ with the $\ell^2$ norm. -/
abbrev EucSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- State space $U := \{u \in C(\Omega, \mathbb{R}^d) : u(x) \in Z \ \forall x \in \Omega\}$. -/
def ideStateSet (Ω : Type*) [TopologicalSpace Ω] {d : ℕ} (Z : Set (EucSpace d)) :
    Set C(Ω, EucSpace d) := {u : C(Ω, EucSpace d) | ∀ x : Ω, u x ∈ Z}
lemma ideStateSet_def (Ω : Type*) [TopologicalSpace Ω] {d : ℕ} (Z : Set (EucSpace d)) :
    ideStateSet Ω Z = {u : C(Ω, EucSpace d) | ∀ x : Ω, u x ∈ Z} := by rfl
@[simp] lemma mem_ideStateSet_iff {Ω : Type*} [TopologicalSpace Ω] {d : ℕ} {Z : Set (EucSpace d)}
    {u : C(Ω, EucSpace d)} : u ∈ ideStateSet Ω Z ↔ ∀ x : Ω, u x ∈ Z := by rfl

lemma ideStateSet_nonempty {Ω : Type*} [TopologicalSpace Ω] {d : ℕ} {Z : Set (EucSpace d)}
    (hZ : Z.Nonempty) : (ideStateSet Ω Z).Nonempty :=
  ⟨ContinuousMap.const Ω hZ.some, fun _ ↦ hZ.some_mem⟩

lemma isClosed_ideStateSet {Ω : Type*} [TopologicalSpace Ω] {d : ℕ} {Z : Set (EucSpace d)}
    (hZ : IsClosed Z) : IsClosed (ideStateSet Ω Z) := by
  have heq : ideStateSet Ω Z = ⋂ x : Ω, (fun u : C(Ω, EucSpace d) ↦ u x) ⁻¹' Z := by ext u; simp
  exact heq ▸ isClosed_iInter fun x ↦ hZ.preimage (continuous_eval_const x)

section Hypotheses
variable {Ω : Type*} {d : ℕ}

/-- Boundedness and uniform Lipschitz condition on $g : \Omega \times Z \to \mathbb{R}^d$. -/
def HypH1 [TopologicalSpace Ω] (g : Ω → EucSpace d → EucSpace d) (Z : Set (EucSpace d))
    (γ ℓ : ℝ) : Prop :=
  (∀ z ∈ Z, Continuous (fun x ↦ g x z)) ∧ 0 ≤ γ ∧ 0 ≤ ℓ ∧ (∀ x : Ω, ∀ z ∈ Z, ‖g x z‖ ≤ γ) ∧
    ∀ x : Ω, ∀ z ∈ Z, ∀ z' ∈ Z, ‖g x z - g x z'‖ ≤ ℓ * ‖z - z'‖
lemma hypH1_def [TopologicalSpace Ω] (g : Ω → EucSpace d → EucSpace d) (Z : Set (EucSpace d))
    (γ ℓ : ℝ) : HypH1 g Z γ ℓ = ((∀ z ∈ Z, Continuous (fun x ↦ g x z)) ∧ 0 ≤ γ ∧ 0 ≤ ℓ ∧
      (∀ x : Ω, ∀ z ∈ Z, ‖g x z‖ ≤ γ) ∧
      ∀ x : Ω, ∀ z ∈ Z, ∀ z' ∈ Z, ‖g x z - g x z'‖ ≤ ℓ * ‖z - z'‖) := by rfl
@[simp] lemma hypH1_iff [TopologicalSpace Ω] {g : Ω → EucSpace d → EucSpace d}
    {Z : Set (EucSpace d)} {γ ℓ : ℝ} :
    HypH1 g Z γ ℓ ↔ (∀ z ∈ Z, Continuous (fun x ↦ g x z)) ∧ 0 ≤ γ ∧ 0 ≤ ℓ ∧
      (∀ x : Ω, ∀ z ∈ Z, ‖g x z‖ ≤ γ) ∧
      ∀ x : Ω, ∀ z ∈ Z, ∀ z' ∈ Z, ‖g x z - g x z'‖ ≤ ℓ * ‖z - z'‖ := by rfl

/-- Carathéodory regularity and uniform $L^1$-equicontinuity on the Urysohn kernel $k$. -/
def HypH2 [PseudoMetricSpace Ω] [MeasurableSpace Ω] (μ : Measure Ω)
    (k : Ω → Ω → EucSpace d → EucSpace d) (Z : Set (EucSpace d)) : Prop :=
  (∀ x : Ω, ∀ z ∈ Z, Measurable (fun y ↦ k x y z)) ∧
    (∀ᵐ y ∂μ, ∀ x : Ω, ContinuousOn (fun z ↦ k x y z) Z) ∧
    ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x x₀ : Ω, dist x x₀ < δ →
      ∫ y, sSup ((fun z ↦ ‖k x y z - k x₀ y z‖) '' (Z ∩ Metric.closedBall 0 r)) ∂μ < ε
lemma hypH2_def [PseudoMetricSpace Ω] [MeasurableSpace Ω] (μ : Measure Ω)
    (k : Ω → Ω → EucSpace d → EucSpace d) (Z : Set (EucSpace d)) :
    HypH2 μ k Z = ((∀ x : Ω, ∀ z ∈ Z, Measurable (fun y ↦ k x y z)) ∧
      (∀ᵐ y ∂μ, ∀ x : Ω, ContinuousOn (fun z ↦ k x y z) Z) ∧
      ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x x₀ : Ω, dist x x₀ < δ →
        ∫ y, sSup ((fun z ↦ ‖k x y z - k x₀ y z‖) ''
          (Z ∩ Metric.closedBall 0 r)) ∂μ < ε) := by rfl
@[simp] lemma hypH2_iff [PseudoMetricSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω}
    {k : Ω → Ω → EucSpace d → EucSpace d} {Z : Set (EucSpace d)} :
    HypH2 μ k Z ↔ (∀ x : Ω, ∀ z ∈ Z, Measurable (fun y ↦ k x y z)) ∧
      (∀ᵐ y ∂μ, ∀ x : Ω, ContinuousOn (fun z ↦ k x y z) Z) ∧
      ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x x₀ : Ω, dist x x₀ < δ →
        ∫ y, sSup ((fun z ↦ ‖k x y z - k x₀ y z‖) '' (Z ∩ Metric.closedBall 0 r)) ∂μ < ε := by rfl

/-- Integrable majorant condition on the Urysohn kernel $k$ and dominating bound $\kappa$. -/
def HypH3 [MeasurableSpace Ω] (μ : Measure Ω) (k : Ω → Ω → EucSpace d → EucSpace d)
    (Z : Set (EucSpace d)) (κ : Ω → Ω → ℝ) : Prop :=
  (∀ x y, 0 ≤ κ x y) ∧ (∀ x : Ω, Integrable (fun y ↦ κ x y) μ) ∧
    BddAbove (Set.range fun x : Ω ↦ ∫ y, κ x y ∂μ) ∧ ∀ᵐ y ∂μ, ∀ x : Ω, ∀ z ∈ Z, ‖k x y z‖ ≤ κ x y
lemma hypH3_def [MeasurableSpace Ω] (μ : Measure Ω) (k : Ω → Ω → EucSpace d → EucSpace d)
    (Z : Set (EucSpace d)) (κ : Ω → Ω → ℝ) :
    HypH3 μ k Z κ = ((∀ x y, 0 ≤ κ x y) ∧ (∀ x : Ω, Integrable (fun y ↦ κ x y) μ) ∧
      BddAbove (Set.range fun x : Ω ↦ ∫ y, κ x y ∂μ) ∧
      ∀ᵐ y ∂μ, ∀ x : Ω, ∀ z ∈ Z, ‖k x y z‖ ≤ κ x y) := by rfl
@[simp] lemma hypH3_iff [MeasurableSpace Ω] {μ : Measure Ω}
    {k : Ω → Ω → EucSpace d → EucSpace d} {Z : Set (EucSpace d)} {κ : Ω → Ω → ℝ} :
    HypH3 μ k Z κ ↔ (∀ x y, 0 ≤ κ x y) ∧ (∀ x : Ω, Integrable (fun y ↦ κ x y) μ) ∧
      BddAbove (Set.range fun x : Ω ↦ ∫ y, κ x y ∂μ) ∧
      ∀ᵐ y ∂μ, ∀ x : Ω, ∀ z ∈ Z, ‖k x y z‖ ≤ κ x y := by rfl

/-- Uniform integral bound $\rho := \sup_{x \in \Omega} \int_\Omega \kappa(x,y)\,d\mu(y)$. -/
noncomputable def urysohnBound [MeasurableSpace Ω] (μ : Measure Ω) (κ : Ω → Ω → ℝ) : ℝ :=
  ⨆ x : Ω, ∫ y, κ x y ∂μ
lemma urysohnBound_def [MeasurableSpace Ω] (μ : Measure Ω) (κ : Ω → Ω → ℝ) :
    urysohnBound μ κ = ⨆ x : Ω, ∫ y, κ x y ∂μ := by rfl
lemma urysohnBound_nonneg [MeasurableSpace Ω] {μ : Measure Ω} {κ : Ω → Ω → ℝ}
    (hκ : ∀ x y, 0 ≤ κ x y) : 0 ≤ urysohnBound μ κ :=
  Real.iSup_nonneg fun x ↦ integral_nonneg (hκ x)
lemma integral_le_urysohnBound [MeasurableSpace Ω] {μ : Measure Ω} {κ : Ω → Ω → ℝ}
    (hbdd : BddAbove (Set.range fun x : Ω ↦ ∫ y, κ x y ∂μ)) (x : Ω) :
    ∫ y, κ x y ∂μ ≤ urysohnBound μ κ := le_ciSup hbdd x

/-- Local Lipschitz kernel condition at radius $r$ on $Z \cap \bar B_r(0)$. -/
def HypH4At [MeasurableSpace Ω] (μ : Measure Ω) (k : Ω → Ω → EucSpace d → EucSpace d)
    (Z : Set (EucSpace d)) (r : ℝ) (lam : Ω → Ω → ℝ) : Prop :=
  (∀ x y, 0 ≤ lam x y) ∧ (∀ x : Ω, Integrable (fun y ↦ lam x y) μ) ∧
    BddAbove (Set.range fun x : Ω ↦ ∫ y, lam x y ∂μ) ∧
    ∀ᵐ y ∂μ, ∀ x : Ω, ∀ z ∈ Z ∩ Metric.closedBall 0 r, ∀ z' ∈ Z ∩ Metric.closedBall 0 r,
      ‖k x y z - k x y z'‖ ≤ lam x y * ‖z - z'‖
lemma hypH4At_def [MeasurableSpace Ω] (μ : Measure Ω) (k : Ω → Ω → EucSpace d → EucSpace d)
    (Z : Set (EucSpace d)) (r : ℝ) (lam : Ω → Ω → ℝ) :
    HypH4At μ k Z r lam = ((∀ x y, 0 ≤ lam x y) ∧ (∀ x : Ω, Integrable (fun y ↦ lam x y) μ) ∧
      BddAbove (Set.range fun x : Ω ↦ ∫ y, lam x y ∂μ) ∧
      ∀ᵐ y ∂μ, ∀ x : Ω, ∀ z ∈ Z ∩ Metric.closedBall 0 r, ∀ z' ∈ Z ∩ Metric.closedBall 0 r,
        ‖k x y z - k x y z'‖ ≤ lam x y * ‖z - z'‖) := by rfl
@[simp] lemma hypH4At_iff [MeasurableSpace Ω] {μ : Measure Ω}
    {k : Ω → Ω → EucSpace d → EucSpace d} {Z : Set (EucSpace d)} {r : ℝ} {lam : Ω → Ω → ℝ} :
    HypH4At μ k Z r lam ↔ (∀ x y, 0 ≤ lam x y) ∧ (∀ x : Ω, Integrable (fun y ↦ lam x y) μ) ∧
      BddAbove (Set.range fun x : Ω ↦ ∫ y, lam x y ∂μ) ∧
      ∀ᵐ y ∂μ, ∀ x : Ω, ∀ z ∈ Z ∩ Metric.closedBall 0 r, ∀ z' ∈ Z ∩ Metric.closedBall 0 r,
        ‖k x y z - k x y z'‖ ≤ lam x y * ‖z - z'‖ := by rfl

/-- Local Lipschitz kernel condition over all positive radii $r > 0$. -/
def HypH4 [MeasurableSpace Ω] (μ : Measure Ω) (k : Ω → Ω → EucSpace d → EucSpace d)
    (Z : Set (EucSpace d)) : Prop := ∀ r : ℝ, 0 < r → ∃ lam : Ω → Ω → ℝ, HypH4At μ k Z r lam
lemma hypH4_def [MeasurableSpace Ω] (μ : Measure Ω) (k : Ω → Ω → EucSpace d → EucSpace d)
    (Z : Set (EucSpace d)) :
    HypH4 μ k Z = ∀ r : ℝ, 0 < r → ∃ lam : Ω → Ω → ℝ, HypH4At μ k Z r lam := by rfl
@[simp] lemma hypH4_iff [MeasurableSpace Ω] {μ : Measure Ω}
    {k : Ω → Ω → EucSpace d → EucSpace d} {Z : Set (EucSpace d)} :
    HypH4 μ k Z ↔ ∀ r : ℝ, 0 < r → ∃ lam : Ω → Ω → ℝ, HypH4At μ k Z r lam := by rfl

end Hypotheses

/-! ### Nemytskii operator $\mathscr{G}_t$ -/

section Nemytskii
variable {Ω : Type*} [TopologicalSpace Ω] {d : ℕ}

lemma continuous_nemytskii {g : Ω → EucSpace d → EucSpace d} {Z : Set (EucSpace d)} {γ ℓ : ℝ}
    (hg : HypH1 g Z γ ℓ) {u : C(Ω, EucSpace d)} (hu : u ∈ ideStateSet Ω Z) :
    Continuous (fun x ↦ g x (u x)) := by
  rcases hypH1_iff.mp hg with ⟨hg_cont, _, hℓ, _, hg_lip⟩
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have h1 := Metric.tendsto_nhds.mp ((hg_cont (u x₀) (hu x₀)).continuousAt (x := x₀))
    (ε / 2) (half_pos hε)
  have h2 := Metric.tendsto_nhds.mp (u.continuous.continuousAt (x := x₀)) (ε / (2 * (ℓ + 1)))
    (div_pos hε (by linarith))
  filter_upwards [h1, h2] with x hx1 hx2
  have hlip : dist (g x (u x)) (g x (u x₀)) ≤ ℓ * dist (u x) (u x₀) := by
    simpa [dist_eq_norm] using hg_lip x (u x) (hu x) (u x₀) (hu x₀)
  have hdiv : ℓ / (ℓ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hne : ℓ + 1 ≠ 0 := by linarith
  have hbound : ℓ * dist (u x) (u x₀) < ε / 2 :=
    calc ℓ * dist (u x) (u x₀) ≤ ℓ * (ε / (2 * (ℓ + 1))) := mul_le_mul_of_nonneg_left hx2.le hℓ
      _ = (ℓ / (ℓ + 1)) * (ε / 2) := by field_simp
      _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right hdiv (half_pos hε)
      _ = ε / 2 := one_mul _
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (hlip.trans_lt hbound) hx1).trans_eq (add_halves ε))

/-- The Nemytskii superposition operator $\mathscr{G}(u)(x) := g(x, u(x))$ on $U$. -/
noncomputable def nemytskiiOp (g : Ω → EucSpace d → EucSpace d) (Z : Set (EucSpace d))
    (u : C(Ω, EucSpace d)) : C(Ω, EucSpace d) :=
  let := Classical.propDecidable
  if h : u ∈ ideStateSet Ω Z ∧ Continuous (fun x ↦ g x (u x)) then ⟨fun x ↦ g x (u x), h.2⟩ else 0
lemma nemytskiiOp_def (g : Ω → EucSpace d → EucSpace d) (Z : Set (EucSpace d))
    (u : C(Ω, EucSpace d)) : nemytskiiOp g Z u =
      let := Classical.propDecidable
      if h : u ∈ ideStateSet Ω Z ∧ Continuous (fun x ↦ g x (u x)) then
        ⟨fun x ↦ g x (u x), h.2⟩ else 0 := by rfl
@[simp] lemma nemytskiiOp_apply_of_continuous {g : Ω → EucSpace d → EucSpace d}
    {Z : Set (EucSpace d)} {u : C(Ω, EucSpace d)} (hu : u ∈ ideStateSet Ω Z)
    (hc : Continuous (fun x ↦ g x (u x))) (x : Ω) : nemytskiiOp g Z u x = g x (u x) := by
  classical simp [nemytskiiOp, hu, hc]
lemma nemytskiiOp_apply_of_mem {g : Ω → EucSpace d → EucSpace d} {Z : Set (EucSpace d)} {γ ℓ : ℝ}
    (hg : HypH1 g Z γ ℓ) {u : C(Ω, EucSpace d)} (hu : u ∈ ideStateSet Ω Z) (x : Ω) :
    nemytskiiOp g Z u x = g x (u x) :=
  nemytskiiOp_apply_of_continuous hu (continuous_nemytskii hg hu) x

/-- Uniform supremum-norm bound $\|\mathscr{G}(u)\| \le \gamma$ on $U$ for compact $\Omega$. -/
lemma norm_nemytskiiOp_le [CompactSpace Ω] {g : Ω → EucSpace d → EucSpace d}
    {Z : Set (EucSpace d)} {γ ℓ : ℝ} (hg : HypH1 g Z γ ℓ) {u : C(Ω, EucSpace d)}
    (hu : u ∈ ideStateSet Ω Z) : ‖nemytskiiOp g Z u‖ ≤ γ :=
  (ContinuousMap.norm_le _ hg.2.1).mpr fun x ↦
    nemytskiiOp_apply_of_mem hg hu x ▸ hg.2.2.2.1 x (u x) (hu x)

/-- Uniform Lipschitz bound $\|\mathscr{G}(u) - \mathscr{G}(v)\| \le \ell \|u - v\|$ on $U$ for
compact $\Omega$. -/
lemma norm_nemytskiiOp_sub_le [CompactSpace Ω] {g : Ω → EucSpace d → EucSpace d}
    {Z : Set (EucSpace d)} {γ ℓ : ℝ} (hg : HypH1 g Z γ ℓ) {u v : C(Ω, EucSpace d)}
    (hu : u ∈ ideStateSet Ω Z) (hv : v ∈ ideStateSet Ω Z) :
    ‖nemytskiiOp g Z u - nemytskiiOp g Z v‖ ≤ ℓ * ‖u - v‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg hg.2.2.1 (norm_nonneg _))).mpr fun x ↦ ?_
  simp only [ContinuousMap.sub_apply, nemytskiiOp_apply_of_mem hg hu,
    nemytskiiOp_apply_of_mem hg hv]
  exact (hg.2.2.2.2 x (u x) (hu x) (v x) (hv x)).trans
    (mul_le_mul_of_nonneg_left (by simpa using ContinuousMap.norm_coe_le_norm (u - v) x) hg.2.2.1)

lemma lipschitzOnWith_nemytskiiOp [CompactSpace Ω] {g : Ω → EucSpace d → EucSpace d}
    {Z : Set (EucSpace d)} {γ ℓ : ℝ} (hg : HypH1 g Z γ ℓ) :
    LipschitzOnWith ℓ.toNNReal (nemytskiiOp g Z) (ideStateSet Ω Z) := fun _ hu _ hv ↦ by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal ℓ hg.2.2.1, ← ENNReal.ofReal_mul hg.2.2.1]
  exact ENNReal.ofReal_le_ofReal (norm_nemytskiiOp_sub_le hg hu hv)

private lemma eKuratowskiMeasure_preimage_val_le {E : Type*} [PseudoMetricSpace E] (S B : Set E) :
    Metric.eKuratowskiMeasure ((Subtype.val : S → E) ⁻¹' B) ≤ Metric.eKuratowskiMeasure B := by
  rw [Metric.eKuratowskiMeasure_def, Metric.eKuratowskiMeasure_def]
  refine le_iInf₂ fun r ⟨n, hn⟩ ↦ ?_; rcases Metric.hasDiamCover_iff.mp hn with ⟨U, hU, hdU⟩
  refine iInf₂_le_of_le r ⟨n, Metric.hasDiamCover_iff.mpr ⟨fun i ↦ (Subtype.val : S → E) ⁻¹' U i,
    fun x hx ↦ by rcases mem_iUnion.mp (hU hx) with ⟨i, hi⟩; exact mem_iUnion.mpr ⟨i, hi⟩,
    fun i ↦ ⟨Metric.isBounded_iff.mpr ⟨r, fun _ hx _ hy ↦
        (Metric.dist_le_diam_of_mem (hdU i).1 hx hy).trans (hdU i).2⟩,
      Metric.diam_le_of_forall_dist_le r.coe_nonneg fun _ hx _ hy ↦
        (Metric.dist_le_diam_of_mem (hdU i).1 hx hy).trans (hdU i).2⟩⟩⟩ le_rfl

/-- On compact $\Omega$, $\mathscr{G}$ is a Darbo map on $U$ with constant $\ell$. -/
lemma hasDarboWith_nemytskiiOp [CompactSpace Ω] {g : Ω → EucSpace d → EucSpace d}
    {Z : Set (EucSpace d)} {γ ℓ : ℝ} (hg : HypH1 g Z γ ℓ) :
    HasDarboWith (nemytskiiOp g Z) (ideStateSet Ω Z) ℓ := by
  rw [hasDarboWith_iff, mapsBoundedOn_iff]
  refine ⟨fun B hB _ ↦ Metric.isBounded_iff.mpr ⟨2 * γ, ?_⟩, hg.2.2.1, fun B hB hB_bdd ↦ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; rw [dist_eq_norm]; exact (norm_sub_le _ _).trans
      (by linarith [norm_nemytskiiOp_le hg (hB hu), norm_nemytskiiOp_le hg (hB hv)])
  · let S := ideStateSet Ω Z; let fsub : S → C(Ω, EucSpace d) := fun u ↦ nemytskiiOp g Z u.1
    have hf_lip : LipschitzWith ℓ.toNNReal fsub :=
      fun u v ↦ lipschitzOnWith_nemytskiiOp hg u.2 v.2
    have himg : fsub '' ((Subtype.val : S → C(Ω, EucSpace d)) ⁻¹' B) = nemytskiiOp g Z '' B := by
      ext y; exact ⟨fun ⟨⟨u, _⟩, hu, h⟩ ↦ ⟨u, hu, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨⟨u, hB hu⟩, hu, h⟩⟩
    have hext : Metric.eKuratowskiMeasure (nemytskiiOp g Z '' B) ≤
        (ℓ.toNNReal : ℝ≥0∞) * Metric.eKuratowskiMeasure B :=
      himg ▸ (hf_lip.eKuratowskiMeasure_image_le _).trans
        (mul_le_mul_of_nonneg_left (eKuratowskiMeasure_preimage_val_le S B) zero_le)
    have htop : (ℓ.toNNReal : ℝ≥0∞) * Metric.eKuratowskiMeasure B ≠ ⊤ := ENNReal.mul_ne_top
      ENNReal.coe_ne_top (Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mpr hB_bdd).ne
    simpa [Metric.kuratowskiMeasure_def, ENNReal.toReal_mul, Real.coe_toNNReal ℓ hg.2.2.1]
      using ENNReal.toReal_mono htop hext

/-- On compact $\Omega$, the Darbo constant of $\mathscr{G}$ on $U$ is at most $\ell$. -/
lemma darboConst_nemytskiiOp_le [CompactSpace Ω] {g : Ω → EucSpace d → EucSpace d}
    {Z : Set (EucSpace d)} {γ ℓ : ℝ} (hg : HypH1 g Z γ ℓ) :
    darboConst (nemytskiiOp g Z) (ideStateSet Ω Z) ≤ ℓ := by
  rw [darboConst_def]
  exact csInf_le ⟨0, fun _ hk ↦ (hasDarboWith_iff.mp hk).2.1⟩ (hasDarboWith_nemytskiiOp hg)

end Nemytskii

/-! ### Urysohn integral operator $\mathscr{K}_t$ -/

section Urysohn

private lemma sSup_image_eq_iSup_of_dense {α : Type*} [TopologicalSpace α] {S : Set α}
    (hS : S.Nonempty) (s : ℕ → S) (hs : DenseRange s) {f : α → ℝ} (hf : ContinuousOn f S)
    {M : ℝ} (hM : ∀ z ∈ S, f z ≤ M) (hf0 : ∀ z ∈ S, 0 ≤ f z) :
    sSup (f '' S) = (⨆ n : ℕ, ENNReal.ofReal (f (s n).1)).toReal := by
  have hBdd : BddAbove (f '' S) := ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hM z hz⟩
  have hM_ne_top : (⨆ n : ℕ, ENNReal.ofReal (f (s n).1)) ≠ ⊤ :=
    ((iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hM (s n).1 (s n).2)).trans_lt
      ENNReal.ofReal_lt_top).ne
  let g : ℝ := (⨆ n : ℕ, ENNReal.ofReal (f (s n).1)).toReal
  refine le_antisymm (csSup_le (hS.image f) ?_) (ENNReal.toReal_le_of_le_ofReal
    ((hf0 (s 0).1 (s 0).2).trans (le_csSup hBdd ⟨(s 0).1, (s 0).2, rfl⟩))
    (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_csSup hBdd ⟨(s n).1, (s n).2, rfl⟩)))
  rintro _ ⟨z, hz, rfl⟩
  have hcl : IsClosed ((fun w : S ↦ f w.1) ⁻¹' Set.Iic g) :=
    isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.mp hf)
  have hsub : range s ⊆ (fun w : S ↦ f w.1) ⁻¹' Set.Iic g := by
    rintro _ ⟨n, rfl⟩; change f (s n).1 ≤ g; rw [← ENNReal.toReal_ofReal (hf0 (s n).1 (s n).2)]
    exact ENNReal.toReal_mono hM_ne_top (le_iSup (fun m ↦ ENNReal.ofReal (f (s m).1)) n)
  exact hcl.closure_subset_iff.mpr hsub (hs ⟨z, hz⟩)

section KernelHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
  {k : Ω → Ω → EucSpace d → EucSpace d} {Z : Set (EucSpace d)} {κ : Ω → Ω → ℝ}

private lemma aestronglyMeasurable_urysohnKernel [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    (hk_meas : ∀ x : Ω, ∀ z ∈ Z, Measurable (fun y ↦ k x y z))
    (hk_cont : ∀ᵐ y ∂μ, ∀ x : Ω, ContinuousOn (fun z ↦ k x y z) Z)
    (x : Ω) {u : C(Ω, EucSpace d)} (hu : u ∈ ideStateSet Ω Z) :
    AEStronglyMeasurable (fun y ↦ k x y (u y)) μ := by
  by_cases hZ : Z.Nonempty
  · have : Nonempty Z := hZ.to_subtype; obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq Z
    let U : ℕ → ℕ → Set Ω := fun n m ↦ {y : Ω | dist (u y) (s m).1 < 1 / ((n : ℝ) + 1)}
    have hU_open : ∀ n m, IsOpen (U n m) := fun _ _ ↦
      isOpen_lt (u.continuous.dist continuous_const) continuous_const
    have hU_cov : ∀ n y, ∃ m, y ∈ U n m := fun n y ↦ by
      rcases hs.exists_mem_open Metric.isOpen_ball
        ⟨⟨u y, hu y⟩, Metric.mem_ball_self (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))⟩
        with ⟨m, hm⟩; exact ⟨m, by simpa [U, dist_comm, Subtype.dist_eq] using hm⟩
    let idx : ℕ → Ω → ℕ := fun n y ↦ @Nat.find _ (Classical.decPred _) (hU_cov n y)
    have hidx_meas : ∀ n : ℕ, Measurable (idx n) := fun n ↦ measurable_to_countable' fun m ↦ by
      have hset : idx n ⁻¹' {m} = U n m \ ⋃ j < m, U n j := by
        ext y; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_iUnion, exists_prop,
          not_exists, not_and, idx]
        exact ⟨fun h ↦ ⟨h ▸ Nat.find_spec (hU_cov n y), fun j hj hy ↦
            Nat.find_min (hU_cov n y) (h ▸ hj) hy⟩, fun ⟨hm, hmin⟩ ↦
          Nat.le_antisymm (Nat.find_min' (hU_cov n y) hm)
            (le_of_not_gt fun hlt ↦ hmin _ hlt (Nat.find_spec (hU_cov n y)))⟩
      exact hset ▸ (hU_open n m).measurableSet.diff
        (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ (hU_open n j).measurableSet)
    have happrox_meas : ∀ n : ℕ, Measurable (fun y ↦ k x y (s (idx n y)).1) := fun n A hA ↦ by
      have heq : (fun y ↦ k x y (s (idx n y)).1) ⁻¹' A =
          ⋃ m : ℕ, (idx n ⁻¹' {m}) ∩ ((fun y ↦ k x y (s m).1) ⁻¹' A) := by ext y; simp
      exact heq ▸ MeasurableSet.iUnion fun m ↦
        ((hidx_meas n) (measurableSet_singleton m)).inter ((hk_meas x (s m).1 (s m).2) hA)
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun n y ↦ k x y (s (idx n y)).1) (fun n ↦ (happrox_meas n).aestronglyMeasurable) ?_
    filter_upwards [hk_cont] with y hy
    refine ((hy x (u y) (hu y)).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦ (s (idx n y)).2))
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hspec : dist (u y) (s (idx n y)).1 < 1 / ((n : ℝ) + 1) := Nat.find_spec (hU_cov n y)
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact (lt_of_lt_of_le (dist_comm (s (idx n y)).1 (u y) ▸ hspec) hle).trans hN
  · let : IsEmpty Ω := ⟨fun y ↦ hZ ⟨u y, hu y⟩⟩
    exact (funext fun y ↦ isEmptyElim y : (fun y ↦ k x y (u y)) = fun _ ↦ 0) ▸
      aestronglyMeasurable_const
private lemma integrable_urysohnKernel [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    (hk_meas : ∀ x : Ω, ∀ z ∈ Z, Measurable (fun y ↦ k x y z))
    (hk_cont : ∀ᵐ y ∂μ, ∀ x : Ω, ContinuousOn (fun z ↦ k x y z) Z)
    (hk3 : HypH3 μ k Z κ) (x : Ω) {u : C(Ω, EucSpace d)} (hu : u ∈ ideStateSet Ω Z) :
    Integrable (fun y ↦ k x y (u y)) μ := by
  refine (hk3.2.1 x).mono' (aestronglyMeasurable_urysohnKernel hk_meas hk_cont x hu) ?_
  filter_upwards [hk3.2.2.2] with y hy; exact hy x (u y) (hu y)
private lemma integrable_sSup_kernelDiff
    (hk_meas : ∀ x : Ω, ∀ z ∈ Z, Measurable (fun y ↦ k x y z))
    (hk_cont : ∀ᵐ y ∂μ, ∀ x : Ω, ContinuousOn (fun z ↦ k x y z) Z) (hk3 : HypH3 μ k Z κ)
    (x x₀ : Ω) (r : ℝ) : Integrable (fun y ↦ sSup ((fun z ↦ ‖k x y z - k x₀ y z‖) ''
      (Z ∩ Metric.closedBall 0 r))) μ := by
  have haesm : AEStronglyMeasurable (fun y ↦ sSup ((fun z ↦ ‖k x y z - k x₀ y z‖) ''
      (Z ∩ Metric.closedBall 0 r))) μ := by
    let S : Set (EucSpace d) := Z ∩ Metric.closedBall 0 r
    by_cases hS : S.Nonempty
    · have : Nonempty S := hS.to_subtype; obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq S
      let g : Ω → ℝ := fun y ↦ (⨆ n : ℕ, ENNReal.ofReal ‖k x y (s n).1 - k x₀ y (s n).1‖).toReal
      have hg_meas : Measurable g := Measurable.ennreal_toReal (Measurable.iSup fun n ↦
        Measurable.ennreal_ofReal (Measurable.norm
          ((hk_meas x (s n).1 (s n).2.1).sub (hk_meas x₀ (s n).1 (s n).2.1))))
      refine ⟨g, hg_meas.stronglyMeasurable, ?_⟩
      filter_upwards [hk_cont, hk3.2.2.2] with y hy_cont hy_bdd
      exact sSup_image_eq_iSup_of_dense hS s hs
        ((((hy_cont x).mono inter_subset_left).sub ((hy_cont x₀).mono inter_subset_left)).norm)
        (fun z hz ↦ (norm_sub_le _ _).trans (add_le_add (hy_bdd x z hz.1) (hy_bdd x₀ z hz.1)))
        (fun _ _ ↦ norm_nonneg _)
    · have hEmp : Z ∩ Metric.closedBall 0 r = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
      simp only [hEmp, image_empty, Real.sSup_empty]; exact aestronglyMeasurable_const
  refine ((hk3.2.1 x).add (hk3.2.1 x₀)).mono' haesm ?_; filter_upwards [hk3.2.2.2] with y hy
  by_cases hS : (Z ∩ Metric.closedBall 0 r).Nonempty
  · have hBdd : BddAbove ((fun z ↦ ‖k x y z - k x₀ y z‖) '' (Z ∩ Metric.closedBall 0 r)) :=
      ⟨κ x y + κ x₀ y, by rintro _ ⟨z, hz, rfl⟩; exact
        (norm_sub_le _ _).trans (add_le_add (hy x z hz.1) (hy x₀ z hz.1))⟩
    rw [Real.norm_of_nonneg ((norm_nonneg _).trans (le_csSup hBdd ⟨hS.some, hS.some_mem, rfl⟩))]
    refine csSup_le (hS.image _) ?_
    rintro _ ⟨z, hz, rfl⟩; exact (norm_sub_le _ _).trans (add_le_add (hy x z hz.1) (hy x₀ z hz.1))
  · simp [Set.not_nonempty_iff_eq_empty.mp hS, add_nonneg (hk3.1 x y) (hk3.1 x₀ y)]
private lemma dist_integral_urysohn_le_sSup [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    (hk_meas : ∀ x : Ω, ∀ z ∈ Z, Measurable (fun y ↦ k x y z))
    (hk_cont : ∀ᵐ y ∂μ, ∀ x : Ω, ContinuousOn (fun z ↦ k x y z) Z)
    (hk3 : HypH3 μ k Z κ) {u : C(Ω, EucSpace d)} (hu : u ∈ ideStateSet Ω Z)
    {r : ℝ} (hur : ∀ y : Ω, ‖u y‖ ≤ r) (x x₀ : Ω) :
    dist (∫ y, k x y (u y) ∂μ) (∫ y, k x₀ y (u y) ∂μ) ≤
      ∫ y, sSup ((fun z ↦ ‖k x y z - k x₀ y z‖) '' (Z ∩ Metric.closedBall 0 r)) ∂μ := by
  have hint1 := integrable_urysohnKernel hk_meas hk_cont hk3 x hu
  have hint2 := integrable_urysohnKernel hk_meas hk_cont hk3 x₀ hu
  rw [dist_eq_norm, ← integral_sub hint1 hint2]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hint1.sub hint2).norm
    (integrable_sSup_kernelDiff hk_meas hk_cont hk3 x x₀ r) ?_)
  filter_upwards [hk3.2.2.2] with y hy
  have hBdd : BddAbove ((fun z ↦ ‖k x y z - k x₀ y z‖) '' (Z ∩ Metric.closedBall 0 r)) :=
    ⟨κ x y + κ x₀ y, by rintro _ ⟨z, hz, rfl⟩; exact
      (norm_sub_le _ _).trans (add_le_add (hy x z hz.1) (hy x₀ z hz.1))⟩
  exact le_csSup hBdd ⟨u y, ⟨hu y, mem_closedBall_zero_iff.mpr (hur y)⟩, rfl⟩
end KernelHelpers

lemma continuous_urysohnIntegral {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
    {k : Ω → Ω → EucSpace d → EucSpace d} {Z : Set (EucSpace d)} {κ : Ω → Ω → ℝ}
    (hk2 : HypH2 μ k Z) (hk3 : HypH3 μ k Z κ) {u : C(Ω, EucSpace d)}
    (hu : u ∈ ideStateSet Ω Z) : Continuous (fun x ↦ ∫ y, k x y (u y) ∂μ) := by
  rw [Metric.continuous_iff]; intro x₀ ε hε
  rcases hk2.2.2 (‖u‖ + 1) (add_pos_of_nonneg_of_pos (norm_nonneg u) zero_lt_one) ε hε with
    ⟨δ, hδ, hdist⟩
  exact ⟨δ, hδ, fun x hx ↦ (dist_integral_urysohn_le_sSup hk2.1 hk2.2.1 hk3 hu
    (fun y ↦ (ContinuousMap.norm_coe_le_norm u y).trans (le_add_of_nonneg_right zero_le_one))
    x x₀).trans_lt (hdist x x₀ hx)⟩

/-- Urysohn integral operator $\mathscr{K}(u)(x) := \int_\Omega k(x,y,u(y))\,d\mu(y)$ on $U$. -/
noncomputable def urysohnOp {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (k : Ω → Ω → EucSpace d → EucSpace d) (Z : Set (EucSpace d))
    (u : C(Ω, EucSpace d)) : C(Ω, EucSpace d) :=
  let := Classical.propDecidable
  if h : u ∈ ideStateSet Ω Z ∧ Continuous (fun x ↦ ∫ y, k x y (u y) ∂μ) then
    ⟨fun x ↦ ∫ y, k x y (u y) ∂μ, h.2⟩ else 0
lemma urysohnOp_def {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {d : ℕ} (μ : Measure Ω)
    (k : Ω → Ω → EucSpace d → EucSpace d) (Z : Set (EucSpace d)) (u : C(Ω, EucSpace d)) :
    urysohnOp μ k Z u =
      let := Classical.propDecidable
      if h : u ∈ ideStateSet Ω Z ∧ Continuous (fun x ↦ ∫ y, k x y (u y) ∂μ) then
        ⟨fun x ↦ ∫ y, k x y (u y) ∂μ, h.2⟩ else 0 := by rfl
@[simp] lemma urysohnOp_apply_of_continuous {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {d : ℕ} {μ : Measure Ω} {k : Ω → Ω → EucSpace d → EucSpace d} {Z : Set (EucSpace d)}
    {u : C(Ω, EucSpace d)} (hu : u ∈ ideStateSet Ω Z)
    (hc : Continuous (fun x ↦ ∫ y, k x y (u y) ∂μ)) (x : Ω) :
    urysohnOp μ k Z u x = ∫ y, k x y (u y) ∂μ := by classical simp [urysohnOp, hu, hc]

section UrysohnCompact
variable {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
  {k : Ω → Ω → EucSpace d → EucSpace d} {Z : Set (EucSpace d)} {κ : Ω → Ω → ℝ}

lemma urysohnOp_apply_of_mem [CompactSpace Ω] [OpensMeasurableSpace Ω]
    (hk2 : HypH2 μ k Z) (hk3 : HypH3 μ k Z κ) {u : C(Ω, EucSpace d)}
    (hu : u ∈ ideStateSet Ω Z) (x : Ω) : urysohnOp μ k Z u x = ∫ y, k x y (u y) ∂μ :=
  urysohnOp_apply_of_continuous hu (continuous_urysohnIntegral hk2 hk3 hu) x

/-- Uniform supremum-norm bound $\|\mathscr{K}(u)\| \le \rho$ on $U$ for compact $\Omega$. -/
lemma norm_urysohnOp_le [CompactSpace Ω] [OpensMeasurableSpace Ω]
    (hk2 : HypH2 μ k Z) (hk3 : HypH3 μ k Z κ) {u : C(Ω, EucSpace d)}
    (hu : u ∈ ideStateSet Ω Z) : ‖urysohnOp μ k Z u‖ ≤ urysohnBound μ κ := by
  refine (ContinuousMap.norm_le _ (urysohnBound_nonneg hk3.1)).mpr fun x ↦ ?_
  rw [urysohnOp_apply_of_mem hk2 hk3 hu]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (integrable_urysohnKernel hk2.1 hk2.2.1 hk3 x hu).norm (hk3.2.1 x) ?_).trans
      (integral_le_urysohnBound hk3.2.2.1 x))
  filter_upwards [hk3.2.2.2] with y hy; exact hy x (u y) (hu y)

/-- Continuity of the Urysohn operator $\mathscr{K}$ on $U$ for compact $\Omega$. -/
lemma continuousOn_urysohnOp [CompactSpace Ω] [OpensMeasurableSpace Ω]
    (hk2 : HypH2 μ k Z) (hk3 : HypH3 μ k Z κ) :
    ContinuousOn (urysohnOp μ k Z) (ideStateSet Ω Z) := by
  rw [Metric.continuousOn_iff]; intro u hu ε hε
  by_cases hΩ : Nonempty Ω
  · let r : ℝ := ‖u‖ + 1
    rcases hk2.2.2 r (add_pos_of_nonneg_of_pos (norm_nonneg u) zero_lt_one) (ε / 4) (by linarith)
      with ⟨δ, hδ, hdist⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : Ω ↦ Metric.ball x δ)
      (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩)
    rcases mem_iUnion₂.mp (hs (mem_univ hΩ.some)) with ⟨x₁, hx₁, _⟩
    have hs_ne : s.Nonempty := ⟨x₁, hx₁⟩
    have hnet : ∀ x₀ ∈ s, ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ v ∈ ideStateSet Ω Z, dist v u < η →
        dist (urysohnOp μ k Z v x₀) (urysohnOp μ k Z u x₀) < ε / 4 := fun x₀ _ ↦ by
      by_contra! hno; choose v hv_mem hv_dist hv_far using fun n : ℕ ↦
        hno (1 / ((n : ℝ) + 1)) (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
      have hlim : Tendsto (fun n ↦ ∫ y, k x₀ y (v n y) ∂μ) atTop (𝓝 (∫ y, k x₀ y (u y) ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (κ x₀)
          (fun n ↦ aestronglyMeasurable_urysohnKernel hk2.1 hk2.2.1 x₀ (hv_mem n)) (hk3.2.1 x₀)
          (fun n ↦ by filter_upwards [hk3.2.2.2] with y hy; exact hy x₀ (v n y) (hv_mem n y)) ?_
        filter_upwards [hk2.2.1] with y hy
        refine ((hy x₀ (u y) (hu y)).tendsto).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall fun n ↦ hv_mem n y))
        rw [Metric.tendsto_atTop]; intro η' hη'; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη'
        refine ⟨N, fun n hn ↦ ?_⟩
        have h1 : dist (v n y) (u y) ≤ dist (v n) u := ContinuousMap.dist_apply_le_dist y
        have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le (hv_dist n) h2) |>.trans hN
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 4) (by linarith)
      have hN_lt := hN N le_rfl
      rw [← urysohnOp_apply_of_mem hk2 hk3 (hv_mem N),
        ← urysohnOp_apply_of_mem hk2 hk3 hu] at hN_lt
      exact (hv_far N).not_gt hN_lt
    choose η hη_pos hη_le1 hη_bound using fun x₀ : s ↦ hnet x₀.1 x₀.2
    let ηmin : ℝ := s.attach.inf' (Finset.attach_nonempty_iff.mpr hs_ne) η
    have hηmin_pos : 0 < ηmin := (Finset.lt_inf'_iff _).mpr fun x₀ _ ↦ hη_pos x₀
    have hηmin_le1 : ηmin ≤ 1 :=
      (Finset.inf'_le _ (Finset.mem_attach _ ⟨x₁, hx₁⟩)).trans (hη_le1 _)
    refine ⟨ηmin, hηmin_pos, fun v hv hv_dist ↦ ?_⟩; rw [dist_eq_norm] at hv_dist ⊢
    suffices hnorm : ‖urysohnOp μ k Z v - urysohnOp μ k Z u‖ ≤ 3 * ε / 4 from
      hnorm.trans_lt (by linarith)
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    rcases mem_iUnion₂.mp (hs (mem_univ x)) with ⟨x₀, hx₀, hx_ball⟩
    have hur : ∀ y : Ω, ‖u y‖ ≤ r := fun y ↦
      (ContinuousMap.norm_coe_le_norm u y).trans (le_add_of_nonneg_right zero_le_one)
    have hvr : ∀ y : Ω, ‖v y‖ ≤ r := fun y ↦ by
      have hdiff : ‖v y - u y‖ ≤ ‖v - u‖ := by
        simpa using ContinuousMap.norm_coe_le_norm (v - u) y
      have htri : ‖v y‖ ≤ ‖v y - u y‖ + ‖u y‖ := by
        simpa only [sub_add_cancel] using norm_add_le (v y - u y) (u y)
      linarith [ContinuousMap.norm_coe_le_norm u y]
    have hd1 : dist (urysohnOp μ k Z v x) (urysohnOp μ k Z v x₀) < ε / 4 := by
      rw [urysohnOp_apply_of_mem hk2 hk3 hv, urysohnOp_apply_of_mem hk2 hk3 hv]
      exact (dist_integral_urysohn_le_sSup hk2.1 hk2.2.1 hk3 hv hvr x x₀).trans_lt
        (hdist x x₀ hx_ball)
    have hd2 : dist (urysohnOp μ k Z v x₀) (urysohnOp μ k Z u x₀) < ε / 4 :=
      hη_bound ⟨x₀, hx₀⟩ v hv ((dist_eq_norm v u ▸ hv_dist).trans_le
        (Finset.inf'_le _ (Finset.mem_attach _ ⟨x₀, hx₀⟩)))
    have hd3 : dist (urysohnOp μ k Z u x₀) (urysohnOp μ k Z u x) < ε / 4 := by
      rw [urysohnOp_apply_of_mem hk2 hk3 hu, urysohnOp_apply_of_mem hk2 hk3 hu, dist_comm]
      exact (dist_integral_urysohn_le_sSup hk2.1 hk2.2.1 hk3 hu hur x x₀).trans_lt
        (hdist x x₀ hx_ball)
    simpa [dist_eq_norm] using ((dist_triangle4 _ _ _ _).trans_lt
      (add_lt_add (add_lt_add hd1 hd2) hd3)).le.trans (by linarith : ε / 4 + ε / 4 + ε / 4 ≤ _)
  · let : IsEmpty Ω := not_nonempty_iff.mp hΩ
    exact ⟨1, zero_lt_one, fun _ _ _ ↦ by
      rw [dist_eq_norm]
      exact ((ContinuousMap.norm_le _ le_rfl).mpr fun x ↦ isEmptyElim x).trans_lt hε⟩

/-- On compact $\Omega$, $\mathscr{K}$ has Darbo constant $0$ on $U$ by the Arzelà--Ascoli
theorem. -/
lemma hasDarboWith_urysohnOp [CompactSpace Ω] [OpensMeasurableSpace Ω]
    (hk2 : HypH2 μ k Z) (hk3 : HypH3 μ k Z κ) :
    HasDarboWith (urysohnOp μ k Z) (ideStateSet Ω Z) 0 := by
  have hmaps : MapsBoundedOn (urysohnOp μ k Z) (ideStateSet Ω Z) :=
    mapsBoundedOn_iff.mpr fun B hB _ ↦ Metric.isBounded_iff.mpr ⟨2 * urysohnBound μ κ, by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; rw [dist_eq_norm]; exact (norm_sub_le _ _).trans
        (by linarith [norm_urysohnOp_le hk2 hk3 (hB hu), norm_urysohnOp_le hk2 hk3 (hB hv)])⟩
  refine hasDarboWith_iff.mpr ⟨hmaps, le_rfl, fun B hB hB_bdd ↦ ?_⟩; rw [zero_mul]
  suffices h0 : Metric.kuratowskiMeasure (urysohnOp μ k Z '' B) = 0 from h0.le
  rw [Metric.kuratowskiMeasure_eq_zero_iff_isCompact_closure_of_isBounded
    ((mapsBoundedOn_iff.mp hmaps) B hB hB_bdd)]
  let e := ContinuousMap.isometryEquivBoundedOfCompact Ω (EucSpace d)
  let A : Set (Ω →ᵇ EucSpace d) := e '' (urysohnOp μ k Z '' B)
  have hin_S : ∀ (f : Ω →ᵇ EucSpace d) (x : Ω), f ∈ A →
      f x ∈ Metric.closedBall (0 : EucSpace d) (max 0 (urysohnBound μ κ)) := by
    rintro _ x ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
    exact (ContinuousMap.norm_coe_le_norm (urysohnOp μ k Z u) x).trans
      ((norm_urysohnOp_le hk2 hk3 (hB hu)).trans (le_max_right _ _))
  have hequi : Equicontinuous ((↑) : A → Ω → EucSpace d) := by
    rcases hB_bdd.subset_closedBall 0 with ⟨r₀, hr₀⟩
    intro x₀; rw [Metric.equicontinuousAt_iff]; intro ε hε
    rcases hk2.2.2 (max 1 r₀) (zero_lt_one.trans_le (le_max_left 1 r₀)) ε hε with ⟨δ, hδ, hdist⟩
    refine ⟨δ, hδ, fun x hx ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩⟩ ↦ ?_⟩
    have hur : ∀ y : Ω, ‖u y‖ ≤ max 1 r₀ := fun y ↦ (ContinuousMap.norm_coe_le_norm u y).trans
      ((by simpa [Metric.mem_closedBall, dist_zero_right] using hr₀ hu : ‖u‖ ≤ r₀).trans
        (le_max_right 1 r₀))
    change dist (urysohnOp μ k Z u x₀) (urysohnOp μ k Z u x) < ε
    rw [dist_comm, urysohnOp_apply_of_mem hk2 hk3 (hB hu), urysohnOp_apply_of_mem hk2 hk3 (hB hu)]
    exact (dist_integral_urysohn_le_sSup hk2.1 hk2.2.1 hk3 (hB hu) hur x x₀).trans_lt
      (hdist x x₀ hx)
  have hA_comp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall 0 _) A hin_S hequi
  have hcl : e.symm '' closure A = closure (urysohnOp μ k Z '' B) := by
    simpa [A, ← Set.image_comp] using e.symm.toHomeomorph.image_closure A
  exact hcl ▸ hA_comp.image e.symm.continuous

/-- The Urysohn integral operator $\mathscr{K}$ is completely continuous on $U$. -/
lemma isCompletelyContinuousOn_urysohnOp [CompactSpace Ω] [OpensMeasurableSpace Ω]
    (hk2 : HypH2 μ k Z) (hk3 : HypH3 μ k Z κ) :
    IsCompletelyContinuousOn (urysohnOp μ k Z) (ideStateSet Ω Z) :=
  isCompletelyContinuousOn_iff.mpr
    ⟨continuousOn_urysohnOp hk2 hk3, hasDarboWith_urysohnOp hk2 hk3⟩

lemma norm_urysohnOp_apply_sub_le [CompactSpace Ω] [OpensMeasurableSpace Ω]
    (hk2 : HypH2 μ k Z) (hk3 : HypH3 μ k Z κ) {r : ℝ} {lam : Ω → Ω → ℝ}
    (hk4 : HypH4At μ k Z r lam) {u v : C(Ω, EucSpace d)}
    (hu : u ∈ ideStateSet Ω Z ∩ Metric.closedBall 0 r)
    (hv : v ∈ ideStateSet Ω Z ∩ Metric.closedBall 0 r) (x : Ω) :
    ‖urysohnOp μ k Z u x - urysohnOp μ k Z v x‖ ≤ (∫ y, lam x y ∂μ) * ‖u - v‖ := by
  rw [urysohnOp_apply_of_mem hk2 hk3 hu.1, urysohnOp_apply_of_mem hk2 hk3 hv.1,
    ← integral_sub (integrable_urysohnKernel hk2.1 hk2.2.1 hk3 x hu.1)
      (integrable_urysohnKernel hk2.1 hk2.2.1 hk3 x hv.1)]
  refine (norm_integral_le_integral_norm _).trans ?_; rw [← integral_mul_const]
  refine integral_mono_ae ((integrable_urysohnKernel hk2.1 hk2.2.1 hk3 x hu.1).sub
    (integrable_urysohnKernel hk2.1 hk2.2.1 hk3 x hv.1)).norm ((hk4.2.1 x).mul_const _) ?_
  filter_upwards [hk4.2.2.2] with y hy
  have hu_r : ‖u y‖ ≤ r := (ContinuousMap.norm_coe_le_norm u y).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2)
  have hv_r : ‖v y‖ ≤ r := (ContinuousMap.norm_coe_le_norm v y).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hv.2)
  exact (hy x (u y) ⟨hu.1 y, mem_closedBall_zero_iff.mpr hu_r⟩
    (v y) ⟨hv.1 y, mem_closedBall_zero_iff.mpr hv_r⟩).trans
    (mul_le_mul_of_nonneg_left (by simpa using ContinuousMap.norm_coe_le_norm (u - v) y)
      (hk4.1 x y))

/-- Local Lipschitz bound on $U \cap \bar B_r(0)$ for the Urysohn operator $\mathscr{K}$ under a
local Lipschitz kernel majorant. -/
lemma norm_urysohnOp_sub_le [CompactSpace Ω] [OpensMeasurableSpace Ω]
    (hk2 : HypH2 μ k Z) (hk3 : HypH3 μ k Z κ) {r : ℝ} {lam : Ω → Ω → ℝ}
    (hk4 : HypH4At μ k Z r lam) {u v : C(Ω, EucSpace d)}
    (hu : u ∈ ideStateSet Ω Z ∩ Metric.closedBall 0 r)
    (hv : v ∈ ideStateSet Ω Z ∩ Metric.closedBall 0 r) :
    ‖urysohnOp μ k Z u - urysohnOp μ k Z v‖ ≤ urysohnBound μ lam * ‖u - v‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg (urysohnBound_nonneg hk4.1) (norm_nonneg _))).mpr fun x ↦
    (norm_urysohnOp_apply_sub_le hk2 hk3 hk4 hu hv x).trans
      (mul_le_mul_of_nonneg_right (integral_le_urysohnBound hk4.2.2.1 x) (norm_nonneg _))

end UrysohnCompact
end Urysohn

end Papers.arxiv_2205_05556

end
