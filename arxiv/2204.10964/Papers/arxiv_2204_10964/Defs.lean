module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Guarda, Sean Qian, "Statistical
   inference of travelers' route choice preferences with system-level data", arXiv:2204.10964
   (v1), https://arxiv.org/abs/2204.10964. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.Conic.ConeConvexity.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Core Definitions for Logit Utility Estimation (LUE)

This module defines the transportation network data, the exogenous Logit Utility Estimation
(LUE) response and objective functions on top of canonical `Finset.softmax`, `Real.sigmoid`,
`Optimization.PseudoconvexOn`, and `Optimization.StrictlyQuasiconvexOn` carriers, together with
coordinate-wise predicates and exact first-order derivative formulas.
-/

public section

namespace Papers.arxiv_2204_10964

open scoped BigOperators
open Finset
open PaperLib

section NetworkAndLUE

/-- A finite transportation network with link set `A`, origin-destination (O-D) pair set `W`,
and path set `H`, together with observed links, positive O-D demands, and nonnegative observed
traffic counts (Tables 1 and 3, Appendix A.1). -/
structure Network (A W H : Type*) [Fintype A] [DecidableEq A]
    [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H] where
  /-- The O-D pair served by each path `h ∈ H`. -/
  od : H → W
  /-- Every O-D pair `w ∈ W` has a nonempty set of paths `H_w`. -/
  paths_nonempty : ∀ w : W, (Finset.univ.filter fun h : H => od h = w).Nonempty
  /-- Link-path incidence indicator `δ_{a,h} ∈ {false, true}`. -/
  inPath : A → H → Bool
  /-- The subset `A^o ⊆ A` of links with observed traffic counts. -/
  obsLinks : Finset A
  /-- Exogenous positive O-D demand vector `q_w > 0` for `w ∈ W`. -/
  demand : W → ℝ
  /-- Every O-D demand is strictly positive (`q ∈ ℝ_+^{|W|}`). -/
  demand_pos : ∀ w : W, 0 < demand w
  /-- Observed traffic count vector `x̄_a` for links `a ∈ A`. -/
  obsCount : A → ℝ
  /-- Observed traffic counts on observed links are nonnegative. -/
  obsCount_nonneg : ∀ a ∈ obsLinks, 0 ≤ obsCount a

section NetworkBasic

variable {A W H : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H]

/-- The finite set `H_w` of paths connecting O-D pair `w ∈ W`. -/
def Network.pathsOf (N : Network A W H) (w : W) : Finset H :=
  Finset.univ.filter fun h : H => N.od h = w

lemma Network.pathsOf_def (N : Network A W H) (w : W) :
    N.pathsOf w = Finset.univ.filter fun h : H => N.od h = w := by
  rfl

@[simp]
lemma Network.mem_pathsOf (N : Network A W H) {w : W} {h : H} :
    h ∈ N.pathsOf w ↔ N.od h = w := by
  simp [Network.pathsOf_def]

lemma Network.mem_pathsOf_self (N : Network A W H) (h : H) :
    h ∈ N.pathsOf (N.od h) := by
  simp

lemma Network.pathsOf_nonempty (N : Network A W H) (w : W) :
    (N.pathsOf w).Nonempty :=
  N.paths_nonempty w

/-- Real-valued link-path incidence `δ_{a,h} ∈ {0, 1}`. -/
def Network.delta (N : Network A W H) (a : A) (h : H) : ℝ :=
  if N.inPath a h then 1 else 0

lemma Network.delta_def (N : Network A W H) (a : A) (h : H) :
    N.delta a h = if N.inPath a h then 1 else 0 := by
  rfl

@[simp]
lemma Network.delta_nonneg (N : Network A W H) (a : A) (h : H) :
    0 ≤ N.delta a h := by
  unfold Network.delta
  split_ifs <;> norm_num

@[simp]
lemma Network.delta_le_one (N : Network A W H) (a : A) (h : H) :
    N.delta a h ≤ 1 := by
  unfold Network.delta
  split_ifs <;> norm_num

/-- Total travel demand `Q = ∑_{w ∈ W} q_w` across all O-D pairs. -/
def Network.totalDemand (N : Network A W H) : ℝ :=
  ∑ w : W, N.demand w

lemma Network.totalDemand_def (N : Network A W H) :
    N.totalDemand = ∑ w : W, N.demand w := by
  rfl

lemma Network.totalDemand_nonneg (N : Network A W H) :
    0 ≤ N.totalDemand := by
  rw [Network.totalDemand_def]
  exact Finset.sum_nonneg fun w _ => (N.demand_pos w).le

lemma Network.totalDemand_pos [Nonempty W] (N : Network A W H) :
    0 < N.totalDemand := by
  rw [Network.totalDemand_def]
  exact Finset.sum_pos (fun w _ => N.demand_pos w) Finset.univ_nonempty

end NetworkBasic

/-- An exogenous (uncongested) Logit Utility Estimation (LUE) instance on a transportation
network with finite attribute index set `D` and link attribute matrix `Z_{a,d}`
(Section 2.3.1, Eqs. `eq:NLLS-link-flow-equation`–`eq:NLLS-link-utilities`). -/
structure ExogenousLUE (A W H D : Type*)
    [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
    [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    extends Network A W H where
  /-- Matrix of exogenous link attribute values `Z_{a,d}` (including fixed travel times). -/
  linkAttr : A → D → ℝ

section ExogenousLUEBasic

variable {A W H D : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]

/-- Path-level exogenous attribute `Z_{h,d} = ∑_{a ∈ A} δ_{a,h} Z_{a,d}`. -/
def ExogenousLUE.pathAttr (M : ExogenousLUE A W H D) (h : H) (d : D) : ℝ :=
  ∑ a : A, M.delta a h * M.linkAttr a d

lemma ExogenousLUE.pathAttr_def (M : ExogenousLUE A W H D) (h : H) (d : D) :
    M.pathAttr h d = ∑ a : A, M.delta a h * M.linkAttr a d := by
  rfl

/-- Linear-in-parameters path utility `V_h(θ) = ∑_{d ∈ D} θ_d Z_{h,d}`
(Assumption `assumption:utility`, Eq. `eq:NLLS-link-utilities`). -/
def ExogenousLUE.pathUtility (M : ExogenousLUE A W H D) (θ : D → ℝ) (h : H) : ℝ :=
  ∑ d : D, θ d * M.pathAttr h d

lemma ExogenousLUE.pathUtility_def (M : ExogenousLUE A W H D) (θ : D → ℝ) (h : H) :
    M.pathUtility θ h = ∑ d : D, θ d * M.pathAttr h d := by
  rfl

lemma ExogenousLUE.pathUtility_eq_sum_links (M : ExogenousLUE A W H D) (θ : D → ℝ) (h : H) :
    M.pathUtility θ h = ∑ a : A, M.delta a h * ∑ d : D, θ d * M.linkAttr a d := by
  simp only [ExogenousLUE.pathUtility_def, ExogenousLUE.pathAttr_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- Multinomial logit path choice probability
`p_h(θ) = exp(V_h(θ)) / ∑_{j ∈ H_{od(h)}} exp(V_j(θ))` defined via canonical `Finset.softmax`
(Eqs. `eq:mnl-choice-probabilities` and `eq:NLLS-path-choice-probabilities-equation`). -/
noncomputable def ExogenousLUE.pathProb (M : ExogenousLUE A W H D) (θ : D → ℝ) (h : H) : ℝ :=
  (M.pathsOf (M.od h)).softmax (M.pathUtility θ) h

lemma ExogenousLUE.pathProb_def (M : ExogenousLUE A W H D) (θ : D → ℝ) (h : H) :
    M.pathProb θ h = (M.pathsOf (M.od h)).softmax (M.pathUtility θ) h := by
  rfl

lemma ExogenousLUE.pathProb_eq_div (M : ExogenousLUE A W H D) (θ : D → ℝ) (h : H) :
    M.pathProb θ h =
      Real.exp (M.pathUtility θ h) /
        ∑ j ∈ M.pathsOf (M.od h), Real.exp (M.pathUtility θ j) := by
  rw [ExogenousLUE.pathProb_def, Finset.softmax_apply]

lemma ExogenousLUE.pathProb_pos (M : ExogenousLUE A W H D) (θ : D → ℝ) (h : H) :
    0 < M.pathProb θ h := by
  rw [ExogenousLUE.pathProb_def]
  exact Finset.softmax_pos (M.pathsOf_nonempty (M.od h)) (M.pathUtility θ) h

lemma ExogenousLUE.pathProb_nonneg (M : ExogenousLUE A W H D) (θ : D → ℝ) (h : H) :
    0 ≤ M.pathProb θ h :=
  (M.pathProb_pos θ h).le

lemma ExogenousLUE.pathProb_le_one (M : ExogenousLUE A W H D) (θ : D → ℝ) (h : H) :
    M.pathProb θ h ≤ 1 := by
  rw [ExogenousLUE.pathProb_def]
  exact Finset.softmax_le_one (M.pathUtility θ) (M.mem_pathsOf_self h)

@[simp]
lemma ExogenousLUE.sum_pathProb (M : ExogenousLUE A W H D) (θ : D → ℝ) (w : W) :
    ∑ h ∈ M.pathsOf w, M.pathProb θ h = 1 := by
  have hcongr : ∑ h ∈ M.pathsOf w, M.pathProb θ h =
      ∑ h ∈ M.pathsOf w, (M.pathsOf w).softmax (M.pathUtility θ) h := by
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [ExogenousLUE.pathProb_def, M.mem_pathsOf.mp hh]
  rw [hcongr, Finset.sum_softmax (M.pathsOf_nonempty w)]

/-- Two-path logit formula in terms of canonical `Real.sigmoid`: if `H_{od(h₁)} = {h₁, h₂}`
with `h₁ ≠ h₂`, then `p_{h₁}(θ) = Real.sigmoid (V_{h₁}(θ) - V_{h₂}(θ))`. -/
lemma ExogenousLUE.pathProb_eq_sigmoid_of_pair (M : ExogenousLUE A W H D) (θ : D → ℝ)
    {h₁ h₂ : H} (hne : h₁ ≠ h₂) (hpair : M.pathsOf (M.od h₁) = {h₁, h₂}) :
    M.pathProb θ h₁ = Real.sigmoid (M.pathUtility θ h₁ - M.pathUtility θ h₂) := by
  rw [ExogenousLUE.pathProb_eq_div, hpair, Finset.sum_pair hne, Real.sigmoid_def]
  have he1 : 0 < Real.exp (M.pathUtility θ h₁) := Real.exp_pos _
  have he2 : 0 < Real.exp (M.pathUtility θ h₂) := Real.exp_pos _
  have h1 : 1 + Real.exp (-(M.pathUtility θ h₁ - M.pathUtility θ h₂)) =
      (Real.exp (M.pathUtility θ h₁) + Real.exp (M.pathUtility θ h₂)) /
        Real.exp (M.pathUtility θ h₁) := by
    rw [neg_sub, Real.exp_sub, add_div, div_self he1.ne']
  rw [h1, inv_div]

/-- Predicted link flow (traffic count response) function
`x_a(θ) = ∑_{h ∈ H} δ_{a,h} q_{od(h)} p_h(θ)`
(Eq. `eq:NLLS-link-flow-equation`, Section 2.3.1). -/
noncomputable def ExogenousLUE.linkFlow (M : ExogenousLUE A W H D) (θ : D → ℝ) (a : A) : ℝ :=
  ∑ h : H, M.delta a h * (M.demand (M.od h) * M.pathProb θ h)

lemma ExogenousLUE.linkFlow_def (M : ExogenousLUE A W H D) (θ : D → ℝ) (a : A) :
    M.linkFlow θ a = ∑ h : H, M.delta a h * (M.demand (M.od h) * M.pathProb θ h) := by
  rfl

/-- Equivalent O-D-grouped representation of `linkFlow`:
`x_a(θ) = ∑_{w ∈ W} q_w ∑_{h ∈ H_w} δ_{a,h} p_h(θ)`. -/
lemma ExogenousLUE.linkFlow_eq_sum_od (M : ExogenousLUE A W H D) (θ : D → ℝ) (a : A) :
    M.linkFlow θ a =
      ∑ w : W, M.demand w * ∑ h ∈ M.pathsOf w, M.delta a h * M.pathProb θ h := by
  rw [ExogenousLUE.linkFlow_def]
  rw [← Finset.sum_fiberwise_of_maps_to (g := M.od) (t := Finset.univ)
    (fun h _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum, ← Network.pathsOf_def]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [M.mem_pathsOf.mp hh]
  ring

lemma ExogenousLUE.linkFlow_nonneg (M : ExogenousLUE A W H D) (θ : D → ℝ) (a : A) :
    0 ≤ M.linkFlow θ a := by
  rw [ExogenousLUE.linkFlow_def]
  exact Finset.sum_nonneg fun h _ =>
    mul_nonneg (M.delta_nonneg a h) (mul_nonneg (M.demand_pos _).le (M.pathProb_nonneg θ h))

lemma ExogenousLUE.linkFlow_le_totalDemand (M : ExogenousLUE A W H D) (θ : D → ℝ) (a : A) :
    M.linkFlow θ a ≤ M.totalDemand := by
  rw [ExogenousLUE.linkFlow_eq_sum_od, Network.totalDemand_def]
  refine Finset.sum_le_sum fun w _ => ?_
  calc
    M.demand w * ∑ h ∈ M.pathsOf w, M.delta a h * M.pathProb θ h
      ≤ M.demand w * ∑ h ∈ M.pathsOf w, 1 * M.pathProb θ h := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) (M.demand_pos w).le
        exact mul_le_mul_of_nonneg_right (M.delta_le_one a h) (M.pathProb_nonneg θ h)
    _ = M.demand w := by simp

/-- Nonlinear least-squares LUE objective function
`ℓ(θ) = ∑_{a ∈ A^o} (x_a(θ) - x̄_a)^2` (Eq. `eq:bilevel-formulation-learning-problem`). -/
noncomputable def ExogenousLUE.lueObjective (M : ExogenousLUE A W H D) (θ : D → ℝ) : ℝ :=
  ∑ a ∈ M.obsLinks, (M.linkFlow θ a - M.obsCount a) ^ 2

lemma ExogenousLUE.lueObjective_def (M : ExogenousLUE A W H D) (θ : D → ℝ) :
    M.lueObjective θ = ∑ a ∈ M.obsLinks, (M.linkFlow θ a - M.obsCount a) ^ 2 := by
  rfl

lemma ExogenousLUE.lueObjective_nonneg (M : ExogenousLUE A W H D) (θ : D → ℝ) :
    0 ≤ M.lueObjective θ := by
  rw [ExogenousLUE.lueObjective_def]
  exact Finset.sum_nonneg fun a _ => sq_nonneg _

end ExogenousLUEBasic

end NetworkAndLUE

section CoordinateWisePredicates

variable {D : Type*} [DecidableEq D]

/-- The 1D coordinate slice `t ↦ f (Function.update θ d t)` obtained by varying coordinate `d`
while holding all other coordinates `j ≠ d` fixed at `θ j`. -/
def coordSlice (f : (D → ℝ) → ℝ) (θ : D → ℝ) (d : D) (t : ℝ) : ℝ :=
  f (Function.update θ d t)

@[simp]
lemma coordSlice_apply (f : (D → ℝ) → ℝ) (θ : D → ℝ) (d : D) (t : ℝ) :
    coordSlice f θ d t = f (Function.update θ d t) := by
  rfl

lemma coordSlice_self (f : (D → ℝ) → ℝ) (θ : D → ℝ) (d : D) :
    coordSlice f θ d (θ d) = f θ := by
  simp [coordSlice_apply]

/-- The `d`-th partial derivative `∂f/∂θ_d` of `f : (D → ℝ) → ℝ` at `θ`. -/
noncomputable def partialDeriv (f : (D → ℝ) → ℝ) (θ : D → ℝ) (d : D) : ℝ :=
  deriv (coordSlice f θ d) (θ d)

lemma partialDeriv_def (f : (D → ℝ) → ℝ) (θ : D → ℝ) (d : D) :
    partialDeriv f θ d = deriv (coordSlice f θ d) (θ d) := by
  rfl

/-- Characterization of `Optimization.PseudoconvexOn Set.univ` on `ℝ` via `deriv`. -/
lemma pseudoconvexOn_univ_real_iff {g : ℝ → ℝ} :
    Optimization.PseudoconvexOn Set.univ g ↔
      Differentiable ℝ g ∧ ∀ x y : ℝ, g y < g x → deriv g x * (y - x) < 0 := by
  rw [Optimization.pseudoconvexOn_def, differentiableOn_univ]
  constructor
  · rintro ⟨hd, hpc⟩
    refine ⟨hd, fun x y hlt => ?_⟩
    have h := hpc (Set.mem_univ x) (Set.mem_univ y) hlt
    have hf : fderiv ℝ g x = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g x) :=
      (hd x).hasDerivAt.hasFDerivAt.fderiv
    rw [hf] at h
    simpa [ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm] using h
  · rintro ⟨hd, hpc⟩
    refine ⟨hd, fun x _ y _ hlt => ?_⟩
    have h := hpc x y hlt
    have hf : fderiv ℝ g x = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g x) :=
      (hd x).hasDerivAt.hasFDerivAt.fderiv
    rw [hf]
    simpa [ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm] using h

/-- Contrapositive characterization of `Optimization.PseudoconvexOn Set.univ` on `ℝ`
(Eq. `eq:pseudo-convexity-definition-1b`, Section 3.1.2). -/
lemma pseudoconvexOn_univ_real_iff_ge {g : ℝ → ℝ} :
    Optimization.PseudoconvexOn Set.univ g ↔
      Differentiable ℝ g ∧ ∀ x y : ℝ, 0 ≤ deriv g x * (y - x) → g x ≤ g y := by
  rw [pseudoconvexOn_univ_real_iff]
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun x y hge => ?_⟩
    by_contra hlt
    exact absurd (h x y (lt_of_not_ge hlt)) (not_lt.mpr hge)
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun x y hlt => ?_⟩
    by_contra hge
    exact absurd (h x y (not_lt.mp hge)) (not_le.mpr hlt)

/-- Coordinate-wise pseudo-convexity (Definition `def:coordinate-wise-pseudo-convexity`,
Section 3.1.2): every 1D coordinate slice `t ↦ f (Function.update θ d t)` is pseudo-convex on
`ℝ` in the sense of canonical `Optimization.PseudoconvexOn`. -/
def CoordinateWisePseudoconvex (f : (D → ℝ) → ℝ) : Prop :=
  ∀ (θ : D → ℝ) (d : D), Optimization.PseudoconvexOn Set.univ (coordSlice f θ d)

/-- Characterization of `CoordinateWisePseudoconvex` directly in terms of slice-wise
`Optimization.PseudoconvexOn Set.univ`. -/
lemma coordinateWisePseudoconvex_iff_pseudoconvexOn {f : (D → ℝ) → ℝ} :
    CoordinateWisePseudoconvex f ↔
      ∀ (θ : D → ℝ) (d : D), Optimization.PseudoconvexOn Set.univ (coordSlice f θ d) := by
  rfl

lemma coordinateWisePseudoconvex_iff {f : (D → ℝ) → ℝ} :
    CoordinateWisePseudoconvex f ↔
      ∀ (θ : D → ℝ) (d : D),
        Differentiable ℝ (coordSlice f θ d) ∧
          ∀ t₁ t₂ : ℝ, coordSlice f θ d t₂ < coordSlice f θ d t₁ →
            deriv (coordSlice f θ d) t₁ * (t₂ - t₁) < 0 := by
  simp only [CoordinateWisePseudoconvex, pseudoconvexOn_univ_real_iff]

/-- Coordinate-wise strict quasi-convexity (Definition `def:coordinate-wise-strict-quasi-convexity`,
Section 3.1.3): every 1D coordinate slice is strictly quasi-convex on `ℝ` in the sense of
canonical `Optimization.StrictlyQuasiconvexOn`. -/
def CoordinateWiseStrictlyQuasiconvex (f : (D → ℝ) → ℝ) : Prop :=
  ∀ (θ : D → ℝ) (d : D), Optimization.StrictlyQuasiconvexOn Set.univ (coordSlice f θ d)

lemma coordinateWiseStrictlyQuasiconvex_iff {f : (D → ℝ) → ℝ} :
    CoordinateWiseStrictlyQuasiconvex f ↔
      ∀ (θ : D → ℝ) (d : D), Optimization.StrictlyQuasiconvexOn Set.univ (coordSlice f θ d) := by
  rfl

/-- Coordinate-wise monotonicity (Definition `assumption:monotonocity-traffic-count-functions`,
Section 3.1.2): holding all coordinates `j ≠ d` fixed, the slice `t ↦ f (update θ d t)` is
either monotonically nondecreasing or monotonically nonincreasing. -/
def CoordinateWiseMonotone (f : (D → ℝ) → ℝ) : Prop :=
  ∀ (θ : D → ℝ) (d : D), Monotone (coordSlice f θ d) ∨ Antitone (coordSlice f θ d)

lemma coordinateWiseMonotone_iff {f : (D → ℝ) → ℝ} :
    CoordinateWiseMonotone f ↔
      ∀ (θ : D → ℝ) (d : D), Monotone (coordSlice f θ d) ∨ Antitone (coordSlice f θ d) := by
  rfl

/-- Coordinate-wise strict monotonicity: every 1D coordinate slice is strictly monotone or
strictly antitone. -/
def CoordinateWiseStrictMono (f : (D → ℝ) → ℝ) : Prop :=
  ∀ (θ : D → ℝ) (d : D), StrictMono (coordSlice f θ d) ∨ StrictAnti (coordSlice f θ d)

lemma coordinateWiseStrictMono_iff {f : (D → ℝ) → ℝ} :
    CoordinateWiseStrictMono f ↔
      ∀ (θ : D → ℝ) (d : D), StrictMono (coordSlice f θ d) ∨ StrictAnti (coordSlice f θ d) := by
  rfl

lemma CoordinateWiseStrictMono.coordinateWiseMonotone {f : (D → ℝ) → ℝ}
    (hf : CoordinateWiseStrictMono f) : CoordinateWiseMonotone f :=
  fun θ d => (hf θ d).imp StrictMono.monotone StrictAnti.antitone

private lemma hasDerivAt_update [Finite D]
    (θ : D → ℝ) (d : D) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update θ d s) (Pi.single d (1 : ℝ)) t := by
  have := Fintype.ofFinite D
  have heq : (fun s : ℝ => Function.update θ d s) =
      fun s : ℝ => θ + (s - θ d) • Pi.single d (1 : ℝ) := by
    funext s
    ext j
    by_cases hjd : j = d
    · subst hjd; simp
    · simp [Function.update_of_ne hjd, Pi.single_eq_of_ne hjd]
  rw [heq]
  have hd : HasDerivAt (fun s : ℝ => (s - θ d) • Pi.single d (1 : ℝ))
      ((1 : ℝ) • Pi.single d (1 : ℝ)) t :=
    ((hasDerivAt_id' t).sub_const (θ d)).smul_const (Pi.single (M := fun _ : D => ℝ) d (1 : ℝ))
  simpa using hd.const_add θ

/-- Joint pseudo-convexity implies coordinate-wise pseudo-convexity. -/
theorem pseudoconvexOn_imp_coordinateWise [Fintype D] {f : (D → ℝ) → ℝ}
    (hf : Optimization.PseudoconvexOn Set.univ f) : CoordinateWisePseudoconvex f := by
  rw [Optimization.pseudoconvexOn_def, differentiableOn_univ] at hf
  rcases hf with ⟨hdiff, hpc⟩
  rw [coordinateWisePseudoconvex_iff]
  intro θ d
  have hupd_diff : Differentiable ℝ (fun t : ℝ => Function.update θ d t) :=
    fun t => (hasDerivAt_update θ d t).differentiableAt
  refine ⟨hdiff.comp hupd_diff, fun t₁ t₂ hlt => ?_⟩
  have hcomp : HasDerivAt (coordSlice f θ d)
      (fderiv ℝ f (Function.update θ d t₁) (Pi.single d (1 : ℝ))) t₁ :=
    (hdiff (Function.update θ d t₁)).hasFDerivAt.comp_hasDerivAt t₁ (hasDerivAt_update θ d t₁)
  rw [hcomp.deriv]
  have hsub : Function.update θ d t₂ - Function.update θ d t₁ =
      (t₂ - t₁) • Pi.single d (1 : ℝ) := by
    ext j
    by_cases hjd : j = d
    · subst hjd; simp
    · simp [Function.update_of_ne hjd, Pi.single_eq_of_ne hjd]
  have hlt' := hpc (Set.mem_univ (Function.update θ d t₁))
    (Set.mem_univ (Function.update θ d t₂)) hlt
  rw [hsub, map_smul, smul_eq_mul, mul_comm] at hlt'
  exact hlt'

/-- For a single attribute (`[Unique D]`), coordinate-wise pseudo-convexity is equivalent to
joint pseudo-convexity on `D → ℝ`. -/
theorem coordinateWisePseudoconvex_iff_pseudoconvexOn_of_unique [Unique D] {f : (D → ℝ) → ℝ} :
    CoordinateWisePseudoconvex f ↔ Optimization.PseudoconvexOn Set.univ f := by
  constructor
  · intro hcw
    rw [coordinateWisePseudoconvex_iff] at hcw
    rw [Optimization.pseudoconvexOn_def, differentiableOn_univ]
    set d0 : D := default
    have hslice := hcw 0 d0
    have heq : f = fun θ : D → ℝ => coordSlice f 0 d0 (θ d0) := by
      funext θ
      simp only [coordSlice_apply]
      congr 1
      ext j
      rw [Unique.eq_default j]
      simp [d0]
    have hdiff : Differentiable ℝ f := by
      rw [heq]
      exact hslice.1.comp (differentiable_apply d0)
    refine ⟨hdiff, fun x _ y _ hlt => ?_⟩
    have hderiv0 : HasFDerivAt (coordSlice f 0 d0 ∘ fun θ : D → ℝ => θ d0)
        ((deriv (coordSlice f 0 d0) (x d0)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D => ℝ) d0) x := by
      have hd1 : HasDerivAt (coordSlice f 0 d0) (deriv (coordSlice f 0 d0) (x d0)) (x d0) :=
        (hslice.1 (x d0)).hasDerivAt
      have hd2 : HasFDerivAt (fun θ : D → ℝ => θ d0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D => ℝ) d0) x :=
        hasFDerivAt_apply d0 x
      simpa [ContinuousLinearMap.smulRight_apply] using hd1.comp_hasFDerivAt x hd2
    have hderiv : HasFDerivAt f
        ((deriv (coordSlice f 0 d0) (x d0)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D => ℝ) d0) x := by
      convert hderiv0 using 1
      exact heq
    rw [hderiv.fderiv]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul]
    have hlt' : coordSlice f 0 d0 (y d0) < coordSlice f 0 d0 (x d0) := by
      have hx : f x = coordSlice f 0 d0 (x d0) := congrFun heq x
      have hy : f y = coordSlice f 0 d0 (y d0) := congrFun heq y
      linarith
    have hneg := hslice.2 (x d0) (y d0) hlt'
    linarith
  · exact pseudoconvexOn_imp_coordinateWise

end CoordinateWisePredicates

section Derivatives

variable {A W H D : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]

/-- The 1D coordinate slice of `pathUtility` is affine:
`V_h(update θ d t) = t * Z_{h,d} + ∑_{j ≠ d} θ_j Z_{h,j}`. -/
lemma ExogenousLUE.pathUtility_update (M : ExogenousLUE A W H D) (θ : D → ℝ) (d : D)
    (t : ℝ) (h : H) :
    M.pathUtility (Function.update θ d t) h =
      M.pathUtility θ h + (t - θ d) * M.pathAttr h d := by
  simp only [ExogenousLUE.pathUtility_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
  have hrest :
      ∑ j ∈ Finset.univ.erase d, Function.update θ d t j * M.pathAttr h j =
        ∑ j ∈ Finset.univ.erase d, θ j * M.pathAttr h j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  ring

/-- Derivative of the `d`-th coordinate slice of `pathUtility` equals `M.pathAttr h d`. -/
lemma ExogenousLUE.hasDerivAt_pathUtility_slice (M : ExogenousLUE A W H D) (θ : D → ℝ)
    (d : D) (h : H) (t : ℝ) :
    HasDerivAt (fun s => M.pathUtility (Function.update θ d s) h) (M.pathAttr h d) t := by
  have heq : (fun s => M.pathUtility (Function.update θ d s) h) =
      fun s => M.pathUtility θ h + (s - θ d) * M.pathAttr h d := by
    funext s; exact M.pathUtility_update θ d s h
  rw [heq]
  have hd : HasDerivAt (fun s : ℝ => (s - θ d) * M.pathAttr h d) (1 * M.pathAttr h d) t :=
    ((hasDerivAt_id t).sub_const (θ d)).mul_const (M.pathAttr h d)
  simpa using hd.const_add (M.pathUtility θ h)

/-- Exact partial derivative of the multinomial logit path choice probability
(Appendix `appendix:ssec:monotonicity-traffic-count-functions`, Eq. `eq:sign-softmax`, and
Appendix `appendix:sssec:gradients`, Eq. (1545)):
`∂p_h/∂θ_d = p_h(θ) * ∑_{j ∈ H_{od(h)}} p_j(θ) * (Z_{h,d} - Z_{j,d})`. -/
theorem ExogenousLUE.hasDerivAt_pathProb_slice (M : ExogenousLUE A W H D) (θ : D → ℝ)
    (d : D) (h : H) (t : ℝ) :
    HasDerivAt (coordSlice (fun θ' => M.pathProb θ' h) θ d)
      (M.pathProb (Function.update θ d t) h *
        ∑ j ∈ M.pathsOf (M.od h),
          M.pathProb (Function.update θ d t) j * (M.pathAttr h d - M.pathAttr j d)) t := by
  set θ' := Function.update θ d t
  have hnum : HasDerivAt (fun s => Real.exp (M.pathUtility (Function.update θ d s) h))
      (Real.exp (M.pathUtility θ' h) * M.pathAttr h d) t :=
    (M.hasDerivAt_pathUtility_slice θ d h t).exp
  have hden : HasDerivAt
      (fun s => ∑ j ∈ M.pathsOf (M.od h), Real.exp (M.pathUtility (Function.update θ d s) j))
      (∑ j ∈ M.pathsOf (M.od h), Real.exp (M.pathUtility θ' j) * M.pathAttr j d) t :=
    HasDerivAt.fun_sum fun j _ => (M.hasDerivAt_pathUtility_slice θ d j t).exp
  have hden_pos : 0 < ∑ j ∈ M.pathsOf (M.od h), Real.exp (M.pathUtility θ' j) :=
    Finset.sum_exp_pos (M.pathsOf_nonempty (M.od h)) (M.pathUtility θ')
  have hquot := hnum.div hden hden_pos.ne'
  have hslice_eq : coordSlice (fun θ'' => M.pathProb θ'' h) θ d =
      fun s => Real.exp (M.pathUtility (Function.update θ d s) h) /
        ∑ j ∈ M.pathsOf (M.od h), Real.exp (M.pathUtility (Function.update θ d s) j) := by
    funext s
    exact M.pathProb_eq_div (Function.update θ d s) h
  rw [hslice_eq]
  refine hquot.congr_deriv ?_
  set Z := ∑ j ∈ M.pathsOf (M.od h), Real.exp (M.pathUtility θ' j)
  have hZ : Z ≠ 0 := hden_pos.ne'
  have hprob_j : ∀ j ∈ M.pathsOf (M.od h),
      M.pathProb θ' j = Real.exp (M.pathUtility θ' j) / Z := by
    intro j hj
    rw [ExogenousLUE.pathProb_eq_div, M.mem_pathsOf.mp hj]
  calc
    (Real.exp (M.pathUtility θ' h) * M.pathAttr h d * Z -
        Real.exp (M.pathUtility θ' h) *
          ∑ j ∈ M.pathsOf (M.od h), Real.exp (M.pathUtility θ' j) * M.pathAttr j d) / Z ^ 2
      = (Real.exp (M.pathUtility θ' h) / Z) *
          ((M.pathAttr h d * Z -
            ∑ j ∈ M.pathsOf (M.od h), Real.exp (M.pathUtility θ' j) * M.pathAttr j d) / Z) := by
        field_simp [hZ]
    _ = M.pathProb θ' h *
          ∑ j ∈ M.pathsOf (M.od h), M.pathProb θ' j * (M.pathAttr h d - M.pathAttr j d) := by
        rw [ExogenousLUE.pathProb_eq_div]
        congr 1
        have hsum_num :
            M.pathAttr h d * Z -
              ∑ j ∈ M.pathsOf (M.od h), Real.exp (M.pathUtility θ' j) * M.pathAttr j d =
            ∑ j ∈ M.pathsOf (M.od h),
              Real.exp (M.pathUtility θ' j) * (M.pathAttr h d - M.pathAttr j d) := by
          rw [show Z = ∑ j ∈ M.pathsOf (M.od h), Real.exp (M.pathUtility θ' j) from rfl,
            Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [hsum_num, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hprob_j j hj, mul_div_right_comm]

/-- Partial derivative of `pathProb` at `θ` along coordinate `d`. -/
lemma ExogenousLUE.partialDeriv_pathProb (M : ExogenousLUE A W H D) (θ : D → ℝ)
    (d : D) (h : H) :
    partialDeriv (fun θ' => M.pathProb θ' h) θ d =
      M.pathProb θ h *
        ∑ j ∈ M.pathsOf (M.od h),
          M.pathProb θ j * (M.pathAttr h d - M.pathAttr j d) := by
  have hd := M.hasDerivAt_pathProb_slice θ d h (θ d)
  simpa [partialDeriv_def, Function.update_eq_self] using hd.deriv

/-- Exact partial derivative of the predicted link flow `x_a(θ)` along coordinate `d`
(Appendix `appendix:sssec:gradients`, Eq. (1539)). -/
theorem ExogenousLUE.hasDerivAt_linkFlow_slice (M : ExogenousLUE A W H D) (θ : D → ℝ)
    (d : D) (a : A) (t : ℝ) :
    HasDerivAt (coordSlice (fun θ' => M.linkFlow θ' a) θ d)
      (∑ h : H, M.delta a h * (M.demand (M.od h) *
        (M.pathProb (Function.update θ d t) h *
          ∑ j ∈ M.pathsOf (M.od h),
            M.pathProb (Function.update θ d t) j * (M.pathAttr h d - M.pathAttr j d)))) t := by
  have heq : coordSlice (fun θ' => M.linkFlow θ' a) θ d =
      fun s => ∑ h : H, M.delta a h * (M.demand (M.od h) *
        coordSlice (fun θ' => M.pathProb θ' h) θ d s) := by
    funext s; rfl
  rw [heq]
  exact HasDerivAt.fun_sum fun h _ =>
    ((M.hasDerivAt_pathProb_slice θ d h t).const_mul (M.demand (M.od h))).const_mul (M.delta a h)

/-- Partial derivative of `linkFlow` at `θ` along coordinate `d`. -/
lemma ExogenousLUE.partialDeriv_linkFlow (M : ExogenousLUE A W H D) (θ : D → ℝ)
    (d : D) (a : A) :
    partialDeriv (fun θ' => M.linkFlow θ' a) θ d =
      ∑ h : H, M.delta a h * (M.demand (M.od h) *
        partialDeriv (fun θ' => M.pathProb θ' h) θ d) := by
  have hd := M.hasDerivAt_linkFlow_slice θ d a (θ d)
  rw [partialDeriv_def, hd.deriv]
  simp only [Function.update_eq_self, M.partialDeriv_pathProb]

/-- Exact partial derivative of the LUE objective `ℓ(θ)` along coordinate `d`
(Appendix `appendix:sssec:gradients`, Eq. (1520)):
`∂ℓ/∂θ_d = 2 ∑_{a ∈ A^o} (x_a(θ) - x̄_a) * ∂x_a/∂θ_d`. -/
theorem ExogenousLUE.hasDerivAt_lueObjective_slice (M : ExogenousLUE A W H D) (θ : D → ℝ)
    (d : D) (t : ℝ) :
    HasDerivAt (coordSlice M.lueObjective θ d)
      (2 * ∑ a ∈ M.obsLinks,
        (M.linkFlow (Function.update θ d t) a - M.obsCount a) *
          partialDeriv (fun θ' => M.linkFlow θ' a) (Function.update θ d t) d) t := by
  set θ' := Function.update θ d t
  have heq : coordSlice M.lueObjective θ d =
      fun s => ∑ a ∈ M.obsLinks,
        (coordSlice (fun θ'' => M.linkFlow θ'' a) θ d s - M.obsCount a) ^ 2 := by
    funext s; rfl
  rw [heq]
  have hsum : HasDerivAt
      (fun s => ∑ a ∈ M.obsLinks,
        (coordSlice (fun θ'' => M.linkFlow θ'' a) θ d s - M.obsCount a) ^ 2)
      (∑ a ∈ M.obsLinks,
        2 * (M.linkFlow θ' a - M.obsCount a) *
          partialDeriv (fun θ'' => M.linkFlow θ'' a) θ' d) t := by
    refine HasDerivAt.fun_sum fun a _ => ?_
    have hd := (M.hasDerivAt_linkFlow_slice θ d a t).sub_const (M.obsCount a)
    have hsq := hd.pow 2
    refine hsq.congr_deriv ?_
    rw [M.partialDeriv_linkFlow]
    simp only [M.partialDeriv_pathProb, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      coordSlice_apply]
    ring
  refine hsum.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- Partial derivative of `lueObjective` at `θ` along coordinate `d`. -/
lemma ExogenousLUE.partialDeriv_lueObjective (M : ExogenousLUE A W H D) (θ : D → ℝ) (d : D) :
    partialDeriv M.lueObjective θ d =
      2 * ∑ a ∈ M.obsLinks,
        (M.linkFlow θ a - M.obsCount a) * partialDeriv (fun θ' => M.linkFlow θ' a) θ d := by
  have hd := M.hasDerivAt_lueObjective_slice θ d (θ d)
  simpa [partialDeriv_def, Function.update_eq_self] using hd.deriv

/-- Smoothness (`Differentiable ℝ`) of `pathUtility`, `pathProb`, `linkFlow`, and `lueObjective`
as multivariate functions on `D → ℝ`. -/
lemma ExogenousLUE.differentiable_pathUtility (M : ExogenousLUE A W H D) (h : H) :
    Differentiable ℝ (fun θ : D → ℝ => M.pathUtility θ h) := by
  unfold ExogenousLUE.pathUtility
  exact Differentiable.fun_sum fun d _ => (differentiable_apply d).mul_const (M.pathAttr h d)

lemma ExogenousLUE.differentiable_pathProb (M : ExogenousLUE A W H D) (h : H) :
    Differentiable ℝ (fun θ : D → ℝ => M.pathProb θ h) := by
  intro θ
  have heq : (fun θ' : D → ℝ => M.pathProb θ' h) =
      fun θ' : D → ℝ => Real.exp (M.pathUtility θ' h) *
        (∑ j ∈ M.pathsOf (M.od h), Real.exp (M.pathUtility θ' j))⁻¹ := by
    funext θ'
    rw [M.pathProb_eq_div, div_eq_mul_inv]
  rw [heq]
  have hnum : DifferentiableAt ℝ (fun θ' : D → ℝ => Real.exp (M.pathUtility θ' h)) θ :=
    (M.differentiable_pathUtility h θ).exp
  have hden : DifferentiableAt ℝ
      (fun θ' : D → ℝ => ∑ j ∈ M.pathsOf (M.od h), Real.exp (M.pathUtility θ' j)) θ :=
    DifferentiableAt.fun_sum fun j _ => (M.differentiable_pathUtility j θ).exp
  have hpos : ∑ j ∈ M.pathsOf (M.od h), Real.exp (M.pathUtility θ j) ≠ 0 :=
    (Finset.sum_exp_pos (M.pathsOf_nonempty (M.od h)) (M.pathUtility θ)).ne'
  exact hnum.mul ((differentiableAt_inv hpos).comp θ hden)

lemma ExogenousLUE.differentiable_linkFlow (M : ExogenousLUE A W H D) (a : A) :
    Differentiable ℝ (fun θ : D → ℝ => M.linkFlow θ a) := by
  unfold ExogenousLUE.linkFlow
  exact Differentiable.fun_sum fun h _ =>
    ((M.differentiable_pathProb h).const_mul (M.demand (M.od h))).const_mul (M.delta a h)

lemma ExogenousLUE.differentiable_lueObjective (M : ExogenousLUE A W H D) :
    Differentiable ℝ M.lueObjective := by
  unfold ExogenousLUE.lueObjective
  exact Differentiable.fun_sum fun a _ =>
    ((M.differentiable_linkFlow a).sub_const (M.obsCount a)).pow 2

/-- The Fréchet derivative of any differentiable function `f : (D → ℝ) → ℝ` acts on `v : D → ℝ`
as the inner product with its partial derivatives `∑ d, partialDeriv f θ d * v d`. -/
lemma fderiv_apply_eq_sum_partialDeriv {f : (D → ℝ) → ℝ} {θ : D → ℝ}
    (hf : DifferentiableAt ℝ f θ) (v : D → ℝ) :
    fderiv ℝ f θ v = ∑ d : D, partialDeriv f θ d * v d := by
  have hv : v = ∑ d : D, v d • Pi.single d (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  congr 1
  have hf' : HasFDerivAt f (fderiv ℝ f θ) (Function.update θ d (θ d)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  have hcomp : HasDerivAt (coordSlice f θ d)
      (fderiv ℝ f θ (Pi.single d (1 : ℝ))) (θ d) :=
    hf'.comp_hasDerivAt (θ d) (hasDerivAt_update θ d (θ d))
  exact hcomp.deriv.symm

/-- `fderiv ℝ f θ = 0` iff all partial derivatives `partialDeriv f θ d` vanish. -/
lemma fderiv_eq_zero_iff_forall_partialDeriv_eq_zero {D' : Type*} [Finite D'] [DecidableEq D']
    {f : (D' → ℝ) → ℝ} {θ : D' → ℝ} (hf : DifferentiableAt ℝ f θ) :
    fderiv ℝ f θ = 0 ↔ ∀ d : D', partialDeriv f θ d = 0 := by
  have := Fintype.ofFinite D'
  constructor
  · intro h0 d
    have := fderiv_apply_eq_sum_partialDeriv hf (Pi.single d (1 : ℝ))
    rw [h0, zero_apply] at this
    simpa [Pi.single_apply] using this.symm
  · intro h0
    ext v
    rw [fderiv_apply_eq_sum_partialDeriv hf v]
    simp [h0]

end Derivatives

end Papers.arxiv_2204_10964
