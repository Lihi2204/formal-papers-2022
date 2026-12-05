module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin, Oleg.
   O. Khamisov, Pavel Dvurechensky, Alexander Gasnikov, "Decentralized convex optimization under
   affine constraints for power systems control", arXiv:2203.16686 (v1),
   https://arxiv.org/abs/2203.16686. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16686.DomainAndSmoothness
public import Papers.arxiv_2203_16686.SaddleState

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# DC Optimal Power Flow Reduction and Three-Bus Interior Saddle Witness

Formalization of Section 8 (`main.tex:738-776`) of D. Yarmoshik, A. Rogozin, O. O. Khamisov,
P. Dvurechensky, and A. Gasnikov, *Decentralized convex optimization under affine constraints
for power systems control* (`arXiv:2203.16686v1`), reducing the direct-current optimal power flow
(DC-OPF) problem to a coupled-constraint `DistributedProgram` and instantiating a concrete
three-bus connected power network with an explicit interior centralized and distributed saddle
point.

## Main declarations

- **DC-OPF problem carrier and native optimality**: `DCOptimalPowerFlow`,
  `DCOptimalPowerFlow.HasSmoothConvexCost`, `DCOptimalPowerFlow.obj`, `IsDCOPFFeasible`,
  `IsDCOPFOpt`, `sum_pG_eq_sum_pDemand_of_isDCOPFFeasible`.
- **Canonical reduction to `DistributedProgram`**: `lineConstraintEquiv`,
  `DCOptimalPowerFlow.toDistributedProgram`, `DCOptimalPowerFlow.primal`,
  `DCOptimalPowerFlow.gen`, `DCOptimalPowerFlow.angle`, `DCOptimalPowerFlow.gradX`,
  `DCOptimalPowerFlow.gradTx`, `hasSmoothConvexObj_dcOPF`, `primalObj_dcOPF`,
  `isCentralizedFeasible_dcOPF_iff`, `isDCOPFFeasible_iff_isCentralizedFeasible`,
  `isCentralizedOpt_dcOPF_iff`, `isDCOPFOpt_iff_isCentralizedOpt`,
  `isDCOPFOpt_iff_exists_distSaddlePoint`, `isDCOPFOpt_iff_exists_algSaddlePoint`,
  `minPosSingularValue_coupledConMatrix_transpose_pos`,
  `minPosSingularValue_localConMatrix_transpose_pos`.
- **Concrete three-bus connected DC-OPF witness**: `threeBusDCOPF`, `threeBusPStar`,
  `threeBusThetaStar`, `threeBusBxStar`, `threeBusYStar`,
  `threeBusDCOPF_refutes_unbound_nodal_balance`, `threeBusDCOPF_interior_saddle_witness`,
  `exists_algSaddlePoint_threeBusDCOPF`.

## Source correspondence

- Section 8 (`main.tex:738-776`, equations `(742)-(751)` and parameter specifications
  `(754)-(775)`) of `main.tex` (`arXiv:2203.16686v1`).

## Formalization Notes

- In `main.tex:747`, the nodal active power balance is printed as
  `p_i^G - p_i^D = B_{ij}(θ_i - θ_j)` with an unbound bus index `j`, omitting `∑_{j=1}^l`
  (setting `j = i` in the literal unsummed equation forces `p_i^G = p_i^D` at every bus, refuted on
  `threeBusDCOPF` in `threeBusDCOPF_refutes_unbound_nodal_balance`).
- In `main.tex:750` and `main.tex:766`, the thermal line limit divides by `X_{ij}` while defining
  `X_{ij} = -B_{ij}` with `B_{ij} = 0` when no line connects buses `i` and `j`; in lossless DC
  power flow the line flow is `B_{ij}(θ_i - θ_j)`, so the thermal limit is formulated uniformly as
  `|B_{ij}(θ_i - θ_j)| ≤ F_{ij}^{max}` without division by zero on non-adjacent bus pairs.
-/

public section

open Module InnerProductSpace
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2203_16686

/-! ### 1. DC Optimal Power Flow Carrier, Smooth Convex Costs, and Direct Optimality -/

section DCOPFModel

/-- Input data for the direct-current optimal power flow (DC-OPF) problem on an `l`-bus power
network (`main.tex:742-775`). -/
@[ext]
structure DCOptimalPowerFlow (l : ℕ) where
  /-- Minimal active power generation `p_i^{G,min}` at bus `i` (`main.tex:763`). -/
  pMin : Fin l → ℝ
  /-- Maximal active power generation `p_i^{G,max}` at bus `i` (`main.tex:763`). -/
  pMax : Fin l → ℝ
  /-- Maximal bus voltage phase-angle magnitude `θ_i^{max}` defining `[-θ_i^{max}, θ_i^{max}]`
  (`main.tex:764`). -/
  thetaMax : Fin l → ℝ
  /-- Active power demand `p_i^D` at bus `i` (`main.tex:765`). -/
  pDemand : Fin l → ℝ
  /-- Bus susceptance matrix `B_{ij}` (`main.tex:766`). -/
  B : Matrix (Fin l) (Fin l) ℝ
  /-- Thermal active power-flow limit `F_{ij}^{max}` on bus pair `(i, j)` (`main.tex:768`). -/
  fMax : Fin l → Fin l → ℝ
  /-- Generator operating cost function `c_i(p_i^G)` at bus `i` (`main.tex:744, 774`). -/
  cost : Fin l → ℝ → ℝ
  /-- Derivative `c_i'(p_i^G)` of the generator operating cost at bus `i`. -/
  dCost : Fin l → ℝ → ℝ
  /-- Lipschitz smoothness constant `L_i` of `c_i'` on `[p_i^{G,min}, p_i^{G,max}]`. -/
  lipCost : Fin l → ℝ

/-- Smoothness and convexity assumption (`main.tex:774`, Assumption 1) on the generator operating
cost functions `c_k` over `[pMin k, pMax k]`. -/
structure DCOptimalPowerFlow.HasSmoothConvexCost {l : ℕ} (opf : DCOptimalPowerFlow l) :
    Prop where
  /-- Nonnegativity of each generator cost Lipschitz smoothness constant `lipCost k`. -/
  nonneg_lip : ∀ k, 0 ≤ opf.lipCost k
  /-- Convexity of `cost k` on `[pMin k, pMax k]`. -/
  convexOn_cost : ∀ k, ConvexOn ℝ (Set.Icc (opf.pMin k) (opf.pMax k)) (opf.cost k)
  /-- Differentiability of `cost k` on `ℝ` with derivative `dCost k`. -/
  hasDerivAt_cost : ∀ k p, HasDerivAt (opf.cost k) (opf.dCost k p) p
  /-- Lipschitz continuity of `dCost k` on `[pMin k, pMax k]`. -/
  lipschitz_dCost : ∀ k p₁ p₂,
    p₁ ∈ Set.Icc (opf.pMin k) (opf.pMax k) →
    p₂ ∈ Set.Icc (opf.pMin k) (opf.pMax k) →
    |opf.dCost k p₁ - opf.dCost k p₂| ≤ opf.lipCost k * |p₁ - p₂|

/-- Total generation operating cost `∑_{i=1}^l c_i(p_i^G)` (`main.tex:744`). -/
def DCOptimalPowerFlow.obj {l : ℕ} (opf : DCOptimalPowerFlow l) (pG : Fin l → ℝ) : ℝ :=
  ∑ i : Fin l, opf.cost i (pG i)

theorem DCOptimalPowerFlow.obj_def {l : ℕ} (opf : DCOptimalPowerFlow l) (pG : Fin l → ℝ) :
    opf.obj pG = ∑ i : Fin l, opf.cost i (pG i) := by rfl

/-- Feasibility of a generation-angle dispatch `(pG, theta)` for the DC-OPF problem
(`main.tex:743-770`): generator box bounds, phase-angle box bounds, nodal active power balance
`p_i^G - p_i^D = ∑_j B_{ij}(θ_i - θ_j)`, and thermal line limits
`|B_{ij}(θ_i - θ_j)| ≤ F_{ij}^{max}`. -/
def IsDCOPFFeasible {l : ℕ} (opf : DCOptimalPowerFlow l) (pG theta : Fin l → ℝ) : Prop :=
  (∀ i : Fin l, opf.pMin i ≤ pG i ∧ pG i ≤ opf.pMax i) ∧
    (∀ i : Fin l, -opf.thetaMax i ≤ theta i ∧ theta i ≤ opf.thetaMax i) ∧
    (∀ i : Fin l, pG i - opf.pDemand i = ∑ j : Fin l, opf.B i j * (theta i - theta j)) ∧
    (∀ i j : Fin l, |opf.B i j * (theta i - theta j)| ≤ opf.fMax i j)

theorem isDCOPFFeasible_def {l : ℕ} (opf : DCOptimalPowerFlow l) (pG theta : Fin l → ℝ) :
    IsDCOPFFeasible opf pG theta ↔
      (∀ i : Fin l, opf.pMin i ≤ pG i ∧ pG i ≤ opf.pMax i) ∧
        (∀ i : Fin l, -opf.thetaMax i ≤ theta i ∧ theta i ≤ opf.thetaMax i) ∧
        (∀ i : Fin l, pG i - opf.pDemand i = ∑ j : Fin l, opf.B i j * (theta i - theta j)) ∧
        (∀ i j : Fin l, |opf.B i j * (theta i - theta j)| ≤ opf.fMax i j) := Iff.rfl

/-- Global optimality of a generation-angle dispatch `(pG, theta)` for the DC-OPF problem
(`main.tex:742-752`). -/
def IsDCOPFOpt {l : ℕ} (opf : DCOptimalPowerFlow l) (pG theta : Fin l → ℝ) : Prop :=
  IsDCOPFFeasible opf pG theta ∧
    ∀ pG' theta' : Fin l → ℝ, IsDCOPFFeasible opf pG' theta' → opf.obj pG ≤ opf.obj pG'

theorem isDCOPFOpt_def {l : ℕ} (opf : DCOptimalPowerFlow l) (pG theta : Fin l → ℝ) :
    IsDCOPFOpt opf pG theta ↔
      IsDCOPFFeasible opf pG theta ∧
        ∀ pG' theta' : Fin l → ℝ, IsDCOPFFeasible opf pG' theta' → opf.obj pG ≤ opf.obj pG' :=
  Iff.rfl

private lemma sum_susceptance_angle_diff_eq_zero {l : ℕ} {B : Matrix (Fin l) (Fin l) ℝ}
    (hB : B.IsSymm) (theta : Fin l → ℝ) :
    ∑ i : Fin l, ∑ j : Fin l, B i j * (theta i - theta j) = 0 := by
  have hswap : (∑ i : Fin l, ∑ j : Fin l, B i j * (theta i - theta j)) =
      -(∑ i : Fin l, ∑ j : Fin l, B i j * (theta i - theta j)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : B j i = B i j := congr_fun₂ hB i j
    rw [hji]
    ring
  linarith

/-- Conservation of active power in lossless DC power flow: when `opf.B` is symmetric, every
feasible dispatch `(pG, theta)` satisfies `∑_i pG i = ∑_i opf.pDemand i`. -/
theorem sum_pG_eq_sum_pDemand_of_isDCOPFFeasible {l : ℕ} {opf : DCOptimalPowerFlow l}
    (hB : opf.B.IsSymm) {pG theta : Fin l → ℝ} (hfeas : IsDCOPFFeasible opf pG theta) :
    ∑ i : Fin l, pG i = ∑ i : Fin l, opf.pDemand i := by
  have hbal : ∑ i : Fin l, (pG i - opf.pDemand i) =
      ∑ i : Fin l, ∑ j : Fin l, opf.B i j * (theta i - theta j) :=
    Finset.sum_congr rfl fun i _ ↦ hfeas.2.2.1 i
  rw [Finset.sum_sub_distrib, sum_susceptance_angle_diff_eq_zero hB] at hbal
  exact sub_eq_zero.mp hbal

end DCOPFModel

/-! ### 2. Canonical Reduction to `DistributedProgram` and Equivalence Theorems -/

section DistributedReduction

/-- Bijection indexing the `l² + l²` upper and lower directed thermal line-flow inequalities by
`(Fin l × Fin l) ⊕ (Fin l × Fin l)`. -/
def lineConstraintEquiv (l : ℕ) : ((Fin l × Fin l) ⊕ (Fin l × Fin l)) ≃ Fin (l * l + l * l) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

theorem lineConstraintEquiv_def (l : ℕ) :
    lineConstraintEquiv l =
      (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv := by rfl

/-- Canonical decentralized reformulation of an `l`-bus DC-OPF problem as a `DistributedProgram l`
(`main.tex:158-166, 742-775`): each bus `k` holds private variable `x^k = (p_k^G, θ_k) ∈ ℝ²` in
`[pMin k, pMax k] × [-thetaMax k, thetaMax k]` with local cost `c_k(p_k^G)`, `m = l` coupled nodal
power-balance equalities, `h = l² + l²` coupled thermal line-flow inequalities, and `nShared = 0`.
-/
abbrev DCOptimalPowerFlow.toDistributedProgram {l : ℕ} (opf : DCOptimalPowerFlow l) :
    DistributedProgram l where
  n := fun _ ↦ 2
  nShared := 0
  m := l
  h := l * l + l * l
  mShared := 0
  hShared := 0
  f := fun k x _ ↦ opf.cost k (x 0)
  A := fun k ↦ Matrix.of fun i c ↦
    match c with
    | 0 => if k = i then 1 else 0
    | 1 => (if k = i then -∑ j : Fin l, opf.B i j else 0) + opf.B i k
  b := fun k i ↦ if k = i then opf.pDemand i else 0
  C := fun k ↦ Matrix.of fun r c ↦
    match c with
    | 0 => 0
    | 1 =>
      match (lineConstraintEquiv l).symm r with
      | .inl (i, j) => (if k = i then opf.B i j else 0) - (if k = j then opf.B i j else 0)
      | .inr (i, j) => (if k = j then opf.B i j else 0) - (if k = i then opf.B i j else 0)
  d := fun k r ↦
    match (lineConstraintEquiv l).symm r with
    | .inl (i, j) => if k = i then opf.fMax i j else 0
    | .inr (i, j) => if k = i then opf.fMax i j else 0
  ATilde := 0
  bTilde := Fin.elim0
  CTilde := 0
  dTilde := Fin.elim0
  xLo := fun k ↦ ![opf.pMin k, -opf.thetaMax k]
  xHi := fun k ↦ ![opf.pMax k, opf.thetaMax k]
  xTildeLo := Fin.elim0
  xTildeHi := Fin.elim0

/-- Embedding of generation and phase-angle profiles `(pG, theta)` into
`PrivateSpace opf.toDistributedProgram` via `x^k = (pG k, theta k)`. -/
def DCOptimalPowerFlow.primal {l : ℕ} (opf : DCOptimalPowerFlow l) (pG theta : Fin l → ℝ) :
    PrivateSpace opf.toDistributedProgram :=
  WithLp.toLp 2 fun k ↦ WithLp.toLp 2 ![pG k, theta k]

theorem DCOptimalPowerFlow.primal_def {l : ℕ} (opf : DCOptimalPowerFlow l)
    (pG theta : Fin l → ℝ) :
    opf.primal pG theta = WithLp.toLp 2 fun k ↦ WithLp.toLp 2 ![pG k, theta k] := by rfl

@[simp, grind =]
theorem DCOptimalPowerFlow.primal_apply_zero {l : ℕ} (opf : DCOptimalPowerFlow l)
    (pG theta : Fin l → ℝ) (k : Fin l) :
    opf.primal pG theta k (0 : Fin 2) = pG k := by rfl

@[simp, grind =]
theorem DCOptimalPowerFlow.primal_apply_one {l : ℕ} (opf : DCOptimalPowerFlow l)
    (pG theta : Fin l → ℝ) (k : Fin l) :
    opf.primal pG theta k (1 : Fin 2) = theta k := by rfl

/-- Extraction of the generator active-power profile `pG k = bx k 0` from a stacked private vector
`bx : PrivateSpace opf.toDistributedProgram`. -/
def DCOptimalPowerFlow.gen {l : ℕ} (opf : DCOptimalPowerFlow l)
    (bx : PrivateSpace opf.toDistributedProgram) : Fin l → ℝ :=
  fun k ↦ bx k (0 : Fin 2)

theorem DCOptimalPowerFlow.gen_def {l : ℕ} (opf : DCOptimalPowerFlow l)
    (bx : PrivateSpace opf.toDistributedProgram) :
    opf.gen bx = fun k ↦ bx k (0 : Fin 2) := by rfl

@[simp, grind =]
theorem DCOptimalPowerFlow.gen_apply {l : ℕ} (opf : DCOptimalPowerFlow l)
    (bx : PrivateSpace opf.toDistributedProgram) (k : Fin l) :
    opf.gen bx k = bx k (0 : Fin 2) := by rfl

/-- Extraction of the bus voltage phase-angle profile `theta k = bx k 1` from a stacked private
vector `bx : PrivateSpace opf.toDistributedProgram`. -/
def DCOptimalPowerFlow.angle {l : ℕ} (opf : DCOptimalPowerFlow l)
    (bx : PrivateSpace opf.toDistributedProgram) : Fin l → ℝ :=
  fun k ↦ bx k (1 : Fin 2)

theorem DCOptimalPowerFlow.angle_def {l : ℕ} (opf : DCOptimalPowerFlow l)
    (bx : PrivateSpace opf.toDistributedProgram) :
    opf.angle bx = fun k ↦ bx k (1 : Fin 2) := by rfl

@[simp, grind =]
theorem DCOptimalPowerFlow.angle_apply {l : ℕ} (opf : DCOptimalPowerFlow l)
    (bx : PrivateSpace opf.toDistributedProgram) (k : Fin l) :
    opf.angle bx k = bx k (1 : Fin 2) := by rfl

@[simp, grind =]
theorem DCOptimalPowerFlow.gen_primal {l : ℕ} (opf : DCOptimalPowerFlow l)
    (pG theta : Fin l → ℝ) : opf.gen (opf.primal pG theta) = pG := by rfl

@[simp, grind =]
theorem DCOptimalPowerFlow.angle_primal {l : ℕ} (opf : DCOptimalPowerFlow l)
    (pG theta : Fin l → ℝ) : opf.angle (opf.primal pG theta) = theta := by rfl

@[simp, grind =]
theorem DCOptimalPowerFlow.primal_gen_angle {l : ℕ} (opf : DCOptimalPowerFlow l)
    (bx : PrivateSpace opf.toDistributedProgram) :
    opf.primal (opf.gen bx) (opf.angle bx) = bx := by
  ext k (c : Fin 2)
  fin_cases c <;> rfl

/-- Private gradient map `∇_{x^k} f^k(x^k, x̃) = (c_k'(x^k_0), 0)` of `opf.toDistributedProgram`.
-/
def DCOptimalPowerFlow.gradX {l : ℕ} (opf : DCOptimalPowerFlow l) :
    ∀ k : Fin l, EuclideanSpace ℝ (Fin (opf.toDistributedProgram.n k)) →
      SharedSpace opf.toDistributedProgram →
      EuclideanSpace ℝ (Fin (opf.toDistributedProgram.n k)) :=
  fun k x _ ↦ WithLp.toLp 2 ![opf.dCost k (x (0 : Fin 2)), 0]

theorem DCOptimalPowerFlow.gradX_def {l : ℕ} (opf : DCOptimalPowerFlow l) (k : Fin l)
    (x : EuclideanSpace ℝ (Fin (opf.toDistributedProgram.n k)))
    (tx : SharedSpace opf.toDistributedProgram) :
    opf.gradX k x tx = WithLp.toLp 2 ![opf.dCost k (x (0 : Fin 2)), 0] := by rfl

@[simp, grind =]
theorem DCOptimalPowerFlow.gradX_apply_zero {l : ℕ} (opf : DCOptimalPowerFlow l) (k : Fin l)
    (x : EuclideanSpace ℝ (Fin (opf.toDistributedProgram.n k)))
    (tx : SharedSpace opf.toDistributedProgram) :
    opf.gradX k x tx (0 : Fin 2) = opf.dCost k (x (0 : Fin 2)) := by rfl

@[simp, grind =]
theorem DCOptimalPowerFlow.gradX_apply_one {l : ℕ} (opf : DCOptimalPowerFlow l) (k : Fin l)
    (x : EuclideanSpace ℝ (Fin (opf.toDistributedProgram.n k)))
    (tx : SharedSpace opf.toDistributedProgram) :
    opf.gradX k x tx (1 : Fin 2) = 0 := by rfl

/-- Shared gradient map `∇_{x̃} f^k = 0` on the zero-dimensional shared space of
`opf.toDistributedProgram`. -/
def DCOptimalPowerFlow.gradTx {l : ℕ} (opf : DCOptimalPowerFlow l) :
    ∀ k : Fin l, EuclideanSpace ℝ (Fin (opf.toDistributedProgram.n k)) →
      SharedSpace opf.toDistributedProgram → SharedSpace opf.toDistributedProgram :=
  fun _ _ _ ↦ 0

@[simp, grind =]
theorem DCOptimalPowerFlow.gradTx_apply {l : ℕ} (opf : DCOptimalPowerFlow l) (k : Fin l)
    (x : EuclideanSpace ℝ (Fin (opf.toDistributedProgram.n k)))
    (tx : SharedSpace opf.toDistributedProgram) :
    opf.gradTx k x tx = 0 := by rfl

/-- Smooth convex generator costs (`HasSmoothConvexCost`) imply Assumption 1 (`HasSmoothConvexObj`)
for `opf.toDistributedProgram`. -/
theorem hasSmoothConvexObj_dcOPF {l : ℕ} {opf : DCOptimalPowerFlow l}
    (hCost : opf.HasSmoothConvexCost) :
    HasSmoothConvexObj opf.toDistributedProgram opf.gradX opf.gradTx opf.lipCost where
  nonneg_L := hCost.nonneg_lip
  convexOn k := by
    let P := opf.toDistributedProgram
    refine ⟨fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦
      ⟨convex_privateBox P k hz₁.1 hz₂.1 ha hb hab,
        convex_sharedBox P hz₁.2 hz₂.2 ha hb hab⟩, ?_⟩
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have hz₁_0 : z₁.fst (0 : Fin 2) ∈ Set.Icc (opf.pMin k) (opf.pMax k) := by
      have h0 := (mem_privateBox_iff.mp hz₁.1) (0 : Fin 2)
      exact ⟨h0.1, h0.2⟩
    have hz₂_0 : z₂.fst (0 : Fin 2) ∈ Set.Icc (opf.pMin k) (opf.pMax k) := by
      have h0 := (mem_privateBox_iff.mp hz₂.1) (0 : Fin 2)
      exact ⟨h0.1, h0.2⟩
    have hlin : (a • z₁ + b • z₂).fst 0 = a * z₁.fst 0 + b * z₂.fst 0 := rfl
    change opf.cost k ((a • z₁ + b • z₂).fst 0) ≤
      a * opf.cost k (z₁.fst 0) + b * opf.cost k (z₂.fst 0)
    rw [hlin]
    simpa only [smul_eq_mul] using (hCost.convexOn_cost k).2 hz₁_0 hz₂_0 ha hb hab
  hasGradientAt k x tx := by
    let P := opf.toDistributedProgram
    let Z := WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P)
    let c0L : Z →ₗ[ℝ] ℝ := ⟨⟨fun z ↦ z.fst 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let c0 : Z →L[ℝ] ℝ := ⟨c0L, c0L.continuous_of_finiteDimensional⟩
    let z₀ : Z := WithLp.toLp 2 (x, tx)
    have hcomp := (hCost.hasDerivAt_cost k (x 0)).hasFDerivAt.comp z₀ (c0.hasFDerivAt (x := z₀))
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
      DCOptimalPowerFlow.gradTx_apply, inner_zero_left, add_zero, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [DCOptimalPowerFlow.gradX_apply_zero, DCOptimalPowerFlow.gradX_apply_one,
      RCLike.inner_apply, conj_trivial, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_zero, add_zero]
    rfl
  grad_lipschitz k x₁ tx₁ x₂ tx₂ hx₁ _ hx₂ _ := by
    have hx₁_0 : x₁ 0 ∈ Set.Icc (opf.pMin k) (opf.pMax k) := by
      have h0 := (mem_privateBox_iff.mp hx₁) 0
      exact ⟨h0.1, h0.2⟩
    have hx₂_0 : x₂ 0 ∈ Set.Icc (opf.pMin k) (opf.pMax k) := by
      have h0 := (mem_privateBox_iff.mp hx₂) 0
      exact ⟨h0.1, h0.2⟩
    have hlip := hCost.lipschitz_dCost k (x₁ 0) (x₂ 0) hx₁_0 hx₂_0
    have hlhs : ‖WithLp.toLp 2 (opf.gradX k x₁ tx₁ - opf.gradX k x₂ tx₂,
        opf.gradTx k x₁ tx₁ - opf.gradTx k x₂ tx₂)‖ =
        |opf.dCost k (x₁ 0) - opf.dCost k (x₂ 0)| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      change ‖opf.gradX k x₁ tx₁ - opf.gradX k x₂ tx₂‖ ^ 2 +
        ‖opf.gradTx k x₁ tx₁ - opf.gradTx k x₂ tx₂‖ ^ 2 = _
      rw [DCOptimalPowerFlow.gradTx_apply, DCOptimalPowerFlow.gradTx_apply, sub_self, norm_zero,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, DCOptimalPowerFlow.gradX_apply_zero,
        DCOptimalPowerFlow.gradX_apply_one, sub_self, Real.norm_eq_abs, sq_abs]
      ring
    have hrhs : |x₁ 0 - x₂ 0| ≤ ‖WithLp.toLp 2 (x₁ - x₂, tx₁ - tx₂)‖ := by
      rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      change |x₁ 0 - x₂ 0| ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 + ‖tx₁ - tx₂‖ ^ 2
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (x₁ 1 - x₂ 1), sq_nonneg ‖tx₁ - tx₂‖]
    rw [hlhs]
    exact hlip.trans (mul_le_mul_of_nonneg_left hrhs (hCost.nonneg_lip k))

/-- Objective identity `primalObj opf.toDistributedProgram bx tx = opf.obj (opf.gen bx)`. -/
theorem primalObj_dcOPF_eq_obj_gen {l : ℕ} (opf : DCOptimalPowerFlow l)
    (bx : PrivateSpace opf.toDistributedProgram) (tx : SharedSpace opf.toDistributedProgram) :
    primalObj opf.toDistributedProgram bx tx = opf.obj (opf.gen bx) := by
  rw [primalObj_def, DCOptimalPowerFlow.obj_def]
  rfl

/-- Objective preservation `primalObj opf.toDistributedProgram (opf.primal pG theta) 0 =
opf.obj pG`. -/
@[simp]
theorem primalObj_dcOPF {l : ℕ} (opf : DCOptimalPowerFlow l) (pG theta : Fin l → ℝ) :
    primalObj opf.toDistributedProgram (opf.primal pG theta) 0 = opf.obj pG := by
  rw [primalObj_dcOPF_eq_obj_gen, DCOptimalPowerFlow.gen_primal]

/-- Coupled equality residual formula for `opf.toDistributedProgram`: row `i` equals the nodal
active-power mismatch `pG i - pDemand i - ∑_j B_{ij}(θ_i - θ_j)`. -/
theorem coupledEqResidual_dcOPF_apply {l : ℕ} (opf : DCOptimalPowerFlow l)
    (bx : PrivateSpace opf.toDistributedProgram) (i : Fin l) :
    coupledEqResidual opf.toDistributedProgram bx i =
      opf.gen bx i - opf.pDemand i -
        ∑ j : Fin l, opf.B i j * (opf.angle bx i - opf.angle bx j) := by
  rw [coupledEqResidual_def, Finset.sum_apply]
  have hterm (k : Fin l) : localEqResidual opf.toDistributedProgram k (bx k) i =
      (if k = i then bx k 0 - (∑ j : Fin l, opf.B i j) * bx k 1 - opf.pDemand i else 0) +
        opf.B i k * bx k 1 := by
    rw [localEqResidual_def]
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      DCOptimalPowerFlow.toDistributedProgram, Matrix.of_apply]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte, DCOptimalPowerFlow.gen_apply,
    DCOptimalPowerFlow.angle_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Upper thermal line-flow inequality residual formula for `opf.toDistributedProgram` at
`lineConstraintEquiv l (.inl (i, j))`. -/
theorem coupledIneqResidual_dcOPF_inl {l : ℕ} (opf : DCOptimalPowerFlow l)
    (bx : PrivateSpace opf.toDistributedProgram) (i j : Fin l) :
    coupledIneqResidual opf.toDistributedProgram bx (lineConstraintEquiv l (.inl (i, j))) =
      opf.B i j * (opf.angle bx i - opf.angle bx j) - opf.fMax i j := by
  rw [coupledIneqResidual_def, Finset.sum_apply]
  have hterm (k : Fin l) :
      localIneqResidual opf.toDistributedProgram k (bx k) (lineConstraintEquiv l (.inl (i, j))) =
        (if k = i then opf.B i j * bx k 1 else 0) - (if k = j then opf.B i j * bx k 1 else 0) -
          (if k = i then opf.fMax i j else 0) := by
    rw [localIneqResidual_def]
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      DCOptimalPowerFlow.toDistributedProgram, Matrix.of_apply, Equiv.symm_apply_apply, zero_mul,
      zero_add]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq' Finset.univ i, Finset.sum_ite_eq' Finset.univ j,
    Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte, DCOptimalPowerFlow.angle_apply]
  ring

/-- Lower thermal line-flow inequality residual formula for `opf.toDistributedProgram` at
`lineConstraintEquiv l (.inr (i, j))`. -/
theorem coupledIneqResidual_dcOPF_inr {l : ℕ} (opf : DCOptimalPowerFlow l)
    (bx : PrivateSpace opf.toDistributedProgram) (i j : Fin l) :
    coupledIneqResidual opf.toDistributedProgram bx (lineConstraintEquiv l (.inr (i, j))) =
      -(opf.B i j * (opf.angle bx i - opf.angle bx j)) - opf.fMax i j := by
  rw [coupledIneqResidual_def, Finset.sum_apply]
  have hterm (k : Fin l) :
      localIneqResidual opf.toDistributedProgram k (bx k) (lineConstraintEquiv l (.inr (i, j))) =
        (if k = j then opf.B i j * bx k 1 else 0) - (if k = i then opf.B i j * bx k 1 else 0) -
          (if k = i then opf.fMax i j else 0) := by
    rw [localIneqResidual_def]
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      DCOptimalPowerFlow.toDistributedProgram, Matrix.of_apply, Equiv.symm_apply_apply, zero_mul,
      zero_add]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq' Finset.univ j, Finset.sum_ite_eq' Finset.univ i,
    Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte, DCOptimalPowerFlow.angle_apply]
  ring

private lemma mem_privateBoxSet_dcOPF_iff {l : ℕ} (opf : DCOptimalPowerFlow l)
    (bx : PrivateSpace opf.toDistributedProgram) :
    bx ∈ privateBoxSet opf.toDistributedProgram ↔
      (∀ i : Fin l, opf.pMin i ≤ opf.gen bx i ∧ opf.gen bx i ≤ opf.pMax i) ∧
        (∀ i : Fin l, -opf.thetaMax i ≤ opf.angle bx i ∧ opf.angle bx i ≤ opf.thetaMax i) := by
  rw [mem_privateBoxSet_iff]
  have hcoord (k : Fin l) : bx k ∈ privateBox opf.toDistributedProgram k ↔
      (opf.pMin k ≤ opf.gen bx k ∧ opf.gen bx k ≤ opf.pMax k) ∧
        (-opf.thetaMax k ≤ opf.angle bx k ∧ opf.angle bx k ≤ opf.thetaMax k) := by
    rw [mem_privateBox_iff, Fin.forall_fin_two]
    rfl
  simp_rw [hcoord]
  exact forall_and

/-- Exact feasibility equivalence between `IsCentralizedFeasible opf.toDistributedProgram bx tx`
and `IsDCOPFFeasible opf (opf.gen bx) (opf.angle bx)`. -/
theorem isCentralizedFeasible_dcOPF_iff {l : ℕ} (opf : DCOptimalPowerFlow l)
    (bx : PrivateSpace opf.toDistributedProgram) (tx : SharedSpace opf.toDistributedProgram) :
    IsCentralizedFeasible opf.toDistributedProgram bx tx ↔
      IsDCOPFFeasible opf (opf.gen bx) (opf.angle bx) := by
  rw [isCentralizedFeasible_def, isDCOPFFeasible_def, mem_privateBoxSet_dcOPF_iff]
  have htx_box : tx ∈ sharedBox opf.toDistributedProgram := fun i ↦ Fin.elim0 i
  have hseq : sharedEqResidual opf.toDistributedProgram tx = 0 := Subsingleton.elim _ _
  have hsineq : (∀ j : Fin opf.toDistributedProgram.hShared,
      sharedIneqResidual opf.toDistributedProgram tx j ≤ 0) ↔ True :=
    ⟨fun _ ↦ trivial, fun _ j ↦ Fin.elim0 j⟩
  have heq_iff : coupledEqResidual opf.toDistributedProgram bx = 0 ↔
      ∀ i : Fin l, opf.gen bx i - opf.pDemand i =
        ∑ j : Fin l, opf.B i j * (opf.angle bx i - opf.angle bx j) := by
    rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [coupledEqResidual_dcOPF_apply, Pi.zero_apply, sub_eq_zero]
  have hineq_iff : (∀ r, coupledIneqResidual opf.toDistributedProgram bx r ≤ 0) ↔
      ∀ i j : Fin l, |opf.B i j * (opf.angle bx i - opf.angle bx j)| ≤ opf.fMax i j := by
    rw [← (lineConstraintEquiv l).forall_congr_right, Sum.forall, Prod.forall, Prod.forall]
    simp_rw [coupledIneqResidual_dcOPF_inl, coupledIneqResidual_dcOPF_inr, sub_nonpos, abs_le]
    exact ⟨fun ⟨h1, h2⟩ i j ↦ ⟨by linarith [h2 i j], h1 i j⟩,
      fun h ↦ ⟨fun i j ↦ (h i j).2, fun i j ↦ by linarith [(h i j).1]⟩⟩
  rw [heq_iff, hineq_iff, hsineq]
  simp only [htx_box, hseq, true_and, and_true, and_assoc]

/-- Exact feasibility equivalence between native DC-OPF feasibility and centralized feasibility of
`opf.primal pG theta`. -/
theorem isDCOPFFeasible_iff_isCentralizedFeasible {l : ℕ} (opf : DCOptimalPowerFlow l)
    (pG theta : Fin l → ℝ) :
    IsDCOPFFeasible opf pG theta ↔
      IsCentralizedFeasible opf.toDistributedProgram (opf.primal pG theta) 0 := by
  rw [isCentralizedFeasible_dcOPF_iff, DCOptimalPowerFlow.gen_primal,
    DCOptimalPowerFlow.angle_primal]

/-- Exact global-optimality equivalence between `IsCentralizedOpt opf.toDistributedProgram bx tx`
and `IsDCOPFOpt opf (opf.gen bx) (opf.angle bx)`. -/
theorem isCentralizedOpt_dcOPF_iff {l : ℕ} (opf : DCOptimalPowerFlow l)
    (bx : PrivateSpace opf.toDistributedProgram) (tx : SharedSpace opf.toDistributedProgram) :
    IsCentralizedOpt opf.toDistributedProgram bx tx ↔
      IsDCOPFOpt opf (opf.gen bx) (opf.angle bx) := by
  rw [isCentralizedOpt_def, isDCOPFOpt_def, isCentralizedFeasible_dcOPF_iff]
  refine and_congr_right fun _ ↦ ⟨fun h pG' theta' hf' ↦ ?_, fun h bx' tx' hf' ↦ ?_⟩
  · have hle := h (opf.primal pG' theta') 0
      ((isDCOPFFeasible_iff_isCentralizedFeasible opf pG' theta').mp hf')
    rwa [primalObj_dcOPF_eq_obj_gen, primalObj_dcOPF] at hle
  · rw [primalObj_dcOPF_eq_obj_gen, primalObj_dcOPF_eq_obj_gen]
    exact h (opf.gen bx') (opf.angle bx') ((isCentralizedFeasible_dcOPF_iff opf bx' tx').mp hf')

/-- Exact global-optimality equivalence between `IsDCOPFOpt opf pG theta` and centralized
optimality of `(opf.primal pG theta, 0)` in `opf.toDistributedProgram`. -/
theorem isDCOPFOpt_iff_isCentralizedOpt {l : ℕ} (opf : DCOptimalPowerFlow l)
    (pG theta : Fin l → ℝ) :
    IsDCOPFOpt opf pG theta ↔
      IsCentralizedOpt opf.toDistributedProgram (opf.primal pG theta) 0 := by
  rw [isCentralizedOpt_dcOPF_iff, DCOptimalPowerFlow.gen_primal, DCOptimalPowerFlow.angle_primal]

/-- Decentralized KKT saddle equivalence for DC-OPF (`l ≥ 1`): under `IsCommMatrix G W` and
`opf.HasSmoothConvexCost`, `(pG, theta)` solves the DC-OPF problem if and only if
`(opf.primal pG theta, 0)` extends to a distributed saddle point of `distLagrangian`. -/
theorem isDCOPFOpt_iff_exists_distSaddlePoint {l : ℕ} [NeZero l]
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {opf : DCOptimalPowerFlow l} (hCost : opf.HasSmoothConvexCost) (pG theta : Fin l → ℝ) :
    IsDCOPFOpt opf pG theta ↔
      ∃ bz by_ tby tbz,
        IsDistSaddlePoint opf.toDistributedProgram W (opf.primal pG theta) 0 bz by_ tby tbz := by
  rw [isDCOPFOpt_iff_isCentralizedOpt,
    isCentralizedOpt_iff_exists_distSaddlePoint hW (hasSmoothConvexObj_dcOPF hCost)]
  have hconst0 : constSharedCopies opf.toDistributedProgram 0 = 0 := Subsingleton.elim _ _
  rw [hconst0]

/-- Six-block operator-domain saddle equivalence for DC-OPF (`l ≥ 1`): under `IsCommMatrix G W` and
`opf.HasSmoothConvexCost`, `(pG, theta)` solves the DC-OPF problem if and only if
`mkPrimalState opf.toDistributedProgram (opf.primal pG theta) 0 bz` and some `v` form a saddle
point of `distSaddlePhi` on `algPrimalSet × algDualSet`. -/
theorem isDCOPFOpt_iff_exists_algSaddlePoint {l : ℕ} [NeZero l]
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {opf : DCOptimalPowerFlow l} (hCost : opf.HasSmoothConvexCost) (pG theta : Fin l → ℝ) :
    IsDCOPFOpt opf pG theta ↔
      ∃ (bz : DistDualSpace l opf.toDistributedProgram.m opf.toDistributedProgram.h)
        (v : DualState opf.toDistributedProgram),
        mkPrimalState opf.toDistributedProgram (opf.primal pG theta) 0 bz ∈
          algPrimalSet opf.toDistributedProgram ∧
        v ∈ algDualSet opf.toDistributedProgram ∧
        IsSaddlePointOn (algPrimalSet opf.toDistributedProgram)
          (algDualSet opf.toDistributedProgram) (distSaddlePhi opf.toDistributedProgram W)
          (mkPrimalState opf.toDistributedProgram (opf.primal pG theta) 0 bz) v := by
  rw [isDCOPFOpt_iff_exists_distSaddlePoint hW hCost]
  constructor
  · rintro ⟨bz, by_, tby, tbz, hsp⟩
    refine ⟨bz, mkDualState opf.toDistributedProgram by_ tby tbz, ?_⟩
    rw [isSaddlePointOn_algSet_iff_isDistSaddlePoint]
    simpa only [mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two, mkDualState_zero,
      mkDualState_one, mkDualState_two] using hsp
  · rintro ⟨bz, v, hmem_u, hmem_v, hsaddle⟩
    refine ⟨bz, v 0, v 1, v 2, ?_⟩
    have hsp := isSaddlePointOn_algSet_iff_isDistSaddlePoint.mp ⟨hmem_u, hmem_v, hsaddle⟩
    simpa only [mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two] using hsp

/-- Coordinate `0` (generator active-power component) of `localAdjoint opf.toDistributedProgram k z`
equals the `k`-th nodal balance multiplier `z (.inl k)`. -/
theorem localAdjoint_dcOPF_apply_zero {l : ℕ} (opf : DCOptimalPowerFlow l) (k : Fin l)
    (z : EuclideanSpace ℝ (Fin opf.toDistributedProgram.m ⊕ Fin opf.toDistributedProgram.h)) :
    localAdjoint opf.toDistributedProgram k z 0 = z (.inl k) := by
  rw [localAdjoint_def]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.transpose_apply]
  have hl (i : Fin l) : localConMatrix opf.toDistributedProgram k (.inl i) 0 * z (.inl i) =
      if k = i then z (.inl i) else 0 := by
    rw [localConMatrix_inl]
    change (if k = i then (1 : ℝ) else 0) * z (.inl i) = _
    split_ifs <;> ring
  have hr (j : Fin (l * l + l * l)) :
      localConMatrix opf.toDistributedProgram k (.inr j) 0 * z (.inr j) = 0 := by
    rw [localConMatrix_inr]
    exact zero_mul _
  rw [Finset.sum_congr rfl fun i _ ↦ hl i, Finset.sum_congr rfl fun j _ ↦ hr j,
    Finset.sum_const_zero, add_zero, Finset.sum_ite_eq Finset.univ k]
  simp

/-- The zero shared vector lies in the interior of `sharedBox opf.toDistributedProgram`. -/
theorem zero_mem_interior_sharedBox_dcOPF {l : ℕ} (opf : DCOptimalPowerFlow l) :
    (0 : SharedSpace opf.toDistributedProgram) ∈ interior (sharedBox opf.toDistributedProgram) := by
  have huniv : sharedBox opf.toDistributedProgram = Set.univ :=
    Set.eq_univ_of_forall fun _ i ↦ Fin.elim0 i
  rw [huniv, interior_univ]
  exact Set.mem_univ 0

/-- Strict positivity of `((localConMatrix opf.toDistributedProgram k)ᵀ).minPosSingularValue` for
every bus `k : Fin l` (since the generator output column at row `.inl k` has entry `1`). -/
theorem minPosSingularValue_localConMatrix_transpose_pos {l : ℕ} (opf : DCOptimalPowerFlow l)
    (k : Fin l) : 0 < ((localConMatrix opf.toDistributedProgram k)ᵀ).minPosSingularValue := by
  rw [Matrix.minPosSingularValue_pos_iff]
  intro h0
  have h1 := congr_fun₂ h0 0 (.inl k)
  rw [Matrix.transpose_apply, localConMatrix_inl, Matrix.zero_apply] at h1
  change (if k = k then (1 : ℝ) else 0) = 0 at h1
  simp at h1

/-- Strict positivity of `((coupledConMatrix opf.toDistributedProgram)ᵀ).minPosSingularValue` for
every nonempty bus network (`[NeZero l]`). -/
theorem minPosSingularValue_coupledConMatrix_transpose_pos {l : ℕ} [NeZero l]
    (opf : DCOptimalPowerFlow l) :
    0 < ((coupledConMatrix opf.toDistributedProgram)ᵀ).minPosSingularValue := by
  rw [Matrix.minPosSingularValue_pos_iff]
  intro h0
  have h1 := congr_fun₂ h0 ⟨0, 0⟩ (.inl 0)
  rw [Matrix.transpose_apply, coupledConMatrix_apply, localConMatrix_inl, Matrix.zero_apply] at h1
  change (if (0 : Fin l) = 0 then (1 : ℝ) else 0) = 0 at h1
  simp at h1

end DistributedReduction

/-! ### 3. Concrete Three-Bus Connected DC-OPF Interior Saddle Witness -/

section ThreeBusWitness

/-- Concrete non-degenerate three-bus triangle DC-OPF instance: unit line susceptances on all three
edges, strictly positive heterogeneous demands `![1, 2, 3]`, generator capacity box `[0, 4]`,
phase-angle box `[-2, 2]`, thermal line limits `3`, and quadratic generator costs `c_k(p) = p² / 2`.
-/
noncomputable def threeBusDCOPF : DCOptimalPowerFlow 3 where
  pMin := fun _ ↦ 0
  pMax := fun _ ↦ 4
  thetaMax := fun _ ↦ 2
  pDemand := ![1, 2, 3]
  B := Matrix.of fun i j ↦ if i = j then 0 else 1
  fMax := fun _ _ ↦ 3
  cost := fun _ p ↦ p ^ 2 / 2
  dCost := fun _ p ↦ p
  lipCost := fun _ ↦ 1

/-- Optimal active-power generation dispatch `p* = (2, 2, 2)` for `threeBusDCOPF`. -/
def threeBusPStar : Fin 3 → ℝ := ![2, 2, 2]

/-- Optimal bus voltage phase-angle profile `θ* = (1/3, 0, -1/3)` for `threeBusDCOPF`. -/
noncomputable def threeBusThetaStar : Fin 3 → ℝ := ![1 / 3, 0, -(1 / 3)]

/-- Optimal stacked private primal vector `bx* = ((2, 1/3), (2, 0), (2, -1/3))` for
`threeBusDCOPF.toDistributedProgram`. -/
noncomputable def threeBusBxStar : PrivateSpace threeBusDCOPF.toDistributedProgram :=
  threeBusDCOPF.primal threeBusPStar threeBusThetaStar

/-- Optimal centralized coupled KKT multiplier `y* = ((-2, -2, -2), 0)` for
`threeBusDCOPF.toDistributedProgram`. -/
def threeBusYStar :
    EuclideanSpace ℝ
      (Fin threeBusDCOPF.toDistributedProgram.m ⊕ Fin threeBusDCOPF.toDistributedProgram.h) :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ -2) (fun _ ↦ 0))

/-- Symmetry of the susceptance matrix `threeBusDCOPF.B`. -/
theorem isSymm_threeBusDCOPF_B : threeBusDCOPF.B.IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, threeBusDCOPF, eq_comm]

/-- Nonnegativity and strict off-diagonal positivity of `threeBusDCOPF.B`. -/
theorem susceptance_bounds_threeBusDCOPF :
    (∀ i j : Fin 3, 0 ≤ threeBusDCOPF.B i j) ∧
      (∀ i j : Fin 3, i ≠ j → 0 < threeBusDCOPF.B i j) := by
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [threeBusDCOPF, Matrix.of_apply]
    split_ifs <;> norm_num
  · simp [threeBusDCOPF, hij]

/-- Smoothness and convexity of the quadratic generator costs of `threeBusDCOPF`. -/
theorem threeBusDCOPF_hasSmoothConvexCost : threeBusDCOPF.HasSmoothConvexCost where
  nonneg_lip _ := zero_le_one
  convexOn_cost _ := by
    refine ⟨convex_Icc 0 4, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
    simp only [threeBusDCOPF, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    rw [hb']
    have hprod : 0 ≤ a * (1 - a) := by rw [← hb']; exact mul_nonneg ha hb
    nlinarith [sq_nonneg (p₁ - p₂), mul_nonneg hprod (sq_nonneg (p₁ - p₂))]
  hasDerivAt_cost _ p :=
    (((hasDerivAt_id p).pow 2).div_const (2 : ℝ)).congr_deriv
      (by norm_num [id, threeBusDCOPF])
  lipschitz_dCost _ _ _ _ _ := by simp [threeBusDCOPF]

/-- Native DC-OPF feasibility of `(threeBusPStar, threeBusThetaStar)` on `threeBusDCOPF`. -/
theorem isDCOPFFeasible_threeBusDCOPF :
    IsDCOPFFeasible threeBusDCOPF threeBusPStar threeBusThetaStar := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> norm_num [threeBusDCOPF, threeBusPStar]
  · fin_cases i <;> norm_num [threeBusDCOPF, threeBusThetaStar]
  · fin_cases i <;>
      simp [Fin.sum_univ_three, threeBusDCOPF, threeBusPStar, threeBusThetaStar] <;> norm_num
  · fin_cases i <;> fin_cases j <;> norm_num [threeBusDCOPF, threeBusThetaStar]

/-- Nonzero active power flow (`2/3` MW) on transmission line `(0, 2)` at `threeBusThetaStar`, and
refutation of the literal unsummed equation `p_i^G - p_i^D = B_{ij}(θ_i - θ_j)` (`main.tex:747`)
which at `j = i` forces `p_i^G = p_i^D`. -/
theorem threeBusDCOPF_refutes_unbound_nodal_balance :
    IsDCOPFFeasible threeBusDCOPF threeBusPStar threeBusThetaStar ∧
      threeBusDCOPF.B 0 2 * (threeBusThetaStar 0 - threeBusThetaStar 2) = 2 / 3 ∧
      ¬ (∀ i j : Fin 3, threeBusPStar i - threeBusDCOPF.pDemand i =
        threeBusDCOPF.B i j * (threeBusThetaStar i - threeBusThetaStar j)) := by
  refine ⟨isDCOPFFeasible_threeBusDCOPF, ?_, fun h ↦ ?_⟩
  · norm_num [threeBusDCOPF, threeBusThetaStar]
  · have h00 := h 0 0
    norm_num [threeBusDCOPF, threeBusPStar, threeBusThetaStar] at h00

/-- `(threeBusBxStar, 0, threeBusYStar, 0)` is a centralized saddle point of
`threeBusDCOPF.toDistributedProgram`. -/
theorem isCentralSaddlePoint_threeBusDCOPF :
    IsCentralSaddlePoint threeBusDCOPF.toDistributedProgram threeBusBxStar 0 threeBusYStar 0 := by
  let P := threeBusDCOPF.toDistributedProgram
  have hfeas : IsCentralizedFeasible P threeBusBxStar 0 :=
    (isDCOPFFeasible_iff_isCentralizedFeasible threeBusDCOPF
      threeBusPStar threeBusThetaStar).mp isDCOPFFeasible_threeBusDCOPF
  have hy_cone : threeBusYStar ∈ dualCone P.m P.h := fun _ ↦ le_rfl
  have hty_cone : (0 : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) ∈
      dualCone P.mShared P.hShared := zero_mem_dualCone _ _
  refine ⟨⟨hfeas.1, hfeas.2.1⟩, ⟨hy_cone, hty_cone⟩,
    fun ⟨bx', tx'⟩ _ ⟨y', ty'⟩ ⟨hy', hty'⟩ ↦ ?_⟩
  have hmax_side : centralLagrangian P (threeBusBxStar, 0) (y', ty') ≤ 6 := by
    rw [centralLagrangian_def]
    have hy_le : ⟪y', coupledResidual P threeBusBxStar⟫_ℝ ≤ 0 :=
      dualCone_inner_nonpos_of_feasible hy'
        (fun i ↦ by rw [coupledResidual_inl, hfeas.2.2.1]; rfl)
        (fun j ↦ by rw [coupledResidual_inr]; exact hfeas.2.2.2.1 j)
    have hty_le : ⟪ty', sharedResidual P 0⟫_ℝ ≤ 0 :=
      dualCone_inner_nonpos_of_feasible hty' (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j)
    have hobj6 : primalObj P threeBusBxStar 0 = 6 := by
      rw [threeBusBxStar, primalObj_dcOPF, DCOptimalPowerFlow.obj_def, Fin.sum_univ_three]
      norm_num [threeBusDCOPF, threeBusPStar]
    linarith
  have hmin_side : 6 ≤ centralLagrangian P (bx', tx') (threeBusYStar, 0) := by
    dsimp only [P]
    rw [centralLagrangian_def, inner_zero_left, add_zero, primalObj_dcOPF_eq_obj_gen,
      DCOptimalPowerFlow.obj_def, Fin.sum_univ_three, PiLp.inner_apply, Fintype.sum_sum_type]
    simp only [threeBusYStar, RCLike.inner_apply, conj_trivial, Sum.elim_inl,
      Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
    have hcr (i : Fin 3) :
        (coupledResidual threeBusDCOPF.toDistributedProgram bx').ofLp (.inl i) =
          coupledEqResidual threeBusDCOPF.toDistributedProgram bx' i :=
      coupledResidual_inl _ bx' i
    rw [Fin.sum_univ_three, hcr 0, hcr 1, hcr 2, coupledEqResidual_dcOPF_apply,
      coupledEqResidual_dcOPF_apply, coupledEqResidual_dcOPF_apply]
    have hsum_bal :=
      sum_susceptance_angle_diff_eq_zero isSymm_threeBusDCOPF_B (threeBusDCOPF.angle bx')
    rw [Fin.sum_univ_three] at hsum_bal
    have hd0 : threeBusDCOPF.pDemand 0 = 1 := by norm_num [threeBusDCOPF]
    have hd1 : threeBusDCOPF.pDemand 1 = 2 := by norm_num [threeBusDCOPF]
    have hd2 : threeBusDCOPF.pDemand 2 = 3 := by norm_num [threeBusDCOPF]
    have hc (k : Fin 3) : threeBusDCOPF.cost k (threeBusDCOPF.gen bx' k) =
        (threeBusDCOPF.gen bx' k) ^ 2 / 2 := rfl
    rw [hc 0, hc 1, hc 2, hd0, hd1, hd2]
    nlinarith [hsum_bal, sq_nonneg (threeBusDCOPF.gen bx' 0 - 2),
      sq_nonneg (threeBusDCOPF.gen bx' 1 - 2), sq_nonneg (threeBusDCOPF.gen bx' 2 - 2)]
  exact hmax_side.trans hmin_side

/-- Global DC-OPF optimality of `(threeBusPStar, threeBusThetaStar)` for `threeBusDCOPF`. -/
theorem isDCOPFOpt_threeBusDCOPF :
    IsDCOPFOpt threeBusDCOPF threeBusPStar threeBusThetaStar :=
  (isDCOPFOpt_iff_isCentralizedOpt threeBusDCOPF threeBusPStar threeBusThetaStar).mpr
    (centralSaddlePoint_to_isCentralizedOpt isCentralSaddlePoint_threeBusDCOPF)

/-- The zero private vector belongs to `privateBoxSet threeBusDCOPF.toDistributedProgram`
(so Algorithm 1 initialized at `0` lies in `algSaddleSet`). -/
theorem zero_mem_privateBoxSet_threeBusDCOPF :
    (0 : PrivateSpace threeBusDCOPF.toDistributedProgram) ∈
      privateBoxSet threeBusDCOPF.toDistributedProgram := by
  rw [mem_privateBoxSet_dcOPF_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (fin_cases i <;> norm_num [threeBusDCOPF])

/-- Strict interiority of `threeBusBxStar` in
`privateBoxSet threeBusDCOPF.toDistributedProgram`. -/
theorem threeBusBxStar_mem_interior_privateBoxSet :
    threeBusBxStar ∈ interior (privateBoxSet threeBusDCOPF.toDistributedProgram) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1, zero_lt_one, fun bx hbx ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hbx
  have hcoord (k : Fin 3) (c : Fin (threeBusDCOPF.toDistributedProgram.n k)) :
      |bx k c - threeBusBxStar k c| < 1 := by
    have hle1 : ‖(bx - threeBusBxStar) k c‖ ≤ ‖(bx - threeBusBxStar) k‖ :=
      PiLp.norm_apply_le ((bx - threeBusBxStar) k) c
    have hle2 : ‖(bx - threeBusBxStar) k‖ ≤ ‖bx - threeBusBxStar‖ :=
      PiLp.norm_apply_le (bx - threeBusBxStar) k
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using (hle1.trans hle2).trans_lt hbx
  rw [mem_privateBoxSet_dcOPF_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have hk := abs_lt.mp (hcoord k 0)
    fin_cases k <;> dsimp at hk <;>
      norm_num [threeBusDCOPF, threeBusBxStar, threeBusPStar] at hk ⊢ <;>
      exact ⟨by linarith, by linarith⟩
  · have hk := abs_lt.mp (hcoord k 1)
    fin_cases k <;> dsimp at hk <;>
      norm_num [threeBusDCOPF, threeBusBxStar, threeBusThetaStar] at hk ⊢ <;>
      exact ⟨by linarith, by linarith⟩

/-- Kernel-orthogonality `threeBusYStar ∈ (ker (coupledConMatrix P)ᵀ)ᗮ` for `threeBusDCOPF`. -/
theorem threeBusYStar_mem_orthogonal_ker_coupledConMatrix :
    threeBusYStar ∈
      (LinearMap.ker (coupledConMatrix threeBusDCOPF.toDistributedProgram)ᵀ.toEuclideanLin)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro z hz
  rw [LinearMap.mem_ker, coupledConMatrix_transpose_toEuclideanLin_eq,
    LinearIsometryEquiv.map_eq_zero_iff] at hz
  have hz_inl (k : Fin 3) : z (.inl k) = 0 := by
    have hk : localAdjoint threeBusDCOPF.toDistributedProgram k z = 0 :=
      congr_fun (congrArg WithLp.ofLp hz) k
    have hk0 := congr_fun (congrArg WithLp.ofLp hk) 0
    rwa [localAdjoint_dcOPF_apply_zero, PiLp.zero_apply] at hk0
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [threeBusYStar, RCLike.inner_apply, conj_trivial, Sum.elim_inl, Sum.elim_inr,
    hz_inl, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- Strict positivity of `stackedPrivateRadius` for `threeBusDCOPF.toDistributedProgram`. -/
theorem stackedPrivateRadius_threeBusDCOPF_pos :
    0 < stackedPrivateRadius threeBusDCOPF.toDistributedProgram := by
  have hmem : threeBusBxStar ∈ privateBoxSet threeBusDCOPF.toDistributedProgram :=
    interior_subset threeBusBxStar_mem_interior_privateBoxSet
  have hpos : 0 < ‖threeBusBxStar‖ := by
    rw [norm_pos_iff]
    intro h0
    have h00 := congr_fun (congrArg WithLp.ofLp (congr_fun (congrArg WithLp.ofLp h0) 0)) 0
    change threeBusBxStar 0 0 = 0 at h00
    norm_num [threeBusBxStar, threeBusPStar] at h00
  exact hpos.trans_le (norm_le_stackedPrivateRadius hmem)

/-- Strict positivity of `dualRadiusY` for `threeBusDCOPF.toDistributedProgram`. -/
theorem dualRadiusY_threeBusDCOPF_pos :
    0 < dualRadiusY threeBusDCOPF.toDistributedProgram threeBusDCOPF.gradX := by
  let P := threeBusDCOPF.toDistributedProgram
  have hmem : (threeBusBxStar, (0 : SharedSpace P)) ∈ centralPrimalSet P :=
    ⟨interior_subset threeBusBxStar_mem_interior_privateBoxSet, fun i ↦ Fin.elim0 i⟩
  have hgrad_le := norm_gradBx_le_maxGradNormBx
    (hasSmoothConvexObj_dcOPF threeBusDCOPF_hasSmoothConvexCost) hmem.1 hmem.2
  have hgrad_pos : 0 < ‖WithLp.toLp 2 (fun k ↦ threeBusDCOPF.gradX k (threeBusBxStar k) 0)‖ := by
    rw [norm_pos_iff]
    intro h0
    have h00 := congr_fun (congrArg WithLp.ofLp (congr_fun (congrArg WithLp.ofLp h0) 0)) 0
    change threeBusDCOPF.gradX 0 (threeBusBxStar 0) 0 0 = 0 at h00
    norm_num [threeBusDCOPF, threeBusBxStar, threeBusPStar] at h00
  have hmax_pos : 0 < maxGradNormBx P threeBusDCOPF.gradX := hgrad_pos.trans_le hgrad_le
  rw [dualRadiusY_def]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hmax_pos)
    (minPosSingularValue_coupledConMatrix_transpose_pos threeBusDCOPF)

/-- Comprehensive interior KKT witness theorem for the three-bus connected DC-OPF instance
`threeBusDCOPF`, discharging all smoothness, optimality, interiority, kernel-orthogonality, and
positive-radius hypotheses required by Section 6 and Section 7. -/
theorem threeBusDCOPF_interior_saddle_witness :
    threeBusDCOPF.B.IsSymm ∧
      threeBusDCOPF.HasSmoothConvexCost ∧
      IsDCOPFOpt threeBusDCOPF threeBusPStar threeBusThetaStar ∧
      IsCentralSaddlePoint threeBusDCOPF.toDistributedProgram threeBusBxStar 0 threeBusYStar 0 ∧
      threeBusBxStar ∈ interior (privateBoxSet threeBusDCOPF.toDistributedProgram) ∧
      threeBusYStar ∈
        (LinearMap.ker (coupledConMatrix threeBusDCOPF.toDistributedProgram)ᵀ.toEuclideanLin)ᗮ ∧
      0 < dualRadiusY threeBusDCOPF.toDistributedProgram threeBusDCOPF.gradX :=
  ⟨isSymm_threeBusDCOPF_B, threeBusDCOPF_hasSmoothConvexCost, isDCOPFOpt_threeBusDCOPF,
    isCentralSaddlePoint_threeBusDCOPF, threeBusBxStar_mem_interior_privateBoxSet,
    threeBusYStar_mem_orthogonal_ker_coupledConMatrix, dualRadiusY_threeBusDCOPF_pos⟩

/-- For any connected communication graph `G` on `Fin 3` and admissible communication matrix `W`
(such as `G.lapMatrix ℝ`), `threeBusDCOPF` admits a six-block distributed saddle point on
`algPrimalSet × algDualSet` whose dual blocks simultaneously lie in the Lemma 1 ball domain
`ballDistDualSet`. -/
theorem exists_algSaddlePoint_threeBusDCOPF {G : SimpleGraph (Fin 3)}
    {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : IsCommMatrix G W) :
    ∃ (bz : DistDualSpace 3 threeBusDCOPF.toDistributedProgram.m
          threeBusDCOPF.toDistributedProgram.h)
      (tbz : SharedCopies threeBusDCOPF.toDistributedProgram),
      let P := threeBusDCOPF.toDistributedProgram
      let u := mkPrimalState P threeBusBxStar 0 bz
      let v := mkDualState P (constDistDual 3 threeBusYStar) 0 tbz
      u ∈ algPrimalSet P ∧ v ∈ algDualSet P ∧
        IsSaddlePointOn (algPrimalSet P) (algDualSet P) (distSaddlePhi P W) u v ∧
        (v 0, v 1, v 2) ∈
          ballDistDualSet P (dualRadiusY P threeBusDCOPF.gradX)
            (dualRadiusTildeY P threeBusDCOPF.gradTx) ∧
        IsSaddlePointOn (distPrimalSet P)
          (ballDistDualSet P (dualRadiusY P threeBusDCOPF.gradX)
            (dualRadiusTildeY P threeBusDCOPF.gradTx))
          (distLagrangian P W) (threeBusBxStar, 0, bz) (v 0, v 1, v 2) := by
  let P := threeBusDCOPF.toDistributedProgram
  obtain ⟨bz, tbz, hsp_d, hball_mem, hball_sp⟩ :=
    exists_ball_distSaddlePoint_of_interior_centralSaddlePoint hW
      (hasSmoothConvexObj_dcOPF threeBusDCOPF_hasSmoothConvexCost)
      isCentralSaddlePoint_threeBusDCOPF threeBusBxStar_mem_interior_privateBoxSet
      (zero_mem_interior_sharedBox_dcOPF threeBusDCOPF)
      threeBusYStar_mem_orthogonal_ker_coupledConMatrix (Submodule.zero_mem _)
  have hconst0 : constSharedCopies P 0 = 0 := Subsingleton.elim _ _
  have htby0 : constDistDual 3 (0 : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) = 0 :=
    Subsingleton.elim _ _
  simp only [smul_zero] at hsp_d hball_mem hball_sp
  rw [hconst0] at hsp_d hball_sp
  rw [htby0] at hsp_d hball_mem hball_sp
  have halg_all : mkPrimalState P threeBusBxStar 0 bz ∈ algPrimalSet P ∧
      mkDualState P (constDistDual 3 threeBusYStar) 0 tbz ∈ algDualSet P ∧
      IsSaddlePointOn (algPrimalSet P) (algDualSet P) (distSaddlePhi P W)
        (mkPrimalState P threeBusBxStar 0 bz)
        (mkDualState P (constDistDual 3 threeBusYStar) 0 tbz) := by
    rw [isSaddlePointOn_algSet_iff_isDistSaddlePoint]
    simpa only [mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two, mkDualState_zero,
      mkDualState_one, mkDualState_two] using hsp_d
  refine ⟨bz, tbz, halg_all.1, halg_all.2.1, halg_all.2.2, ?_, ?_⟩
  · simpa only [mkDualState_zero, mkDualState_one, mkDualState_two] using hball_mem
  · simpa only [mkDualState_zero, mkDualState_one, mkDualState_two] using hball_sp

end ThreeBusWitness

end Papers.arxiv_2203_16686
