module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Subdomain solution
   decomposition method for nonstationary problems", arXiv:2206.12143 (v1),
   https://arxiv.org/abs/2206.12143, DOI: https://doi.org/10.1016/j.jcp.2022.111679. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12143.GridOperator
public import PaperLib.NumericalAnalysis.TimeIntegration.SolutionSplitting.FrameSplitting

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Subdomain Grid Spaces, Multiplicity-Weighted Restriction Frames, and Interface Bounds

This module formalizes Section 3 and the subdomain interface stencil estimates of Section 4 of
`arXiv:2206.12143v1`, proved strictly under standard Lean axioms:

- **Grid covers, node multiplicity, and subdomain Hilbert spaces `SubdomainH`**: finite subdomain
  covers `IsGridCover` and disjoint partitions `IsNonOverlappingCover` of `Fin N₁ × Fin N₂`,
  nodal multiplicity `nodeMultiplicity` ($m(x) = \sum_{\alpha} \chi_\alpha(x)$), the subdomain
  Hilbert spaces `SubdomainH` realized via `SimpleGraph.WeightedL2`, finite-dimensionality, and
  multiplicity-weighted restriction operators `subdomainRestrict` ($R_\alpha : H \to H_\alpha$)
  with explicit adjoint formula `subdomainRestrict_adjoint_apply` ($R_\alpha^* : H_\alpha \to H$)
  and exact tight-frame resolution of the identity `isTightFrame_subdomainRestrict`
  ($\sum_\alpha R_\alpha^* R_\alpha = I$).
- **Vector Cauchy problem, energy estimates, and positivity analysis**: the direct-sum Hilbert
  space `DecomposedGridH`, componentwise and vector semidiscrete evolution equivalence
  `isVectorSemidiscreteSolution_iff_componentwise`, continuous energy differential identity
  `vector_semidiscrete_energy_deriv`, continuous a priori energy estimate
  `vector_semidiscrete_energy_bound`, and pullback of the scalar estimate via
  `liftedBlockOp_hasDerivAt_adjoint`. For non-overlapping covers, `frameSynthesis` is an isometry
  (`injective_frameSynthesis_of_nonOverlapping`), yielding strict positivity and coercivity of
  `liftedBlockOp R A`; for overlapping covers,
  `exists_overlappingCover_ker_liftedBlockOp_nontrivial` proves that `liftedBlockOp R A` has a
  nontrivial kernel (hence is only positive semidefinite), while `figTwoOverlappingCover` realizes
  the four-subdomain overlapping decomposition achieving all multiplicities $m(x) \in \{1, 2, 4\}$.
- **Five-point stencil locality and non-overlapping interface bounds**: grid adjacency
  `IsGridNeighbor`, near-border halo `nearBorderNodes` ($\gamma_\alpha$), inner interface layer
  `interfaceInnerNodes`, full interface zone `interfaceZone`, five-point stencil locality
  `gridEllipticOp_eq_of_eq_on_halo`, exact commutator cancellation `[A, P_\alpha]` outside
  `interfaceZone`, universal interface norm estimates `norm_gridEllipticOp_proj_le` and
  `norm_diagBlockOp_subdomain_le`, asymptotic $O(h^{-3/2})$ and iterated $O(h^{-7/2})$ scaling on
  square meshes, and a concrete checkerboard witness `exists_checkerboard_norm_A_proj_lower_bound`
  showing why the interior term $\|A w\|$ cannot be omitted for rough grid functions.

## Formalization Notes

Four minor issues in `arXiv:2206.12143v1` are documented and clarified with formal proofs:
1. Line 367 writes $\bm v(t) = \bm v^0$ for the initial condition $\bm v(0) = \bm v^0$, and line
   378 writes $\sum_{1=1}^p$ for $\sum_{\alpha=1}^p$.
2. Equation `(3.9)` asserts strict positivity $\bm A = \bm A^* > 0$ for general tight frames;
   `coercive_liftedBlockOp_of_nonOverlapping` proves strict positivity and coercivity in the
   non-overlapping case, while `exists_overlappingCover_ker_liftedBlockOp_nontrivial` constructs an
   explicit overlapping two-subdomain cover on a $2 \times 2$ grid with $k = c = 1$ where
   $\bm A$ has a nonzero kernel element (only $\bm A = \bm A^* \ge 0$ holds in general).
3. Lines 667, 671, 675, 758, 762, 944, 948, and 952 write $A R_\alpha R_\alpha^*$ instead of
   $A R_\alpha^* R_\alpha$; the operator mapping $H \to H$ is $P_\alpha = R_\alpha^* R_\alpha$.
4. The non-overlapping estimate `∑_α ‖A P_α w‖ ≤ p M max |w|` with $M = O(h^{-3/2})$ (lines 675–678
   and 952–954) omits the interior smoothness contribution `‖A w‖`; `norm_gridEllipticOp_proj_le`
   proves the universal bound with `‖A w‖` plus the $O(h^{-3/2}) \|w\|_\infty$ interface jump, and
   `exists_checkerboard_norm_A_proj_lower_bound` demonstrates $O(h^{-2}) \|w\|_\infty$ growth for a
   checkerboard mode.
-/

public section

namespace Papers.arxiv_2206_12143

open scoped InnerProductSpace Papers.arxiv_2206_12143
open PaperLib.NumericalAnalysis.SolutionSplitting

/-! ### 1. Grid Covers, Node Multiplicity, and Subdomain Hilbert Spaces -/

section GridCovers

variable {N₁ N₂ p : ℕ}

/-- A finite family `ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)` covers the computational grid if
every grid node belongs to at least one subdomain $\omega_\alpha$. -/
def IsGridCover (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)) : Prop :=
  ∀ x : Fin N₁ × Fin N₂, ∃ α : Fin p, x ∈ ω_sub α

theorem isGridCover_def (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)) :
    IsGridCover ω_sub = ∀ x : Fin N₁ × Fin N₂, ∃ α : Fin p, x ∈ ω_sub α := by rfl

@[simp, grind =]
theorem isGridCover_iff (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)) :
    IsGridCover ω_sub ↔ ∀ x : Fin N₁ × Fin N₂, ∃ α : Fin p, x ∈ ω_sub α := by rfl

/-- Covering characterization in terms of the finite union $\bigcup_{\alpha} \omega_\alpha =
\omega$. -/
theorem isGridCover_iff_biUnion_eq_univ (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)) :
    IsGridCover ω_sub ↔ Finset.univ.biUnion ω_sub = Finset.univ := by
  rw [isGridCover_iff, Finset.ext_iff]
  refine forall_congr' fun x ↦ ?_
  simp

/-- A non-overlapping grid cover partitions `Fin N₁ × Fin N₂` into pairwise disjoint subdomains. -/
def IsNonOverlappingCover (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)) : Prop :=
  IsGridCover ω_sub ∧ Pairwise fun α β ↦ Disjoint (ω_sub α) (ω_sub β)

theorem isNonOverlappingCover_def (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)) :
    IsNonOverlappingCover ω_sub =
      (IsGridCover ω_sub ∧ Pairwise fun α β ↦ Disjoint (ω_sub α) (ω_sub β)) := by rfl

@[simp, grind =]
theorem isNonOverlappingCover_iff (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)) :
    IsNonOverlappingCover ω_sub ↔
      IsGridCover ω_sub ∧ Pairwise fun α β ↦ Disjoint (ω_sub α) (ω_sub β) := by rfl

/-- For a non-overlapping cover, every grid node belongs to a unique subdomain index. -/
theorem IsNonOverlappingCover.existsUnique {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsNonOverlappingCover ω_sub) (x : Fin N₁ × Fin N₂) :
    ∃! α : Fin p, x ∈ ω_sub α := by
  obtain ⟨α, hα⟩ := hcov.1 x
  refine ⟨α, hα, fun β hβ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hcov.2 hne) hβ hα

/-- Subdomain node multiplicity $m(x) = \sum_{\alpha} \chi_\alpha(x)$ counting how many subdomains
contain grid node `x`. -/
def nodeMultiplicity (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)) (x : Fin N₁ × Fin N₂) : ℕ :=
  ∑ α : Fin p, if x ∈ ω_sub α then 1 else 0

theorem nodeMultiplicity_def (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)) (x : Fin N₁ × Fin N₂) :
    nodeMultiplicity ω_sub x = ∑ α : Fin p, if x ∈ ω_sub α then 1 else 0 := by rfl

theorem nodeMultiplicity_eq_card_filter (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (x : Fin N₁ × Fin N₂) :
    nodeMultiplicity ω_sub x = (Finset.univ.filter fun α : Fin p ↦ x ∈ ω_sub α).card := by
  rw [nodeMultiplicity_def, Finset.card_filter]

/-- Every node in a grid cover has multiplicity at least $1$. -/
theorem one_le_nodeMultiplicity {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsGridCover ω_sub) (x : Fin N₁ × Fin N₂) :
    1 ≤ nodeMultiplicity ω_sub x := by
  obtain ⟨α, hα⟩ := hcov x
  rw [nodeMultiplicity_def]
  have hsingle : (if x ∈ ω_sub α then (1 : ℕ) else 0) ≤
      ∑ β : Fin p, if x ∈ ω_sub β then 1 else 0 :=
    Finset.single_le_sum (f := fun β : Fin p ↦ if x ∈ ω_sub β then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)
  simpa [hα] using hsingle

/-- Real-valued positivity $0 < m(x)$ for every node in a grid cover. -/
theorem nodeMultiplicity_pos {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsGridCover ω_sub) (x : Fin N₁ × Fin N₂) :
    0 < (nodeMultiplicity ω_sub x : ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_nodeMultiplicity hcov x))

/-- Every node in a non-overlapping cover has multiplicity $m(x) = 1$. -/
theorem nodeMultiplicity_eq_one {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsNonOverlappingCover ω_sub) (x : Fin N₁ × Fin N₂) :
    nodeMultiplicity ω_sub x = 1 := by
  obtain ⟨α, hα, huniq⟩ := hcov.existsUnique x
  rw [nodeMultiplicity_def, Fintype.sum_eq_single α]
  · simp [hα]
  · intro β hne
    have hnot : x ∉ ω_sub β := fun hβ ↦ hne (huniq β hβ)
    simp [hnot]

private lemma inv_sqrt_natCast_eq_rpow_neg_half (m : ℕ) :
    (Real.sqrt (m : ℝ))⁻¹ = (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg (Nat.cast_nonneg m), Real.sqrt_eq_rpow]

end GridCovers

section SubdomainSpace

variable {N₁ N₂ p : ℕ} {h₁ h₂ : ℝ}

/-- Constant nodal weight $\sqrt{h_1 h_2}$ on the subdomain node subtype `{x // x ∈ ω_sub α}`. -/
noncomputable def subdomainWeight (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (h₁ h₂ : ℝ) (α : Fin p) (_ : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α}) : ℝ :=
  Real.sqrt (h₁ * h₂)

theorem subdomainWeight_def (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (h₁ h₂ : ℝ) (α : Fin p) :
    subdomainWeight ω_sub h₁ h₂ α = fun _ ↦ Real.sqrt (h₁ * h₂) := by rfl

@[simp, grind =]
theorem subdomainWeight_apply (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (h₁ h₂ : ℝ) (α : Fin p) (x : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α}) :
    subdomainWeight ω_sub h₁ h₂ α x = Real.sqrt (h₁ * h₂) := by rfl

theorem subdomainWeight_pos (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p) (x : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α}) :
    0 < subdomainWeight ω_sub h₁ h₂ α x :=
  Real.sqrt_pos.mpr (mul_pos hh₁ hh₂)

/-- Subdomain Hilbert space $H_\alpha$ of real grid functions supported on $\omega_\alpha$ with
cell-area inner product $(y_\alpha, v_\alpha)_\alpha = \sum_{x \in \omega_\alpha} y_\alpha(x)
v_\alpha(x) h_1 h_2$, realized via `SimpleGraph.WeightedL2`. -/
abbrev SubdomainH (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (h₁ h₂ : ℝ) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p) : Type :=
  SimpleGraph.WeightedL2 (subdomainWeight ω_sub h₁ h₂ α)
    (subdomainWeight_pos ω_sub hh₁ hh₂ α)

/-- Direct-sum Hilbert space $\bm H = H_1 \oplus \cdots \oplus H_p$ modeled canonically as
`PiLp 2 (SubdomainH ω_sub h₁ h₂ hh₁ hh₂)`. -/
abbrev DecomposedGridH (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (h₁ h₂ : ℝ) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) : Type :=
  PiLp 2 (SubdomainH ω_sub h₁ h₂ hh₁ hh₂)

theorem subdomainH_ext {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    {hh₁ : 0 < h₁} {hh₂ : 0 < h₂} {α : Fin p}
    {u v : SubdomainH ω_sub h₁ h₂ hh₁ hh₂ α}
    (h : ∀ x : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α}, u x = v x) : u = v :=
  SimpleGraph.weightedL2_ext h

/-- Lift any raw subdomain grid function `f : {x // x ∈ ω_sub α} → ℝ` into `SubdomainH`. -/
noncomputable def subdomainFunOf (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p)
    (f : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α} → ℝ) :
    SubdomainH ω_sub h₁ h₂ hh₁ hh₂ α :=
  SimpleGraph.weightedL2OfFun (subdomainWeight ω_sub h₁ h₂ α)
    (subdomainWeight_pos ω_sub hh₁ hh₂ α) f Summable.of_finite

theorem subdomainFunOf_def (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p)
    (f : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α} → ℝ) :
    subdomainFunOf ω_sub hh₁ hh₂ α f =
      SimpleGraph.weightedL2OfFun (subdomainWeight ω_sub h₁ h₂ α)
        (subdomainWeight_pos ω_sub hh₁ hh₂ α) f Summable.of_finite := by rfl

@[simp, grind =]
theorem subdomainFunOf_apply (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p)
    (f : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α} → ℝ)
    (x : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α}) :
    subdomainFunOf ω_sub hh₁ hh₂ α f x = f x :=
  SimpleGraph.weightedL2OfFun_apply _ _ f _ x

@[simp, grind =]
theorem subdomainFunOf_add (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p)
    (f g : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α} → ℝ) :
    subdomainFunOf ω_sub hh₁ hh₂ α (f + g) =
      subdomainFunOf ω_sub hh₁ hh₂ α f + subdomainFunOf ω_sub hh₁ hh₂ α g :=
  subdomainH_ext fun x ↦ by simp

@[simp, grind =]
theorem subdomainFunOf_smul (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p)
    (r : ℝ) (f : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α} → ℝ) :
    subdomainFunOf ω_sub hh₁ hh₂ α (r • f) = r • subdomainFunOf ω_sub hh₁ hh₂ α f :=
  subdomainH_ext fun x ↦ by simp

@[simp, grind =]
theorem subdomainFunOf_eq_self (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p)
    (v : SubdomainH ω_sub h₁ h₂ hh₁ hh₂ α) :
    subdomainFunOf ω_sub hh₁ hh₂ α (v : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α} → ℝ) = v :=
  subdomainH_ext fun x ↦ by simp

/-- Linear equivalence between `{x // x ∈ ω_sub α} → ℝ` and `SubdomainH`. -/
noncomputable def subdomainFunLinearEquiv (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p) :
    ({x : Fin N₁ × Fin N₂ // x ∈ ω_sub α} → ℝ) ≃ₗ[ℝ] SubdomainH ω_sub h₁ h₂ hh₁ hh₂ α where
  toFun := subdomainFunOf ω_sub hh₁ hh₂ α
  invFun v := v
  left_inv f := by ext x; simp
  right_inv v := subdomainFunOf_eq_self ω_sub hh₁ hh₂ α v
  map_add' := subdomainFunOf_add ω_sub hh₁ hh₂ α
  map_smul' := subdomainFunOf_smul ω_sub hh₁ hh₂ α

/-- Every subdomain grid space `SubdomainH` is finite-dimensional over `ℝ`. -/
scoped instance instFiniteDimensionalSubdomainH (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p) :
    FiniteDimensional ℝ (SubdomainH ω_sub h₁ h₂ hh₁ hh₂ α) :=
  LinearEquiv.finiteDimensional (subdomainFunLinearEquiv ω_sub hh₁ hh₂ α)

/-- Finite-sum formula for the weighted inner product on `SubdomainH`. -/
theorem subdomainH_inner_eq_sum {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    {hh₁ : 0 < h₁} {hh₂ : 0 < h₂} {α : Fin p}
    (u v : SubdomainH ω_sub h₁ h₂ hh₁ hh₂ α) :
    ⟪u, v⟫_ℝ = ∑ x : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α}, u x * v x * (h₁ * h₂) := by
  rw [SimpleGraph.weightedL2_inner_eq_tsum, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [subdomainWeight_apply, Real.sq_sqrt (mul_pos hh₁ hh₂).le]
  ring

/-- Finite-sum formula for the squared norm on `SubdomainH`. -/
theorem subdomainH_norm_sq_eq_sum {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    {hh₁ : 0 < h₁} {hh₂ : 0 < h₂} {α : Fin p}
    (v : SubdomainH ω_sub h₁ h₂ hh₁ hh₂ α) :
    ‖v‖ ^ 2 = ∑ x : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α}, v x ^ 2 * (h₁ * h₂) := by
  rw [← real_inner_self_eq_norm_sq, subdomainH_inner_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 2. Multiplicity-Weighted Restriction, Adjoint Prolongation, and Tight Frame Identity -/

/-- Algebraic linear map underlying the multiplicity-weighted restriction operator $R_\alpha$. -/
noncomputable def subdomainRestrictLinear (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p) :
    GridH N₁ N₂ h₁ h₂ hh₁ hh₂ →ₗ[ℝ] SubdomainH ω_sub h₁ h₂ hh₁ hh₂ α where
  toFun v := subdomainFunOf ω_sub hh₁ hh₂ α fun x ↦
    (Real.sqrt (nodeMultiplicity ω_sub x.1 : ℝ))⁻¹ * v x.1
  map_add' u v := subdomainH_ext fun x ↦ by
    rw [SimpleGraph.weightedL2_apply_add, subdomainFunOf_apply, subdomainFunOf_apply,
      subdomainFunOf_apply, SimpleGraph.weightedL2_apply_add]
    ring
  map_smul' r v := subdomainH_ext fun x ↦ by
    rw [RingHom.id_apply, SimpleGraph.weightedL2_apply_smul, subdomainFunOf_apply,
      subdomainFunOf_apply, SimpleGraph.weightedL2_apply_smul]
    ring

@[simp, grind =]
theorem subdomainRestrictLinear_apply (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (x : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α}) :
    subdomainRestrictLinear ω_sub hh₁ hh₂ α v x =
      (Real.sqrt (nodeMultiplicity ω_sub x.1 : ℝ))⁻¹ * v x.1 :=
  subdomainFunOf_apply ω_sub hh₁ hh₂ α _ x

/-- Multiplicity-weighted restriction operator $R_\alpha : H \to H_\alpha$ acting by
$(R_\alpha v)(x) = m(x)^{-1/2} v(x)$ for $x \in \omega_\alpha$. -/
noncomputable def subdomainRestrict (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p) :
    GridH N₁ N₂ h₁ h₂ hh₁ hh₂ →L[ℝ] SubdomainH ω_sub h₁ h₂ hh₁ hh₂ α :=
  (subdomainRestrictLinear ω_sub hh₁ hh₂ α).toContinuousLinearMap

theorem subdomainRestrict_def (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p) :
    subdomainRestrict ω_sub hh₁ hh₂ α =
      (subdomainRestrictLinear ω_sub hh₁ hh₂ α).toContinuousLinearMap := by rfl

@[simp, grind =]
theorem subdomainRestrict_apply (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (x : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α}) :
    subdomainRestrict ω_sub hh₁ hh₂ α v x =
      (Real.sqrt (nodeMultiplicity ω_sub x.1 : ℝ))⁻¹ * v x.1 := by
  rw [subdomainRestrict_def, LinearMap.coe_toContinuousLinearMap', subdomainRestrictLinear_apply]

/-- Power-form evaluation $(R_\alpha v)(x) = m(x)^{-1/2} v(x)$ using real powers. -/
theorem subdomainRestrict_apply_rpow (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (x : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α}) :
    subdomainRestrict ω_sub hh₁ hh₂ α v x =
      (nodeMultiplicity ω_sub x.1 : ℝ) ^ (-(1 / 2 : ℝ)) * v x.1 := by
  rw [subdomainRestrict_apply, inv_sqrt_natCast_eq_rpow_neg_half]

/-- Pointwise formula for the Hilbert-space adjoint prolongation operator
$R_\alpha^* : H_\alpha \to H$:
$(R_\alpha^* v_\alpha)(x) = m(x)^{-1/2} v_\alpha(x)$ for $x \in \omega_\alpha$ and $0$ otherwise. -/
@[simp, grind =]
theorem subdomainRestrict_adjoint_apply (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p)
    (vα : SubdomainH ω_sub h₁ h₂ hh₁ hh₂ α) (x : Fin N₁ × Fin N₂) :
    ((subdomainRestrict ω_sub hh₁ hh₂ α).adjoint vα) x =
      if hx : x ∈ ω_sub α then
        (Real.sqrt (nodeMultiplicity ω_sub x : ℝ))⁻¹ * vα ⟨x, hx⟩
      else 0 := by
  let extVec : GridH N₁ N₂ h₁ h₂ hh₁ hh₂ := gridFunOf hh₁ hh₂ fun y ↦
    if hy : y ∈ ω_sub α then
      (Real.sqrt (nodeMultiplicity ω_sub y : ℝ))⁻¹ * vα ⟨y, hy⟩
    else 0
  suffices hEq : (subdomainRestrict ω_sub hh₁ hh₂ α).adjoint vα = extVec by
    rw [hEq]; exact gridFunOf_apply hh₁ hh₂ _ x
  refine ext_inner_left ℝ fun u : GridH N₁ N₂ h₁ h₂ hh₁ hh₂ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, subdomainH_inner_eq_sum, gridH_inner_eq_sum]
  have hsum :
      ∑ y : Fin N₁ × Fin N₂, u y * extVec y * (h₁ * h₂) =
        ∑ y ∈ (ω_sub α).attach,
          u y.1 * ((Real.sqrt (nodeMultiplicity ω_sub y.1 : ℝ))⁻¹ * vα y) * (h₁ * h₂) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ y ∈ ω_sub α)]
    have hzero :
        ∑ y ∈ Finset.univ.filter (fun y ↦ y ∉ ω_sub α), u y * extVec y * (h₁ * h₂) = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hnot : y ∉ ω_sub α := (Finset.mem_filter.mp hy).2
      simp [extVec, hnot]
    rw [hzero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.sum_attach (ω_sub α)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [extVec, y.2]
  rw [hsum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [subdomainRestrict_apply]
  ring

/-- Power-form evaluation of the adjoint prolongation operator $R_\alpha^*$. -/
theorem subdomainRestrict_adjoint_apply_rpow (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p)
    (vα : SubdomainH ω_sub h₁ h₂ hh₁ hh₂ α) (x : Fin N₁ × Fin N₂) :
    ((subdomainRestrict ω_sub hh₁ hh₂ α).adjoint vα) x =
      (nodeMultiplicity ω_sub x : ℝ) ^ (-(1 / 2 : ℝ)) *
        if hx : x ∈ ω_sub α then vα ⟨x, hx⟩ else 0 := by
  rw [subdomainRestrict_adjoint_apply, inv_sqrt_natCast_eq_rpow_neg_half]
  split_ifs <;> ring

/-- For a non-overlapping cover, `subdomainRestrict` is unweighted pointwise restriction. -/
theorem subdomainRestrict_apply_of_nonOverlapping {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsNonOverlappingCover ω_sub) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (x : {x : Fin N₁ × Fin N₂ // x ∈ ω_sub α}) :
    subdomainRestrict ω_sub hh₁ hh₂ α v x = v x.1 := by
  rw [subdomainRestrict_apply, nodeMultiplicity_eq_one hcov x.1]
  simp

/-- For a non-overlapping cover, `(subdomainRestrict ...).adjoint` is unweighted extension by
zero outside $\omega_\alpha$. -/
theorem subdomainRestrict_adjoint_apply_of_nonOverlapping
    {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsNonOverlappingCover ω_sub) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p)
    (vα : SubdomainH ω_sub h₁ h₂ hh₁ hh₂ α) (x : Fin N₁ × Fin N₂) :
    ((subdomainRestrict ω_sub hh₁ hh₂ α).adjoint vα) x =
      if hx : x ∈ ω_sub α then vα ⟨x, hx⟩ else 0 := by
  rw [subdomainRestrict_adjoint_apply, nodeMultiplicity_eq_one hcov x]
  split_ifs <;> simp

/-- Pointwise formula for the subdomain projection operator $P_\alpha = R_\alpha^* R_\alpha$ on
`GridH`. -/
theorem subdomainProj_apply (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (x : Fin N₁ × Fin N₂) :
    ((subdomainRestrict ω_sub hh₁ hh₂ α).adjoint (subdomainRestrict ω_sub hh₁ hh₂ α v)) x =
      if x ∈ ω_sub α then ((nodeMultiplicity ω_sub x : ℝ)⁻¹) * v x else 0 := by
  rw [subdomainRestrict_adjoint_apply]
  split_ifs with hx
  · rw [subdomainRestrict_apply, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  · rfl

/-- For a non-overlapping cover, $R_\alpha^* R_\alpha$ is the indicator projection onto
$\omega_\alpha$. -/
theorem subdomainProj_apply_of_nonOverlapping {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsNonOverlappingCover ω_sub) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (α : Fin p)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (x : Fin N₁ × Fin N₂) :
    ((subdomainRestrict ω_sub hh₁ hh₂ α).adjoint (subdomainRestrict ω_sub hh₁ hh₂ α v)) x =
      if x ∈ ω_sub α then v x else 0 := by
  rw [subdomainProj_apply, nodeMultiplicity_eq_one hcov x]
  split_ifs <;> simp

/-- **Key tight-frame identity**: for any grid cover `IsGridCover ω_sub`, the multiplicity-weighted
restriction family `subdomainRestrict ω_sub hh₁ hh₂` satisfies $\sum_{\alpha} R_\alpha^* R_\alpha
= I$. -/
theorem isTightFrame_subdomainRestrict {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsGridCover ω_sub) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    IsTightFrame (subdomainRestrict ω_sub hh₁ hh₂) := by
  rw [isTightFrame_iff]
  ext v x
  let R := subdomainRestrict ω_sub hh₁ hh₂
  have hsum_apply : ((∑ α : Fin p, (R α).adjoint.comp (R α)) v) x =
      ∑ α : Fin p, ((R α).adjoint (R α v)) x := by
    rw [sum_apply]
    have hfin : ∀ (s : Finset (Fin p)) (f : Fin p → GridH N₁ N₂ h₁ h₂ hh₁ hh₂),
        (∑ α ∈ s, f α) x = ∑ α ∈ s, f α x := fun s f ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons, SimpleGraph.weightedL2_apply_add, ih]
    exact hfin Finset.univ _
  rw [hsum_apply, one_apply_eq_self]
  have hm_pos : (0 : ℝ) < (nodeMultiplicity ω_sub x : ℝ) := nodeMultiplicity_pos hcov x
  calc ∑ α : Fin p, ((R α).adjoint (R α v)) x
      = ∑ α : Fin p, if x ∈ ω_sub α then ((nodeMultiplicity ω_sub x : ℝ)⁻¹) * v x else 0 :=
          Finset.sum_congr rfl fun α _ ↦ subdomainProj_apply ω_sub hh₁ hh₂ α v x
    _ = (∑ α : Fin p, if x ∈ ω_sub α then (1 : ℝ) else 0) *
          (((nodeMultiplicity ω_sub x : ℝ)⁻¹) * v x) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ ↦ by split_ifs <;> ring
    _ = (nodeMultiplicity ω_sub x : ℝ) * (((nodeMultiplicity ω_sub x : ℝ)⁻¹) * v x) := by
          rw [nodeMultiplicity_def, Nat.cast_sum]
          congr 1; exact Finset.sum_congr rfl fun α _ ↦ by split_ifs <;> simp
    _ = v x := by field_simp [hm_pos.ne']

/-- Additive solution representation $v = \sum_{\alpha} R_\alpha^* (R_\alpha v)$ and exact synthesis
inversion $S S^* v = v$ for any grid cover. -/
theorem subdomain_solution_representation {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsGridCover ω_sub) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    v = ∑ α : Fin p,
        (subdomainRestrict ω_sub hh₁ hh₂ α).adjoint (subdomainRestrict ω_sub hh₁ hh₂ α v) ∧
      frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)
        ((frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)).adjoint v) = v := by
  have htf := isTightFrame_subdomainRestrict hcov hh₁ hh₂
  have hcomp :
      frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)
        ((frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)).adjoint v) = v := by
    simpa [ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (frameSynthesis_comp_adjoint htf) v
  refine ⟨?_, hcomp⟩
  simpa [frameSynthesis_apply, frameSynthesis_adjoint_apply] using hcomp.symm

/-- Isometric preservation of squared norms $\|(S^* \varphi)\|^2 = \|\varphi\|^2$ for the lifted
forcing vector under any grid cover. -/
theorem subdomain_lifted_norm_sq {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsGridCover ω_sub) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (φ : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ‖(frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)).adjoint φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  rw [frameSynthesis_adjoint_norm (isTightFrame_subdomainRestrict hcov hh₁ hh₂)]

/-- For a non-overlapping cover, `frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)` is injective
and in fact an isometry between `DecomposedGridH` and `GridH`. -/
theorem injective_frameSynthesis_of_nonOverlapping {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsNonOverlappingCover ω_sub) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    Function.Injective (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)) := by
  intro u v huv
  ext α x
  have hpt :
      frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂) u x.1 =
        frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂) v x.1 :=
    congrArg (fun z : GridH N₁ N₂ h₁ h₂ hh₁ hh₂ ↦ z x.1) huv
  have heval : ∀ w : DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂,
      frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂) w x.1 = w α x := by
    intro w
    rw [frameSynthesis_apply]
    have hfin : ∀ (s : Finset (Fin p)) (f : Fin p → GridH N₁ N₂ h₁ h₂ hh₁ hh₂),
        (∑ β ∈ s, f β) x.1 = ∑ β ∈ s, f β x.1 := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, SimpleGraph.weightedL2_apply_add, ih]
    rw [hfin Finset.univ, Fintype.sum_eq_single α]
    · rw [subdomainRestrict_adjoint_apply_of_nonOverlapping hcov hh₁ hh₂ α (w α) x.1]
      simp [x.2]
    · intro β hne
      rw [subdomainRestrict_adjoint_apply_of_nonOverlapping hcov hh₁ hh₂ β (w β) x.1]
      have hnot : x.1 ∉ ω_sub β := fun hβ ↦
        Finset.disjoint_left.mp (hcov.2 hne) hβ x.2
      simp [hnot]
  rw [heval u, heval v] at hpt
  exact hpt

/-- For a non-overlapping cover, `frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)` is an
isometry. -/
theorem isometry_frameSynthesis_of_nonOverlapping {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsNonOverlappingCover ω_sub) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    Isometry (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)) :=
  (frameSynthesis_injective_iff_isometry
    (isTightFrame_subdomainRestrict hcov.1 hh₁ hh₂)).mp
    (injective_frameSynthesis_of_nonOverlapping hcov hh₁ hh₂)

end SubdomainSpace

/-! ### 3. Vector Semidiscrete Cauchy Problem and Positivity Analysis -/

section VectorCauchy

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
  [∀ α, CompleteSpace (Hα α)]

/-- Solution predicate for the decomposed vector Cauchy problem
$\frac{d \bm v}{dt} + \bm A \bm v = \bm \varphi$ on $[0, T]$ with initial condition
$\bm v(0) = \bm v^0$. -/
def IsVectorSemidiscreteSolution (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (T : ℝ)
    (φ : ℝ → PiLp 2 Hα) (v₀ : PiLp 2 Hα) (v : ℝ → PiLp 2 Hα) : Prop :=
  IsSemidiscreteCauchySolution (liftedBlockOp R A) T φ v₀ v

theorem isVectorSemidiscreteSolution_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (T : ℝ)
    (φ : ℝ → PiLp 2 Hα) (v₀ : PiLp 2 Hα) (v : ℝ → PiLp 2 Hα) :
    IsVectorSemidiscreteSolution R A T φ v₀ v =
      IsSemidiscreteCauchySolution (liftedBlockOp R A) T φ v₀ v := by rfl

@[simp, grind =]
theorem isVectorSemidiscreteSolution_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (T : ℝ)
    (φ : ℝ → PiLp 2 Hα) (v₀ : PiLp 2 Hα) (v : ℝ → PiLp 2 Hα) :
    IsVectorSemidiscreteSolution R A T φ v₀ v ↔
      v 0 = v₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt v (φ t - liftedBlockOp R A (v t)) t := by
  rw [isVectorSemidiscreteSolution_def, isSemidiscreteCauchySolution_iff]

/-- Exact equivalence between the vector Cauchy problem on `PiLp 2 Hα` and the coupled
componentwise subdomain ODE system
$\frac{d v_\alpha}{dt} + \sum_\beta R_\alpha A R_\beta^* v_\beta = \varphi_\alpha(t)$ with
initial conditions $v_\alpha(0) = v_\alpha^0$. -/
theorem isVectorSemidiscreteSolution_iff_componentwise (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    (T : ℝ) (φ : ℝ → PiLp 2 Hα) (v₀ : PiLp 2 Hα) (v : ℝ → PiLp 2 Hα) :
    IsVectorSemidiscreteSolution R A T φ v₀ v ↔
      (∀ α : ι, v 0 α = v₀ α) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ α : ι,
        HasDerivAt (fun s ↦ v s α)
          (φ t α - ∑ β : ι, R α (A ((R β).adjoint (v t β)))) t := by
  rw [isVectorSemidiscreteSolution_iff]
  constructor
  · rintro ⟨hv0, hderiv⟩
    refine ⟨fun α ↦ congrArg (fun z : PiLp 2 Hα ↦ z α) hv0, fun t ht α ↦ ?_⟩
    have hproj := (PiLp.proj (𝕜 := ℝ) 2 Hα α).hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
    have hrhs : (PiLp.proj (𝕜 := ℝ) 2 Hα α) (φ t - liftedBlockOp R A (v t)) =
        φ t α - ∑ β : ι, R α (A ((R β).adjoint (v t β))) := by
      rw [map_sub, PiLp.proj_apply, PiLp.proj_apply, liftedBlockOp_component]
    exact hrhs ▸ hproj
  · rintro ⟨hv0, hcomp⟩
    refine ⟨by ext α; exact hv0 α, fun t ht ↦ ?_⟩
    let e := PiLp.continuousLinearEquiv 2 ℝ Hα
    have hpi : HasDerivAt (fun s ↦ e (v s)) (fun α ↦ φ t α - ∑ β, R α (A ((R β).adjoint (v t β))))
        t :=
      hasDerivAt_pi.mpr fun α ↦ hcomp t ht α
    have hback := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
    have hfun : (e.symm.toContinuousLinearMap ∘ fun s ↦ e (v s)) = v := by
      ext s α; simp [e]
    have hder :
        e.symm.toContinuousLinearMap
            (fun α ↦ φ t α - ∑ β, R α (A ((R β).adjoint (v t β)))) =
          φ t - liftedBlockOp R A (v t) := by
      ext α
      rw [ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply, PiLp.sub_apply,
        liftedBlockOp_component]
    rw [hfun, hder] at hback
    exact hback

/-- Lifting a scalar semidiscrete solution $v$ of $v' + A v = \varphi$ under a tight frame via
$\bm v = S^* v$ produces a solution of the vector Cauchy problem with $\bm \varphi = S^* \varphi$
and $\bm v^0 = S^* v^0$. -/
theorem isVectorSemidiscreteSolution_of_scalar {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    {A : H →L[ℝ] H} {T : ℝ} {φ v : ℝ → H} {v₀ : H}
    (hsol : IsSemidiscreteCauchySolution A T φ v₀ v) :
    IsVectorSemidiscreteSolution R A T
      (fun t ↦ (frameSynthesis R).adjoint (φ t))
      ((frameSynthesis R).adjoint v₀)
      (fun t ↦ (frameSynthesis R).adjoint (v t)) := by
  rcases (isSemidiscreteCauchySolution_iff A T φ v₀ v).mp hsol with ⟨hv0, hderiv⟩
  rw [isVectorSemidiscreteSolution_iff]
  refine ⟨by rw [hv0], fun t ht ↦ liftedBlockOp_hasDerivAt_adjoint hR (hderiv t ht)⟩

/-- Differential energy identity
$\|\bm v'(t)\|^2 + \tfrac{1}{2} \frac{d}{dt} (\bm A \bm v(t), \bm v(t)) =
(\bm \varphi(t), \bm v'(t))$ for a symmetric operator `A` and any solution of the vector Cauchy
problem. -/
theorem vector_semidiscrete_energy_deriv {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H}
    (hA : A.IsSymmetric) {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {φ v : ℝ → PiLp 2 Hα} {v₀ : PiLp 2 Hα}
    (hsol : IsVectorSemidiscreteSolution R A T φ v₀ v) :
    HasDerivAt (fun s ↦ energyNormSq (liftedBlockOp R A) (v s))
      (2 * ⟪φ t, φ t - liftedBlockOp R A (v t)⟫_ℝ -
        2 * ‖φ t - liftedBlockOp R A (v t)‖ ^ 2) t ∧
      ‖φ t - liftedBlockOp R A (v t)‖ ^ 2 +
        (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq (liftedBlockOp R A) (v s)) t =
          ⟪φ t, φ t - liftedBlockOp R A (v t)⟫_ℝ := by
  have hAsym := liftedBlockOp_isSymmetric (R := R) hA
  have hv := ((isVectorSemidiscreteSolution_iff R A T φ v₀ v).mp hsol).2 t ht
  have hAv : HasDerivAt (fun s ↦ liftedBlockOp R A (v s))
      (liftedBlockOp R A (φ t - liftedBlockOp R A (v t))) t :=
    (liftedBlockOp R A).hasFDerivAt.comp_hasDerivAt t hv
  have hE : HasDerivAt (fun s ↦ energyNormSq (liftedBlockOp R A) (v s))
      (⟪liftedBlockOp R A (v t), φ t - liftedBlockOp R A (v t)⟫_ℝ +
        ⟪liftedBlockOp R A (φ t - liftedBlockOp R A (v t)), v t⟫_ℝ) t := by
    simpa [energyNormSq_def] using hAv.inner ℝ hv
  have hsym_eq :
      ⟪liftedBlockOp R A (φ t - liftedBlockOp R A (v t)), v t⟫_ℝ =
        ⟪liftedBlockOp R A (v t), φ t - liftedBlockOp R A (v t)⟫_ℝ := by
    rw [hAsym.apply_clm, real_inner_comm]
  have halg :
      ⟪liftedBlockOp R A (v t), φ t - liftedBlockOp R A (v t)⟫_ℝ +
        ⟪liftedBlockOp R A (φ t - liftedBlockOp R A (v t)), v t⟫_ℝ =
      2 * ⟪φ t, φ t - liftedBlockOp R A (v t)⟫_ℝ -
        2 * ‖φ t - liftedBlockOp R A (v t)‖ ^ 2 := by
    rw [hsym_eq, ← real_inner_self_eq_norm_sq, inner_sub_left]; ring
  have hE' : HasDerivAt (fun s ↦ energyNormSq (liftedBlockOp R A) (v s))
      (2 * ⟪φ t, φ t - liftedBlockOp R A (v t)⟫_ℝ -
        2 * ‖φ t - liftedBlockOp R A (v t)‖ ^ 2) t :=
    halg ▸ hE
  exact ⟨hE', by rw [hE'.deriv]; ring⟩

/-- Continuous vector a priori energy estimate
$\|\bm v(t)\|_{\bm A}^2 \le \|\bm v^0\|_{\bm A}^2 +
\tfrac{1}{2} \int_0^t \|\bm \varphi(\theta)\|^2\,d\theta$. -/
theorem vector_semidiscrete_energy_bound {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H}
    (hA : A.IsSymmetric) {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {φ v : ℝ → PiLp 2 Hα} {v₀ : PiLp 2 Hα}
    (hsol : IsVectorSemidiscreteSolution R A T φ v₀ v)
    (hφ_int : IntervalIntegrable φ MeasureTheory.volume 0 t)
    (hφ_sq : IntervalIntegrable (fun θ ↦ ‖φ θ‖ ^ 2) MeasureTheory.volume 0 t) :
    energyNormSq (liftedBlockOp R A) (v t) ≤
      energyNormSq (liftedBlockOp R A) v₀ +
        (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..t, ‖φ θ‖ ^ 2 :=
  semidiscrete_energy_bound (liftedBlockOp_isSymmetric hA) ht hsol hφ_int hφ_sq

/-- Pullback of the vector continuous energy estimate to the scalar energy estimate
$\|v(t)\|_A^2 \le \|v^0\|_A^2 + \tfrac{1}{2} \int_0^t \|\varphi(\theta)\|^2\,d\theta$ via the
tight-frame synthesis isometry. -/
theorem scalar_energy_bound_from_vector {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    {A : H →L[ℝ] H} (hA : A.IsSymmetric) {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {φ v : ℝ → H} {v₀ : H}
    (hsol : IsSemidiscreteCauchySolution A T φ v₀ v)
    (hφ_int : IntervalIntegrable φ MeasureTheory.volume 0 t)
    (hφ_sq : IntervalIntegrable (fun θ ↦ ‖φ θ‖ ^ 2) MeasureTheory.volume 0 t) :
    energyNormSq A (v t) ≤
      energyNormSq A v₀ + (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..t, ‖φ θ‖ ^ 2 := by
  have hvsol := isVectorSemidiscreteSolution_of_scalar hR hsol
  have hφ_lift_int :
      IntervalIntegrable (fun θ ↦ (frameSynthesis R).adjoint (φ θ)) MeasureTheory.volume 0 t :=
    ⟨(frameSynthesis R).adjoint.integrable_comp hφ_int.1,
      (frameSynthesis R).adjoint.integrable_comp hφ_int.2⟩
  have hφ_lift_sq :
      IntervalIntegrable (fun θ ↦ ‖(frameSynthesis R).adjoint (φ θ)‖ ^ 2)
        MeasureTheory.volume 0 t := by
    have heq : (fun θ ↦ ‖(frameSynthesis R).adjoint (φ θ)‖ ^ 2) = fun θ ↦ ‖φ θ‖ ^ 2 := by
      ext θ; rw [frameSynthesis_adjoint_norm hR]
    rwa [heq]
  have hvec := vector_semidiscrete_energy_bound hA ht hvsol hφ_lift_int hφ_lift_sq
  have hnorm_eq : ∀ u : H,
      energyNormSq (liftedBlockOp R A) ((frameSynthesis R).adjoint u) = energyNormSq A u := by
    intro u
    rw [energyNormSq_def, energyNormSq_def, inner_liftedBlockOp,
      show frameSynthesis R ((frameSynthesis R).adjoint u) = u from
        DFunLike.congr_fun (frameSynthesis_comp_adjoint hR) u]
  have hint_eq :
      (∫ θ in (0 : ℝ)..t, ‖(frameSynthesis R).adjoint (φ θ)‖ ^ 2) =
        ∫ θ in (0 : ℝ)..t, ‖φ θ‖ ^ 2 :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [frameSynthesis_adjoint_norm hR]
  rwa [hnorm_eq (v t), hnorm_eq v₀, hint_eq] at hvec

end VectorCauchy

section PositivityAndCounterexample

variable {N₁ N₂ p : ℕ} {h₁ h₂ : ℝ}

/-- For a non-overlapping cover, the lifted block operator `liftedBlockOp R A` inherits strict
positivity and coercivity $c_1 \|\bm v\|^2 \le \langle \bm v, \bm A \bm v \rangle$ from any
coercive operator $A$ on `GridH`. -/
theorem coercive_liftedBlockOp_of_nonOverlapping {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsNonOverlappingCover ω_sub) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    {A : GridH N₁ N₂ h₁ h₂ hh₁ hh₂ →L[ℝ] GridH N₁ N₂ h₁ h₂ hh₁ hh₂}
    {δ : ℝ} (hδ : ∀ u, δ * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ)
    (v : DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂) :
    δ * ‖v‖ ^ 2 ≤ ⟪v, liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂) A v⟫_ℝ := by
  have hiso := isometry_frameSynthesis_of_nonOverlapping hcov hh₁ hh₂
  have hnorm : ‖frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂) v‖ = ‖v‖ :=
    hiso.norm_map_of_map_zero (map_zero _) v
  rw [real_inner_comm, inner_liftedBlockOp, real_inner_comm, ← hnorm]
  exact hδ (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂) v)

/-- Strict positivity $\langle \bm v, \bm A \bm v \rangle > 0$ for nonzero $\bm v$ on a
non-overlapping cover when $A = \mathrm{gridEllipticOp}$ with $k \ge 0$ and $c \ge c_1 > 0$. -/
theorem strictPos_liftedBlockOp_gridEllipticOp_of_nonOverlapping
    {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsNonOverlappingCover ω_sub) {l₁ l₂ c₁ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hc₁ : 0 < c₁) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x)
    {v : DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂} (hv : v ≠ 0) :
    0 < ⟪v, liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂)
      (gridEllipticOp hh₁ hh₂ k c) v⟫_ℝ := by
  have hcoer := coercive_liftedBlockOp_of_nonOverlapping hcov hh₁ hh₂
    (coercive_gridEllipticOp hh₁ hh₂ hl₁ hl₂ hk hc) v
  exact lt_of_lt_of_le (mul_pos hc₁ (pow_pos (norm_pos_iff.mpr hv) 2)) hcoer

/-- **Real-carrier counterexample to strict positivity `(3.9)` for overlapping covers**: on the
unit square with a $2 \times 2$ cell-centered grid ($h_1 = h_2 = \tfrac{1}{2}$), unit elliptic
coefficients $k = c = 1$ (satisfying $A = A^* \ge I$), and two overlapping subdomains covering
`Fin 2 × Fin 2`, the lifted block operator `liftedBlockOp R A` has a nonzero kernel element
$\bm v \ne 0$ with $S \bm v = 0$, $\bm A \bm v = 0$, and $\langle \bm v, \bm A \bm v \rangle = 0$.
Thus on overlapping covers $\bm A = \bm A^* \ge 0$ holds, but strict positivity fails. -/
theorem exists_overlappingCover_ker_liftedBlockOp_nontrivial :
    let h : ℝ := 1 / 2
    let hh : 0 < h := by norm_num
    let A := gridEllipticOp (N₁ := 2) (N₂ := 2) hh hh (fun _ ↦ 1) (fun _ ↦ 1)
    ∃ (ω_sub : Fin 2 → Finset (Fin 2 × Fin 2))
      (v : DecomposedGridH ω_sub h h hh hh),
      IsGridCover ω_sub ∧
      ¬ IsNonOverlappingCover ω_sub ∧
      (∀ u, 1 * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ) ∧
      0 ≤ liftedBlockOp (subdomainRestrict ω_sub hh hh) A ∧
      v ≠ 0 ∧
      frameSynthesis (subdomainRestrict ω_sub hh hh) v = 0 ∧
      liftedBlockOp (subdomainRestrict ω_sub hh hh) A v = 0 ∧
      ⟪v, liftedBlockOp (subdomainRestrict ω_sub hh hh) A v⟫_ℝ = 0 := by
  intro h hh A
  let ω_sub : Fin 2 → Finset (Fin 2 × Fin 2) := fun _ ↦ Finset.univ
  let R := subdomainRestrict ω_sub hh hh
  let v : DecomposedGridH ω_sub h h hh hh :=
    (PiLp.continuousLinearEquiv 2 ℝ (SubdomainH ω_sub h h hh hh)).symm
      (fun α ↦ subdomainFunOf ω_sub hh hh α fun _ ↦ if α = 0 then 1 else -1)
  have hv_apply : ∀ (α : Fin 2) (x : {x : Fin 2 × Fin 2 // x ∈ ω_sub α}),
      v α x = if α = 0 then 1 else -1 := fun α x ↦ by
    change subdomainFunOf ω_sub hh hh α (fun _ ↦ if α = 0 then 1 else -1) x = _
    exact subdomainFunOf_apply ω_sub hh hh α _ x
  have hcov : IsGridCover ω_sub := fun x ↦ ⟨0, Finset.mem_univ x⟩
  have hnot_disj : ¬ IsNonOverlappingCover ω_sub := by
    intro hno
    have hdisj : Disjoint (ω_sub 0) (ω_sub 1) := hno.2 (by decide : (0 : Fin 2) ≠ 1)
    exact Finset.disjoint_left.mp hdisj (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2)))
      (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2)))
  have hhl : ((2 : ℕ) : ℝ) * h = 1 := by norm_num [h]
  have hAcoer : ∀ u, 1 * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ :=
    coercive_gridEllipticOp hh hh hhl hhl (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_rfl)
  have hAnonneg : 0 ≤ liftedBlockOp R A :=
    nonneg_liftedBlockOp (nonneg_gridEllipticOp hh hh hhl hhl zero_le_one
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_rfl))
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 := congrArg (fun z : DecomposedGridH ω_sub h h hh hh ↦
      z 0 ⟨((0 : Fin 2), (0 : Fin 2)), Finset.mem_univ _⟩) hv0
    rw [hv_apply 0] at h0
    norm_num at h0
  have hSv : frameSynthesis R v = 0 := by
    refine gridH_ext fun x ↦ ?_
    rw [frameSynthesis_apply, Fin.sum_univ_two, SimpleGraph.weightedL2_apply_add,
      SimpleGraph.weightedL2_apply_zero]
    rw [subdomainRestrict_adjoint_apply, subdomainRestrict_adjoint_apply]
    have hx0 : x ∈ ω_sub 0 := Finset.mem_univ x
    have hx1 : x ∈ ω_sub 1 := Finset.mem_univ x
    simp only [hx0, hx1, ↓reduceDIte]
    rw [hv_apply 0 ⟨x, hx0⟩, hv_apply 1 ⟨x, hx1⟩]
    norm_num
  have hAv : liftedBlockOp R A v = 0 := by
    rw [liftedBlockOp_apply, hSv, map_zero, map_zero]
  refine ⟨ω_sub, v, hcov, hnot_disj, hAcoer, hAnonneg, hv_ne, hSv, hAv, ?_⟩
  rw [hAv, inner_zero_right]

/-- Four-subdomain overlapping cover on a $4 \times 4$ cell-centered grid modeling the overlapping
quadrant decomposition of Fig. 2: each quadrant is extended by one cell across both interior lines,
creating corner overlap of multiplicity $4$, strip overlap of multiplicity $2$, and non-overlapping
corners of multiplicity $1$. -/
def figTwoOverlappingCover : Fin 4 → Finset (Fin 4 × Fin 4)
  | ⟨0, _⟩ => Finset.univ.filter fun x ↦ x.1.1 ≤ 2 ∧ x.2.1 ≤ 2
  | ⟨1, _⟩ => Finset.univ.filter fun x ↦ 1 ≤ x.1.1 ∧ x.2.1 ≤ 2
  | ⟨2, _⟩ => Finset.univ.filter fun x ↦ x.1.1 ≤ 2 ∧ 1 ≤ x.2.1
  | ⟨3, _⟩ => Finset.univ.filter fun x ↦ 1 ≤ x.1.1 ∧ 1 ≤ x.2.1

theorem figTwoOverlappingCover_isGridCover : IsGridCover figTwoOverlappingCover := by
  intro x
  by_cases hx : x.1.1 ≤ 2
  · by_cases hy : x.2.1 ≤ 2
    · exact ⟨0, by simp [figTwoOverlappingCover, hx, hy]⟩
    · exact ⟨2, by simp [figTwoOverlappingCover, hx]; omega⟩
  · by_cases hy : x.2.1 ≤ 2
    · exact ⟨1, by simp [figTwoOverlappingCover, hy]; omega⟩
    · exact ⟨3, by simp [figTwoOverlappingCover]; omega⟩

/-- In the overlapping four-subdomain grid cover `figTwoOverlappingCover`, the multiplicity
function $m(x)$ attains all three values $1$, $2$, and $4$ and takes no other values. -/
theorem figTwoOverlappingCover_multiplicity_values :
    nodeMultiplicity figTwoOverlappingCover (0, 0) = 1 ∧
    nodeMultiplicity figTwoOverlappingCover (1, 0) = 2 ∧
    nodeMultiplicity figTwoOverlappingCover (1, 1) = 4 ∧
    ∀ x : Fin 4 × Fin 4,
      nodeMultiplicity figTwoOverlappingCover x = 1 ∨
      nodeMultiplicity figTwoOverlappingCover x = 2 ∨
      nodeMultiplicity figTwoOverlappingCover x = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

end PositivityAndCounterexample

/-! ### 4. Five-Point Stencil Locality, Near-Border Halo, and Interface Norm Bounds -/

section StencilLocality

variable {N₁ N₂ : ℕ}

/-- Four-neighbor grid adjacency corresponding to the five-point finite-difference stencil on
`Fin N₁ × Fin N₂`. -/
def IsGridNeighbor (p q : Fin N₁ × Fin N₂) : Prop :=
  (p.1.1 + 1 = q.1.1 ∧ p.2 = q.2) ∨
  (q.1.1 + 1 = p.1.1 ∧ p.2 = q.2) ∨
  (p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) ∨
  (p.1 = q.1 ∧ q.2.1 + 1 = p.2.1)

theorem isGridNeighbor_def (p q : Fin N₁ × Fin N₂) :
    IsGridNeighbor p q =
      ((p.1.1 + 1 = q.1.1 ∧ p.2 = q.2) ∨
       (q.1.1 + 1 = p.1.1 ∧ p.2 = q.2) ∨
       (p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) ∨
       (p.1 = q.1 ∧ q.2.1 + 1 = p.2.1)) := by rfl

@[simp, grind =]
theorem isGridNeighbor_iff (p q : Fin N₁ × Fin N₂) :
    IsGridNeighbor p q ↔
      (p.1.1 + 1 = q.1.1 ∧ p.2 = q.2) ∨
      (q.1.1 + 1 = p.1.1 ∧ p.2 = q.2) ∨
      (p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) ∨
      (p.1 = q.1 ∧ q.2.1 + 1 = p.2.1) := by rfl

/-- Decidability of 5-point nearest-neighbor grid adjacency. -/
scoped instance instDecidableIsGridNeighbor (p q : Fin N₁ × Fin N₂) :
    Decidable (IsGridNeighbor p q) :=
  decidable_of_iff _ (isGridNeighbor_iff p q).symm

theorem isGridNeighbor_symm {p q : Fin N₁ × Fin N₂} (h : IsGridNeighbor p q) :
    IsGridNeighbor q p := by
  rw [isGridNeighbor_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
  · exact Or.inl ⟨h1, h2.symm⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))

/-- Near-border halo $\gamma_\alpha$ of a subdomain node set `S`: external nodes `q ∉ S` adjacent
to at least one node `p ∈ S`. -/
def nearBorderNodes (S : Finset (Fin N₁ × Fin N₂)) : Finset (Fin N₁ × Fin N₂) :=
  Finset.univ.filter fun q ↦ q ∉ S ∧ ∃ p ∈ S, IsGridNeighbor p q

theorem nearBorderNodes_def (S : Finset (Fin N₁ × Fin N₂)) :
    nearBorderNodes S = Finset.univ.filter fun q ↦ q ∉ S ∧ ∃ p ∈ S, IsGridNeighbor p q := by rfl

@[simp, grind =]
theorem mem_nearBorderNodes_iff (S : Finset (Fin N₁ × Fin N₂)) (q : Fin N₁ × Fin N₂) :
    q ∈ nearBorderNodes S ↔ q ∉ S ∧ ∃ p ∈ S, IsGridNeighbor p q := by
  simp [nearBorderNodes_def]

/-- Inner interface boundary of a subdomain node set `S`: nodes `p ∈ S` adjacent to at least one
external node `q ∉ S`. -/
def interfaceInnerNodes (S : Finset (Fin N₁ × Fin N₂)) : Finset (Fin N₁ × Fin N₂) :=
  S.filter fun p ↦ ∃ q : Fin N₁ × Fin N₂, q ∉ S ∧ IsGridNeighbor p q

theorem interfaceInnerNodes_def (S : Finset (Fin N₁ × Fin N₂)) :
    interfaceInnerNodes S = S.filter fun p ↦ ∃ q : Fin N₁ × Fin N₂, q ∉ S ∧ IsGridNeighbor p q := by
  rfl

@[simp, grind =]
theorem mem_interfaceInnerNodes_iff (S : Finset (Fin N₁ × Fin N₂)) (p : Fin N₁ × Fin N₂) :
    p ∈ interfaceInnerNodes S ↔ p ∈ S ∧ ∃ q : Fin N₁ × Fin N₂, q ∉ S ∧ IsGridNeighbor p q := by
  simp [interfaceInnerNodes_def]

/-- Full two-sided interface zone of `S`: inner interface nodes together with the near-border
halo $\gamma_\alpha$. -/
def interfaceZone (S : Finset (Fin N₁ × Fin N₂)) : Finset (Fin N₁ × Fin N₂) :=
  interfaceInnerNodes S ∪ nearBorderNodes S

theorem interfaceZone_def (S : Finset (Fin N₁ × Fin N₂)) :
    interfaceZone S = interfaceInnerNodes S ∪ nearBorderNodes S := by rfl

@[simp, grind =]
theorem mem_interfaceZone_iff (S : Finset (Fin N₁ × Fin N₂)) (p : Fin N₁ × Fin N₂) :
    p ∈ interfaceZone S ↔ p ∈ interfaceInnerNodes S ∨ p ∈ nearBorderNodes S := by
  simp [interfaceZone_def]

/-- **Five-point stencil locality**: if `u` and `v` agree on `S ∪ nearBorderNodes S`, then
`gridEllipticOp` produces identical values on `S`. -/
theorem gridEllipticOp_eq_of_eq_on_halo {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) (S : Finset (Fin N₁ × Fin N₂))
    {u v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂}
    (huv : ∀ q ∈ S ∪ nearBorderNodes S, u q = v q) {p : Fin N₁ × Fin N₂} (hp : p ∈ S) :
    gridEllipticOp hh₁ hh₂ k c u p = gridEllipticOp hh₁ hh₂ k c v p := by
  have hmem : ∀ q : Fin N₁ × Fin N₂, IsGridNeighbor p q → q ∈ S ∪ nearBorderNodes S := by
    intro q hnq
    by_cases hq : q ∈ S
    · exact Finset.mem_union_left _ hq
    · exact Finset.mem_union_right _ ((mem_nearBorderNodes_iff S q).mpr ⟨hq, p, hp, hnq⟩)
  have hp_eq : u p = v p := huv p (Finset.mem_union_left _ hp)
  have hx_eq : gridDirOpXFun h₁ h₂ k c u p = gridDirOpXFun h₁ h₂ k c v p := by
    rw [gridDirOpXFun_def, gridDirOpXFun_def]
    congr 1
    · congr 1
      · split_ifs with hhi
        · have hq : u (⟨p.1.1 + 1, hhi⟩, p.2) = v (⟨p.1.1 + 1, hhi⟩, p.2) :=
            huv _ (hmem _ ((isGridNeighbor_iff _ _).mpr (Or.inl ⟨rfl, rfl⟩)))
          rw [hq, hp_eq]
        · rfl
      · split_ifs with hlo
        · have hq : u (⟨p.1.1 - 1, by omega⟩, p.2) = v (⟨p.1.1 - 1, by omega⟩, p.2) :=
            huv _ (hmem _ ((isGridNeighbor_iff _ _).mpr
              (Or.inr (Or.inl ⟨by dsimp only; omega, rfl⟩))))
          rw [hq, hp_eq]
        · rfl
    · rw [hp_eq]
  have hy_eq : gridDirOpYFun h₁ h₂ k c u p = gridDirOpYFun h₁ h₂ k c v p := by
    rw [gridDirOpYFun_def, gridDirOpYFun_def]
    congr 1
    · congr 1
      · split_ifs with hhi
        · have hq : u (p.1, ⟨p.2.1 + 1, hhi⟩) = v (p.1, ⟨p.2.1 + 1, hhi⟩) :=
            huv _ (hmem _ ((isGridNeighbor_iff _ _).mpr
              (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
          rw [hq, hp_eq]
        · rfl
      · split_ifs with hlo
        · have hq : u (p.1, ⟨p.2.1 - 1, by omega⟩) = v (p.1, ⟨p.2.1 - 1, by omega⟩) :=
            huv _ (hmem _ ((isGridNeighbor_iff _ _).mpr
              (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp only; omega⟩)))))
          rw [hq, hp_eq]
        · rfl
    · rw [hp_eq]
  rw [gridEllipticOp_apply, gridEllipticOp_apply, hx_eq, hy_eq]

/-- Auxiliary indicator cutoff operator on `GridH` multiplying a grid function by the indicator of
a subset `S : Finset (Fin N₁ × Fin N₂)`. -/
noncomputable def gridIndicatorProj {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (S : Finset (Fin N₁ × Fin N₂)) (w : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    GridH N₁ N₂ h₁ h₂ hh₁ hh₂ :=
  gridFunOf hh₁ hh₂ fun x ↦ if x ∈ S then w x else 0

theorem gridIndicatorProj_def {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (S : Finset (Fin N₁ × Fin N₂)) (w : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    gridIndicatorProj hh₁ hh₂ S w = gridFunOf hh₁ hh₂ fun x ↦ if x ∈ S then w x else 0 := by rfl

@[simp, grind =]
theorem gridIndicatorProj_apply {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (S : Finset (Fin N₁ × Fin N₂)) (w : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (x : Fin N₁ × Fin N₂) :
    gridIndicatorProj hh₁ hh₂ S w x = if x ∈ S then w x else 0 :=
  gridFunOf_apply hh₁ hh₂ _ x

theorem norm_gridIndicatorProj_le {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (S : Finset (Fin N₁ × Fin N₂)) (w : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ‖gridIndicatorProj hh₁ hh₂ S w‖ ≤ ‖w‖ := by
  have hsq : ‖gridIndicatorProj hh₁ hh₂ S w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [gridH_norm_sq_eq_sum, gridH_norm_sq_eq_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [gridIndicatorProj_apply]
    split_ifs
    · exact le_rfl
    · have hprod : 0 ≤ h₁ * h₂ := (mul_pos hh₁ hh₂).le
      simpa using mul_nonneg (sq_nonneg (w x)) hprod
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For a non-overlapping cover, the subdomain projection $R_\alpha^* R_\alpha w$ coincides with
`gridIndicatorProj hh₁ hh₂ (ω_sub α) w`. -/
theorem subdomainProj_eq_gridIndicatorProj {p : ℕ} {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsNonOverlappingCover ω_sub) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (α : Fin p) (w : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    (subdomainRestrict ω_sub hh₁ hh₂ α).adjoint (subdomainRestrict ω_sub hh₁ hh₂ α w) =
      gridIndicatorProj hh₁ hh₂ (ω_sub α) w :=
  gridH_ext fun x ↦ by
    rw [subdomainProj_apply_of_nonOverlapping hcov, gridIndicatorProj_apply]

private def dirFlux1D {N : ℕ} (a : Fin (N - 1) → ℝ) (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  -(if hhi : i.1 + 1 < N then a ⟨i.1, by omega⟩ * (u ⟨i.1 + 1, hhi⟩ - u i) else 0) +
    (if hlo : 0 < i.1 then a ⟨i.1 - 1, by omega⟩ * (u i - u ⟨i.1 - 1, by omega⟩) else 0)

private lemma dirOp_comm_bound {N : ℕ} {a : Fin (N - 1) → ℝ} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (ha : ∀ r, |a r| ≤ α)
    {S : Finset (Fin N)} {u : Fin N → ℝ} (hu : ∀ i, |u i| ≤ M) (i : Fin N) :
    |dirFlux1D a (fun j ↦ if j ∈ S then u j else 0) i -
      if i ∈ S then dirFlux1D a u i else 0| ≤ 2 * α * M := by
  have hterm : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (x y : ℝ), |y| ≤ M →
      |((if Q then y else 0) - (if P then x else 0)) - if P then y - x else 0| ≤ M := by
    intro P Q _ _ x y hy
    by_cases hP : P <;> by_cases hQ : Q
    · simp [hP, hQ, hM]
    · simp only [hP, hQ, ↓reduceIte, zero_sub]
      rw [show -x - (y - x) = -y by ring, abs_neg]; exact hy
    · simpa [hP, hQ] using hy
    · simp [hP, hQ, hM]
  let t1 : ℝ := if hhi : i.1 + 1 < N then
    a ⟨i.1, by omega⟩ *
      (((if ⟨i.1 + 1, hhi⟩ ∈ S then u ⟨i.1 + 1, hhi⟩ else 0) - (if i ∈ S then u i else 0)) -
        if i ∈ S then u ⟨i.1 + 1, hhi⟩ - u i else 0) else 0
  let t2 : ℝ := if hlo : 0 < i.1 then
    a ⟨i.1 - 1, by omega⟩ *
      (((if ⟨i.1 - 1, by omega⟩ ∈ S then u ⟨i.1 - 1, by omega⟩ else 0) -
          (if i ∈ S then u i else 0)) -
        if i ∈ S then u ⟨i.1 - 1, by omega⟩ - u i else 0) else 0
  have heq : dirFlux1D a (fun j ↦ if j ∈ S then u j else 0) i -
      (if i ∈ S then dirFlux1D a u i else 0) = -t1 - t2 := by
    dsimp only [dirFlux1D]
    have h1 : (if hhi : i.1 + 1 < N then
          a ⟨i.1, by omega⟩ *
            ((if ⟨i.1 + 1, hhi⟩ ∈ S then u ⟨i.1 + 1, hhi⟩ else 0) -
              (if i ∈ S then u i else 0)) else 0) -
        (if i ∈ S then if hhi : i.1 + 1 < N then
          a ⟨i.1, by omega⟩ * (u ⟨i.1 + 1, hhi⟩ - u i) else 0 else 0) = t1 := by
      dsimp only [t1]
      by_cases hhi : i.1 + 1 < N <;> by_cases hiS : i ∈ S <;> simp [hhi, hiS]; ring
    have h2 : (if hlo : 0 < i.1 then
          a ⟨i.1 - 1, by omega⟩ *
            ((if i ∈ S then u i else 0) -
              (if ⟨i.1 - 1, by omega⟩ ∈ S then u ⟨i.1 - 1, by omega⟩ else 0)) else 0) -
        (if i ∈ S then if hlo : 0 < i.1 then
          a ⟨i.1 - 1, by omega⟩ * (u i - u ⟨i.1 - 1, by omega⟩) else 0 else 0) = -t2 := by
      dsimp only [t2]
      by_cases hlo : 0 < i.1 <;> by_cases hiS : i ∈ S <;> simp [hlo, hiS]; ring
    by_cases hiS : i ∈ S <;> simp only [hiS, ↓reduceIte] at h1 h2 ⊢ <;> linarith
  have ht1 : |t1| ≤ α * M := by
    dsimp only [t1]; by_cases hhi : i.1 + 1 < N
    · simp only [hhi, ↓reduceDIte, abs_mul]
      exact mul_le_mul (ha ⟨i.1, by omega⟩)
        (hterm (i ∈ S) (⟨i.1 + 1, hhi⟩ ∈ S) (u i) (u ⟨i.1 + 1, hhi⟩) (hu _)) (abs_nonneg _) hα
    · simp only [hhi, ↓reduceDIte, abs_zero]; exact mul_nonneg hα hM
  have ht2 : |t2| ≤ α * M := by
    dsimp only [t2]; by_cases hlo : 0 < i.1
    · simp only [hlo, ↓reduceDIte, abs_mul]
      exact mul_le_mul (ha ⟨i.1 - 1, by omega⟩)
        (hterm (i ∈ S) (⟨i.1 - 1, by omega⟩ ∈ S) (u i) (u ⟨i.1 - 1, by omega⟩) (hu _))
        (abs_nonneg _) hα
    · simp only [hlo, ↓reduceDIte, abs_zero]; exact mul_nonneg hα hM
  rw [heq]; have hsub := abs_sub (-t1) t2; rw [abs_neg] at hsub; linarith

/-- Pointwise vanishing of the commutator $A (P_S w) - P_S (A w)$ outside `interfaceZone S`. -/
theorem gridEllipticOp_commutator_eq_zero_of_not_mem {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) (S : Finset (Fin N₁ × Fin N₂))
    (w : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) {p : Fin N₁ × Fin N₂} (hp : p ∉ interfaceZone S) :
    (gridEllipticOp hh₁ hh₂ k c (gridIndicatorProj hh₁ hh₂ S w) -
      gridIndicatorProj hh₁ hh₂ S (gridEllipticOp hh₁ hh₂ k c w)) p = 0 := by
  rw [SimpleGraph.weightedL2_apply_sub, gridIndicatorProj_apply]
  have hnot_in : p ∉ interfaceInnerNodes S := fun h ↦ hp (Finset.mem_union_left _ h)
  have hnot_nb : p ∉ nearBorderNodes S := fun h ↦ hp (Finset.mem_union_right _ h)
  by_cases hpS : p ∈ S
  · simp only [hpS, ↓reduceIte, sub_eq_zero]
    refine gridEllipticOp_eq_of_eq_on_halo hh₁ hh₂ k c ({p} : Finset (Fin N₁ × Fin N₂)) ?_
      (Finset.mem_singleton_self p)
    intro q hq
    rcases Finset.mem_union.mp hq with hqp | hqnb
    · rw [Finset.mem_singleton.mp hqp]; simp [hpS]
    · obtain ⟨_, r, hr, hrq⟩ := (mem_nearBorderNodes_iff {p} q).mp hqnb
      rw [Finset.mem_singleton.mp hr] at hrq
      have hqS : q ∈ S := by
        by_contra hqnot
        exact hnot_in ((mem_interfaceInnerNodes_iff S p).mpr ⟨hpS, q, hqnot, hrq⟩)
      simp [hqS]
  · simp only [hpS, ↓reduceIte, sub_zero]
    have hzero := gridEllipticOp_eq_of_eq_on_halo hh₁ hh₂ k c ({p} : Finset (Fin N₁ × Fin N₂))
      (u := gridIndicatorProj hh₁ hh₂ S w) (v := 0) ?_ (Finset.mem_singleton_self p)
    · simpa [map_zero] using hzero
    · intro q hq
      rcases Finset.mem_union.mp hq with hqp | hqnb
      · rw [Finset.mem_singleton.mp hqp]; simp [hpS]
      · obtain ⟨_, r, hr, hrq⟩ := (mem_nearBorderNodes_iff {p} q).mp hqnb
        rw [Finset.mem_singleton.mp hr] at hrq
        have hqnot : q ∉ S := fun hqS ↦
          hnot_nb ((mem_nearBorderNodes_iff S p).mpr ⟨hpS, q, hqS, isGridNeighbor_symm hrq⟩)
        simp [hqnot]

/-- Exact pointwise bound for the commutator $A (P_S w) - P_S (A w)$: the reaction term $c(x)$
cancels identically at every node, and each of the four stencil faces contributes at most
$(k_2 / h_d^2) \|w\|_\infty$, giving
$|(A (P_S w) - P_S (A w))(p)| \le 2 k_2 (1 / h_1^2 + 1 / h_2^2) \|w\|_\infty$. -/
theorem abs_gridEllipticOp_commutator_apply_le [NeZero N₁] [NeZero N₂] {h₁ h₂ l₁ l₂ k₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₂ : 0 ≤ k₂) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, |k x| ≤ k₂)
    (S : Finset (Fin N₁ × Fin N₂)) (w : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (p : Fin N₁ × Fin N₂) :
    |(gridEllipticOp hh₁ hh₂ k c (gridIndicatorProj hh₁ hh₂ S w) -
        gridIndicatorProj hh₁ hh₂ S (gridEllipticOp hh₁ hh₂ k c w)) p| ≤
      2 * k₂ * (1 / h₁ ^ 2 + 1 / h₂ ^ 2) * gridMaxNorm w := by
  let ax : Fin (N₁ - 1) → ℝ := fun r ↦ (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ r p.2)
  let ay : Fin (N₂ - 1) → ℝ := fun r ↦ (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ p.1 r)
  let Sx : Finset (Fin N₁) := Finset.univ.filter fun i ↦ (i, p.2) ∈ S
  let Sy : Finset (Fin N₂) := Finset.univ.filter fun j ↦ (p.1, j) ∈ S
  have hSx : ∀ i : Fin N₁, i ∈ Sx ↔ (i, p.2) ∈ S := fun i ↦ by simp [Sx]
  have hSy : ∀ j : Fin N₂, j ∈ Sy ↔ (p.1, j) ∈ S := fun j ↦ by simp [Sy]
  have hx := dirOp_comm_bound (a := ax) (α := k₂ * (1 / h₁ ^ 2)) (M := gridMaxNorm w)
    (by positivity) (gridMaxNorm_nonneg w)
    (fun r ↦ by
      dsimp only [ax]; rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / h₁ ^ 2), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hk _ (faceMidX_mem_rectDomain_of_mul_eq hh₁ hh₂ hl₁ hl₂ r p.2)) (by positivity))
    (S := Sx) (u := fun i ↦ w (i, p.2)) (fun i ↦ abs_apply_le_gridMaxNorm w (i, p.2)) p.1
  have hy := dirOp_comm_bound (a := ay) (α := k₂ * (1 / h₂ ^ 2)) (M := gridMaxNorm w)
    (by positivity) (gridMaxNorm_nonneg w)
    (fun r ↦ by
      dsimp only [ay]; rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / h₂ ^ 2), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hk _ (faceMidY_mem_rectDomain_of_mul_eq hh₁ hh₂ hl₁ hl₂ p.1 r)) (by positivity))
    (S := Sy) (u := fun j ↦ w (p.1, j)) (fun j ↦ abs_apply_le_gridMaxNorm w (p.1, j)) p.2
  have hsplit :
      (gridEllipticOp hh₁ hh₂ k c (gridIndicatorProj hh₁ hh₂ S w) -
          gridIndicatorProj hh₁ hh₂ S (gridEllipticOp hh₁ hh₂ k c w)) p =
        (dirFlux1D ax (fun j ↦ if j ∈ Sx then w (j, p.2) else 0) p.1 -
          if p.1 ∈ Sx then dirFlux1D ax (fun j ↦ w (j, p.2)) p.1 else 0) +
        (dirFlux1D ay (fun j ↦ if j ∈ Sy then w (p.1, j) else 0) p.2 -
          if p.2 ∈ Sy then dirFlux1D ay (fun j ↦ w (p.1, j)) p.2 else 0) := by
    rw [SimpleGraph.weightedL2_apply_sub, gridIndicatorProj_apply, gridEllipticOp_apply,
      gridEllipticOp_apply, gridDirOpXFun_def, gridDirOpXFun_def, gridDirOpYFun_def,
      gridDirOpYFun_def]
    simp only [dirFlux1D, ax, ay, hSx, hSy, Prod.mk.eta, gridIndicatorProj_apply]
    by_cases hpS : p ∈ S <;> simp only [hpS, ↓reduceIte] <;> ring
  rw [hsplit]
  linarith [abs_add_le
    (dirFlux1D ax (fun j ↦ if j ∈ Sx then w (j, p.2) else 0) p.1 -
      if p.1 ∈ Sx then dirFlux1D ax (fun j ↦ w (j, p.2)) p.1 else 0)
    (dirFlux1D ay (fun j ↦ if j ∈ Sy then w (p.1, j) else 0) p.2 -
      if p.2 ∈ Sy then dirFlux1D ay (fun j ↦ w (p.1, j)) p.2 else 0),
    show 2 * k₂ * (1 / h₁ ^ 2 + 1 / h₂ ^ 2) * gridMaxNorm w =
      2 * (k₂ * (1 / h₁ ^ 2)) * gridMaxNorm w + 2 * (k₂ * (1 / h₂ ^ 2)) * gridMaxNorm w by ring]

/-- Weighted $L^2$ commutator norm bound
$\|A (P_S w) - P_S (A w)\| \le 2 k_2 (1/h_1^2 + 1/h_2^2)
\sqrt{|\mathrm{interfaceZone}(S)| h_1 h_2}\, \|w\|_\infty$. -/
theorem norm_gridEllipticOp_commutator_le [NeZero N₁] [NeZero N₂] {h₁ h₂ l₁ l₂ k₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₂ : 0 ≤ k₂) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, |k x| ≤ k₂)
    (S : Finset (Fin N₁ × Fin N₂)) (w : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ‖gridEllipticOp hh₁ hh₂ k c (gridIndicatorProj hh₁ hh₂ S w) -
        gridIndicatorProj hh₁ hh₂ S (gridEllipticOp hh₁ hh₂ k c w)‖ ≤
      2 * k₂ * (1 / h₁ ^ 2 + 1 / h₂ ^ 2) *
        Real.sqrt (((interfaceZone S).card : ℝ) * (h₁ * h₂)) * gridMaxNorm w := by
  let C : ℝ := 2 * k₂ * (1 / h₁ ^ 2 + 1 / h₂ ^ 2) * gridMaxNorm w
  have hC : 0 ≤ C := mul_nonneg (by positivity) (gridMaxNorm_nonneg w)
  have hprod : 0 ≤ h₁ * h₂ := (mul_pos hh₁ hh₂).le
  have harea : 0 ≤ ((interfaceZone S).card : ℝ) * (h₁ * h₂) :=
    mul_nonneg (Nat.cast_nonneg _) hprod
  let d := gridEllipticOp hh₁ hh₂ k c (gridIndicatorProj hh₁ hh₂ S w) -
    gridIndicatorProj hh₁ hh₂ S (gridEllipticOp hh₁ hh₂ k c w)
  have hsq : ‖d‖ ^ 2 ≤ (C * Real.sqrt (((interfaceZone S).card : ℝ) * (h₁ * h₂))) ^ 2 := by
    rw [gridH_norm_sq_eq_sum]
    have hrestrict :
        ∑ x : Fin N₁ × Fin N₂, d x ^ 2 * (h₁ * h₂) =
          ∑ x ∈ interfaceZone S, d x ^ 2 * (h₁ * h₂) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ x ∈ interfaceZone S)]
      have hzero :
          ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ interfaceZone S), d x ^ 2 * (h₁ * h₂) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hnot := (Finset.mem_filter.mp hx).2
        rw [gridEllipticOp_commutator_eq_zero_of_not_mem hh₁ hh₂ k c S w hnot]
        ring
      rw [hzero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hrestrict]
    have hle : ∑ x ∈ interfaceZone S, d x ^ 2 * (h₁ * h₂) ≤
        ∑ _x ∈ interfaceZone S, C ^ 2 * (h₁ * h₂) := by
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right ?_ hprod
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_gridEllipticOp_commutator_apply_le hh₁ hh₂ hl₁ hl₂ hk₂ hk S w x) 2
    refine hle.trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_pow C (Real.sqrt _), Real.sq_sqrt harea]
    ring
  have hrhs_nonneg : 0 ≤ C * Real.sqrt (((interfaceZone S).card : ℝ) * (h₁ * h₂)) :=
    mul_nonneg hC (Real.sqrt_nonneg _)
  have hle_norm : ‖d‖ ≤ C * Real.sqrt (((interfaceZone S).card : ℝ) * (h₁ * h₂)) :=
    (sq_le_sq₀ (norm_nonneg d) hrhs_nonneg).mp hsq
  calc ‖d‖ ≤ C * Real.sqrt (((interfaceZone S).card : ℝ) * (h₁ * h₂)) := hle_norm
    _ = 2 * k₂ * (1 / h₁ ^ 2 + 1 / h₂ ^ 2) *
          Real.sqrt (((interfaceZone S).card : ℝ) * (h₁ * h₂)) * gridMaxNorm w := by
        dsimp only [C]; ring

/-- Universal non-overlapping subdomain projection bound: for every grid function `w`,
$\|A (R_\alpha^* R_\alpha w)\| \le \|A w\| + 2 k_2 (1/h_1^2 + 1/h_2^2)
\sqrt{|\mathrm{interfaceZone}(\omega_\alpha)| h_1 h_2}\, \|w\|_\infty$. -/
theorem norm_gridEllipticOp_proj_le [NeZero N₁] [NeZero N₂] {p : ℕ}
    {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)} (hcov : IsNonOverlappingCover ω_sub)
    {h₁ h₂ l₁ l₂ k₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₂ : 0 ≤ k₂) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, |k x| ≤ k₂)
    (α : Fin p) (w : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ‖gridEllipticOp hh₁ hh₂ k c
        ((subdomainRestrict ω_sub hh₁ hh₂ α).adjoint
          (subdomainRestrict ω_sub hh₁ hh₂ α w))‖ ≤
      ‖gridEllipticOp hh₁ hh₂ k c w‖ +
        2 * k₂ * (1 / h₁ ^ 2 + 1 / h₂ ^ 2) *
          Real.sqrt (((interfaceZone (ω_sub α)).card : ℝ) * (h₁ * h₂)) * gridMaxNorm w := by
  rw [subdomainProj_eq_gridIndicatorProj hcov hh₁ hh₂ α w]
  let A := gridEllipticOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c
  let P := gridIndicatorProj (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ (ω_sub α)
  have htri : ‖A (P w)‖ ≤ ‖P (A w)‖ + ‖A (P w) - P (A w)‖ := by
    have heq : A (P w) = P (A w) + (A (P w) - P (A w)) := by abel
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  exact htri.trans (add_le_add (norm_gridIndicatorProj_le hh₁ hh₂ (ω_sub α) (A w))
    (norm_gridEllipticOp_commutator_le hh₁ hh₂ hl₁ hl₂ hk₂ hk (ω_sub α) w))

/-- Summed diagonal-block truncation norm estimate on lifted states
`‖diagBlockOp R A (S^* w)‖` for non-overlapping covers. -/
theorem norm_diagBlockOp_subdomain_le [NeZero N₁] [NeZero N₂] {p : ℕ}
    {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)} (hcov : IsNonOverlappingCover ω_sub)
    {h₁ h₂ l₁ l₂ k₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₂ : 0 ≤ k₂) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, |k x| ≤ k₂)
    (w : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ‖diagBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c)
        ((frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)).adjoint w)‖ ≤
      (p : ℝ) * ‖gridEllipticOp hh₁ hh₂ k c w‖ +
        2 * k₂ * (1 / h₁ ^ 2 + 1 / h₂ ^ 2) *
          (∑ α : Fin p, Real.sqrt (((interfaceZone (ω_sub α)).card : ℝ) * (h₁ * h₂))) *
          gridMaxNorm w := by
  have hdiag := norm_diagBlockOp_adjoint_le
    (isTightFrame_subdomainRestrict hcov.1 hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c) w
  have hsum_le :
      ∑ α : Fin p,
          ‖gridEllipticOp hh₁ hh₂ k c
            ((subdomainRestrict ω_sub hh₁ hh₂ α).adjoint
              (subdomainRestrict ω_sub hh₁ hh₂ α w))‖ ≤
        ∑ α : Fin p,
          (‖gridEllipticOp hh₁ hh₂ k c w‖ +
            2 * k₂ * (1 / h₁ ^ 2 + 1 / h₂ ^ 2) *
              Real.sqrt (((interfaceZone (ω_sub α)).card : ℝ) * (h₁ * h₂)) *
              gridMaxNorm w) :=
    Finset.sum_le_sum fun α _ ↦
      norm_gridEllipticOp_proj_le hcov hh₁ hh₂ hl₁ hl₂ hk₂ hk α w
  refine hdiag.trans (hsum_le.trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum]

/-- Asymptotic $O(h^{-3/2})$ interface jump scaling on a square mesh ($h_1 = h_2 = h_0$,
$h = \sqrt{h_1^2 + h_2^2} = \sqrt{2} h_0$) when the interface cardinality satisfies the perimeter
bound `|interfaceZone (ω_sub α)| ≤ C_bdry / h₀`. -/
theorem interface_factor_le_rpow_neg_three_halves {h₀ h k₂ C_bdry : ℝ} {K : ℕ}
    (hh₀ : 0 < h₀) (hh : h = Real.sqrt (h₀ ^ 2 + h₀ ^ 2))
    (hk₂ : 0 ≤ k₂) (hC : 0 ≤ C_bdry) (hK : (K : ℝ) ≤ C_bdry / h₀) :
    2 * k₂ * (1 / h₀ ^ 2 + 1 / h₀ ^ 2) * Real.sqrt ((K : ℝ) * (h₀ * h₀)) ≤
      4 * (2 : ℝ) ^ (3 / 4 : ℝ) * k₂ * Real.sqrt C_bdry * h ^ (-(3 / 2 : ℝ)) := by
  have hh_eq : h = Real.sqrt 2 * h₀ := by
    rw [hh, show h₀ ^ 2 + h₀ ^ 2 = 2 * h₀ ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hh₀.le]
  have hK_mul : (K : ℝ) * (h₀ * h₀) ≤ C_bdry * h₀ := by
    calc (K : ℝ) * (h₀ * h₀) ≤ (C_bdry / h₀) * (h₀ * h₀) :=
          mul_le_mul_of_nonneg_right hK (mul_pos hh₀ hh₀).le
      _ = C_bdry * h₀ := by field_simp [hh₀.ne']
  have hsqrt : Real.sqrt ((K : ℝ) * (h₀ * h₀)) ≤ Real.sqrt C_bdry * Real.sqrt h₀ := by
    rw [← Real.sqrt_mul hC]; exact Real.sqrt_le_sqrt hK_mul
  have hrpow_eq : h₀ ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 4 : ℝ) * h ^ (-(3 / 2 : ℝ)) := by
    rw [hh_eq, Real.mul_rpow (Real.sqrt_nonneg 2) hh₀.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hstep : (1 / h₀ ^ 2 + 1 / h₀ ^ 2) * Real.sqrt h₀ = 2 * h₀ ^ (-(3 / 2 : ℝ)) := by
    rw [show (1 / h₀ ^ 2 + 1 / h₀ ^ 2) = 2 * (h₀ ^ (-2 : ℝ)) by
      rw [Real.rpow_neg hh₀.le, Real.rpow_two]; ring,
      Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hh₀]
    norm_num
  calc 2 * k₂ * (1 / h₀ ^ 2 + 1 / h₀ ^ 2) * Real.sqrt ((K : ℝ) * (h₀ * h₀))
      ≤ 2 * k₂ * (1 / h₀ ^ 2 + 1 / h₀ ^ 2) * (Real.sqrt C_bdry * Real.sqrt h₀) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = 2 * k₂ * Real.sqrt C_bdry * ((1 / h₀ ^ 2 + 1 / h₀ ^ 2) * Real.sqrt h₀) := by ring
    _ = 2 * k₂ * Real.sqrt C_bdry * (2 * h₀ ^ (-(3 / 2 : ℝ))) := by rw [hstep]
    _ = 4 * (2 : ℝ) ^ (3 / 4 : ℝ) * k₂ * Real.sqrt C_bdry * h ^ (-(3 / 2 : ℝ)) := by
        rw [hrpow_eq]; ring

/-- Iterated non-overlapping operator-projection bound for $A P_\alpha (A P_\beta w)$ entering the
alternating-triangular truncation analysis: combining `opNorm_gridEllipticOp_le` and
`norm_gridEllipticOp_proj_le` yields an $O(h^{-2}) \cdot (\|A w\| + O(h^{-3/2}) \|w\|_\infty) =
O(h^{-7/2}) \|w\|_\infty$ bound. -/
theorem norm_gridEllipticOp_proj_iterated_le [NeZero N₁] [NeZero N₂] {p : ℕ}
    {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)} (hcov : IsNonOverlappingCover ω_sub)
    {h₁ h₂ l₁ l₂ k₂ c₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₂ : 0 ≤ k₂) (hc₂ : 0 ≤ c₂) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, |k x| ≤ k₂) (hc : ∀ x ∈ rectDomain l₁ l₂, |c x| ≤ c₂)
    (α β : Fin p) (w : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ‖gridEllipticOp hh₁ hh₂ k c
        ((subdomainRestrict ω_sub hh₁ hh₂ α).adjoint
          (subdomainRestrict ω_sub hh₁ hh₂ α
            (gridEllipticOp hh₁ hh₂ k c
              ((subdomainRestrict ω_sub hh₁ hh₂ β).adjoint
                (subdomainRestrict ω_sub hh₁ hh₂ β w)))))‖ ≤
      (4 * k₂ / h₁ ^ 2 + 4 * k₂ / h₂ ^ 2 + c₂) *
        (‖gridEllipticOp hh₁ hh₂ k c w‖ +
          2 * k₂ * (1 / h₁ ^ 2 + 1 / h₂ ^ 2) *
            Real.sqrt (((interfaceZone (ω_sub β)).card : ℝ) * (h₁ * h₂)) *
            gridMaxNorm w) := by
  let u := gridEllipticOp hh₁ hh₂ k c
    ((subdomainRestrict ω_sub hh₁ hh₂ β).adjoint (subdomainRestrict ω_sub hh₁ hh₂ β w))
  have h1 := norm_gridEllipticOp_apply_le hh₁ hh₂ hl₁ hl₂ hk₂ hc₂ hk hc
    ((subdomainRestrict ω_sub hh₁ hh₂ α).adjoint (subdomainRestrict ω_sub hh₁ hh₂ α u))
  have h2 : ‖(subdomainRestrict ω_sub hh₁ hh₂ α).adjoint
      (subdomainRestrict ω_sub hh₁ hh₂ α u)‖ ≤ ‖u‖ := by
    rw [subdomainProj_eq_gridIndicatorProj hcov]
    exact norm_gridIndicatorProj_le hh₁ hh₂ (ω_sub α) u
  have h3 := norm_gridEllipticOp_proj_le (c := c) hcov hh₁ hh₂ hl₁ hl₂ hk₂ hk β w
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))

private lemma checkerboard_1d_eval {N : ℕ} (h₀ : ℝ) (s : ℝ) (i : Fin N) :
    -(if i.1 + 1 < N then
        (1 / h₀ ^ 2) * (s * (-1 : ℝ) ^ (i.1 + 1) - s * (-1 : ℝ) ^ i.1) else 0) +
      (if 0 < i.1 then
        (1 / h₀ ^ 2) * (s * (-1 : ℝ) ^ i.1 - s * (-1 : ℝ) ^ (i.1 - 1)) else 0) +
      (1 / 2 : ℝ) * (s * (-1 : ℝ) ^ i.1) =
      ((if i.1 + 1 < N then 2 / h₀ ^ 2 else 0) +
        (if 0 < i.1 then 2 / h₀ ^ 2 else 0) + (1 / 2 : ℝ)) * (s * (-1 : ℝ) ^ i.1) := by
  have hhi_eq :
      (if i.1 + 1 < N then
          (1 / h₀ ^ 2) * (s * (-1 : ℝ) ^ (i.1 + 1) - s * (-1 : ℝ) ^ i.1) else 0) =
        -(if i.1 + 1 < N then 2 / h₀ ^ 2 else 0) * (s * (-1 : ℝ) ^ i.1) := by
    split_ifs <;> [rw [pow_succ]; skip] <;> ring
  have hlo_eq :
      (if 0 < i.1 then
          (1 / h₀ ^ 2) * (s * (-1 : ℝ) ^ i.1 - s * (-1 : ℝ) ^ (i.1 - 1)) else 0) =
        (if 0 < i.1 then 2 / h₀ ^ 2 else 0) * (s * (-1 : ℝ) ^ i.1) := by
    split_ifs with hlo
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hlo)
      rw [hk, Nat.succ_sub_one, Nat.succ_eq_add_one, pow_succ]; ring
    · ring
  rw [hhi_eq, hlo_eq]; ring

/-- **Checkerboard counterexample showing necessity of the smoothness term `‖A w‖`**: for any
square grid with $N \ge 2$ ($h_1 = h_2 = 1 / N$), $k = c = 1$, and the trivial single-subdomain
non-overlapping cover $\omega_0 = \omega$ ($p = 1$, where $P_0 = I$ and `interfaceZone` is empty),
the checkerboard mode $w(i, j) = (-1)^{i+j}$ satisfies $\|w\|_\infty = 1$ yet
$\|A (P_0 w)\| \ge 4 N^2 = 4 h_0^{-2} \|w\|_\infty$, refuting any $O(h^{-3/2}) \|w\|_\infty$ upper
bound without controlling $\|A w\|$. -/
theorem exists_checkerboard_norm_A_proj_lower_bound {N : ℕ} (hN : 2 ≤ N) :
    let h₀ : ℝ := 1 / (N : ℝ)
    let hh₀ : 0 < h₀ := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      positivity
    let ω_sub : Fin 1 → Finset (Fin N × Fin N) := fun _ ↦ Finset.univ
    ∃ w : GridH N N h₀ h₀ hh₀ hh₀,
      (∀ p : Fin N × Fin N, |w p| = 1) ∧
      IsNonOverlappingCover ω_sub ∧
      (4 / h₀ ^ 2) * 1 ≤
        ‖gridEllipticOp hh₀ hh₀ (fun _ ↦ 1) (fun _ ↦ 1)
          ((subdomainRestrict ω_sub hh₀ hh₀ 0).adjoint
            (subdomainRestrict ω_sub hh₀ hh₀ 0 w))‖ := by
  intro h₀ hh₀ ω_sub
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let sgn : Fin N × Fin N → ℝ := fun p ↦ (-1 : ℝ) ^ p.1.1 * (-1 : ℝ) ^ p.2.1
  let w : GridH N N h₀ h₀ hh₀ hh₀ := gridFunOf hh₀ hh₀ sgn
  have hw_apply : ∀ q : Fin N × Fin N, w q = sgn q := fun q ↦ gridFunOf_apply hh₀ hh₀ sgn q
  have hcov : IsNonOverlappingCover ω_sub :=
    ⟨fun x ↦ ⟨0, Finset.mem_univ x⟩, fun α β hne ↦ absurd (Subsingleton.elim α β) hne⟩
  have habs : ∀ p : Fin N × Fin N, |w p| = 1 := fun p ↦ by rw [hw_apply]; simp [sgn]
  have hPw :
      (subdomainRestrict ω_sub hh₀ hh₀ 0).adjoint (subdomainRestrict ω_sub hh₀ hh₀ 0 w) = w :=
    gridH_ext fun x ↦ by rw [subdomainProj_apply_of_nonOverlapping hcov]; simp [ω_sub]
  have hpt : ∀ p : Fin N × Fin N,
      4 / h₀ ^ 2 ≤ |gridEllipticOp hh₀ hh₀ (fun _ ↦ 1) (fun _ ↦ 1) w p| := by
    intro p
    have hx_val :
        gridDirOpXFun h₀ h₀ (fun _ ↦ 1) (fun _ ↦ 1) w p =
          ((if p.1.1 + 1 < N then 2 / h₀ ^ 2 else 0) +
            (if 0 < p.1.1 then 2 / h₀ ^ 2 else 0) + (1 / 2 : ℝ)) * sgn p := by
      rw [gridDirOpXFun_def]; simp only [hw_apply, mul_one, sgn]
      simpa [mul_comm] using checkerboard_1d_eval h₀ ((-1 : ℝ) ^ p.2.1) p.1
    have hy_val :
        gridDirOpYFun h₀ h₀ (fun _ ↦ 1) (fun _ ↦ 1) w p =
          ((if p.2.1 + 1 < N then 2 / h₀ ^ 2 else 0) +
            (if 0 < p.2.1 then 2 / h₀ ^ 2 else 0) + (1 / 2 : ℝ)) * sgn p := by
      rw [gridDirOpYFun_def]; simp only [hw_apply, mul_one, sgn]
      exact checkerboard_1d_eval h₀ ((-1 : ℝ) ^ p.1.1) p.2
    have hcx : 2 / h₀ ^ 2 ≤
        (if p.1.1 + 1 < N then 2 / h₀ ^ 2 else 0) + (if 0 < p.1.1 then 2 / h₀ ^ 2 else 0) := by
      have hp1 := p.1.2
      split_ifs <;> first | omega | linarith [show (0 : ℝ) ≤ 2 / h₀ ^ 2 by positivity]
    have hcy : 2 / h₀ ^ 2 ≤
        (if p.2.1 + 1 < N then 2 / h₀ ^ 2 else 0) + (if 0 < p.2.1 then 2 / h₀ ^ 2 else 0) := by
      have hp2 := p.2.2
      split_ifs <;> first | omega | linarith [show (0 : ℝ) ≤ 2 / h₀ ^ 2 by positivity]
    rw [gridEllipticOp_apply, hx_val, hy_val, ← add_mul, abs_mul,
      show |sgn p| = 1 by simp [sgn], mul_one, abs_of_nonneg (by positivity)]
    have h24 : 2 / h₀ ^ 2 + 2 / h₀ ^ 2 = 4 / h₀ ^ 2 := by ring
    linarith
  refine ⟨w, habs, hcov, ?_⟩
  rw [hPw, mul_one]
  have hsq : (4 / h₀ ^ 2) ^ 2 ≤ ‖gridEllipticOp hh₀ hh₀ (fun _ ↦ 1) (fun _ ↦ 1) w‖ ^ 2 := by
    rw [gridH_norm_sq_eq_sum]
    have hsum :
        ∑ _p : Fin N × Fin N, (4 / h₀ ^ 2) ^ 2 * (h₀ * h₀) ≤
          ∑ p : Fin N × Fin N,
            (gridEllipticOp hh₀ hh₀ (fun _ ↦ 1) (fun _ ↦ 1) w p) ^ 2 * (h₀ * h₀) := by
      refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_ (mul_pos hh₀ hh₀).le
      rw [← sq_abs (gridEllipticOp hh₀ hh₀ (fun _ ↦ 1) (fun _ ↦ 1) w p)]
      exact pow_le_pow_left₀ (by positivity) (hpt p) 2
    have hlhs : ∑ _p : Fin N × Fin N, (4 / h₀ ^ 2) ^ 2 * (h₀ * h₀) = (4 / h₀ ^ 2) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      dsimp only [h₀]; field_simp [hNpos.ne']
    rwa [hlhs] at hsum
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq

end StencilLocality

end Papers.arxiv_2206_12143
