module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "A Dynamic
   Observer for a Class of Infinite-Dimensional Vibrating Flexible Structures",
   arXiv:2211.01918, https://arxiv.org/abs/2211.01918, DOI:
   https://doi.org/10.23919/ECC57647.2023.10178223. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Duhamel
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.LinearAlgebra.LinearPMap.Shift

/-!
# Infinite-Dimensional Hamiltonian Control System and Luenberger Observer Dynamics

This module formalizes the state-space operators, Lumer–Phillips contraction semigroup generation,
explicit modal rotation group representation, Luenberger observer design, Duhamel mild/classical
solution decoupling, and energy dissipation laws for infinite-dimensional vibrating flexible
structures under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_01918.SeqL2`, `Papers.arxiv_2211_01918.StateSpace`,
  `Papers.arxiv_2211_01918.mkState`, `Papers.arxiv_2211_01918.stateXi`,
  `Papers.arxiv_2211_01918.stateEta`: modal Hilbert space `H = ℓ²(ℕ, ℝ) × ℓ²(ℕ, ℝ)`.
* `Papers.arxiv_2211_01918.hamiltonianDomain`, `Papers.arxiv_2211_01918.hamiltonianOperator`,
  `Papers.arxiv_2211_01918.inputSuboperator`, `Papers.arxiv_2211_01918.inputOperator`,
  `Papers.arxiv_2211_01918.outputSuboperator`, `Papers.arxiv_2211_01918.outputOperator`:
  unbounded skew-symmetric generator `A` and bounded finite-rank operators `B_1, B, C_1, C`.
* `Papers.arxiv_2211_01918.IsStrictlyIncreasingPositive`,
  `Papers.arxiv_2211_01918.hamiltonianInverse`,
  `Papers.arxiv_2211_01918.hamiltonianResolventOp`,
  `Papers.arxiv_2211_01918.isMDissipative_hamiltonianOperator`,
  `Papers.arxiv_2211_01918.hamiltonianOperator_generation_and_inverse`,
  `Papers.arxiv_2211_01918.hamiltonianGroupOp`, `Papers.arxiv_2211_01918.hamiltonianSemigroup`,
  `Papers.arxiv_2211_01918.hamiltonianSemigroup_generator`: Assumption 1, Lemma 1, bounded `A⁻¹`,
  resolvent `(I - λ A)⁻¹`, and explicit modal-rotation contraction semigroup `{e^{tA}}_{t ≥ 0}`.
* `Papers.arxiv_2211_01918.observerGainSuboperator`,
  `Papers.arxiv_2211_01918.observerGainOperator`, `Papers.arxiv_2211_01918.errorOperator`,
  `Papers.arxiv_2211_01918.inner_errorOperator_self`,
  `Papers.arxiv_2211_01918.isMDissipative_errorOperator`,
  `Papers.arxiv_2211_01918.errorContractionSemigroup`,
  `Papers.arxiv_2211_01918.errorSemigroup`: Luenberger observer gain `F`, error generator
  `A - F C`, Lyapunov inner-product identity, and error contraction semigroup.
* `Papers.arxiv_2211_01918.IsPlantMildSolution`,
  `Papers.arxiv_2211_01918.IsPlantClassicalSolution`,
  `Papers.arxiv_2211_01918.IsObserverMildSolution`,
  `Papers.arxiv_2211_01918.IsObserverClassicalSolution`,
  `Papers.arxiv_2211_01918.IsErrorMildSolution`,
  `Papers.arxiv_2211_01918.IsErrorClassicalSolution`,
  `Papers.arxiv_2211_01918.plant_sub_observer_eq_errorSemigroup`,
  `Papers.arxiv_2211_01918.tendsto_plant_sub_observer_iff_error`: control-independent error
  decoupling and asymptotic convergence equivalence.
* `Papers.arxiv_2211_01918.hasDerivWithinAt_norm_sq_errorSemigroup`,
  `Papers.arxiv_2211_01918.norm_sq_sub_errorSemigroup_eq_integral`,
  `Papers.arxiv_2211_01918.outputOperator_errorSemigroup_eq_zero_of_norm_eq`,
  `Papers.arxiv_2211_01918.errorSemigroup_eq_hamiltonianSemigroup_of_norm_eq`: differential and
  integrated energy dissipation laws on `StateSpace` and constant-norm orbit reduction to `ker C`.

## Source correspondence

* `root.tex`, Section II (`\label{sec_Hamiltonian}`, lines 128–239):
  `\label{linsys}`,
  `\label{dissip}` (using `0`-based `j : ℕ` for the paper's `1`-based `j = 1, 2, …`).
* `root.tex`, Section III (`\label{sec_observer}`, lines 241–291):
  `\label{observer}`, `\label{error}`.

## Formalization Notes

None for Sections II and III.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2211_01918

/-! ### 1. State, Input, and Output Hilbert Spaces -/

/-- Real square-summable modal sequence space `ℓ²(ℕ, ℝ)`. -/
abbrev SeqL2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Product state Hilbert space `H = ℓ²(ℕ, ℝ) × ℓ²(ℕ, ℝ)` with the `L²` product inner product. -/
abbrev StateSpace : Type := WithLp 2 (SeqL2 × SeqL2)

/-- Constructs a state vector `(ξ, η)` in `StateSpace`. -/
def mkState (ξ η : SeqL2) : StateSpace := WithLp.toLp 2 (ξ, η)
/-- Extracts the first modal sequence `ξ` from `z : StateSpace`. -/
def stateXi (z : StateSpace) : SeqL2 := (WithLp.ofLp z).1
/-- Extracts the second modal sequence `η` from `z : StateSpace`. -/
def stateEta (z : StateSpace) : SeqL2 := (WithLp.ofLp z).2

theorem mkState_def (ξ η : SeqL2) : mkState ξ η = WithLp.toLp 2 (ξ, η) := rfl
theorem stateXi_def (z : StateSpace) : stateXi z = (WithLp.ofLp z).1 := rfl
theorem stateEta_def (z : StateSpace) : stateEta z = (WithLp.ofLp z).2 := rfl
@[simp, grind =] theorem stateXi_mkState (ξ η : SeqL2) : stateXi (mkState ξ η) = ξ := rfl
@[simp, grind =] theorem stateEta_mkState (ξ η : SeqL2) : stateEta (mkState ξ η) = η := rfl
@[simp] theorem mkState_stateXi_stateEta (z : StateSpace) :
    mkState (stateXi z) (stateEta z) = z := rfl

@[ext] theorem stateSpace_ext {z w : StateSpace} (hξ : stateXi z = stateXi w)
    (hη : stateEta z = stateEta w) : z = w :=
  WithLp.ofLp_injective 2 (Prod.ext hξ hη)

/-- Coordinatewise extensionality of `StateSpace`. -/
theorem stateSpace_coord_ext {z w : StateSpace}
    (hξ : ∀ j : ℕ, stateXi z j = stateXi w j) (hη : ∀ j : ℕ, stateEta z j = stateEta w j) :
    z = w := stateSpace_ext (lp.ext (funext hξ)) (lp.ext (funext hη))

@[simp] theorem stateXi_zero : stateXi 0 = 0 := rfl
@[simp] theorem stateEta_zero : stateEta 0 = 0 := rfl
@[simp] theorem mkState_zero_zero : mkState 0 0 = 0 := rfl
@[simp] theorem stateXi_add (z w : StateSpace) : stateXi (z + w) = stateXi z + stateXi w := rfl
@[simp] theorem stateEta_add (z w : StateSpace) : stateEta (z + w) = stateEta z + stateEta w := rfl
@[simp] theorem stateXi_sub (z w : StateSpace) : stateXi (z - w) = stateXi z - stateXi w := rfl
@[simp] theorem stateEta_sub (z w : StateSpace) : stateEta (z - w) = stateEta z - stateEta w := rfl
@[simp] theorem stateXi_neg (z : StateSpace) : stateXi (-z) = -stateXi z := rfl
@[simp] theorem stateEta_neg (z : StateSpace) : stateEta (-z) = -stateEta z := rfl
@[simp] theorem stateXi_smul (c : ℝ) (z : StateSpace) : stateXi (c • z) = c • stateXi z := rfl
@[simp] theorem stateEta_smul (c : ℝ) (z : StateSpace) : stateEta (c • z) = c • stateEta z := rfl

/-- Continuous projection `StateSpace →L[ℝ] SeqL2` onto `stateXi`. -/
def stateXiCLM : StateSpace →L[ℝ] SeqL2 := WithLp.fstL 2 ℝ SeqL2 SeqL2
/-- Continuous projection `StateSpace →L[ℝ] SeqL2` onto `stateEta`. -/
def stateEtaCLM : StateSpace →L[ℝ] SeqL2 := WithLp.sndL 2 ℝ SeqL2 SeqL2
/-- Continuous embedding `SeqL2 →L[ℝ] StateSpace` into the first component. -/
def mkStateFstCLM : SeqL2 →L[ℝ] StateSpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ SeqL2 SeqL2)
/-- Continuous embedding `SeqL2 →L[ℝ] StateSpace` into the second component. -/
def mkStateSndCLM : SeqL2 →L[ℝ] StateSpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ SeqL2 SeqL2)

@[simp] theorem stateXiCLM_apply (z : StateSpace) : stateXiCLM z = stateXi z := rfl
@[simp] theorem stateEtaCLM_apply (z : StateSpace) : stateEtaCLM z = stateEta z := rfl
@[simp] theorem mkStateFstCLM_apply (ξ : SeqL2) : mkStateFstCLM ξ = mkState ξ 0 := rfl
@[simp] theorem mkStateSndCLM_apply (η : SeqL2) : mkStateSndCLM η = mkState 0 η := rfl

/-- Bounded diagonal multiplication operator `ξ ↦ (j ↦ m j * ξ j)` on `SeqL2`. -/
def diagSeqOp (m : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hm : ∀ j : ℕ, |m j| ≤ K) : SeqL2 →L[ℝ] SeqL2 :=
  lp.mapCLM 2 (fun j ↦ m j • ContinuousLinearMap.id ℝ ℝ) hK fun j ↦ by
    simpa [norm_smul, Real.norm_eq_abs] using hm j

@[simp] theorem diagSeqOp_apply (m : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hm : ∀ j : ℕ, |m j| ≤ K)
    (ξ : SeqL2) (j : ℕ) : diagSeqOp m hK hm ξ j = m j * ξ j := rfl
theorem norm_diagSeqOp_le (m : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hm : ∀ j : ℕ, |m j| ≤ K) :
    ‖diagSeqOp m hK hm‖ ≤ K := lp.norm_mapCLM_le 2 _ hK _

/-- Bounded `2 × 2` block operator on `StateSpace`. -/
def blockStateOp (P Q R S : SeqL2 →L[ℝ] SeqL2) : StateSpace →L[ℝ] StateSpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).symm.toContinuousLinearMap.comp
    ((P.comp stateXiCLM + Q.comp stateEtaCLM).prod (R.comp stateXiCLM + S.comp stateEtaCLM))

@[simp] theorem stateXi_blockStateOp (P Q R S : SeqL2 →L[ℝ] SeqL2) (z : StateSpace) :
    stateXi (blockStateOp P Q R S z) = P (stateXi z) + Q (stateEta z) := rfl
@[simp] theorem stateEta_blockStateOp (P Q R S : SeqL2 →L[ℝ] SeqL2) (z : StateSpace) :
    stateEta (blockStateOp P Q R S z) = R (stateXi z) + S (stateEta z) := rfl

/-- Characterization of `Memℓp f 2` for real sequences `f : ℕ → ℝ` by square-summability. -/
theorem memℓp_two_iff_summable_sq {f : ℕ → ℝ} :
    Memℓp f 2 ↔ Summable (fun j : ℕ ↦ (f j) ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  exact summable_congr fun j ↦ by norm_cast; rw [Real.norm_eq_abs, sq_abs]

theorem summable_mul_seqL2 (ξ ξ' : SeqL2) : Summable (fun j : ℕ ↦ ξ j * ξ' j) :=
  (lp.summable_inner (𝕜 := ℝ) ξ ξ').congr fun j ↦ mul_comm (ξ' j) (ξ j)
theorem summable_sq_seqL2 (ξ : SeqL2) : Summable (fun j : ℕ ↦ (ξ j) ^ 2) :=
  memℓp_two_iff_summable_sq.mp (lp.memℓp ξ)
theorem inner_seqL2_eq_tsum (ξ ξ' : SeqL2) : ⟪ξ, ξ'⟫_ℝ = ∑' j : ℕ, ξ j * ξ' j := by
  rw [lp.inner_eq_tsum]; exact tsum_congr fun j ↦ mul_comm (ξ' j) (ξ j)
theorem norm_seqL2_sq (ξ : SeqL2) : ‖ξ‖ ^ 2 = ∑' j : ℕ, (ξ j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_seqL2_eq_tsum]; exact tsum_congr fun j ↦ (sq (ξ j)).symm
theorem summable_inner_stateSpace (z w : StateSpace) :
    Summable (fun j : ℕ ↦ stateXi z j * stateXi w j + stateEta z j * stateEta w j) :=
  (summable_mul_seqL2 (stateXi z) (stateXi w)).add (summable_mul_seqL2 (stateEta z) (stateEta w))
theorem inner_stateSpace_eq (z w : StateSpace) :
    ⟪z, w⟫_ℝ = ⟪stateXi z, stateXi w⟫_ℝ + ⟪stateEta z, stateEta w⟫_ℝ := WithLp.prod_inner_apply z w
theorem inner_stateSpace_eq_tsum (z w : StateSpace) :
    ⟪z, w⟫_ℝ = ∑' j : ℕ, (stateXi z j * stateXi w j + stateEta z j * stateEta w j) := by
  rw [inner_stateSpace_eq, inner_seqL2_eq_tsum, inner_seqL2_eq_tsum,
    ← (summable_mul_seqL2 _ _).tsum_add (summable_mul_seqL2 _ _)]
theorem inner_mkState (ξ η ξ' η' : SeqL2) :
    ⟪mkState ξ η, mkState ξ' η'⟫_ℝ = ∑' j : ℕ, (ξ j * ξ' j + η j * η' j) :=
  inner_stateSpace_eq_tsum (mkState ξ η) (mkState ξ' η')
theorem norm_stateSpace_sq (z : StateSpace) :
    ‖z‖ ^ 2 = ‖stateXi z‖ ^ 2 + ‖stateEta z‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 z
theorem norm_stateSpace_sq_eq_tsum (z : StateSpace) :
    ‖z‖ ^ 2 = ∑' j : ℕ, ((stateXi z j) ^ 2 + (stateEta z j) ^ 2) := by
  rw [norm_stateSpace_sq, norm_seqL2_sq, norm_seqL2_sq,
    ← (summable_sq_seqL2 (stateXi z)).tsum_add (summable_sq_seqL2 (stateEta z))]
theorem norm_mkState_sq (ξ η : SeqL2) : ‖mkState ξ η‖ ^ 2 = ∑' j : ℕ, ((ξ j) ^ 2 + (η j) ^ 2) :=
  norm_stateSpace_sq_eq_tsum (mkState ξ η)

/-! ### 2. System Operators `A`, `B`, and `C` -/

theorem summable_omega_sq_iff_memℓp (ω : ℕ → ℝ) (z : StateSpace) :
    Summable (fun j : ℕ ↦ (ω j) ^ 2 * ((stateXi z j) ^ 2 + (stateEta z j) ^ 2)) ↔
      Memℓp (fun j : ℕ ↦ ω j * stateXi z j) 2 ∧ Memℓp (fun j : ℕ ↦ ω j * stateEta z j) 2 := by
  rw [memℓp_two_iff_summable_sq, memℓp_two_iff_summable_sq]
  have hsplit : (fun j : ℕ ↦ (ω j) ^ 2 * ((stateXi z j) ^ 2 + (stateEta z j) ^ 2)) =
      fun j : ℕ ↦ (ω j * stateXi z j) ^ 2 + (ω j * stateEta z j) ^ 2 := by ext j; ring
  rw [hsplit]
  exact ⟨fun h ↦ ⟨h.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)),
    h.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun _ ↦ le_add_of_nonneg_left (sq_nonneg _))⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.add h₂⟩

private theorem seqL2_sum_apply {ι : Type*} (s : Finset ι) (f : ι → SeqL2) (j : ℕ) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j :=
  map_sum (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 j) f s

/-- Domain `D(A) = {z = (ξ, η) ∈ H | ∑' j, ω_j² (ξ_j² + η_j²) < ∞}` of `hamiltonianOperator ω`. -/
def hamiltonianDomain (ω : ℕ → ℝ) : Submodule ℝ StateSpace where
  carrier := {z : StateSpace |
    Summable (fun j : ℕ ↦ (ω j) ^ 2 * ((stateXi z j) ^ 2 + (stateEta z j) ^ 2))}
  zero_mem' := by change Summable _; simp
  add_mem' {z w} hz hw := by
    change Summable _ at hz hw ⊢; rw [summable_omega_sq_iff_memℓp] at hz hw ⊢
    exact ⟨by convert hz.1.add hw.1 using 1; ext j; simp [mul_add],
      by convert hz.2.add hw.2 using 1; ext j; simp [mul_add]⟩
  smul_mem' c {z} hz := by
    change Summable _ at hz ⊢; rw [summable_omega_sq_iff_memℓp] at hz ⊢
    exact ⟨by convert hz.1.const_smul c using 1; ext j; simp [mul_left_comm],
      by convert hz.2.const_smul c using 1; ext j; simp [mul_left_comm]⟩

theorem hamiltonianDomain_carrier (ω : ℕ → ℝ) : (hamiltonianDomain ω : Set StateSpace) =
    {z | Summable (fun j : ℕ ↦ (ω j) ^ 2 * ((stateXi z j) ^ 2 + (stateEta z j) ^ 2))} := rfl
@[simp, grind =] theorem mem_hamiltonianDomain_iff (ω : ℕ → ℝ) (z : StateSpace) :
    z ∈ hamiltonianDomain ω ↔
      Summable (fun j : ℕ ↦ (ω j) ^ 2 * ((stateXi z j) ^ 2 + (stateEta z j) ^ 2)) := Iff.rfl
theorem mem_hamiltonianDomain_iff_memℓp (ω : ℕ → ℝ) (z : StateSpace) :
    z ∈ hamiltonianDomain ω ↔
      Memℓp (fun j : ℕ ↦ ω j * stateXi z j) 2 ∧ Memℓp (fun j : ℕ ↦ ω j * stateEta z j) 2 :=
  summable_omega_sq_iff_memℓp ω z

/-- Unbounded Hamiltonian system operator `A : D(A) → H` mapping `(ξ, η)` to `(Ω η, -Ω ξ)`. -/
def hamiltonianOperator (ω : ℕ → ℝ) : StateSpace →ₗ.[ℝ] StateSpace where
  domain := hamiltonianDomain ω
  toFun :=
    { toFun z := mkState
        ⟨fun j ↦ ω j * stateEta z.1 j, ((mem_hamiltonianDomain_iff_memℓp ω z.1).mp z.2).2⟩
        (-⟨fun j ↦ ω j * stateXi z.1 j, ((mem_hamiltonianDomain_iff_memℓp ω z.1).mp z.2).1⟩)
      map_add' z w := stateSpace_coord_ext
        (fun j ↦ by
          change ω j * (stateEta z.1 j + stateEta w.1 j) =
            ω j * stateEta z.1 j + ω j * stateEta w.1 j; ring)
        (fun j ↦ by
          change -(ω j * (stateXi z.1 j + stateXi w.1 j)) =
            -(ω j * stateXi z.1 j) + -(ω j * stateXi w.1 j); ring)
      map_smul' c z := stateSpace_coord_ext
        (fun j ↦ by change ω j * (c * stateEta z.1 j) = c * (ω j * stateEta z.1 j); ring)
        (fun j ↦ by change -(ω j * (c * stateXi z.1 j)) = c * -(ω j * stateXi z.1 j); ring) }

@[simp] theorem hamiltonianOperator_domain (ω : ℕ → ℝ) :
    (hamiltonianOperator ω).domain = hamiltonianDomain ω := rfl
@[simp, grind =] theorem stateXi_hamiltonianOperator (ω : ℕ → ℝ)
    (z : (hamiltonianOperator ω).domain) (j : ℕ) :
    stateXi (hamiltonianOperator ω z) j = ω j * stateEta (z : StateSpace) j := rfl
@[simp, grind =] theorem stateEta_hamiltonianOperator (ω : ℕ → ℝ)
    (z : (hamiltonianOperator ω).domain) (j : ℕ) :
    stateEta (hamiltonianOperator ω z) j = -ω j * stateXi (z : StateSpace) j := by
  change -(ω j * stateXi (z : StateSpace) j) = _; ring

section InputOutputSection

variable {k r : ℕ} (b : ℕ → Fin (k + 1) → ℝ)
  (hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2))
  (c : Fin r → ℕ → ℝ) (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))

/-- The `i`-th column of a column-square-summable input matrix `b` as an element of `SeqL2`. -/
def colVec (i : Fin (k + 1)) : SeqL2 := ⟨fun j ↦ b j i, memℓp_two_iff_summable_sq.mpr (hb i)⟩
@[simp, grind =] theorem colVec_apply (i : Fin (k + 1)) (j : ℕ) : colVec b hb i j = b j i := rfl

/-- Bounded input suboperator `B₁ : ℝ^{k+1} → ℓ²` with coordinates `(B₁ u)_j = ∑ i, b_{ji} u_i`. -/
def inputSuboperator : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] SeqL2 :=
  ∑ i : Fin (k + 1), (EuclideanSpace.proj i).smulRight (colVec b hb i)
theorem inputSuboperator_def : inputSuboperator b hb =
    ∑ i : Fin (k + 1), (EuclideanSpace.proj i).smulRight (colVec b hb i) := rfl
@[simp, grind =] theorem inputSuboperator_apply (u : EuclideanSpace ℝ (Fin (k + 1))) (j : ℕ) :
    inputSuboperator b hb u j = ∑ i : Fin (k + 1), b j i * u i := by
  rw [inputSuboperator, sum_apply, seqL2_sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Bounded control input operator `B : ℝ^{k+1} → H` mapping `u` to `(0, B₁ u)`. -/
def inputOperator : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] StateSpace :=
  mkStateSndCLM.comp (inputSuboperator b hb)
theorem inputOperator_def :
    ⇑(inputOperator b hb) = fun u ↦ mkState 0 (inputSuboperator b hb u) := rfl
@[simp, grind =] theorem inputOperator_apply (u : EuclideanSpace ℝ (Fin (k + 1))) :
    inputOperator b hb u = mkState 0 (inputSuboperator b hb u) := rfl

/-- The `s`-th row of a row-square-summable output matrix `c` as an element of `SeqL2`. -/
def rowVec (s : Fin r) : SeqL2 := ⟨fun j ↦ c s j, memℓp_two_iff_summable_sq.mpr (hc s)⟩
@[simp, grind =] theorem rowVec_apply (s : Fin r) (j : ℕ) : rowVec c hc s j = c s j := rfl
theorem summable_rowVec_mul (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (s : Fin r) (ξ : SeqL2) : Summable (fun j : ℕ ↦ c s j * ξ j) :=
  summable_mul_seqL2 (rowVec c hc s) ξ

/-- Bounded output suboperator `C₁ : ℓ² → ℝ^r` with `(C₁ ξ)_s = ∑' j, c_{sj} ξ_j`. -/
def outputSuboperator : SeqL2 →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun s : Fin r ↦ innerSL ℝ (rowVec c hc s))
theorem outputSuboperator_def : outputSuboperator c hc =
    (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun s : Fin r ↦ innerSL ℝ (rowVec c hc s)) := rfl
theorem outputSuboperator_apply_eq_inner (ξ : SeqL2) (s : Fin r) :
    outputSuboperator c hc ξ s = ⟪rowVec c hc s, ξ⟫_ℝ := rfl
@[simp, grind =] theorem outputSuboperator_apply (ξ : SeqL2) (s : Fin r) :
    outputSuboperator c hc ξ s = ∑' j : ℕ, c s j * ξ j := by
  rw [outputSuboperator_apply_eq_inner, inner_seqL2_eq_tsum]; rfl

/-- Bounded state output operator `C : H → ℝ^r` mapping `z = (ξ, η)` to `C₁ ξ`. -/
def outputOperator : StateSpace →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (outputSuboperator c hc).comp stateXiCLM
theorem outputOperator_def :
    ⇑(outputOperator c hc) = fun z ↦ outputSuboperator c hc (stateXi z) := rfl
@[simp, grind =] theorem outputOperator_apply_eq_suboperator (z : StateSpace) :
    outputOperator c hc z = outputSuboperator c hc (stateXi z) := rfl
theorem outputOperator_apply_eq_inner (z : StateSpace) (s : Fin r) :
    outputOperator c hc z s = ⟪rowVec c hc s, stateXi z⟫_ℝ := rfl
theorem outputOperator_apply (z : StateSpace) (s : Fin r) :
    outputOperator c hc z s = ∑' j : ℕ, c s j * stateXi z j :=
  outputSuboperator_apply c hc (stateXi z) s

end InputOutputSection

/-! ### 3. Assumption 1, Lumer–Phillips Generation, and Modal Rotation Group -/

/-- Non-resonant positive modal frequency assumption `0 < ω₀ < ω₁ < ⋯` on `ω : ℕ → ℝ`. -/
def IsStrictlyIncreasingPositive (ω : ℕ → ℝ) : Prop := (∀ j : ℕ, 0 < ω j) ∧ StrictMono ω
theorem isStrictlyIncreasingPositive_def (ω : ℕ → ℝ) :
    IsStrictlyIncreasingPositive ω = ((∀ j : ℕ, 0 < ω j) ∧ StrictMono ω) := rfl
@[simp, grind =] theorem isStrictlyIncreasingPositive_iff {ω : ℕ → ℝ} :
    IsStrictlyIncreasingPositive ω ↔ (∀ j : ℕ, 0 < ω j) ∧ StrictMono ω := Iff.rfl
theorem IsStrictlyIncreasingPositive.pos {ω : ℕ → ℝ} (hω : IsStrictlyIncreasingPositive ω)
    (j : ℕ) : 0 < ω j := hω.1 j
theorem IsStrictlyIncreasingPositive.strictMono {ω : ℕ → ℝ}
    (hω : IsStrictlyIncreasingPositive ω) : StrictMono ω := hω.2
theorem IsStrictlyIncreasingPositive.injective {ω : ℕ → ℝ}
    (hω : IsStrictlyIncreasingPositive ω) : Function.Injective ω := hω.2.injective
theorem IsStrictlyIncreasingPositive.apply_zero_le {ω : ℕ → ℝ}
    (hω : IsStrictlyIncreasingPositive ω) (j : ℕ) : ω 0 ≤ ω j := hω.2.monotone (Nat.zero_le j)

private theorem mkState_single_mem_hamiltonianDomain (ω : ℕ → ℝ) (j₀ : ℕ) (a b : ℝ) :
    mkState (lp.single 2 j₀ a) (lp.single 2 j₀ b) ∈ hamiltonianDomain ω := by
  rw [mem_hamiltonianDomain_iff]
  refine summable_of_ne_finset_zero (s := {j₀}) fun j hj ↦ ?_
  rw [Finset.mem_singleton] at hj; simp [lp.single_apply, hj]

private theorem tendsto_finset_sum_mkState_single (z : StateSpace) :
    Tendsto (fun s : Finset ℕ ↦
        ∑ j ∈ s, mkState (lp.single 2 j (stateXi z j)) (lp.single 2 j (stateEta z j)))
      atTop (𝓝 z) := by
  have hξ := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (stateXi z)
  have hη := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (stateEta z)
  let E := (WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).symm
  have hcomp := E.continuous.continuousAt.tendsto.comp (hξ.prodMk_nhds hη)
  rw [show E (stateXi z, stateEta z) = z from rfl] at hcomp; refine hcomp.congr fun s ↦ ?_
  have hmk (j : ℕ) : mkState (lp.single 2 j (stateXi z j)) (lp.single 2 j (stateEta z j)) =
      E (lp.single 2 j (stateXi z j), lp.single 2 j (stateEta z j)) := rfl
  simp_rw [hmk, ← map_sum]
  change E (∑ j ∈ s, lp.single 2 j (stateXi z j), ∑ j ∈ s, lp.single 2 j (stateEta z j)) =
    E (∑ j ∈ s, (lp.single 2 j (stateXi z j), lp.single 2 j (stateEta z j)))
  congr 1; simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, and_self]

/-- The domain `hamiltonianDomain ω` is dense in `StateSpace` for any `ω : ℕ → ℝ`. -/
theorem dense_hamiltonianDomain (ω : ℕ → ℝ) : Dense (hamiltonianDomain ω : Set StateSpace) :=
  fun z ↦ mem_closure_of_tendsto (tendsto_finset_sum_mkState_single z)
    (Eventually.of_forall fun _ ↦ (hamiltonianDomain ω).sum_mem fun j _ ↦
      mkState_single_mem_hamiltonianDomain ω j (stateXi z j) (stateEta z j))

/-- Skew-symmetry identity `⟪A z, z⟫_ℝ = 0` on `hamiltonianDomain ω`. -/
theorem inner_hamiltonianOperator_self (ω : ℕ → ℝ) (z : (hamiltonianOperator ω).domain) :
    ⟪hamiltonianOperator ω z, (z : StateSpace)⟫_ℝ = 0 := by
  rw [inner_stateSpace_eq_tsum]; convert tsum_zero with j
  rw [stateXi_hamiltonianOperator, stateEta_hamiltonianOperator]; ring

/-- Skew-symmetry of `hamiltonianOperator ω` on pairs of domain elements. -/
theorem inner_hamiltonianOperator_add_comm (ω : ℕ → ℝ) (z w : (hamiltonianOperator ω).domain) :
    ⟪hamiltonianOperator ω z, (w : StateSpace)⟫_ℝ +
      ⟪(z : StateSpace), hamiltonianOperator ω w⟫_ℝ = 0 := by
  rw [inner_stateSpace_eq_tsum, inner_stateSpace_eq_tsum,
    ← (summable_inner_stateSpace _ _).tsum_add (summable_inner_stateSpace _ _)]
  convert tsum_zero with j
  simp only [stateXi_hamiltonianOperator, stateEta_hamiltonianOperator]; ring

/-- `hamiltonianOperator ω` is dissipative on `StateSpace`. -/
theorem isDissipative_hamiltonianOperator (ω : ℕ → ℝ) :
    TauCeti.Semigroups.IsDissipative (hamiltonianOperator ω) :=
  (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).mpr fun z ↦
    (inner_hamiltonianOperator_self ω z).le

section HamiltonianInverseSection

variable (ω : ℕ → ℝ) (hω : IsStrictlyIncreasingPositive ω)

/-- Diagonal operator `Ω⁻¹` on `SeqL2` under `IsStrictlyIncreasingPositive ω`. -/
def invOmegaDiagOp : SeqL2 →L[ℝ] SeqL2 :=
  diagSeqOp (fun j ↦ 1 / ω j) (one_div_nonneg.mpr (hω.pos 0).le) fun j ↦ by
    rw [abs_of_pos (one_div_pos.mpr (hω.pos j))]
    exact one_div_le_one_div_of_le (hω.pos 0) (hω.apply_zero_le j)

/-- Bounded inverse operator `A⁻¹ : H → H` mapping `(ξ, η)` to `(-Ω⁻¹ η, Ω⁻¹ ξ)`. -/
def hamiltonianInverse : StateSpace →L[ℝ] StateSpace :=
  blockStateOp 0 (-invOmegaDiagOp ω hω) (invOmegaDiagOp ω hω) 0
theorem hamiltonianInverse_def : hamiltonianInverse ω hω =
    blockStateOp 0 (-invOmegaDiagOp ω hω) (invOmegaDiagOp ω hω) 0 := rfl

@[simp, grind =] theorem stateXi_hamiltonianInverse (z : StateSpace) (j : ℕ) :
    stateXi (hamiltonianInverse ω hω z) j = -(1 / ω j) * stateEta z j := by
  simp [hamiltonianInverse, invOmegaDiagOp]
@[simp, grind =] theorem stateEta_hamiltonianInverse (z : StateSpace) (j : ℕ) :
    stateEta (hamiltonianInverse ω hω z) j = (1 / ω j) * stateXi z j := by
  simp [hamiltonianInverse, invOmegaDiagOp]

/-- Quadratic norm bound `‖A⁻¹ z‖² ≤ (1 / ω₀²) ‖z‖²` for all `z : StateSpace`. -/
theorem norm_hamiltonianInverse_sq_le (z : StateSpace) :
    ‖hamiltonianInverse ω hω z‖ ^ 2 ≤ (1 / (ω 0) ^ 2) * ‖z‖ ^ 2 := by
  have hbd (ξ : SeqL2) : ‖invOmegaDiagOp ω hω ξ‖ ^ 2 ≤ (1 / ω 0) ^ 2 * ‖ξ‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (((invOmegaDiagOp ω hω).le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_right (norm_diagSeqOp_le _ _ _) (norm_nonneg _))) 2).trans_eq
      (mul_pow _ _ 2)
  rw [norm_stateSpace_sq, norm_stateSpace_sq z]
  simp only [hamiltonianInverse, stateXi_blockStateOp, stateEta_blockStateOp, zero_apply,
    neg_apply, zero_add, add_zero, norm_neg]
  linarith [hbd (stateEta z), hbd (stateXi z),
    show (1 / ω 0) ^ 2 * ‖stateEta z‖ ^ 2 + (1 / ω 0) ^ 2 * ‖stateXi z‖ ^ 2 =
      (1 / (ω 0) ^ 2) * (‖stateXi z‖ ^ 2 + ‖stateEta z‖ ^ 2) by ring]

theorem norm_hamiltonianInverse_le : ‖hamiltonianInverse ω hω‖ ≤ 1 / ω 0 :=
  ContinuousLinearMap.opNorm_le_bound _ (one_div_nonneg.mpr (hω.pos 0).le) fun z ↦
    le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (one_div_nonneg.mpr (hω.pos 0).le) (norm_nonneg _))
      ((norm_hamiltonianInverse_sq_le ω hω z).trans_eq (by ring))

theorem hamiltonianInverse_mem_domain (z : StateSpace) :
    hamiltonianInverse ω hω z ∈ hamiltonianDomain ω := by
  rw [mem_hamiltonianDomain_iff_memℓp]
  refine ⟨?_, ?_⟩
  · convert lp.memℓp (-stateEta z) using 1
    ext j; rw [stateXi_hamiltonianInverse, lp.coeFn_neg, Pi.neg_apply]
    field_simp [(hω.pos j).ne']
  · convert lp.memℓp (stateXi z) using 1
    ext j; rw [stateEta_hamiltonianInverse]; field_simp [(hω.pos j).ne']

@[simp] theorem hamiltonianOperator_hamiltonianInverse (z : StateSpace) :
    hamiltonianOperator ω ⟨hamiltonianInverse ω hω z, hamiltonianInverse_mem_domain ω hω z⟩ =
      z := by
  refine stateSpace_coord_ext (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [stateXi_hamiltonianOperator]; change ω j * stateEta _ j = _
    rw [stateEta_hamiltonianInverse]; field_simp [(hω.pos j).ne']
  · rw [stateEta_hamiltonianOperator]; change -ω j * stateXi _ j = _
    rw [stateXi_hamiltonianInverse]; field_simp [(hω.pos j).ne']

@[simp] theorem hamiltonianInverse_hamiltonianOperator (z : (hamiltonianOperator ω).domain) :
    hamiltonianInverse ω hω (hamiltonianOperator ω z) = (z : StateSpace) := by
  refine stateSpace_coord_ext (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [stateXi_hamiltonianInverse, stateEta_hamiltonianOperator]; field_simp [(hω.pos j).ne']
  · rw [stateEta_hamiltonianInverse, stateXi_hamiltonianOperator]; field_simp [(hω.pos j).ne']

/-- Closedness of `hamiltonianOperator ω` from boundedness of `A⁻¹`. -/
theorem isClosed_hamiltonianOperator_of_strictlyIncreasingPositive
    (hω : IsStrictlyIncreasingPositive ω) : (hamiltonianOperator ω).IsClosed := by
  have heq : ((hamiltonianOperator ω).graph : Set (StateSpace × StateSpace)) =
      {p : StateSpace × StateSpace | p.1 = hamiltonianInverse ω hω p.2} := by
    ext ⟨u, v⟩; rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
    refine ⟨?_, fun huv ↦ ⟨⟨hamiltonianInverse ω hω v, hamiltonianInverse_mem_domain ω hω v⟩,
      huv.symm, hamiltonianOperator_hamiltonianInverse ω hω v⟩⟩
    rintro ⟨z, rfl, rfl⟩; exact (hamiltonianInverse_hamiltonianOperator ω hω z).symm
  rw [LinearPMap.IsClosed, heq]
  exact isClosed_eq continuous_fst ((hamiltonianInverse ω hω).continuous.comp continuous_snd)

end HamiltonianInverseSection

private theorem abs_div_sq_add_one_le_one (x : ℝ) : |x / (x ^ 2 + 1)| ≤ 1 := by
  have hden : 0 < x ^ 2 + 1 := by positivity
  rw [abs_div, abs_of_pos hden, div_le_one hden]; nlinarith [sq_nonneg (|x| - 1), sq_abs x]

/-- Diagonal resolvent block `R₁ = \mathrm{diag}(1 / (λ² ω_j² + 1))`. -/
def resolventDiagR1 (ω : ℕ → ℝ) (lam : ℝ) : SeqL2 →L[ℝ] SeqL2 :=
  diagSeqOp (fun j ↦ 1 / (lam ^ 2 * (ω j) ^ 2 + 1)) zero_le_one fun j ↦ by
    have hden : 1 ≤ lam ^ 2 * (ω j) ^ 2 + 1 := le_add_of_nonneg_left (by positivity)
    rw [abs_of_pos (one_div_pos.mpr (zero_lt_one.trans_le hden)),
      one_div_le (by positivity) zero_lt_one]; simpa using hden

/-- Diagonal resolvent block `R₂ = \mathrm{diag}(λ ω_j / (λ² ω_j² + 1))`. -/
def resolventDiagR2 (ω : ℕ → ℝ) (lam : ℝ) : SeqL2 →L[ℝ] SeqL2 :=
  diagSeqOp (fun j ↦ (lam * ω j) / (lam ^ 2 * (ω j) ^ 2 + 1)) zero_le_one fun j ↦ by
    simpa only [show (lam * ω j) ^ 2 + 1 = lam ^ 2 * (ω j) ^ 2 + 1 by ring] using
      abs_div_sq_add_one_le_one (lam * ω j)

/-- Explicit bounded resolvent operator `(I - λ A)⁻¹ : H → H`. -/
def hamiltonianResolventOp (ω : ℕ → ℝ) (lam : ℝ) : StateSpace →L[ℝ] StateSpace :=
  blockStateOp (resolventDiagR1 ω lam) (resolventDiagR2 ω lam)
    (-resolventDiagR2 ω lam) (resolventDiagR1 ω lam)
theorem hamiltonianResolventOp_def (ω : ℕ → ℝ) (lam : ℝ) :
    hamiltonianResolventOp ω lam =
      blockStateOp (resolventDiagR1 ω lam) (resolventDiagR2 ω lam)
        (-resolventDiagR2 ω lam) (resolventDiagR1 ω lam) := rfl

@[simp, grind =] theorem stateXi_hamiltonianResolventOp (ω : ℕ → ℝ) (lam : ℝ) (z : StateSpace)
    (j : ℕ) : stateXi (hamiltonianResolventOp ω lam z) j =
      (1 / (lam ^ 2 * (ω j) ^ 2 + 1)) * stateXi z j +
        ((lam * ω j) / (lam ^ 2 * (ω j) ^ 2 + 1)) * stateEta z j := by
  simp [hamiltonianResolventOp, resolventDiagR1, resolventDiagR2]
@[simp, grind =] theorem stateEta_hamiltonianResolventOp (ω : ℕ → ℝ) (lam : ℝ) (z : StateSpace)
    (j : ℕ) : stateEta (hamiltonianResolventOp ω lam z) j =
      -((lam * ω j) / (lam ^ 2 * (ω j) ^ 2 + 1)) * stateXi z j +
        (1 / (lam ^ 2 * (ω j) ^ 2 + 1)) * stateEta z j := by
  simp [hamiltonianResolventOp, resolventDiagR1, resolventDiagR2]

theorem hamiltonianResolventOp_mem_domain (ω : ℕ → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (z : StateSpace) : hamiltonianResolventOp ω lam z ∈ hamiltonianDomain ω := by
  set w := hamiltonianResolventOp ω lam z
  have hd (j : ℕ) : lam ^ 2 * (ω j) ^ 2 + 1 ≠ 0 := by positivity
  rw [mem_hamiltonianDomain_iff_memℓp]
  refine ⟨by convert lp.memℓp (-(1 / lam) • (stateEta w - stateEta z)) using 1; ext j
             simp only [w, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
               stateXi_hamiltonianResolventOp, stateEta_hamiltonianResolventOp]
             field_simp [hlam, hd j]; ring,
          by convert lp.memℓp ((1 / lam) • (stateXi w - stateXi z)) using 1; ext j
             simp only [w, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
               stateXi_hamiltonianResolventOp, stateEta_hamiltonianResolventOp]
             field_simp [hlam, hd j]; ring⟩

@[simp] theorem sub_smul_hamiltonianOperator_resolventOp (ω : ℕ → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (z : StateSpace) :
    hamiltonianResolventOp ω lam z -
      lam • hamiltonianOperator ω
        ⟨hamiltonianResolventOp ω lam z, hamiltonianResolventOp_mem_domain ω hlam z⟩ = z := by
  have hd (j : ℕ) : lam ^ 2 * (ω j) ^ 2 + 1 ≠ 0 := by positivity
  refine stateSpace_coord_ext (fun j ↦ ?_) (fun j ↦ ?_)
  · simp only [stateXi_sub, stateXi_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, stateXi_hamiltonianOperator]
    change stateXi (hamiltonianResolventOp ω lam z) j -
        lam * (ω j * stateEta (hamiltonianResolventOp ω lam z) j) = stateXi z j
    rw [stateXi_hamiltonianResolventOp, stateEta_hamiltonianResolventOp]; field_simp [hd j]; ring
  · simp only [stateEta_sub, stateEta_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, stateEta_hamiltonianOperator]
    change stateEta (hamiltonianResolventOp ω lam z) j -
        lam * (-ω j * stateXi (hamiltonianResolventOp ω lam z) j) = stateEta z j
    rw [stateXi_hamiltonianResolventOp, stateEta_hamiltonianResolventOp]; field_simp [hd j]; ring

theorem smul_sub_hamiltonianOperator_surjective (ω : ℕ → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Function.Surjective fun w : (hamiltonianOperator ω).domain ↦
      μ • (w : StateSpace) - hamiltonianOperator ω w := fun y ↦ by
  have hinv : (1 / μ : ℝ) ≠ 0 := one_div_ne_zero hμ.ne'
  let w₀ := hamiltonianResolventOp ω (1 / μ) ((1 / μ) • y)
  refine ⟨⟨w₀, hamiltonianResolventOp_mem_domain ω hinv ((1 / μ) • y)⟩, ?_⟩
  have hmul := congrArg (fun v : StateSpace ↦ μ • v)
    (sub_smul_hamiltonianOperator_resolventOp ω hinv ((1 / μ) • y))
  dsimp only [w₀] at hmul ⊢
  rwa [smul_sub, smul_smul, smul_smul, mul_one_div_cancel hμ.ne', one_smul, one_smul] at hmul

/-- `hamiltonianOperator ω` is maximally dissipative (`IsMDissipative`) for any `ω : ℕ → ℝ`. -/
theorem isMDissipative_hamiltonianOperator (ω : ℕ → ℝ) :
    TauCeti.Semigroups.IsMDissipative (hamiltonianOperator ω) :=
  (isDissipative_hamiltonianOperator ω).isMDissipative one_pos
    (smul_sub_hamiltonianOperator_surjective ω one_pos)

/-- Lumer–Phillips contraction semigroup existence for `hamiltonianOperator ω`. -/
theorem exists_contractionSemigroup_hamiltonianOperator (ω : ℕ → ℝ) :
    ∃ S : TauCeti.Semigroups.ContractionSemigroup StateSpace,
      S.toStronglyContinuousSemigroup.generator = hamiltonianOperator ω :=
  (isMDissipative_hamiltonianOperator ω).exists_contractionSemigroup_generator_eq
    (dense_hamiltonianDomain ω)

/-- Combined generation, closedness, and inverse-norm bound for `hamiltonianOperator ω`. -/
theorem hamiltonianOperator_generation_and_inverse (ω : ℕ → ℝ)
    (hω : IsStrictlyIncreasingPositive ω) :
    Dense (hamiltonianDomain ω : Set StateSpace) ∧
      (hamiltonianOperator ω).IsClosed ∧
      TauCeti.Semigroups.IsMDissipative (hamiltonianOperator ω) ∧
      (∀ z : StateSpace, ‖hamiltonianInverse ω hω z‖ ^ 2 ≤ (1 / (ω 0) ^ 2) * ‖z‖ ^ 2) ∧
      ∃ S : TauCeti.Semigroups.ContractionSemigroup StateSpace,
        S.toStronglyContinuousSemigroup.generator = hamiltonianOperator ω :=
  ⟨dense_hamiltonianDomain ω, isClosed_hamiltonianOperator_of_strictlyIncreasingPositive ω hω,
    isMDissipative_hamiltonianOperator ω, norm_hamiltonianInverse_sq_le ω hω,
    exists_contractionSemigroup_hamiltonianOperator ω⟩

/-! ### Explicit Modal Rotation Group and Semigroup Identification -/

/-- Diagonal cosine multiplier `ξ ↦ (j ↦ cos(ω_j t) ξ_j)` on `SeqL2`. -/
def cosDiagOp (ω : ℕ → ℝ) (t : ℝ) : SeqL2 →L[ℝ] SeqL2 :=
  diagSeqOp (fun j ↦ Real.cos (ω j * t)) zero_le_one fun _ ↦ Real.abs_cos_le_one _
/-- Diagonal sine multiplier `ξ ↦ (j ↦ sin(ω_j t) ξ_j)` on `SeqL2`. -/
def sinDiagOp (ω : ℕ → ℝ) (t : ℝ) : SeqL2 →L[ℝ] SeqL2 :=
  diagSeqOp (fun j ↦ Real.sin (ω j * t)) zero_le_one fun _ ↦ Real.abs_sin_le_one _

/-- One-parameter isometric modal rotation group operator `e^{tA} : H →L[ℝ] H`. -/
def hamiltonianGroupOp (ω : ℕ → ℝ) (t : ℝ) : StateSpace →L[ℝ] StateSpace :=
  blockStateOp (cosDiagOp ω t) (sinDiagOp ω t) (-sinDiagOp ω t) (cosDiagOp ω t)
theorem hamiltonianGroupOp_def (ω : ℕ → ℝ) (t : ℝ) :
    hamiltonianGroupOp ω t =
      blockStateOp (cosDiagOp ω t) (sinDiagOp ω t) (-sinDiagOp ω t) (cosDiagOp ω t) := rfl

@[simp, grind =] theorem stateXi_hamiltonianGroupOp (ω : ℕ → ℝ) (t : ℝ) (z : StateSpace) (j : ℕ) :
    stateXi (hamiltonianGroupOp ω t z) j =
      stateXi z j * Real.cos (ω j * t) + stateEta z j * Real.sin (ω j * t) := by
  simp only [hamiltonianGroupOp, stateXi_blockStateOp, lp.coeFn_add, Pi.add_apply,
    cosDiagOp, sinDiagOp, diagSeqOp_apply]; ring
@[simp, grind =] theorem stateEta_hamiltonianGroupOp (ω : ℕ → ℝ) (t : ℝ) (z : StateSpace)
    (j : ℕ) : stateEta (hamiltonianGroupOp ω t z) j =
      -stateXi z j * Real.sin (ω j * t) + stateEta z j * Real.cos (ω j * t) := by
  simp only [hamiltonianGroupOp, stateEta_blockStateOp, lp.coeFn_add, Pi.add_apply,
    neg_apply, lp.coeFn_neg, Pi.neg_apply, cosDiagOp, sinDiagOp, diagSeqOp_apply]; ring
@[simp] theorem hamiltonianGroupOp_zero (ω : ℕ → ℝ) :
    hamiltonianGroupOp ω 0 = ContinuousLinearMap.id ℝ StateSpace :=
  ContinuousLinearMap.ext fun _ ↦ stateSpace_coord_ext (fun _ ↦ by simp) (fun _ ↦ by simp)

theorem hamiltonianGroupOp_add (ω : ℕ → ℝ) (s t : ℝ) :
    hamiltonianGroupOp ω (s + t) = (hamiltonianGroupOp ω s).comp (hamiltonianGroupOp ω t) := by
  refine ContinuousLinearMap.ext fun z ↦ stateSpace_coord_ext (fun j ↦ ?_) (fun j ↦ ?_) <;>
    · simp only [ContinuousLinearMap.comp_apply, stateXi_hamiltonianGroupOp,
        stateEta_hamiltonianGroupOp, mul_add, Real.cos_add, Real.sin_add]; ring

theorem inner_hamiltonianGroupOp (ω : ℕ → ℝ) (t : ℝ) (z w : StateSpace) :
    ⟪hamiltonianGroupOp ω t z, hamiltonianGroupOp ω t w⟫_ℝ = ⟪z, w⟫_ℝ := by
  rw [inner_stateSpace_eq_tsum, inner_stateSpace_eq_tsum]; refine tsum_congr fun j ↦ ?_
  simp only [stateXi_hamiltonianGroupOp, stateEta_hamiltonianGroupOp]
  linear_combination (stateXi z j * stateXi w j + stateEta z j * stateEta w j) *
    Real.cos_sq_add_sin_sq (ω j * t)

@[simp] theorem norm_hamiltonianGroupOp_apply (ω : ℕ → ℝ) (t : ℝ) (z : StateSpace) :
    ‖hamiltonianGroupOp ω t z‖ = ‖z‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner z, inner_hamiltonianGroupOp]
theorem norm_hamiltonianGroupOp_le_one (ω : ℕ → ℝ) (t : ℝ) : ‖hamiltonianGroupOp ω t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    rw [norm_hamiltonianGroupOp_apply, one_mul]

private theorem hamiltonianGroupOp_single (ω : ℕ → ℝ) (t : ℝ) (j₀ : ℕ) (a b : ℝ) :
    hamiltonianGroupOp ω t (mkState (lp.single 2 j₀ a) (lp.single 2 j₀ b)) =
      mkState (lp.single 2 j₀ (a * Real.cos (ω j₀ * t) + b * Real.sin (ω j₀ * t)))
        (lp.single 2 j₀ (-a * Real.sin (ω j₀ * t) + b * Real.cos (ω j₀ * t))) := by
  refine stateSpace_coord_ext (fun j ↦ ?_) (fun j ↦ ?_) <;>
    · by_cases hj : j = j₀; · subst hj; simp
      · simp [lp.single_apply, hj]

private theorem hamiltonianGroupOp_continuousAt_zero (ω : ℕ → ℝ) (z : StateSpace) :
    ContinuousAt (fun t : ℝ≥0 ↦ hamiltonianGroupOp ω (t : ℝ) z) 0 := by
  let D : Set StateSpace := {w | ∃ (s : Finset ℕ) (a b : ℕ → ℝ),
    w = ∑ j ∈ s, mkState (lp.single 2 j (a j)) (lp.single 2 j (b j))}
  have hD : Dense D := fun w ↦ mem_closure_of_tendsto (tendsto_finset_sum_mkState_single w)
    (Eventually.of_forall fun s ↦ ⟨s, stateXi w, stateEta w, rfl⟩)
  have hsingle (j : ℕ) (a b : ℝ) : ContinuousAt (fun t : ℝ≥0 ↦
      hamiltonianGroupOp ω (t : ℝ) (mkState (lp.single 2 j a) (lp.single 2 j b))) 0 := by
    simp_rw [hamiltonianGroupOp_single]
    let S₁ := lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 j
    let E := (WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).symm
    change ContinuousAt (fun t : ℝ≥0 ↦
      E (S₁ (a * Real.cos (ω j * (t : ℝ)) + b * Real.sin (ω j * (t : ℝ))),
        S₁ (-a * Real.sin (ω j * (t : ℝ)) + b * Real.cos (ω j * (t : ℝ))))) 0
    exact (E.continuous.comp ((S₁.continuous.comp (by fun_prop)).prodMk
      (S₁.continuous.comp (by fun_prop)))).continuousAt
  rw [ContinuousAt, NNReal.coe_zero, hamiltonianGroupOp_zero]
  refine ContinuousLinearMap.tendsto_apply_of_dense hD
    (f := fun t : ℝ≥0 ↦ hamiltonianGroupOp ω (t : ℝ))
    (Eventually.of_forall fun t ↦ norm_hamiltonianGroupOp_le_one ω (t : ℝ)) ?_ z
  rintro w ⟨s, a, b, rfl⟩; simp_rw [map_sum]
  simpa only [NNReal.coe_zero, hamiltonianGroupOp_zero, ContinuousLinearMap.id_apply] using
    tendsto_finsetSum s fun j _ ↦ (hsingle j (a j) (b j)).tendsto

/-- Explicit modal-rotation contraction semigroup `{e^{tA}}_{t ≥ 0}` on `StateSpace`. -/
def hamiltonianSemigroup (ω : ℕ → ℝ) : TauCeti.Semigroups.ContractionSemigroup StateSpace where
  toFun t := hamiltonianGroupOp ω (t : ℝ)
  map_zero' := by rw [NNReal.coe_zero, hamiltonianGroupOp_zero]
  map_add' s t := by rw [NNReal.coe_add, hamiltonianGroupOp_add]
  continuousAt_zero' x := by exact hamiltonianGroupOp_continuousAt_zero ω x
  contracting t := by exact norm_hamiltonianGroupOp_le_one ω (t : ℝ)

@[simp, grind =] theorem hamiltonianSemigroup_apply (ω : ℕ → ℝ) (t : ℝ≥0) :
    hamiltonianSemigroup ω t = hamiltonianGroupOp ω (t : ℝ) := rfl

theorem hamiltonianSemigroup_realOperator_of_nonneg (ω : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (hamiltonianSemigroup ω).toStronglyContinuousSemigroup.realOperator t =
      hamiltonianGroupOp ω t := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    hamiltonianSemigroup_apply, Real.coe_toNNReal t ht]

@[simp] theorem stateXi_hamiltonianSemigroup_realOperator (ω : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (z : StateSpace) (j : ℕ) :
    stateXi ((hamiltonianSemigroup ω).toStronglyContinuousSemigroup.realOperator t z) j =
      stateXi z j * Real.cos (ω j * t) + stateEta z j * Real.sin (ω j * t) := by
  rw [hamiltonianSemigroup_realOperator_of_nonneg ω ht, stateXi_hamiltonianGroupOp]

@[simp] theorem stateEta_hamiltonianSemigroup_realOperator (ω : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (z : StateSpace) (j : ℕ) :
    stateEta ((hamiltonianSemigroup ω).toStronglyContinuousSemigroup.realOperator t z) j =
      -stateXi z j * Real.sin (ω j * t) + stateEta z j * Real.cos (ω j * t) := by
  rw [hamiltonianSemigroup_realOperator_of_nonneg ω ht, stateEta_hamiltonianGroupOp]

@[simp] theorem norm_hamiltonianSemigroup_realOperator (ω : ℕ → ℝ) (t : ℝ) (z : StateSpace) :
    ‖(hamiltonianSemigroup ω).toStronglyContinuousSemigroup.realOperator t z‖ = ‖z‖ := by
  rcases le_total 0 t with ht | ht
  · rw [hamiltonianSemigroup_realOperator_of_nonneg ω ht, norm_hamiltonianGroupOp_apply]
  · rw [(hamiltonianSemigroup ω).toStronglyContinuousSemigroup.realOperator_of_nonpos_apply ht]

private theorem abs_cos_sub_one_le (θ : ℝ) : |Real.cos θ - 1| ≤ |θ| := by
  have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
    rw [h2, Real.cos_two_mul', ← Real.sin_sq_add_cos_sq (θ / 2)]; ring
  rw [abs_sub_comm, abs_of_nonneg (by rw [h1]; positivity), h1]
  have hs1 : |Real.sin (θ / 2)| ≤ 1 := Real.abs_sin_le_one (θ / 2)
  have hs2 : |Real.sin (θ / 2)| ≤ |θ| / 2 :=
    (Real.abs_sin_le_abs (x := θ / 2)).trans_eq
      (by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)])
  calc 2 * Real.sin (θ / 2) ^ 2 = 2 * (|Real.sin (θ / 2)| * |Real.sin (θ / 2)|) := by
        rw [← sq_abs, sq]
    _ ≤ 2 * (1 * (|θ| / 2)) := by gcongr
    _ = |θ| := by ring

private theorem hamiltonianOperator_le_generator (ω : ℕ → ℝ) :
    hamiltonianOperator ω ≤ (hamiltonianSemigroup ω).toStronglyContinuousSemigroup.generator := by
  let S := (hamiltonianSemigroup ω).toStronglyContinuousSemigroup
  refine S.le_generator_of_forall_tendsto fun z ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let f : ℝ → ℕ → ℝ := fun t j ↦
    ((stateXi (z : StateSpace) j) ^ 2 + (stateEta (z : StateSpace) j) ^ 2) *
      (((Real.cos (ω j * t) - 1) / t) ^ 2 + (Real.sin (ω j * t) / t - ω j) ^ 2)
  have hdom : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j : ℕ, ‖f t j‖ ≤
      5 * ((ω j) ^ 2 * ((stateXi (z : StateSpace) j) ^ 2 + (stateEta (z : StateSpace) j) ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) j
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by positivity))]
    have hc_le : |(Real.cos (ω j * t) - 1) / t| ≤ |ω j| := by
      rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
      exact (abs_cos_sub_one_le (ω j * t)).trans_eq (by rw [abs_mul, abs_of_pos ht])
    have hs_le : |Real.sin (ω j * t) / t - ω j| ≤ 2 * |ω j| := by
      have hs1 : |Real.sin (ω j * t) / t| ≤ |ω j| := by
        rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
        exact (Real.abs_sin_le_abs (x := ω j * t)).trans_eq (by rw [abs_mul, abs_of_pos ht])
      linarith [abs_sub (Real.sin (ω j * t) / t) (ω j)]
    have hc_sq : ((Real.cos (ω j * t) - 1) / t) ^ 2 ≤ (ω j) ^ 2 := by
      rw [← sq_abs, ← sq_abs (ω j)]; exact pow_le_pow_left₀ (abs_nonneg _) hc_le 2
    have hs_sq : (Real.sin (ω j * t) / t - ω j) ^ 2 ≤ 4 * (ω j) ^ 2 := by
      have h2 : (2 * |ω j|) ^ 2 = 4 * (ω j) ^ 2 := by rw [mul_pow, sq_abs]; ring
      rw [← sq_abs, ← h2]; exact pow_le_pow_left₀ (abs_nonneg _) hs_le 2
    calc f t j ≤ ((stateXi (z : StateSpace) j) ^ 2 + (stateEta (z : StateSpace) j) ^ 2) *
          (5 * (ω j) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 5 * ((ω j) ^ 2 *
          ((stateXi (z : StateSpace) j) ^ 2 + (stateEta (z : StateSpace) j) ^ 2)) := by ring
  have hpt : ∀ j : ℕ, Tendsto (fun t : ℝ ↦ f t j) (𝓝[>] 0) (𝓝 0) := fun j ↦ by
    by_cases hw : ω j = 0
    · simp [f, hw]
    · have hmul0 : Tendsto (fun t : ℝ ↦ ω j * t) (𝓝 (0 : ℝ)) (𝓝 0) :=
        ((continuous_const.mul continuous_id').tendsto (0 : ℝ)).trans
          (le_of_eq (congrArg 𝓝 (mul_zero (ω j))))
      have hmul : Tendsto (fun t : ℝ ↦ ω j * t) (𝓝[>] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_nhdsWithin_of_tendsto_nhds hmul0)
          (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ mul_ne_zero hw ht.ne')
      have htc : Tendsto (fun t : ℝ ↦ (Real.cos (ω j * t) - 1) / t) (𝓝[>] 0) (𝓝 0) := by
        have h1 := ((Real.tendsto_one_sub_cos_div_nhdsNE_zero.comp hmul).const_mul (-ω j))
        simp only [mul_zero] at h1
        refine h1.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
        change -ω j * ((1 - Real.cos (ω j * t)) / (ω j * t)) = (Real.cos (ω j * t) - 1) / t
        field_simp [hw, ht.ne']; ring
      have hts : Tendsto (fun t : ℝ ↦ Real.sin (ω j * t) / t - ω j) (𝓝[>] 0) (𝓝 0) := by
        have h1 := ((Real.tendsto_sin_div_nhdsNE_zero.comp hmul).const_mul (ω j)).sub
          (tendsto_const_nhds (x := ω j))
        simp only [mul_one, sub_self] at h1
        refine h1.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
        change ω j * (Real.sin (ω j * t) / (ω j * t)) - ω j = Real.sin (ω j * t) / t - ω j
        field_simp [hw, ht.ne']
      simpa [f] using tendsto_const_nhds.mul ((htc.pow 2).add (hts.pow 2))
  have htsum : Tendsto (fun t : ℝ ↦ ∑' j : ℕ, f t j) (𝓝[>] 0) (𝓝 0) := by
    simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence (z.2.mul_left 5) hpt hdom
  have hsq_eq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖(1 / t) • (S.realOperator t (z : StateSpace) - (z : StateSpace)) -
        hamiltonianOperator ω z‖ = Real.sqrt (∑' j : ℕ, f t j) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    set v := (1 / t) • (S.realOperator t (z : StateSpace) - (z : StateSpace)) -
      hamiltonianOperator ω z
    have hv_sq : ‖v‖ ^ 2 = ∑' j : ℕ, f t j := by
      rw [norm_stateSpace_sq_eq_tsum]; refine tsum_congr fun j ↦ ?_
      simp only [v, S, stateXi_sub, stateXi_smul, stateEta_sub, stateEta_smul, lp.coeFn_sub,
        lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        stateXi_hamiltonianSemigroup_realOperator ω ht.le,
        stateEta_hamiltonianSemigroup_realOperator ω ht.le,
        stateXi_hamiltonianOperator, stateEta_hamiltonianOperator, f]
      field_simp [ht.ne']; ring
    rw [← Real.sqrt_sq (norm_nonneg v), hv_sq]
  exact ((Real.continuous_sqrt.continuousAt.tendsto.comp htsum).congr'
    (hsq_eq.mono fun _ h ↦ h.symm)).trans_eq (by simp)

/-- The infinitesimal generator of `hamiltonianSemigroup ω` is `hamiltonianOperator ω`. -/
@[simp] theorem hamiltonianSemigroup_generator (ω : ℕ → ℝ) :
    (hamiltonianSemigroup ω).toStronglyContinuousSemigroup.generator = hamiltonianOperator ω := by
  have hle := hamiltonianOperator_le_generator ω
  have hinj := (TauCeti.Semigroups.ContractionSemigroup.isDissipative_generator
    (hamiltonianSemigroup ω)).smul_sub_injective one_pos
  have hsurj := smul_sub_hamiltonianOperator_surjective ω one_pos
  have hdom : (hamiltonianSemigroup ω).toStronglyContinuousSemigroup.generator.domain =
      (hamiltonianOperator ω).domain := by
    refine le_antisymm (fun y hy ↦ ?_) hle.1
    let S := (hamiltonianSemigroup ω).toStronglyContinuousSemigroup
    obtain ⟨x, hx⟩ := hsurj ((1 : ℝ) • y - S.generator ⟨y, hy⟩)
    have hxS : (x : StateSpace) ∈ S.generator.domain := hle.1 x.2
    have hAx : S.generator ⟨(x : StateSpace), hxS⟩ = hamiltonianOperator ω x :=
      (LinearPMap.apply_comp_inclusion hle x).symm
    have hxy : (⟨(x : StateSpace), hxS⟩ : S.generator.domain) = ⟨y, hy⟩ := by
      apply hinj
      change (1 : ℝ) • (x : StateSpace) - S.generator ⟨(x : StateSpace), hxS⟩ =
        (1 : ℝ) • y - S.generator ⟨y, hy⟩
      rw [hAx]; exact hx
    have hval : (x : StateSpace) = y := congrArg Subtype.val hxy
    exact hval ▸ x.2
  exact (LinearPMap.eq_of_le_of_domain_eq hle hdom.symm).symm

@[simp] theorem hamiltonianSemigroup_domain (ω : ℕ → ℝ) :
    (hamiltonianSemigroup ω).toStronglyContinuousSemigroup.domain = hamiltonianDomain ω := by
  rw [← (hamiltonianSemigroup ω).toStronglyContinuousSemigroup.generator_domain,
    hamiltonianSemigroup_generator, hamiltonianOperator_domain]

/-- `hamiltonianOperator ω` is a closed operator for every `ω : ℕ → ℝ`. -/
theorem isClosed_hamiltonianOperator (ω : ℕ → ℝ) : (hamiltonianOperator ω).IsClosed := by
  rw [← hamiltonianSemigroup_generator ω]
  exact TauCeti.Semigroups.StronglyContinuousSemigroup.isClosed_generator _

/-! ### 4. Luenberger Observer Design, Error Semigroup, and Duhamel Decoupling -/

section ObserverSection

variable {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ)
  (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (γ : Fin r → ℝ)

/-- Bounded observer gain suboperator `f : ℝ^r → ℓ²` with matrix entries `f_{js} = γ_s c_{sj}`. -/
def observerGainSuboperator : EuclideanSpace ℝ (Fin r) →L[ℝ] SeqL2 :=
  ∑ s : Fin r, (EuclideanSpace.proj s).smulRight (γ s • rowVec c hc s)
theorem observerGainSuboperator_def : observerGainSuboperator c hc γ =
    ∑ s : Fin r, (EuclideanSpace.proj s).smulRight (γ s • rowVec c hc s) := rfl
theorem observerGainSuboperator_apply (y : EuclideanSpace ℝ (Fin r)) :
    observerGainSuboperator c hc γ y = ∑ s : Fin r, (γ s * y s) • rowVec c hc s := by
  rw [observerGainSuboperator, sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; simp [smul_smul, mul_comm]
@[simp, grind =] theorem observerGainSuboperator_apply_coord
    (y : EuclideanSpace ℝ (Fin r)) (j : ℕ) :
    observerGainSuboperator c hc γ y j = ∑ s : Fin r, γ s * c s j * y s := by
  rw [observerGainSuboperator_apply, seqL2_sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, rowVec_apply]; ring

/-- Luenberger observer gain operator `F : ℝ^r → H` with `f_{js} = γ_s c_{sj}` and `g_{js} = 0`. -/
def observerGainOperator : EuclideanSpace ℝ (Fin r) →L[ℝ] StateSpace :=
  mkStateFstCLM.comp (observerGainSuboperator c hc γ)
theorem observerGainOperator_def :
    ⇑(observerGainOperator c hc γ) = fun y ↦ mkState (observerGainSuboperator c hc γ y) 0 := rfl
theorem observerGainOperator_apply (y : EuclideanSpace ℝ (Fin r)) :
    observerGainOperator c hc γ y = mkState (∑ s : Fin r, (γ s * y s) • rowVec c hc s) 0 := by
  rw [observerGainOperator, ContinuousLinearMap.comp_apply, mkStateFstCLM_apply,
    observerGainSuboperator_apply]
@[simp, grind =] theorem stateXi_observerGainOperator (y : EuclideanSpace ℝ (Fin r)) :
    stateXi (observerGainOperator c hc γ y) = ∑ s : Fin r, (γ s * y s) • rowVec c hc s := by
  rw [observerGainOperator_apply, stateXi_mkState]
@[simp, grind =] theorem stateEta_observerGainOperator (y : EuclideanSpace ℝ (Fin r)) :
    stateEta (observerGainOperator c hc γ y) = 0 := by
  rw [observerGainOperator_apply, stateEta_mkState]

/-- Inner product of `(F ∘ C) z` against `z` equals `∑ s, γ_s (C z)_s²`. -/
theorem inner_observerGain_comp_output_self (z : StateSpace) :
    ⟪observerGainOperator c hc γ (outputOperator c hc z), z⟫_ℝ =
      ∑ s : Fin r, γ s * (outputOperator c hc z s) ^ 2 := by
  rw [inner_stateSpace_eq, stateXi_observerGainOperator, stateEta_observerGainOperator,
    inner_zero_left, add_zero, sum_inner]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [real_inner_smul_left, ← outputOperator_apply_eq_inner]; ring

/-- Unbounded observer error generator `Â = A - F C` with domain `hamiltonianDomain ω`. -/
def errorOperator : StateSpace →ₗ.[ℝ] StateSpace :=
  ((-((observerGainOperator c hc γ).comp (outputOperator c hc)) :
      StateSpace →L[ℝ] StateSpace) : StateSpace →ₗ[ℝ] StateSpace) +ᵥ
    hamiltonianOperator ω
theorem errorOperator_def : errorOperator ω c hc γ =
    ((-((observerGainOperator c hc γ).comp (outputOperator c hc)) :
        StateSpace →L[ℝ] StateSpace) : StateSpace →ₗ[ℝ] StateSpace) +ᵥ
      hamiltonianOperator ω := rfl
@[simp] theorem errorOperator_domain :
    (errorOperator ω c hc γ).domain = hamiltonianDomain ω := rfl
@[simp, grind =] theorem errorOperator_apply (e : (errorOperator ω c hc γ).domain) :
    errorOperator ω c hc γ e =
      hamiltonianOperator ω ⟨(e : StateSpace), e.2⟩ -
        observerGainOperator c hc γ (outputOperator c hc (e : StateSpace)) := by
  change -observerGainOperator c hc γ (outputOperator c hc (e : StateSpace)) +
      hamiltonianOperator ω ⟨(e : StateSpace), e.2⟩ = _; abel

theorem stateXi_errorOperator (e : (errorOperator ω c hc γ).domain) (j : ℕ) :
    stateXi (errorOperator ω c hc γ e) j =
      ω j * stateEta (e : StateSpace) j -
        ∑ s : Fin r, γ s * c s j * outputOperator c hc (e : StateSpace) s := by
  rw [errorOperator_apply, stateXi_sub, lp.coeFn_sub, Pi.sub_apply, stateXi_hamiltonianOperator,
    stateXi_observerGainOperator, seqL2_sum_apply]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, rowVec_apply]; ring
theorem stateEta_errorOperator (e : (errorOperator ω c hc γ).domain) (j : ℕ) :
    stateEta (errorOperator ω c hc γ e) j = -ω j * stateXi (e : StateSpace) j := by
  rw [errorOperator_apply, stateEta_sub, stateEta_observerGainOperator, sub_zero,
    stateEta_hamiltonianOperator]

/-- Exact Lyapunov inner-product identity `⟪(A - F C) e, e⟫_ℝ = -∑ s, γ_s (C e)_s²`. -/
theorem inner_errorOperator_self (e : (errorOperator ω c hc γ).domain) :
    ⟪errorOperator ω c hc γ e, (e : StateSpace)⟫_ℝ =
      -∑ s : Fin r, γ s * (outputOperator c hc (e : StateSpace) s) ^ 2 := by
  rw [errorOperator_apply, inner_sub_left,
    inner_hamiltonianOperator_self ω ⟨(e : StateSpace), e.2⟩,
    inner_observerGain_comp_output_self, zero_sub]

/-- `errorOperator ω c hc γ` is closed for arbitrary gains `γ : Fin r → ℝ`. -/
theorem isClosed_errorOperator : (errorOperator ω c hc γ).IsClosed := by
  let P : StateSpace →L[ℝ] StateSpace :=
    -((observerGainOperator c hc γ).comp (outputOperator c hc))
  obtain ⟨T, hTgen, _⟩ := (hamiltonianSemigroup ω).exists_generator_eq_vadd P
  rw [hamiltonianSemigroup_generator] at hTgen
  change T.generator = errorOperator ω c hc γ at hTgen
  rw [← hTgen]; exact TauCeti.Semigroups.StronglyContinuousSemigroup.isClosed_generator T

variable {ω c hc γ}

theorem isDissipative_errorOperator (hγ : ∀ s : Fin r, 0 ≤ γ s) :
    TauCeti.Semigroups.IsDissipative (errorOperator ω c hc γ) :=
  (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).mpr fun e ↦ by
    rw [inner_errorOperator_self, neg_nonpos]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hγ s) (sq_nonneg _)

/-- For nonnegative gains `∀ s, 0 ≤ γ s`, `errorOperator ω c hc γ` is maximally dissipative. -/
theorem isMDissipative_errorOperator (hγ : ∀ s : Fin r, 0 ≤ γ s) :
    TauCeti.Semigroups.IsMDissipative (errorOperator ω c hc γ) := by
  let P : StateSpace →L[ℝ] StateSpace :=
    -((observerGainOperator c hc γ).comp (outputOperator c hc))
  have hshift : TauCeti.Semigroups.IsMDissipative
      (LinearPMap.subScalar (errorOperator ω c hc γ) ‖P‖) :=
    (isMDissipative_hamiltonianOperator ω).subScalar_vadd P
  obtain ⟨μ, _, hsurj⟩ := hshift.exists_smul_sub_surjective
  refine (isDissipative_errorOperator hγ).isMDissipative
    (lambda := μ + ‖P‖) (by linarith [norm_nonneg P]) fun y ↦ ?_
  obtain ⟨z, hz⟩ := hsurj y
  have hz_dom : (z : StateSpace) ∈ (errorOperator ω c hc γ).domain := by
    rw [← LinearPMap.subScalar_domain (errorOperator ω c hc γ) ‖P‖]; exact z.2
  refine ⟨⟨(z : StateSpace), hz_dom⟩, ?_⟩
  have hsub := LinearPMap.subScalar_apply (errorOperator ω c hc γ) ‖P‖ z
  dsimp only at hz; rw [hsub] at hz
  calc (μ + ‖P‖) • (z : StateSpace) - errorOperator ω c hc γ ⟨(z : StateSpace), hz_dom⟩
      = μ • (z : StateSpace) -
          (errorOperator ω c hc γ ⟨(z : StateSpace), hz_dom⟩ - ‖P‖ • (z : StateSpace)) := by module
    _ = y := hz

theorem isMDissipative_errorOperator_of_pos (hγ : ∀ s : Fin r, 0 < γ s) :
    TauCeti.Semigroups.IsMDissipative (errorOperator ω c hc γ) :=
  isMDissipative_errorOperator fun s ↦ (hγ s).le

/-- Contraction semigroup generated by `errorOperator ω c hc γ = A - F C` for `hγ`. -/
def errorContractionSemigroup (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (γ : Fin r → ℝ)
    (hγ : ∀ s : Fin r, 0 ≤ γ s) : TauCeti.Semigroups.ContractionSemigroup StateSpace :=
  (isMDissipative_errorOperator (ω := ω) (c := c) (hc := hc) (γ := γ) hγ).yosidaLimitSemigroup
    (by rw [errorOperator_domain]; exact dense_hamiltonianDomain ω)

/-- Underlying strongly continuous semigroup of `errorContractionSemigroup`. -/
def errorSemigroup (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (γ : Fin r → ℝ)
    (hγ : ∀ s : Fin r, 0 ≤ γ s) : TauCeti.Semigroups.StronglyContinuousSemigroup StateSpace :=
  (errorContractionSemigroup ω c hc γ hγ).toStronglyContinuousSemigroup

variable (ω c hc γ)

theorem errorSemigroup_def (hγ : ∀ s : Fin r, 0 ≤ γ s) :
    errorSemigroup ω c hc γ hγ =
      (errorContractionSemigroup ω c hc γ hγ).toStronglyContinuousSemigroup := rfl
@[simp] theorem errorContractionSemigroup_generator (hγ : ∀ s : Fin r, 0 ≤ γ s) :
    (errorContractionSemigroup ω c hc γ hγ).toStronglyContinuousSemigroup.generator =
      errorOperator ω c hc γ :=
  (isMDissipative_errorOperator hγ).yosidaLimitSemigroup_generator _
@[simp] theorem errorSemigroup_generator (hγ : ∀ s : Fin r, 0 ≤ γ s) :
    (errorSemigroup ω c hc γ hγ).generator = errorOperator ω c hc γ :=
  errorContractionSemigroup_generator ω c hc γ hγ
@[simp] theorem errorSemigroup_domain (hγ : ∀ s : Fin r, 0 ≤ γ s) :
    (errorSemigroup ω c hc γ hγ).domain = hamiltonianDomain ω := by
  rw [← (errorSemigroup ω c hc γ hγ).generator_domain, errorSemigroup_generator,
    errorOperator_domain]
theorem norm_errorSemigroup_realOperator_le_one (hγ : ∀ s : Fin r, 0 ≤ γ s) (t : ℝ) :
    ‖(errorSemigroup ω c hc γ hγ).realOperator t‖ ≤ 1 :=
  (errorContractionSemigroup ω c hc γ hγ).contracting_real t

end ObserverSection

/-! ### Plant, Observer, and Error Solutions via Duhamel's Formula -/

section SolutionsSection

variable {k r : ℕ}

/-- Mild solution predicate on `[0, ∞)` for the controlled plant `ż(t) = A z(t) + B u(t)`. -/
def IsPlantMildSolution (ω : ℕ → ℝ) (b : ℕ → Fin (k + 1) → ℝ)
    (hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2))
    (u : ℝ → EuclideanSpace ℝ (Fin (k + 1))) (z₀ : StateSpace) (z : ℝ → StateSpace) : Prop :=
  TauCeti.Semigroups.IsInhomogeneousMildSolution (hamiltonianOperator ω)
    (fun t ↦ inputOperator b hb (u t)) z₀ z
@[simp, grind =] theorem isPlantMildSolution_iff {ω : ℕ → ℝ} {b : ℕ → Fin (k + 1) → ℝ}
    {hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2)}
    {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))} {z₀ : StateSpace} {z : ℝ → StateSpace} :
    IsPlantMildSolution ω b hb u z₀ z ↔
      TauCeti.Semigroups.IsInhomogeneousMildSolution (hamiltonianOperator ω)
        (fun t ↦ inputOperator b hb (u t)) z₀ z := Iff.rfl

/-- Classical solution predicate on `[0, ∞)` for the controlled plant `ż(t) = A z(t) + B u(t)`. -/
def IsPlantClassicalSolution (ω : ℕ → ℝ) (b : ℕ → Fin (k + 1) → ℝ)
    (hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2))
    (u : ℝ → EuclideanSpace ℝ (Fin (k + 1))) (z₀ : StateSpace) (z : ℝ → StateSpace) : Prop :=
  TauCeti.Semigroups.IsInhomogeneousClassicalSolution (hamiltonianOperator ω)
    (fun t ↦ inputOperator b hb (u t)) z₀ z
@[simp, grind =] theorem isPlantClassicalSolution_iff {ω : ℕ → ℝ} {b : ℕ → Fin (k + 1) → ℝ}
    {hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2)}
    {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))} {z₀ : StateSpace} {z : ℝ → StateSpace} :
    IsPlantClassicalSolution ω b hb u z₀ z ↔
      TauCeti.Semigroups.IsInhomogeneousClassicalSolution (hamiltonianOperator ω)
        (fun t ↦ inputOperator b hb (u t)) z₀ z := Iff.rfl

/-- Output signal `y(t) = C z(t)` associated with a state trajectory `z : ℝ → StateSpace`. -/
def plantOutput (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (z : ℝ → StateSpace) (t : ℝ) :
    EuclideanSpace ℝ (Fin r) := outputOperator c hc (z t)
@[simp, grind =] theorem plantOutput_apply (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (z : ℝ → StateSpace) (t : ℝ) :
    plantOutput c hc z t = outputOperator c hc (z t) := rfl

/-- Mild solution predicate on `[0, ∞)` for `ż̄(t) = (A - F C) z̄(t) + B u(t) + F y(t)`. -/
def IsObserverMildSolution (ω : ℕ → ℝ) (b : ℕ → Fin (k + 1) → ℝ)
    (hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2)) (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (γ : Fin r → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin (k + 1))) (y : ℝ → EuclideanSpace ℝ (Fin r))
    (zBar₀ : StateSpace) (zBar : ℝ → StateSpace) : Prop :=
  TauCeti.Semigroups.IsInhomogeneousMildSolution (errorOperator ω c hc γ)
    (fun t ↦ inputOperator b hb (u t) + observerGainOperator c hc γ (y t)) zBar₀ zBar
@[simp, grind =] theorem isObserverMildSolution_iff {ω : ℕ → ℝ} {b : ℕ → Fin (k + 1) → ℝ}
    {hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2)} {c : Fin r → ℕ → ℝ}
    {hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)} {γ : Fin r → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))} {y : ℝ → EuclideanSpace ℝ (Fin r)}
    {zBar₀ : StateSpace} {zBar : ℝ → StateSpace} :
    IsObserverMildSolution ω b hb c hc γ u y zBar₀ zBar ↔
      TauCeti.Semigroups.IsInhomogeneousMildSolution (errorOperator ω c hc γ)
        (fun t ↦ inputOperator b hb (u t) + observerGainOperator c hc γ (y t)) zBar₀ zBar :=
  Iff.rfl

/-- Classical solution predicate on `[0, ∞)` for the Luenberger observer. -/
def IsObserverClassicalSolution (ω : ℕ → ℝ) (b : ℕ → Fin (k + 1) → ℝ)
    (hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2)) (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (γ : Fin r → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin (k + 1))) (y : ℝ → EuclideanSpace ℝ (Fin r))
    (zBar₀ : StateSpace) (zBar : ℝ → StateSpace) : Prop :=
  TauCeti.Semigroups.IsInhomogeneousClassicalSolution (errorOperator ω c hc γ)
    (fun t ↦ inputOperator b hb (u t) + observerGainOperator c hc γ (y t)) zBar₀ zBar
@[simp, grind =] theorem isObserverClassicalSolution_iff {ω : ℕ → ℝ} {b : ℕ → Fin (k + 1) → ℝ}
    {hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2)} {c : Fin r → ℕ → ℝ}
    {hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)} {γ : Fin r → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))} {y : ℝ → EuclideanSpace ℝ (Fin r)}
    {zBar₀ : StateSpace} {zBar : ℝ → StateSpace} :
    IsObserverClassicalSolution ω b hb c hc γ u y zBar₀ zBar ↔
      TauCeti.Semigroups.IsInhomogeneousClassicalSolution (errorOperator ω c hc γ)
        (fun t ↦ inputOperator b hb (u t) + observerGainOperator c hc γ (y t)) zBar₀ zBar :=
  Iff.rfl

/-- Mild solution predicate on `[0, ∞)` for the error equation `ė(t) = (A - F C) e(t)`. -/
def IsErrorMildSolution (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (γ : Fin r → ℝ)
    (e₀ : StateSpace) (e : ℝ → StateSpace) : Prop :=
  TauCeti.Semigroups.IsMildSolution (errorOperator ω c hc γ) e₀ e
@[simp, grind =] theorem isErrorMildSolution_iff {ω : ℕ → ℝ} {c : Fin r → ℕ → ℝ}
    {hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)} {γ : Fin r → ℝ}
    {e₀ : StateSpace} {e : ℝ → StateSpace} :
    IsErrorMildSolution ω c hc γ e₀ e ↔
      TauCeti.Semigroups.IsMildSolution (errorOperator ω c hc γ) e₀ e := Iff.rfl

/-- Classical solution predicate on `[0, ∞)` for `ė(t) = (A - F C) e(t)`. -/
def IsErrorClassicalSolution (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (γ : Fin r → ℝ)
    (e₀ : StateSpace) (e : ℝ → StateSpace) : Prop :=
  TauCeti.Semigroups.IsClassicalSolution (errorOperator ω c hc γ) e₀ e
@[simp, grind =] theorem isErrorClassicalSolution_iff {ω : ℕ → ℝ} {c : Fin r → ℕ → ℝ}
    {hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)} {γ : Fin r → ℝ}
    {e₀ : StateSpace} {e : ℝ → StateSpace} :
    IsErrorClassicalSolution ω c hc γ e₀ e ↔
      TauCeti.Semigroups.IsClassicalSolution (errorOperator ω c hc γ) e₀ e := Iff.rfl

theorem isPlantMildSolution_duhamel (ω : ℕ → ℝ) (b : ℕ → Fin (k + 1) → ℝ)
    (hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2))
    {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))} (hu : ContinuousOn u (Set.Ici 0)) (z₀ : StateSpace) :
    IsPlantMildSolution ω b hb u z₀
      ((hamiltonianSemigroup ω).toStronglyContinuousSemigroup.duhamel
        (fun t ↦ inputOperator b hb (u t)) z₀) := by
  rw [isPlantMildSolution_iff, ← hamiltonianSemigroup_generator ω]
  exact (hamiltonianSemigroup ω).toStronglyContinuousSemigroup.isInhomogeneousMildSolution_duhamel
    ((inputOperator b hb).continuous.comp_continuousOn hu) z₀

theorem isObserverMildSolution_duhamel (ω : ℕ → ℝ) (b : ℕ → Fin (k + 1) → ℝ)
    (hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2)) (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (γ : Fin r → ℝ)
    (hγ : ∀ s : Fin r, 0 ≤ γ s) {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))}
    {y : ℝ → EuclideanSpace ℝ (Fin r)} (hu : ContinuousOn u (Set.Ici 0))
    (hy : ContinuousOn y (Set.Ici 0)) (zBar₀ : StateSpace) :
    IsObserverMildSolution ω b hb c hc γ u y zBar₀
      ((errorSemigroup ω c hc γ hγ).duhamel
        (fun t ↦ inputOperator b hb (u t) + observerGainOperator c hc γ (y t)) zBar₀) := by
  rw [isObserverMildSolution_iff, ← errorSemigroup_generator ω c hc γ hγ]
  exact (errorSemigroup ω c hc γ hγ).isInhomogeneousMildSolution_duhamel
    (((inputOperator b hb).continuous.comp_continuousOn hu).add
      ((observerGainOperator c hc γ).continuous.comp_continuousOn hy)) zBar₀

private theorem IsPlantMildSolution.isObserverMildSolution_self {ω : ℕ → ℝ}
    {b : ℕ → Fin (k + 1) → ℝ} {hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2)}
    (c : Fin r → ℕ → ℝ) (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (γ : Fin r → ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))} {z₀ : StateSpace} {z : ℝ → StateSpace}
    (hz : IsPlantMildSolution ω b hb u z₀ z) :
    IsObserverMildSolution ω b hb c hc γ u (plantOutput c hc z) z₀ z := by
  rw [isPlantMildSolution_iff] at hz
  rw [isObserverMildSolution_iff, TauCeti.Semigroups.isInhomogeneousMildSolution_iff]
  let FC : StateSpace →L[ℝ] StateSpace := (observerGainOperator c hc γ).comp (outputOperator c hc)
  have hFC_cont : ContinuousOn (fun t ↦ FC (z t)) (Set.Ici 0) :=
    FC.continuous.comp_continuousOn hz.continuousOn
  refine ⟨inferInstance, hz.continuousOn_forcing.add hFC_cont, hz.continuousOn, hz.apply_zero,
    fun t ht ↦ ⟨hz.integral_mem_domain ht, ?_⟩⟩
  have hint {g : ℝ → StateSpace} (hg : ContinuousOn g (Set.Ici 0)) :
      IntegrableOn g (Set.Ioc 0 t) volume :=
    ((hg.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [errorOperator_apply, hz.map_integral_eq ht]
  have hcomm : observerGainOperator c hc γ (outputOperator c hc (∫ s in Set.Ioc 0 t, z s)) =
      ∫ s in Set.Ioc 0 t, FC (z s) := (FC.integral_comp_comm (hint hz.continuousOn)).symm
  rw [hcomm, sub_sub, ← integral_add (hint hz.continuousOn_forcing) (hint hFC_cont)]; simp [FC]

/-- Control-independent error decoupling for mild solutions. -/
theorem IsPlantMildSolution.sub_observer {ω : ℕ → ℝ} {b : ℕ → Fin (k + 1) → ℝ}
    {hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2)} {c : Fin r → ℕ → ℝ}
    {hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)} {γ : Fin r → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))} {z₀ zBar₀ : StateSpace} {z zBar : ℝ → StateSpace}
    (hz : IsPlantMildSolution ω b hb u z₀ z)
    (hzBar : IsObserverMildSolution ω b hb c hc γ u (plantOutput c hc z) zBar₀ zBar) :
    IsErrorMildSolution ω c hc γ (z₀ - zBar₀) (z - zBar) :=
  (hz.isObserverMildSolution_self c hc γ).sub_same_forcing hzBar

/-- Control-independent error decoupling for classical solutions. -/
theorem IsPlantClassicalSolution.sub_observer {ω : ℕ → ℝ} {b : ℕ → Fin (k + 1) → ℝ}
    {hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2)} {c : Fin r → ℕ → ℝ}
    {hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)} {γ : Fin r → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))} {z₀ zBar₀ : StateSpace} {z zBar : ℝ → StateSpace}
    (hz : IsPlantClassicalSolution ω b hb u z₀ z)
    (hzBar : IsObserverClassicalSolution ω b hb c hc γ u (plantOutput c hc z) zBar₀ zBar) :
    IsErrorClassicalSolution ω c hc γ (z₀ - zBar₀) (z - zBar) := by
  rw [isPlantClassicalSolution_iff,
    TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff] at hz
  have hz_obs : IsObserverClassicalSolution ω b hb c hc γ u (plantOutput c hc z) z₀ z := by
    rw [isObserverClassicalSolution_iff, TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff]
    obtain ⟨hz0, z', hz'_cont, hderiv⟩ := hz
    refine ⟨hz0, z', hz'_cont, fun t ht ↦ ?_⟩
    obtain ⟨hzt, hd, heq⟩ := hderiv t ht
    refine ⟨hzt, hd, ?_⟩; rw [heq, errorOperator_apply, plantOutput_apply]; abel
  exact hz_obs.sub_same_forcing hzBar

/-- Estimation error `z(t) - zBar(t)` equals `(errorSemigroup ω c hc γ hγ).realOperator t
(z₀ - zBar₀)` for all `0 ≤ t`. -/
theorem plant_sub_observer_eq_errorSemigroup {ω : ℕ → ℝ} {b : ℕ → Fin (k + 1) → ℝ}
    {hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2)} {c : Fin r → ℕ → ℝ}
    {hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)} {γ : Fin r → ℝ}
    (hγ : ∀ s : Fin r, 0 ≤ γ s) {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))}
    {z₀ zBar₀ : StateSpace} {z zBar : ℝ → StateSpace}
    (hz : IsPlantMildSolution ω b hb u z₀ z)
    (hzBar : IsObserverMildSolution ω b hb c hc γ u (plantOutput c hc z) zBar₀ zBar)
    {t : ℝ} (ht : 0 ≤ t) :
    z t - zBar t = (errorSemigroup ω c hc γ hγ).realOperator t (z₀ - zBar₀) := by
  have herr : TauCeti.Semigroups.IsMildSolution (errorSemigroup ω c hc γ hγ).generator
      (z₀ - zBar₀) (z - zBar) := by rw [errorSemigroup_generator]; exact hz.sub_observer hzBar
  exact herr.eq_realOperator ht

/-- Equivalence `‖z(t) - zBar(t)‖ → 0 ↔ ‖e(t)‖ → 0` as `t → +∞`. -/
theorem tendsto_plant_sub_observer_iff_error {ω : ℕ → ℝ} {b : ℕ → Fin (k + 1) → ℝ}
    {hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2)} {c : Fin r → ℕ → ℝ}
    {hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)} {γ : Fin r → ℝ}
    (hγ : ∀ s : Fin r, 0 ≤ γ s) {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))}
    {z₀ zBar₀ : StateSpace} {z zBar e : ℝ → StateSpace}
    (hz : IsPlantMildSolution ω b hb u z₀ z)
    (hzBar : IsObserverMildSolution ω b hb c hc γ u (plantOutput c hc z) zBar₀ zBar)
    (he : IsErrorMildSolution ω c hc γ (z₀ - zBar₀) e) :
    Tendsto (fun t : ℝ ↦ ‖z t - zBar t‖) atTop (𝓝 0) ↔
      Tendsto (fun t : ℝ ↦ ‖e t‖) atTop (𝓝 0) := by
  have he' : TauCeti.Semigroups.IsMildSolution (errorSemigroup ω c hc γ hγ).generator
      (z₀ - zBar₀) e := by rwa [errorSemigroup_generator]
  refine tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [plant_sub_observer_eq_errorSemigroup hγ hz hzBar ht, he'.eq_realOperator ht]

end SolutionsSection

/-! ### 5. Differential and Integral Energy Dissipation Identities -/

section EnergySection

variable {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ)
  (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) {γ : Fin r → ℝ}

/-- Differential energy identity along classical `errorSemigroup` trajectories in `D(A)`. -/
theorem hasDerivWithinAt_norm_sq_errorSemigroup (hγ : ∀ s : Fin r, 0 ≤ γ s) {e₀ : StateSpace}
    (he₀ : e₀ ∈ hamiltonianDomain ω) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ : ℝ ↦ ‖(errorSemigroup ω c hc γ hγ).realOperator τ e₀‖ ^ 2)
      (-2 * ∑ s : Fin r,
        γ s * (outputOperator c hc ((errorSemigroup ω c hc γ hγ).realOperator t e₀) s) ^ 2)
      (Set.Ici 0) t := by
  set S := errorSemigroup ω c hc γ hγ
  have he₀_dom : e₀ ∈ S.domain := by rwa [errorSemigroup_domain]
  have het_dom : S.realOperator t e₀ ∈ (errorOperator ω c hc γ).domain := by
    have h1 := S.realOperator_mem_domain (s := t) he₀_dom; rwa [errorSemigroup_domain] at h1
  have horbit : HasDerivWithinAt (fun τ : ℝ ↦ S.realOperator τ e₀)
      (errorOperator ω c hc γ ⟨S.realOperator t e₀, het_dom⟩) (Set.Ici 0) t := by
    have h := S.realOperator_hasDerivWithinAt_Ici ⟨e₀, he₀_dom⟩ ht
    have hgen_eq : S.generator ⟨S.realOperator t e₀,
        by rw [S.generator_domain]; exact S.realOperator_mem_domain he₀_dom⟩ =
        errorOperator ω c hc γ ⟨S.realOperator t e₀, het_dom⟩ :=
      LinearPMap.congr_fun (errorSemigroup_generator ω c hc γ hγ) _ het_dom
    rwa [hgen_eq] at h
  have hinner := horbit.inner ℝ horbit
  have hfn : (fun τ : ℝ ↦ ⟪S.realOperator τ e₀, S.realOperator τ e₀⟫_ℝ) =
      fun τ : ℝ ↦ ‖S.realOperator τ e₀‖ ^ 2 := funext fun τ ↦ real_inner_self_eq_norm_sq _
  rw [hfn] at hinner; refine hinner.congr_deriv ?_
  have hcomm : ⟪S.realOperator t e₀, errorOperator ω c hc γ ⟨S.realOperator t e₀, het_dom⟩⟫_ℝ =
      ⟪errorOperator ω c hc γ ⟨S.realOperator t e₀, het_dom⟩, S.realOperator t e₀⟫_ℝ :=
    real_inner_comm _ _
  rw [hcomm, ← two_mul, inner_errorOperator_self ω c hc γ ⟨S.realOperator t e₀, het_dom⟩]; ring

private theorem continuous_sum_output_sq (hγ : ∀ s : Fin r, 0 ≤ γ s) (x : StateSpace) :
    Continuous fun τ : ℝ ↦ ∑ p : Fin r,
      γ p * (outputOperator c hc ((errorSemigroup ω c hc γ hγ).realOperator τ x) p) ^ 2 := by
  have horb := (errorSemigroup ω c hc γ hγ).continuous_realOperator_apply x
  change Continuous fun τ ↦ ∑ p : Fin r, γ p * ((EuclideanSpace.proj p ∘
    outputOperator c hc) ((errorSemigroup ω c hc γ hγ).realOperator τ x)) ^ 2
  fun_prop

private theorem norm_sq_sub_errorSemigroup_eq_integral_of_mem_domain
    (hγ : ∀ s : Fin r, 0 ≤ γ s) {e₀ : StateSpace} (he₀ : e₀ ∈ hamiltonianDomain ω)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖(errorSemigroup ω c hc γ hγ).realOperator t e₀‖ ^ 2 -
        ‖(errorSemigroup ω c hc γ hγ).realOperator s e₀‖ ^ 2 =
      -2 * ∫ τ in Set.Ioc s t, ∑ p : Fin r,
        γ p * (outputOperator c hc ((errorSemigroup ω c hc γ hγ).realOperator τ e₀) p) ^ 2 := by
  set S := errorSemigroup ω c hc γ hγ
  let g : ℝ → ℝ := fun τ ↦ ∑ p : Fin r, γ p * (outputOperator c hc (S.realOperator τ e₀) p) ^ 2
  have hg_cont : Continuous g := continuous_sum_output_sq ω c hc hγ e₀
  have hφ_cont : ContinuousOn (fun τ : ℝ ↦ ‖S.realOperator τ e₀‖ ^ 2) (Set.Icc s t) :=
    (((S.continuous_realOperator_apply e₀).norm).pow 2).continuousOn
  have hderiv : ∀ τ ∈ Set.Ioo s t, HasDerivWithinAt (fun u : ℝ ↦ ‖S.realOperator u e₀‖ ^ 2)
      (-2 * g τ) (Set.Ioi τ) τ := fun τ hτ ↦
    (hasDerivWithinAt_norm_sq_errorSemigroup ω c hc hγ he₀ (hs.trans hτ.1.le)).mono
      (Ioi_subset_Ici (hs.trans hτ.1.le))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst hφ_cont hderiv
    ((continuous_const.mul hg_cont).intervalIntegrable s t)
  rw [← hftc, intervalIntegral.integral_of_le hst, integral_const_mul]

/-- Integral energy dissipation identity on `[s, t]` (`0 ≤ s ≤ t`) for EVERY `e₀ : StateSpace`. -/
theorem norm_sq_sub_errorSemigroup_eq_integral (hγ : ∀ s : Fin r, 0 ≤ γ s) (e₀ : StateSpace)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖(errorSemigroup ω c hc γ hγ).realOperator t e₀‖ ^ 2 -
        ‖(errorSemigroup ω c hc γ hγ).realOperator s e₀‖ ^ 2 =
      -2 * ∫ τ in Set.Ioc s t, ∑ p : Fin r,
        γ p * (outputOperator c hc ((errorSemigroup ω c hc γ hγ).realOperator τ e₀) p) ^ 2 := by
  set S := errorSemigroup ω c hc γ hγ
  let F : StateSpace → ℝ → ℝ := fun x τ ↦
    ∑ p : Fin r, γ p * (outputOperator c hc (S.realOperator τ x) p) ^ 2
  let L : StateSpace → ℝ := fun x ↦ ‖S.realOperator t x‖ ^ 2 - ‖S.realOperator s x‖ ^ 2
  let R : StateSpace → ℝ := fun x ↦ -2 * ∫ τ in Set.Ioc s t, F x τ
  have hL_cont : Continuous L :=
    (((S.realOperator t).continuous.norm).pow 2).sub (((S.realOperator s).continuous.norm).pow 2)
  have hR_cont : Continuous R := by
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_)
    let M : ℝ := ∑ p : Fin r, |γ p| * (‖outputOperator c hc‖ * (‖x₀‖ + 1)) ^ 2
    refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ M)
      (Eventually.of_forall fun x ↦ (continuous_sum_output_sq ω c hc hγ x).aestronglyMeasurable)
      ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
      refine Eventually.of_forall fun τ ↦ ?_
      have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hx; linarith [norm_sub_norm_le x x₀]
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hγ p) (sq_nonneg _))]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hS_le : ‖S.realOperator τ x‖ ≤ ‖x₀‖ + 1 :=
        ((S.realOperator τ).le_opNorm x).trans ((mul_le_mul
          (norm_errorSemigroup_realOperator_le_one ω c hc γ hγ τ) hx_norm (norm_nonneg x)
          zero_le_one).trans_eq (one_mul _))
      have hp_abs : |outputOperator c hc (S.realOperator τ x) p| ≤
          ‖outputOperator c hc (S.realOperator τ x)‖ := by
        simpa only [Real.norm_eq_abs] using
          PiLp.norm_apply_le (outputOperator c hc (S.realOperator τ x)) p
      have hp_le : |outputOperator c hc (S.realOperator τ x) p| ≤
          ‖outputOperator c hc‖ * (‖x₀‖ + 1) :=
        hp_abs.trans (((outputOperator c hc).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hS_le (norm_nonneg _)))
      have hp_sq : (outputOperator c hc (S.realOperator τ x) p) ^ 2 ≤
          (‖outputOperator c hc‖ * (‖x₀‖ + 1)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp_le 2
      exact mul_le_mul (le_abs_self (γ p)) hp_sq (sq_nonneg _) (abs_nonneg _)
    · refine Eventually.of_forall fun τ ↦ ?_
      have hcont_x : Continuous (fun x : StateSpace ↦ F x τ) := by
        change Continuous (fun x ↦ ∑ p : Fin r, γ p *
          (((EuclideanSpace.proj p).comp ((outputOperator c hc).comp (S.realOperator τ))) x) ^ 2)
        fun_prop
      exact hcont_x.continuousAt
  have heq_dom : ∀ x ∈ (hamiltonianDomain ω : Set StateSpace), L x = R x := fun x hx ↦
    norm_sq_sub_errorSemigroup_eq_integral_of_mem_domain ω c hc hγ hx hs hst
  exact ((isClosed_eq hL_cont hR_cont).closure_subset_iff.mpr heq_dom)
    ((dense_hamiltonianDomain ω) e₀)

/-- Norm monotonicity `‖e(t)‖ ≤ ‖e(s)‖` for `0 ≤ s ≤ t` along any `errorSemigroup` trajectory. -/
theorem norm_errorSemigroup_anti (hγ : ∀ s : Fin r, 0 ≤ γ s) (e₀ : StateSpace)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖(errorSemigroup ω c hc γ hγ).realOperator t e₀‖ ≤
      ‖(errorSemigroup ω c hc γ hγ).realOperator s e₀‖ := by
  set S := errorSemigroup ω c hc γ hγ
  have hadd : S.realOperator t e₀ = S.realOperator (t - s) (S.realOperator s e₀) := by
    rw [← S.realOperator_add_apply (t - s) s (sub_nonneg.mpr hst) hs, sub_add_cancel]
  rw [hadd]
  exact ((S.realOperator _).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
    (norm_errorSemigroup_realOperator_le_one ω c hc γ hγ (t - s)) (norm_nonneg _)).trans_eq
    (one_mul _))

/-- Under strictly positive gains, any constant-norm `errorSemigroup` orbit satisfies
`C(e(t)) = 0`. -/
theorem outputOperator_errorSemigroup_eq_zero_of_norm_eq
    (hγ : ∀ p : Fin r, 0 ≤ γ p) (hγ_pos : ∀ p : Fin r, 0 < γ p) {e₀ : StateSpace}
    (hnorm : ∀ t : ℝ, 0 ≤ t → ‖(errorSemigroup ω c hc γ hγ).realOperator t e₀‖ = ‖e₀‖)
    {t : ℝ} (ht : 0 ≤ t) :
    outputOperator c hc ((errorSemigroup ω c hc γ hγ).realOperator t e₀) = 0 := by
  set S := errorSemigroup ω c hc γ hγ
  let g : ℝ → ℝ := fun τ ↦ ∑ p : Fin r, γ p * (outputOperator c hc (S.realOperator τ e₀) p) ^ 2
  have hg_cont : Continuous g := continuous_sum_output_sq ω c hc hγ e₀
  have hg_zero : g t = 0 := by
    have hg_nn : 0 ≤ g t := Finset.sum_nonneg fun p _ ↦ mul_nonneg (hγ p) (sq_nonneg _)
    by_contra hne
    have hgt_pos : 0 < g t := lt_of_le_of_ne hg_nn (Ne.symm hne)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g t / 2)
      (half_pos hgt_pos)
    have hle : t ≤ t + δ / 2 := by linarith
    have hint_eq := norm_sq_sub_errorSemigroup_eq_integral ω c hc hγ e₀ ht hle
    rw [hnorm (t + δ / 2) (by linarith), hnorm t ht, sub_self] at hint_eq
    have hint_zero : ∫ τ in Set.Ioc t (t + δ / 2), g τ = 0 := by linarith
    have hg_int : IntegrableOn g (Set.Ioc t (t + δ / 2)) volume :=
      (hg_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hc_int : IntegrableOn (fun _ : ℝ ↦ g t / 2) (Set.Ioc t (t + δ / 2)) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmono : ∫ τ in Set.Ioc t (t + δ / 2), (g t / 2) ≤
        ∫ τ in Set.Ioc t (t + δ / 2), g τ := by
      refine setIntegral_mono_on hc_int hg_int measurableSet_Ioc fun τ hτ ↦ ?_
      have hdist : dist τ t < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ.1)]; linarith [hτ.2]
      have hnear := hδ hdist; rw [Real.dist_eq] at hnear; linarith [abs_lt.mp hnear]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul, hint_zero] at hmono
    linarith [mul_pos (by linarith : 0 < t + δ / 2 - t) (half_pos hgt_pos)]
  have hsum_eq := (Finset.sum_eq_zero_iff_of_nonneg
    (fun p _ ↦ mul_nonneg (hγ p) (sq_nonneg _))).mp hg_zero
  ext p; simp only [PiLp.zero_apply]
  rcases mul_eq_zero.mp (hsum_eq p (Finset.mem_univ p)) with hγ0 | hsq0
  · linarith [hγ_pos p]
  · exact sq_eq_zero_iff.mp hsq0

theorem errorSemigroup_eq_hamiltonianSemigroup_of_output_eq_zero
    (hγ : ∀ p : Fin r, 0 ≤ γ p) {e₀ : StateSpace}
    (hout : ∀ τ : ℝ, 0 ≤ τ →
      outputOperator c hc ((errorSemigroup ω c hc γ hγ).realOperator τ e₀) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (errorSemigroup ω c hc γ hγ).realOperator t e₀ =
      (hamiltonianSemigroup ω).toStronglyContinuousSemigroup.realOperator t e₀ := by
  let P : StateSpace →L[ℝ] StateSpace :=
    -((observerGainOperator c hc γ).comp (outputOperator c hc))
  have hgen : (errorSemigroup ω c hc γ hγ).generator =
      (P : StateSpace →ₗ[ℝ] StateSpace) +ᵥ
        (hamiltonianSemigroup ω).toStronglyContinuousSemigroup.generator := by
    rw [errorSemigroup_generator, hamiltonianSemigroup_generator, errorOperator_def]
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_eq_duhamel_of_generator_eq_vadd
    hgen e₀ ht, TauCeti.Semigroups.StronglyContinuousSemigroup.duhamel_apply]
  have hcongr : Set.EqOn (fun s : ℝ ↦
      (hamiltonianSemigroup ω).toStronglyContinuousSemigroup.realOperator (t - s)
        (P ((errorSemigroup ω c hc γ hγ).realOperator s e₀))) (fun _ ↦ 0) (Set.Ioc 0 t) :=
    fun s hs ↦ by simp [P, hout s hs.1.le]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_zero, add_zero]

/-- Under strictly positive gains, any constant-norm `errorSemigroup` trajectory lies in `ker C`
and evolves by the unperturbed Hamiltonian semigroup `e^{tA} e₀`. -/
theorem errorSemigroup_eq_hamiltonianSemigroup_of_norm_eq
    (hγ : ∀ p : Fin r, 0 ≤ γ p) (hγ_pos : ∀ p : Fin r, 0 < γ p) {e₀ : StateSpace}
    (hnorm : ∀ t : ℝ, 0 ≤ t → ‖(errorSemigroup ω c hc γ hγ).realOperator t e₀‖ = ‖e₀‖)
    {t : ℝ} (ht : 0 ≤ t) :
    outputOperator c hc ((hamiltonianSemigroup ω).toStronglyContinuousSemigroup.realOperator t e₀) =
        0 ∧
      (errorSemigroup ω c hc γ hγ).realOperator t e₀ =
        (hamiltonianSemigroup ω).toStronglyContinuousSemigroup.realOperator t e₀ := by
  have hout : ∀ τ : ℝ, 0 ≤ τ →
      outputOperator c hc ((errorSemigroup ω c hc γ hγ).realOperator τ e₀) = 0 :=
    fun τ hτ ↦ outputOperator_errorSemigroup_eq_zero_of_norm_eq ω c hc hγ hγ_pos hnorm hτ
  have heq := errorSemigroup_eq_hamiltonianSemigroup_of_output_eq_zero ω c hc hγ hout ht
  exact ⟨heq ▸ hout t ht, heq⟩

end EnergySection

/-! ### 6. Joint Intended-Domain Non-Vacuity Witness -/

/-- Non-degenerate infinite-dimensional witness inhabiting `IsStrictlyIncreasingPositive`,
column-square-summable `b`, row-square-summable `c` with nonvanishing modal entries, and
positive gains `γ`. -/
theorem exists_hamiltonian_observer_model_witness :
    ∃ (ω : ℕ → ℝ) (b : ℕ → Fin 1 → ℝ) (c : Fin 1 → ℕ → ℝ) (γ : Fin 1 → ℝ),
      IsStrictlyIncreasingPositive ω ∧
      Summable (fun j : ℕ ↦ 1 / (ω j) ^ 2) ∧
      (∀ i : Fin 1, Summable (fun j : ℕ ↦ (b j i) ^ 2)) ∧
      (∀ s : Fin 1, Summable (fun j : ℕ ↦ (c s j) ^ 2)) ∧
      (∀ j : ℕ, ∃ s : Fin 1, c s j ≠ 0) ∧
      (∀ s : Fin 1, 0 < γ s) := by
  have hsum : Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ 2) := by
    have hp : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hp
  have hsq : Summable (fun j : ℕ ↦ (1 / ((j : ℝ) + 1)) ^ 2) :=
    hsum.congr fun j ↦ by simp
  refine ⟨fun j ↦ (j : ℝ) + 1, fun j _ ↦ 1 / ((j : ℝ) + 1), fun _ j ↦ 1 / ((j : ℝ) + 1),
    fun _ ↦ 1, ⟨fun j ↦ by positivity, fun i j hij ↦ by
      have h : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      linarith⟩,
    hsum, fun _ ↦ hsq, fun _ ↦ hsq, fun j ↦ ⟨0, one_div_ne_zero (by positivity)⟩,
    fun _ ↦ zero_lt_one⟩

end Papers.arxiv_2211_01918
