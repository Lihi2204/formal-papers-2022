module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Hao, Xuxin Huang, Chunjing Jia,
   Cheng Peng, "A quantum-inspired tensor network method for constrained combinatorial
   optimization problems", arXiv:2203.15246, https://arxiv.org/abs/2203.15246, DOI:
   https://doi.org/10.3389/fphy.2022.906590. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2203_15246.TensorNetwork

import CslibFrontier.Foundations.Analysis.ODE.LinearFlow
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Imaginary Time Evolution, Ground-State Convergence, and Degeneracy-Breaking Readout

Formalizes Section 2.4 (`main.tex:162-189`, Eqs. 13–16) and the local ITE gate update of Fig. 4(a)
(`main.tex:256`) of Tianyi Hao, Xuxin Huang, Chunjing Jia, and Cheng Peng, *A quantum-inspired
tensor network method for constrained combinatorial optimization problems* (`arXiv:2203.15246`).

## Main definitions

- `Papers.arxiv_2203_15246.iteOperator`: the genuine operator exponential `e^{-τ H}` defined via
  Mathlib's `NormedSpace.exp`.
- `Papers.arxiv_2203_15246.iteState`: the normalized imaginary-time-evolved state
  `e^{-τ H} |Ψ_0⟩ / ‖e^{-τ H} |Ψ_0⟩‖` (Eq. 13).
- `Papers.arxiv_2203_15246.groundSet` and `Papers.arxiv_2203_15246.groundUniformState`:
  the set `V⋆ = argmin_{x ∈ S} a x` of optimal feasible configurations and its normalized uniform
  superposition.
- `Papers.arxiv_2203_15246.pauliZReadout`: Pauli-`Z` spin magnetic moment readout
  `x⋆_i = 1(⟨Ψ | Z_i | Ψ⟩ / ⟨Ψ | Ψ⟩ < 0)` (Eq. 14).
- `Papers.arxiv_2203_15246.modifiedZMatrix`, `Papers.arxiv_2203_15246.modifiedZOp`, and
  `Papers.arxiv_2203_15246.modifiedZReadout`: modified degeneracy-breaking measurement operator
  `Z̃_i = diag(α, -1)` (`α > 1`) and thresholded readout `< β` (Eqs. 15–16).
- `Papers.arxiv_2203_15246.IsFreeDegenerate`: free single-variable degeneracy predicate.

## Main results

- `Papers.arxiv_2203_15246.iteOperator_diagHamiltonian` and
  `Papers.arxiv_2203_15246.iteOperator_linearHamiltonianEq4_cspState`: exact diagonal formula
  and zero-Trotter-error absorption of `e^{-τ H}` into the local tensor network state.
- `Papers.arxiv_2203_15246.tendsto_iteState_general`,
  `Papers.arxiv_2203_15246.tendsto_iteState_csp`, and
  `Papers.arxiv_2203_15246.tendsto_iteState_unique`: norm convergence `lim_{τ → ∞} |Ψ(τ)⟩` to
  the projected ground state (Eq. 13), plus quantitative energy-gap decay
  `Papers.arxiv_2203_15246.iteState_excited_prob_le_of_gap`.
- `Papers.arxiv_2203_15246.eventually_pauliZReadout_iteState_eq_unique`: exact recovery of a
  unique optimal solution via Pauli-`Z` readout (Eq. 14) for all sufficiently large `τ`.
- `Papers.arxiv_2203_15246.rayleighQuotient_modifiedZOp_freeDegenerate`,
  `Papers.arxiv_2203_15246.modifiedZReadout_mem_groundSet_of_independent_degeneracy`, and
  `Papers.arxiv_2203_15246.eventually_modifiedZReadout_iteState_eq_of_independent`: exact
  degeneracy resolution favoring `0` for `α > 1` and `-1 < β < (α - 1) / 2` (Eqs. 15–16), paired
  with `Papers.arxiv_2203_15246.coupled_degeneracy_marginal_note_witness` for coupled
  degeneracies (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2203_15246

open scoped ComplexOrder InnerProductSpace Topology
open Cslib.Logic.PL Cslib.Quantum Filter Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Imaginary time evolution operator `e^{-τ H}` -/

/-- Imaginary time evolution (ITE) operator `e^{-τ H}` defined via the Banach-algebra exponential
`NormedSpace.exp` (`main.tex:166, 168`). -/
noncomputable def iteOperator
    (H : EuclideanSpace ℂ (V → Bool) →L[ℂ] EuclideanSpace ℂ (V → Bool)) (τ : ℝ) :
    EuclideanSpace ℂ (V → Bool) →L[ℂ] EuclideanSpace ℂ (V → Bool) :=
  NormedSpace.exp ((-τ : ℂ) • H)

/-- Exact action of `iteOperator` on any diagonal problem Hamiltonian `diagHamiltonian a`:
`e^{-τ diag(a)} = diag(e^{-τ a})`. -/
theorem iteOperator_diagHamiltonian (a : (V → Bool) → ℝ) (τ : ℝ) :
    iteOperator (diagHamiltonian a) τ = diagHamiltonian (fun x ↦ Real.exp (-τ * a x)) := by
  rw [iteOperator, show (-τ : ℂ) = ((-τ : ℝ) : ℂ) by push_cast; rfl, diagHamiltonian_smul,
    diagHamiltonian_eq_toEuclideanCLM, diagHamiltonian_eq_toEuclideanCLM,
    ← Matrix.toEuclideanCLM_exp]
  congr 1
  rw [Matrix.exp_diagonal, Pi.exp_def]
  congr 1
  funext x
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]

/-- Coordinate action of `e^{-τ H}` for a diagonal Hamiltonian. -/
@[simp]
theorem iteOperator_diagHamiltonian_apply_ofLp (a : (V → Bool) → ℝ) (τ : ℝ)
    (ψ : EuclideanSpace ℂ (V → Bool)) (x : V → Bool) :
    (iteOperator (diagHamiltonian a) τ ψ).ofLp x = (Real.exp (-τ * a x) : ℂ) * ψ.ofLp x := by
  rw [iteOperator_diagHamiltonian, diagHamiltonian_apply_ofLp]

/-- Zero-Trotter-error product factorization for two diagonal Hamiltonians:
`e^{-τ (H_1 + H_2)} = e^{-τ H_1} * e^{-τ H_2}`. -/
theorem iteOperator_add_diagHamiltonian (a b : (V → Bool) → ℝ) (τ : ℝ) :
    iteOperator (diagHamiltonian a + diagHamiltonian b) τ =
      iteOperator (diagHamiltonian a) τ * iteOperator (diagHamiltonian b) τ := by
  rw [diagHamiltonian_add, iteOperator_diagHamiltonian, iteOperator_diagHamiltonian,
    iteOperator_diagHamiltonian, diagHamiltonian_mul]
  congr 1
  funext x
  rw [← Real.exp_add]
  congr 1
  ring

/-- Zero-Trotter-error product factorization for a finite list of diagonal Hamiltonians
(`main.tex:170` & Fig. 4(a)): `e^{-τ ∑_i H_i} = ∏_i e^{-τ H_i}`. -/
theorem iteOperator_list_sum_diagHamiltonian {ι : Type*} (l : List ι)
    (f : ι → (V → Bool) → ℝ) (τ : ℝ) :
    iteOperator (l.map fun i ↦ diagHamiltonian (f i)).sum τ =
      (l.map fun i ↦ iteOperator (diagHamiltonian (f i)) τ).prod := by
  have hex : ∀ m : List ι, ∃ g : (V → Bool) → ℝ,
      (m.map fun i ↦ diagHamiltonian (f i)).sum = diagHamiltonian g := by
    intro m
    induction m with
    | nil =>
      refine ⟨0, ?_⟩
      ext ψ x
      simp
    | cons b m' ihm' =>
      rcases ihm' with ⟨g, hg⟩
      refine ⟨fun x ↦ f b x + g x, ?_⟩
      simp only [List.map_cons, List.sum_cons, hg, diagHamiltonian_add]
  induction l with
  | nil =>
    simp [iteOperator, NormedSpace.exp_zero]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, ← ih]
    rcases hex t with ⟨g, hg⟩
    rw [hg]
    exact iteOperator_add_diagHamiltonian (f a) g τ

/-- Applying `e^{-τ H}` for the Eq. (4) linear Hamiltonian directly to `cspTensorNetworkState`
equals updating each local variable tensor `T^{[v]}` by the single-site ITE gate
`exp(τ * w_v * x_v)` (Fig. 4(a), `main.tex:256`). -/
theorem iteOperator_linearHamiltonianEq4_cspState {Rel : Type*} (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (w : V → ℝ) (τ : ℝ) :
    iteOperator (linearHamiltonianEq4 w) τ (cspTensorNetworkState F sem) =
      weightedCspTensorNetworkState F sem (fun v b ↦ (Real.exp (τ * w v * bitVal b) : ℂ)) := by
  rw [linearHamiltonianEq4_eq_diag, iteOperator_diagHamiltonian,
    weightedCspTensorNetworkState_eq_diag_apply]
  congr 2
  funext α
  rw [linearObj_eq_sum, neg_mul_neg, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  ring_nf

/-- `e^{-τ H}` commutes with the postselection projector `P`, so ITE preserves the feasible
subspace. -/
theorem iteOperator_commute_projector (a : (V → Bool) → ℝ) (S : Finset (V → Bool)) (τ : ℝ) :
    Commute (iteOperator (diagHamiltonian a) τ) (feasibleProjector S) := by
  rw [iteOperator_diagHamiltonian]
  exact (feasibleProjector_commute_diagHamiltonian S _).symm

/-- Imaginary time evolution of any nonzero state under a diagonal Hamiltonian remains nonzero
(since `exp (-τ * a x) > 0` for all `x`). -/
theorem iteOperator_diagHamiltonian_ne_zero (a : (V → Bool) → ℝ) (τ : ℝ)
    {ψ : EuclideanSpace ℂ (V → Bool)} (hψ : ψ ≠ 0) :
    iteOperator (diagHamiltonian a) τ ψ ≠ 0 := by
  intro hzero
  apply hψ
  ext x
  have hx := congrArg (fun φ : EuclideanSpace ℂ (V → Bool) ↦ φ.ofLp x) hzero
  rw [iteOperator_diagHamiltonian_apply_ofLp, WithLp.ofLp_zero, Pi.zero_apply] at hx
  have hexp : ((Real.exp (-τ * a x) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  exact (mul_eq_zero.mp hx).resolve_left hexp

/-- Normalized imaginary-time-evolved state `e^{-τ H} |Ψ_0⟩ / ‖e^{-τ H} |Ψ_0⟩‖`
(Eq. 13, `main.tex:168`). -/
noncomputable def iteState
    (H : EuclideanSpace ℂ (V → Bool) →L[ℂ] EuclideanSpace ℂ (V → Bool))
    (ψ₀ : EuclideanSpace ℂ (V → Bool)) (τ : ℝ) :
    EuclideanSpace ℂ (V → Bool) :=
  ((‖iteOperator H τ ψ₀‖⁻¹ : ℝ) : ℂ) • iteOperator H τ ψ₀

/-- For any nonzero initial state `ψ₀`, `iteState (diagHamiltonian a) ψ₀ τ` has unit norm. -/
theorem norm_iteState_diag (a : (V → Bool) → ℝ) {ψ₀ : EuclideanSpace ℂ (V → Bool)}
    (hψ₀ : ψ₀ ≠ 0) (τ : ℝ) :
    ‖iteState (diagHamiltonian a) ψ₀ τ‖ = 1 := by
  have hne := iteOperator_diagHamiltonian_ne_zero a τ hψ₀
  have hpos : 0 < ‖iteOperator (diagHamiltonian a) τ ψ₀‖ := norm_pos_iff.mpr hne
  rw [iteState, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-! ### Ground-state subspace and exact `τ → ∞` convergence (Eq. 13) -/

omit [Fintype V] [DecidableEq V] in
/-- The subset `V⋆ = {x ∈ S | a x = min_{y ∈ S} a y}` of optimal feasible configurations. -/
noncomputable def groundSet (S : Finset (V → Bool)) (hS : S.Nonempty) (a : (V → Bool) → ℝ) :
    Finset (V → Bool) :=
  S.filter fun x ↦ a x = S.inf' hS a

omit [Fintype V] [DecidableEq V] in
/-- `groundSet S hS a` is a subset of `S`. -/
theorem groundSet_subset (S : Finset (V → Bool)) (hS : S.Nonempty) (a : (V → Bool) → ℝ) :
    groundSet S hS a ⊆ S :=
  Finset.filter_subset _ S

omit [Fintype V] [DecidableEq V] in
/-- Membership in `groundSet S hS a`. -/
theorem mem_groundSet {S : Finset (V → Bool)} {hS : S.Nonempty} {a : (V → Bool) → ℝ}
    {x : V → Bool} :
    x ∈ groundSet S hS a ↔ x ∈ S ∧ a x = S.inf' hS a := by
  simp [groundSet]

omit [Fintype V] [DecidableEq V] in
/-- Every nonempty finite feasible set `S` contains at least one optimal configuration. -/
theorem groundSet_nonempty (S : Finset (V → Bool)) (hS : S.Nonempty) (a : (V → Bool) → ℝ) :
    (groundSet S hS a).Nonempty := by
  rcases Finset.exists_mem_eq_inf' hS a with ⟨x, hxS, hxa⟩
  exact ⟨x, mem_groundSet.mpr ⟨hxS, hxa.symm⟩⟩

/-- Normalized uniform superposition `|V⋆|^{-1/2} ∑_{x ∈ V⋆} |x⟩` over all optimal feasible
configurations. -/
noncomputable def groundUniformState (S : Finset (V → Bool)) (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) : EuclideanSpace ℂ (V → Bool) :=
  (((Real.sqrt (groundSet S hS a).card)⁻¹ : ℝ) : ℂ) • ∑ x ∈ groundSet S hS a, ket x

omit [DecidableEq V] in
/-- Coordinate formula for `groundUniformState`. -/
@[simp]
theorem groundUniformState_apply_ofLp (S : Finset (V → Bool)) (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) (x : V → Bool) :
    (groundUniformState S hS a).ofLp x =
      if x ∈ groundSet S hS a then (((Real.sqrt (groundSet S hS a).card)⁻¹ : ℝ) : ℂ) else 0 := by
  rw [groundUniformState, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply]
  by_cases hx : x ∈ groundSet S hS a
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, Finset.sum_eq_single x]
    · simp [ket_apply]
    · intro y _ hyx
      simp [ket_apply, Ne.symm hyx]
    · intro hnot; exact (hnot hx).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
    have hsum : (∑ y ∈ groundSet S hS a, (ket y).ofLp x) = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hne : x ≠ y := fun heq ↦ hx (heq ▸ hy)
      simp [ket_apply, hne]
    rw [hsum, mul_zero]

/-- `groundUniformState S hS a` has unit norm. -/
theorem norm_groundUniformState (S : Finset (V → Bool)) (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) :
    ‖groundUniformState S hS a‖ = 1 := by
  have hcard_pos : (0 : ℝ) < ((groundSet S hS a).card : ℝ) :=
    Nat.cast_pos.mpr (groundSet_nonempty S hS a).card_pos
  have hsq : ‖groundUniformState S hS a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_subset (Finset.subset_univ (groundSet S hS a))]
    · calc
        ∑ x ∈ groundSet S hS a, ‖(groundUniformState S hS a).ofLp x‖ ^ 2
            = ∑ _x ∈ groundSet S hS a, ((groundSet S hS a).card : ℝ)⁻¹ := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [groundUniformState_apply_ofLp, ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
                Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
                inv_pow, Real.sq_sqrt hcard_pos.le]
        _ = ((groundSet S hS a).card : ℝ) * ((groundSet S hS a).card : ℝ)⁻¹ := by simp
        _ = 1 := mul_inv_cancel₀ hcard_pos.ne'
    · intro x _ hx
      rw [groundUniformState_apply_ofLp, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
      simp
  nlinarith [norm_nonneg (groundUniformState S hS a)]

/-- Helper: finite-sum limit rule for real-valued functions along a filter. -/
private theorem tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum := h1.add h2
    rw [Finset.sum_insert hi]
    exact hsum.congr fun t ↦ (Finset.sum_insert hi).symm

/-- Helper: `e^{-τ c} → 0` as `τ → ∞` whenever `0 < c`. -/
private theorem tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun τ : ℝ ↦ Real.exp (-τ * c)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun τ : ℝ ↦ τ * c) atTop atTop :=
    Tendsto.atTop_mul_const hc tendsto_id
  have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  refine hcomp.congr fun τ ↦ ?_
  simp only [Function.comp_apply]
  congr 1
  ring

/-- Helper: rescaled coordinate formula factoring out `e^{-τ E0}` from numerator and denominator of
`iteState (diagHamiltonian a) ψ₀ τ`. -/
private theorem iteState_diag_rescaled_ofLp (a : (V → Bool) → ℝ)
    (ψ₀ : EuclideanSpace ℂ (V → Bool)) (E0 τ : ℝ) (x : V → Bool) :
    (iteState (diagHamiltonian a) ψ₀ τ).ofLp x =
      ((Real.exp (-τ * (a x - E0)) /
          Real.sqrt (∑ y : V → Bool, Real.exp (-2 * τ * (a y - E0)) * ‖ψ₀.ofLp y‖ ^ 2) : ℝ) : ℂ) *
        ψ₀.ofLp x := by
  have hnorm :
      ‖iteOperator (diagHamiltonian a) τ ψ₀‖ =
        Real.exp (-τ * E0) *
          Real.sqrt (∑ y : V → Bool, Real.exp (-2 * τ * (a y - E0)) * ‖ψ₀.ofLp y‖ ^ 2) := by
    have hsq :
        ‖iteOperator (diagHamiltonian a) τ ψ₀‖ ^ 2 =
          (Real.exp (-τ * E0)) ^ 2 *
            ∑ y : V → Bool, Real.exp (-2 * τ * (a y - E0)) * ‖ψ₀.ofLp y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [iteOperator_diagHamiltonian_apply_ofLp, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      have hexp :
          (Real.exp (-τ * a y)) ^ 2 =
            (Real.exp (-τ * E0)) ^ 2 * Real.exp (-2 * τ * (a y - E0)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp, mul_assoc]
    have hnonneg :
        0 ≤ ∑ y : V → Bool, Real.exp (-2 * τ * (a y - E0)) * ‖ψ₀.ofLp y‖ ^ 2 :=
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Real.exp_pos _).le]
  rw [iteState, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    iteOperator_diagHamiltonian_apply_ofLp, hnorm]
  rw [← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  have hexp_pos : 0 < Real.exp (-τ * E0) := Real.exp_pos _
  have hsplit : Real.exp (-τ * a x) = Real.exp (-τ * E0) * Real.exp (-τ * (a x - E0)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, mul_inv, mul_comm (Real.exp (-τ * E0))⁻¹, mul_assoc,
    inv_mul_cancel_left₀ hexp_pos.ne', div_eq_inv_mul]

/-- General ITE ground-state convergence theorem (Eq. 13, `main.tex:168`): for any initial state
`ψ₀` supported on `S` with nonzero projection `ψG = P_{V⋆} ψ₀ ≠ 0` onto the ground eigenspace
`V⋆ = groundSet S hS a`, the normalized ITE state `iteState (diagHamiltonian a) ψ₀ τ` converges in
norm as `τ → ∞` to the normalized ground-state projection `‖ψG‖⁻¹ • ψG`. -/
theorem tendsto_iteState_general {S : Finset (V → Bool)} (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) {ψ₀ : EuclideanSpace ℂ (V → Bool)}
    (hsupp : ∀ x : V → Bool, x ∉ S → ψ₀.ofLp x = 0)
    (hground : feasibleProjector (groundSet S hS a) ψ₀ ≠ 0) :
    let ψG := feasibleProjector (groundSet S hS a) ψ₀
    Tendsto (fun τ : ℝ ↦ iteState (diagHamiltonian a) ψ₀ τ) atTop
      (𝓝 (((‖ψG‖⁻¹ : ℝ) : ℂ) • ψG)) := by
  intro ψG
  set E0 := S.inf' hS a
  set G := groundSet S hS a
  have hGnorm_pos : 0 < ‖ψG‖ := norm_pos_iff.mpr hground
  -- Step 1: rescaled norm-squared sum tends to `‖ψG‖^2`.
  have hden_sq :
      Tendsto (fun τ : ℝ ↦ ∑ y : V → Bool, Real.exp (-2 * τ * (a y - E0)) * ‖ψ₀.ofLp y‖ ^ 2)
        atTop (𝓝 (‖ψG‖ ^ 2)) := by
    have hnormG :
        ‖ψG‖ ^ 2 = ∑ y : V → Bool, (if y ∈ G then ‖ψ₀.ofLp y‖ ^ 2 else 0) := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [ψG, feasibleProjector_apply_ofLp]
      split_ifs <;> simp
    rw [hnormG]
    refine tendsto_finset_sum_real Finset.univ fun y _ ↦ ?_
    by_cases hyG : y ∈ G
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hyG).elim]
      have hay : a y = E0 := (mem_groundSet.mp hyG).2
      simp only [hay, sub_self, mul_zero, Real.exp_zero, one_mul]
      exact tendsto_const_nhds
    · rw [ite_eq_right_iff.mpr fun h ↦ (hyG h).elim]
      by_cases hyS : y ∈ S
      · have hgt : 0 < 2 * (a y - E0) := by
          have hle : E0 ≤ a y := Finset.inf'_le a hyS
          have hne : a y ≠ E0 := fun heq ↦ hyG (mem_groundSet.mpr ⟨hyS, heq⟩)
          linarith [lt_of_le_of_ne hle hne.symm]
        have hexp : Tendsto (fun τ : ℝ ↦ Real.exp (-2 * τ * (a y - E0))) atTop (𝓝 0) := by
          refine (tendsto_exp_neg_mul_atTop hgt).congr fun τ ↦ ?_
          congr 1; ring
        simpa using hexp.mul_const (‖ψ₀.ofLp y‖ ^ 2)
      · simp only [hsupp y hyS, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero]
        exact tendsto_const_nhds
  have hden :
      Tendsto
        (fun τ : ℝ ↦
          Real.sqrt (∑ y : V → Bool, Real.exp (-2 * τ * (a y - E0)) * ‖ψ₀.ofLp y‖ ^ 2))
        atTop (𝓝 ‖ψG‖) := by
    have h := (Real.continuous_sqrt.tendsto (‖ψG‖ ^ 2)).comp hden_sq
    rw [Real.sqrt_sq hGnorm_pos.le] at h
    exact h
  -- Step 2: coordinatewise convergence for every `x : V → Bool`.
  have hcoord : ∀ x : V → Bool,
      Tendsto (fun τ : ℝ ↦ (iteState (diagHamiltonian a) ψ₀ τ).ofLp x) atTop
        (𝓝 ((((‖ψG‖⁻¹ : ℝ) : ℂ) • ψG).ofLp x)) := by
    intro x
    have hrew :
        (fun τ : ℝ ↦ (iteState (diagHamiltonian a) ψ₀ τ).ofLp x) =
          fun τ : ℝ ↦
            ((Real.exp (-τ * (a x - E0)) /
                Real.sqrt (∑ y : V → Bool, Real.exp (-2 * τ * (a y - E0)) * ‖ψ₀.ofLp y‖ ^ 2) : ℝ) :
              ℂ) * ψ₀.ofLp x := by
      funext τ
      exact iteState_diag_rescaled_ofLp a ψ₀ E0 τ x
    rw [hrew, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    simp only [ψG, feasibleProjector_apply_ofLp]
    by_cases hxG : x ∈ G
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hxG).elim]
      have hax : a x = E0 := (mem_groundSet.mp hxG).2
      have hratio :
          Tendsto
            (fun τ : ℝ ↦
              Real.exp (-τ * (a x - E0)) /
                Real.sqrt (∑ y : V → Bool, Real.exp (-2 * τ * (a y - E0)) * ‖ψ₀.ofLp y‖ ^ 2))
            atTop (𝓝 (‖ψG‖⁻¹)) := by
        simp only [hax, sub_self, mul_zero, Real.exp_zero, one_div]
        exact hden.inv₀ hGnorm_pos.ne'
      exact ((Complex.continuous_ofReal.tendsto _).comp hratio).mul_const (ψ₀.ofLp x)
    · rw [ite_eq_right_iff.mpr fun h ↦ (hxG h).elim, mul_zero]
      by_cases hxS : x ∈ S
      · have hgt : 0 < a x - E0 := by
          have hle : E0 ≤ a x := Finset.inf'_le a hxS
          have hne : a x ≠ E0 := fun heq ↦ hxG (mem_groundSet.mpr ⟨hxS, heq⟩)
          linarith [lt_of_le_of_ne hle hne.symm]
        have hratio :
            Tendsto
              (fun τ : ℝ ↦
                Real.exp (-τ * (a x - E0)) /
                  Real.sqrt (∑ y : V → Bool, Real.exp (-2 * τ * (a y - E0)) * ‖ψ₀.ofLp y‖ ^ 2))
              atTop (𝓝 0) := by
          have h := (tendsto_exp_neg_mul_atTop hgt).div hden hGnorm_pos.ne'
          rw [zero_div] at h
          exact h
        simpa using ((Complex.continuous_ofReal.tendsto _).comp hratio).mul_const (ψ₀.ofLp x)
      · simp only [hsupp x hxS, mul_zero]
        exact tendsto_const_nhds
  -- Step 3: assemble norm convergence from coordinatewise convergence.
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsq_zero :
      Tendsto (fun τ : ℝ ↦ ‖iteState (diagHamiltonian a) ψ₀ τ - ((‖ψG‖⁻¹ : ℝ) : ℂ) • ψG‖ ^ 2)
        atTop (𝓝 0) := by
    have hrewrite :
        (fun τ : ℝ ↦ ‖iteState (diagHamiltonian a) ψ₀ τ - ((‖ψG‖⁻¹ : ℝ) : ℂ) • ψG‖ ^ 2) =
          fun τ : ℝ ↦
            ∑ x : V → Bool,
              ‖(iteState (diagHamiltonian a) ψ₀ τ).ofLp x -
                  ((((‖ψG‖⁻¹ : ℝ) : ℂ) • ψG).ofLp x)‖ ^ 2 := by
      funext τ
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    rw [hrewrite]
    have hzero : (0 : ℝ) = ∑ _x : V → Bool, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finset_sum_real Finset.univ fun x _ ↦ ?_
    have hsub :
        Tendsto
          (fun τ : ℝ ↦
            (iteState (diagHamiltonian a) ψ₀ τ).ofLp x - ((((‖ψG‖⁻¹ : ℝ) : ℂ) • ψG).ofLp x))
          atTop (𝓝 0) := by
      have h := (hcoord x).sub (tendsto_const_nhds (x := ((((‖ψG‖⁻¹ : ℝ) : ℂ) • ψG).ofLp x)))
      rw [sub_self] at h
      exact h
    simpa using (hsub.norm).pow 2
  have hnorm_zero :
      Tendsto (fun τ : ℝ ↦ ‖iteState (diagHamiltonian a) ψ₀ τ - ((‖ψG‖⁻¹ : ℝ) : ℂ) • ψG‖)
        atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at h
    exact h.congr fun τ ↦ Real.sqrt_sq (norm_nonneg _)
  filter_upwards [(Metric.tendsto_nhds.mp hnorm_zero) ε hε] with τ hτ
  simpa [Real.dist_eq, dist_eq_norm, abs_of_nonneg (norm_nonneg _)] using hτ

/-- Convergence of ITE starting from the uniform feasible superposition `∑_{x ∈ S} |x⟩` to
`groundUniformState S hS a` (Eq. 13, `main.tex:168`). -/
theorem tendsto_iteState_sum_feasible {S : Finset (V → Bool)} (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) :
    Tendsto (fun τ : ℝ ↦ iteState (diagHamiltonian a) (∑ x ∈ S, ket x) τ) atTop
      (𝓝 (groundUniformState S hS a)) := by
  let ψ₀ : EuclideanSpace ℂ (V → Bool) := ∑ x ∈ S, ket x
  have hofLp : ∀ x : V → Bool, ψ₀.ofLp x = if x ∈ S then 1 else 0 := by
    intro x
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    by_cases hx : x ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, Finset.sum_eq_single x]
      · simp [ket_apply]
      · intro y _ hyx; simp [ket_apply, Ne.symm hyx]
      · intro hnot; exact (hnot hx).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hne : x ≠ y := fun heq ↦ hx (heq ▸ hy)
      simp [ket_apply, hne]
  have hsupp : ∀ x : V → Bool, x ∉ S → ψ₀.ofLp x = 0 := by
    intro x hx
    rw [hofLp, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
  have hPeq :
      feasibleProjector (groundSet S hS a) ψ₀ = ∑ x ∈ groundSet S hS a, ket x := by
    ext x
    rw [feasibleProjector_apply_ofLp, hofLp, WithLp.ofLp_sum, Finset.sum_apply]
    by_cases hxG : x ∈ groundSet S hS a
    · have hxS : x ∈ S := groundSet_subset S hS a hxG
      rw [ite_eq_left_iff.mpr fun h ↦ (h hxG).elim, ite_eq_left_iff.mpr fun h ↦ (h hxS).elim,
        Finset.sum_eq_single x]
      · simp [ket_apply]
      · intro y _ hyx; simp [ket_apply, Ne.symm hyx]
      · intro hnot; exact (hnot hxG).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hxG h).elim]
      symm
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hne : x ≠ y := fun heq ↦ hxG (heq ▸ hy)
      simp [ket_apply, hne]
  have hPnorm :
      ‖feasibleProjector (groundSet S hS a) ψ₀‖ = Real.sqrt ((groundSet S hS a).card : ℝ) := by
    have hsq :
        ‖feasibleProjector (groundSet S hS a) ψ₀‖ ^ 2 = ((groundSet S hS a).card : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [← Finset.sum_subset (Finset.subset_univ (groundSet S hS a))]
      · calc
          ∑ x ∈ groundSet S hS a, ‖(feasibleProjector (groundSet S hS a) ψ₀).ofLp x‖ ^ 2
              = ∑ _x ∈ groundSet S hS a, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun x hx ↦ ?_
                have hxS : x ∈ S := groundSet_subset S hS a hx
                rw [feasibleProjector_apply_ofLp, ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
                  hofLp, ite_eq_left_iff.mpr fun h ↦ (h hxS).elim]
                simp
          _ = ((groundSet S hS a).card : ℝ) := by simp
      · intro x _ hx
        rw [feasibleProjector_apply_ofLp, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
        simp
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hground : feasibleProjector (groundSet S hS a) ψ₀ ≠ 0 := by
    intro h0
    have hpos : (0 : ℝ) < Real.sqrt ((groundSet S hS a).card : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (groundSet_nonempty S hS a).card_pos)
    rw [h0, norm_zero] at hPnorm
    linarith
  have hlim := tendsto_iteState_general hS a hsupp hground
  dsimp only at hlim
  rw [hPnorm, hPeq] at hlim
  exact hlim

/-- End-to-end tensor-network + ITE convergence theorem (Sections 2.3–2.4, Eqs. 8 & 13):
starting from `cspTensorNetworkState F sem` for a satisfiable CSP `F`, normalized ITE under
`diagHamiltonian a` converges to `groundUniformState (cspFeasibleSet F sem) hS a`. -/
theorem tendsto_iteState_csp {Rel : Type*} (F : CSP Rel V) (sem : Rel → List Bool → Bool)
    (hS : (cspFeasibleSet F sem).Nonempty) (a : (V → Bool) → ℝ) :
    Tendsto (fun τ : ℝ ↦ iteState (diagHamiltonian a) (cspTensorNetworkState F sem) τ) atTop
      (𝓝 (groundUniformState (cspFeasibleSet F sem) hS a)) := by
  rw [cspTensorNetworkState_eq_sum_feasible]
  exact tendsto_iteState_sum_feasible hS a

/-- Unique ground-state convergence (Eq. 13): when `xstar ∈ S` is the unique minimizer of `a` on
`S`, `iteState (diagHamiltonian a) (∑ x ∈ S, |x⟩) τ` converges to the basis vector `|xstar⟩`. -/
theorem tendsto_iteState_unique {S : Finset (V → Bool)} (hS : S.Nonempty) (a : (V → Bool) → ℝ)
    {xstar : V → Bool} (hxS : xstar ∈ S) (huniq : ∀ x ∈ S, x ≠ xstar → a xstar < a x) :
    Tendsto (fun τ : ℝ ↦ iteState (diagHamiltonian a) (∑ x ∈ S, ket x) τ) atTop
      (𝓝 (ket xstar)) := by
  have hmin : S.inf' hS a = a xstar := by
    apply le_antisymm
    · exact Finset.inf'_le a hxS
    · rw [Finset.le_inf'_iff]
      intro x hx
      by_cases h : x = xstar
      · subst h; exact le_rfl
      · exact (huniq x hx h).le
  have hG : groundSet S hS a = {xstar} := by
    ext x
    rw [mem_groundSet, Finset.mem_singleton, hmin]
    constructor
    · rintro ⟨hx, hax⟩
      by_contra hne
      linarith [huniq x hx hne]
    · rintro rfl
      exact ⟨hxS, rfl⟩
  have hlim := tendsto_iteState_sum_feasible hS a
  simpa [groundUniformState, hG] using hlim

/-- Quantitative energy-gap exponential suppression bound (`main.tex:165, 334`): if every excited
feasible state has energy at least `E0 + Δ`, then the excited-state measurement probability after
imaginary time `τ ≥ 0` decays at least as `(|S \ V⋆| / |V⋆|) * exp (-2 τ Δ)`. -/
theorem iteState_excited_prob_le_of_gap {S : Finset (V → Bool)} (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) {Δ : ℝ} (hΔ : ∀ x ∈ S, x ∉ groundSet S hS a → S.inf' hS a + Δ ≤ a x)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Cslib.Quantum.measureProb (iteState (diagHamiltonian a) (∑ x ∈ S, ket x) τ)
        (S \ groundSet S hS a) ≤
      (((S \ groundSet S hS a).card : ℝ) / ((groundSet S hS a).card : ℝ)) *
        Real.exp (-2 * τ * Δ) := by
  set E0 := S.inf' hS a
  set G := groundSet S hS a
  let ψ₀ : EuclideanSpace ℂ (V → Bool) := ∑ x ∈ S, ket x
  have hofLp : ∀ x : V → Bool, ψ₀.ofLp x = if x ∈ S then 1 else 0 := by
    intro x
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    by_cases hx : x ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, Finset.sum_eq_single x]
      · simp [ket_apply]
      · intro y _ hyx; simp [ket_apply, Ne.symm hyx]
      · intro hnot; exact (hnot hx).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hne : x ≠ y := fun heq ↦ hx (heq ▸ hy)
      simp [ket_apply, hne]
  set D : ℝ := ∑ y : V → Bool, Real.exp (-2 * τ * (a y - E0)) * ‖ψ₀.ofLp y‖ ^ 2
  have hGcard_pos : (0 : ℝ) < (G.card : ℝ) :=
    Nat.cast_pos.mpr (groundSet_nonempty S hS a).card_pos
  have hG_le_D : (G.card : ℝ) ≤ D := by
    calc
      (G.card : ℝ) = ∑ _y ∈ G, (1 : ℝ) := by simp
      _ = ∑ y ∈ G, Real.exp (-2 * τ * (a y - E0)) * ‖ψ₀.ofLp y‖ ^ 2 := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hyS : y ∈ S := groundSet_subset S hS a hy
        have hay : a y = E0 := (mem_groundSet.mp hy).2
        rw [hay, sub_self, mul_zero, Real.exp_zero, one_mul, hofLp,
          ite_eq_left_iff.mpr fun h ↦ (h hyS).elim]
        simp
      _ ≤ D := Finset.sum_le_univ_sum_of_nonneg fun y ↦
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hD_pos : 0 < D := lt_of_lt_of_le hGcard_pos hG_le_D
  rw [Cslib.Quantum.measureProb]
  have hterm :
      ∀ x ∈ S \ G,
        ‖(iteState (diagHamiltonian a) ψ₀ τ).ofLp x‖ ^ 2 ≤
          Real.exp (-2 * τ * Δ) / (G.card : ℝ) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rw [iteState_diag_rescaled_ofLp a ψ₀ E0 τ x, hofLp,
      ite_eq_left_iff.mpr fun h ↦ (h hx.1).elim, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)), div_pow,
      Real.sq_sqrt hD_pos.le, ← Real.exp_nat_mul]
    have hexp_le : Real.exp ((2 : ℕ) * (-τ * (a x - E0))) ≤ Real.exp (-2 * τ * Δ) := by
      apply Real.exp_le_exp.mpr
      have hgap := hΔ x hx.1 hx.2
      push_cast
      nlinarith
    calc
      Real.exp ((2 : ℕ) * (-τ * (a x - E0))) / D
          ≤ Real.exp (-2 * τ * Δ) / D := div_le_div_of_nonneg_right hexp_le hD_pos.le
      _ ≤ Real.exp (-2 * τ * Δ) / (G.card : ℝ) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hGcard_pos hG_le_D
  calc
    ∑ x ∈ S \ G, ‖(iteState (diagHamiltonian a) ψ₀ τ).ofLp x‖ ^ 2
        ≤ ∑ _x ∈ S \ G, Real.exp (-2 * τ * Δ) / (G.card : ℝ) := Finset.sum_le_sum hterm
    _ = ((S \ G).card : ℝ) * (Real.exp (-2 * τ * Δ) / (G.card : ℝ)) := by simp
    _ = (((S \ G).card : ℝ) / (G.card : ℝ)) * Real.exp (-2 * τ * Δ) := by ring

/-- Continuity of the Rayleigh quotient of any diagonal observable along a convergent sequence of
states with nonzero limit. -/
theorem tendsto_rayleighQuotient_diagHamiltonian {α : Type*} {l : Filter α}
    (b : (V → Bool) → ℝ) {ψ : α → EuclideanSpace ℂ (V → Bool)}
    {ψlim : EuclideanSpace ℂ (V → Bool)} (hlim : Tendsto ψ l (𝓝 ψlim)) (hne : ψlim ≠ 0) :
    Tendsto (fun t ↦ (diagHamiltonian b).rayleighQuotient (ψ t)) l
      (𝓝 ((diagHamiltonian b).rayleighQuotient ψlim)) := by
  have hnum :
      Tendsto (fun t ↦ (diagHamiltonian b).reApplyInnerSelf (ψ t)) l
        (𝓝 ((diagHamiltonian b).reApplyInnerSelf ψlim)) := by
    have hcont : Continuous (fun φ : EuclideanSpace ℂ (V → Bool) ↦
        (diagHamiltonian b).reApplyInnerSelf φ) := by
      have heq :
          (fun φ : EuclideanSpace ℂ (V → Bool) ↦ (diagHamiltonian b).reApplyInnerSelf φ) =
            fun φ ↦ RCLike.re (inner ℂ (diagHamiltonian b φ) φ) := by
        funext φ; rfl
      rw [heq]
      exact Complex.continuous_re.comp (((diagHamiltonian b).continuous).inner continuous_id)
    exact (hcont.tendsto ψlim).comp hlim
  have hden : Tendsto (fun t ↦ ‖ψ t‖ ^ 2) l (𝓝 (‖ψlim‖ ^ 2)) :=
    (hlim.norm).pow 2
  have hden_ne : ‖ψlim‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne'
  exact hnum.div hden hden_ne

/-- Energy convergence along ITE: `E(|Ψ(τ)⟩) → min_{x ∈ S} a x` as `τ → ∞`. -/
theorem tendsto_energy_iteState_sum_feasible {S : Finset (V → Bool)} (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) :
    Tendsto (fun τ : ℝ ↦ (diagHamiltonian a).rayleighQuotient
      (iteState (diagHamiltonian a) (∑ x ∈ S, ket x) τ)) atTop (𝓝 (S.inf' hS a)) := by
  have hlim := tendsto_iteState_sum_feasible hS a
  have hne : groundUniformState S hS a ≠ 0 := by
    intro h0
    have h1 := norm_groundUniformState S hS a
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hrq := tendsto_rayleighQuotient_diagHamiltonian a hlim hne
  have hval : (diagHamiltonian a).rayleighQuotient (groundUniformState S hS a) = S.inf' hS a := by
    rw [rayleighQuotient_diagHamiltonian, norm_groundUniformState, one_pow, div_one]
    have hcard_pos : (0 : ℝ) < ((groundSet S hS a).card : ℝ) :=
      Nat.cast_pos.mpr (groundSet_nonempty S hS a).card_pos
    rw [← Finset.sum_subset (Finset.subset_univ (groundSet S hS a))]
    · calc
        ∑ x ∈ groundSet S hS a, a x * ‖(groundUniformState S hS a).ofLp x‖ ^ 2
            = ∑ _x ∈ groundSet S hS a, S.inf' hS a * ((groundSet S hS a).card : ℝ)⁻¹ := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [groundUniformState_apply_ofLp, ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
                (mem_groundSet.mp hx).2, Complex.norm_real,
                Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
                Real.sq_sqrt hcard_pos.le]
        _ = ((groundSet S hS a).card : ℝ) * (S.inf' hS a * ((groundSet S hS a).card : ℝ)⁻¹) := by
            simp
        _ = S.inf' hS a := by field_simp [hcard_pos.ne']
    · intro x _ hx
      rw [groundUniformState_apply_ofLp, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
      simp
  rwa [hval] at hrq

/-! ### Pauli-`Z` readout (Eq. 14) and degeneracy-breaking `Z̃_i` readout (Eqs. 15–16) -/

/-- Spin-magnetic-moment readout of variable `i` from state `ψ` (Eq. 14, `main.tex:173`):
`x⋆_i = 1(⟨ψ | Z_i | ψ⟩ / ⟨ψ | ψ⟩ < 0)`. -/
noncomputable def pauliZReadout (ψ : EuclideanSpace ℂ (V → Bool)) (i : V) : Bool :=
  decide ((pauliZOp i).rayleighQuotient ψ < 0)

/-- Pauli-`Z` expectation value on computational basis state `|x⟩` is `1 - 2 x_i`. -/
@[simp]
theorem rayleighQuotient_pauliZOp_ket (i : V) (x : V → Bool) :
    (pauliZOp i).rayleighQuotient (ket x) = if x i then -1 else 1 := by
  rw [pauliZOp_eq_diagHamiltonian, rayleighQuotient_diagHamiltonian_ket]
  cases x i <;> norm_num

/-- Pauli-`Z` readout on a computational basis state `|x⟩` recovers `x i` exactly. -/
@[simp]
theorem pauliZReadout_ket (x : V → Bool) (i : V) :
    pauliZReadout (ket x) i = x i := by
  rw [pauliZReadout, rayleighQuotient_pauliZOp_ket]
  cases x i <;> norm_num

/-- Exact recovery of a unique optimal solution via ITE + Pauli-`Z` measurement (Eqs. 13–14,
`main.tex:168-174`): for all sufficiently large imaginary time `τ`, reading out every variable via
`pauliZReadout` recovers the unique optimum `xstar` identically. -/
theorem eventually_pauliZReadout_iteState_eq_unique {S : Finset (V → Bool)} (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) {xstar : V → Bool} (hxS : xstar ∈ S)
    (huniq : ∀ x ∈ S, x ≠ xstar → a xstar < a x) :
    ∀ᶠ τ : ℝ in atTop,
      ∀ i : V, pauliZReadout (iteState (diagHamiltonian a) (∑ x ∈ S, ket x) τ) i = xstar i := by
  have hlim := tendsto_iteState_unique hS a hxS huniq
  have hne : ket xstar ≠ 0 := by
    intro h0
    have h1 := norm_ket xstar
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hper : ∀ i : V,
      ∀ᶠ τ : ℝ in atTop,
        pauliZReadout (iteState (diagHamiltonian a) (∑ x ∈ S, ket x) τ) i = xstar i := by
    intro i
    have hrq :
        Tendsto
          (fun τ : ℝ ↦ (pauliZOp i).rayleighQuotient
            (iteState (diagHamiltonian a) (∑ x ∈ S, ket x) τ))
          atTop (𝓝 ((pauliZOp i).rayleighQuotient (ket xstar))) := by
      rw [pauliZOp_eq_diagHamiltonian]
      exact tendsto_rayleighQuotient_diagHamiltonian _ hlim hne
    rw [rayleighQuotient_pauliZOp_ket] at hrq
    cases hx : xstar i
    · rw [hx] at hrq
      simp only [Bool.false_eq_true, ↓reduceIte] at hrq
      have hpos : ∀ᶠ τ : ℝ in atTop,
          0 < (pauliZOp i).rayleighQuotient
            (iteState (diagHamiltonian a) (∑ x ∈ S, ket x) τ) :=
        hrq.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [hpos] with τ hτ
      rw [pauliZReadout, decide_eq_false_iff_not]
      linarith
    · rw [hx] at hrq
      simp only [↓reduceIte] at hrq
      have hneg : ∀ᶠ τ : ℝ in atTop,
          (pauliZOp i).rayleighQuotient
            (iteState (diagHamiltonian a) (∑ x ∈ S, ket x) τ) < 0 :=
        hrq.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
      filter_upwards [hneg] with τ hτ
      rw [pauliZReadout, decide_eq_true_iff]
      exact hτ
  exact Filter.eventually_all.mpr hper

/-- Modified single-qubit degeneracy-breaking measurement matrix `Z̃ = diag(α, -1)`
(Eq. 15, `main.tex:178`). -/
noncomputable def modifiedZMatrix (α : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then (-1 : ℂ) else (α : ℂ)

/-- Modified degeneracy-breaking operator `Z̃_i` on qubit `i : V` (Eq. 15, `main.tex:178`). -/
noncomputable def modifiedZOp (α : ℝ) (i : V) :
    EuclideanSpace ℂ (V → Bool) →L[ℂ] EuclideanSpace ℂ (V → Bool) :=
  diagHamiltonian (fun x ↦ if x i then -1 else α)

/-- `modifiedZOp 1 i` coincides with the standard Pauli-`Z` operator `pauliZOp i`. -/
theorem modifiedZOp_one (i : V) : modifiedZOp 1 i = pauliZOp i := by
  rw [modifiedZOp, pauliZOp_eq_diagHamiltonian]
  congr 1
  funext x
  cases x i <;> norm_num

/-- Matrix entries of `modifiedZMatrix α` match `[[α, 0], [0, -1]]` (Eq. 15). -/
@[simp]
theorem modifiedZMatrix_apply (α : ℝ) (b c : Bool) :
    modifiedZMatrix α b c = if b = c then (if b then -1 else (α : ℂ)) else 0 := by
  simp [modifiedZMatrix, Matrix.diagonal_apply]

/-- Thresholded degeneracy-breaking readout of variable `i` (Eq. 16, `main.tex:183`):
`x̃⋆_i = 1(⟨ψ | Z̃_i | ψ⟩ / ⟨ψ | ψ⟩ < β)`. -/
noncomputable def modifiedZReadout (α β : ℝ) (ψ : EuclideanSpace ℂ (V → Bool)) (i : V) : Bool :=
  decide ((modifiedZOp α i).rayleighQuotient ψ < β)

/-- Exact expectation formula for `Z̃_i` on the uniform ground-state superposition `|Ψ_∞⟩`:
`⟨Ψ_∞ | Z̃_i | Ψ_∞⟩ / ⟨Ψ_∞ | Ψ_∞⟩ = α - (α + 1) * p_i`, where `p_i` is the fraction of ground
states with `x_i = 1`. -/
theorem rayleighQuotient_modifiedZOp_groundUniformState {S : Finset (V → Bool)} (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) (α : ℝ) (i : V) :
    (modifiedZOp α i).rayleighQuotient (groundUniformState S hS a) =
      α - (α + 1) *
        (((groundSet S hS a).filter fun x ↦ x i = true).card : ℝ) /
          ((groundSet S hS a).card : ℝ) := by
  set G := groundSet S hS a
  have hcard_pos : (0 : ℝ) < (G.card : ℝ) :=
    Nat.cast_pos.mpr (groundSet_nonempty S hS a).card_pos
  rw [modifiedZOp, rayleighQuotient_diagHamiltonian, norm_groundUniformState, one_pow, div_one]
  rw [← Finset.sum_subset (Finset.subset_univ G)]
  · have hsum :
        ∑ x ∈ G, (if x i = true then -1 else α) * ‖(groundUniformState S hS a).ofLp x‖ ^ 2 =
          (∑ x ∈ G, (if x i = true then -1 else α)) / (G.card : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [groundUniformState_apply_ofLp, ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        inv_pow, Real.sq_sqrt hcard_pos.le, div_eq_mul_inv]
    rw [hsum]
    have hsplit :
        ∑ x ∈ G, (if x i = true then (-1 : ℝ) else α) =
          α * (G.card : ℝ) - (α + 1) * ((G.filter fun x ↦ x i = true).card : ℝ) := by
      have hterm :
          ∀ x : V → Bool,
            (if x i = true then (-1 : ℝ) else α) =
              α - (α + 1) * (if x i = true then 1 else 0) := by
        intro x; cases x i <;> simp
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
      simp [mul_comm]
    rw [hsplit]
    field_simp [hcard_pos.ne']
  · intro x _ hx
    rw [groundUniformState_apply_ofLp, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
    simp

/-- Exact expectation formula for standard Pauli-`Z` on `groundUniformState`:
`⟨Ψ_∞ | Z_i | Ψ_∞⟩ = 1 - 2 * p_i`. -/
theorem rayleighQuotient_pauliZOp_groundUniformState {S : Finset (V → Bool)} (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) (i : V) :
    (pauliZOp i).rayleighQuotient (groundUniformState S hS a) =
      1 - 2 *
        (((groundSet S hS a).filter fun x ↦ x i = true).card : ℝ) /
          ((groundSet S hS a).card : ℝ) := by
  rw [← modifiedZOp_one, rayleighQuotient_modifiedZOp_groundUniformState]
  ring

omit [Fintype V] in
/-- Variable `i` is *free-degenerate* in an optimal set `G` if flipping bit `i` preserves membership
in `G` (`main.tex:175`: "certain variables whose either assignment gives the same final objective
and obeys the constraints"). -/
def IsFreeDegenerate (G : Finset (V → Bool)) (i : V) : Prop :=
  ∀ x ∈ G, Function.update x i (!x i) ∈ G

omit [Fintype V] in
/-- For a free-degenerate variable `i`, exactly half of the ground states in `G` have `x_i = true`.
-/
theorem two_mul_card_filter_of_isFreeDegenerate {G : Finset (V → Bool)} {i : V}
    (hfree : IsFreeDegenerate G i) :
    2 * (G.filter fun x ↦ x i = true).card = G.card := by
  classical
  have hbij :
      (G.filter fun x ↦ x i = true).card = (G.filter fun x ↦ x i = false).card := by
    refine Finset.card_bij (fun x _ ↦ Function.update x i false) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      have hupd := hfree x hx.1
      rw [hx.2] at hupd
      exact ⟨by simpa using hupd, by simp⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_filter] at hx₁ hx₂
      funext j
      by_cases hji : j = i
      · subst hji; rw [hx₁.2, hx₂.2]
      · have h := congrFun heq j
        simpa [Function.update_of_ne hji] using h
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨Function.update y i true, ?_, ?_⟩
      · rw [Finset.mem_filter]
        have hupd := hfree y hy.1
        rw [hy.2] at hupd
        exact ⟨by simpa using hupd, by simp⟩
      · funext j
        by_cases hji : j = i
        · subst hji; simp [hy.2]
        · simp [Function.update_of_ne hji]
  have hpart :
      (G.filter fun x ↦ x i = true).card + (G.filter fun x ↦ x i = false).card = G.card := by
    have hdisj : Disjoint (G.filter fun x ↦ x i = true) (G.filter fun x ↦ x i = false) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      rw [h1] at h2
      exact Bool.noConfusion h2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    cases hx : x i <;> simp
  omega

/-- On a free-degenerate variable `i`, standard Pauli-`Z` has zero expectation (`0`), whereas the
modified operator `Z̃_i` shifts the expectation to `(α - 1) / 2 > 0` (`main.tex:175-185`). -/
theorem rayleighQuotient_modifiedZOp_freeDegenerate {S : Finset (V → Bool)} (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) (α : ℝ) {i : V} (hfree : IsFreeDegenerate (groundSet S hS a) i) :
    (pauliZOp i).rayleighQuotient (groundUniformState S hS a) = 0 ∧
      (modifiedZOp α i).rayleighQuotient (groundUniformState S hS a) = (α - 1) / 2 := by
  have hcard_pos : (0 : ℝ) < ((groundSet S hS a).card : ℝ) :=
    Nat.cast_pos.mpr (groundSet_nonempty S hS a).card_pos
  have hhalf :
      (((groundSet S hS a).filter fun x ↦ x i = true).card : ℝ) /
          ((groundSet S hS a).card : ℝ) = 1 / 2 := by
    have hnat : (2 : ℝ) * (((groundSet S hS a).filter fun x ↦ x i = true).card : ℝ) =
        ((groundSet S hS a).card : ℝ) := by
      exact_mod_cast two_mul_card_filter_of_isFreeDegenerate hfree
    field_simp [hcard_pos.ne']
    linarith
  constructor
  · rw [rayleighQuotient_pauliZOp_groundUniformState, mul_div_assoc, hhalf]
    ring
  · rw [rayleighQuotient_modifiedZOp_groundUniformState, mul_div_assoc, hhalf]
    ring

/-- Three-case classification of modified readout `Z̃_i` on `groundUniformState` for `α > 1` and
`-1 < β < (α - 1) / 2` (Eqs. 15–16, `main.tex:177-185`):
- variables fixed to `true` across `V⋆` read out as `true` (expectation `-1 < β`),
- variables fixed to `false` across `V⋆` read out as `false` (expectation `α > β`),
- free-degenerate variables read out as `false` (expectation `(α - 1) / 2 > β`). -/
theorem modifiedZReadout_groundUniformState_cases {S : Finset (V → Bool)} (hS : S.Nonempty)
    (a : (V → Bool) → ℝ) {α β : ℝ} (hα : 1 < α) (hβlo : -1 < β) (hβhi : β < (α - 1) / 2)
    (i : V) :
    ((∀ x ∈ groundSet S hS a, x i = true) →
        modifiedZReadout α β (groundUniformState S hS a) i = true) ∧
      ((∀ x ∈ groundSet S hS a, x i = false) →
        modifiedZReadout α β (groundUniformState S hS a) i = false) ∧
      (IsFreeDegenerate (groundSet S hS a) i →
        modifiedZReadout α β (groundUniformState S hS a) i = false) := by
  have hcard_pos : (0 : ℝ) < ((groundSet S hS a).card : ℝ) :=
    Nat.cast_pos.mpr (groundSet_nonempty S hS a).card_pos
  refine ⟨?_, ?_, ?_⟩
  · intro hall
    rw [modifiedZReadout, rayleighQuotient_modifiedZOp_groundUniformState, decide_eq_true_iff]
    have hfilt : (groundSet S hS a).filter (fun x ↦ x i = true) = groundSet S hS a :=
      Finset.filter_true_of_mem hall
    rw [hfilt, mul_div_assoc, div_self hcard_pos.ne', mul_one]
    linarith
  · intro hall
    rw [modifiedZReadout, rayleighQuotient_modifiedZOp_groundUniformState, decide_eq_false_iff_not]
    have hfilt : (groundSet S hS a).filter (fun x ↦ x i = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      simp [hall x hx]
    rw [hfilt]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_div, sub_zero]
    linarith
  · intro hfree
    rw [modifiedZReadout, (rayleighQuotient_modifiedZOp_freeDegenerate hS a α hfree).2,
      decide_eq_false_iff_not]
    linarith

/-- Full optimal-solution recovery under independent single-variable degeneracies (Eqs. 15–16,
`main.tex:175-185`): if every variable is either fixed across `V⋆` or free-degenerate in `V⋆`,
then for `α > 1` and `-1 < β < (α - 1) / 2`, the readout vector `x̃⋆` belongs to `V⋆` (feasible
and optimal), is componentwise minimal in `V⋆` (preferring `0` on every degenerate coordinate),
and is recovered identically by `modifiedZReadout` on `iteState` for all sufficiently large `τ`. -/
theorem eventually_modifiedZReadout_iteState_eq_of_independent {S : Finset (V → Bool)}
    (hS : S.Nonempty) (a : (V → Bool) → ℝ) {α β : ℝ}
    (hα : 1 < α) (hβlo : -1 < β) (hβhi : β < (α - 1) / 2)
    (hindep : ∀ i : V,
      (∀ x ∈ groundSet S hS a, x i = true) ∨
        (∀ x ∈ groundSet S hS a, x i = false) ∨
        IsFreeDegenerate (groundSet S hS a) i) :
    let xtilde : V → Bool := fun i ↦ modifiedZReadout α β (groundUniformState S hS a) i
    xtilde ∈ groundSet S hS a ∧
      (∀ x ∈ groundSet S hS a, ∀ i : V, xtilde i = true → x i = true) ∧
      ∀ᶠ τ : ℝ in atTop,
        ∀ i : V,
          modifiedZReadout α β (iteState (diagHamiltonian a) (∑ x ∈ S, ket x) τ) i = xtilde i := by
  intro xtilde
  have hcard_pos : (0 : ℝ) < ((groundSet S hS a).card : ℝ) :=
    Nat.cast_pos.mpr (groundSet_nonempty S hS a).card_pos
  -- Step 1: xtilde agrees with `false` on every free-degenerate or all-false coordinate and `true`
  -- on every all-true coordinate, hence lies in `groundSet S hS a` by flipping free variables.
  have hmem : xtilde ∈ groundSet S hS a := by
    rcases groundSet_nonempty S hS a with ⟨x0, hx0⟩
    have hstep : ∀ s : Finset V,
        (fun i : V ↦ if i ∈ s then xtilde i else x0 i) ∈ groundSet S hS a := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hx0
      | insert j s hj ih =>
        have hcases := modifiedZReadout_groundUniformState_cases hS a hα hβlo hβhi j
        have hupd_eq :
            (fun i : V ↦ if i ∈ insert j s then xtilde i else x0 i) =
              Function.update (fun i : V ↦ if i ∈ s then xtilde i else x0 i) j (xtilde j) := by
          funext i
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        rw [hupd_eq]
        set y : V → Bool := fun i ↦ if i ∈ s then xtilde i else x0 i
        rcases hindep j with htrue | hfalse | hfree
        · have hxtilde_j : xtilde j = true := hcases.1 htrue
          have hcur : y j = true := htrue y ih
          rw [hxtilde_j, ← hcur, Function.update_eq_self]
          exact ih
        · have hxtilde_j : xtilde j = false := hcases.2.1 hfalse
          have hcur : y j = false := hfalse y ih
          rw [hxtilde_j, ← hcur, Function.update_eq_self]
          exact ih
        · have hxtilde_j : xtilde j = false := hcases.2.2 hfree
          cases hcur : y j
          · rw [hxtilde_j, ← hcur, Function.update_eq_self]
            exact ih
          · have hflip := hfree y ih
            rw [hcur] at hflip
            rw [hxtilde_j]
            simpa using hflip
    simpa using hstep Finset.univ
  -- Step 2: componentwise minimality.
  have hmin_comp : ∀ x ∈ groundSet S hS a, ∀ i : V, xtilde i = true → x i = true := by
    intro x hx i hti
    have hcases := modifiedZReadout_groundUniformState_cases hS a hα hβlo hβhi i
    dsimp only [xtilde] at hti
    rcases hindep i with htrue | hfalse | hfree
    · exact htrue x hx
    · rw [hcases.2.1 hfalse] at hti
      exact Bool.noConfusion hti
    · rw [hcases.2.2 hfree] at hti
      exact Bool.noConfusion hti
  -- Step 3: strict margin from threshold `β` guarantees finite-`τ` recovery along ITE.
  have hevent :
      ∀ᶠ τ : ℝ in atTop,
        ∀ i : V,
          modifiedZReadout α β (iteState (diagHamiltonian a) (∑ x ∈ S, ket x) τ) i = xtilde i := by
    have hlim := tendsto_iteState_sum_feasible hS a
    have hne : groundUniformState S hS a ≠ 0 := by
      intro h0
      have h1 := norm_groundUniformState S hS a
      rw [h0, norm_zero] at h1
      norm_num at h1
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have hrq :
        Tendsto
          (fun τ : ℝ ↦ (modifiedZOp α i).rayleighQuotient
            (iteState (diagHamiltonian a) (∑ x ∈ S, ket x) τ))
          atTop (𝓝 ((modifiedZOp α i).rayleighQuotient (groundUniformState S hS a))) := by
      rw [modifiedZOp]
      exact tendsto_rayleighQuotient_diagHamiltonian _ hlim hne
    have hcases := modifiedZReadout_groundUniformState_cases hS a hα hβlo hβhi i
    rcases hindep i with htrue | hfalse | hfree
    · have hexp_val :
          (modifiedZOp α i).rayleighQuotient (groundUniformState S hS a) = -1 := by
        rw [rayleighQuotient_modifiedZOp_groundUniformState]
        have hfilt : (groundSet S hS a).filter (fun x ↦ x i = true) = groundSet S hS a :=
          Finset.filter_true_of_mem htrue
        rw [hfilt, mul_div_assoc, div_self hcard_pos.ne', mul_one]
        ring
      rw [hexp_val] at hrq
      filter_upwards [hrq.eventually (Iio_mem_nhds hβlo)] with τ hτ
      rw [modifiedZReadout, decide_eq_true_iff.mpr hτ, show xtilde i = true from hcases.1 htrue]
    · have hexp_val :
          (modifiedZOp α i).rayleighQuotient (groundUniformState S hS a) = α := by
        rw [rayleighQuotient_modifiedZOp_groundUniformState]
        have hfilt : (groundSet S hS a).filter (fun x ↦ x i = true) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx; simp [hfalse x hx]
        rw [hfilt]
        simp
      rw [hexp_val] at hrq
      filter_upwards [hrq.eventually (Ioi_mem_nhds (by linarith : β < α))] with τ hτ
      rw [modifiedZReadout, decide_eq_false_iff_not.mpr (not_lt.mpr hτ.le),
        show xtilde i = false from hcases.2.1 hfalse]
    · have hexp_val := (rayleighQuotient_modifiedZOp_freeDegenerate hS a α hfree).2
      rw [hexp_val] at hrq
      filter_upwards [hrq.eventually (Ioi_mem_nhds hβhi)] with τ hτ
      rw [modifiedZReadout, decide_eq_false_iff_not.mpr (not_lt.mpr hτ.le),
        show xtilde i = false from hcases.2.2 hfree]
  exact ⟨hmem, hmin_comp, hevent⟩

/-- Formalization-note witness (`## Formalization Notes`, `main.tex:175-185`): when optimal
solutions have *coupled* degeneracy `V⋆ = {(1, 0), (0, 1)}` (neither coordinate is independently
flippable), independent single-site `Z̃_i` marginal readout with `α > 1` and `β < (α - 1) / 2`
outputs `(0, 0) ∉ V⋆`. -/
theorem coupled_degeneracy_marginal_note_witness {α β : ℝ} (hβhi : β < (α - 1) / 2) :
    let x10 : Fin 2 → Bool := ![true, false]
    let x01 : Fin 2 → Bool := ![false, true]
    let S : Finset (Fin 2 → Bool) := {x10, x01}
    let hS : S.Nonempty := ⟨x10, by simp [S]⟩
    let a : (Fin 2 → Bool) → ℝ := fun _ ↦ 0
    (fun i : Fin 2 ↦ modifiedZReadout α β (groundUniformState S hS a) i) = ![false, false] ∧
      (![false, false] : Fin 2 → Bool) ∉ S := by
  intro x10 x01 S hS a
  have hne : x10 ≠ x01 := by
    intro h
    have := congrFun h 0
    simp [x10, x01] at this
  have hG : groundSet S hS a = S := by
    ext x
    rw [mem_groundSet]
    have hinf : S.inf' hS a = 0 := by
      apply le_antisymm
      · exact Finset.inf'_le a (show x10 ∈ S by simp [S])
      · rw [Finset.le_inf'_iff]; intro _ _; rfl
    simp [a, hinf]
  have hcardS : S.card = 2 := by
    simp [S, hne]
  have hread : ∀ i : Fin 2, modifiedZReadout α β (groundUniformState S hS a) i = false := by
    intro i
    rw [modifiedZReadout, rayleighQuotient_modifiedZOp_groundUniformState, hG, hcardS,
      decide_eq_false_iff_not]
    have hfilt_card : (S.filter fun x ↦ x i = true).card = 1 := by
      fin_cases i
      · dsimp only
        have heq : S.filter (fun x ↦ x 0 = true) = {x10} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton, S, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl, h⟩ <;> simp_all [x10, x01]
          · rintro rfl; simp [x10]
        change (S.filter (fun x ↦ x 0 = true)).card = 1
        rw [heq]; simp
      · dsimp only
        have heq : S.filter (fun x ↦ x 1 = true) = {x01} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton, S, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl, h⟩ <;> simp_all [x10, x01]
          · rintro rfl; simp [x01]
        change (S.filter (fun x ↦ x 1 = true)).card = 1
        rw [heq]; simp
    rw [hfilt_card]
    push_cast
    linarith
  constructor
  · funext i
    fin_cases i <;> simp [hread]
  · simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h; have := congrFun h 0; simp [x10] at this
    · intro h; have := congrFun h 1; simp [x01] at this

end Papers.arxiv_2203_15246
