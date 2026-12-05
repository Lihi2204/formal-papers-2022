module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Mohamad, Hamad Alamri, Abdelhamid
   Bouchachia, "Scaling up Stochastic Gradient Descent for Non-convex Optimisation",
   arXiv:2210.02882 (v1), https://arxiv.org/abs/2210.02882. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2210_02882.ActorCritic
public import Papers.arxiv_2210_02882.SyntheticProcess
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Coupled HSA2C Updates, Communication-Time Bounds, and Softmax Witnesses

This module formalizes the coupled actor-critic master-worker synthetic process of HSA2C
(Section 8.2, Algorithms `\label{alg51}`–`\label{alg52}`), the communication and total
runtime bounds of Sections 3.4 and 8.2 (`DPSGD_main.tex`, lines 380 and 970–982), and concrete
non-degenerate softmax and linear-critic witnesses (`arXiv:2210.02882v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2210_02882.acPack`, `Papers.arxiv_2210_02882.acActor`,
  `Papers.arxiv_2210_02882.acCritic`, `Papers.arxiv_2210_02882.acSplit`,
  `Papers.arxiv_2210_02882.acBlockMatrix`: packing, splitting, and block-diagonal mask
  embedding on $\mathbb{R}^{d_{\mathrm{actor}} + d_{\mathrm{critic}}}$.
- `Papers.arxiv_2210_02882.hsa2cUpdateField`,
  `Papers.arxiv_2210_02882.hsa2cUpdateField_eq`,
  `Papers.arxiv_2210_02882.hsa2cMasterStep`,
  `Papers.arxiv_2210_02882.hsa2cMasterStep_eq_dpsgdMasterFieldSeq`,
  `Papers.arxiv_2210_02882.hsa2cMasterStep_coupledField_sub`: coupled HSA2C update field and
  asynchronous master-worker increment unrolling over `dpsgdMasterFieldSeq`.
- `Papers.arxiv_2210_02882.total_comm_time_bounds`,
  `Papers.arxiv_2210_02882.dist_total_time_bounds`,
  `Papers.arxiv_2210_02882.dist_total_time_bounds_inhabited`,
  `Papers.arxiv_2210_02882.comm_bottleneck_lt_dtt`,
  `Papers.arxiv_2210_02882.multistep_comm_time_reduction`: communication-time and total
  runtime inequalities.
- `Papers.arxiv_2210_02882.softmaxPolDensity`,
  `Papers.arxiv_2210_02882.gradient_log_softmaxPolDensity`,
  `Papers.arxiv_2210_02882.softmax_fin2_advantage_policyGrad_witness`,
  `Papers.arxiv_2210_02882.hsa2c_softmax_linear_critic_coupled_witness`: softmax policy calculus
  and concrete non-degenerate witnesses.

## Source correspondence

- `DPSGD_main.tex`, Algorithms `\label{alg51}`–`\label{alg52}` (lines 984–1036): `acPack`,
  `acActor`, `acCritic`, `acSplit`, `acBlockMatrix`, `hsa2cUpdateField`, `hsa2cUpdateField_eq`,
  `hsa2cMasterStep`, `hsa2cMasterStep_eq_dpsgdMasterFieldSeq`, `hsa2cMasterStep_coupledField_sub`.
- `DPSGD_main.tex`, Section 3.4 (line 380) and Section 8.2 (lines 970–982):
  `total_comm_time_bounds`, `dist_total_time_bounds`, `dist_total_time_bounds_inhabited`,
  `comm_bottleneck_lt_dtt`, `multistep_comm_time_reduction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02882

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace Topology

/-! ### Packed actor-critic vectors, block-diagonal masks, and coupled HSA2C evolution -/

/-- Pack actor and critic parameter vectors into `EuclideanSpace ℝ (Fin (dActor + dCritic))`. -/
def acPack {dActor dCritic : ℕ} (u : EuclideanSpace ℝ (Fin dActor))
    (uv : EuclideanSpace ℝ (Fin dCritic)) : EuclideanSpace ℝ (Fin (dActor + dCritic)) :=
  WithLp.toLp 2 (Fin.append u.ofLp uv.ofLp)

/-- Extract the actor coordinate from a packed actor-critic parameter vector. -/
def acActor {dActor dCritic : ℕ} (w : EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    EuclideanSpace ℝ (Fin dActor) :=
  WithLp.toLp 2 fun i : Fin dActor ↦ w.ofLp (Fin.castAdd dCritic i)

/-- Extract the critic coordinate from a packed actor-critic parameter vector. -/
def acCritic {dActor dCritic : ℕ} (w : EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    EuclideanSpace ℝ (Fin dCritic) :=
  WithLp.toLp 2 fun j : Fin dCritic ↦ w.ofLp (Fin.natAdd dActor j)

/-- Split a packed actor-critic parameter vector into an `(actor, critic)` product pair. -/
def acSplit {dActor dCritic : ℕ} (w : EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    EuclideanSpace ℝ (Fin dActor) × EuclideanSpace ℝ (Fin dCritic) :=
  (acActor w, acCritic w)

@[simp] theorem acActor_acPack {dActor dCritic : ℕ} (u : EuclideanSpace ℝ (Fin dActor))
    (uv : EuclideanSpace ℝ (Fin dCritic)) : acActor (acPack u uv) = u := by
  ext i; simp [acActor, acPack, Fin.append_left]

@[simp] theorem acCritic_acPack {dActor dCritic : ℕ} (u : EuclideanSpace ℝ (Fin dActor))
    (uv : EuclideanSpace ℝ (Fin dCritic)) : acCritic (acPack u uv) = uv := by
  ext j; simp [acCritic, acPack, Fin.append_right]

@[simp] theorem acPack_acActor_acCritic {dActor dCritic : ℕ}
    (w : EuclideanSpace ℝ (Fin (dActor + dCritic))) : acPack (acActor w) (acCritic w) = w := by
  ext k
  rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩
  · simp [acPack, acActor, Fin.append_left]
  · simp [acPack, acCritic, Fin.append_right]

@[simp] theorem acSplit_acPack {dActor dCritic : ℕ} (u : EuclideanSpace ℝ (Fin dActor))
    (uv : EuclideanSpace ℝ (Fin dCritic)) : acSplit (acPack u uv) = (u, uv) := by
  simp [acSplit]

@[simp] theorem acActor_add {dActor dCritic : ℕ}
    (x y : EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    acActor (x + y) = acActor x + acActor y := by ext i; rfl

@[simp] theorem acCritic_add {dActor dCritic : ℕ}
    (x y : EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    acCritic (x + y) = acCritic x + acCritic y := by ext j; rfl

@[simp] theorem acActor_sub {dActor dCritic : ℕ}
    (x y : EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    acActor (x - y) = acActor x - acActor y := by ext i; rfl

@[simp] theorem acCritic_sub {dActor dCritic : ℕ}
    (x y : EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    acCritic (x - y) = acCritic x - acCritic y := by ext j; rfl

@[simp] theorem acActor_neg {dActor dCritic : ℕ}
    (x : EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    acActor (-x) = -acActor x := by ext i; rfl

@[simp] theorem acCritic_neg {dActor dCritic : ℕ}
    (x : EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    acCritic (-x) = -acCritic x := by ext j; rfl

@[simp] theorem acActor_smul {dActor dCritic : ℕ} (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    acActor (c • x) = c • acActor x := by ext i; rfl

@[simp] theorem acCritic_smul {dActor dCritic : ℕ} (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    acCritic (c • x) = c • acCritic x := by ext j; rfl

theorem acActor_sum {dActor dCritic : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    acActor (∑ i ∈ s, f i) = ∑ i ∈ s, acActor (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i; rfl
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, acActor_add, ih]

theorem acCritic_sum {dActor dCritic : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    acCritic (∑ i ∈ s, f i) = ∑ i ∈ s, acCritic (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext j; rfl
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, acCritic_add, ih]

@[simp] theorem acPack_add {dActor dCritic : ℕ}
    (u₁ u₂ : EuclideanSpace ℝ (Fin dActor)) (uv₁ uv₂ : EuclideanSpace ℝ (Fin dCritic)) :
    acPack u₁ uv₁ + acPack u₂ uv₂ = acPack (u₁ + u₂) (uv₁ + uv₂) := by
  ext k
  rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩ <;>
    simp [acPack, Fin.append_left, Fin.append_right]

@[simp] theorem acPack_sub {dActor dCritic : ℕ}
    (u₁ u₂ : EuclideanSpace ℝ (Fin dActor)) (uv₁ uv₂ : EuclideanSpace ℝ (Fin dCritic)) :
    acPack u₁ uv₁ - acPack u₂ uv₂ = acPack (u₁ - u₂) (uv₁ - uv₂) := by
  ext k
  rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩ <;>
    simp [acPack, Fin.append_left, Fin.append_right]

@[simp] theorem acPack_smul {dActor dCritic : ℕ} (c : ℝ)
    (u : EuclideanSpace ℝ (Fin dActor)) (uv : EuclideanSpace ℝ (Fin dCritic)) :
    c • acPack u uv = acPack (c • u) (c • uv) := by
  ext k
  rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩ <;>
    simp [acPack, Fin.append_left, Fin.append_right]

theorem acPack_sum {dActor dCritic : ℕ} {ι : Type*} (s : Finset ι)
    (u : ι → EuclideanSpace ℝ (Fin dActor)) (uv : ι → EuclideanSpace ℝ (Fin dCritic)) :
    ∑ i ∈ s, acPack (u i) (uv i) = acPack (∑ i ∈ s, u i) (∑ i ∈ s, uv i) := by
  rw [← acPack_acActor_acCritic (∑ i ∈ s, acPack (u i) (uv i)), acActor_sum, acCritic_sum]
  simp_rw [acActor_acPack, acCritic_acPack]

@[simp] theorem acSplit_add {dActor dCritic : ℕ}
    (x y : EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    acSplit (x + y) = acSplit x + acSplit y :=
  Prod.ext (acActor_add x y) (acCritic_add x y)

@[simp] theorem acSplit_sub {dActor dCritic : ℕ}
    (x y : EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    acSplit (x - y) = acSplit x - acSplit y :=
  Prod.ext (acActor_sub x y) (acCritic_sub x y)

@[simp] theorem acSplit_smul {dActor dCritic : ℕ} (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    acSplit (c • x) = c • acSplit x :=
  Prod.ext (acActor_smul c x) (acCritic_smul c x)

theorem acSplit_sum {dActor dCritic : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    acSplit (∑ i ∈ s, f i) = ∑ i ∈ s, acSplit (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Prod.ext (by ext i; rfl) (by ext j; rfl)
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, acSplit_add, ih]

/-- Block-diagonal matrix embedding actor and critic matrices into
`Matrix (Fin (dActor + dCritic)) (Fin (dActor + dCritic)) ℝ`. -/
def acBlockMatrix {dActor dCritic : ℕ}
    (A : Matrix (Fin dActor) (Fin dActor) ℝ)
    (C : Matrix (Fin dCritic) (Fin dCritic) ℝ) :
    Matrix (Fin (dActor + dCritic)) (Fin (dActor + dCritic)) ℝ :=
  Matrix.of fun p q ↦
    match finSumFinEquiv.symm p, finSumFinEquiv.symm q with
    | .inl i, .inl i' => A i i'
    | .inr j, .inr j' => C j j'
    | _, _ => 0

theorem acBlockMatrix_isDiag {dActor dCritic : ℕ}
    {A : Matrix (Fin dActor) (Fin dActor) ℝ} {C : Matrix (Fin dCritic) (Fin dCritic) ℝ}
    (hA : A.IsDiag) (hC : C.IsDiag) : (acBlockMatrix A C).IsDiag := by
  intro p q hpq
  rcases finSumFinEquiv.surjective p with ⟨i | j, rfl⟩ <;>
    rcases finSumFinEquiv.surjective q with ⟨i' | j', rfl⟩ <;>
    simp only [acBlockMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
  · exact hA fun h ↦ hpq (by subst h; rfl)
  · exact hC fun h ↦ hpq (by subst h; rfl)

theorem isBinaryDiag_acBlockMatrix {dActor dCritic : ℕ}
    {A : Matrix (Fin dActor) (Fin dActor) ℝ} {C : Matrix (Fin dCritic) (Fin dCritic) ℝ}
    (hA : IsBinaryDiag A) (hC : IsBinaryDiag C) : IsBinaryDiag (acBlockMatrix A C) := by
  rw [isBinaryDiag_iff] at hA hC ⊢
  refine ⟨acBlockMatrix_isDiag hA.1 hC.1, fun p ↦ ?_⟩
  rcases finSumFinEquiv.surjective p with ⟨i | j, rfl⟩
  · simpa [acBlockMatrix] using hA.2 i
  · simpa [acBlockMatrix] using hC.2 j

theorem toEuclideanLin_acBlockMatrix {dActor dCritic : ℕ}
    (A : Matrix (Fin dActor) (Fin dActor) ℝ) (C : Matrix (Fin dCritic) (Fin dCritic) ℝ)
    (u : EuclideanSpace ℝ (Fin dActor)) (uv : EuclideanSpace ℝ (Fin dCritic)) :
    Matrix.toEuclideanLin (acBlockMatrix A C) (acPack u uv) =
      acPack (Matrix.toEuclideanLin A u) (Matrix.toEuclideanLin C uv) := by
  ext p
  change (∑ q : Fin (dActor + dCritic), acBlockMatrix A C p q * (acPack u uv).ofLp q) = _
  rw [Fin.sum_univ_add]
  rcases finSumFinEquiv.surjective p with ⟨i | j, rfl⟩
  · have hz : ∑ j' : Fin dCritic, acBlockMatrix A C (finSumFinEquiv (Sum.inl i))
        (Fin.natAdd dActor j') * (acPack u uv).ofLp (Fin.natAdd dActor j') = 0 := by
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      change acBlockMatrix A C (finSumFinEquiv (Sum.inl i))
        (finSumFinEquiv (Sum.inr j')) * _ = 0
      simp [acBlockMatrix]
    rw [hz, add_zero]
    simp only [finSumFinEquiv_apply_left, acPack, Fin.append_left]
    change ∑ i' : Fin dActor, acBlockMatrix A C (finSumFinEquiv (Sum.inl i))
        (finSumFinEquiv (Sum.inl i')) * u.ofLp i' = _
    simp [acBlockMatrix, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  · have hz : ∑ i' : Fin dActor, acBlockMatrix A C (finSumFinEquiv (Sum.inr j))
        (Fin.castAdd dCritic i') * (acPack u uv).ofLp (Fin.castAdd dCritic i') = 0 := by
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      change acBlockMatrix A C (finSumFinEquiv (Sum.inr j))
        (finSumFinEquiv (Sum.inl i')) * _ = 0
      simp [acBlockMatrix]
    rw [hz, zero_add]
    simp only [finSumFinEquiv_apply_right, acPack, Fin.append_right]
    change ∑ j' : Fin dCritic, acBlockMatrix A C (finSumFinEquiv (Sum.inr j))
        (finSumFinEquiv (Sum.inr j')) * uv.ofLp j' = _
    simp [acBlockMatrix, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Coupled HSA2C per-rollout update vector field on `Fin (dActor + dCritic)`
(`DPSGD_main.tex`, Algorithm `\label{alg52}`, lines 1011–1025). -/
noncomputable def hsa2cUpdateField {S A : Type*} {dActor dCritic n : ℕ}
    (polDensity : EuclideanSpace ℝ (Fin dActor) → S → A → ℝ)
    (vApprox : S → EuclideanSpace ℝ (Fin dCritic) → ℝ) (γ : ℝ)
    (trajState : Fin n → ℕ → S) (trajAct : Fin n → ℕ → A) (trajRew : Fin n → ℕ → ℝ)
    (tStart kSteps : Fin n → ℕ) (isTerminal : Fin n → Bool) (sTerminal : Fin n → S)
    (i : Fin n) (w : EuclideanSpace ℝ (Fin (dActor + dCritic))) :
    EuclideanSpace ℝ (Fin (dActor + dCritic)) :=
  let u := acActor w
  let uv := acCritic w
  let rBoot := bootstrapReturn (isTerminal i) (vApprox (sTerminal i) uv)
  let R : ℕ → ℝ := fun j ↦
    backwardReturnFold γ (trajRew i) (tStart i + j) (kSteps i - j) rBoot
  acPack
    (-∑ j ∈ Finset.range (kSteps i),
      (R j - vApprox (trajState i (tStart i + j)) uv) •
        gradient (fun θ' ↦ Real.log (polDensity θ' (trajState i (tStart i + j))
          (trajAct i (tStart i + j)))) u)
    (∑ j ∈ Finset.range (kSteps i),
      gradient (fun θv' ↦ (R j - vApprox (trajState i (tStart i + j)) θv') ^ 2) uv)

/-- Expansion of `hsa2cUpdateField` using `gradient_criticSqError` when `vApprox` is
differentiable along the rollout states. -/
theorem hsa2cUpdateField_eq {S A : Type*} {dActor dCritic n : ℕ}
    (polDensity : EuclideanSpace ℝ (Fin dActor) → S → A → ℝ)
    (vApprox : S → EuclideanSpace ℝ (Fin dCritic) → ℝ) (γ : ℝ)
    (trajState : Fin n → ℕ → S) (trajAct : Fin n → ℕ → A) (trajRew : Fin n → ℕ → ℝ)
    (tStart kSteps : Fin n → ℕ) (isTerminal : Fin n → Bool) (sTerminal : Fin n → S)
    (i : Fin n) (w : EuclideanSpace ℝ (Fin (dActor + dCritic)))
    (hdiff : ∀ j ∈ Finset.range (kSteps i),
      DifferentiableAt ℝ (vApprox (trajState i (tStart i + j))) (acCritic w)) :
    hsa2cUpdateField polDensity vApprox γ trajState trajAct trajRew tStart kSteps
        isTerminal sTerminal i w =
      let u := acActor w
      let uv := acCritic w
      let rBoot := bootstrapReturn (isTerminal i) (vApprox (sTerminal i) uv)
      let R : ℕ → ℝ := fun j ↦
        backwardReturnFold γ (trajRew i) (tStart i + j) (kSteps i - j) rBoot
      acPack
        (-∑ j ∈ Finset.range (kSteps i),
          (R j - vApprox (trajState i (tStart i + j)) uv) •
            gradient (fun θ' ↦ Real.log (polDensity θ' (trajState i (tStart i + j))
              (trajAct i (tStart i + j)))) u)
        (∑ j ∈ Finset.range (kSteps i),
          -(2 * (R j - vApprox (trajState i (tStart i + j)) uv)) •
            gradient (vApprox (trajState i (tStart i + j))) uv) := by
  dsimp only [hsa2cUpdateField]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ gradient_criticSqError _ (hdiff j hj)

/-- HSA2C global master update step aggregating $M$ worker actor-critic discrepancy pairs. -/
def hsa2cMasterStep {dActor dCritic M : ℕ} (ρ : ℝ)
    (pGlobal : EuclideanSpace ℝ (Fin dActor) × EuclideanSpace ℝ (Fin dCritic))
    (w : Fin M → EuclideanSpace ℝ (Fin dActor) × EuclideanSpace ℝ (Fin dCritic)) :
    EuclideanSpace ℝ (Fin dActor) × EuclideanSpace ℝ (Fin dCritic) :=
  pGlobal + ρ • ∑ m : Fin M, w m

theorem hsa2cMasterStep_def {dActor dCritic M : ℕ} (ρ : ℝ) :
    hsa2cMasterStep (dActor := dActor) (dCritic := dCritic) (M := M) ρ =
      fun pGlobal w ↦ pGlobal + ρ • ∑ m : Fin M, w m := by rfl

@[simp] theorem hsa2cMasterStep_apply {dActor dCritic M : ℕ} (ρ : ℝ)
    (pGlobal : EuclideanSpace ℝ (Fin dActor) × EuclideanSpace ℝ (Fin dCritic))
    (w : Fin M → EuclideanSpace ℝ (Fin dActor) × EuclideanSpace ℝ (Fin dCritic)) :
    hsa2cMasterStep ρ pGlobal w = pGlobal + ρ • ∑ m : Fin M, w m := by rfl

/-- Executing `dpsgdMasterFieldSeq` on the packed actor-critic space yields `hsa2cMasterStep`
at every global round (`DPSGD_main.tex`, Algorithms `\label{alg51}`–`\label{alg52}`). -/
theorem hsa2cMasterStep_eq_dpsgdMasterFieldSeq {dActor dCritic M n : ℕ} {Ω : Type*}
    (gradField : Fin n → EuclideanSpace ℝ (Fin (dActor + dCritic)) →
      EuclideanSpace ℝ (Fin (dActor + dCritic)))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ) (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin (dActor + dCritic)) (Fin (dActor + dCritic)) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin (dActor + dCritic)) (Fin (dActor + dCritic)) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (θ₀ : EuclideanSpace ℝ (Fin dActor)) (θv₀ : EuclideanSpace ℝ (Fin dCritic))
    {t : ℕ} (hτ : ∀ m : Fin M, τ t m ≤ t) (ω : Ω) :
    acSplit (dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx
        (acPack θ₀ θv₀) (t + 1) ω) =
      hsa2cMasterStep (ρ t)
        (acSplit (dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx
          (acPack θ₀ θv₀) t ω))
        (fun m ↦ acSplit
          (dpsgdWorkerWriteField gradField ρ η tildeB a τ readMask writeMask idx
              (acPack θ₀ θv₀) t m tildeB ω -
            dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx
              (acPack θ₀ θv₀) (t - τ t m) ω)) := by
  rw [dpsgdMasterFieldSeq_succ gradField ρ η tildeB a readMask writeMask idx (acPack θ₀ θv₀) hτ ω,
    acSplit_add, acSplit_smul, acSplit_sum, hsa2cMasterStep_apply]

/-- Unrolled coupled HSA2C global actor-critic increment over block-diagonal masks
(`DPSGD_main.tex`, Algorithms `\label{alg51}`–`\label{alg52}`, lines 984–1036): both actor
ascent and critic squared-TD descent read from the shared coupled read iterates
`(acActor uRead, acCritic uRead)`. -/
theorem hsa2cMasterStep_coupledField_sub {S A : Type*} {dActor dCritic M n : ℕ} {Ω : Type*}
    (polDensity : EuclideanSpace ℝ (Fin dActor) → S → A → ℝ)
    (vApprox : S → EuclideanSpace ℝ (Fin dCritic) → ℝ) (γ : ℝ)
    (trajState : Fin n → ℕ → S) (trajAct : Fin n → ℕ → A) (trajRew : Fin n → ℕ → ℝ)
    (tStart kSteps : Fin n → ℕ) (isTerminal : Fin n → Bool) (sTerminal : Fin n → S)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ) (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (rActor : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin dActor) (Fin dActor) ℝ)
    (rCritic : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin dCritic) (Fin dCritic) ℝ)
    (wActor : ℕ → Fin M → ℕ → Ω → Matrix (Fin dActor) (Fin dActor) ℝ)
    (wCritic : ℕ → Fin M → ℕ → Ω → Matrix (Fin dCritic) (Fin dCritic) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (θ₀ : EuclideanSpace ℝ (Fin dActor)) (θv₀ : EuclideanSpace ℝ (Fin dCritic))
    (t : ℕ) (ω : Ω)
    (hdiff : ∀ (m : Fin M) (b j : ℕ), j ∈ Finset.range (kSteps (idx t m b ω)) →
      DifferentiableAt ℝ (vApprox (trajState (idx t m b ω) (tStart (idx t m b ω) + j)))
        (acCritic (dpsgdWorkerReadField
          (hsa2cUpdateField polDensity vApprox γ trajState trajAct trajRew tStart kSteps
            isTerminal sTerminal)
          ρ η tildeB a τ
          (fun t m j r ω ↦ acBlockMatrix (rActor t m j r ω) (rCritic t m j r ω))
          (fun t m b ω ↦ acBlockMatrix (wActor t m b ω) (wCritic t m b ω))
          idx (acPack θ₀ θv₀) t m b ω))) :
    (let field := hsa2cUpdateField polDensity vApprox γ trajState trajAct trajRew tStart kSteps
      isTerminal sTerminal
     let rMask := fun t m j r ω ↦ acBlockMatrix (rActor t m j r ω) (rCritic t m j r ω)
     let wMask := fun t m b ω ↦ acBlockMatrix (wActor t m b ω) (wCritic t m b ω)
     acSplit (dpsgdMasterFieldSeq field ρ η tildeB a τ rMask wMask idx (acPack θ₀ θv₀) (t + 1) ω) -
      acSplit (dpsgdMasterFieldSeq field ρ η tildeB a τ rMask wMask idx (acPack θ₀ θv₀) t ω)) =
      (let field := hsa2cUpdateField polDensity vApprox γ trajState trajAct trajRew tStart kSteps
        isTerminal sTerminal
       let rMask := fun t m j r ω ↦ acBlockMatrix (rActor t m j r ω) (rCritic t m j r ω)
       let wMask := fun t m b ω ↦ acBlockMatrix (wActor t m b ω) (wCritic t m b ω)
       let uRead := fun m b ↦
        dpsgdWorkerReadField field ρ η tildeB a τ rMask wMask idx (acPack θ₀ θv₀) t m b ω
       let R := fun i uv j ↦ backwardReturnFold γ (trajRew i) (tStart i + j) (kSteps i - j)
        (bootstrapReturn (isTerminal i) (vApprox (sTerminal i) uv))
       ((η * ρ t) • ∑ m : Fin M, ∑ b ∈ Finset.range tildeB,
          Matrix.toEuclideanLin (wActor t m b ω)
            (∑ j ∈ Finset.range (kSteps (idx t m b ω)),
              (R (idx t m b ω) (acCritic (uRead m b)) j -
                vApprox (trajState (idx t m b ω) (tStart (idx t m b ω) + j))
                  (acCritic (uRead m b))) •
                gradient (fun θ' ↦ Real.log (polDensity θ'
                  (trajState (idx t m b ω) (tStart (idx t m b ω) + j))
                  (trajAct (idx t m b ω) (tStart (idx t m b ω) + j))))
                  (acActor (uRead m b))),
        -(η * ρ t) • ∑ m : Fin M, ∑ b ∈ Finset.range tildeB,
          Matrix.toEuclideanLin (wCritic t m b ω)
            (∑ j ∈ Finset.range (kSteps (idx t m b ω)),
              -(2 * (R (idx t m b ω) (acCritic (uRead m b)) j -
                vApprox (trajState (idx t m b ω) (tStart (idx t m b ω) + j))
                  (acCritic (uRead m b)))) •
                gradient (vApprox (trajState (idx t m b ω) (tStart (idx t m b ω) + j)))
                  (acCritic (uRead m b))))) := by
  dsimp only
  set field := hsa2cUpdateField polDensity vApprox γ trajState trajAct trajRew tStart kSteps
    isTerminal sTerminal
  set rMask := fun t m j r ω ↦ acBlockMatrix (rActor t m j r ω) (rCritic t m j r ω)
  set wMask := fun t m b ω ↦ acBlockMatrix (wActor t m b ω) (wCritic t m b ω)
  rw [← acSplit_sub, dpsgdMasterFieldSeq_succ_sub field ρ η tildeB a τ rMask wMask idx
    (acPack θ₀ θv₀) t ω]
  have hterm : ∀ (m : Fin M) (b : ℕ),
      Matrix.toEuclideanLin (wMask t m b ω)
        (field (idx t m b ω)
          (dpsgdWorkerReadField field ρ η tildeB a τ rMask wMask idx (acPack θ₀ θv₀) t m b ω)) =
      acPack
        (Matrix.toEuclideanLin (wActor t m b ω)
          (-∑ j ∈ Finset.range (kSteps (idx t m b ω)),
            (backwardReturnFold γ (trajRew (idx t m b ω)) (tStart (idx t m b ω) + j)
                (kSteps (idx t m b ω) - j) (bootstrapReturn (isTerminal (idx t m b ω))
                  (vApprox (sTerminal (idx t m b ω)) (acCritic (dpsgdWorkerReadField field ρ η
                    tildeB a τ rMask wMask idx (acPack θ₀ θv₀) t m b ω)))) -
              vApprox (trajState (idx t m b ω) (tStart (idx t m b ω) + j))
                (acCritic (dpsgdWorkerReadField field ρ η tildeB a τ rMask wMask idx
                  (acPack θ₀ θv₀) t m b ω))) •
              gradient (fun θ' ↦ Real.log (polDensity θ'
                (trajState (idx t m b ω) (tStart (idx t m b ω) + j))
                (trajAct (idx t m b ω) (tStart (idx t m b ω) + j))))
                (acActor (dpsgdWorkerReadField field ρ η tildeB a τ rMask wMask idx
                  (acPack θ₀ θv₀) t m b ω))))
        (Matrix.toEuclideanLin (wCritic t m b ω)
          (∑ j ∈ Finset.range (kSteps (idx t m b ω)),
            -(2 * (backwardReturnFold γ (trajRew (idx t m b ω)) (tStart (idx t m b ω) + j)
                (kSteps (idx t m b ω) - j) (bootstrapReturn (isTerminal (idx t m b ω))
                  (vApprox (sTerminal (idx t m b ω)) (acCritic (dpsgdWorkerReadField field ρ η
                    tildeB a τ rMask wMask idx (acPack θ₀ θv₀) t m b ω)))) -
              vApprox (trajState (idx t m b ω) (tStart (idx t m b ω) + j))
                (acCritic (dpsgdWorkerReadField field ρ η tildeB a τ rMask wMask idx
                  (acPack θ₀ θv₀) t m b ω)))) •
              gradient (vApprox (trajState (idx t m b ω) (tStart (idx t m b ω) + j)))
                (acCritic (dpsgdWorkerReadField field ρ η tildeB a τ rMask wMask idx
                  (acPack θ₀ θv₀) t m b ω)))) := fun m b ↦ by
    dsimp only [field, wMask]
    rw [hsa2cUpdateField_eq _ _ _ _ _ _ _ _ _ _ _ _ (hdiff m b), toEuclideanLin_acBlockMatrix]
  simp_rw [hterm, acPack_sum, acPack_smul, acSplit_acPack, map_neg, Finset.sum_neg_distrib,
    smul_neg, neg_smul, neg_neg]

/-! ### Communication-time bounds and distributed vs sequential runtime comparison -/

/-- Total communication time across $T$ global rounds lies in $[T \cdot T_c, M \cdot T \cdot T_c]$
when $M > 0$, $T_c \ge 0$, and each round's communication cost lies in $[T_c, M \cdot T_c]$. -/
theorem total_comm_time_bounds {T M : ℕ} {Tc : ℝ} {ttcRound : ℕ → ℝ}
    (hM : 0 < M) (hTc : 0 ≤ Tc)
    (hRound : ∀ t ∈ Finset.range T, Tc ≤ ttcRound t ∧ ttcRound t ≤ (M : ℝ) * Tc) :
    (T : ℝ) * Tc ≤ ∑ t ∈ Finset.range T, ttcRound t ∧
      ∑ t ∈ Finset.range T, ttcRound t ≤ (M : ℝ) * (T : ℝ) * Tc ∧
      (T : ℝ) * Tc ≤ (M : ℝ) * (T : ℝ) * Tc := by
  have h1M : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hTTc : 0 ≤ (T : ℝ) * Tc := mul_nonneg (Nat.cast_nonneg T) hTc
  refine ⟨?_, ?_, ?_⟩
  · calc (T : ℝ) * Tc = ∑ _t ∈ Finset.range T, Tc := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, ttcRound t := Finset.sum_le_sum fun t ht ↦ (hRound t ht).1
  · calc ∑ t ∈ Finset.range T, ttcRound t
        ≤ ∑ _t ∈ Finset.range T, (M : ℝ) * Tc := Finset.sum_le_sum fun t ht ↦ (hRound t ht).2
      _ = (M : ℝ) * (T : ℝ) * Tc := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  · calc (T : ℝ) * Tc = 1 * ((T : ℝ) * Tc) := (one_mul _).symm
      _ ≤ (M : ℝ) * ((T : ℝ) * Tc) := mul_le_mul_of_nonneg_right h1M hTTc
      _ = (M : ℝ) * (T : ℝ) * Tc := by ring

/-- Distributed total runtime $DTT = \sum_{t < T} (t_{c,t} + t_{\mathrm{comp},t})$ satisfies
$T \cdot T_c + STT / M \le DTT \le M \cdot T \cdot T_c + STT / nw$ with $STT / M \le STT / nw$,
where $STT = M \cdot T \cdot T_u$ is sequential A2C runtime (`DPSGD_main.tex`, Section 8.2,
line 975), under $0 < nw \le M$ and $T_c, T_u \ge 0$. -/
theorem dist_total_time_bounds {T M nw : ℕ} {Tc Tu : ℝ} {ttcRound tcompRound : ℕ → ℝ}
    (hM : 0 < M) (hnw : 0 < nw) (hnwM : nw ≤ M) (hTc : 0 ≤ Tc) (hTu : 0 ≤ Tu)
    (hComm : ∀ t ∈ Finset.range T, Tc ≤ ttcRound t ∧ ttcRound t ≤ (M : ℝ) * Tc)
    (hComp : ∀ t ∈ Finset.range T,
      Tu ≤ tcompRound t ∧ tcompRound t ≤ ((M : ℝ) / (nw : ℝ)) * Tu) :
    let STT := (M : ℝ) * (T : ℝ) * Tu
    let DTT := ∑ t ∈ Finset.range T, (ttcRound t + tcompRound t)
    (T : ℝ) * Tc + STT / (M : ℝ) ≤ DTT ∧ DTT ≤ (M : ℝ) * (T : ℝ) * Tc + STT / (nw : ℝ) ∧
      STT / (M : ℝ) ≤ STT / (nw : ℝ) ∧ (T : ℝ) * Tc ≤ (M : ℝ) * (T : ℝ) * Tc := by
  intro STT DTT
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hnwR : (0 : ℝ) < nw := Nat.cast_pos.mpr hnw
  have hnwM_R : (nw : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hnwM
  have hSTT : 0 ≤ STT := by dsimp only [STT]; positivity
  have hcomm := total_comm_time_bounds hM hTc hComm
  have hcomp_lo : (T : ℝ) * Tu ≤ ∑ t ∈ Finset.range T, tcompRound t := by
    calc (T : ℝ) * Tu = ∑ _t ∈ Finset.range T, Tu := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, tcompRound t := Finset.sum_le_sum fun t ht ↦ (hComp t ht).1
  have hcomp_hi : ∑ t ∈ Finset.range T, tcompRound t ≤
      ((M : ℝ) * (T : ℝ) * Tu) / (nw : ℝ) := by
    calc ∑ t ∈ Finset.range T, tcompRound t
        ≤ ∑ _t ∈ Finset.range T, ((M : ℝ) / (nw : ℝ)) * Tu :=
          Finset.sum_le_sum fun t ht ↦ (hComp t ht).2
      _ = ((M : ℝ) * (T : ℝ) * Tu) / (nw : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hsum : DTT = (∑ t ∈ Finset.range T, ttcRound t) + ∑ t ∈ Finset.range T, tcompRound t :=
    Finset.sum_add_distrib
  have hstt_div : STT / (M : ℝ) = (T : ℝ) * Tu := by
    dsimp only [STT]; field_simp [hMR.ne']
  have hstt_mono : STT / (M : ℝ) ≤ STT / (nw : ℝ) :=
    div_le_div_of_nonneg_left hSTT hnwR hnwM_R
  exact ⟨by rw [hsum, hstt_div]; linarith [hcomm.1, hcomp_lo],
    by rw [hsum]; dsimp only [STT]; linarith [hcomm.2.1, hcomp_hi], hstt_mono, hcomm.2.2⟩

/-- Non-vacuity witness for `dist_total_time_bounds`: for arbitrary $T, M, nw$ with
$0 < nw \le M$ and $T_c, T_u \ge 0$, the communication and computation round-interval hypotheses
`hComm` and `hComp` and all bounds of `dist_total_time_bounds` are jointly satisfied. -/
theorem dist_total_time_bounds_inhabited (T M nw : ℕ) (Tc Tu : ℝ)
    (hM : 0 < M) (hnw : 0 < nw) (hnwM : nw ≤ M) (hTc : 0 ≤ Tc) (hTu : 0 ≤ Tu) :
    ∃ ttcRound tcompRound : ℕ → ℝ,
      (∀ t ∈ Finset.range T, Tc ≤ ttcRound t ∧ ttcRound t ≤ (M : ℝ) * Tc) ∧
      (∀ t ∈ Finset.range T,
        Tu ≤ tcompRound t ∧ tcompRound t ≤ ((M : ℝ) / (nw : ℝ)) * Tu) ∧
      (let STT := (M : ℝ) * (T : ℝ) * Tu
       let DTT := ∑ t ∈ Finset.range T, (ttcRound t + tcompRound t)
       (T : ℝ) * Tc + STT / (M : ℝ) ≤ DTT ∧ DTT ≤ (M : ℝ) * (T : ℝ) * Tc + STT / (nw : ℝ) ∧
         STT / (M : ℝ) ≤ STT / (nw : ℝ) ∧ (T : ℝ) * Tc ≤ (M : ℝ) * (T : ℝ) * Tc) := by
  have h1M : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have h1_ratio : (1 : ℝ) ≤ (M : ℝ) / (nw : ℝ) :=
    (one_le_div (Nat.cast_pos.mpr hnw)).mpr (Nat.cast_le.mpr hnwM)
  have hComm : ∀ t ∈ Finset.range T, Tc ≤ Tc ∧ Tc ≤ (M : ℝ) * Tc := fun _ _ ↦
    ⟨le_rfl, (one_mul Tc).symm.le.trans (mul_le_mul_of_nonneg_right h1M hTc)⟩
  have hComp : ∀ t ∈ Finset.range T, Tu ≤ Tu ∧ Tu ≤ ((M : ℝ) / (nw : ℝ)) * Tu := fun _ _ ↦
    ⟨le_rfl, (one_mul Tu).symm.le.trans (mul_le_mul_of_nonneg_right h1_ratio hTu)⟩
  exact ⟨fun _ ↦ Tc, fun _ ↦ Tu, hComm, hComp,
    dist_total_time_bounds hM hnw hnwM hTc hTu hComm hComp⟩

/-- Communication bottleneck inequality (`DPSGD_main.tex`, Section 8.2, line 979): when
sequential runtime satisfies $STT = M \cdot T \cdot T_u \le T \cdot T_c$, total distributed
runtime $DTT = \sum_{t < T} (t_{c,t} + t_{\mathrm{comp},t})$ satisfies
$STT < STT(1 + 1 / M) \le DTT$. -/
theorem comm_bottleneck_lt_dtt {T M : ℕ} {Tc Tu : ℝ} {ttcRound tcompRound : ℕ → ℝ}
    (hM : 0 < M) (hT : 0 < T) (hTu : 0 < Tu)
    (hComm : ∀ t ∈ Finset.range T, Tc ≤ ttcRound t)
    (hComp : ∀ t ∈ Finset.range T, Tu ≤ tcompRound t)
    (hDom : (M : ℝ) * (T : ℝ) * Tu ≤ (T : ℝ) * Tc) :
    let STT := (M : ℝ) * (T : ℝ) * Tu
    let DTT := ∑ t ∈ Finset.range T, (ttcRound t + tcompRound t)
    STT < STT * (1 + 1 / (M : ℝ)) ∧ STT * (1 + 1 / (M : ℝ)) ≤ DTT := by
  intro STT DTT
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hSTT : 0 < STT := by dsimp only [STT]; positivity
  have hdiv : 0 < STT / (M : ℝ) := div_pos hSTT hMR
  have hstt_div : STT / (M : ℝ) = (T : ℝ) * Tu := by
    dsimp only [STT]; field_simp [hMR.ne']
  have hDTT_lo : (T : ℝ) * Tc + STT / (M : ℝ) ≤ DTT := by
    rw [hstt_div]
    calc (T : ℝ) * Tc + (T : ℝ) * Tu
        = ∑ _t ∈ Finset.range T, (Tc + Tu) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, (ttcRound t + tcompRound t) :=
          Finset.sum_le_sum fun t ht ↦ add_le_add (hComm t ht) (hComp t ht)
  have hexp : STT * (1 + 1 / (M : ℝ)) = STT + STT / (M : ℝ) := by ring
  rw [hexp]; exact ⟨by linarith, by linarith⟩

/-- Performing $B > 1$ local updates per round across $N_{\mathrm{total}} = B \cdot T$ local
updates reduces communication time by a strict factor of $B$. -/
theorem multistep_comm_time_reduction {B T : ℕ} {Tc : ℝ}
    (hB : 1 < B) (hT : 0 < T) (hTc : 0 < Tc) :
    (T : ℝ) * Tc = ((B * T : ℕ) : ℝ) * Tc / (B : ℝ) ∧
      (T : ℝ) * Tc < ((B * T : ℕ) : ℝ) * Tc := by
  have hBR : (1 : ℝ) < B := Nat.one_lt_cast.mpr hB
  have hB0 : (B : ℝ) ≠ 0 := by linarith
  have hTTc : 0 < (T : ℝ) * Tc := mul_pos (Nat.cast_pos.mpr hT) hTc
  exact ⟨by push_cast; field_simp [hB0], by push_cast; nlinarith⟩

/-! ### Softmax policy instantiation and non-vacuity witnesses on `Fin 2` -/

private lemma hasFDerivAt_finset_sum_euclid {d : ℕ} {ι : Type*} (u : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin d) → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ i ∈ u, DifferentiableAt ℝ (g i) θ) :
    HasFDerivAt (fun θ' ↦ ∑ i ∈ u, g i θ')
      (toDual ℝ (EuclideanSpace ℝ (Fin d)) (∑ i ∈ u, gradient (g i) θ)) θ := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) θ
  | @insert a u hau ih =>
    have ha := (hdiff a (Finset.mem_insert_self a u)).hasGradientAt.hasFDerivAt
    have hadd := ha.fun_add (ih fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert hau]; rw [map_add]; exact hadd

/-- Softmax policy probability mass function $\exp\langle\theta, \varphi(s, a)\rangle /
\sum_b \exp\langle\theta, \varphi(s, b)\rangle$ on a finite action space. -/
noncomputable def softmaxPolDensity {d : ℕ} {S A : Type*} [Fintype A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (s : S) (a : A) : ℝ :=
  Real.exp ⟪θ, φ s a⟫ / ∑ b : A, Real.exp ⟪θ, φ s b⟫

theorem softmaxPolDensity_def {d : ℕ} {S A : Type*} [Fintype A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) :
    softmaxPolDensity φ =
      fun θ s a ↦ Real.exp ⟪θ, φ s a⟫ / ∑ b : A, Real.exp ⟪θ, φ s b⟫ := by rfl

@[simp] theorem softmaxPolDensity_apply {d : ℕ} {S A : Type*} [Fintype A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (s : S) (a : A) :
    softmaxPolDensity φ θ s a = Real.exp ⟪θ, φ s a⟫ / ∑ b : A, Real.exp ⟪θ, φ s b⟫ := by rfl

section SoftmaxCalculus

variable {d : ℕ} {S A : Type*} [Fintype A] [Nonempty A] (φ : S → A → EuclideanSpace ℝ (Fin d))

private lemma softmaxDenom_pos (θ : EuclideanSpace ℝ (Fin d)) (s : S) :
    0 < ∑ b : A, Real.exp ⟪θ, φ s b⟫ :=
  Finset.sum_pos (fun b _ ↦ Real.exp_pos ⟪θ, φ s b⟫) Finset.univ_nonempty

/-- Softmax probabilities are strictly positive on any nonempty finite action space. -/
theorem softmaxPolDensity_pos (θ : EuclideanSpace ℝ (Fin d)) (s : S) (a : A) :
    0 < softmaxPolDensity φ θ s a := div_pos (Real.exp_pos _) (softmaxDenom_pos φ θ s)

private lemma softmaxPolDensity_le_one (θ : EuclideanSpace ℝ (Fin d)) (s : S) (a : A) :
    softmaxPolDensity φ θ s a ≤ 1 :=
  div_le_one_of_le₀ (Finset.single_le_sum (f := fun b : A ↦ Real.exp ⟪θ, φ s b⟫)
    (fun b _ ↦ (Real.exp_pos ⟪θ, φ s b⟫).le) (Finset.mem_univ a)) (softmaxDenom_pos φ θ s).le

/-- Softmax probabilities sum to $1$ across any nonempty finite action space. -/
theorem sum_softmaxPolDensity (θ : EuclideanSpace ℝ (Fin d)) (s : S) :
    ∑ a : A, softmaxPolDensity φ θ s a = 1 := by
  simp_rw [softmaxPolDensity_apply, ← Finset.sum_div]; exact div_self (softmaxDenom_pos φ θ s).ne'

private lemma hasFDerivAt_inner_const {n : ℕ} (v θ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun θ' ↦ ⟪θ', v⟫) (toDual ℝ (EuclideanSpace ℝ (Fin n)) v) θ := by
  have heq : (fun θ' : EuclideanSpace ℝ (Fin n) ↦ ⟪θ', v⟫) =
      ⇑(toDual ℝ (EuclideanSpace ℝ (Fin n)) v) := funext fun θ' ↦ real_inner_comm v θ'
  rw [heq]; exact (toDual ℝ (EuclideanSpace ℝ (Fin n)) v).hasFDerivAt

private lemma hasFDerivAt_log_softmaxPolDensity (θ : EuclideanSpace ℝ (Fin d)) (s : S) (a : A) :
    HasFDerivAt (fun θ' ↦ Real.log (softmaxPolDensity φ θ' s a))
      (toDual ℝ (EuclideanSpace ℝ (Fin d))
        (φ s a - ∑ b : A, softmaxPolDensity φ θ s b • φ s b)) θ := by
  have hterm : ∀ b : A, HasGradientAt (fun θ' ↦ Real.exp ⟪θ', φ s b⟫)
      (Real.exp ⟪θ, φ s b⟫ • φ s b) θ := fun b ↦ by
    have hexp := (hasFDerivAt_inner_const (φ s b) θ).exp
    rw [← map_smul] at hexp; exact hasGradientAt_iff_hasFDerivAt.mpr hexp
  have hdenom : HasFDerivAt (fun θ' ↦ ∑ b : A, Real.exp ⟪θ', φ s b⟫)
      (toDual ℝ (EuclideanSpace ℝ (Fin d)) (∑ b : A, Real.exp ⟪θ, φ s b⟫ • φ s b)) θ := by
    have hs := hasFDerivAt_finset_sum_euclid Finset.univ fun b _ ↦ (hterm b).differentiableAt
    rwa [Finset.sum_congr rfl fun b _ ↦ (hterm b).gradient] at hs
  have hlog_d : HasFDerivAt (fun θ' ↦ Real.log (∑ b : A, Real.exp ⟪θ', φ s b⟫))
      (toDual ℝ (EuclideanSpace ℝ (Fin d)) (∑ b : A, softmaxPolDensity φ θ s b • φ s b)) θ := by
    have hd := hdenom.log (softmaxDenom_pos φ θ s).ne'
    have hvec : (∑ b : A, Real.exp ⟪θ, φ s b⟫)⁻¹ • ∑ b : A, Real.exp ⟪θ, φ s b⟫ • φ s b =
        ∑ b : A, softmaxPolDensity φ θ s b • φ s b := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by
        rw [smul_smul, softmaxPolDensity_apply, div_eq_inv_mul]
    rw [← map_smul, hvec] at hd; exact hd
  have hsub : HasFDerivAt (fun θ' ↦ ⟪θ', φ s a⟫ - Real.log (∑ b : A, Real.exp ⟪θ', φ s b⟫))
      (toDual ℝ (EuclideanSpace ℝ (Fin d))
        (φ s a - ∑ b : A, softmaxPolDensity φ θ s b • φ s b)) θ := by
    simpa [map_sub] using (hasFDerivAt_inner_const (φ s a) θ).fun_sub hlog_d
  have hlog_eq : (fun θ' ↦ Real.log (softmaxPolDensity φ θ' s a)) =
      fun θ' ↦ ⟪θ', φ s a⟫ - Real.log (∑ b : A, Real.exp ⟪θ', φ s b⟫) := funext fun θ' ↦ by
    rw [softmaxPolDensity_apply,
      Real.log_div (Real.exp_pos _).ne' (softmaxDenom_pos φ θ' s).ne', Real.log_exp]
  rwa [hlog_eq]

/-- Score gradient for softmax: $\nabla_\theta \log \pi_\theta(a \mid s) = \varphi(s, a) -
\sum_b \pi_\theta(b \mid s)\varphi(s, b)$. -/
theorem gradient_log_softmaxPolDensity (θ : EuclideanSpace ℝ (Fin d)) (s : S) (a : A) :
    gradient (fun θ' ↦ Real.log (softmaxPolDensity φ θ' s a)) θ =
      φ s a - ∑ b : A, softmaxPolDensity φ θ s b • φ s b :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_log_softmaxPolDensity φ θ s a)).gradient

private lemma hasFDerivAt_softmaxPolDensity (θ : EuclideanSpace ℝ (Fin d)) (s : S) (a : A) :
    HasFDerivAt (fun θ' ↦ softmaxPolDensity φ θ' s a)
      (toDual ℝ (EuclideanSpace ℝ (Fin d)) (softmaxPolDensity φ θ s a •
        (φ s a - ∑ b : A, softmaxPolDensity φ θ s b • φ s b))) θ := by
  have hexp := (hasFDerivAt_log_softmaxPolDensity φ θ s a).exp
  have heq : (fun θ' ↦ Real.exp (Real.log (softmaxPolDensity φ θ' s a))) =
      fun θ' ↦ softmaxPolDensity φ θ' s a :=
    funext fun θ' ↦ Real.exp_log (softmaxPolDensity_pos φ θ' s a)
  rw [heq, Real.exp_log (softmaxPolDensity_pos φ θ s a), ← map_smul] at hexp; exact hexp

private lemma abs_softmaxPolDensity_sub_le (θ' θ : EuclideanSpace ℝ (Fin d)) (s : S) (a : A) :
    |softmaxPolDensity φ θ' s a - softmaxPolDensity φ θ s a| ≤
      (2 * ∑ b : A, ‖φ s b‖) * ‖θ' - θ‖ := by
  let f' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun x ↦
    toDual ℝ (EuclideanSpace ℝ (Fin d))
      (softmaxPolDensity φ x s a • (φ s a - ∑ b : A, softmaxPolDensity φ x s b • φ s b))
  have hf : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      HasFDerivWithinAt (fun y ↦ softmaxPolDensity φ y s a) (f' x) Set.univ x :=
    fun x _ ↦ (hasFDerivAt_softmaxPolDensity φ x s a).hasFDerivWithinAt
  have hbound : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      ‖f' x‖ ≤ 2 * ∑ b : A, ‖φ s b‖ := fun x _ ↦ by
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
      abs_of_pos (softmaxPolDensity_pos φ x s a)]
    have ha_le : ‖φ s a‖ ≤ ∑ b : A, ‖φ s b‖ :=
      Finset.single_le_sum (fun b _ ↦ norm_nonneg (φ s b)) (Finset.mem_univ a)
    have hsum_le : ‖∑ b : A, softmaxPolDensity φ x s b • φ s b‖ ≤ ∑ b : A, ‖φ s b‖ :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun b _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (softmaxPolDensity_pos φ x s b)]
        exact mul_le_of_le_one_left (norm_nonneg _) (softmaxPolDensity_le_one φ x s b)
    exact (mul_le_of_le_one_left (norm_nonneg _) (softmaxPolDensity_le_one φ x s a)).trans
      ((norm_sub_le _ _).trans (by linarith))
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hf hbound convex_univ
      (Set.mem_univ θ) (Set.mem_univ θ')

end SoftmaxCalculus

/-- Concrete non-degenerate softmax policy witness on `Fin 2` actions and
`EuclideanSpace ℝ (Fin 2)` parameters instantiating `policyGrad_advantage_eq_q` with a genuine
probability policy, nonzero advantage, and nonzero policy gradient. -/
theorem softmax_fin2_advantage_policyGrad_witness :
    ∃ (φ : Unit → Fin 2 → EuclideanSpace ℝ (Fin 2)) (qVal : Unit → Fin 2 → ℝ)
      (θ : EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure (policyMeasure Measure.count (softmaxPolDensity φ) θ ()) ∧
      advantageFn (policyMeasure Measure.count (softmaxPolDensity φ) θ) qVal () 0 ≠ 0 ∧
      gradient (fun θ' ↦ stateValue (policyMeasure Measure.count (softmaxPolDensity φ) θ')
        qVal ()) θ =
        ∫ a : Fin 2, (softmaxPolDensity φ θ () a * qVal () a) •
          gradient (fun θ' ↦ Real.log (softmaxPolDensity φ θ' () a)) θ ∂Measure.count ∧
      (∫ a : Fin 2, (softmaxPolDensity φ θ () a *
          advantageFn (policyMeasure Measure.count (softmaxPolDensity φ) θ) qVal () a) •
          gradient (fun θ' ↦ Real.log (softmaxPolDensity φ θ' () a)) θ ∂Measure.count =
        ∫ a : Fin 2, (softmaxPolDensity φ θ () a * qVal () a) •
          gradient (fun θ' ↦ Real.log (softmaxPolDensity φ θ' () a)) θ ∂Measure.count) ∧
      (∫ a : Fin 2, (softmaxPolDensity φ θ () a * qVal () a) •
          gradient (fun θ' ↦ Real.log (softmaxPolDensity φ θ' () a)) θ ∂Measure.count ≠ 0) := by
  let φ : Unit → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun _ a ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if a = i then (1 : ℝ) else 0)
  let qVal : Unit → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 2 else 0
  let θ : EuclideanSpace ℝ (Fin 2) := 0
  have hp : ∀ a : Fin 2, softmaxPolDensity φ θ () a = 1 / 2 := fun a ↦ by
    rw [softmaxPolDensity_apply, Fin.sum_univ_two]; simp [θ]; norm_num
  refine ⟨φ, qVal, θ, ?_, ?_, ?_, ?_, ?_⟩
  · refine isProbabilityMeasure_policyMeasure
      (Filter.Eventually.of_forall fun a ↦ (softmaxPolDensity_pos φ θ () a).le)
      Integrable.of_finite ?_
    rw [MeasureTheory.integral_count]; exact sum_softmaxPolDensity φ θ ()
  · have hsv : stateValue (policyMeasure Measure.count (softmaxPolDensity φ) θ) qVal () = 1 := by
      rw [stateValue_policyMeasure Measurable.of_discrete.aemeasurable
        (Filter.Eventually.of_forall fun a ↦ (softmaxPolDensity_pos φ θ () a).le),
        MeasureTheory.integral_count, Fin.sum_univ_two, hp 0, hp 1]
      simp [qVal]
    rw [advantageFn_apply, hsv]; simp [qVal]; norm_num
  · exact gradient_stateValue_policyMeasure_count qVal
      (fun a ↦ softmaxPolDensity_pos φ θ () a)
      (fun a ↦ (hasFDerivAt_softmaxPolDensity φ θ () a).differentiableAt)
  · exact policyGrad_advantage_eq_q (ε := 1)
      (bound := fun _ : Fin 2 ↦ 2 * ∑ b : Fin 2, ‖φ () b‖) zero_lt_one
      (fun _ _ ↦ continuous_of_discreteTopology.aestronglyMeasurable) Integrable.of_finite
      continuous_of_discreteTopology.aestronglyMeasurable
      (Filter.Eventually.of_forall fun a θ' _ ↦ abs_softmaxPolDensity_sub_le φ θ' θ () a)
      Integrable.of_finite
      (Filter.Eventually.of_forall fun a ↦ softmaxPolDensity_pos φ θ () a)
      (Filter.Eventually.of_forall fun a ↦
        (hasFDerivAt_softmaxPolDensity φ θ () a).differentiableAt)
      (fun θ' _ ↦ by rw [MeasureTheory.integral_count]; exact sum_softmaxPolDensity φ θ' ())
      Integrable.of_finite
  · intro hzero
    rw [MeasureTheory.integral_count, Fin.sum_univ_two, gradient_log_softmaxPolDensity,
      gradient_log_softmaxPolDensity, Fin.sum_univ_two, hp 0, hp 1] at hzero
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hzero
    simp [qVal, φ] at hcoord; norm_num at hcoord

/-- Concrete non-degenerate coupled HSA2C witness combining a `Fin 2` softmax actor with a
`Fin 1` linear critic (`bootstrapReturn`, `backwardReturnFold`, `acBlockMatrix`,
`hsa2cMasterStep_eq_dpsgdMasterFieldSeq`, and `hsa2cMasterStep_coupledField_sub`), verifying
nonzero coupled actor and critic updates and strict actor dependence on critic parameters. -/
theorem hsa2c_softmax_linear_critic_coupled_witness :
    ∃ (φ : Unit → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (vApprox : Unit → EuclideanSpace ℝ (Fin 1) → ℝ)
      (trajState : Fin 1 → ℕ → Unit) (trajAct : Fin 1 → ℕ → Fin 2)
      (trajRew : Fin 1 → ℕ → ℝ) (tStart kSteps : Fin 1 → ℕ)
      (isTerminal : Fin 1 → Bool) (sTerminal : Fin 1 → Unit)
      (wActor : ℕ → Fin 1 → ℕ → Unit → Matrix (Fin 2) (Fin 2) ℝ)
      (wCritic : ℕ → Fin 1 → ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ)
      (θ₀ : EuclideanSpace ℝ (Fin 2)) (θv₀ : EuclideanSpace ℝ (Fin 1)),
      IsBinaryDiag (acBlockMatrix (wActor 0 0 0 ()) (wCritic 0 0 0 ())) ∧
      (let field := hsa2cUpdateField (softmaxPolDensity φ) vApprox (1 / 2)
        trajState trajAct trajRew tStart kSteps isTerminal sTerminal
       let wMask := fun t m b ω ↦ acBlockMatrix (wActor t m b ω) (wCritic t m b ω)
       let rMask := fun (_ : ℕ) (_ : Fin 1) (_ _ : ℕ) (_ : Unit) ↦
        acBlockMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
       let v := dpsgdMasterFieldSeq field (fun _ ↦ 1) 1 1 id (fun _ _ ↦ 0)
        rMask wMask (fun _ _ _ _ ↦ 0) (acPack θ₀ θv₀)
       acActor (field 0 (acPack θ₀ θv₀)) ≠ acActor (field 0 (acPack θ₀ 0)) ∧
       (acSplit (v 1 ()) - acSplit (v 0 ())).1 ≠ 0 ∧
       (acSplit (v 1 ()) - acSplit (v 0 ())).2 ≠ 0) := by
  let φ : Unit → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun _ a ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if a = i then (1 : ℝ) else 0)
  let eCritic : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let vApprox : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ θv ↦ ⟪θv, eCritic⟫
  let trajState : Fin 1 → ℕ → Unit := fun _ _ ↦ ()
  let trajAct : Fin 1 → ℕ → Fin 2 := fun _ j ↦ if j = 0 then 0 else 1
  let trajRew : Fin 1 → ℕ → ℝ := fun _ j ↦ if j = 0 then 1 else 2
  let tStart : Fin 1 → ℕ := fun _ ↦ 0
  let kSteps : Fin 1 → ℕ := fun _ ↦ 2
  let isTerminal : Fin 1 → Bool := fun _ ↦ false
  let sTerminal : Fin 1 → Unit := fun _ ↦ ()
  let wActor : ℕ → Fin 1 → ℕ → Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ _ ↦ 1
  let wCritic : ℕ → Fin 1 → ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ _ ↦ 1
  let θ₀ : EuclideanSpace ℝ (Fin 2) := 0
  let θv₀ : EuclideanSpace ℝ (Fin 1) := (4 : ℝ) • eCritic
  let field := hsa2cUpdateField (softmaxPolDensity φ) vApprox (1 / 2)
    trajState trajAct trajRew tStart kSteps isTerminal sTerminal
  let wMask := fun t m b ω ↦ acBlockMatrix (wActor t m b ω) (wCritic t m b ω)
  let rMask := fun (_ : ℕ) (_ : Fin 1) (_ _ : ℕ) (_ : Unit) ↦
    acBlockMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hvApprox_diff : ∀ s θv, DifferentiableAt ℝ (vApprox s) θv :=
    fun _ θv ↦ (hasFDerivAt_inner_const eCritic θv).differentiableAt
  have hvApprox_grad : ∀ s θv, gradient (vApprox s) θv = eCritic :=
    fun _ θv ↦ (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_inner_const eCritic θv)).gradient
  have hp0 : ∀ a : Fin 2, softmaxPolDensity φ θ₀ () a = 1 / 2 := fun a ↦ by
    rw [softmaxPolDensity_apply, Fin.sum_univ_two]; simp [θ₀]; norm_num
  have hgrad_log0 : ((gradient (fun θ' ↦ Real.log (softmaxPolDensity φ θ' () 0)) θ₀).ofLp 0) =
      1 / 2 := by
    rw [gradient_log_softmaxPolDensity, Fin.sum_univ_two, hp0 0, hp0 1]; simp [φ]; norm_num
  have hgrad_log1 : ((gradient (fun θ' ↦ Real.log (softmaxPolDensity φ θ' () 1)) θ₀).ofLp 0) =
      -(1 / 2) := by
    rw [gradient_log_softmaxPolDensity, Fin.sum_univ_two, hp0 0, hp0 1]; simp [φ]
  have hθv0_val : vApprox () θv₀ = 4 := by
    simp only [vApprox, θv₀, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [eCritic]
  have h0_val : vApprox () (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    simp [vApprox]
  have hR4_0 : backwardReturnFold (1 / 2) (trajRew 0) 0 2 (bootstrapReturn (isTerminal 0) 4) =
      3 := by
    simp only [backwardReturnFold_eq_sum_add, isTerminal, trajRew, bootstrapReturn_false,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hR4_1 : backwardReturnFold (1 / 2) (trajRew 0) 1 1 (bootstrapReturn (isTerminal 0) 4) =
      4 := by
    simp only [backwardReturnFold_eq_sum_add, isTerminal, trajRew, bootstrapReturn_false,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hR0_0 : backwardReturnFold (1 / 2) (trajRew 0) 0 2 (bootstrapReturn (isTerminal 0) 0) =
      2 := by
    simp only [backwardReturnFold_eq_sum_add, isTerminal, trajRew, bootstrapReturn_false,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hR0_1 : backwardReturnFold (1 / 2) (trajRew 0) 1 1 (bootstrapReturn (isTerminal 0) 0) =
      2 := by
    simp only [backwardReturnFold_eq_sum_add, isTerminal, trajRew, bootstrapReturn_false,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hact4 : (acActor (field 0 (acPack θ₀ θv₀))).ofLp 0 = 1 / 2 := by
    dsimp only [field, hsa2cUpdateField]
    simp only [acActor_acPack, acCritic_acPack, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, kSteps, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have ht0 : tStart 0 + 0 = 0 := rfl
    have ht1 : tStart 0 + 1 = 1 := rfl
    simp only [ht0, ht1, trajState, trajAct, Nat.one_ne_zero, ↓reduceIte, sTerminal, hθv0_val,
      hR4_0, hR4_1]
    rw [hgrad_log0]
    norm_num
  have hact0 : (acActor (field 0 (acPack θ₀ 0))).ofLp 0 = 0 := by
    dsimp only [field, hsa2cUpdateField]
    simp only [acActor_acPack, acCritic_acPack, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, kSteps, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have ht0 : tStart 0 + 0 = 0 := rfl
    have ht1 : tStart 0 + 1 = 1 := rfl
    simp only [ht0, ht1, trajState, trajAct, Nat.one_ne_zero, ↓reduceIte, sTerminal, h0_val,
      hR0_0, hR0_1]
    rw [hgrad_log0, hgrad_log1]
    norm_num
  refine ⟨φ, vApprox, trajState, trajAct, trajRew, tStart, kSteps, isTerminal, sTerminal,
    wActor, wCritic, θ₀, θv₀, isBinaryDiag_acBlockMatrix isBinaryDiag_one isBinaryDiag_one, ?_⟩
  have hsub := hsa2cMasterStep_coupledField_sub (softmaxPolDensity φ) vApprox (1 / 2)
    trajState trajAct trajRew tStart kSteps isTerminal sTerminal
    (fun _ ↦ 1) 1 1 id (fun _ _ ↦ 0) (fun _ _ _ _ _ ↦ 1) (fun _ _ _ _ _ ↦ 1)
    wActor wCritic (fun _ _ _ _ ↦ 0) θ₀ θv₀ 0 ()
    (fun _ _ _ _ ↦ hvApprox_diff () _)
  have hread0 : dpsgdWorkerReadField field (fun _ ↦ 1) 1 1 id (fun _ _ ↦ 0)
      rMask wMask (fun _ _ _ _ ↦ 0) (acPack θ₀ θv₀) 0 0 0 () = acPack θ₀ θv₀ := by
    rw [dpsgdWorkerReadField_zero, dpsgdWorkerWriteField_zero _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (),
      dpsgdMasterFieldSeq_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hc := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
    rw [hact4, hact0] at hc
    norm_num at hc
  · have h1 := congr_arg Prod.fst hsub
    dsimp only at h1
    change (acSplit (dpsgdMasterFieldSeq field (fun _ ↦ 1) 1 1 id (fun _ _ ↦ 0) rMask wMask
          (fun _ _ _ _ ↦ 0) (acPack θ₀ θv₀) (0 + 1) ()) -
        acSplit (dpsgdMasterFieldSeq field (fun _ ↦ 1) 1 1 id (fun _ _ ↦ 0) rMask wMask
          (fun _ _ _ _ ↦ 0) (acPack θ₀ θv₀) 0 ())).1 ≠ 0
    dsimp only [field, rMask, wMask]
    rw [h1]
    simp only [one_mul, Fin.sum_univ_one, Finset.sum_range_one]
    intro hz
    have hcoord := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hz
    have hwA : wActor 0 0 0 () = 1 := rfl
    rw [hwA] at hcoord
    simp only [PiLp.smul_apply, smul_eq_mul, toEuclideanLin_apply_of_isDiag Matrix.isDiag_one,
      Matrix.one_apply_eq, one_mul] at hcoord
    have hr0' : dpsgdWorkerReadField (hsa2cUpdateField (softmaxPolDensity φ) vApprox (1 / 2)
        trajState trajAct trajRew tStart kSteps isTerminal sTerminal)
        (fun _ ↦ 1) 1 1 id (fun _ _ ↦ 0)
        (fun _ _ _ _ _ ↦ acBlockMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun t m b ω ↦ acBlockMatrix (wActor t m b ω) (wCritic t m b ω))
        (fun _ _ _ _ ↦ 0) (acPack θ₀ θv₀) 0 0 0 () = acPack θ₀ θv₀ := hread0
    simp only [hr0', acActor_acPack, acCritic_acPack, kSteps, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, tStart, trajState, trajAct, ↓reduceIte,
      sTerminal, hθv0_val, hR4_0, hR4_1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at hcoord
    rw [hgrad_log0] at hcoord
    norm_num at hcoord
  · have h2 := congr_arg Prod.snd hsub
    dsimp only at h2
    change (acSplit (dpsgdMasterFieldSeq field (fun _ ↦ 1) 1 1 id (fun _ _ ↦ 0) rMask wMask
          (fun _ _ _ _ ↦ 0) (acPack θ₀ θv₀) (0 + 1) ()) -
        acSplit (dpsgdMasterFieldSeq field (fun _ ↦ 1) 1 1 id (fun _ _ ↦ 0) rMask wMask
          (fun _ _ _ _ ↦ 0) (acPack θ₀ θv₀) 0 ())).2 ≠ 0
    dsimp only [field, rMask, wMask]
    rw [h2]
    simp only [one_mul, Fin.sum_univ_one, Finset.sum_range_one]
    intro hz
    have hcoord := congr_arg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) hz
    have hwC : wCritic 0 0 0 () = 1 := rfl
    rw [hwC] at hcoord
    simp only [PiLp.smul_apply, smul_eq_mul, toEuclideanLin_apply_of_isDiag Matrix.isDiag_one,
      Matrix.one_apply_eq, one_mul] at hcoord
    have hr0' : dpsgdWorkerReadField (hsa2cUpdateField (softmaxPolDensity φ) vApprox (1 / 2)
        trajState trajAct trajRew tStart kSteps isTerminal sTerminal)
        (fun _ ↦ 1) 1 1 id (fun _ _ ↦ 0)
        (fun _ _ _ _ _ ↦ acBlockMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun t m b ω ↦ acBlockMatrix (wActor t m b ω) (wCritic t m b ω))
        (fun _ _ _ _ ↦ 0) (acPack θ₀ θv₀) 0 0 0 () = acPack θ₀ θv₀ := hread0
    simp only [hr0', acCritic_acPack, kSteps, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, tStart, trajState, sTerminal, hθv0_val, hR4_0, hR4_1,
      hvApprox_grad, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at hcoord
    have hec : eCritic.ofLp 0 = 1 := rfl
    rw [hec] at hcoord
    norm_num at hcoord

end Papers.arxiv_2210_02882
