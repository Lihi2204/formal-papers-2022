module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa D'Amore, Emil Constantinescu, Luisa
   Carracciuolo, "A scalable space-time domain decomposition approach for solving large-scale
   nonlinear regularized inverse ill-posed problems in 4D variational data assimilation",
   arXiv:2205.06649 (v1), https://arxiv.org/abs/2205.06649, DOI:
   https://doi.org/10.1007/s10915-022-01826-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

/-!
# Foundations and Definitions for Space-Time Domain Decomposition 4D-Var

Core data structures, partition-of-unity restriction/extension operators, covariance submatrix
restrictions, overlap penalties, and scalability metrics for Luisa D'Amore, Emil Constantinescu,
and Luisa Carracciuolo, *A scalable space-time domain decomposition approach for solving
large-scale nonlinear regularized inverse ill-posed problems in 4D variational data assimilation*
(`DD4DVARrevisedversion2021.tex`).

## Main declarations

* **Continuous & discrete 4D-Var setup**: `VarAssimilationProb`, `timeGrid`, `costFunctional`,
  `ContinuousForecastModel`, `ContinuousObsOperator`, `IsGlobalMinimizer`, `seqMatProd`,
  `seqMatProd_transpose`, `inner_seqMatProd_eq`.
* **Continuous domain decomposition**: `ContinuousDomainDecomp`, `subdomain`, `IsCovering`,
  `IsLipschitzDecomp`, `HasAdjacentOverlap`, `contMultiplicity`, `contWeight`, `contRO`, `contEO`,
  `contRawRO`, `contPrintedRO`, `sum_contEO_contRO_eq`, `restrictForecastModel`,
  `restrictForecastModel_apply_mem`, `restrictForecastModel_semigroup_eq`.
* **Discrete decomposition, covariance & overlap penalties**: `vecRestrict`, `vecExtend`,
  `inner_vecExtend_eq_inner_vecRestrict`, `inner_vecExtend_toEuclideanLin_vecExtend`,
  `weightedNorm_restrictCovMat_eq`, `DiscreteSpaceTimeDecomp`, `IsSubdomainSeparableCov`,
  `restrictCovMat`, `restrictObsMat`, `restrictDiscreteRollout`, `restrictStepTLM`,
  `weightedLocalNormSq`, `weightedTimeSum`, `spaceIdxCast`, `castSpaceVec`, `overlapPenalty`.
* **Scalability metrics**: `UniformDecompGrid`, `scaleupFactor`, `measuredScaleup`,
  `weakScaleupAlpha`, `overheadAlpha`.

## Source correspondence

* Section 2 (`\label{cond1}`, `\label{cond2}`, `\label{Eq_propAdj}`, `\label{adjProd}`,
  `\label{min3}`, `\label{min3sec}`): `VarAssimilationProb`, `timeGrid`, `costFunctional`,
  `ContinuousForecastModel`, `ContinuousObsOperator`, `IsGlobalMinimizer`, `seqMatProd`,
  `seqMatProd_transpose`, `inner_seqMatProd_eq`.
* Section 3 (`\label{domdecom}`, `\label{DDOmega}`, `\label{decom}`, `\label{DDOmegaT}`,
  `\label{decomT}`, `\label{decomall}`, `\label{defrestrfun}`, `\label{rest}`, `\label{restricted}`,
  lines 401–439, `\label{overl}`, `\label{ospatial}`, `\label{otime}`): `ContinuousDomainDecomp`,
  `restrictForecastModel`, `DiscreteSpaceTimeDecomp`, `restrictCovMat`, `restrictObsMat`,
  `restrictDiscreteRollout`, `restrictStepTLM`, `weightedLocalNormSq`, `weightedTimeSum`,
  `overlapPenalty`.
* Section 6 (`\label{scaleup}`, `\label{surfacetovolume}`, `\label{measurscale}`, `\label{alpha}`):
  `UniformDecompGrid`, `scaleupFactor`, `measuredScaleup`, `weakScaleupAlpha`, `overheadAlpha`.

## Formalization Notes

* `\label{defrestrfun}` (lines 298–305): shadows overlaps, swaps `(\bar{h}, \bar{k})`, and as
  disjoint `{1, 1/2, 1/4}` branching (`contPrintedRO`) fails `\eqref{rest}` on `≥ 3`-way overlaps;
  `contRO` repairs this via exact `contWeight`.
* Section 3 discrete restriction (lines 543–548): `printedDiscSpaceRO` assigns `1 / 2` on any
  shared index; `discSpaceRO` uses exact `discSpaceWeight`.
* Section 6 (`\eqref{scaleup}`, `\eqref{alpha}`): `weakScaleupAlpha` uses
  `P(QP * N_loc) / (QP ^ deg(P) * P(N_loc))`; `overheadAlpha` uses `s_loc / (1 + s_loc * sv)`.
-/

@[expose] public section

namespace Papers.arxiv_2205_06649

open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Continuous & Discrete 4D-Var Problem -/

section ProblemDefs

/-- Discrete 4D-Var variational data assimilation problem on an `M`-step time window and
`K`-dimensional spatial state vector with `nobs`-dimensional observations. -/
@[ext] structure VarAssimilationProb where
  /-- Number of discrete time steps in the assimilation window. -/
  M : ℕ
  /-- Spatial state vector dimension. -/
  K : ℕ
  /-- Observation vector dimension at each time step. -/
  nobs : ℕ
  /-- Initial time `t₀`. -/
  t0 : ℝ
  /-- Uniform time step `Δt`. -/
  dt : ℝ
  /-- Regularization parameter `λ`. -/
  lam : ℝ
  /-- Background initial state `u₀ᵇ ∈ ℝ^K`. -/
  u0b : EuclideanSpace ℝ (Fin K)
  /-- Background error covariance matrix `B ∈ ℝ^{K × K}`. -/
  B : Matrix (Fin K) (Fin K) ℝ
  /-- Observation error covariance matrices `R_k ∈ ℝ^{nobs × nobs}` for `k : Fin M`. -/
  R : Fin M → Matrix (Fin nobs) (Fin nobs) ℝ
  /-- Observation operators `H^(k) : ℝ^K → ℝ^{nobs}` at each time step. -/
  H : Fin M → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin nobs)
  /-- Discrete forecast rollout `u ↦ (k ↦ M^{0,k}(u))`. -/
  rollout : EuclideanSpace ℝ (Fin K) → Fin M → EuclideanSpace ℝ (Fin K)
  /-- Observation vectors `v_k ∈ ℝ^{nobs}` at each time step. -/
  v : Fin M → EuclideanSpace ℝ (Fin nobs)

namespace VarAssimilationProb

variable (prob : VarAssimilationProb)

/-- Discrete assimilation time grid `t_k = t₀ + k * Δt` for `k : Fin prob.M`. -/
def timeGrid (k : Fin prob.M) : ℝ := prob.t0 + (k : ℝ) * prob.dt
theorem timeGrid_def (k : Fin prob.M) : prob.timeGrid k = prob.t0 + (k : ℝ) * prob.dt := rfl
@[simp, grind =]
theorem timeGrid_apply (k : Fin prob.M) : prob.timeGrid k = prob.t0 + (k : ℝ) * prob.dt := rfl

/-- Discrete 4D-Var cost functional `J(u)` combining background and observation misfits. -/
noncomputable def costFunctional (u : EuclideanSpace ℝ (Fin prob.K)) : ℝ :=
  Matrix.weightedNorm prob.B⁻¹ (u - prob.u0b) ^ 2 + prob.lam * ∑ k : Fin prob.M,
    Matrix.weightedNorm (prob.R k)⁻¹ (prob.H k (prob.rollout u k) - prob.v k) ^ 2
theorem costFunctional_def (u : EuclideanSpace ℝ (Fin prob.K)) :
    prob.costFunctional u = Matrix.weightedNorm prob.B⁻¹ (u - prob.u0b) ^ 2 +
      prob.lam * ∑ k : Fin prob.M,
        Matrix.weightedNorm (prob.R k)⁻¹ (prob.H k (prob.rollout u k) - prob.v k) ^ 2 := rfl
@[simp, grind =] theorem costFunctional_apply (u : EuclideanSpace ℝ (Fin prob.K)) :
    prob.costFunctional u = Matrix.weightedNorm prob.B⁻¹ (u - prob.u0b) ^ 2 +
      prob.lam * ∑ k : Fin prob.M,
        Matrix.weightedNorm (prob.R k)⁻¹ (prob.H k (prob.rollout u k) - prob.v k) ^ 2 := rfl

/-- Nonnegativity of `VarAssimilationProb.costFunctional` when `0 ≤ prob.lam`. -/
theorem costFunctional_nonneg (hlam : 0 ≤ prob.lam) (u : EuclideanSpace ℝ (Fin prob.K)) :
    0 ≤ prob.costFunctional u := by
  rw [costFunctional_def]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Inner-product quadratic form of `costFunctional` when `B` and `R k` are positive definite. -/
theorem costFunctional_eq_inner (hB : prob.B.PosDef) (hR : ∀ k, (prob.R k).PosDef)
    (u : EuclideanSpace ℝ (Fin prob.K)) :
    prob.costFunctional u =
      ⟪u - prob.u0b, prob.B⁻¹.toEuclideanLin (u - prob.u0b)⟫_ℝ +
        prob.lam * ∑ k : Fin prob.M, ⟪prob.H k (prob.rollout u k) - prob.v k,
          (prob.R k)⁻¹.toEuclideanLin (prob.H k (prob.rollout u k) - prob.v k)⟫_ℝ := by
  rw [costFunctional_def, Matrix.weightedNorm_sq_of_posSemidef hB.inv.posSemidef]
  congr 2; exact Finset.sum_congr rfl fun k _ ↦
    Matrix.weightedNorm_sq_of_posSemidef (hR k).inv.posSemidef _

end VarAssimilationProb

/-- Continuous forecast model initial-value problem on a space-time domain `Δ × Ω`. -/
@[ext] structure ContinuousForecastModel (F : Type*) where
  /-- Global temporal domain `Δ`. -/
  domDelta : Set ℝ
  /-- Global spatial domain `Ω`. -/
  domOmega : Set F
  /-- Flow map `eval t₀ t u₀ x` giving the state at `(t, x)` from initial condition `u₀` at `t₀`. -/
  eval : ℝ → ℝ → (F → ℝ) → F → ℝ
  /-- Initial-value identity `eval t₀ t₀ u₀ x = u₀ x` for `(t₀, x) ∈ Δ × Ω`. -/
  eval_initial : ∀ t₀ ∈ domDelta, ∀ (u₀ : F → ℝ), ∀ x ∈ domOmega, eval t₀ t₀ u₀ x = u₀ x

namespace ContinuousForecastModel

/-- Semigroup flow-consistency property of a continuous forecast model on `Δ × Ω`. -/
def IsFlowConsistent {F : Type*} (m : ContinuousForecastModel F) : Prop :=
  ∀ t₀ ∈ m.domDelta, ∀ t₁ ∈ m.domDelta, ∀ t₂ ∈ m.domDelta, ∀ (u₀ : F → ℝ), ∀ x ∈ m.domOmega,
    m.eval t₁ t₂ (m.eval t₀ t₁ u₀) x = m.eval t₀ t₂ u₀ x

theorem isFlowConsistent_def {F : Type*} (m : ContinuousForecastModel F) :
    m.IsFlowConsistent ↔
      ∀ t₀ ∈ m.domDelta, ∀ t₁ ∈ m.domDelta, ∀ t₂ ∈ m.domDelta, ∀ (u₀ : F → ℝ), ∀ x ∈ m.domOmega,
        m.eval t₁ t₂ (m.eval t₀ t₁ u₀) x = m.eval t₀ t₂ u₀ x := Iff.rfl

@[simp, grind =] theorem isFlowConsistent_iff {F : Type*} (m : ContinuousForecastModel F) :
    m.IsFlowConsistent ↔
      ∀ t₀ ∈ m.domDelta, ∀ t₁ ∈ m.domDelta, ∀ t₂ ∈ m.domDelta, ∀ (u₀ : F → ℝ), ∀ x ∈ m.domOmega,
        m.eval t₁ t₂ (m.eval t₀ t₁ u₀) x = m.eval t₀ t₂ u₀ x := Iff.rfl

end ContinuousForecastModel

/-- Continuous nonlinear observation operator mapping state fields on `Δ × Ω` to observations on
`Δ' × Ω'`. -/
@[ext] structure ContinuousObsOperator (F F' : Type*) where
  /-- State temporal domain `Δ`. -/
  domDelta : Set ℝ
  /-- State spatial domain `Ω`. -/
  domOmega : Set F
  /-- Observation temporal domain `Δ'`. -/
  obsDelta : Set ℝ
  /-- Observation spatial domain `Ω'`. -/
  obsOmega : Set F'
  /-- Observation mapping `H : (ℝ × F → ℝ) → (ℝ × F' → ℝ)`. -/
  map : (ℝ × F → ℝ) → (ℝ × F' → ℝ)

/-- Predicate asserting that `x` is a global minimizer of `f : α → ℝ`. -/
def IsGlobalMinimizer {α : Type*} (f : α → ℝ) (x : α) : Prop := ∀ y, f x ≤ f y
theorem isGlobalMinimizer_def {α : Type*} (f : α → ℝ) (x : α) :
    IsGlobalMinimizer f x ↔ ∀ y, f x ≤ f y := Iff.rfl
@[simp, grind =] theorem isGlobalMinimizer_iff {α : Type*} (f : α → ℝ) (x : α) :
    IsGlobalMinimizer f x ↔ ∀ y, f x ≤ f y := Iff.rfl

/-- Equivalence between `IsGlobalMinimizer f x` and `IsLeast (Set.range f) (f x)`. -/
theorem isGlobalMinimizer_iff_isLeast {α : Type*} (f : α → ℝ) (x : α) :
    IsGlobalMinimizer f x ↔ IsLeast (Set.range f) (f x) := by
  refine ⟨fun h ↦ ⟨⟨x, rfl⟩, ?_⟩, fun h y ↦ h.2 ⟨y, rfl⟩⟩; rintro _ ⟨y, rfl⟩; exact h y

/-- Sequential product `A 0 * (A 1 * ... * A (m - 1))` of a sequence of square matrices. -/
def seqMatProd : ∀ {m K : ℕ}, (Fin m → Matrix (Fin K) (Fin K) ℝ) → Matrix (Fin K) (Fin K) ℝ
  | 0, _K, _ => 1 | _ + 1, _, A => A 0 * seqMatProd (fun i ↦ A i.succ)
@[simp, grind =]
theorem seqMatProd_zero {K : ℕ} (A : Fin 0 → Matrix (Fin K) (Fin K) ℝ) : seqMatProd A = 1 := rfl
@[simp, grind =] theorem seqMatProd_succ {m K : ℕ} (A : Fin (m + 1) → Matrix (Fin K) (Fin K) ℝ) :
    seqMatProd A = A 0 * seqMatProd (fun i ↦ A i.succ) := rfl
theorem seqMatProd_def : ∀ {m K : ℕ} (A : Fin m → Matrix (Fin K) (Fin K) ℝ),
    seqMatProd A = (List.ofFn A).prod
  | 0, _K, A => by simp
  | m + 1, K, A => by rw [seqMatProd_succ, List.ofFn_succ, List.prod_cons, seqMatProd_def]
/-- Sequential product of a singleton matrix sequence equals its sole entry. -/
@[grind =] theorem seqMatProd_one {K : ℕ} (A : Fin 1 → Matrix (Fin K) (Fin K) ℝ) :
    seqMatProd A = A 0 := by rw [seqMatProd_succ, seqMatProd_zero, Matrix.mul_one]

/-- Right-splitting recurrence for `seqMatProd` at `Fin.last m`. -/
theorem seqMatProd_snoc : ∀ {m K : ℕ} (A : Fin (m + 1) → Matrix (Fin K) (Fin K) ℝ),
    seqMatProd A = seqMatProd (fun i : Fin m ↦ A i.castSucc) * A (Fin.last m)
  | 0, _K, A => by simp
  | m + 1, K, A => by
    rw [seqMatProd_succ, seqMatProd_snoc (fun i : Fin (m + 1) ↦ A i.succ), ← Matrix.mul_assoc]
    simp only [Fin.succ_castSucc, Fin.succ_last]; congr 1

/-- Adjoint/transpose reversal `(M^{0,M-1})ᵀ = (M^{M-2,M-1})ᵀ * ... * (M^{0,1})ᵀ`. -/
theorem seqMatProd_transpose : ∀ {m K : ℕ} (A : Fin m → Matrix (Fin K) (Fin K) ℝ),
    (seqMatProd A)ᵀ = seqMatProd (fun i ↦ (A i.rev)ᵀ)
  | 0, _K, _ => by simp
  | m + 1, K, A => by
    rw [seqMatProd_succ, Matrix.transpose_mul, seqMatProd_transpose,
      seqMatProd_snoc (fun i : Fin (m + 1) ↦ (A i.rev)ᵀ)]; simp [Fin.rev_castSucc]

/-- Adjointness of sequential TLM products (`\label{Eq_propAdj}`, `\label{adjProd}`):
`⟪y, (seqMatProd A).toEuclideanLin x⟫ = ⟪(seqMatProd (fun i ↦ (A i.rev)ᵀ)).toEuclideanLin y, x⟫`. -/
theorem inner_seqMatProd_eq {m K : ℕ} (A : Fin m → Matrix (Fin K) (Fin K) ℝ)
    (x y : EuclideanSpace ℝ (Fin K)) :
    ⟪y, (seqMatProd A).toEuclideanLin x⟫_ℝ =
      ⟪(seqMatProd (fun i ↦ (A i.rev)ᵀ)).toEuclideanLin y, x⟫_ℝ := by
  rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, seqMatProd_transpose]

end ProblemDefs

/-! ### Continuous Space-Time Domain Decomposition -/

section ContinuousDecomp

/-- Continuous space-time domain decomposition of `domDelta ×ˢ domOmega` into `Q × P`
subdomains `timeSub j ×ˢ spaceSub i`. -/
@[ext] structure ContinuousDomainDecomp (F : Type*) where
  /-- Number of temporal subdomains `Q`. -/
  Q : ℕ
  /-- Number of spatial subdomains `P`. -/
  P : ℕ
  /-- Global temporal domain `Δ`. -/
  domDelta : Set ℝ
  /-- Global spatial domain `Ω`. -/
  domOmega : Set F
  /-- Temporal subdomains `Δ_j` for `j : Fin Q`. -/
  timeSub : Fin Q → Set ℝ
  /-- Spatial subdomains `Ω_i` for `i : Fin P`. -/
  spaceSub : Fin P → Set F

namespace ContinuousDomainDecomp

variable {F : Type*} (dd : ContinuousDomainDecomp F)

/-- Space-time subdomain `Δ_j × Ω_i`. -/
def subdomain (j : Fin dd.Q) (i : Fin dd.P) : Set (ℝ × F) := dd.timeSub j ×ˢ dd.spaceSub i
theorem subdomain_def (j : Fin dd.Q) (i : Fin dd.P) :
    dd.subdomain j i = dd.timeSub j ×ˢ dd.spaceSub i := rfl
@[simp, grind =] theorem mem_subdomain_iff (j : Fin dd.Q) (i : Fin dd.P) (z : ℝ × F) :
    z ∈ dd.subdomain j i ↔ z.1 ∈ dd.timeSub j ∧ z.2 ∈ dd.spaceSub i := Iff.rfl

/-- Covering condition `(⋃ j, Δ_j) = Δ` and `(⋃ i, Ω_i) = Ω`. -/
def IsCovering : Prop := (⋃ j, dd.timeSub j) = dd.domDelta ∧ (⋃ i, dd.spaceSub i) = dd.domOmega
theorem isCovering_def : dd.IsCovering ↔
    (⋃ j, dd.timeSub j) = dd.domDelta ∧ (⋃ i, dd.spaceSub i) = dd.domOmega := Iff.rfl
@[simp, grind =] theorem isCovering_iff : dd.IsCovering ↔
    (⋃ j, dd.timeSub j) = dd.domDelta ∧ (⋃ i, dd.spaceSub i) = dd.domOmega := Iff.rfl
/-- Under `IsCovering`, the union of all `Δ_j × Ω_i` equals `Δ × Ω`. -/
theorem iUnion_subdomain_eq_prod_of_isCovering (hcov : dd.IsCovering) :
    (⋃ j, ⋃ i, dd.subdomain j i) = dd.domDelta ×ˢ dd.domOmega := by
  ext ⟨t, x⟩; simp only [Set.mem_iUnion, mem_subdomain_iff, Set.mem_prod]
  rw [← hcov.1, ← hcov.2]; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨j, i, ht, hx⟩ ↦ ⟨⟨j, ht⟩, ⟨i, hx⟩⟩, fun ⟨⟨j, ht⟩, ⟨i, hx⟩⟩ ↦ ⟨j, i, ht, hx⟩⟩
section Lipschitz
variable (E : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Bounded Lipschitz domain decomposition condition on spatial subdomains `Ω_i`. -/
def IsLipschitzDecomp : Prop := 0 < dd.Q ∧ 0 < dd.P ∧ dd.IsCovering ∧
    ∀ i, Bornology.IsBounded (dd.spaceSub i) ∧ (dd.spaceSub i).IsLipschitzDomain E
theorem isLipschitzDecomp_def : dd.IsLipschitzDecomp E ↔ 0 < dd.Q ∧ 0 < dd.P ∧ dd.IsCovering ∧
    ∀ i, Bornology.IsBounded (dd.spaceSub i) ∧ (dd.spaceSub i).IsLipschitzDomain E := Iff.rfl
@[simp, grind =]
theorem isLipschitzDecomp_iff : dd.IsLipschitzDecomp E ↔ 0 < dd.Q ∧ 0 < dd.P ∧ dd.IsCovering ∧
    ∀ i, Bornology.IsBounded (dd.spaceSub i) ∧ (dd.spaceSub i).IsLipschitzDomain E := Iff.rfl
end Lipschitz
/-- Adjacent-subdomain overlap condition relative to adjacency predicates `adjT` and `adjS`. -/
def HasAdjacentOverlap (adjT : Fin dd.Q → Fin dd.Q → Prop)
    (adjS : Fin dd.P → Fin dd.P → Prop) : Prop :=
  (∀ j h, adjT j h → (dd.timeSub j ∩ dd.timeSub h).Nonempty) ∧
    (∀ i k, adjS i k → (dd.spaceSub i ∩ dd.spaceSub k).Nonempty)
theorem hasAdjacentOverlap_def (adjT : Fin dd.Q → Fin dd.Q → Prop)
    (adjS : Fin dd.P → Fin dd.P → Prop) : dd.HasAdjacentOverlap adjT adjS ↔
    (∀ j h, adjT j h → (dd.timeSub j ∩ dd.timeSub h).Nonempty) ∧
      (∀ i k, adjS i k → (dd.spaceSub i ∩ dd.spaceSub k).Nonempty) := Iff.rfl
@[simp, grind =]
theorem hasAdjacentOverlap_iff (adjT : Fin dd.Q → Fin dd.Q → Prop)
    (adjS : Fin dd.P → Fin dd.P → Prop) : dd.HasAdjacentOverlap adjT adjS ↔
    (∀ j h, adjT j h → (dd.timeSub j ∩ dd.timeSub h).Nonempty) ∧
      (∀ i k, adjS i k → (dd.spaceSub i ∩ dd.spaceSub k).Nonempty) := Iff.rfl

/-- Exact number of subdomains `Δ_j × Ω_i` containing `z : ℝ × F`. -/
noncomputable def contMultiplicity (z : ℝ × F) : ℕ :=
  Nat.card {p : Fin dd.Q × Fin dd.P // z ∈ dd.subdomain p.1 p.2}
theorem contMultiplicity_def (z : ℝ × F) :
    dd.contMultiplicity z = Nat.card {p : Fin dd.Q × Fin dd.P // z ∈ dd.subdomain p.1 p.2} := rfl
@[simp, grind =] theorem contMultiplicity_pos_iff (z : ℝ × F) :
    0 < dd.contMultiplicity z ↔ ∃ j i, z ∈ dd.subdomain j i := by
  rw [contMultiplicity_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨⟨j, i⟩, h⟩, _⟩ ↦ ⟨j, i, h⟩, fun ⟨j, i, h⟩ ↦ ⟨⟨⟨j, i⟩, h⟩, inferInstance⟩⟩

/-- Upper bound `contMultiplicity dd z ≤ dd.Q * dd.P`. -/
theorem contMultiplicity_le (z : ℝ × F) : dd.contMultiplicity z ≤ dd.Q * dd.P := by
  classical
  rw [contMultiplicity_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Partition-of-unity weight `(contMultiplicity dd z)⁻¹` (guarded to `0` if outside cover). -/
noncomputable def contWeight (z : ℝ × F) : ℝ :=
  if 0 < dd.contMultiplicity z then ((dd.contMultiplicity z : ℝ))⁻¹ else 0
theorem contWeight_def (z : ℝ × F) : dd.contWeight z =
    if 0 < dd.contMultiplicity z then ((dd.contMultiplicity z : ℝ))⁻¹ else 0 := rfl
@[simp, grind =] theorem contWeight_apply (z : ℝ × F) : dd.contWeight z =
    if 0 < dd.contMultiplicity z then ((dd.contMultiplicity z : ℝ))⁻¹ else 0 := rfl
/-- Nonnegativity of `ContinuousDomainDecomp.contWeight`. -/
theorem contWeight_nonneg (z : ℝ × F) : 0 ≤ dd.contWeight z := by
  rw [contWeight_def]; split_ifs <;> positivity
/-- Partition-of-unity normalization `contMultiplicity * contWeight = 1` when positive. -/
theorem contMultiplicity_mul_contWeight_of_pos {z : ℝ × F} (hz : 0 < dd.contMultiplicity z) :
    (dd.contMultiplicity z : ℝ) * dd.contWeight z = 1 := by
  rw [contWeight_def, ite_eq_left hz]; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hz.ne')

/-- Repaired continuous restriction operator `RO_{ji}[f]` weighted by exact multiplicity. -/
noncomputable def contRO (j : Fin dd.Q) (i : Fin dd.P) (f : ℝ × F → ℝ) (z : ℝ × F) : ℝ :=
  (dd.subdomain j i).indicator (fun w ↦ dd.contWeight w * f w) z
theorem contRO_def (j : Fin dd.Q) (i : Fin dd.P) (f : ℝ × F → ℝ) (z : ℝ × F) :
    dd.contRO j i f z = (dd.subdomain j i).indicator (fun w ↦ dd.contWeight w * f w) z := rfl
@[simp, grind =] theorem contRO_apply_mem (j : Fin dd.Q) (i : Fin dd.P) (f : ℝ × F → ℝ)
    {z : ℝ × F} (hz : z ∈ dd.subdomain j i) : dd.contRO j i f z = dd.contWeight z * f z := by
  rw [contRO_def, Set.indicator_of_mem hz]
@[simp, grind =] theorem contRO_apply_notMem (j : Fin dd.Q) (i : Fin dd.P) (f : ℝ × F → ℝ)
    {z : ℝ × F} (hz : z ∉ dd.subdomain j i) : dd.contRO j i f z = 0 := by
  rw [contRO_def, Set.indicator_of_notMem hz]

/-- Continuous zero-extension operator `EO_{ji}[g]` extending by `0` outside `Δ_j × Ω_i`. -/
noncomputable def contEO (j : Fin dd.Q) (i : Fin dd.P) (g : ℝ × F → ℝ) (z : ℝ × F) : ℝ :=
  (dd.subdomain j i).indicator g z
theorem contEO_def (j : Fin dd.Q) (i : Fin dd.P) (g : ℝ × F → ℝ) (z : ℝ × F) :
    dd.contEO j i g z = (dd.subdomain j i).indicator g z := rfl
@[simp, grind =] theorem contEO_apply_mem (j : Fin dd.Q) (i : Fin dd.P) (g : ℝ × F → ℝ)
    {z : ℝ × F} (hz : z ∈ dd.subdomain j i) : dd.contEO j i g z = g z := by
  rw [contEO_def, Set.indicator_of_mem hz]
@[simp, grind =] theorem contEO_apply_notMem (j : Fin dd.Q) (i : Fin dd.P) (g : ℝ × F → ℝ)
    {z : ℝ × F} (hz : z ∉ dd.subdomain j i) : dd.contEO j i g z = 0 := by
  rw [contEO_def, Set.indicator_of_notMem hz]

/-- Unweighted subdomain restriction `f` on `Δ_j × Ω_i` and `0` elsewhere. -/
noncomputable def contRawRO (j : Fin dd.Q) (i : Fin dd.P) (f : ℝ × F → ℝ) (z : ℝ × F) : ℝ :=
  (dd.subdomain j i).indicator f z
theorem contRawRO_def (j : Fin dd.Q) (i : Fin dd.P) (f : ℝ × F → ℝ) (z : ℝ × F) :
    dd.contRawRO j i f z = (dd.subdomain j i).indicator f z := rfl
@[simp, grind =] theorem contRawRO_apply_mem (j : Fin dd.Q) (i : Fin dd.P) (f : ℝ × F → ℝ)
    {z : ℝ × F} (hz : z ∈ dd.subdomain j i) : dd.contRawRO j i f z = f z := by
  rw [contRawRO_def, Set.indicator_of_mem hz]
@[simp, grind =] theorem contRawRO_apply_notMem (j : Fin dd.Q) (i : Fin dd.P) (f : ℝ × F → ℝ)
    {z : ℝ × F} (hz : z ∉ dd.subdomain j i) : dd.contRawRO j i f z = 0 := by
  rw [contRawRO_def, Set.indicator_of_notMem hz]

/-- Disjoint pairwise-overlap `{1, 1/2, 1/4}` reading of `\label{defrestrfun}`. -/
noncomputable def contPrintedRO (j : Fin dd.Q) (i : Fin dd.P) (f : ℝ × F → ℝ) (z : ℝ × F) : ℝ :=
  (dd.subdomain j i).indicator (fun w ↦
    (1 - ({t | ∃ j' ≠ j, t ∈ dd.timeSub j'}).indicator (fun _ ↦ (1 / 2 : ℝ)) w.1) *
    (1 - ({x | ∃ i' ≠ i, x ∈ dd.spaceSub i'}).indicator (fun _ ↦ (1 / 2 : ℝ)) w.2) * f w) z
theorem contPrintedRO_def (j : Fin dd.Q) (i : Fin dd.P) (f : ℝ × F → ℝ) (z : ℝ × F) :
    dd.contPrintedRO j i f z = (dd.subdomain j i).indicator (fun w ↦
      (1 - ({t | ∃ j' ≠ j, t ∈ dd.timeSub j'}).indicator (fun _ ↦ (1 / 2 : ℝ)) w.1) *
      (1 - ({x | ∃ i' ≠ i, x ∈ dd.spaceSub i'}).indicator (fun _ ↦ (1 / 2 : ℝ)) w.2) * f w) z :=
  rfl
@[simp, grind =] theorem contPrintedRO_apply_notMem (j : Fin dd.Q) (i : Fin dd.P) (f : ℝ × F → ℝ)
    {z : ℝ × F} (hz : z ∉ dd.subdomain j i) : dd.contPrintedRO j i f z = 0 := by
  rw [contPrintedRO_def, Set.indicator_of_notMem hz]
/-- Evaluation of `contPrintedRO` on a point overlapping in both time and space. -/
theorem contPrintedRO_apply_mem_both (j : Fin dd.Q) (i : Fin dd.P) (f : ℝ × F → ℝ) {z : ℝ × F}
    (hz : z ∈ dd.subdomain j i) (ht : ∃ j' ≠ j, z.1 ∈ dd.timeSub j')
    (hx : ∃ i' ≠ i, z.2 ∈ dd.spaceSub i') : dd.contPrintedRO j i f z = (1 / 4 : ℝ) * f z := by
  rw [contPrintedRO_def, Set.indicator_of_mem hz,
    Set.indicator_of_mem (show z.1 ∈ {t | ∃ j' ≠ j, t ∈ dd.timeSub j'} from ht),
    Set.indicator_of_mem (show z.2 ∈ {x | ∃ i' ≠ i, x ∈ dd.spaceSub i'} from hx)]; ring
/-- Evaluation of `contPrintedRO` on a point overlapping only in time. -/
theorem contPrintedRO_apply_mem_timeOnly (j : Fin dd.Q) (i : Fin dd.P) (f : ℝ × F → ℝ)
    {z : ℝ × F} (hz : z ∈ dd.subdomain j i) (ht : ∃ j' ≠ j, z.1 ∈ dd.timeSub j')
    (hx : ¬∃ i' ≠ i, z.2 ∈ dd.spaceSub i') : dd.contPrintedRO j i f z = (1 / 2 : ℝ) * f z := by
  rw [contPrintedRO_def, Set.indicator_of_mem hz,
    Set.indicator_of_mem (show z.1 ∈ {t | ∃ j' ≠ j, t ∈ dd.timeSub j'} from ht),
    Set.indicator_of_notMem (show z.2 ∉ {x | ∃ i' ≠ i, x ∈ dd.spaceSub i'} from hx)]; ring
/-- Evaluation of `contPrintedRO` on a point overlapping only in space. -/
theorem contPrintedRO_apply_mem_spaceOnly (j : Fin dd.Q) (i : Fin dd.P) (f : ℝ × F → ℝ)
    {z : ℝ × F} (hz : z ∈ dd.subdomain j i) (ht : ¬∃ j' ≠ j, z.1 ∈ dd.timeSub j')
    (hx : ∃ i' ≠ i, z.2 ∈ dd.spaceSub i') : dd.contPrintedRO j i f z = (1 / 2 : ℝ) * f z := by
  rw [contPrintedRO_def, Set.indicator_of_mem hz,
    Set.indicator_of_notMem (show z.1 ∉ {t | ∃ j' ≠ j, t ∈ dd.timeSub j'} from ht),
    Set.indicator_of_mem (show z.2 ∈ {x | ∃ i' ≠ i, x ∈ dd.spaceSub i'} from hx)]; ring
/-- Evaluation of `contPrintedRO` on a point with no overlaps. -/
theorem contPrintedRO_apply_mem_unique (j : Fin dd.Q) (i : Fin dd.P) (f : ℝ × F → ℝ)
    {z : ℝ × F} (hz : z ∈ dd.subdomain j i) (ht : ¬∃ j' ≠ j, z.1 ∈ dd.timeSub j')
    (hx : ¬∃ i' ≠ i, z.2 ∈ dd.spaceSub i') : dd.contPrintedRO j i f z = f z := by
  rw [contPrintedRO_def, Set.indicator_of_mem hz,
    Set.indicator_of_notMem (show z.1 ∉ {t | ∃ j' ≠ j, t ∈ dd.timeSub j'} from ht),
    Set.indicator_of_notMem (show z.2 ∉ {x | ∃ i' ≠ i, x ∈ dd.spaceSub i'} from hx)]; ring

/-- Partition-of-unity reconstruction `∑ j i, EO_{ji}[RO_{ji}[f]](z) = f(z)` at covered points. -/
theorem sum_contEO_contRO_eq (f : ℝ × F → ℝ) {z : ℝ × F} (hz : ∃ j i, z ∈ dd.subdomain j i) :
    ∑ j : Fin dd.Q, ∑ i : Fin dd.P, dd.contEO j i (dd.contRO j i f) z = f z := by
  classical
  have hterm : ∀ j i, dd.contEO j i (dd.contRO j i f) z =
      (if z ∈ dd.subdomain j i then (1 : ℝ) else 0) * (dd.contWeight z * f z) := by
    intro j i; by_cases h : z ∈ dd.subdomain j i
    · rw [ite_eq_left h, one_mul, dd.contEO_apply_mem j i _ h, dd.contRO_apply_mem j i f h]
    · rw [ite_eq_right h, zero_mul, dd.contEO_apply_notMem j i _ h]
  simp_rw [hterm, ← Finset.sum_mul, ← Fintype.sum_prod_type']
  have hmult : (∑ p : Fin dd.Q × Fin dd.P, if z ∈ dd.subdomain p.1 p.2 then (1 : ℝ) else 0) =
      (dd.contMultiplicity z : ℝ) := by
    rw [contMultiplicity_def, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast; rfl
  rw [hmult, ← mul_assoc, dd.contMultiplicity_mul_contWeight_of_pos
    ((dd.contMultiplicity_pos_iff z).mpr hz), one_mul]

/-- Partition-of-unity reconstruction over a covering decomposition for every `z ∈ Δ × Ω`. -/
theorem sum_contEO_contRO_eq_of_isCovering (hcov : dd.IsCovering) (f : ℝ × F → ℝ)
    {z : ℝ × F} (hz : z ∈ dd.domDelta ×ˢ dd.domOmega) :
    ∑ j : Fin dd.Q, ∑ i : Fin dd.P, dd.contEO j i (dd.contRO j i f) z = f z := by
  rw [← dd.iUnion_subdomain_eq_prod_of_isCovering hcov] at hz
  simp only [Set.mem_iUnion] at hz; exact dd.sum_contEO_contRO_eq f hz

/-- Restriction of a continuous forecast model to subdomain `Δ_j × Ω_i`, initialized at `(t_j, u_j)`
and extended by zero outside `Δ_j × Ω_i`. -/
noncomputable def restrictForecastModel (m : ContinuousForecastModel F) (j : Fin dd.Q)
    (i : Fin dd.P) (t_j : ℝ) (u_j : F → ℝ) (z : ℝ × F) : ℝ :=
  (dd.subdomain j i).indicator (fun w ↦ m.eval t_j w.1 u_j w.2) z
theorem restrictForecastModel_def (m : ContinuousForecastModel F) (j : Fin dd.Q) (i : Fin dd.P)
    (t_j : ℝ) (u_j : F → ℝ) (z : ℝ × F) :
    dd.restrictForecastModel m j i t_j u_j z =
      (dd.subdomain j i).indicator (fun w ↦ m.eval t_j w.1 u_j w.2) z := rfl
@[simp, grind =] theorem restrictForecastModel_apply_mem (m : ContinuousForecastModel F)
    (j : Fin dd.Q) (i : Fin dd.P) (t_j : ℝ) (u_j : F → ℝ) {z : ℝ × F}
    (hz : z ∈ dd.subdomain j i) :
    dd.restrictForecastModel m j i t_j u_j z = m.eval t_j z.1 u_j z.2 := by
  rw [restrictForecastModel_def, Set.indicator_of_mem hz]
@[simp, grind =] theorem restrictForecastModel_apply_notMem (m : ContinuousForecastModel F)
    (j : Fin dd.Q) (i : Fin dd.P) (t_j : ℝ) (u_j : F → ℝ) {z : ℝ × F}
    (hz : z ∉ dd.subdomain j i) :
    dd.restrictForecastModel m j i t_j u_j z = 0 := by
  rw [restrictForecastModel_def, Set.indicator_of_notMem hz]

/-- Initial-value identity for `restrictForecastModel` at `(t_j, x) ∈ dd.subdomain j i`. -/
theorem restrictForecastModel_initial (m : ContinuousForecastModel F) (j : Fin dd.Q)
    (i : Fin dd.P) {t_j : ℝ} (ht_j : t_j ∈ m.domDelta) (u_j : F → ℝ) {x : F}
    (hx : x ∈ m.domOmega) (hz : (t_j, x) ∈ dd.subdomain j i) :
    dd.restrictForecastModel m j i t_j u_j (t_j, x) = u_j x := by
  rw [dd.restrictForecastModel_apply_mem m j i t_j u_j hz, m.eval_initial t_j ht_j u_j x hx]

/-- Semigroup consistency of `restrictForecastModel`: under `IsFlowConsistent`, evolving from
`t₀` to `t_j` and then applying `restrictForecastModel` from `t_j` to `t` equals `m.eval t₀ t u₀ x`
on `dd.subdomain j i`. -/
theorem restrictForecastModel_semigroup_eq {m : ContinuousForecastModel F}
    (hflow : m.IsFlowConsistent) (j : Fin dd.Q) (i : Fin dd.P) {t₀ t_j t : ℝ}
    (ht₀ : t₀ ∈ m.domDelta) (ht_j : t_j ∈ m.domDelta) (ht : t ∈ m.domDelta)
    (u₀ : F → ℝ) {x : F} (hx : x ∈ m.domOmega) (hz : (t, x) ∈ dd.subdomain j i) :
    dd.restrictForecastModel m j i t_j (m.eval t₀ t_j u₀) (t, x) = m.eval t₀ t u₀ x := by
  rw [dd.restrictForecastModel_apply_mem m j i t_j _ hz,
    hflow t₀ ht₀ t_j ht_j t ht u₀ x hx]

end ContinuousDomainDecomp

end ContinuousDecomp

/-! ### Discrete Space-Time Decomposition, Covariance Restriction & Scalability -/

section DiscreteDecomp

section VecRestrictExtend

variable {K : ℕ} (s : Finset (Fin K))

/-- Restricts a vector `u : EuclideanSpace ℝ (Fin K)` onto `s : Finset (Fin K)` in order. -/
def vecRestrict (u : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin s.card) :=
  WithLp.toLp 2 fun idx ↦ u (s.orderEmbOfFin rfl idx)
theorem vecRestrict_def (u : EuclideanSpace ℝ (Fin K)) :
    vecRestrict s u = WithLp.toLp 2 fun idx ↦ u (s.orderEmbOfFin rfl idx) := rfl
@[simp, grind =] theorem vecRestrict_apply (u : EuclideanSpace ℝ (Fin K)) (idx : Fin s.card) :
    vecRestrict s u idx = u (s.orderEmbOfFin rfl idx) := rfl
@[simp, grind =] theorem vecRestrict_zero :
    vecRestrict s (0 : EuclideanSpace ℝ (Fin K)) = 0 := by ext idx; simp

/-- Extends a local vector `v : EuclideanSpace ℝ (Fin s.card)` by `0` outside `s`. -/
def vecExtend (v : EuclideanSpace ℝ (Fin s.card)) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k ↦ if hk : k ∈ s then v (((s.orderIsoOfFin rfl).symm ⟨k, hk⟩)) else 0
theorem vecExtend_def (v : EuclideanSpace ℝ (Fin s.card)) : vecExtend s v = WithLp.toLp 2 fun k ↦
    if hk : k ∈ s then v (((s.orderIsoOfFin rfl).symm ⟨k, hk⟩)) else 0 := rfl
@[simp, grind =] theorem vecExtend_apply_mem (v : EuclideanSpace ℝ (Fin s.card)) {k : Fin K}
    (hk : k ∈ s) : vecExtend s v k = v (((s.orderIsoOfFin rfl).symm ⟨k, hk⟩)) := by
  rw [vecExtend_def]; exact dite_eq_left hk
/-- Zero-extension at an ordered-embedding index returns the corresponding local entry. -/
@[grind =] theorem vecExtend_apply_mem_emb (v : EuclideanSpace ℝ (Fin s.card))
    (idx : Fin s.card) : vecExtend s v (s.orderEmbOfFin rfl idx) = v idx := by
  rw [vecExtend_apply_mem s v (s.orderEmbOfFin_mem rfl idx)]
  have hsub : (⟨s.orderEmbOfFin rfl idx, s.orderEmbOfFin_mem rfl idx⟩ : {x // x ∈ s}) =
      s.orderIsoOfFin rfl idx := Subtype.ext (Finset.coe_orderIsoOfFin_apply s rfl idx).symm
  rw [hsub, OrderIso.symm_apply_apply]
@[simp, grind =] theorem vecExtend_apply_notMem (v : EuclideanSpace ℝ (Fin s.card)) {k : Fin K}
    (hk : k ∉ s) : vecExtend s v k = 0 := by rw [vecExtend_def]; exact dite_eq_right hk
@[simp, grind =] theorem vecRestrict_vecExtend (v : EuclideanSpace ℝ (Fin s.card)) :
    vecRestrict s (vecExtend s v) = v := by
  ext idx; rw [vecRestrict_apply, vecExtend_apply_mem_emb]
@[simp, grind =] theorem vecRestrict_add (u w : EuclideanSpace ℝ (Fin K)) :
    vecRestrict s (u + w) = vecRestrict s u + vecRestrict s w := rfl
@[simp, grind =] theorem vecRestrict_sub (u w : EuclideanSpace ℝ (Fin K)) :
    vecRestrict s (u - w) = vecRestrict s u - vecRestrict s w := rfl
@[simp, grind =] theorem vecRestrict_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin K)) :
    vecRestrict s (c • u) = c • vecRestrict s u := rfl
@[simp, grind =] theorem vecExtend_zero : vecExtend s (0 : EuclideanSpace ℝ (Fin s.card)) = 0 := by
  ext k; by_cases hk : k ∈ s <;> simp [hk]
@[simp, grind =] theorem vecExtend_add (v₁ v₂ : EuclideanSpace ℝ (Fin s.card)) :
    vecExtend s (v₁ + v₂) = vecExtend s v₁ + vecExtend s v₂ := by
  ext k; by_cases hk : k ∈ s <;> simp [hk]
@[simp, grind =] theorem vecExtend_sub (v₁ v₂ : EuclideanSpace ℝ (Fin s.card)) :
    vecExtend s (v₁ - v₂) = vecExtend s v₁ - vecExtend s v₂ := by
  ext k; by_cases hk : k ∈ s <;> simp [hk]
@[simp, grind =] theorem vecExtend_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin s.card)) :
    vecExtend s (c • v) = c • vecExtend s v := by ext k; by_cases hk : k ∈ s <;> simp [hk]

/-- Adjointness of restriction and zero-extension: `⟪u, vecExtend s v⟫ = ⟪vecRestrict s u, v⟫`. -/
theorem inner_vecExtend_eq_inner_vecRestrict (u : EuclideanSpace ℝ (Fin K))
    (v : EuclideanSpace ℝ (Fin s.card)) : ⟪u, vecExtend s v⟫_ℝ = ⟪vecRestrict s u, v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hsub : (∑ k : Fin K, ⟪u k, vecExtend s v k⟫_ℝ) = ∑ k ∈ s, ⟪u k, vecExtend s v k⟫_ℝ := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ ?_).symm
    rw [vecExtend_apply_notMem s v hk, inner_zero_right]
  rw [hsub, ← Finset.sum_coe_sort s]
  refine (Fintype.sum_equiv (s.orderIsoOfFin rfl).toEquiv
    (fun idx ↦ ⟪vecRestrict s u idx, v idx⟫_ℝ) (fun k ↦ ⟪u k.1, vecExtend s v k.1⟫_ℝ)
    fun idx ↦ ?_).symm
  have hcoe : ((s.orderIsoOfFin rfl) idx : Fin K) = s.orderEmbOfFin rfl idx :=
    Finset.coe_orderIsoOfFin_apply s rfl idx
  change ⟪vecRestrict s u idx, v idx⟫_ℝ =
    ⟪u ((s.orderIsoOfFin rfl idx : Fin K)), vecExtend s v ((s.orderIsoOfFin rfl idx : Fin K))⟫_ℝ
  rw [hcoe, vecRestrict_apply, vecExtend_apply_mem_emb]

/-- `vecExtend s` is an isometric inner-product embedding on `EuclideanSpace ℝ (Fin s.card)`. -/
theorem inner_vecExtend_vecExtend (v₁ v₂ : EuclideanSpace ℝ (Fin s.card)) :
    ⟪vecExtend s v₁, vecExtend s v₂⟫_ℝ = ⟪v₁, v₂⟫_ℝ := by
  rw [inner_vecExtend_eq_inner_vecRestrict, vecRestrict_vecExtend]

end VecRestrictExtend

/-- Discrete space-time domain decomposition on `Fin M × Fin K` into `Q × P` index boxes. -/
@[ext] structure DiscreteSpaceTimeDecomp where
  /-- Number of temporal subdomains `Q`. -/
  Q : ℕ
  /-- Number of spatial subdomains `P`. -/
  P : ℕ
  /-- Total discrete time steps `M`. -/
  M : ℕ
  /-- Total discrete spatial nodes `K`. -/
  K : ℕ
  /-- Temporal index subsets `timeIdx j ⊆ Fin M` for `j : Fin Q`. -/
  timeIdx : Fin Q → Finset (Fin M)
  /-- Spatial index subsets `spaceIdx i ⊆ Fin K` for `i : Fin P`. -/
  spaceIdx : Fin P → Finset (Fin K)

namespace DiscreteSpaceTimeDecomp

variable (dd : DiscreteSpaceTimeDecomp)

/-- Covering condition for a discrete space-time decomposition. -/
def IsCovering : Prop :=
  (∀ k : Fin dd.M, ∃ j : Fin dd.Q, k ∈ dd.timeIdx j) ∧
    (∀ s : Fin dd.K, ∃ i : Fin dd.P, s ∈ dd.spaceIdx i)
theorem isCovering_def : dd.IsCovering ↔ (∀ k : Fin dd.M, ∃ j : Fin dd.Q, k ∈ dd.timeIdx j) ∧
    (∀ s : Fin dd.K, ∃ i : Fin dd.P, s ∈ dd.spaceIdx i) := Iff.rfl
@[simp, grind =] theorem isCovering_iff : dd.IsCovering ↔
    (∀ k : Fin dd.M, ∃ j : Fin dd.Q, k ∈ dd.timeIdx j) ∧
      (∀ s : Fin dd.K, ∃ i : Fin dd.P, s ∈ dd.spaceIdx i) := Iff.rfl

/-- Number of temporal subdomains containing time index `k`. -/
def discTimeMult (k : Fin dd.M) : ℕ := (Finset.univ.filter fun j ↦ k ∈ dd.timeIdx j).card
theorem discTimeMult_def (k : Fin dd.M) :
    dd.discTimeMult k = (Finset.univ.filter fun j ↦ k ∈ dd.timeIdx j).card := rfl
@[simp, grind =] theorem discTimeMult_apply (k : Fin dd.M) :
    dd.discTimeMult k = (Finset.univ.filter fun j ↦ k ∈ dd.timeIdx j).card := rfl
@[grind =] theorem discTimeMult_pos_iff (k : Fin dd.M) :
    0 < dd.discTimeMult k ↔ ∃ j : Fin dd.Q, k ∈ dd.timeIdx j := by
  rw [discTimeMult_def, Finset.card_pos]; simp [Finset.Nonempty]

/-- Number of spatial subdomains containing spatial index `s`. -/
def discSpaceMult (s : Fin dd.K) : ℕ := (Finset.univ.filter fun i ↦ s ∈ dd.spaceIdx i).card
theorem discSpaceMult_def (s : Fin dd.K) :
    dd.discSpaceMult s = (Finset.univ.filter fun i ↦ s ∈ dd.spaceIdx i).card := rfl
@[simp, grind =] theorem discSpaceMult_apply (s : Fin dd.K) :
    dd.discSpaceMult s = (Finset.univ.filter fun i ↦ s ∈ dd.spaceIdx i).card := rfl
@[grind =] theorem discSpaceMult_pos_iff (s : Fin dd.K) :
    0 < dd.discSpaceMult s ↔ ∃ i : Fin dd.P, s ∈ dd.spaceIdx i := by
  rw [discSpaceMult_def, Finset.card_pos]; simp [Finset.Nonempty]

/-- Joint space-time multiplicity `discTimeMult k * discSpaceMult s`. -/
def discMult (k : Fin dd.M) (s : Fin dd.K) : ℕ := dd.discTimeMult k * dd.discSpaceMult s
theorem discMult_def (k : Fin dd.M) (s : Fin dd.K) :
    dd.discMult k s = dd.discTimeMult k * dd.discSpaceMult s := rfl
@[simp, grind =] theorem discMult_apply (k : Fin dd.M) (s : Fin dd.K) :
    dd.discMult k s = dd.discTimeMult k * dd.discSpaceMult s := rfl
@[grind =] theorem discMult_pos_iff (k : Fin dd.M) (s : Fin dd.K) :
    0 < dd.discMult k s ↔
      (∃ j : Fin dd.Q, k ∈ dd.timeIdx j) ∧ (∃ i : Fin dd.P, s ∈ dd.spaceIdx i) := by
  rw [discMult_def, Nat.pos_iff_ne_zero, mul_ne_zero_iff, Nat.ne_zero_iff_zero_lt,
    Nat.ne_zero_iff_zero_lt, discTimeMult_pos_iff, discSpaceMult_pos_iff]

/-- Discrete temporal partition-of-unity weight `(discTimeMult k)⁻¹` (guarded at `0`). -/
noncomputable def discTimeWeight (k : Fin dd.M) : ℝ :=
  if 0 < dd.discTimeMult k then ((dd.discTimeMult k : ℝ))⁻¹ else 0
theorem discTimeWeight_def (k : Fin dd.M) : dd.discTimeWeight k =
    if 0 < dd.discTimeMult k then ((dd.discTimeMult k : ℝ))⁻¹ else 0 := rfl
@[simp, grind =] theorem discTimeWeight_apply (k : Fin dd.M) : dd.discTimeWeight k =
    if 0 < dd.discTimeMult k then ((dd.discTimeMult k : ℝ))⁻¹ else 0 := rfl
/-- Nonnegativity of `DiscreteSpaceTimeDecomp.discTimeWeight`. -/
theorem discTimeWeight_nonneg (k : Fin dd.M) : 0 ≤ dd.discTimeWeight k := by
  rw [discTimeWeight_def]; split_ifs <;> positivity
/-- Normalization `discTimeMult * discTimeWeight = 1` when `0 < discTimeMult`. -/
theorem discTimeMult_mul_discTimeWeight_of_pos {k : Fin dd.M} (hk : 0 < dd.discTimeMult k) :
    (dd.discTimeMult k : ℝ) * dd.discTimeWeight k = 1 := by
  rw [discTimeWeight_def, ite_eq_left hk]; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne')

/-- Discrete spatial partition-of-unity weight `(discSpaceMult s)⁻¹` (guarded at `0`). -/
noncomputable def discSpaceWeight (s : Fin dd.K) : ℝ :=
  if 0 < dd.discSpaceMult s then ((dd.discSpaceMult s : ℝ))⁻¹ else 0
theorem discSpaceWeight_def (s : Fin dd.K) : dd.discSpaceWeight s =
    if 0 < dd.discSpaceMult s then ((dd.discSpaceMult s : ℝ))⁻¹ else 0 := rfl
@[simp, grind =] theorem discSpaceWeight_apply (s : Fin dd.K) : dd.discSpaceWeight s =
    if 0 < dd.discSpaceMult s then ((dd.discSpaceMult s : ℝ))⁻¹ else 0 := rfl
/-- Nonnegativity of `DiscreteSpaceTimeDecomp.discSpaceWeight`. -/
theorem discSpaceWeight_nonneg (s : Fin dd.K) : 0 ≤ dd.discSpaceWeight s := by
  rw [discSpaceWeight_def]; split_ifs <;> positivity
/-- Normalization `discSpaceMult * discSpaceWeight = 1` when `0 < discSpaceMult`. -/
theorem discSpaceMult_mul_discSpaceWeight_of_pos {s : Fin dd.K} (hs : 0 < dd.discSpaceMult s) :
    (dd.discSpaceMult s : ℝ) * dd.discSpaceWeight s = 1 := by
  rw [discSpaceWeight_def, ite_eq_left hs]; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hs.ne')

/-- Restricts a spatial vector `u` onto subdomain `i` in increasing index order. -/
def discSpaceRestrict (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin dd.K)) :
    EuclideanSpace ℝ (Fin (dd.spaceIdx i).card) := vecRestrict (dd.spaceIdx i) u
theorem discSpaceRestrict_def (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin dd.K)) :
    dd.discSpaceRestrict i u = vecRestrict (dd.spaceIdx i) u := rfl
@[simp, grind =] theorem discSpaceRestrict_apply (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin dd.K))
    (idx : Fin (dd.spaceIdx i).card) :
    dd.discSpaceRestrict i u idx = u ((dd.spaceIdx i).orderEmbOfFin rfl idx) := rfl

/-- Zero-extends a local vector `v` from subdomain `i` to `EuclideanSpace ℝ (Fin dd.K)`. -/
def discSpaceExtend (i : Fin dd.P) (v : EuclideanSpace ℝ (Fin (dd.spaceIdx i).card)) :
    EuclideanSpace ℝ (Fin dd.K) := vecExtend (dd.spaceIdx i) v
theorem discSpaceExtend_def (i : Fin dd.P) (v : EuclideanSpace ℝ (Fin (dd.spaceIdx i).card)) :
    dd.discSpaceExtend i v = vecExtend (dd.spaceIdx i) v := rfl
@[simp, grind =] theorem discSpaceExtend_apply_mem (i : Fin dd.P)
    (v : EuclideanSpace ℝ (Fin (dd.spaceIdx i).card)) {k : Fin dd.K} (hk : k ∈ dd.spaceIdx i) :
    dd.discSpaceExtend i v k = v (((dd.spaceIdx i).orderIsoOfFin rfl).symm ⟨k, hk⟩) :=
  vecExtend_apply_mem (dd.spaceIdx i) v hk
@[simp, grind =] theorem discSpaceExtend_apply_notMem (i : Fin dd.P)
    (v : EuclideanSpace ℝ (Fin (dd.spaceIdx i).card)) {k : Fin dd.K} (hk : k ∉ dd.spaceIdx i) :
    dd.discSpaceExtend i v k = 0 := vecExtend_apply_notMem (dd.spaceIdx i) v hk
@[simp, grind =] theorem discSpaceRestrict_discSpaceExtend (i : Fin dd.P)
    (v : EuclideanSpace ℝ (Fin (dd.spaceIdx i).card)) :
    dd.discSpaceRestrict i (dd.discSpaceExtend i v) = v := vecRestrict_vecExtend (dd.spaceIdx i) v

/-- Weighted discrete spatial restriction `RO_i[u]` scaling each entry by `discSpaceWeight`. -/
noncomputable def discSpaceRO (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin dd.K)) :
    EuclideanSpace ℝ (Fin (dd.spaceIdx i).card) :=
  WithLp.toLp 2 fun idx ↦
    let k := (dd.spaceIdx i).orderEmbOfFin rfl idx; dd.discSpaceWeight k * u k
theorem discSpaceRO_def (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin dd.K)) :
    dd.discSpaceRO i u = WithLp.toLp 2 fun idx ↦
      let k := (dd.spaceIdx i).orderEmbOfFin rfl idx; dd.discSpaceWeight k * u k := rfl
@[simp, grind =] theorem discSpaceRO_apply (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin dd.K))
    (idx : Fin (dd.spaceIdx i).card) : dd.discSpaceRO i u idx =
    dd.discSpaceWeight ((dd.spaceIdx i).orderEmbOfFin rfl idx) *
      u ((dd.spaceIdx i).orderEmbOfFin rfl idx) := rfl

/-- Printed discrete restriction formula from `\label{ROdisc}`, using `1/2` on any overlap. -/
noncomputable def printedDiscSpaceRO (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin dd.K)) :
    EuclideanSpace ℝ (Fin (dd.spaceIdx i).card) :=
  WithLp.toLp 2 fun idx ↦ let k := (dd.spaceIdx i).orderEmbOfFin rfl idx
    (if ∃ i' ≠ i, k ∈ dd.spaceIdx i' then (1 / 2 : ℝ) else 1) * u k
theorem printedDiscSpaceRO_def (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin dd.K)) :
    dd.printedDiscSpaceRO i u = WithLp.toLp 2 fun idx ↦
      let k := (dd.spaceIdx i).orderEmbOfFin rfl idx
      (if ∃ i' ≠ i, k ∈ dd.spaceIdx i' then (1 / 2 : ℝ) else 1) * u k := rfl
@[simp, grind =] theorem printedDiscSpaceRO_apply (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin dd.K))
    (idx : Fin (dd.spaceIdx i).card) : dd.printedDiscSpaceRO i u idx =
    (if ∃ i' ≠ i, (dd.spaceIdx i).orderEmbOfFin rfl idx ∈ dd.spaceIdx i'
      then (1 / 2 : ℝ) else 1) * u ((dd.spaceIdx i).orderEmbOfFin rfl idx) := rfl

/-- Coordinatewise partition-of-unity reconstruction for `discSpaceExtend` and `discSpaceRO`. -/
theorem sum_discSpaceExtend_discSpaceRO_apply_eq (u : EuclideanSpace ℝ (Fin dd.K))
    {k : Fin dd.K} (hk : ∃ i, k ∈ dd.spaceIdx i) :
    (∑ i : Fin dd.P, dd.discSpaceExtend i (dd.discSpaceRO i u)) k = u k := by
  have hterm : ∀ i : Fin dd.P, (dd.discSpaceExtend i (dd.discSpaceRO i u)) k =
      (if k ∈ dd.spaceIdx i then (1 : ℝ) else 0) * (dd.discSpaceWeight k * u k) := by
    intro i; by_cases hi : k ∈ dd.spaceIdx i
    · rw [ite_eq_left hi, one_mul, dd.discSpaceExtend_apply_mem i _ hi, dd.discSpaceRO_apply]
      have hidx : (dd.spaceIdx i).orderEmbOfFin rfl
          (((dd.spaceIdx i).orderIsoOfFin rfl).symm ⟨k, hi⟩) = k := by
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      rw [hidx]
    · rw [ite_eq_right hi, zero_mul, dd.discSpaceExtend_apply_notMem i _ hi]
  change (∑ i : Fin dd.P, dd.discSpaceExtend i (dd.discSpaceRO i u)).ofLp k = u.ofLp k
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  change (∑ i : Fin dd.P, (dd.discSpaceExtend i (dd.discSpaceRO i u)) k) = u k
  simp_rw [hterm, ← Finset.sum_mul]
  have hmult : (∑ i : Fin dd.P, if k ∈ dd.spaceIdx i then (1 : ℝ) else 0) =
      (dd.discSpaceMult k : ℝ) := by rw [discSpaceMult_def, Finset.card_filter]; push_cast; rfl
  rw [hmult, ← mul_assoc, dd.discSpaceMult_mul_discSpaceWeight_of_pos
    ((dd.discSpaceMult_pos_iff k).mpr hk), one_mul]

/-- Vector partition-of-unity reconstruction `∑ i, EO_i(RO_i(u)) = u` under spatial cover. -/
theorem sum_discSpaceExtend_discSpaceRO_eq
    (hs : ∀ k : Fin dd.K, ∃ i : Fin dd.P, k ∈ dd.spaceIdx i) (u : EuclideanSpace ℝ (Fin dd.K)) :
    ∑ i : Fin dd.P, dd.discSpaceExtend i (dd.discSpaceRO i u) = u := by
  ext k; exact dd.sum_discSpaceExtend_discSpaceRO_apply_eq u (hs k)

/-- Vector partition-of-unity reconstruction `∑ i, EO_i(RO_i(u)) = u` under `IsCovering`. -/
theorem sum_discSpaceExtend_discSpaceRO_eq_of_isCovering (hcov : dd.IsCovering)
    (u : EuclideanSpace ℝ (Fin dd.K)) :
    ∑ i : Fin dd.P, dd.discSpaceExtend i (dd.discSpaceRO i u) = u :=
  dd.sum_discSpaceExtend_discSpaceRO_eq hcov.2 u

/-- Subdomain separability predicate on `C`: every nonzero entry lies in one `spaceIdx i`. -/
def IsSubdomainSeparableCov (C : Matrix (Fin dd.K) (Fin dd.K) ℝ) : Prop :=
  ∀ r s : Fin dd.K, C r s ≠ 0 → ∃ i : Fin dd.P, r ∈ dd.spaceIdx i ∧ s ∈ dd.spaceIdx i
theorem isSubdomainSeparableCov_def (C : Matrix (Fin dd.K) (Fin dd.K) ℝ) :
    dd.IsSubdomainSeparableCov C ↔ ∀ r s : Fin dd.K, C r s ≠ 0 →
      ∃ i : Fin dd.P, r ∈ dd.spaceIdx i ∧ s ∈ dd.spaceIdx i := Iff.rfl
@[simp, grind =] theorem isSubdomainSeparableCov_iff (C : Matrix (Fin dd.K) (Fin dd.K) ℝ) :
    dd.IsSubdomainSeparableCov C ↔ ∀ r s : Fin dd.K, C r s ≠ 0 →
      ∃ i : Fin dd.P, r ∈ dd.spaceIdx i ∧ s ∈ dd.spaceIdx i := Iff.rfl

/-- Every diagonal matrix is subdomain-separable under a covering decomposition. -/
theorem isSubdomainSeparableCov_diagonal (hcov : dd.IsCovering) (d : Fin dd.K → ℝ) :
    dd.IsSubdomainSeparableCov (Matrix.diagonal d) := by
  intro r s hrs; by_cases h : r = s
  · subst h; obtain ⟨i, hi⟩ := hcov.2 r; exact ⟨i, hi, hi⟩
  · exact absurd (Matrix.diagonal_apply_ne d h) hrs

end DiscreteSpaceTimeDecomp

/-- Principal submatrix restriction of `C` onto `s : Finset (Fin K)` in increasing order. -/
def restrictCovMat {K : ℕ} (s : Finset (Fin K)) (C : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin s.card) (Fin s.card) ℝ :=
  C.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)
theorem restrictCovMat_def {K : ℕ} (s : Finset (Fin K)) (C : Matrix (Fin K) (Fin K) ℝ) :
    restrictCovMat s C = C.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl) := rfl
@[simp, grind =] theorem restrictCovMat_apply {K : ℕ} (s : Finset (Fin K))
    (C : Matrix (Fin K) (Fin K) ℝ) (idx₁ idx₂ : Fin s.card) :
    restrictCovMat s C idx₁ idx₂ = C (s.orderEmbOfFin rfl idx₁) (s.orderEmbOfFin rfl idx₂) := rfl
/-- Principal submatrix restriction preserves positive definiteness. -/
theorem posDef_restrictCovMat {K : ℕ} (s : Finset (Fin K)) {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.PosDef) : (restrictCovMat s C).PosDef := hC.submatrix (s.orderEmbOfFin rfl).injective
/-- Principal submatrix restriction preserves positive semidefiniteness. -/
theorem posSemidef_restrictCovMat {K : ℕ} (s : Finset (Fin K)) {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.PosSemidef) : (restrictCovMat s C).PosSemidef := hC.submatrix (s.orderEmbOfFin rfl)

/-- Principal submatrix action matches restrict-then-extend:
`vecRestrict s (C.toEuclideanLin (vecExtend s v)) = (restrictCovMat s C).toEuclideanLin v`. -/
theorem vecRestrict_toEuclideanLin_vecExtend {K : ℕ} (s : Finset (Fin K))
    (C : Matrix (Fin K) (Fin K) ℝ) (v : EuclideanSpace ℝ (Fin s.card)) :
    vecRestrict s (C.toEuclideanLin (vecExtend s v)) = (restrictCovMat s C).toEuclideanLin v := by
  ext idx₁; rw [vecRestrict_apply]
  change (C *ᵥ (vecExtend s v).ofLp) (s.orderEmbOfFin rfl idx₁) =
    ((restrictCovMat s C) *ᵥ v.ofLp) idx₁
  simp only [Matrix.mulVec, dotProduct]
  have hsub : (∑ k : Fin K, C (s.orderEmbOfFin rfl idx₁) k * vecExtend s v k) =
      ∑ k ∈ s, C (s.orderEmbOfFin rfl idx₁) k * vecExtend s v k := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ ?_).symm
    rw [vecExtend_apply_notMem s v hk, mul_zero]
  rw [hsub, ← Finset.sum_coe_sort s]
  refine (Fintype.sum_equiv (s.orderIsoOfFin rfl).toEquiv
    (fun idx₂ ↦ restrictCovMat s C idx₁ idx₂ * v idx₂)
    (fun k ↦ C (s.orderEmbOfFin rfl idx₁) k.1 * vecExtend s v k.1) fun idx₂ ↦ ?_).symm
  have hcoe : ((s.orderIsoOfFin rfl) idx₂ : Fin K) = s.orderEmbOfFin rfl idx₂ :=
    Finset.coe_orderIsoOfFin_apply s rfl idx₂
  change restrictCovMat s C idx₁ idx₂ * v idx₂ =
    C (s.orderEmbOfFin rfl idx₁) ((s.orderIsoOfFin rfl idx₂ : Fin K)) *
      vecExtend s v ((s.orderIsoOfFin rfl idx₂ : Fin K))
  rw [hcoe, restrictCovMat_apply, vecExtend_apply_mem_emb]

/-- Quadratic-form compatibility of principal covariance restriction with `vecExtend`. -/
theorem inner_vecExtend_toEuclideanLin_vecExtend {K : ℕ} (s : Finset (Fin K))
    (C : Matrix (Fin K) (Fin K) ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin s.card)) :
    ⟪vecExtend s v₁, C.toEuclideanLin (vecExtend s v₂)⟫_ℝ =
      ⟪v₁, (restrictCovMat s C).toEuclideanLin v₂⟫_ℝ := by
  rw [real_inner_comm, inner_vecExtend_eq_inner_vecRestrict,
    vecRestrict_toEuclideanLin_vecExtend, real_inner_comm]

/-- Weighted norm of a principal submatrix restriction equals weighted norm of `vecExtend`. -/
theorem weightedNorm_restrictCovMat_eq {K : ℕ} (s : Finset (Fin K))
    (C : Matrix (Fin K) (Fin K) ℝ) (v : EuclideanSpace ℝ (Fin s.card)) :
    Matrix.weightedNorm (restrictCovMat s C) v = Matrix.weightedNorm C (vecExtend s v) := by
  rw [Matrix.weightedNorm_def, Matrix.weightedNorm_def, inner_vecExtend_toEuclideanLin_vecExtend]

/-- Submatrix restriction of a linear observation operator `Hk : Matrix (Fin nobs) (Fin K) ℝ`
to observation indices `o : Finset (Fin nobs)` and spatial state indices `s : Finset (Fin K)`. -/
def restrictObsMat {nobs K : ℕ} (o : Finset (Fin nobs)) (s : Finset (Fin K))
    (Hk : Matrix (Fin nobs) (Fin K) ℝ) : Matrix (Fin o.card) (Fin s.card) ℝ :=
  Hk.submatrix (o.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)
theorem restrictObsMat_def {nobs K : ℕ} (o : Finset (Fin nobs)) (s : Finset (Fin K))
    (Hk : Matrix (Fin nobs) (Fin K) ℝ) :
    restrictObsMat o s Hk = Hk.submatrix (o.orderEmbOfFin rfl) (s.orderEmbOfFin rfl) := rfl
@[simp, grind =] theorem restrictObsMat_apply {nobs K : ℕ} (o : Finset (Fin nobs))
    (s : Finset (Fin K)) (Hk : Matrix (Fin nobs) (Fin K) ℝ) (r : Fin o.card) (c : Fin s.card) :
    restrictObsMat o s Hk r c = Hk (o.orderEmbOfFin rfl r) (s.orderEmbOfFin rfl c) := rfl

/-- Action of `restrictObsMat o s Hk` matches zero-extending on `s`, applying `Hk`, and
restricting to `o`. -/
theorem restrictObsMat_toEuclideanLin {nobs K : ℕ} (o : Finset (Fin nobs)) (s : Finset (Fin K))
    (Hk : Matrix (Fin nobs) (Fin K) ℝ) (v : EuclideanSpace ℝ (Fin s.card)) :
    (restrictObsMat o s Hk).toEuclideanLin v =
      vecRestrict o (Hk.toEuclideanLin (vecExtend s v)) := by
  ext r; rw [vecRestrict_apply]
  change ((restrictObsMat o s Hk) *ᵥ v.ofLp) r =
    (Hk *ᵥ (vecExtend s v).ofLp) (o.orderEmbOfFin rfl r)
  simp only [Matrix.mulVec, dotProduct]
  have hsub : (∑ k : Fin K, Hk (o.orderEmbOfFin rfl r) k * vecExtend s v k) =
      ∑ k ∈ s, Hk (o.orderEmbOfFin rfl r) k * vecExtend s v k := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ ?_).symm
    rw [vecExtend_apply_notMem s v hk, mul_zero]
  rw [hsub, ← Finset.sum_coe_sort s]
  refine Fintype.sum_equiv (s.orderIsoOfFin rfl).toEquiv
    (fun c ↦ restrictObsMat o s Hk r c * v c)
    (fun k ↦ Hk (o.orderEmbOfFin rfl r) k.1 * vecExtend s v k.1) fun c ↦ ?_
  have hcoe : ((s.orderIsoOfFin rfl) c : Fin K) = s.orderEmbOfFin rfl c :=
    Finset.coe_orderIsoOfFin_apply s rfl c
  change restrictObsMat o s Hk r c * v c =
    Hk (o.orderEmbOfFin rfl r) ((s.orderIsoOfFin rfl c : Fin K)) *
      vecExtend s v ((s.orderIsoOfFin rfl c : Fin K))
  rw [hcoe, restrictObsMat_apply, vecExtend_apply_mem_emb]

/-- Restriction of a discrete forecast rollout onto temporal indices `tSub : Finset (Fin M)`
and spatial indices `s : Finset (Fin K)`. -/
def restrictDiscreteRollout {M K : ℕ} (tSub : Finset (Fin M)) (s : Finset (Fin K))
    (rollout : EuclideanSpace ℝ (Fin K) → Fin M → EuclideanSpace ℝ (Fin K))
    (u₀ : EuclideanSpace ℝ (Fin K)) (τ : Fin tSub.card) : EuclideanSpace ℝ (Fin s.card) :=
  vecRestrict s (rollout u₀ (tSub.orderEmbOfFin rfl τ))
theorem restrictDiscreteRollout_def {M K : ℕ} (tSub : Finset (Fin M)) (s : Finset (Fin K))
    (rollout : EuclideanSpace ℝ (Fin K) → Fin M → EuclideanSpace ℝ (Fin K))
    (u₀ : EuclideanSpace ℝ (Fin K)) (τ : Fin tSub.card) :
    restrictDiscreteRollout tSub s rollout u₀ τ =
      vecRestrict s (rollout u₀ (tSub.orderEmbOfFin rfl τ)) := rfl
@[simp, grind =] theorem restrictDiscreteRollout_apply {M K : ℕ} (tSub : Finset (Fin M))
    (s : Finset (Fin K))
    (rollout : EuclideanSpace ℝ (Fin K) → Fin M → EuclideanSpace ℝ (Fin K))
    (u₀ : EuclideanSpace ℝ (Fin K)) (τ : Fin tSub.card) (idx : Fin s.card) :
    restrictDiscreteRollout tSub s rollout u₀ τ idx =
      rollout u₀ (tSub.orderEmbOfFin rfl τ) (s.orderEmbOfFin rfl idx) := rfl

/-- Spatial restriction of a discrete step tangent linear model matrix
`Mk : Matrix (Fin K) (Fin K) ℝ` onto spatial subdomain indices `s : Finset (Fin K)`. -/
def restrictStepTLM {K : ℕ} (s : Finset (Fin K)) (Mk : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin s.card) (Fin s.card) ℝ :=
  Mk.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)
theorem restrictStepTLM_def {K : ℕ} (s : Finset (Fin K)) (Mk : Matrix (Fin K) (Fin K) ℝ) :
    restrictStepTLM s Mk = Mk.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl) := rfl
@[simp, grind =] theorem restrictStepTLM_apply {K : ℕ} (s : Finset (Fin K))
    (Mk : Matrix (Fin K) (Fin K) ℝ) (idx₁ idx₂ : Fin s.card) :
    restrictStepTLM s Mk idx₁ idx₂ = Mk (s.orderEmbOfFin rfl idx₁) (s.orderEmbOfFin rfl idx₂) := rfl

/-- Action of `restrictStepTLM s Mk` equals zero-extending on `s`, applying `Mk`, and
restricting back to `s`. -/
theorem restrictStepTLM_toEuclideanLin {K : ℕ} (s : Finset (Fin K))
    (Mk : Matrix (Fin K) (Fin K) ℝ) (v : EuclideanSpace ℝ (Fin s.card)) :
    (restrictStepTLM s Mk).toEuclideanLin v =
      vecRestrict s (Mk.toEuclideanLin (vecExtend s v)) :=
  restrictObsMat_toEuclideanLin s s Mk v

/-- Transposing a restricted step TLM commutes with spatial restriction. -/
@[simp, grind =] theorem restrictStepTLM_transpose {K : ℕ} (s : Finset (Fin K))
    (Mk : Matrix (Fin K) (Fin K) ℝ) :
    (restrictStepTLM s Mk)ᵀ = restrictStepTLM s Mkᵀ := rfl

/-- Uniform bidirectional grid decomposition parameters `(M, K, q, p, dtSteps, dsNodes)`. -/
@[ext] structure UniformDecompGrid where
  /-- Global number of time steps `M`. -/
  M : ℕ
  /-- Global number of spatial grid nodes `K`. -/
  K : ℕ
  /-- Number of temporal subdomains `q`. -/
  q : ℕ
  /-- Number of spatial subdomains `p`. -/
  p : ℕ
  /-- Local temporal block size `D_t`. -/
  dtSteps : ℕ
  /-- Local spatial block size `D_s`. -/
  dsNodes : ℕ

namespace UniformDecompGrid

variable (g : UniformDecompGrid)

/-- Total space-time problem size `N = M * K`. -/
def totalNodes : ℕ := g.M * g.K
theorem totalNodes_def : g.totalNodes = g.M * g.K := rfl
@[simp, grind =] theorem totalNodes_apply : g.totalNodes = g.M * g.K := rfl
/-- Local subdomain problem size `N_loc = D_t * D_s`. -/
def localNodes : ℕ := g.dtSteps * g.dsNodes
theorem localNodes_def : g.localNodes = g.dtSteps * g.dsNodes := rfl
@[simp, grind =] theorem localNodes_apply : g.localNodes = g.dtSteps * g.dsNodes := rfl
/-- Total number of subdomains `QP = q * p`. -/
def subdomainCount : ℕ := g.q * g.p
theorem subdomainCount_def : g.subdomainCount = g.q * g.p := rfl
@[simp, grind =] theorem subdomainCount_apply : g.subdomainCount = g.q * g.p := rfl
/-- Exact divisibility and positivity conditions for a uniform bidirectional decomposition. -/
def IsUniform : Prop := 0 < g.q ∧ 0 < g.p ∧ 0 < g.dtSteps ∧ 0 < g.dsNodes ∧
  g.M = g.q * g.dtSteps ∧ g.K = g.p * g.dsNodes
theorem isUniform_def : g.IsUniform ↔ 0 < g.q ∧ 0 < g.p ∧ 0 < g.dtSteps ∧ 0 < g.dsNodes ∧
    g.M = g.q * g.dtSteps ∧ g.K = g.p * g.dsNodes := Iff.rfl
@[simp, grind =] theorem isUniform_iff : g.IsUniform ↔ 0 < g.q ∧ 0 < g.p ∧ 0 < g.dtSteps ∧
    0 < g.dsNodes ∧ g.M = g.q * g.dtSteps ∧ g.K = g.p * g.dsNodes := Iff.rfl
/-- Total grid size equals `subdomainCount * localNodes` under `IsUniform`. -/
theorem totalNodes_eq_subdomainCount_mul_localNodes_of_isUniform (hg : g.IsUniform) :
    g.totalNodes = g.subdomainCount * g.localNodes := by
  rw [totalNodes_def, subdomainCount_def, localNodes_def, hg.2.2.2.2.1, hg.2.2.2.2.2]; ring
/-- Subdomain perimeter ("surface") `S = 2 * (D_t + D_s)`. -/
noncomputable def ddSurface : ℝ := 2 * ((g.dtSteps : ℝ) + (g.dsNodes : ℝ))
theorem ddSurface_def : g.ddSurface = 2 * ((g.dtSteps : ℝ) + (g.dsNodes : ℝ)) := rfl
@[simp, grind =]
theorem ddSurface_apply : g.ddSurface = 2 * ((g.dtSteps : ℝ) + (g.dsNodes : ℝ)) := rfl
/-- Subdomain area ("volume") `V = D_t * D_s`. -/
noncomputable def ddVolume : ℝ := (g.dtSteps : ℝ) * (g.dsNodes : ℝ)
theorem ddVolume_def : g.ddVolume = (g.dtSteps : ℝ) * (g.dsNodes : ℝ) := rfl
@[simp, grind =] theorem ddVolume_apply : g.ddVolume = (g.dtSteps : ℝ) * (g.dsNodes : ℝ) := rfl
/-- Guarded surface-to-volume ratio `S / V` (returning `0` if `dtSteps = 0` or `dsNodes = 0`). -/
noncomputable def ddSurfaceToVolume : ℝ :=
  if g.dtSteps = 0 ∨ g.dsNodes = 0 then 0 else g.ddSurface / g.ddVolume
theorem ddSurfaceToVolume_def : g.ddSurfaceToVolume =
    if g.dtSteps = 0 ∨ g.dsNodes = 0 then 0 else g.ddSurface / g.ddVolume := rfl
@[simp, grind =] theorem ddSurfaceToVolume_apply : g.ddSurfaceToVolume =
    if g.dtSteps = 0 ∨ g.dsNodes = 0 then 0 else g.ddSurface / g.ddVolume := rfl

/-- Surface-to-volume formula `2 * (1 / D_t + 1 / D_s)` when `0 < dtSteps` and `0 < dsNodes`. -/
theorem ddSurfaceToVolume_eq_two_mul_inv_add_inv (ht : 0 < g.dtSteps) (hs : 0 < g.dsNodes) :
    g.ddSurfaceToVolume = 2 * ((g.dtSteps : ℝ)⁻¹ + (g.dsNodes : ℝ)⁻¹) := by
  rw [ddSurfaceToVolume_def, ite_eq_right (by omega), ddSurface_def, ddVolume_def]
  have ⟨ht0, hs0⟩ : (g.dtSteps : ℝ) ≠ 0 ∧ (g.dsNodes : ℝ) ≠ 0 :=
    ⟨Nat.cast_ne_zero.mpr ht.ne', Nat.cast_ne_zero.mpr hs.ne'⟩; field_simp; ring
/-- Surface-to-volume ratio formula under `UniformDecompGrid.IsUniform`. -/
theorem ddSurfaceToVolume_eq_of_isUniform (hg : g.IsUniform) :
    g.ddSurfaceToVolume = 2 * ((g.dtSteps : ℝ)⁻¹ + (g.dsNodes : ℝ)⁻¹) :=
  g.ddSurfaceToVolume_eq_two_mul_inv_add_inv hg.2.2.1 hg.2.2.2.1

end UniformDecompGrid

/-- Guarded relative scale-up factor `Sc_{QP} = (1 / QP) * (T_G / T_loc)`. -/
noncomputable def scaleupFactor (QP : ℕ) (T_G T_loc : ℝ) : ℝ :=
  if QP = 0 ∨ T_loc = 0 then 0 else T_G / ((QP : ℝ) * T_loc)
theorem scaleupFactor_def (QP : ℕ) (T_G T_loc : ℝ) : scaleupFactor QP T_G T_loc =
    if QP = 0 ∨ T_loc = 0 then 0 else T_G / ((QP : ℝ) * T_loc) := rfl
@[simp, grind =] theorem scaleupFactor_apply (QP : ℕ) (T_G T_loc : ℝ) :
    scaleupFactor QP T_G T_loc =
      if QP = 0 ∨ T_loc = 0 then 0 else T_G / ((QP : ℝ) * T_loc) := rfl
/-- Exact quotient formula for `scaleupFactor` when `0 < QP` and `T_loc ≠ 0`. -/
theorem scaleupFactor_eq_of_ne_zero {QP : ℕ} (hQP : 0 < QP) (T_G : ℝ) {T_loc : ℝ}
    (hT : T_loc ≠ 0) : scaleupFactor QP T_G T_loc = T_G / ((QP : ℝ) * T_loc) :=
  ite_eq_right (not_or.mpr ⟨hQP.ne', hT⟩)

/-- Guarded measured software scale-up `Sc^{meas}_{1,QP} = T_flop / (QP * (T_flop + T_oh))`. -/
noncomputable def measuredScaleup (QP : ℕ) (T_flop T_oh : ℝ) : ℝ :=
  if QP = 0 ∨ T_flop + T_oh = 0 then 0 else T_flop / ((QP : ℝ) * (T_flop + T_oh))
theorem measuredScaleup_def (QP : ℕ) (T_flop T_oh : ℝ) : measuredScaleup QP T_flop T_oh =
    if QP = 0 ∨ T_flop + T_oh = 0 then 0 else T_flop / ((QP : ℝ) * (T_flop + T_oh)) := rfl
@[simp, grind =] theorem measuredScaleup_apply (QP : ℕ) (T_flop T_oh : ℝ) :
    measuredScaleup QP T_flop T_oh =
      if QP = 0 ∨ T_flop + T_oh = 0 then 0 else T_flop / ((QP : ℝ) * (T_flop + T_oh)) := rfl
/-- Exact quotient formula for `measuredScaleup` when `0 < QP` and `T_flop + T_oh ≠ 0`. -/
theorem measuredScaleup_eq_of_ne_zero {QP : ℕ} (hQP : 0 < QP) {T_flop T_oh : ℝ}
    (hden : T_flop + T_oh ≠ 0) :
    measuredScaleup QP T_flop T_oh = T_flop / ((QP : ℝ) * (T_flop + T_oh)) :=
  ite_eq_right (not_or.mpr ⟨hQP.ne', hden⟩)

/-- Guarded polynomial scale-up attenuation `P(QP * N_loc) / (QP ^ deg(P) * P(N_loc))`. -/
noncomputable def weakScaleupAlpha (P : Polynomial ℝ) (N_loc : ℝ) (QP : ℕ) : ℝ :=
  if QP = 0 ∨ P = 0 ∨ P.eval N_loc = 0 then 0
  else P.eval ((QP : ℝ) * N_loc) / ((QP : ℝ) ^ P.natDegree * P.eval N_loc)
theorem weakScaleupAlpha_def (P : Polynomial ℝ) (N_loc : ℝ) (QP : ℕ) :
    weakScaleupAlpha P N_loc QP = if QP = 0 ∨ P = 0 ∨ P.eval N_loc = 0 then 0
      else P.eval ((QP : ℝ) * N_loc) / ((QP : ℝ) ^ P.natDegree * P.eval N_loc) := rfl
@[simp, grind =] theorem weakScaleupAlpha_apply (P : Polynomial ℝ) (N_loc : ℝ) (QP : ℕ) :
    weakScaleupAlpha P N_loc QP = if QP = 0 ∨ P = 0 ∨ P.eval N_loc = 0 then 0
      else P.eval ((QP : ℝ) * N_loc) / ((QP : ℝ) ^ P.natDegree * P.eval N_loc) := rfl

/-- For a pure leading monomial `c * X ^ d` (`c ≠ 0`), `weakScaleupAlpha` equals `1`. -/
theorem weakScaleupAlpha_monomial {d : ℕ} {c : ℝ} (hc : c ≠ 0) {N_loc : ℝ} (hN : N_loc ≠ 0)
    {QP : ℕ} (hQP : 0 < QP) : weakScaleupAlpha (Polynomial.monomial d c) N_loc QP = 1 := by
  have hP0 : Polynomial.monomial d c ≠ 0 := (Polynomial.monomial_eq_zero_iff c d).not.mpr hc
  have hEval : (Polynomial.monomial d c).eval N_loc ≠ 0 := by
    rw [Polynomial.eval_monomial]; exact mul_ne_zero hc (pow_ne_zero d hN)
  rw [weakScaleupAlpha_def, ite_eq_right (not_or.mpr ⟨hQP.ne', not_or.mpr ⟨hP0, hEval⟩⟩),
    Polynomial.natDegree_monomial_eq d hc, Polynomial.eval_monomial, Polynomial.eval_monomial,
    mul_pow]
  have hQP0 : (QP : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hQP.ne'); field_simp
/-- Guarded overhead attenuation `s_loc / (1 + s_loc * sv)` where `sv = T_oh / T_flop`. -/
noncomputable def overheadAlpha (s_loc sv : ℝ) : ℝ :=
  if 1 + s_loc * sv = 0 then 0 else s_loc / (1 + s_loc * sv)
theorem overheadAlpha_def (s_loc sv : ℝ) : overheadAlpha s_loc sv =
    if 1 + s_loc * sv = 0 then 0 else s_loc / (1 + s_loc * sv) := rfl
@[simp, grind =] theorem overheadAlpha_apply (s_loc sv : ℝ) : overheadAlpha s_loc sv =
    if 1 + s_loc * sv = 0 then 0 else s_loc / (1 + s_loc * sv) := rfl
/-- When `s_loc = 1` and `0 < sv`, `overheadAlpha 1 sv < 1`. -/
theorem overheadAlpha_lt_one_of_one {sv : ℝ} (hsv : 0 < sv) : overheadAlpha 1 sv < 1 := by
  have hpos : 0 < 1 + 1 * sv := by linarith
  rw [overheadAlpha_def, ite_eq_right hpos.ne', div_lt_one hpos]; linarith
/-- When `1 < s_loc` and `0 ≤ sv < 1 - 1 / s_loc`, `1 < overheadAlpha s_loc sv`. -/
theorem one_lt_overheadAlpha {s_loc sv : ℝ} (hs : 1 < s_loc) (hsv0 : 0 ≤ sv)
    (hsv1 : sv < 1 - 1 / s_loc) : 1 < overheadAlpha s_loc sv := by
  have ⟨hs0, hden⟩ : 0 < s_loc ∧ 0 < 1 + s_loc * sv := ⟨by linarith, by nlinarith⟩
  have hlt : 1 + s_loc * sv < s_loc := by
    have hmul := mul_lt_mul_of_pos_left hsv1 hs0
    have hinv : s_loc * (1 - 1 / s_loc) = s_loc - 1 := by field_simp
    linarith
  rw [overheadAlpha_def, ite_eq_right hden.ne', one_lt_div hden]; exact hlt
/-- When `0 < s_loc` and `0 < sv`, `overheadAlpha s_loc sv < s_loc`. -/
theorem overheadAlpha_lt_of_one_lt {s_loc sv : ℝ} (hs : 0 < s_loc) (hsv : 0 < sv) :
    overheadAlpha s_loc sv < s_loc := by
  have hden : 0 < 1 + s_loc * sv := by nlinarith
  have hmul : 0 < s_loc * (s_loc * sv) := mul_pos hs (mul_pos hs hsv)
  rw [overheadAlpha_def, ite_eq_right hden.ne', div_lt_iff₀ hden]; linarith

end DiscreteDecomp

/-! ### Local 4D-Var Functionals & Overlap Penalties -/

section LocalFunctionals

/-- Squared weighted norm `‖x|_s - y|_s‖_{(C⁻¹)_s}²` on spatial subset `s`. -/
noncomputable def weightedLocalNormSq {K : ℕ} (s : Finset (Fin K)) (C : Matrix (Fin K) (Fin K) ℝ)
    (x y : EuclideanSpace ℝ (Fin K)) : ℝ :=
  Matrix.weightedNorm (restrictCovMat s C⁻¹) (vecRestrict s (x - y)) ^ 2
theorem weightedLocalNormSq_def {K : ℕ} (s : Finset (Fin K)) (C : Matrix (Fin K) (Fin K) ℝ)
    (x y : EuclideanSpace ℝ (Fin K)) : weightedLocalNormSq s C x y =
    Matrix.weightedNorm (restrictCovMat s C⁻¹) (vecRestrict s (x - y)) ^ 2 := rfl
@[simp, grind =] theorem weightedLocalNormSq_apply {K : ℕ} (s : Finset (Fin K))
    (C : Matrix (Fin K) (Fin K) ℝ) (x y : EuclideanSpace ℝ (Fin K)) : weightedLocalNormSq s C x y =
    Matrix.weightedNorm (restrictCovMat s C⁻¹) (vecRestrict s (x - y)) ^ 2 := rfl
/-- Nonnegativity of `weightedLocalNormSq`. -/
theorem weightedLocalNormSq_nonneg {K : ℕ} (s : Finset (Fin K)) (C : Matrix (Fin K) (Fin K) ℝ)
    (x y : EuclideanSpace ℝ (Fin K)) : 0 ≤ weightedLocalNormSq s C x y := sq_nonneg _
/-- Self-distance under `weightedLocalNormSq` vanishes identically. -/
@[grind =] theorem weightedLocalNormSq_self {K : ℕ} (s : Finset (Fin K))
    (C : Matrix (Fin K) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin K)) :
    weightedLocalNormSq s C x x = 0 := by simp
/-- Inner-product quadratic form of `weightedLocalNormSq` when `C.PosDef`. -/
theorem weightedLocalNormSq_eq_inner {K : ℕ} (s : Finset (Fin K)) {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.PosDef) (x y : EuclideanSpace ℝ (Fin K)) : weightedLocalNormSq s C x y =
    ⟪vecRestrict s (x - y), (restrictCovMat s C⁻¹).toEuclideanLin (vecRestrict s (x - y))⟫_ℝ :=
  Matrix.weightedNorm_sq_of_posSemidef (posDef_restrictCovMat s hC.inv).posSemidef _

namespace DiscreteSpaceTimeDecomp

variable (dd : DiscreteSpaceTimeDecomp)

/-- Multiplicity-weighted temporal sum `∑ k ∈ dd.timeIdx j, dd.discTimeWeight k * f k`. -/
noncomputable def weightedTimeSum (j : Fin dd.Q) (f : Fin dd.M → ℝ) : ℝ :=
  ∑ k ∈ dd.timeIdx j, dd.discTimeWeight k * f k
theorem weightedTimeSum_def (j : Fin dd.Q) (f : Fin dd.M → ℝ) :
    dd.weightedTimeSum j f = ∑ k ∈ dd.timeIdx j, dd.discTimeWeight k * f k := rfl
@[simp, grind =] theorem weightedTimeSum_apply (j : Fin dd.Q) (f : Fin dd.M → ℝ) :
    dd.weightedTimeSum j f = ∑ k ∈ dd.timeIdx j, dd.discTimeWeight k * f k := rfl
/-- Nonnegativity of `DiscreteSpaceTimeDecomp.weightedTimeSum` when `0 ≤ f k` on `dd.timeIdx j`. -/
theorem weightedTimeSum_nonneg (j : Fin dd.Q) {f : Fin dd.M → ℝ}
    (hf : ∀ k ∈ dd.timeIdx j, 0 ≤ f k) : 0 ≤ dd.weightedTimeSum j f :=
  Finset.sum_nonneg fun k hk ↦ mul_nonneg (dd.discTimeWeight_nonneg k) (hf k hk)

/-- Partition-of-unity sum `∑ j, dd.weightedTimeSum j f = ∑ k, f k` when every `k` is covered. -/
theorem sum_weightedTimeSum_eq (ht : ∀ k : Fin dd.M, ∃ j : Fin dd.Q, k ∈ dd.timeIdx j)
    (f : Fin dd.M → ℝ) : ∑ j : Fin dd.Q, dd.weightedTimeSum j f = ∑ k : Fin dd.M, f k := by
  have hfilt : ∀ j : Fin dd.Q, (∑ k ∈ dd.timeIdx j, dd.discTimeWeight k * f k) =
      ∑ k : Fin dd.M, if k ∈ dd.timeIdx j then dd.discTimeWeight k * f k else 0 := by
    intro j; rw [← Finset.sum_filter]; congr 1; ext k; simp
  simp_rw [weightedTimeSum_def, hfilt]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : (∑ j : Fin dd.Q, if k ∈ dd.timeIdx j then dd.discTimeWeight k * f k else 0) =
      (∑ j : Fin dd.Q, if k ∈ dd.timeIdx j then (1 : ℝ) else 0) *
        (dd.discTimeWeight k * f k) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hmult : (∑ j : Fin dd.Q, if k ∈ dd.timeIdx j then (1 : ℝ) else 0) =
      (dd.discTimeMult k : ℝ) := by rw [discTimeMult_def, Finset.card_filter]; push_cast; rfl
  rw [hterm, hmult, ← mul_assoc, dd.discTimeMult_mul_discTimeWeight_of_pos
    ((dd.discTimeMult_pos_iff k).mpr (ht k)), one_mul]

end DiscreteSpaceTimeDecomp

/-- Casts spatial index set `dd.spaceIdx i ⊆ Fin dd.K` to `Finset (Fin K)` along `hK`. -/
def spaceIdxCast (dd : DiscreteSpaceTimeDecomp) {K : ℕ} (hK : dd.K = K) (i : Fin dd.P) :
    Finset (Fin K) := (dd.spaceIdx i).map (Fin.castOrderIso hK).toEquiv.toEmbedding
theorem spaceIdxCast_def (dd : DiscreteSpaceTimeDecomp) {K : ℕ} (hK : dd.K = K) (i : Fin dd.P) :
    spaceIdxCast dd hK i = (dd.spaceIdx i).map (Fin.castOrderIso hK).toEquiv.toEmbedding := rfl
@[simp, grind =] theorem mem_spaceIdxCast_iff (dd : DiscreteSpaceTimeDecomp) {K : ℕ}
    (hK : dd.K = K) (i : Fin dd.P) (k : Fin K) :
    k ∈ spaceIdxCast dd hK i ↔ Fin.cast hK.symm k ∈ dd.spaceIdx i := by
  rw [spaceIdxCast_def, Finset.mem_map]
  exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ hr, fun hk ↦ ⟨Fin.cast hK.symm k, hk, by ext; simp⟩⟩

/-- Casts `EuclideanSpace ℝ (Fin K₁)` to `EuclideanSpace ℝ (Fin K₂)` along `K₁ = K₂`. -/
def castSpaceVec {K₁ K₂ : ℕ} (hK : K₁ = K₂) (u : EuclideanSpace ℝ (Fin K₁)) :
    EuclideanSpace ℝ (Fin K₂) := WithLp.toLp 2 fun k ↦ u (Fin.cast hK.symm k)
theorem castSpaceVec_def {K₁ K₂ : ℕ} (hK : K₁ = K₂) (u : EuclideanSpace ℝ (Fin K₁)) :
    castSpaceVec hK u = WithLp.toLp 2 fun k ↦ u (Fin.cast hK.symm k) := rfl
@[simp, grind =] theorem castSpaceVec_apply {K₁ K₂ : ℕ} (hK : K₁ = K₂)
    (u : EuclideanSpace ℝ (Fin K₁)) (k : Fin K₂) :
    castSpaceVec hK u k = u (Fin.cast hK.symm k) := rfl
@[simp, grind =] theorem castSpaceVec_rfl {K : ℕ} (u : EuclideanSpace ℝ (Fin K)) :
    castSpaceVec rfl u = u := by ext k; simp

section OverlapPenalty

variable (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp) (hK : dd.K = prob.K)

/-- Overlap consistency penalty `O_{(jh)(ik)}` on overlapping space-time subdomains. -/
noncomputable def overlapPenalty (j : Fin dd.Q) (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin prob.K))
    (uNbr : Fin dd.Q → Fin dd.P → EuclideanSpace ℝ (Fin prob.K)) : ℝ :=
  ∑ j' : Fin dd.Q, ∑ i' : Fin dd.P,
    if (j', i') ≠ (j, i) ∧ (dd.timeIdx j ∩ dd.timeIdx j') ≠ ∅ ∧
        (dd.spaceIdx i ∩ dd.spaceIdx i') ≠ ∅ then
      weightedLocalNormSq (spaceIdxCast dd hK i ∩ spaceIdxCast dd hK i') prob.B u (uNbr j' i')
    else 0
theorem overlapPenalty_def (j : Fin dd.Q) (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin prob.K))
    (uNbr : Fin dd.Q → Fin dd.P → EuclideanSpace ℝ (Fin prob.K)) :
    overlapPenalty prob dd hK j i u uNbr = ∑ j' : Fin dd.Q, ∑ i' : Fin dd.P,
      if (j', i') ≠ (j, i) ∧ (dd.timeIdx j ∩ dd.timeIdx j') ≠ ∅ ∧
          (dd.spaceIdx i ∩ dd.spaceIdx i') ≠ ∅ then
        weightedLocalNormSq (spaceIdxCast dd hK i ∩ spaceIdxCast dd hK i') prob.B u (uNbr j' i')
      else 0 := rfl
@[simp, grind =] theorem overlapPenalty_apply (j : Fin dd.Q) (i : Fin dd.P)
    (u : EuclideanSpace ℝ (Fin prob.K))
    (uNbr : Fin dd.Q → Fin dd.P → EuclideanSpace ℝ (Fin prob.K)) :
    overlapPenalty prob dd hK j i u uNbr = ∑ j' : Fin dd.Q, ∑ i' : Fin dd.P,
      if (j', i') ≠ (j, i) ∧ (dd.timeIdx j ∩ dd.timeIdx j') ≠ ∅ ∧
          (dd.spaceIdx i ∩ dd.spaceIdx i') ≠ ∅ then
        weightedLocalNormSq (spaceIdxCast dd hK i ∩ spaceIdxCast dd hK i') prob.B u (uNbr j' i')
      else 0 := rfl
/-- Nonnegativity of `overlapPenalty`. -/
theorem overlapPenalty_nonneg (j : Fin dd.Q) (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin prob.K))
    (uNbr : Fin dd.Q → Fin dd.P → EuclideanSpace ℝ (Fin prob.K)) :
    0 ≤ overlapPenalty prob dd hK j i u uNbr := by
  rw [overlapPenalty_def]; refine Finset.sum_nonneg fun j' _ ↦ Finset.sum_nonneg fun i' _ ↦ ?_
  split_ifs <;> [exact weightedLocalNormSq_nonneg _ _ _ _; exact le_rfl]
/-- Overlap penalty vanishes when all neighbor states agree with `u`. -/
theorem overlapPenalty_self (j : Fin dd.Q) (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin prob.K)) :
    overlapPenalty prob dd hK j i u (fun _ _ ↦ u) = 0 := by rw [overlapPenalty_def]; simp

end OverlapPenalty

end LocalFunctionals

end Papers.arxiv_2205_06649

end
