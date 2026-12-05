module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusen Meng, Hongyinping Feng, "Boundary
   stabilization and observation of a multi-dimensional unstable heat equation",
   arXiv:2203.12847, https://arxiv.org/abs/2203.12847. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.HilbertScaleOp
public import Papers.arxiv_2203_12847.ControlAlgebra

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Abstract Boundary Control Framework, Boundary Gram Matrix, and Resolvent-Neumann Map

This module formalizes Section 1, Lemma 2.1, and Appendix Lemma 6.1 of Yusen Meng and Hongyinping
Feng, *"Boundary Stabilization and Observation of a Multi-dimensional Unstable Heat Equation"*
(`unstable_heat.tex`, `arXiv:2203.12847`):

1. **Gelfand-triple boundary control setting (`MixedLaplacianControlSystem`)**:
   Models the mixed Dirichlet–Neumann Laplacian $A$ on $H = L^2(\Omega)$ with
   orthonormal eigenpairs $\{(\phi_k, \lambda_k)\}_{k \ge 0}$ (–),
   fractional Hilbert scales $D(A) = \mathbb{H}^1 \hookrightarrow V = H^1_{\Gamma_0}(\Omega) =
   \mathbb{H}^{1/2} \hookrightarrow H \hookrightarrow V' = [H^1_{\Gamma_0}(\Omega)]'$, extension
   $\tilde{A} \in \mathcal{L}(V, V')$,
   Neumann map $\Upsilon \in \mathcal{L}(U, V)$, boundary input operator
   $B = -\tilde{A}\Upsilon \in \mathcal{L}(U, V')$, and trace
   $B^* \in \mathcal{L}(V, U)$.
2. **Boundary Gram matrix invertibility (Appendix Lemma 6.1, )**:
   Proves that linearly independent eigenfunctions $\psi_1, \dots, \psi_m$ of $A$ sharing an
   eigenvalue $\lambda$ have linearly independent traces on $U = L^2(\Gamma_1)$ and an invertible
   Gram matrix $(\langle B^* \psi_r, B^* \psi_s \rangle_U)$.
3. **Resolvent-boundary map $P_{\phi_i}\theta$ and Lemma 2.1**:
   Constructs $R_\theta = (\theta I - \tilde{A})^{-1} B \in \mathcal{L}(U, H)$ for
   $\theta \notin \sigma(A)$, verifies that $R_\theta g$ solves the elliptic
   boundary value problem , defines $P_{\phi_i}\theta = R_\theta(B^* \phi_i)$, and
   proves $\langle P_{\phi_i}\theta, \phi_j \rangle_H =
   \frac{1}{\theta - \lambda_j}\langle B^* \phi_i, B^* \phi_j \rangle_U$.
4. **Unstable-mode spectral separation (`UnstableModesAssumption`, )**:
   Formalizes Assumption 1.1: $\lambda_{N-1} + \mu \ge 0 > \lambda_N + \mu$.

## Main declarations

- `MixedLaplacianControlSystem`, `UnstableModesAssumption`.
- `MixedLaplacianControlSystem.eigenspace_boundaryTrace_linearIndependent`,
  `MixedLaplacianControlSystem.eigenspace_boundaryGram_det_ne_zero`
  (Appendix Lemma 6.1, ).
- `MixedLaplacianControlSystem.resolventBoundaryOp`, `MixedLaplacianControlSystem.P_phi`,
  `MixedLaplacianControlSystem.inner_P_phi_eigenfunction` (Lemma 2.1, ).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2203_12847

/-! ### 1. Gelfand-Triple Mixed-Laplacian Boundary Control System (Section 1) -/

/-- Abstract Hilbert-space and Gelfand-triple formulation of the mixed Dirichlet–Neumann Laplacian
boundary control system (–) on $H = L^2(\Omega)$ with boundary space
$U = L^2(\Gamma_1)$.

The orthonormal eigenbasis `φ : HilbertBasis ℕ ℝ H` with strictly negative
non-increasing eigenvalues `eigval : ℕ → ℝ` induces the fractional Hilbert scales
`V = H^1_{Γ₀}(Ω) = ℍ^{1/2}`, `H = ℍ^0`, `V' = StrongDual ℝ V`, and `D(A) = ℍ^1`. The Neumann map
`neumannMap : U →L[ℝ] V` and trace
`boundaryTrace : V →L[ℝ] U` are linked by Green's first identity
`⟪neumannMap g, z⟫_ℝ = ⟪g, boundaryTrace z⟫_ℝ`, and `unique_continuation_eigenspace` encodes
Cauchy-data unique continuation (, `\cite[Theorem 2.4]{Feng2015}`) for
eigenfunctions of `A`. -/
structure MixedLaplacianControlSystem (H U : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] where
  /-- Orthonormal eigenbasis `{φ_k}_{k ≥ 0}` of the mixed Laplacian `A` in `H = L^2(Ω)`. -/
  φ : HilbertBasis ℕ ℝ H
  /-- Eigenvalues `λ_k` of `A` repeated according to multiplicity (`0 > λ_0 ≥ λ_1 ≥ ⋯ → -∞`). -/
  eigval : ℕ → ℝ
  /-- Strict negativity `λ_k < 0` of all eigenvalues of `A`. -/
  eigval_neg : ∀ k : ℕ, eigval k < 0
  /-- Non-increasing ordering `λ_0 ≥ λ_1 ≥ ⋯` of the eigenvalues. -/
  eigval_antitone : Antitone eigval
  /-- Divergence `λ_k → -∞` as `k → ∞`. -/
  eigval_tendsto_atBot : Tendsto eigval atTop atBot
  /-- The Neumann map `Υ ∈ L(U, V)`. -/
  neumannMap :
    U →L[ℝ] φ.HilbertScale (fun k ↦ -eigval k) (fun k ↦ neg_pos.mpr (eigval_neg k)) (1 / 2)
  /-- The boundary trace operator `B^* ∈ L(V, U)`. -/
  boundaryTrace :
    φ.HilbertScale (fun k ↦ -eigval k) (fun k ↦ neg_pos.mpr (eigval_neg k)) (1 / 2) →L[ℝ] U
  /-- Green's first identity `⟪Υ g, z⟫_V = ⟪g, B^* z⟫_U` characterizing the Neumann map. -/
  green_identity : ∀ (g : U)
    (z : φ.HilbertScale (fun k ↦ -eigval k) (fun k ↦ neg_pos.mpr (eigval_neg k)) (1 / 2)),
    ⟪neumannMap g, z⟫_ℝ = ⟪g, boundaryTrace z⟫_ℝ
  /-- Unique continuation for eigenfunctions with vanishing Dirichlet and Neumann data on `Γ_1`
  (, `\cite[Theorem 2.4]{Feng2015}`). -/
  unique_continuation_eigenspace : ∀ (lam : ℝ) (u : H),
    (∀ k : ℕ, eigval k ≠ lam → φ.repr u k = 0) →
    (huV : φ.MemHilbertScale (fun k ↦ -eigval k) (1 / 2) u) →
    boundaryTrace ⟨u, huV⟩ = 0 → u = 0

namespace MixedLaplacianControlSystem

section GelfandTriple

variable {H U : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (sys : MixedLaplacianControlSystem H U)

/-- Positive spectral weights `σ_k = -λ_k > 0` associated to `-A`. -/
def posEigval (k : ℕ) : ℝ := -sys.eigval k

@[simp]
lemma posEigval_apply (k : ℕ) : sys.posEigval k = -sys.eigval k := rfl

lemma posEigval_pos (k : ℕ) : 0 < sys.posEigval k :=
  neg_pos.mpr (sys.eigval_neg k)

lemma posEigval_monotone : Monotone sys.posEigval :=
  fun _ _ hkl ↦ neg_le_neg (sys.eigval_antitone hkl)

lemma posEigval_ge_zero (k : ℕ) : sys.posEigval 0 ≤ sys.posEigval k :=
  sys.posEigval_monotone (Nat.zero_le k)

/-- The energy space $V = H^1_{\Gamma_0}(\Omega) = D((-A)^{1/2}) = \mathbb{H}^{1/2}$. -/
abbrev EnergySpace :=
  sys.φ.HilbertScale sys.posEigval sys.posEigval_pos (1 / 2)

/-- The dual energy space $V' = H^{-1}_{\Gamma_0}(\Omega) = [D((-A)^{1/2})]'$. -/
abbrev DualEnergySpace :=
  StrongDual ℝ sys.EnergySpace

/-- The operator domain $D(A) = \mathbb{H}^1$. -/
abbrev DomainSpace :=
  sys.φ.HilbertScale sys.posEigval sys.posEigval_pos 1

/-- Continuous embedding $D(A) \hookrightarrow V$. -/
def domToEnergy : sys.DomainSpace →L[ℝ] sys.EnergySpace :=
  HilbertBasis.HilbertScale.inclusionCLM sys.φ sys.posEigval sys.posEigval_pos
    (sys.posEigval_pos 0) sys.posEigval_ge_zero (by norm_num)

/-- Continuous embedding $V \hookrightarrow H$. -/
def energyToState : sys.EnergySpace →L[ℝ] H :=
  (HilbertBasis.HilbertScale.zeroEquiv sys.φ sys.posEigval sys.posEigval_pos
    ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (HilbertBasis.HilbertScale.inclusionCLM sys.φ sys.posEigval sys.posEigval_pos
      (sys.posEigval_pos 0) sys.posEigval_ge_zero (by norm_num))

/-- Continuous embedding $D(A) \hookrightarrow H$. -/
def domToState : sys.DomainSpace →L[ℝ] H :=
  (HilbertBasis.HilbertScale.zeroEquiv sys.φ sys.posEigval sys.posEigval_pos
    ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (HilbertBasis.HilbertScale.inclusionCLM sys.φ sys.posEigval sys.posEigval_pos
      (sys.posEigval_pos 0) sys.posEigval_ge_zero zero_le_one)

/-- Continuous Gelfand embedding $H \hookrightarrow V'$ given by
$w \mapsto (v \mapsto \langle w, v \rangle_H)$. -/
def stateToDual : H →L[ℝ] sys.DualEnergySpace :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (innerSL ℝ w).comp sys.energyToState
      map_add' := fun w₁ w₂ ↦ by ext v; simp
      map_smul' := fun r w ↦ by ext v; simp }
    ‖sys.energyToState‖
    fun w ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change |⟪w, sys.energyToState v⟫_ℝ| ≤ ‖sys.energyToState‖ * ‖w‖ * ‖v‖
      calc |⟪w, sys.energyToState v⟫_ℝ|
          ≤ ‖w‖ * ‖sys.energyToState v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖w‖ * (‖sys.energyToState‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (sys.energyToState.le_opNorm v) (norm_nonneg w)
        _ = ‖sys.energyToState‖ * ‖w‖ * ‖v‖ := by ring

@[simp]
lemma stateToDual_apply (w : H) (v : sys.EnergySpace) :
    sys.stateToDual w v = ⟪w, v.val⟫_ℝ := rfl

/-- The self-adjoint operator $A : D(A) \toL[\mathbb{R}] H$, acting on spectral
coordinates by $c_k \mapsto \lambda_k c_k = -\sigma_k c_k$. -/
def opA : sys.DomainSpace →L[ℝ] H :=
  -((HilbertBasis.HilbertScale.zeroEquiv sys.φ sys.posEigval sys.posEigval_pos
      ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((HilbertBasis.HilbertScale.powerEquiv sys.φ sys.posEigval sys.posEigval_pos
        (p := 0) (r := 1) (sys.posEigval_pos 0) sys.posEigval_ge_zero le_rfl (by norm_num)
        ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (HilbertBasis.HilbertScale.inclusionCLM sys.φ sys.posEigval sys.posEigval_pos
        (sys.posEigval_pos 0) sys.posEigval_ge_zero (by norm_num))))

@[simp]
lemma repr_opA_apply (u : sys.DomainSpace) (k : ℕ) :
    sys.φ.repr (sys.opA u) k = sys.eigval k * sys.φ.repr u.val k := by
  simp only [opA, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, HilbertBasis.HilbertScale.zeroEquiv_apply,
    HilbertBasis.HilbertScale.repr_powerEquiv_apply,
    HilbertBasis.HilbertScale.val_inclusionCLM_apply, map_neg, lp.coeFn_neg, Pi.neg_apply,
    Real.rpow_one, posEigval_apply]
  ring

/-- The extended operator $\tilde{A} \in \mathcal{L}(V, V')$, characterized
by $\langle \tilde{A} u, v \rangle_{V', V} = -\langle u, v \rangle_V$. -/
def tildeA : sys.EnergySpace →L[ℝ] sys.DualEnergySpace :=
  -innerSL ℝ

@[simp]
lemma tildeA_apply (u v : sys.EnergySpace) :
    sys.tildeA u v = -⟪u, v⟫_ℝ := rfl

/-- Compatibility of $\tilde{A} \in \mathcal{L}(V, V')$ with $A \in \mathcal{L}(D(A), H)$:
$\langle \tilde{A} u, v \rangle_{V', V} = \langle A u, v \rangle_H$
for all $u \in D(A)$ and $v \in V$. -/
theorem tildeA_domToEnergy (u : sys.DomainSpace) :
    sys.tildeA (sys.domToEnergy u) = sys.stateToDual (sys.opA u) := by
  ext v
  rw [tildeA_apply, HilbertBasis.HilbertScale.inner_def, stateToDual_apply,
    ← sys.φ.repr.inner_map_map (sys.opA u) v.val, lp.inner_eq_tsum, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  have hexp : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  simp only [RCLike.inner_apply, conj_trivial, hexp, Real.rpow_one, sys.repr_opA_apply,
    posEigval_apply]
  change -(-sys.eigval k * sys.φ.repr u.val k * sys.φ.repr v.val k) =
    sys.φ.repr v.val k * (sys.eigval k * sys.φ.repr u.val k)
  ring

/-- The boundary control operator $B = -\tilde{A}\Upsilon \in \mathcal{L}(U, V')$. -/
def boundaryInputB : U →L[ℝ] sys.DualEnergySpace :=
  -(sys.tildeA.comp sys.neumannMap)

@[simp]
lemma boundaryInputB_apply (g : U) :
    sys.boundaryInputB g = -sys.tildeA (sys.neumannMap g) := rfl

/-- Pairing identity $\langle B g, v \rangle_{V', V} = \langle g, B^* v \rangle_U$. -/
lemma inner_boundaryInputB (g : U) (v : sys.EnergySpace) :
    sys.boundaryInputB g v = ⟪g, sys.boundaryTrace v⟫_ℝ := by
  let z : sys.EnergySpace := ⟨(sys.neumannMap g).val, (sys.neumannMap g).mem⟩
  change -sys.tildeA z v = ⟪g, sys.boundaryTrace v⟫_ℝ
  rw [tildeA_apply, neg_neg]
  exact sys.green_identity g v

/-- The $j$-th eigenfunction $\phi_j$ regarded as an element of $D(A) = \mathbb{H}^1$. -/
def eigenDom (j : ℕ) : sys.DomainSpace :=
  ⟨sys.φ j, sys.φ.memHilbertScale_basis sys.posEigval 1 j⟩

/-- The $j$-th eigenfunction $\phi_j$ regarded as an element of $V = \mathbb{H}^{1/2}$. -/
def eigenEnergy (j : ℕ) : sys.EnergySpace :=
  ⟨sys.φ j, sys.φ.memHilbertScale_basis sys.posEigval (1 / 2) j⟩

@[simp]
lemma val_eigenEnergy (j : ℕ) : (sys.eigenEnergy j).val = sys.φ j := rfl

/-- Boundary trace $B^* \phi_j \in U$ of the $j$-th eigenfunction. -/
def boundaryTracePhi (j : ℕ) : U :=
  sys.boundaryTrace (sys.eigenEnergy j)

lemma boundaryTracePhi_def (j : ℕ) :
    sys.boundaryTracePhi j = sys.boundaryTrace (sys.eigenEnergy j) := rfl

@[simp]
lemma opA_eigenDom (j : ℕ) : sys.opA (sys.eigenDom j) = sys.eigval j • sys.φ j := by
  apply sys.φ.repr.injective
  ext k
  classical
  simp only [repr_opA_apply, eigenDom, sys.φ.repr_self, lp.single_apply, Pi.single_apply,
    map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs with hkj
  · subst hkj; ring
  · ring

/-- Spectral pairing identity $\langle \Upsilon g, \phi_j \rangle_V =
\sigma_j \langle \Upsilon g, \phi_j \rangle_H$. -/
lemma inner_neumannMap_eigenEnergy (g : U) (j : ℕ) :
    ⟪(sys.neumannMap g : sys.EnergySpace), sys.eigenEnergy j⟫_ℝ =
      sys.posEigval j * ⟪(sys.neumannMap g).val, sys.φ j⟫_ℝ := by
  classical
  let z : sys.EnergySpace := ⟨(sys.neumannMap g).val, (sys.neumannMap g).mem⟩
  change ⟪z, sys.eigenEnergy j⟫_ℝ = _
  rw [HilbertBasis.HilbertScale.inner_def]
  have hterm : (fun k : ℕ ↦ (sys.posEigval k) ^ (2 * (1 / 2 : ℝ)) *
      sys.φ.repr z.val k * sys.φ.repr (sys.eigenEnergy j).val k) =
      Pi.single j (sys.posEigval j * sys.φ.repr z.val j) := by
    ext k
    simp only [eigenEnergy, sys.φ.repr_self, lp.single_apply, Pi.single_apply]
    split_ifs with hkj
    · subst hkj
      have hexp : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
      rw [hexp, Real.rpow_one, mul_one, mul_comm]
    · simp
  rw [hterm, tsum_pi_single, sys.φ.repr_apply_apply, real_inner_comm]

/-- Spectral boundary identity $\langle g, B^* \phi_j \rangle_U =
\sigma_j \langle \Upsilon g, \phi_j \rangle_H$. -/
lemma inner_boundaryTracePhi (g : U) (j : ℕ) :
    ⟪g, sys.boundaryTracePhi j⟫_ℝ = sys.posEigval j * ⟪(sys.neumannMap g).val, sys.φ j⟫_ℝ := by
  rw [boundaryTracePhi, ← sys.green_identity g (sys.eigenEnergy j),
    sys.inner_neumannMap_eigenEnergy]

end GelfandTriple

/-! ### 2. Boundary Gram Matrix Invertibility (Appendix Lemma 6.1, ) -/

section AppendixLemma61

variable {H U : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (sys : MixedLaplacianControlSystem H U)

/-- **Appendix Lemma 6.1 (, linear independence on $\Gamma_1$)**:
If $\psi_1, \dots, \psi_m \in V$ are linearly independent in $H = L^2(\Omega)$ and each $\psi_r$
is a $\lambda$-eigenfunction of $A$ (supported on modes $k$ with $\lambda_k = \lambda$), then
their boundary traces $B^* \psi_1, \dots, B^* \psi_m$ are linearly independent in
$U = L^2(\Gamma_1)$. -/
theorem eigenspace_boundaryTrace_linearIndependent {ι : Type*} [Finite ι]
    (lam : ℝ) (ψ : ι → sys.EnergySpace)
    (heig : ∀ r : ι, ∀ k : ℕ, sys.eigval k ≠ lam → sys.φ.repr (ψ r).val k = 0)
    (hli : LinearIndependent ℝ fun r : ι ↦ (ψ r).val) :
    LinearIndependent ℝ fun r : ι ↦ sys.boundaryTrace (ψ r) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  let ψ' : ι →
      sys.φ.HilbertScale (fun k ↦ -sys.eigval k) (fun k ↦ neg_pos.mpr (sys.eigval_neg k)) (1 / 2) :=
    fun r ↦ ⟨(ψ r).val, (ψ r).mem⟩
  let β :
      sys.φ.HilbertScale (fun k ↦ -sys.eigval k) (fun k ↦ neg_pos.mpr (sys.eigval_neg k)) (1 / 2) :=
    ∑ r : ι, c r • ψ' r
  have hβ_trace : sys.boundaryTrace β = 0 := by
    dsimp [β]
    rw [map_sum]
    simp_rw [map_smul]
    exact hc
  have hβ_val : β.val = ∑ r : ι, c r • (ψ r).val := by
    simp only [β, ψ']
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hβ_eig : ∀ k : ℕ, sys.eigval k ≠ lam → sys.φ.repr β.val k = 0 := by
    intro k hkl
    rw [hβ_val, map_sum]
    simp only [lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [heig r k hkl, mul_zero]
  have hβ_zero : β.val = 0 :=
    sys.unique_continuation_eigenspace lam β.val hβ_eig β.mem hβ_trace
  exact hli c (hβ_val.symm.trans hβ_zero)

/-- **Appendix Lemma 6.1 (, Gram matrix invertibility)**:
For any linearly independent finite family $\psi_1, \dots, \psi_m \in V$ of $\lambda$-eigenfunctions
of $A$, the $L^2(\Gamma_1)$ Gram matrix $(\langle B^* \psi_r, B^* \psi_s \rangle_U)_{r,s}$ is
positive definite and has nonzero determinant. -/
theorem eigenspace_boundaryGram_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (ψ : ι → sys.EnergySpace)
    (heig : ∀ r : ι, ∀ k : ℕ, sys.eigval k ≠ lam → sys.φ.repr (ψ r).val k = 0)
    (hli : LinearIndependent ℝ fun r : ι ↦ (ψ r).val) :
    (gramMatrix fun r : ι ↦ sys.boundaryTrace (ψ r)).det ≠ 0 :=
  gramMatrix_det_ne_zero_of_linearIndependent
    (sys.eigenspace_boundaryTrace_linearIndependent lam ψ heig hli)

end AppendixLemma61

/-! ### 3. Resolvent-Boundary Operator $P_{\phi_i}\theta$ and Lemma 2.1 -/

section ResolventBoundaryMap

variable {H U : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (sys : MixedLaplacianControlSystem H U)

/-- Spectral multiplier bound for $\frac{\sigma_k^{1/2}}{|\theta - \lambda_k|}$ when
$\theta \neq \lambda_k$ for all $k$ and $\lambda_k \to -\infty$. -/
lemma exists_resolvent_weight_bound {θ : ℝ} (hθ : ∀ k : ℕ, θ ≠ sys.eigval k) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (sys.posEigval k) ^ (1 / 2 : ℝ) / |θ - sys.eigval k| ≤ C := by
  have ht : Tendsto (fun k : ℕ ↦ -sys.eigval k) atTop atTop :=
    tendsto_neg_atBot_atTop.comp sys.eigval_tendsto_atBot
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp ht (max 1 (2 * |θ|)))
  let M_tail : ℝ := 2 / (sys.posEigval 0) ^ (1 / 2 : ℝ)
  have hM_tail_pos : 0 < M_tail :=
    div_pos zero_lt_two (Real.rpow_pos_of_pos (sys.posEigval_pos 0) _)
  let finSet : Finset ℝ :=
    (Finset.range (K + 1)).image fun k ↦ (sys.posEigval k) ^ (1 / 2 : ℝ) / |θ - sys.eigval k|
  refine ⟨max M_tail (finSet.sup' ⟨(sys.posEigval 0) ^ (1 / 2 : ℝ) / |θ - sys.eigval 0|,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos K), rfl⟩⟩ id) + 1,
    by positivity, fun k ↦ ?_⟩
  by_cases hk : k < K + 1
  · have hmem : (sys.posEigval k) ^ (1 / 2 : ℝ) / |θ - sys.eigval k| ∈ finSet :=
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
    exact (Finset.le_sup' id hmem).trans
      ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  · push Not at hk
    have hk_ge := hK k (Nat.le_of_succ_le hk)
    have hσ_ge2θ : 2 * |θ| ≤ sys.posEigval k := (le_max_right _ _).trans hk_ge
    have hden_ge : sys.posEigval k / 2 ≤ |θ - sys.eigval k| := by
      have hsum : sys.posEigval k + θ = θ - sys.eigval k := by
        change -sys.eigval k + θ = θ - sys.eigval k
        ring
      have h1 : sys.posEigval k + θ ≤ |θ - sys.eigval k| := hsum ▸ le_abs_self _
      linarith [neg_abs_le θ]
    have hσ_pos : 0 < sys.posEigval k := sys.posEigval_pos k
    have hden_pos : 0 < |θ - sys.eigval k| := abs_pos.mpr (sub_ne_zero.mpr (hθ k))
    have hstep : (sys.posEigval k) ^ (1 / 2 : ℝ) / |θ - sys.eigval k| ≤ M_tail := by
      calc (sys.posEigval k) ^ (1 / 2 : ℝ) / |θ - sys.eigval k|
          ≤ (sys.posEigval k) ^ (1 / 2 : ℝ) / (sys.posEigval k / 2) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hσ_pos.le _) (by positivity) hden_ge
        _ = 2 / (sys.posEigval k) ^ (1 / 2 : ℝ) := by
            have hr_pos : 0 < (sys.posEigval k) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hσ_pos _
            have hsq : (sys.posEigval k) ^ (1 / 2 : ℝ) * (sys.posEigval k) ^ (1 / 2 : ℝ) =
                sys.posEigval k := by
              rw [← Real.rpow_add hσ_pos]
              norm_num
            rw [div_eq_div_iff (by positivity) hr_pos.ne']
            linear_combination hsq
        _ ≤ 2 / (sys.posEigval 0) ^ (1 / 2 : ℝ) := by
            refine div_le_div_of_nonneg_left zero_le_two
              (Real.rpow_pos_of_pos (sys.posEigval_pos 0) _) ?_
            exact Real.rpow_le_rpow (sys.posEigval_pos 0).le (sys.posEigval_ge_zero k) (by norm_num)
    exact hstep.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))

private lemma summable_neumannMap_sq (g : U) :
    Summable fun k : ℕ ↦ sys.posEigval k * (sys.φ.repr (sys.neumannMap g).val k) ^ 2 := by
  have hm := (sys.neumannMap g).mem
  rw [HilbertBasis.memHilbertScale_def] at hm
  refine hm.congr fun k ↦ ?_
  have hexp : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  rw [hexp, Real.rpow_one]
  rfl

/-- Square-summability of the resolvent-Neumann spectral coefficients
`k ↦ (θ - λ_k)⁻¹ * ⟪g, B^* φ_k⟫_U` for `θ ∉ σ(A)`. -/
lemma memℓp_resolventBoundary {θ : ℝ} (hθ : ∀ k : ℕ, θ ≠ sys.eigval k) (g : U) :
    Memℓp (fun k : ℕ ↦ (θ - sys.eigval k)⁻¹ * ⟪g, sys.boundaryTracePhi k⟫_ℝ) 2 := by
  obtain ⟨C, _, hC⟩ := sys.exists_resolvent_weight_bound hθ
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((sys.summable_neumannMap_sq g).mul_left (C ^ 2))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hinner : ⟪g, sys.boundaryTracePhi k⟫_ℝ =
      sys.posEigval k * sys.φ.repr (sys.neumannMap g).val k := by
    rw [sys.inner_boundaryTracePhi, real_inner_comm, ← sys.φ.repr_apply_apply]
  rw [hinner]
  have hσ_pos : 0 < sys.posEigval k := sys.posEigval_pos k
  have hexp : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  have hterm :
      ((θ - sys.eigval k)⁻¹ * (sys.posEigval k * sys.φ.repr (sys.neumannMap g).val k)) ^ 2 =
        ((sys.posEigval k) ^ (1 / 2 : ℝ) / |θ - sys.eigval k|) ^ 2 *
          (sys.posEigval k * (sys.φ.repr (sys.neumannMap g).val k) ^ 2) := by
    rw [mul_pow, inv_pow, ← sq_abs (θ - sys.eigval k), div_pow,
      ← Real.rpow_two ((sys.posEigval k) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hσ_pos.le,
      hexp, Real.rpow_one]
    ring
  rw [hterm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (hC k) 2)
    (mul_nonneg hσ_pos.le (sq_nonneg _))

/-- The resolvent-Neumann operator $R_\theta = (\theta I - \tilde{A})^{-1} B \in \mathcal{L}(U, H)$
mapping boundary Neumann data $g \in U$ to the unique solution $\zeta_g \in H$ of
$(\Delta - \theta)\zeta_g = 0$ in $\Omega$, $\zeta_g|_{\Gamma_0} = 0$,
$\partial_\nu \zeta_g|_{\Gamma_1} = g$. -/
def resolventBoundaryOp {θ : ℝ} (hθ : ∀ k : ℕ, θ ≠ sys.eigval k) : U →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ sys.φ.repr.symm
        ⟨fun k ↦ (θ - sys.eigval k)⁻¹ * ⟪g, sys.boundaryTracePhi k⟫_ℝ,
          sys.memℓp_resolventBoundary hθ g⟩
      map_add' := fun g₁ g₂ ↦ by
        apply sys.φ.repr.injective
        ext k
        simp only [LinearIsometryEquiv.apply_symm_apply, map_add, lp.coeFn_add, Pi.add_apply,
          inner_add_left]
        ring
      map_smul' := fun r g ↦ by
        apply sys.φ.repr.injective
        ext k
        simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
        ring }
    ((Classical.choose (sys.exists_resolvent_weight_bound hθ)) * ‖sys.neumannMap‖)
    fun g ↦ by
      obtain ⟨hC_pos, hC⟩ := Classical.choose_spec (sys.exists_resolvent_weight_bound hθ)
      set C := Classical.choose (sys.exists_resolvent_weight_bound hθ)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearIsometryEquiv.norm_map]
      have hsq : ‖(⟨fun k ↦ (θ - sys.eigval k)⁻¹ * ⟪g, sys.boundaryTracePhi k⟫_ℝ,
          sys.memℓp_resolventBoundary hθ g⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 ≤
          (C * ‖sys.neumannMap‖ * ‖g‖) ^ 2 := by
        have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
          (⟨fun k ↦ (θ - sys.eigval k)⁻¹ * ⟪g, sys.boundaryTracePhi k⟫_ℝ,
            sys.memℓp_resolventBoundary hθ g⟩ : lp (fun _ : ℕ ↦ ℝ) 2)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hlp
        rw [hlp]
        have hterm_le : ∀ k : ℕ, ((θ - sys.eigval k)⁻¹ * ⟪g, sys.boundaryTracePhi k⟫_ℝ) ^ 2 ≤
            C ^ 2 * (sys.posEigval k * (sys.φ.repr (sys.neumannMap g).val k) ^ 2) := by
          intro k
          have hinner : ⟪g, sys.boundaryTracePhi k⟫_ℝ =
              sys.posEigval k * sys.φ.repr (sys.neumannMap g).val k := by
            rw [sys.inner_boundaryTracePhi, real_inner_comm, ← sys.φ.repr_apply_apply]
          rw [hinner]
          have hσ_pos : 0 < sys.posEigval k := sys.posEigval_pos k
          have hexp : (1 / 2 : ℝ) * 2 = 1 := by norm_num
          have hterm : ((θ - sys.eigval k)⁻¹ *
              (sys.posEigval k * sys.φ.repr (sys.neumannMap g).val k)) ^ 2 =
              ((sys.posEigval k) ^ (1 / 2 : ℝ) / |θ - sys.eigval k|) ^ 2 *
                (sys.posEigval k * (sys.φ.repr (sys.neumannMap g).val k) ^ 2) := by
            rw [mul_pow, inv_pow, ← sq_abs (θ - sys.eigval k), div_pow,
              ← Real.rpow_two ((sys.posEigval k) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hσ_pos.le,
              hexp, Real.rpow_one]
            ring
          rw [hterm]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (hC k) 2)
            (mul_nonneg hσ_pos.le (sq_nonneg _))
        have htsum_le : (∑' k : ℕ, ((θ - sys.eigval k)⁻¹ * ⟪g, sys.boundaryTracePhi k⟫_ℝ) ^ 2) ≤
            C ^ 2 * ∑' k : ℕ, sys.posEigval k * (sys.φ.repr (sys.neumannMap g).val k) ^ 2 := by
          rw [← tsum_mul_left]
          exact (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le
            ((sys.summable_neumannMap_sq g).mul_left (C ^ 2))).tsum_le_tsum
            hterm_le ((sys.summable_neumannMap_sq g).mul_left (C ^ 2))
        have hV_norm : ∑' k : ℕ, sys.posEigval k * (sys.φ.repr (sys.neumannMap g).val k) ^ 2 =
            ‖sys.neumannMap g‖ ^ 2 := by
          rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm,
            sys.φ.hilbertScaleNorm_sq (eigval := fun k ↦ -sys.eigval k)
              (fun k ↦ (sys.posEigval_pos k).le)]
          congr 1; ext k; norm_num
        calc (∑' k : ℕ, ((θ - sys.eigval k)⁻¹ * ⟪g, sys.boundaryTracePhi k⟫_ℝ) ^ 2)
            ≤ C ^ 2 * ‖sys.neumannMap g‖ ^ 2 := hV_norm ▸ htsum_le
          _ ≤ C ^ 2 * (‖sys.neumannMap‖ * ‖g‖) ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
              exact pow_le_pow_left₀ (norm_nonneg _) (sys.neumannMap.le_opNorm g) 2
          _ = (C * ‖sys.neumannMap‖ * ‖g‖) ^ 2 := by ring
      nlinarith [norm_nonneg (⟨fun k ↦ (θ - sys.eigval k)⁻¹ * ⟪g, sys.boundaryTracePhi k⟫_ℝ,
        sys.memℓp_resolventBoundary hθ g⟩ : lp (fun _ : ℕ ↦ ℝ) 2),
        mul_nonneg (mul_nonneg hC_pos.le (norm_nonneg sys.neumannMap)) (norm_nonneg g)]

@[simp]
lemma repr_resolventBoundaryOp {θ : ℝ} (hθ : ∀ k : ℕ, θ ≠ sys.eigval k) (g : U) (k : ℕ) :
    sys.φ.repr (sys.resolventBoundaryOp hθ g) k =
      (θ - sys.eigval k)⁻¹ * ⟪g, sys.boundaryTracePhi k⟫_ℝ := by
  simp [resolventBoundaryOp]

/-- Elliptic boundary-value characterization of $R_\theta g$:
for every $g \in U$, $R_\theta g - \Upsilon g$ belongs to $D(A) = \mathbb{H}^1$ and satisfies
$(A - \theta I)(R_\theta g - \Upsilon g) = \theta \Upsilon g$. -/
theorem resolventBoundaryOp_sub_neumannMap_mem_dom {θ : ℝ} (hθ : ∀ k : ℕ, θ ≠ sys.eigval k)
    (g : U) :
    ∃ hmem : sys.φ.MemHilbertScale sys.posEigval 1
        (sys.resolventBoundaryOp hθ g - (sys.neumannMap g).val),
      sys.opA ⟨sys.resolventBoundaryOp hθ g - (sys.neumannMap g).val, hmem⟩ -
          θ • (sys.resolventBoundaryOp hθ g - (sys.neumannMap g).val) =
        θ • (sys.neumannMap g).val := by
  have hcoeff : ∀ k : ℕ,
      sys.φ.repr (sys.resolventBoundaryOp hθ g - (sys.neumannMap g).val) k =
        (-θ / (θ - sys.eigval k)) * sys.φ.repr (sys.neumannMap g).val k := by
    intro k
    have hinner : ⟪g, sys.boundaryTracePhi k⟫_ℝ =
        sys.posEigval k * sys.φ.repr (sys.neumannMap g).val k := by
      rw [sys.inner_boundaryTracePhi, real_inner_comm, ← sys.φ.repr_apply_apply]
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, sys.repr_resolventBoundaryOp, hinner, posEigval_apply]
    have hne : θ - sys.eigval k ≠ 0 := sub_ne_zero.mpr (hθ k)
    field_simp [hne]
    ring
  obtain ⟨C, hC_pos, hC⟩ := sys.exists_resolvent_weight_bound hθ
  have hmem : sys.φ.MemHilbertScale sys.posEigval 1
      (sys.resolventBoundaryOp hθ g - (sys.neumannMap g).val) := by
    rw [HilbertBasis.memHilbertScale_def]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (sys.posEigval_pos k).le _) (sq_nonneg _))
      (fun k ↦ ?_) ((sys.summable_neumannMap_sq g).mul_left ((|θ| * C) ^ 2))
    rw [hcoeff k]
    have hσ_pos : 0 < sys.posEigval k := sys.posEigval_pos k
    have hexp : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    have hterm : (sys.posEigval k) ^ (2 * (1 : ℝ)) *
        ((-θ / (θ - sys.eigval k)) * sys.φ.repr (sys.neumannMap g).val k) ^ 2 =
        (|θ| * ((sys.posEigval k) ^ (1 / 2 : ℝ) / |θ - sys.eigval k|)) ^ 2 *
          (sys.posEigval k * (sys.φ.repr (sys.neumannMap g).val k) ^ 2) := by
      rw [mul_one, Real.rpow_two, mul_pow, div_pow, neg_sq, mul_pow, div_pow, sq_abs, sq_abs,
        ← Real.rpow_two ((sys.posEigval k) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hσ_pos.le,
        hexp, Real.rpow_one]
      ring
    rw [hterm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by have := hC_pos; positivity)
        (mul_le_mul_of_nonneg_left (hC k) (abs_nonneg θ)) 2)
      (mul_nonneg hσ_pos.le (sq_nonneg _))
  refine ⟨hmem, ?_⟩
  apply sys.φ.repr.injective
  ext k
  have hk := hcoeff k
  simp only [map_sub, lp.coeFn_sub, Pi.sub_apply] at hk
  simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, sys.repr_opA_apply]
  rw [hk]
  have hne : θ - sys.eigval k ≠ 0 := sub_ne_zero.mpr (hθ k)
  field_simp [hne]
  ring

/-- The elliptic boundary-to-interior operator $P_{\phi_i}\theta = \zeta_{\phi_i} \in H$,
defined as $R_\theta(B^* \phi_i)$. -/
def P_phi {θ : ℝ} (hθ : ∀ k : ℕ, θ ≠ sys.eigval k) (i : ℕ) : H :=
  sys.resolventBoundaryOp hθ (sys.boundaryTracePhi i)

lemma P_phi_def {θ : ℝ} (hθ : ∀ k : ℕ, θ ≠ sys.eigval k) (i : ℕ) :
    sys.P_phi hθ i = sys.resolventBoundaryOp hθ (sys.boundaryTracePhi i) := rfl

/-- **Lemma 2.1 (, Eq. )**:
For any $\theta \in \mathbb{R} \setminus \sigma(A)$ and any $i, j \in \mathbb{N}$,
$$\langle P_{\phi_i}\theta, \phi_j \rangle_{L^2(\Omega)} =
  \frac{1}{\theta - \lambda_j} \langle B^* \phi_i, B^* \phi_j \rangle_{L^2(\Gamma_1)}.$$ -/
theorem inner_P_phi_eigenfunction {θ : ℝ} (hθ : ∀ k : ℕ, θ ≠ sys.eigval k) (i j : ℕ) :
    ⟪sys.P_phi hθ i, sys.φ j⟫_ℝ =
      (1 / (θ - sys.eigval j)) * ⟪sys.boundaryTracePhi i, sys.boundaryTracePhi j⟫_ℝ := by
  rw [P_phi, real_inner_comm, ← sys.φ.repr_apply_apply, sys.repr_resolventBoundaryOp, one_div]

end ResolventBoundaryMap

/-! ### 4. Assumption 1.1 -/

/-- **Assumption 1.1 (, Eq. )**:
There exist $\mu > 0$ and $N > 0$ such that the first $N$ eigenvalues
$\lambda_0, \dots, \lambda_{N-1}$ satisfy $\lambda_{N-1} + \mu \ge 0$ (hence
$\lambda_k + \mu \ge 0$ for all $k < N$), while $\lambda_N + \mu < 0$ (hence
$\lambda_k + \mu \le \lambda_N + \mu < 0$ for all $k \ge N$). -/
structure UnstableModesAssumption {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (sys : MixedLaplacianControlSystem H U) (μ : ℝ) (N : ℕ) : Prop where
  /-- Positivity of the destabilizing source parameter `μ > 0`. -/
  μ_pos : 0 < μ
  /-- Positivity of the unstable mode count `N > 0`. -/
  N_pos : 0 < N
  /-- Unstable/marginal spectral threshold `λ_{N-1} + μ ≥ 0`. -/
  unstable_threshold : 0 ≤ sys.eigval (N - 1) + μ
  /-- Stable tail spectral threshold `λ_N + μ < 0`. -/
  stable_threshold : sys.eigval N + μ < 0

namespace UnstableModesAssumption

lemma unstable_nonneg {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {sys : MixedLaplacianControlSystem H U} {μ : ℝ} {N : ℕ}
    (h : UnstableModesAssumption sys μ N) {k : ℕ} (hk : k < N) :
    0 ≤ sys.eigval k + μ := by
  have hk_le : k ≤ N - 1 := Nat.le_pred_of_lt hk
  linarith [sys.eigval_antitone hk_le, h.unstable_threshold]

lemma stable_le {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {sys : MixedLaplacianControlSystem H U} {μ : ℝ} {N : ℕ}
    (_h : UnstableModesAssumption sys μ N) {k : ℕ} (hk : N ≤ k) :
    sys.eigval k + μ ≤ sys.eigval N + μ := by
  linarith [sys.eigval_antitone hk]

end UnstableModesAssumption

end MixedLaplacianControlSystem

end Papers.arxiv_2203_12847
