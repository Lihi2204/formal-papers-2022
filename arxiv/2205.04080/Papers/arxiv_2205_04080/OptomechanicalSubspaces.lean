module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Papers.arxiv_2205_04080.OptomechanicalExample

/-!
# Optomechanical Kalman Subspaces, Auxiliary Observability Matrix, and DFS Analysis

Formalizes Eqs. `dec29-4` and `dec29-5` in Subsection 6.2 of Guofeng Zhang and Zhiyuan Dong,
*"Linear quantum systems: a tutorial"*, `arXiv:2205.04080v1`, under standard Lean axioms: the
auxiliary observability matrix $O_s$, the four complex Kalman subspaces $R_{co}$,
$R_{\bar{c}\bar{o}}$ (denoted $\emptyset$ in the source as shorthand for $\{0\}$), $R_{c\bar{o}}$,
and $R_{\bar{c}o}$ when $\omega \neq 0, G \neq 0, \kappa > 0$, the observability rank `4`, and the
real quadrature reachable, unobservable, and decoherence-free subspaces for all $\omega \in
\mathbb{R}$ (vanishing DFS when $\omega \neq 0$, and two-dimensional $\{q_-, p_-\}$ DFS when
$\omega = 0$).

## Main declarations
- `optoOmega`, `optoAuxObsMat`, `optoAuxObsRowEquiv`, `optoAuxObsMat_eq_fromRows`,
  `unobservableSubmodule_sysA_eq_optoJOmega`, `ker_optoAuxObsMat_eq_unobservableSubmodule`.
- `optoRcoBasis₁`, `optoRcoBasis₂`, `optoRcoBasis`, `optoRcobBasis₁`, `optoRcobBasis₂`,
  `optoRcboBasis₁`, `optoRcboBasis₂`, `optoRco`, `optoRcb`, `optoRcob`, `optoRcbo`,
  `hermOrthogonal`, `unobservableSubmodule_sysA_optoMechSLH`, `reachableSubmodule_sysA_optoMechSLH`,
  `reachableSubmodule_inf_unobservableSubmodule_sysA_optoMechSLH`,
  `opto_four_subspace_identities`, `opto_observabilityRank_eq`.
- `optoQuadReachCoord`, `optoQuadUnobsCoord`, `optoQuadReachCoordZero`, `optoQuadUnobsCoordZero`,
  `optoQuadDfsCoordZero`, `reachableSubmodule_quad_optoMechSLH`,
  `unobservableSubmodule_quad_optoMechSLH`, `decoherenceFreeSubmodule_optoMechSLH_eq_bot`,
  `decoherenceFreeSubmodule_optoMechSLH_zero_omega`,
  `finrank_decoherenceFreeSubmodule_optoMechSLH_zero_omega`,
  `finrank_decoherenceFreeSubmodule_optoMechSLH`, `observabilityRank_quad_optoMechSLH_all`.

## Source correspondence
- Subsection 6.2, Eq. `dec29-4` (lines 2412–2423): `optoOmega`, `optoAuxObsMat`,
  `optoAuxObsRowEquiv`, `optoAuxObsMat_eq_fromRows`, `unobservableSubmodule_sysA_eq_optoJOmega`,
  `ker_optoAuxObsMat_eq_unobservableSubmodule`.
- Subsection 6.2, Eq. `dec29-5` (lines 2425–2480): `optoRcoBasis₁`, `optoRcoBasis₂`,
  `optoRcoBasis`, `optoRcobBasis₁`, `optoRcobBasis₂`, `optoRcboBasis₁`, `optoRcboBasis₂`, `optoRco`,
  `optoRcb`, `optoRcob`, `optoRcbo`, `unobservableSubmodule_sysA_optoMechSLH`,
  `reachableSubmodule_sysA_optoMechSLH`,
  `reachableSubmodule_inf_unobservableSubmodule_sysA_optoMechSLH`,
  `opto_four_subspace_identities`, `opto_observabilityRank_eq`,
  `decoherenceFreeSubmodule_optoMechSLH_eq_bot`, `finrank_decoherenceFreeSubmodule_optoMechSLH`.

## Formalization notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2205_04080
open Matrix
open scoped Matrix

private lemma optoMechSLH_Ωminus (ω G κ : ℝ) :
    (optoMechSLH ω G κ).Ωminus = Matrix.of ![![(ω : ℂ), 0, G], ![0, -ω, G], ![G, G, 0]] := rfl
private lemma optoMechSLH_Ωplus (ω G κ : ℝ) :
    (optoMechSLH ω G κ).Ωplus = Matrix.of ![![0, 0, (G : ℂ)], ![0, 0, G], ![G, G, 0]] := rfl
private lemma optoMechSLH_Cminus (ω G κ : ℝ) :
    (optoMechSLH ω G κ).Cminus = Matrix.of ![![0, 0, (Real.sqrt κ : ℂ)]] := rfl
private lemma optoMechSLH_Cplus (ω G κ : ℝ) : (optoMechSLH ω G κ).Cplus = 0 := rfl
private lemma optoMechSLH_S (ω G κ : ℝ) : (optoMechSLH ω G κ).S = 1 := rfl
private lemma optoQuadAbar_eq (ω G κ : ℝ) :
    optoQuadAbar ω G κ =
      fromBlocks
        (fromBlocks (Matrix.of ![![0, -ω], ![ω, 0]]) 0 0 (Matrix.of ![![0, -ω], ![ω, 0]]))
        (fromBlocks (Matrix.of ![![0], ![2 * Real.sqrt 2 * G]]) 0 0 0)
        (fromBlocks 0 0 0 (Matrix.of ![![0, -2 * Real.sqrt 2 * G]]))
        (fromBlocks (Matrix.of ![![-(κ / 2)]]) 0 0 (Matrix.of ![![-(κ / 2)]])) := rfl
private lemma optoQuadBbar_eq (κ : ℝ) :
    optoQuadBbar κ =
      fromRows 0 (fromBlocks (Matrix.of ![![-Real.sqrt κ]]) 0 0 (Matrix.of ![![-Real.sqrt κ]])) :=
  rfl
private lemma optoQuadCbar_eq (κ : ℝ) : optoQuadCbar κ = -(optoQuadBbar κ)ᵀ := rfl

/-! ### Auxiliary Observability Matrix $O_s$ (`dec29-4`) -/

/-- Doubled-up optomechanical Hamiltonian matrix $\Omega = \Delta(\Omega_-, \Omega_+)$
(`dec28-1`–`dec28-2`). -/
noncomputable def optoOmega (ω G : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  omegaMat (optoMechSLH ω G 0)

theorem optoOmega_eq_omegaMat (ω G κ : ℝ) : optoOmega ω G = omegaMat (optoMechSLH ω G κ) := rfl

/-- Auxiliary Kalman observability matrix $O_s$ formed from $(J_3 \Omega, \mathcal{C})$ (`dec29-4`).
-/
noncomputable def optoAuxObsMat (ω G κ : ℝ) :
    Matrix (Fin (Fintype.card (Fin 3 ⊕ Fin 3)) × (Fin 1 ⊕ Fin 1)) (Fin 3 ⊕ Fin 3) ℂ :=
  Matrix.observabilityMatrix (jDiag (Fin 3) * optoOmega ω G) (sysC (optoMechSLH ω G κ))

theorem optoAuxObsMat_def (ω G κ : ℝ) :
    optoAuxObsMat ω G κ =
      Matrix.observabilityMatrix (jDiag (Fin 3) * optoOmega ω G) (sysC (optoMechSLH ω G κ)) :=
  rfl

/-- Row-index equivalence between six stacked `(Fin 1 ⊕ Fin 1)` blocks and
`Fin (Fintype.card (Fin 3 ⊕ Fin 3)) × (Fin 1 ⊕ Fin 1)`. -/
def optoAuxObsRowEquiv :
    (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) ⊕
      (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) ≃
      Fin (Fintype.card (Fin 3 ⊕ Fin 3)) × (Fin 1 ⊕ Fin 1) where
  toFun
    | .inl r => (0, r) | .inr (.inl r) => (1, r) | .inr (.inr (.inl r)) => (2, r)
    | .inr (.inr (.inr (.inl r))) => (3, r)
    | .inr (.inr (.inr (.inr (.inl r)))) => (4, r)
    | .inr (.inr (.inr (.inr (.inr r)))) => (5, r)
  invFun p := match p.1.1 with
    | 0 => .inl p.2 | 1 => .inr (.inl p.2) | 2 => .inr (.inr (.inl p.2))
    | 3 => .inr (.inr (.inr (.inl p.2)))
    | 4 => .inr (.inr (.inr (.inr (.inl p.2))))
    | _ => .inr (.inr (.inr (.inr (.inr p.2))))
  left_inv x := by rcases x with r | (r | (r | (r | (r | r)))) <;> rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, r⟩
    have hk6 : k < 6 := by simpa using hk
    interval_cases k <;> rfl

/-- Explicit stacked-row expansion $O_s = [\mathcal{C}; \mathcal{C}(J_3\Omega); \dots;
\mathcal{C}(J_3\Omega)^5]$ (`dec29-4`). -/
theorem optoAuxObsMat_eq_fromRows (ω G κ : ℝ) :
    let C := sysC (optoMechSLH ω G κ)
    let M := jDiag (Fin 3) * optoOmega ω G
    (optoAuxObsMat ω G κ).submatrix optoAuxObsRowEquiv id =
      fromRows C (fromRows (C * M) (fromRows (C * M ^ 2)
        (fromRows (C * M ^ 3) (fromRows (C * M ^ 4) (C * M ^ 5))))) := by
  ext r j
  rcases r with r | (r | (r | (r | (r | r)))) <;>
    simp [optoAuxObsMat_def, optoAuxObsRowEquiv]

private lemma unobservableSubmodule_smul_eq {m p : Type*} [Fintype m] [DecidableEq m]
    {c : ℂ} (hc : c ≠ 0) (M : Matrix m m ℂ) (G : Matrix p m ℂ) :
    Matrix.unobservableSubmodule (c • M) G = Matrix.unobservableSubmodule M G := by
  ext v
  simp only [Matrix.mem_unobservableSubmodule_iff, smul_pow, Matrix.mul_smul, smul_mulVec]
  refine forall_congr' fun k ↦ ?_
  rw [smul_eq_zero, or_iff_right (pow_ne_zero k hc)]

private lemma reachableSubmodule_smul_eq {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p]
    {c : ℂ} (hc : c ≠ 0) (M : Matrix m m ℂ) (B : Matrix m p ℂ) :
    Matrix.reachableSubmodule (c • M) B = Matrix.reachableSubmodule M B := by
  rw [Matrix.reachableSubmodule_def, Matrix.reachableSubmodule_def]
  refine le_antisymm (iSup_le fun k ↦ ?_) (iSup_le fun k ↦ ?_)
  · rintro _ ⟨u, rfl⟩
    change ((c • M) ^ k * B) *ᵥ u ∈ _
    rw [smul_pow, Matrix.smul_mul, smul_mulVec]
    exact Submodule.smul_mem _ (c ^ k)
      (le_iSup (fun j : ℕ ↦ LinearMap.range ((M ^ j * B).mulVecLin)) k ⟨u, rfl⟩)
  · rintro _ ⟨u, rfl⟩
    have hck : c ^ k ≠ 0 := pow_ne_zero k hc
    have heq : (M ^ k * B) *ᵥ u = ((c ^ k)⁻¹ • ((c • M) ^ k * B)) *ᵥ u := by
      rw [smul_pow, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hck, one_smul]
    change (M ^ k * B) *ᵥ u ∈ _
    rw [heq, smul_mulVec]
    exact Submodule.smul_mem _ (c ^ k)⁻¹
      (le_iSup (fun j : ℕ ↦ LinearMap.range (((c • M) ^ j * B).mulVecLin)) k ⟨u, rfl⟩)

/-- The unobservable submodule of $(\mathcal{A}, \mathcal{C})$ coincides with that of
$(J_3 \Omega, \mathcal{C})$. -/
theorem unobservableSubmodule_sysA_eq_optoJOmega (ω G κ : ℝ) :
    Matrix.unobservableSubmodule (sysA (optoMechSLH ω G κ)) (sysC (optoMechSLH ω G κ)) =
      Matrix.unobservableSubmodule (jDiag (Fin 3) * optoOmega ω G) (sysC (optoMechSLH ω G κ)) := by
  have hA : sysA (optoMechSLH ω G κ) =
      -Complex.I • (jDiag (Fin 3) * optoOmega ω G) +
        (-(1 / 2 : ℂ) • flatAdjoint (sysC (optoMechSLH ω G κ))) * sysC (optoMechSLH ω G κ) := by
    rw [sysA_def, optoOmega_eq_omegaMat ω G κ]
    simp only [sub_eq_add_neg, neg_smul, Matrix.neg_mul, Matrix.smul_mul]
  rw [hA, Matrix.unobservableSubmodule_add_mul,
    unobservableSubmodule_smul_eq (neg_ne_zero.mpr Complex.I_ne_zero)]

/-- The kernel of $O_s$ (`dec29-4`) equals the unobservable submodule of
$(\mathcal{A}, \mathcal{C})$ for `optoMechSLH`. -/
theorem ker_optoAuxObsMat_eq_unobservableSubmodule (ω G κ : ℝ) :
    LinearMap.ker (optoAuxObsMat ω G κ).mulVecLin =
      Matrix.unobservableSubmodule (sysA (optoMechSLH ω G κ)) (sysC (optoMechSLH ω G κ)) := by
  rw [optoAuxObsMat_def, ← Matrix.unobservableSubmodule_eq_ker_observabilityMatrix,
    unobservableSubmodule_sysA_eq_optoJOmega]

/-! ### Complex Kalman Subspaces (`dec29-5`) and Observability Rank -/

/-- First basis vector $[0, 0, 1, 0, 0, 0]^\top$ of $R_{co}$ (`dec29-5`). -/
def optoRcoBasis₁ : Fin 3 ⊕ Fin 3 → ℂ := Sum.elim ![0, 0, 1] 0
/-- Second basis vector $[0, 0, 0, 0, 0, 1]^\top$ of $R_{co}$ (`dec29-5`). -/
def optoRcoBasis₂ : Fin 3 ⊕ Fin 3 → ℂ := Sum.elim 0 ![0, 0, 1]
/-- Two-vector spanning tuple for $R_{co}$ (`dec29-5`). -/
def optoRcoBasis : Fin 2 → Fin 3 ⊕ Fin 3 → ℂ := ![optoRcoBasis₁, optoRcoBasis₂]
/-- First basis vector $[0, -1, 0, 1, 0, 0]^\top$ of $R_{c\bar{o}}$ (`dec29-5`). -/
def optoRcobBasis₁ : Fin 3 ⊕ Fin 3 → ℂ := Sum.elim ![0, -1, 0] ![1, 0, 0]
/-- Second basis vector $[-1, 0, 0, 0, 1, 0]^\top$ of $R_{c\bar{o}}$ (`dec29-5`). -/
def optoRcobBasis₂ : Fin 3 ⊕ Fin 3 → ℂ := Sum.elim ![-1, 0, 0] ![0, 1, 0]
/-- First basis vector $[0, 1, 0, 1, 0, 0]^\top$ of $R_{\bar{c}o}$ (`dec29-5`). -/
def optoRcboBasis₁ : Fin 3 ⊕ Fin 3 → ℂ := Sum.elim ![0, 1, 0] ![1, 0, 0]
/-- Second basis vector $[1, 0, 0, 0, 1, 0]^\top$ of $R_{\bar{c}o}$ (`dec29-5`). -/
def optoRcboBasis₂ : Fin 3 ⊕ Fin 3 → ℂ := Sum.elim ![1, 0, 0] ![0, 1, 0]

/-- Controllable and observable subspace $R_{co}$ (`dec29-5`). -/
def optoRco : Submodule ℂ (Fin 3 ⊕ Fin 3 → ℂ) :=
  Submodule.span ℂ {optoRcoBasis₁, optoRcoBasis₂}
/-- Uncontrollable and unobservable subspace $R_{\bar{c}\bar{o}} = \{0\}$ (`dec29-5`). -/
def optoRcb : Submodule ℂ (Fin 3 ⊕ Fin 3 → ℂ) := ⊥
/-- Controllable and unobservable subspace $R_{c\bar{o}}$ (`dec29-5`). -/
def optoRcob : Submodule ℂ (Fin 3 ⊕ Fin 3 → ℂ) :=
  Submodule.span ℂ {optoRcobBasis₁, optoRcobBasis₂}
/-- Uncontrollable and observable subspace $R_{\bar{c}o}$ (`dec29-5`). -/
def optoRcbo : Submodule ℂ (Fin 3 ⊕ Fin 3 → ℂ) :=
  Submodule.span ℂ {optoRcboBasis₁, optoRcboBasis₂}

/-- Complex Hermitian `dotProduct` orthogonal complement $\{x \mid \forall y \in W, y^\ast \cdot x
= 0\}$. -/
def hermOrthogonal {n : Type*} [Fintype n] (W : Submodule ℂ (n → ℂ)) : Submodule ℂ (n → ℂ) where
  carrier := { x | ∀ y ∈ W, star y ⬝ᵥ x = 0 }
  zero_mem' y _ := dotProduct_zero (star y)
  add_mem' h₁ h₂ y hy := by simp [dotProduct_add, h₁ y hy, h₂ y hy]
  smul_mem' _ _ hx y hy := by simp [dotProduct_smul, hx y hy]

private lemma optoJOmega_mulVec_rcob (ω G : ℝ) :
    let M := jDiag (Fin 3) * optoOmega ω G
    M *ᵥ optoRcobBasis₁ = (-(ω : ℂ)) • optoRcobBasis₁ ∧
      M *ᵥ optoRcobBasis₂ = (ω : ℂ) • optoRcobBasis₂ := by
  refine ⟨?_, ?_⟩ <;>
  · ext (i | i) <;> fin_cases i <;>
      simp [optoOmega, omegaMat_def, optoMechSLH_Ωminus, optoMechSLH_Ωplus, jDiag_def,
        doubledUp_def, optoRcobBasis₁, optoRcobBasis₂, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_three]

private lemma optoJOmega_mulVec_rco (ω G : ℝ) :
    let M := jDiag (Fin 3) * optoOmega ω G
    M *ᵥ optoRcoBasis₁ = (-(G : ℂ)) • (optoRcobBasis₁ + optoRcobBasis₂) ∧
      M *ᵥ optoRcoBasis₂ = (-(G : ℂ)) • (optoRcobBasis₁ + optoRcobBasis₂) := by
  refine ⟨?_, ?_⟩ <;>
  · ext (i | i) <;> fin_cases i <;>
      simp [optoOmega, omegaMat_def, optoMechSLH_Ωminus, optoMechSLH_Ωplus, jDiag_def,
        doubledUp_def, optoRcoBasis₁, optoRcoBasis₂, optoRcobBasis₁, optoRcobBasis₂, Matrix.mulVec,
        dotProduct, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three]

private lemma sysC_opto_mulVec_rcob (ω G κ : ℝ) :
    sysC (optoMechSLH ω G κ) *ᵥ optoRcobBasis₁ = 0 ∧
      sysC (optoMechSLH ω G κ) *ᵥ optoRcobBasis₂ = 0 := by
  refine ⟨?_, ?_⟩ <;>
  · ext (i | i) <;> fin_cases i <;>
      simp [sysC_def, optoMechSLH_Cminus, optoMechSLH_Cplus, doubledUp_def, optoRcobBasis₁,
        optoRcobBasis₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three]

private lemma sqrt_complex_ne_zero {κ : ℝ} (hκ : 0 < κ) : ((Real.sqrt κ : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hκ)

/-- Under $\omega \neq 0, G \neq 0, \kappa > 0$, the complex unobservable subspace of `optoMechSLH`
equals $R_{c\bar{o}}$ (`dec29-5`). -/
theorem unobservableSubmodule_sysA_optoMechSLH {ω G κ : ℝ} (hω : ω ≠ 0) (hG : G ≠ 0) (hκ : 0 < κ) :
    Matrix.unobservableSubmodule (sysA (optoMechSLH ω G κ)) (sysC (optoMechSLH ω G κ)) =
      optoRcob := by
  rw [unobservableSubmodule_sysA_eq_optoJOmega]
  let M := jDiag (Fin 3) * optoOmega ω G
  let C := sysC (optoMechSLH ω G κ)
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro v hv
    rw [Matrix.mem_unobservableSubmodule_iff] at hv
    have h0 : C *ᵥ v = 0 := by simpa [C] using hv 0
    have h1 : C *ᵥ (M *ᵥ v) = 0 := by have := hv 1; rwa [pow_one, ← mulVec_mulVec] at this
    have h2 : C *ᵥ (M *ᵥ (M *ᵥ v)) = 0 := by
      have := hv 2; rwa [pow_two, ← mulVec_mulVec, ← mulVec_mulVec] at this
    have hsk : ((Real.sqrt κ : ℝ) : ℂ) ≠ 0 := sqrt_complex_ne_zero hκ
    have hG' : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG
    have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have hc0_in : ((Real.sqrt κ : ℝ) : ℂ) * v (.inl 2) = 0 := by
      have h := congrFun h0 (.inl 0)
      simpa [C, sysC_def, optoMechSLH_Cminus, optoMechSLH_Cplus, doubledUp_def, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three] using h
    have hc0_out : ((Real.sqrt κ : ℝ) : ℂ) * v (.inr 2) = 0 := by
      have h := congrFun h0 (.inr 0)
      simpa [C, sysC_def, optoMechSLH_Cminus, optoMechSLH_Cplus, doubledUp_def, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three] using h
    have hv2 : v (.inl 2) = 0 := (mul_eq_zero.mp hc0_in).resolve_left hsk
    have hw2 : v (.inr 2) = 0 := (mul_eq_zero.mp hc0_out).resolve_left hsk
    have hc1_eq : (C *ᵥ (M *ᵥ v)) (.inl 0) =
        ((Real.sqrt κ : ℝ) : ℂ) * (G : ℂ) *
          (v (.inl 0) + v (.inl 1) + v (.inr 0) + v (.inr 1)) := by
      simp [C, M, sysC_def, optoOmega, omegaMat_def, optoMechSLH_Ωminus, optoMechSLH_Ωplus,
        optoMechSLH_Cminus, optoMechSLH_Cplus, jDiag_def, doubledUp_def, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, hv2, hw2]
      ring
    have hsum1 : v (.inl 0) + v (.inl 1) + v (.inr 0) + v (.inr 1) = 0 :=
      (mul_eq_zero.mp (hc1_eq ▸ congrFun h1 (.inl 0))).resolve_left (mul_ne_zero hsk hG')
    have hc2_eq : (C *ᵥ (M *ᵥ (M *ᵥ v))) (.inl 0) =
        ((Real.sqrt κ : ℝ) : ℂ) * (G : ℂ) * (ω : ℂ) *
          (v (.inl 0) - v (.inl 1) - v (.inr 0) + v (.inr 1)) := by
      simp [C, M, sysC_def, optoOmega, omegaMat_def, optoMechSLH_Ωminus, optoMechSLH_Ωplus,
        optoMechSLH_Cminus, optoMechSLH_Cplus, jDiag_def, doubledUp_def, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, hv2, hw2]
      ring
    have hsum2 : v (.inl 0) - v (.inl 1) - v (.inr 0) + v (.inr 1) = 0 :=
      (mul_eq_zero.mp (hc2_eq ▸ congrFun h2 (.inl 0))).resolve_left
        (mul_ne_zero (mul_ne_zero hsk hG') hω')
    have hv0 : v (.inl 0) = -v (.inr 1) := by
      have h := (mul_eq_zero.mp (show (2 : ℂ) * (v (.inl 0) + v (.inr 1)) = 0 by
        linear_combination hsum1 + hsum2)).resolve_left (by norm_num)
      linear_combination h
    have hv1 : v (.inl 1) = -v (.inr 0) := by
      have h := (mul_eq_zero.mp (show (2 : ℂ) * (v (.inl 1) + v (.inr 0)) = 0 by
        linear_combination hsum1 - hsum2)).resolve_left (by norm_num)
      linear_combination h
    rw [show v = v (.inr 0) • optoRcobBasis₁ + v (.inr 1) • optoRcobBasis₂ by
      ext (i | i) <;> fin_cases i <;>
        simp [optoRcobBasis₁, optoRcobBasis₂, hv0, hv1, hv2, hw2]]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro w (rfl | rfl)
    · rw [SetLike.mem_coe, Matrix.mem_unobservableSubmodule_iff]; intro k
      have hpow : M ^ k *ᵥ optoRcobBasis₁ = (-(ω : ℂ)) ^ k • optoRcobBasis₁ := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, (optoJOmega_mulVec_rcob ω G).1,
            smul_smul, mul_comm, ← pow_succ']
      rw [← mulVec_mulVec, hpow, mulVec_smul, (sysC_opto_mulVec_rcob ω G κ).1, smul_zero]
    · rw [SetLike.mem_coe, Matrix.mem_unobservableSubmodule_iff]; intro k
      have hpow : M ^ k *ᵥ optoRcobBasis₂ = (ω : ℂ) ^ k • optoRcobBasis₂ := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, (optoJOmega_mulVec_rcob ω G).2,
            smul_smul, mul_comm, ← pow_succ']
      rw [← mulVec_mulVec, hpow, mulVec_smul, (sysC_opto_mulVec_rcob ω G κ).2, smul_zero]

/-- Under $\omega \neq 0, G \neq 0, \kappa > 0$, the complex reachable subspace of `optoMechSLH`
equals $R_{co} \sqcup R_{c\bar{o}}$ (`dec29-5`). -/
theorem reachableSubmodule_sysA_optoMechSLH {ω G κ : ℝ} (hω : ω ≠ 0) (hG : G ≠ 0) (hκ : 0 < κ) :
    Matrix.reachableSubmodule (sysA (optoMechSLH ω G κ)) (sysB (optoMechSLH ω G κ)) =
      optoRco ⊔ optoRcob := by
  let P := optoMechSLH ω G κ
  let M := jDiag (Fin 3) * optoOmega ω G
  have hD : sysD P = 1 := by
    rw [sysD_def]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [P, doubledUp_def, optoMechSLH_S]
  have hB_eq : sysB P = -flatAdjoint (sysC P) := by rw [sysB_def, hD, Matrix.mul_one]
  have hflat : flatAdjoint (sysC P) = -sysB P := by rw [hB_eq, neg_neg]
  have hA : sysA P = -Complex.I • M + sysB P * ((1 / 2 : ℂ) • sysC P) := by
    dsimp only [P, M]
    rw [sysA_def, ← optoOmega_eq_omegaMat ω G κ, hflat, Matrix.neg_mul, smul_neg, sub_neg_eq_add,
      Matrix.mul_smul]
  rw [hA, Matrix.reachableSubmodule_add_mul,
    reachableSubmodule_smul_eq (neg_ne_zero.mpr Complex.I_ne_zero)]
  have hsk : ((Real.sqrt κ : ℝ) : ℂ) ≠ 0 := sqrt_complex_ne_zero hκ
  have hG' : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG
  have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hB1 : sysB P *ᵥ Pi.single (.inl 0) (-((Real.sqrt κ : ℝ) : ℂ)⁻¹) = optoRcoBasis₁ := by
    ext (i | i) <;> fin_cases i <;>
      simp [P, sysB_optoMechSLH, optoRcoBasis₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        hsk]
  have hB2 : sysB P *ᵥ Pi.single (.inr 0) (-((Real.sqrt κ : ℝ) : ℂ)⁻¹) = optoRcoBasis₂ := by
    ext (i | i) <;> fin_cases i <;>
      simp [P, sysB_optoMechSLH, optoRcoBasis₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        hsk]
  have hB_col (u : Fin 1 ⊕ Fin 1 → ℂ) : sysB P *ᵥ u =
      (-(Real.sqrt κ : ℂ) * u (.inl 0)) • optoRcoBasis₁ +
        (-(Real.sqrt κ : ℂ) * u (.inr 0)) • optoRcoBasis₂ := by
    ext (i | i) <;> fin_cases i <;>
      simp [P, sysB_optoMechSLH, optoRcoBasis₁, optoRcoBasis₂, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type]
  refine le_antisymm ?_ (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
  · have hM_inv : ∀ w ∈ optoRco ⊔ optoRcob, M *ᵥ w ∈ optoRco ⊔ optoRcob := by
      intro w hw; rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      rw [mulVec_add]; refine add_mem ?_ ?_
      · refine Submodule.span_induction (fun _ h ↦ ?_) (by simp)
          (fun _ _ _ _ ha hb ↦ by rw [mulVec_add]; exact add_mem ha hb)
          (fun c _ _ ha ↦ by rw [mulVec_smul]; exact Submodule.smul_mem _ c ha) hw₁
        rcases h with rfl | rfl
        · rw [(optoJOmega_mulVec_rco ω G).1]
          exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (add_mem
            (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))))
        · rw [(optoJOmega_mulVec_rco ω G).2]
          exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (add_mem
            (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))))
      · refine Submodule.span_induction (fun _ h ↦ ?_) (by simp)
          (fun _ _ _ _ ha hb ↦ by rw [mulVec_add]; exact add_mem ha hb)
          (fun c _ _ ha ↦ by rw [mulVec_smul]; exact Submodule.smul_mem _ c ha) hw₂
        rcases h with rfl | rfl
        · rw [(optoJOmega_mulVec_rcob ω G).1]
          exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        · rw [(optoJOmega_mulVec_rcob ω G).2]
          exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    rw [Matrix.reachableSubmodule_def]; refine iSup_le fun k ↦ ?_; rintro _ ⟨u, rfl⟩
    change (M ^ k * sysB P) *ᵥ u ∈ optoRco ⊔ optoRcob
    induction k with
    | zero =>
      rw [pow_zero, Matrix.one_mul, hB_col]
      exact Submodule.mem_sup_left (add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    | succ k ih => rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec]; exact hM_inv _ ih
  · rintro w (rfl | rfl)
    · have hm := Matrix.pow_mul_mulVec_mem_reachableSubmodule M (sysB P) 0
        (Pi.single (.inl 0) (-((Real.sqrt κ : ℝ) : ℂ)⁻¹))
      rwa [pow_zero, Matrix.one_mul, hB1] at hm
    · have hm := Matrix.pow_mul_mulVec_mem_reachableSubmodule M (sysB P) 0
        (Pi.single (.inr 0) (-((Real.sqrt κ : ℝ) : ℂ)⁻¹))
      rwa [pow_zero, Matrix.one_mul, hB2] at hm
  · have hsum_mem : optoRcobBasis₁ + optoRcobBasis₂ ∈ Matrix.reachableSubmodule M (sysB P) := by
      have hm1 := Matrix.pow_mul_mulVec_mem_reachableSubmodule M (sysB P) 1
        (Pi.single (.inl 0) (-((Real.sqrt κ : ℝ) : ℂ)⁻¹))
      rw [pow_one, ← mulVec_mulVec, hB1, (optoJOmega_mulVec_rco ω G).1] at hm1
      have hm1' := Submodule.smul_mem _ (-(G : ℂ))⁻¹ hm1
      rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hG'), one_smul] at hm1'
    have hdiff_mem : optoRcobBasis₁ - optoRcobBasis₂ ∈ Matrix.reachableSubmodule M (sysB P) := by
      have hm2 := Matrix.pow_mul_mulVec_mem_reachableSubmodule M (sysB P) 2
        (Pi.single (.inl 0) (-((Real.sqrt κ : ℝ) : ℂ)⁻¹))
      rw [pow_two, ← mulVec_mulVec, ← mulVec_mulVec, hB1, (optoJOmega_mulVec_rco ω G).1,
        mulVec_smul, mulVec_add, (optoJOmega_mulVec_rcob ω G).1,
        (optoJOmega_mulVec_rcob ω G).2] at hm2
      have hlin : (-(G : ℂ)) • ((-(ω : ℂ)) • optoRcobBasis₁ + (ω : ℂ) • optoRcobBasis₂) =
          ((G : ℂ) * (ω : ℂ)) • (optoRcobBasis₁ - optoRcobBasis₂) := by module
      rw [hlin] at hm2
      have hm2' := Submodule.smul_mem _ ((G : ℂ) * (ω : ℂ))⁻¹ hm2
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hG' hω'), one_smul] at hm2'
    rintro w (rfl | rfl)
    · have heq : optoRcobBasis₁ =
          (1 / 2 : ℂ) • ((optoRcobBasis₁ + optoRcobBasis₂) +
            (optoRcobBasis₁ - optoRcobBasis₂)) := by module
      rw [heq]; exact Submodule.smul_mem _ _ (add_mem hsum_mem hdiff_mem)
    · have heq : optoRcobBasis₂ =
          (1 / 2 : ℂ) • ((optoRcobBasis₁ + optoRcobBasis₂) -
            (optoRcobBasis₁ - optoRcobBasis₂)) := by module
      rw [heq]; exact Submodule.smul_mem _ _ (sub_mem hsum_mem hdiff_mem)

/-- Under $\omega \neq 0, G \neq 0, \kappa > 0$, $\mathscr{R} \cap \mathscr{U} = R_{c\bar{o}}$
(`dec29-5`). -/
theorem reachableSubmodule_inf_unobservableSubmodule_sysA_optoMechSLH {ω G κ : ℝ} (hω : ω ≠ 0)
    (hG : G ≠ 0) (hκ : 0 < κ) :
    Matrix.reachableSubmodule (sysA (optoMechSLH ω G κ)) (sysB (optoMechSLH ω G κ)) ⊓
        Matrix.unobservableSubmodule (sysA (optoMechSLH ω G κ)) (sysC (optoMechSLH ω G κ)) =
      optoRcob := by
  rw [reachableSubmodule_sysA_optoMechSLH hω hG hκ, unobservableSubmodule_sysA_optoMechSLH hω hG hκ,
    inf_of_le_right le_sup_right]

private lemma star_dotProduct_eq_zero_of_span_pair {n : Type*} [Fintype n]
    {a₁ a₂ b₁ b₂ : n → ℂ} (h11 : star a₁ ⬝ᵥ b₁ = 0) (h12 : star a₁ ⬝ᵥ b₂ = 0)
    (h21 : star a₂ ⬝ᵥ b₁ = 0) (h22 : star a₂ ⬝ᵥ b₂ = 0)
    {x y : n → ℂ} (hx : x ∈ Submodule.span ℂ {a₁, a₂})
    (hy : y ∈ Submodule.span ℂ {b₁, b₂}) : star x ⬝ᵥ y = 0 := by
  refine Submodule.span_induction (fun _ h ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [star_add, add_dotProduct, ha, hb, add_zero])
    (fun c _ _ ha ↦ by rw [star_smul, smul_dotProduct, ha, smul_zero]) hx
  refine Submodule.span_induction (fun _ h' ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [dotProduct_add, ha, hb, add_zero])
    (fun c _ _ ha ↦ by rw [dotProduct_smul, ha, smul_zero]) hy
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> assumption

/-- Exact characterization of the four complex Kalman subspaces (`dec29-5`) and their dimensions
($n_1 = 1, n_2 = 0, n_3 = 2$). -/
theorem opto_four_subspace_identities {ω G κ : ℝ} (hω : ω ≠ 0) (hG : G ≠ 0) (hκ : 0 < κ) :
    let R := Matrix.reachableSubmodule (sysA (optoMechSLH ω G κ)) (sysB (optoMechSLH ω G κ))
    let N := Matrix.unobservableSubmodule (sysA (optoMechSLH ω G κ)) (sysC (optoMechSLH ω G κ))
    optoRcob = R ⊓ N ∧ optoRco = R ⊓ hermOrthogonal (R ⊓ N) ∧
      optoRcb = N ⊓ hermOrthogonal (R ⊓ N) ∧ optoRcbo = hermOrthogonal (R ⊔ N) ∧
      Module.finrank ℂ optoRco = 2 ∧ Module.finrank ℂ optoRcb = 0 ∧
      Module.finrank ℂ optoRcob = 2 ∧ Module.finrank ℂ optoRcbo = 2 := by
  intro R N
  have hRN : R ⊓ N = optoRcob :=
    reachableSubmodule_inf_unobservableSubmodule_sysA_optoMechSLH hω hG hκ
  have hR : R = optoRco ⊔ optoRcob := reachableSubmodule_sysA_optoMechSLH hω hG hκ
  have hN : N = optoRcob := unobservableSubmodule_sysA_optoMechSLH hω hG hκ
  have hco_orth : optoRco ≤ hermOrthogonal optoRcob := fun _ hv _ hy ↦
    star_dotProduct_eq_zero_of_span_pair
      (by simp [optoRcobBasis₁, optoRcoBasis₁, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_three])
      (by simp [optoRcobBasis₁, optoRcoBasis₂, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_three])
      (by simp [optoRcobBasis₂, optoRcoBasis₁, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_three])
      (by simp [optoRcobBasis₂, optoRcoBasis₂, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_three])
      hy hv
  have hdisj_cob : Disjoint optoRcob (hermOrthogonal optoRcob) := Submodule.disjoint_def.mpr fun x
      hx1 hx2 ↦ by
    have hdot : star x ⬝ᵥ x = 0 := hx2 x hx1
    have hre (z : ℂ) : (star z * z).re = z.re ^ 2 + z.im ^ 2 := by simp [sq]
    funext i; by_contra hxi
    have hsum : (∑ j, (star x j * x j).re) = 0 := by
      simpa [dotProduct] using congrArg Complex.re hdot
    have hpos_i : 0 < (star x i * x i).re := by
      rw [Pi.star_apply, hre]
      by_cases hr : (x i).re = 0 <;> by_cases hi : (x i).im = 0
      · exact absurd (Complex.ext hr hi) hxi
      · positivity
      · positivity
      · positivity
    have hpos : 0 < ∑ j, (star x j * x j).re := Finset.sum_pos'
      (fun j _ ↦ by rw [Pi.star_apply, hre]; exact add_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨i, Finset.mem_univ i, hpos_i⟩
    linarith
  have hR_eq : optoRco = R ⊓ hermOrthogonal (R ⊓ N) := by
    rw [hRN, hR]; refine le_antisymm (le_inf le_sup_left hco_orth) fun x ⟨hxR, hxO⟩ ↦ ?_
    rcases Submodule.mem_sup.mp hxR with ⟨y, hy, z, hz, rfl⟩
    have hzO : z ∈ hermOrthogonal optoRcob := by
      have := sub_mem hxO (hco_orth hy); rwa [add_sub_cancel_left] at this
    have hz0 : z = 0 := Submodule.disjoint_def.mp hdisj_cob z hz hzO
    simpa [hz0] using hy
  have hcb_eq : optoRcb = N ⊓ hermOrthogonal (R ⊓ N) := by
    rw [hRN, hN, hdisj_cob.eq_bot]; rfl
  have hcbo_eq : optoRcbo = hermOrthogonal (R ⊔ N) := by
    rw [hR, hN, sup_assoc, sup_idem]; ext x
    change x ∈ optoRcbo ↔ ∀ y ∈ optoRco ⊔ optoRcob, star y ⬝ᵥ x = 0
    refine ⟨fun hx y hy ↦ ?_, fun hx ↦ ?_⟩
    · rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      rw [star_add, add_dotProduct]
      have h1 : star y₁ ⬝ᵥ x = 0 := star_dotProduct_eq_zero_of_span_pair
        (by simp [optoRcoBasis₁, optoRcboBasis₁, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_three])
        (by simp [optoRcoBasis₁, optoRcboBasis₂, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_three])
        (by simp [optoRcoBasis₂, optoRcboBasis₁, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_three])
        (by simp [optoRcoBasis₂, optoRcboBasis₂, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_three]) hy₁ hx
      have h2 : star y₂ ⬝ᵥ x = 0 := star_dotProduct_eq_zero_of_span_pair
        (by simp [optoRcobBasis₁, optoRcboBasis₁, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_three])
        (by simp [optoRcobBasis₁, optoRcboBasis₂, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_three])
        (by simp [optoRcobBasis₂, optoRcboBasis₁, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_three])
        (by simp [optoRcobBasis₂, optoRcboBasis₂, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_three]) hy₂ hx
      rw [h1, h2, add_zero]
    · have h1 : x (.inl 2) = 0 := by
        simpa [optoRcoBasis₁, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three] using
          hx optoRcoBasis₁ (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
      have h2 : x (.inr 2) = 0 := by
        simpa [optoRcoBasis₂, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three] using
          hx optoRcoBasis₂ (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
      have h3 : -x (.inl 1) + x (.inr 0) = 0 := by
        simpa [optoRcobBasis₁, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three] using
          hx optoRcobBasis₁ (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
      have h4 : -x (.inl 0) + x (.inr 1) = 0 := by
        simpa [optoRcobBasis₂, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three] using
          hx optoRcobBasis₂ (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
      have hx_eq : x = x (.inl 1) • optoRcboBasis₁ + x (.inl 0) • optoRcboBasis₂ := by
        ext (i | i) <;> fin_cases i <;>
          simp [optoRcboBasis₁, optoRcboBasis₂, h1, h2, eq_of_neg_add_eq_zero h3,
            eq_of_neg_add_eq_zero h4]
      rw [hx_eq]; exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hdim_co : Module.finrank ℂ optoRco = 2 := by
    rw [optoRco, ← Matrix.range_cons_cons_empty optoRcoBasis₁ optoRcoBasis₂ ![]]
    exact (finrank_span_eq_card <| LinearIndependent.pair_iff.mpr fun a b hab ↦
      ⟨by simpa [optoRcoBasis₁, optoRcoBasis₂] using congr_fun hab (.inl 2),
       by simpa [optoRcoBasis₁, optoRcoBasis₂] using congr_fun hab (.inr 2)⟩).trans
      (Fintype.card_fin 2)
  have hdim_cob : Module.finrank ℂ optoRcob = 2 := by
    rw [optoRcob, ← Matrix.range_cons_cons_empty optoRcobBasis₁ optoRcobBasis₂ ![]]
    exact (finrank_span_eq_card <| LinearIndependent.pair_iff.mpr fun a b hab ↦
      ⟨by simpa [optoRcobBasis₁, optoRcobBasis₂] using congr_fun hab (.inr 0),
       by simpa [optoRcobBasis₁, optoRcobBasis₂] using congr_fun hab (.inr 1)⟩).trans
      (Fintype.card_fin 2)
  have hdim_cbo : Module.finrank ℂ optoRcbo = 2 := by
    rw [optoRcbo, ← Matrix.range_cons_cons_empty optoRcboBasis₁ optoRcboBasis₂ ![]]
    exact (finrank_span_eq_card <| LinearIndependent.pair_iff.mpr fun a b hab ↦
      ⟨by simpa [optoRcboBasis₁, optoRcboBasis₂] using congr_fun hab (.inl 1),
       by simpa [optoRcboBasis₁, optoRcboBasis₂] using congr_fun hab (.inl 0)⟩).trans
      (Fintype.card_fin 2)
  exact ⟨hRN.symm, hR_eq, hcb_eq, hcbo_eq, hdim_co, finrank_bot ℂ _, hdim_cob, hdim_cbo⟩

/-- Under $\omega \neq 0, G \neq 0, \kappa > 0$, the complex observability rank of `optoMechSLH`
(and of $(J_3 \Omega, \mathcal{C})$) equals `4` (hence `(optoAuxObsMat ω G κ).rank = 4`). -/
theorem opto_observabilityRank_eq {ω G κ : ℝ} (hω : ω ≠ 0) (hG : G ≠ 0) (hκ : 0 < κ) :
    Matrix.observabilityRank (sysA (optoMechSLH ω G κ)) (sysC (optoMechSLH ω G κ)) = 4 ∧
      Matrix.observabilityRank (jDiag (Fin 3) * optoOmega ω G) (sysC (optoMechSLH ω G κ)) = 4 := by
  have hsum := Matrix.finrank_unobservableSubmodule_add_observabilityRank
    (sysA (optoMechSLH ω G κ)) (sysC (optoMechSLH ω G κ))
  have hsum' := Matrix.finrank_unobservableSubmodule_add_observabilityRank
    (jDiag (Fin 3) * optoOmega ω G) (sysC (optoMechSLH ω G κ))
  rw [unobservableSubmodule_sysA_optoMechSLH hω hG hκ,
    (opto_four_subspace_identities hω hG hκ).2.2.2.2.2.2.1] at hsum
  rw [← unobservableSubmodule_sysA_eq_optoJOmega,
    unobservableSubmodule_sysA_optoMechSLH hω hG hκ,
    (opto_four_subspace_identities hω hG hκ).2.2.2.2.2.2.1] at hsum'
  simp only [Fintype.card_sum, Fintype.card_fin] at hsum hsum'
  exact ⟨by omega, by omega⟩

/-! ### Real Quadrature Subspaces and DFS Characterization for All $\omega \in \mathbb{R}$ -/

/-- Real coordinate reachable subspace $\{z \mid z_{p_h} = 0\}$ in `OptoKalmanIdx → ℝ` for
$\omega \neq 0$. -/
def optoQuadReachCoord : Submodule ℝ (OptoKalmanIdx → ℝ) where
  carrier := { z | ∀ i : Fin 2, z (.inl (.inr i)) = 0 }
  zero_mem' _ := rfl
  add_mem' ha hb i := by simp [ha i, hb i]
  smul_mem' _ _ ha i := by simp [ha i]

/-- Real coordinate unobservable subspace $\{z \mid z_{p_h} = 0 \wedge z_{x_{co}} = 0\}$ in
`OptoKalmanIdx → ℝ` for $\omega \neq 0$. -/
def optoQuadUnobsCoord : Submodule ℝ (OptoKalmanIdx → ℝ) where
  carrier := { z | (∀ i : Fin 2, z (.inl (.inr i)) = 0) ∧ ∀ x : Fin 1 ⊕ Fin 1, z (.inr x) = 0 }
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  add_mem' ha hb := ⟨fun i ↦ by simp [ha.1 i, hb.1 i], fun x ↦ by simp [ha.2 x, hb.2 x]⟩
  smul_mem' _ _ ha := ⟨fun i ↦ by simp [ha.1 i], fun x ↦ by simp [ha.2 x]⟩

/-- Real coordinate reachable subspace $\{z \mid z_{q_-} = 0 \wedge z_{p_h} = 0\}$ when
$\omega = 0$. -/
def optoQuadReachCoordZero : Submodule ℝ (OptoKalmanIdx → ℝ) where
  carrier := { z | z (.inl (.inl 0)) = 0 ∧ ∀ i : Fin 2, z (.inl (.inr i)) = 0 }
  zero_mem' := ⟨rfl, fun _ ↦ rfl⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], fun i ↦ by simp [ha.2 i, hb.2 i]⟩
  smul_mem' _ _ ha := ⟨by simp [ha.1], fun i ↦ by simp [ha.2 i]⟩

/-- Real coordinate unobservable subspace $\{z \mid z_{q_+} = 0 \wedge z_{x_{co}} = 0\}$ when
$\omega = 0$. -/
def optoQuadUnobsCoordZero : Submodule ℝ (OptoKalmanIdx → ℝ) where
  carrier := { z | z (.inl (.inr 1)) = 0 ∧ ∀ x : Fin 1 ⊕ Fin 1, z (.inr x) = 0 }
  zero_mem' := ⟨rfl, fun _ ↦ rfl⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], fun x ↦ by simp [ha.2 x, hb.2 x]⟩
  smul_mem' _ _ ha := ⟨by simp [ha.1], fun x ↦ by simp [ha.2 x]⟩

/-- Real coordinate decoherence-free subspace $\{z \mid z_{-p_+} = 0 \wedge z_{q_+} = 0 \wedge
z_{x_{co}} = 0\}$ (the $\{q_-, p_-\}$ mode) when $\omega = 0$. -/
def optoQuadDfsCoordZero : Submodule ℝ (OptoKalmanIdx → ℝ) where
  carrier := { z | z (.inl (.inl 1)) = 0 ∧ z (.inl (.inr 1)) = 0 ∧
    ∀ x : Fin 1 ⊕ Fin 1, z (.inr x) = 0 }
  zero_mem' := ⟨rfl, rfl, fun _ ↦ rfl⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1],
    fun x ↦ by simp [ha.2.2 x, hb.2.2 x]⟩
  smul_mem' _ _ ha := ⟨by simp [ha.1], by simp [ha.2.1], fun x ↦ by simp [ha.2.2 x]⟩

private noncomputable def optoRealEquiv : (OptoKalmanIdx → ℝ) ≃ₗ[ℝ] (Fin 3 ⊕ Fin 3 → ℝ) :=
  LinearEquiv.ofLinearMap optoRealT.mulVecLin optoRealTᵀ.mulVecLin
    (LinearMap.ext fun v ↦ by
      change optoRealT *ᵥ (optoRealTᵀ *ᵥ v) = v
      simp [mulVec_mulVec, optoRealT_mul_transpose_self])
    (LinearMap.ext fun v ↦ by
      change optoRealTᵀ *ᵥ (optoRealT *ᵥ v) = v
      simp [mulVec_mulVec, optoRealT_transpose_mul_self])

private lemma optoRealT_similarity (ω G κ : ℝ) (hκ : 0 ≤ κ) :
    let P := (optoMechSLH ω G κ).toQuadratureSLH
    let Abar := optoQuadAbar ω G κ; let Bbar := optoQuadBbar κ; let Cbar := optoQuadCbar κ
    (Matrix.reachableSubmodule Abar Bbar).map optoRealT.mulVecLin =
        Matrix.reachableSubmodule (realSysA P) (realSysB P) ∧
      (Matrix.unobservableSubmodule Abar Cbar).map optoRealT.mulVecLin =
        Matrix.unobservableSubmodule (realSysA P) P.C ∧
      ∀ W : Submodule ℝ (OptoKalmanIdx → ℝ),
        (dotOrthogonal W).map optoRealT.mulVecLin = dotOrthogonal (W.map optoRealT.mulVecLin) := by
  intro P Abar Bbar Cbar
  rcases optoRealT_kalman_A_B_C ω G κ hκ with ⟨hA, hB, hC⟩
  have hAT : realSysA P * optoRealT = optoRealT * Abar := by
    dsimp only [P, Abar]
    rw [← hA, ← Matrix.mul_assoc optoRealT, ← Matrix.mul_assoc optoRealT,
      optoRealT_mul_transpose_self, Matrix.one_mul]
  have hpow (k : ℕ) : realSysA P ^ k * optoRealT = optoRealT * Abar ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAT, Matrix.mul_assoc,
        ← pow_succ']
  have hBT : realSysB P = optoRealT * Bbar := by
    dsimp only [P, Bbar]
    rw [← hB, ← Matrix.mul_assoc, optoRealT_mul_transpose_self, Matrix.one_mul]
  have hdot (u v : OptoKalmanIdx → ℝ) : (optoRealT *ᵥ u) ⬝ᵥ (optoRealT *ᵥ v) = u ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, optoRealT_transpose_mul_self,
      one_mulVec]
  refine ⟨le_antisymm ?_ ?_, ?_, fun W ↦ ?_⟩
  · rw [Submodule.map_le_iff_le_comap, Matrix.reachableSubmodule_def]; refine iSup_le fun k ↦ ?_
    rintro _ ⟨u, rfl⟩; rw [Submodule.mem_comap]
    change optoRealT *ᵥ ((Abar ^ k * Bbar) *ᵥ u) ∈ _
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← hpow k, Matrix.mul_assoc, ← hBT]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ k u
  · rw [Matrix.reachableSubmodule_def]; refine iSup_le fun k ↦ ?_; rintro _ ⟨u, rfl⟩
    refine ⟨(Abar ^ k * Bbar) *ᵥ u, Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ k u, ?_⟩
    change optoRealT *ᵥ ((Abar ^ k * Bbar) *ᵥ u) = (realSysA P ^ k * realSysB P) *ᵥ u
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← hpow k, Matrix.mul_assoc, ← hBT]
  · ext v; rw [Submodule.mem_map, Matrix.mem_unobservableSubmodule_iff]
    refine ⟨?_, fun hv ↦ ⟨optoRealTᵀ *ᵥ v, Matrix.mem_unobservableSubmodule_iff.mpr fun k ↦ ?_,
      by change optoRealT *ᵥ (optoRealTᵀ *ᵥ v) = v
         simp [mulVec_mulVec, optoRealT_mul_transpose_self]⟩⟩
    · rintro ⟨w, hw, rfl⟩ k; change (P.C * realSysA P ^ k) *ᵥ (optoRealT *ᵥ w) = 0
      rw [mulVec_mulVec, Matrix.mul_assoc, hpow k, ← Matrix.mul_assoc, hC,
        Matrix.mem_unobservableSubmodule_iff.mp hw k]
    · calc (Cbar * Abar ^ k) *ᵥ (optoRealTᵀ *ᵥ v)
          = (P.C * (optoRealT * Abar ^ k) * optoRealTᵀ) *ᵥ v := by
              dsimp only [P, Cbar]
              rw [← hC]; simp [mulVec_mulVec, Matrix.mul_assoc]
        _ = (P.C * realSysA P ^ k * (optoRealT * optoRealTᵀ)) *ᵥ v := by
              rw [← hpow k]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [optoRealT_mul_transpose_self, Matrix.mul_one]; exact hv k
  · ext v; rw [Submodule.mem_map, mem_dotOrthogonal_iff]
    refine ⟨?_, fun hv ↦ ⟨optoRealTᵀ *ᵥ v, mem_dotOrthogonal_iff.mpr fun y hy ↦ ?_,
      by change optoRealT *ᵥ (optoRealTᵀ *ᵥ v) = v
         simp [mulVec_mulVec, optoRealT_mul_transpose_self]⟩⟩
    · rintro ⟨w, hw, rfl⟩ y ⟨u, hu, rfl⟩
      change (optoRealT *ᵥ u) ⬝ᵥ (optoRealT *ᵥ w) = 0
      rw [hdot]; exact mem_dotOrthogonal_iff.mp hw u hu
    · rw [← hdot y (optoRealTᵀ *ᵥ v)]
      have hTT : optoRealT *ᵥ (optoRealTᵀ *ᵥ v) = v := by
        simp [mulVec_mulVec, optoRealT_mul_transpose_self]
      rw [hTT]; exact hv (optoRealT *ᵥ y) ⟨y, hy, rfl⟩

private lemma optoQuad_reach_base {ω G κ : ℝ} (hG : G ≠ 0) (hκ : 0 < κ) :
    let A := optoQuadAbar ω G κ; let B := optoQuadBbar κ
    Pi.single (.inr (.inl 0)) (1 : ℝ) ∈ Matrix.reachableSubmodule A B ∧
      Pi.single (.inr (.inr 0)) (1 : ℝ) ∈ Matrix.reachableSubmodule A B ∧
      Pi.single (.inl (.inl 1)) (1 : ℝ) ∈ Matrix.reachableSubmodule A B := by
  intro A B
  have hsk : Real.sqrt κ ≠ 0 := Real.sqrt_ne_zero'.mpr hκ
  have hs2G : 2 * Real.sqrt 2 * G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))) hG
  have hqc : Pi.single (.inr (.inl 0)) (1 : ℝ) ∈ Matrix.reachableSubmodule A B := by
    have h :=
      Matrix.pow_mul_mulVec_mem_reachableSubmodule A B 0 (Pi.single (.inl 0) (-Real.sqrt κ)⁻¹)
    have heq : (A ^ 0 * B) *ᵥ Pi.single (.inl 0) (-Real.sqrt κ)⁻¹ =
        Pi.single (.inr (.inl 0)) (1 : ℝ) := by
      ext idx; rcases idx with (i | i) | (a | a) <;> (try fin_cases i) <;> (try fin_cases a) <;>
        simp [B, optoQuadBbar_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hsk]
    rwa [heq] at h
  have hpc : Pi.single (.inr (.inr 0)) (1 : ℝ) ∈ Matrix.reachableSubmodule A B := by
    have h :=
      Matrix.pow_mul_mulVec_mem_reachableSubmodule A B 0 (Pi.single (.inr 0) (-Real.sqrt κ)⁻¹)
    have heq : (A ^ 0 * B) *ᵥ Pi.single (.inr 0) (-Real.sqrt κ)⁻¹ =
        Pi.single (.inr (.inr 0)) (1 : ℝ) := by
      ext idx; rcases idx with (i | i) | (a | a) <;> (try fin_cases i) <;> (try fin_cases a) <;>
        simp [B, optoQuadBbar_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hsk]
    rwa [heq] at h
  have hmp : Pi.single (.inl (.inl 1)) (1 : ℝ) ∈ Matrix.reachableSubmodule A B := by
    have hm := Matrix.map_mulVecLin_reachableSubmodule_le A B ⟨_, hqc, rfl⟩
    have h1 : A *ᵥ Pi.single (.inr (.inl 0)) (1 : ℝ) =
        (2 * Real.sqrt 2 * G) • Pi.single (.inl (.inl 1)) (1 : ℝ) +
          (-(κ / 2)) • Pi.single (.inr (.inl 0)) (1 : ℝ) := by
      ext idx; rcases idx with (i | i) | (a | a) <;> (try fin_cases i) <;> (try fin_cases a) <;>
        simp [A, optoQuadAbar_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    change A *ᵥ _ ∈ _ at hm; rw [h1] at hm
    have hsub := sub_mem hm (Submodule.smul_mem _ (-(κ / 2)) hqc)
    rw [add_sub_cancel_right] at hsub
    have hmp' := Submodule.smul_mem _ (2 * Real.sqrt 2 * G)⁻¹ hsub
    rwa [smul_smul, inv_mul_cancel₀ hs2G, one_smul] at hmp'
  exact ⟨hqc, hpc, hmp⟩

private lemma optoQuad_unobs_common {ω G κ : ℝ} (hG : G ≠ 0) (hκ : 0 < κ)
    {z : OptoKalmanIdx → ℝ} (hz : ∀ k : ℕ, (optoQuadCbar κ * optoQuadAbar ω G κ ^ k) *ᵥ z = 0) :
    z (.inr (.inl 0)) = 0 ∧ z (.inr (.inr 0)) = 0 ∧ z (.inl (.inr 1)) = 0 := by
  have hsk : Real.sqrt κ ≠ 0 := Real.sqrt_ne_zero'.mpr hκ
  have hs2G : -2 * Real.sqrt 2 * G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))) hG
  have h0 : optoQuadCbar κ *ᵥ z = 0 := by simpa using hz 0
  have h1 : optoQuadCbar κ *ᵥ (optoQuadAbar ω G κ *ᵥ z) = 0 := by
    have := hz 1; rwa [pow_one, ← mulVec_mulVec] at this
  have hqc_eq : (optoQuadCbar κ *ᵥ z) (.inl 0) = Real.sqrt κ * z (.inr (.inl 0)) := by
    simp [optoQuadCbar_eq, optoQuadBbar_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hqc : z (.inr (.inl 0)) = 0 :=
    (mul_eq_zero.mp (hqc_eq ▸ congrFun h0 (.inl 0))).resolve_left hsk
  have hpc_eq : (optoQuadCbar κ *ᵥ z) (.inr 0) = Real.sqrt κ * z (.inr (.inr 0)) := by
    simp [optoQuadCbar_eq, optoQuadBbar_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hpc : z (.inr (.inr 0)) = 0 :=
    (mul_eq_zero.mp (hpc_eq ▸ congrFun h0 (.inr 0))).resolve_left hsk
  have hqp_eq : (optoQuadCbar κ *ᵥ (optoQuadAbar ω G κ *ᵥ z)) (.inr 0) =
      Real.sqrt κ * (-2 * Real.sqrt 2 * G) * z (.inl (.inr 1)) := by
    simp [optoQuadAbar_eq, optoQuadCbar_eq, optoQuadBbar_eq, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two, hpc]; ring
  have hqp : z (.inl (.inr 1)) = 0 :=
    (mul_eq_zero.mp (hqp_eq ▸ congrFun h1 (.inr 0))).resolve_left (mul_ne_zero hsk hs2G)
  exact ⟨hqc, hpc, hqp⟩

private lemma optoQuad_unobs_zero_eq {G κ : ℝ} (hG : G ≠ 0) (hκ : 0 < κ) :
    Matrix.unobservableSubmodule (optoQuadAbar 0 G κ) (optoQuadCbar κ) =
      optoQuadUnobsCoordZero := by
  let A := optoQuadAbar 0 G κ; let C := optoQuadCbar κ
  ext z; rw [Matrix.mem_unobservableSubmodule_iff]
  refine ⟨fun hz ↦ ?_, fun hz k ↦ ?_⟩
  · rcases optoQuad_unobs_common hG hκ hz with ⟨hqc, hpc, hqp⟩
    exact ⟨hqp, fun x ↦ by rcases x with x | x <;> fin_cases x <;> assumption⟩
  · have hAz : A *ᵥ z = 0 := by
      ext idx; rcases idx with (i | i) | (a | a) <;> (try fin_cases i) <;> (try fin_cases a) <;>
        simp [A, optoQuadAbar_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          hz.1, hz.2 (.inl 0), hz.2 (.inr 0)]
    rcases k with _ | k
    · simp only [pow_zero, Matrix.mul_one]; ext (i | i) <;> fin_cases i <;>
        simp [optoQuadCbar_eq, optoQuadBbar_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          hz.2 (.inl 0), hz.2 (.inr 0)]
    · rw [pow_succ, ← Matrix.mul_assoc, ← mulVec_mulVec, hAz, mulVec_zero]

private lemma optoQuad_reach_zero_eq {G κ : ℝ} (hG : G ≠ 0) (hκ : 0 < κ) :
    Matrix.reachableSubmodule (optoQuadAbar 0 G κ) (optoQuadBbar κ) = optoQuadReachCoordZero := by
  let A := optoQuadAbar 0 G κ; let B := optoQuadBbar κ
  have hinv : ∀ z ∈ optoQuadReachCoordZero, A *ᵥ z ∈ optoQuadReachCoordZero := fun z hz ↦
    ⟨by simp [A, optoQuadAbar_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two],
     fun i ↦ by fin_cases i <;> simp [A, optoQuadAbar_eq, Matrix.mulVec, dotProduct,
       Fintype.sum_sum_type, Fin.sum_univ_two, hz.2 0, hz.2 1]⟩
  refine le_antisymm ?_ fun z hz ↦ ?_
  · rw [Matrix.reachableSubmodule_def]; refine iSup_le fun k ↦ ?_; rintro _ ⟨u, rfl⟩
    change (A ^ k * B) *ᵥ u ∈ optoQuadReachCoordZero
    induction k with
    | zero =>
      rw [pow_zero, Matrix.one_mul]
      exact ⟨by simp [B, optoQuadBbar_eq, Matrix.mulVec, dotProduct],
        fun i ↦ by fin_cases i <;> simp [B, optoQuadBbar_eq, Matrix.mulVec, dotProduct]⟩
    | succ k ih => rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec]; exact hinv _ ih
  · rcases optoQuad_reach_base (ω := 0) hG hκ with ⟨hqc, hpc, hmp⟩
    have hz_eq : z = z (.inl (.inl 1)) • Pi.single (.inl (.inl 1)) 1 +
        z (.inr (.inl 0)) • Pi.single (.inr (.inl 0)) 1 +
        z (.inr (.inr 0)) • Pi.single (.inr (.inr 0)) 1 := by
      ext idx; rcases idx with (i | i) | (a | a) <;> (try fin_cases i) <;> (try fin_cases a) <;>
        simp [hz.1, hz.2 0, hz.2 1]
    rw [hz_eq]
    exact add_mem (add_mem (Submodule.smul_mem _ _ hmp) (Submodule.smul_mem _ _ hqc))
      (Submodule.smul_mem _ _ hpc)

private lemma finrank_coord_span {α β : Type*} [DecidableEq α] [Fintype β]
    (f : β → α) (hf : Function.Injective f) (S : Submodule ℝ (α → ℝ))
    (hmem : ∀ b, Pi.single (f b) (1 : ℝ) ∈ S)
    (hrep : ∀ z ∈ S, ∃ c : β → ℝ, z = ∑ b, c b • Pi.single (f b) (1 : ℝ)) :
    Module.finrank ℝ S = Fintype.card β := by
  have hS : S = Submodule.span ℝ (Set.range fun b ↦ Pi.single (f b) (1 : ℝ)) := by
    refine le_antisymm (fun z hz ↦ ?_) (Submodule.span_le.mpr ?_)
    · rcases hrep z hz with ⟨c, rfl⟩
      exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    · rintro _ ⟨b, rfl⟩; exact hmem b
  rw [hS, finrank_span_eq_card]
  exact Fintype.linearIndependent_iff.mpr fun g hg b ↦ by
    have h := congr_fun hg (f b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply,
      mul_ite, mul_one, mul_zero] at h
    rw [Finset.sum_eq_single b (fun _ _ hx ↦ by simp [hf.ne hx.symm]) (by simp)] at h
    simpa using h

/-- Real reachable subspace of `(optoMechSLH ω G κ).toQuadratureSLH` when $\omega \neq 0,
G \neq 0, \kappa > 0$. -/
theorem reachableSubmodule_quad_optoMechSLH {ω G κ : ℝ} (hω : ω ≠ 0) (hG : G ≠ 0) (hκ : 0 < κ) :
    let P := (optoMechSLH ω G κ).toQuadratureSLH
    Matrix.reachableSubmodule (realSysA P) (realSysB P) =
      optoQuadReachCoord.map optoRealT.mulVecLin := by
  intro P
  rw [← (optoRealT_similarity ω G κ hκ.le).1]
  refine congrArg (Submodule.map optoRealT.mulVecLin) ?_
  let A := optoQuadAbar ω G κ; let B := optoQuadBbar κ
  have hinv : ∀ z ∈ optoQuadReachCoord, A *ᵥ z ∈ optoQuadReachCoord := fun z hz i ↦ by
    fin_cases i <;> simp [A, optoQuadAbar_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_two, hz 0, hz 1]
  refine le_antisymm ?_ fun z hz ↦ ?_
  · rw [Matrix.reachableSubmodule_def]; refine iSup_le fun k ↦ ?_; rintro _ ⟨u, rfl⟩
    change (A ^ k * B) *ᵥ u ∈ optoQuadReachCoord
    induction k with
    | zero =>
      rw [pow_zero, Matrix.one_mul]; intro i; fin_cases i <;>
        simp [B, optoQuadBbar_eq, Matrix.mulVec, dotProduct]
    | succ k ih => rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec]; exact hinv _ ih
  · rcases optoQuad_reach_base (ω := ω) hG hκ with ⟨hqc, hpc, hmp⟩
    have hqm : Pi.single (.inl (.inl 0)) (1 : ℝ) ∈ Matrix.reachableSubmodule A B := by
      have hm := Matrix.map_mulVecLin_reachableSubmodule_le A B ⟨_, hmp, rfl⟩
      have h1 : A *ᵥ Pi.single (.inl (.inl 1)) (1 : ℝ) =
          (-ω) • Pi.single (.inl (.inl 0)) (1 : ℝ) := by
        ext idx; rcases idx with (i | i) | (a | a) <;> (try fin_cases i) <;> (try fin_cases a) <;>
          simp [A, optoQuadAbar_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Fin.sum_univ_two]
      change A *ᵥ _ ∈ _ at hm; rw [h1] at hm
      have hqm' := Submodule.smul_mem _ (-ω)⁻¹ hm
      rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hω), one_smul] at hqm'
    have hz_eq : z = z (.inl (.inl 0)) • Pi.single (.inl (.inl 0)) 1 +
        z (.inl (.inl 1)) • Pi.single (.inl (.inl 1)) 1 +
        z (.inr (.inl 0)) • Pi.single (.inr (.inl 0)) 1 +
        z (.inr (.inr 0)) • Pi.single (.inr (.inr 0)) 1 := by
      ext idx; rcases idx with (i | i) | (a | a) <;> (try fin_cases i) <;> (try fin_cases a) <;>
        simp [hz 0, hz 1]
    rw [hz_eq]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ hqm) (Submodule.smul_mem _ _ hmp))
      (Submodule.smul_mem _ _ hqc)) (Submodule.smul_mem _ _ hpc)

/-- Real unobservable subspace of `(optoMechSLH ω G κ).toQuadratureSLH` when $\omega \neq 0,
G \neq 0, \kappa > 0$. -/
theorem unobservableSubmodule_quad_optoMechSLH {ω G κ : ℝ} (hω : ω ≠ 0) (hG : G ≠ 0) (hκ : 0 < κ) :
    let P := (optoMechSLH ω G κ).toQuadratureSLH
    Matrix.unobservableSubmodule (realSysA P) P.C =
      optoQuadUnobsCoord.map optoRealT.mulVecLin := by
  intro P
  rw [← (optoRealT_similarity ω G κ hκ.le).2.1]
  refine congrArg (Submodule.map optoRealT.mulVecLin) ?_
  let A := optoQuadAbar ω G κ; let C := optoQuadCbar κ
  have hsk : Real.sqrt κ ≠ 0 := Real.sqrt_ne_zero'.mpr hκ
  have hs2G : -2 * Real.sqrt 2 * G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))) hG
  ext z; rw [Matrix.mem_unobservableSubmodule_iff]
  refine ⟨fun hz ↦ ?_, fun hz k ↦ ?_⟩
  · rcases optoQuad_unobs_common hG hκ hz with ⟨_, hpc, hqp⟩
    have h2 : C *ᵥ (A *ᵥ (A *ᵥ z)) = 0 := by
      have := hz 2; rwa [pow_two, ← mulVec_mulVec, ← mulVec_mulVec] at this
    have hpm_eq : (C *ᵥ (A *ᵥ (A *ᵥ z))) (.inr 0) =
        Real.sqrt κ * (-2 * Real.sqrt 2 * G) * ω * z (.inl (.inr 0)) := by
      simp [A, C, optoQuadAbar_eq, optoQuadCbar_eq, optoQuadBbar_eq, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two, hqp, hpc]; ring
    have hpm : z (.inl (.inr 0)) = 0 :=
      (mul_eq_zero.mp (hpm_eq ▸ congrFun h2 (.inr 0))).resolve_left
        (mul_ne_zero (mul_ne_zero hsk hs2G) hω)
    refine ⟨fun i ↦ by fin_cases i <;> assumption, fun x ↦ ?_⟩
    rcases x with x | x <;> fin_cases x <;> assumption
  · have hpow : ∀ n : ℕ, (A ^ n *ᵥ z) ∈ optoQuadUnobsCoord := fun n ↦ by
      induction n with
      | zero => simpa using hz
      | succ n ih =>
        rw [pow_succ', ← mulVec_mulVec]; generalize hw : A ^ n *ᵥ z = w at ih ⊢
        refine ⟨fun i ↦ ?_, fun x ↦ ?_⟩
        · fin_cases i
          · simp [A, optoQuadAbar_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
              Fin.sum_univ_two, ih.1 1]
          · simp [A, optoQuadAbar_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
              Fin.sum_univ_two, ih.1 0]
        · rcases x with x | x <;> fin_cases x
          · simp [A, optoQuadAbar_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
              ih.2 (.inl 0)]
          · simp [A, optoQuadAbar_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
              Fin.sum_univ_two, ih.1 1, ih.2 (.inr 0)]
    rw [← mulVec_mulVec]; have hwk := hpow k; generalize hw : A ^ k *ᵥ z = w at hwk
    ext (i | i) <;> fin_cases i
    · simp [optoQuadCbar_eq, optoQuadBbar_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        hwk.2 (.inl 0)]
    · simp [optoQuadCbar_eq, optoQuadBbar_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        hwk.2 (.inr 0)]

/-- Under $\omega \neq 0, G \neq 0, \kappa > 0$, the decoherence-free subsystem of
`(optoMechSLH ω G κ).toQuadratureSLH` is trivial (`⊥`). -/
theorem decoherenceFreeSubmodule_optoMechSLH_eq_bot {ω G κ : ℝ} (hω : ω ≠ 0) (hG : G ≠ 0)
    (hκ : 0 < κ) :
    decoherenceFreeSubmodule (optoMechSLH ω G κ).toQuadratureSLH = ⊥ := by
  let P := (optoMechSLH ω G κ).toQuadratureSLH
  have hle : Matrix.unobservableSubmodule (realSysA P) P.C ≤
      Matrix.reachableSubmodule (realSysA P) (realSysB P) := by
    rw [unobservableSubmodule_quad_optoMechSLH hω hG hκ,
      reachableSubmodule_quad_optoMechSLH hω hG hκ]
    exact Submodule.map_mono fun _ h ↦ h.1
  rw [eq_bot_iff]; intro x hx
  rw [mem_decoherenceFreeSubmodule_iff, inf_of_le_right hle] at hx
  have hdot : x ⬝ᵥ x = 0 := hx.2 x hx.1
  rw [Submodule.mem_bot]; funext i; by_contra hxi
  exact (Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hxi⟩).ne' hdot

/-- When $\omega = 0, G \neq 0, \kappa > 0$, the decoherence-free subsystem of
`(optoMechSLH 0 G κ).toQuadratureSLH` is the image of $\{q_-, p_-\}$ (`optoQuadDfsCoordZero`). -/
theorem decoherenceFreeSubmodule_optoMechSLH_zero_omega {G κ : ℝ} (hG : G ≠ 0) (hκ : 0 < κ) :
    decoherenceFreeSubmodule (optoMechSLH 0 G κ).toQuadratureSLH =
      optoQuadDfsCoordZero.map optoRealT.mulVecLin := by
  let P := (optoMechSLH 0 G κ).toQuadratureSLH
  let A := optoQuadAbar 0 G κ; let B := optoQuadBbar κ; let C := optoQuadCbar κ
  have hR_eq := optoQuad_reach_zero_eq hG hκ
  have hN_eq := optoQuad_unobs_zero_eq hG hκ
  rcases optoRealT_similarity 0 G κ hκ.le with ⟨hRs, hNs, hOs⟩
  have heq : (optoRealEquiv.toLinearMap : (OptoKalmanIdx → ℝ) →ₗ[ℝ] Fin 3 ⊕ Fin 3 → ℝ) =
      optoRealT.mulVecLin := rfl
  have hDFS : decoherenceFreeSubmodule P =
      (Matrix.unobservableSubmodule A C ⊓
        dotOrthogonal (Matrix.reachableSubmodule A B ⊓ Matrix.unobservableSubmodule A C)).map
          optoRealT.mulVecLin := by
    dsimp only [P, A, B, C]
    rw [decoherenceFreeSubmodule_def, ← hNs, ← hRs, ← heq,
      ← Submodule.map_inf optoRealEquiv.toLinearMap optoRealEquiv.injective, heq, ← hOs, ← heq,
      ← Submodule.map_inf optoRealEquiv.toLinearMap optoRealEquiv.injective, heq]
  rw [hDFS, hR_eq, hN_eq]
  refine congrArg (Submodule.map optoRealT.mulVecLin) ?_
  ext z
  refine ⟨fun ⟨hzN, hzO⟩ ↦ ⟨?_, hzN.1, hzN.2⟩, fun hzD ↦ ⟨⟨hzD.2.1, hzD.2.2⟩, ?_⟩⟩
  · have hmem : Pi.single (.inl (.inl 1)) (1 : ℝ) ∈
        optoQuadReachCoordZero ⊓ optoQuadUnobsCoordZero :=
      ⟨⟨by simp, fun i ↦ by fin_cases i <;> simp⟩, ⟨by simp, fun x ↦ by rcases x with x | x <;>
        fin_cases x <;> simp⟩⟩
    simpa [dotProduct] using mem_dotOrthogonal_iff.mp hzO _ hmem
  · refine mem_dotOrthogonal_iff.mpr fun y ⟨hyR, hyN⟩ ↦ ?_
    simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, hyR.1, hyR.2 0, hyR.2 1, hzD.1,
      hzD.2.2 (.inl 0), hzD.2.2 (.inr 0)]

/-- When $\omega = 0, G \neq 0, \kappa > 0$, the decoherence-free subsystem of
`(optoMechSLH 0 G κ).toQuadratureSLH` has dimension `2`. -/
theorem finrank_decoherenceFreeSubmodule_optoMechSLH_zero_omega {G κ : ℝ} (hG : G ≠ 0)
    (hκ : 0 < κ) :
    Module.finrank ℝ (decoherenceFreeSubmodule (optoMechSLH 0 G κ).toQuadratureSLH) = 2 := by
  rw [decoherenceFreeSubmodule_optoMechSLH_zero_omega hG hκ,
    show optoQuadDfsCoordZero.map optoRealT.mulVecLin =
      optoQuadDfsCoordZero.map optoRealEquiv.toLinearMap from rfl,
    LinearEquiv.finrank_map_eq]
  let f : Fin 2 → OptoKalmanIdx := ![.inl (.inl 0), .inl (.inr 0)]
  have hf : Function.Injective f := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [f]
  refine (finrank_coord_span f hf optoQuadDfsCoordZero (fun b ↦ by
      fin_cases b <;> refine ⟨by simp [f], by simp [f], fun x ↦ by simp [f]⟩) fun z hz ↦
    ⟨![z (.inl (.inl 0)), z (.inl (.inr 0))], by
      ext idx; rcases idx with (i | i) | (a | a) <;> (try fin_cases i) <;> (try fin_cases a) <;>
        simp [f, hz.1, hz.2.1, hz.2.2 (.inl 0), hz.2.2 (.inr 0)]⟩).trans (Fintype.card_fin 2)

/-- Exact DFS dimension of `(optoMechSLH ω G κ).toQuadratureSLH` for all $\omega \in \mathbb{R}$,
$G \neq 0$, $\kappa > 0$: `2` at $\omega = 0$ and `0` when $\omega \neq 0$. -/
theorem finrank_decoherenceFreeSubmodule_optoMechSLH (ω G κ : ℝ) (hG : G ≠ 0) (hκ : 0 < κ) :
    Module.finrank ℝ (decoherenceFreeSubmodule (optoMechSLH ω G κ).toQuadratureSLH) =
      if ω = 0 then 2 else 0 := by
  by_cases hω : ω = 0
  · subst hω; simp [finrank_decoherenceFreeSubmodule_optoMechSLH_zero_omega hG hκ]
  · simp [hω, decoherenceFreeSubmodule_optoMechSLH_eq_bot hω hG hκ]

/-- Exact real quadrature observability rank of `(optoMechSLH ω G κ).toQuadratureSLH` for all
$\omega \in \mathbb{R}$, $G \neq 0$, $\kappa > 0$: `3` at $\omega = 0$ and `4` when
$\omega \neq 0$. -/
theorem observabilityRank_quad_optoMechSLH_all (ω G κ : ℝ) (hG : G ≠ 0) (hκ : 0 < κ) :
    let P := (optoMechSLH ω G κ).toQuadratureSLH
    Matrix.observabilityRank (realSysA P) P.C = if ω = 0 then 3 else 4 := by
  intro P
  have hsum := Matrix.finrank_unobservableSubmodule_add_observabilityRank (realSysA P) P.C
  simp only [Fintype.card_sum, Fintype.card_fin] at hsum
  by_cases hω : ω = 0
  · subst hω
    have hN : Matrix.unobservableSubmodule (realSysA P) P.C =
        optoQuadUnobsCoordZero.map optoRealEquiv.toLinearMap := by
      rw [← (optoRealT_similarity 0 G κ hκ.le).2.1, optoQuad_unobs_zero_eq hG hκ]; rfl
    have hdimN : Module.finrank ℝ (Matrix.unobservableSubmodule (realSysA P) P.C) = 3 := by
      rw [hN, LinearEquiv.finrank_map_eq]
      let f : Fin 3 → OptoKalmanIdx := ![.inl (.inl 0), .inl (.inl 1), .inl (.inr 0)]
      have hf : Function.Injective f := fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [f]
      refine (finrank_coord_span f hf optoQuadUnobsCoordZero (fun b ↦ by
          fin_cases b <;> refine ⟨by simp [f], fun x ↦ by simp [f]⟩) fun z hz ↦
        ⟨![z (.inl (.inl 0)), z (.inl (.inl 1)), z (.inl (.inr 0))], by
          ext idx
          rcases idx with (i | i) | (a | a) <;> (try fin_cases i) <;> (try fin_cases a) <;>
            simp [f, Fin.sum_univ_three, hz.1, hz.2 (.inl 0), hz.2 (.inr 0)]⟩).trans
        (Fintype.card_fin 3)
    simp; omega
  · have hdimN : Module.finrank ℝ (Matrix.unobservableSubmodule (realSysA P) P.C) = 2 := by
      rw [unobservableSubmodule_quad_optoMechSLH hω hG hκ,
        show optoQuadUnobsCoord.map optoRealT.mulVecLin =
          optoQuadUnobsCoord.map optoRealEquiv.toLinearMap from rfl,
        LinearEquiv.finrank_map_eq]
      let f : Fin 2 → OptoKalmanIdx := fun i ↦ .inl (.inl i)
      have hf : Function.Injective f := fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [f]
      refine (finrank_coord_span f hf optoQuadUnobsCoord (fun b ↦
          ⟨fun i ↦ by simp [f], fun x ↦ by simp [f]⟩) fun z hz ↦
        ⟨fun i ↦ z (.inl (.inl i)), by
          ext idx
          rcases idx with (i | i) | (a | a) <;> (try fin_cases i) <;> (try fin_cases a) <;>
            simp [f, hz.1 0, hz.1 1, hz.2 (.inl 0), hz.2 (.inr 0)]⟩).trans (Fintype.card_fin 2)
    simp [hω]; omega

end Papers.arxiv_2205_04080
