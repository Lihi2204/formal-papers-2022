module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rick Schieni, Chengwei Zhao, Michael
   Malisoff, Laurent Burlion, "Reference Governor Design in the Presence of Uncertain Polynomial
   Constraints", arXiv:2211.06310 (v1), https://arxiv.org/abs/2211.06310. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.RobustOutputSet
public import Papers.arxiv_2211_06310.KroneckerMonomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum

/-!
# Lifted Polynomial State Dynamics and Reference-Trajectory Augmentation

This module formalizes the augmented plant-reference dynamics, inductive monomial propagation
matrices, extended state representation, Schur stability, and nonzero reference equilibrium shift
from Sections 2.2 and 3.1 of Schieni, Zhao, Malisoff, and Burlion (arXiv:2211.06310v1).

## Main declarations

- `Papers.arxiv_2211_06310.plantTraj`, `Papers.arxiv_2211_06310.virtualRef`,
  `Papers.arxiv_2211_06310.augVec`, `Papers.arxiv_2211_06310.phi11`,
  `Papers.arxiv_2211_06310.phi10`,
  `Papers.arxiv_2211_06310.augVec_plantTraj_virtualRef_succ`,
  `Papers.arxiv_2211_06310.isSchurStable_phi11`:
  discrete-time plant dynamics, geometrically decaying virtual reference trajectory, augmented
  closed-loop dynamics, and Schur stability of `Φ_{1,1}`.
- `Papers.arxiv_2211_06310.phiCoeff`,
  `Papers.arxiv_2211_06310.monomialVec_linearStep_eq_sum`,
  `Papers.arxiv_2211_06310.phiDiagBlock`,
  `Papers.arxiv_2211_06310.phiDiagBlock_eq_symPowerMat`,
  `Papers.arxiv_2211_06310.phiCoeff_diag_mulVec_monomialVec`:
  inductive monomial propagation matrices `Φ_{j,i}`, homogeneous expansion of `(Φ₁₁ x_v + Φ₁₀ w)^j`,
  and identification of the diagonal block `Φ_{j,j}` with `symPowerMat Φ₁₁ j`.
- `Papers.arxiv_2211_06310.ExtIdx`, `Papers.arxiv_2211_06310.LowerExtIdx`,
  `Papers.arxiv_2211_06310.extState`, `Papers.arxiv_2211_06310.lowerExtState`,
  `Papers.arxiv_2211_06310.extStateMat`, `Papers.arxiv_2211_06310.extDistMat`,
  `Papers.arxiv_2211_06310.extState_linearStep`,
  `Papers.arxiv_2211_06310.isSchurStable_extStateMat`:
  lifted polynomial state `X_v = [x_v, x_v^2, ..., x_v^p]ᵀ`, its linear-in-extended-state update
  with multiplicative disturbance term `Φ_w (X_{-1,v} ⊗ W)`, and Schur stability of `Φ`.
- `Papers.arxiv_2211_06310.steadyStateEq`,
  `Papers.arxiv_2211_06310.mulVec_add_steadyStateEq_eq_self`,
  `Papers.arxiv_2211_06310.shiftedPlantTraj_succ`,
  `Papers.arxiv_2211_06310.shiftedPlantTraj_eq_plantTraj`:
  equilibrium shift `x̄ = (I - A)⁻¹ B r` reducing nonzero constant references `r` to the origin.

## Source correspondence

Formalizes Sections 2.2 and 3.1 of `Main.tex` (`arXiv:2211.06310v1`):
- Eq. (7): `plantTraj`.
- Eqs. (10)–(12): `virtualRef`, `augVec`, `phi11`, `phi10`,
  `augVec_plantTraj_virtualRef_succ`, `isSchurStable_phi11`.
- Eqs. (13)–(17): `phiCoeff`, `monomialVec_linearStep_eq_sum`, `phiDiagBlock_eq_symPowerMat`.
- Eqs. (18)–(20): `ExtIdx`, `LowerExtIdx`, `extState`,
  `lowerExtState`, `extStateMat`, `extDistMat`, `extState_linearStep`, `isSchurStable_extStateMat`.
- Nonzero constant reference equilibrium shift (`Main.tex`, Section 3.1): `steadyStateEq`,
  `mulVec_add_steadyStateEq_eq_self`, `shiftedPlantTraj_succ`, `shiftedPlantTraj_eq_plantTraj`.
-/

public section

namespace Papers.arxiv_2211_06310

open scoped Matrix Kronecker

/-! ### Plant and virtual reference augmented dynamics -/

section AugmentedPlant

/-- Recursive state trajectory `x(k)` of the discrete-time linear plant
`x(k + 1) = A x(k) + B v(k) + B_w w(k)` initialized at `x(0) = x₀`. -/
def plantTraj {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (x₀ : Fin n_x → ℝ)
    (v : ℕ → Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ) : ℕ → Fin n_x → ℝ
  | 0 => x₀
  | k + 1 => A *ᵥ plantTraj A B Bw x₀ v w k + B *ᵥ v k + Bw *ᵥ w k

/-- Initial value of `plantTraj` at `k = 0`. -/
@[simp]
theorem plantTraj_zero {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (x₀ : Fin n_x → ℝ)
    (v : ℕ → Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ) :
    plantTraj A B Bw x₀ v w 0 = x₀ := by
  simp [plantTraj]

/-- One-step recursion for `plantTraj`. -/
@[simp]
theorem plantTraj_succ {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (x₀ : Fin n_x → ℝ)
    (v : ℕ → Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ) (k : ℕ) :
    plantTraj A B Bw x₀ v w (k + 1) =
      A *ᵥ plantTraj A B Bw x₀ v w k + B *ᵥ v k + Bw *ᵥ w k := by
  simp [plantTraj]

/-- Virtual reference trajectory `v₀(k) = β^k • v₀` decaying geometrically toward `0`. -/
def virtualRef {n_v : ℕ} (β : ℝ) (v₀ : Fin n_v → ℝ) (k : ℕ) : Fin n_v → ℝ :=
  (β ^ k) • v₀

/-- Definitional unfolding of `virtualRef`. -/
theorem virtualRef_def {n_v : ℕ} (β : ℝ) (v₀ : Fin n_v → ℝ) :
    virtualRef β v₀ = fun k ↦ (β ^ k) • v₀ := by
  funext k; simp [virtualRef]

/-- Componentwise evaluation of `virtualRef`. -/
@[simp]
theorem virtualRef_apply {n_v : ℕ} (β : ℝ) (v₀ : Fin n_v → ℝ) (k : ℕ) (i : Fin n_v) :
    virtualRef β v₀ k i = β ^ k * v₀ i := by
  simp [virtualRef]

/-- Initial value `v₀(0) = v₀` of the virtual reference trajectory. -/
@[simp]
theorem virtualRef_zero {n_v : ℕ} (β : ℝ) (v₀ : Fin n_v → ℝ) :
    virtualRef β v₀ 0 = v₀ := by
  ext i; simp

/-- One-step geometric decay `v₀(k + 1) = β • v₀(k)` of the virtual reference trajectory. -/
theorem virtualRef_succ {n_v : ℕ} (β : ℝ) (v₀ : Fin n_v → ℝ) (k : ℕ) :
    virtualRef β v₀ (k + 1) = β • virtualRef β v₀ k := by
  ext i
  simp [pow_succ', mul_assoc]

/-- Augmented state-reference vector `x_v = [xᵀ, vᵀ]ᵀ` indexed by `n_x ⊕ n_v`. -/
def augVec {n_x n_v R : Type*} (x : n_x → R) (v : n_v → R) : n_x ⊕ n_v → R :=
  Sum.elim x v

/-- Definitional unfolding of `augVec`. -/
theorem augVec_def {n_x n_v R : Type*} (x : n_x → R) (v : n_v → R) :
    augVec x v = Sum.elim x v := by
  funext i; simp [augVec]

/-- Left-block projection `(augVec x v) (Sum.inl i) = x i`. -/
@[simp]
theorem augVec_inl {n_x n_v R : Type*} (x : n_x → R) (v : n_v → R) (i : n_x) :
    augVec x v (Sum.inl i) = x i := by
  simp [augVec]

/-- Right-block projection `(augVec x v) (Sum.inr j) = v j`. -/
@[simp]
theorem augVec_inr {n_x n_v R : Type*} (x : n_x → R) (v : n_v → R) (j : n_v) :
    augVec x v (Sum.inr j) = v j := by
  simp [augVec]

/-- Augmented closed-loop state matrix `Φ_{1,1} = [[A, B], [0, β I_{n_v}]]`. -/
def phi11 {n_x n_v : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_v) ℝ) (β : ℝ) :
    Matrix (Fin n_x ⊕ Fin n_v) (Fin n_x ⊕ Fin n_v) ℝ :=
  Matrix.fromBlocks A B 0 (β • (1 : Matrix (Fin n_v) (Fin n_v) ℝ))

/-- Definitional unfolding of `phi11`. -/
theorem phi11_def {n_x n_v : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_v) ℝ) (β : ℝ) :
    phi11 A B β = Matrix.fromBlocks A B 0 (β • (1 : Matrix (Fin n_v) (Fin n_v) ℝ)) := by
  ext i j; simp [phi11]

/-- Entrywise evaluation of `phi11`. -/
@[simp]
theorem phi11_apply {n_x n_v : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_v) ℝ) (β : ℝ)
    (i j : Fin n_x ⊕ Fin n_v) :
    phi11 A B β i j =
      Matrix.fromBlocks A B 0 (β • (1 : Matrix (Fin n_v) (Fin n_v) ℝ)) i j := by
  simp [phi11]

/-- Augmented disturbance input matrix `Φ_{1,0} = [B_wᵀ, 0ᵀ]ᵀ`. -/
def phi10 {n_x n_v n_w : ℕ} (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) :
    Matrix (Fin n_x ⊕ Fin n_v) (Fin n_w) ℝ :=
  Matrix.of fun i j ↦ Sum.casesOn i (fun a ↦ Bw a j) (fun _ ↦ 0)

/-- Definitional unfolding of `phi10`. -/
theorem phi10_def {n_x n_v n_w : ℕ} (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) :
    phi10 (n_v := n_v) Bw =
      Matrix.of fun i j ↦ Sum.casesOn i (fun a ↦ Bw a j) (fun _ ↦ 0) := by
  ext i j; simp [phi10]

/-- Top-block entry evaluation of `phi10`. -/
@[simp]
theorem phi10_apply_inl {n_x n_v n_w : ℕ} (Bw : Matrix (Fin n_x) (Fin n_w) ℝ)
    (a : Fin n_x) (j : Fin n_w) :
    phi10 (n_v := n_v) Bw (Sum.inl a) j = Bw a j := by
  simp [phi10]

/-- Bottom-block entry evaluation of `phi10`. -/
@[simp]
theorem phi10_apply_inr {n_x n_v n_w : ℕ} (Bw : Matrix (Fin n_x) (Fin n_w) ℝ)
    (b : Fin n_v) (j : Fin n_w) :
    phi10 (n_v := n_v) Bw (Sum.inr b) j = 0 := by
  simp [phi10]

/-- One-step augmented dynamics `x_v(k + 1) = Φ_{1,1} x_v(k) + Φ_{1,0} w(k)` along the
virtual reference `v₀(k) = β^k • v₀`. -/
theorem augVec_plantTraj_virtualRef_succ {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (x₀ : Fin n_x → ℝ) (β : ℝ)
    (v₀ : Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ) (k : ℕ) :
    augVec (plantTraj A B Bw x₀ (virtualRef β v₀) w (k + 1)) (virtualRef β v₀ (k + 1)) =
      phi11 A B β *ᵥ
          augVec (plantTraj A B Bw x₀ (virtualRef β v₀) w k) (virtualRef β v₀ k) +
        phi10 Bw *ᵥ w k := by
  ext i
  cases i with
  | inl a =>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]
  | inr b =>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, pow_succ', mul_assoc,
        Matrix.one_apply]

/-- If `A` is Schur stable and `|β| < 1`, then the upper block-triangular augmented matrix
`Φ_{1,1}` is Schur stable. -/
theorem isSchurStable_phi11 {n_x n_v : ℕ} {A : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hA : A.IsSchurStable) (B : Matrix (Fin n_x) (Fin n_v) ℝ) {β : ℝ} (hβ : |β| < 1) :
    (phi11 A B β).IsSchurStable :=
  hA.fromBlocks_upper (Matrix.isSchurStable_smul_one hβ)

end AugmentedPlant

/-! ### Inductive monomial propagation matrices -/

section MonomialPropagation

private lemma kronVec_sum_right {R l n ι : Type*} [Semiring R]
    (u : l → R) (s : Finset ι) (f : ι → n → R) :
    kronVec u (∑ i ∈ s, f i) = ∑ i ∈ s, kronVec u (f i) := by
  ext p
  simp [kronVec_apply, Finset.sum_apply, Finset.mul_sum]

private lemma assocKronMat_transpose_mulVec {α β γ R : Type*} [CommSemiring R]
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (u : α → R) (v : β → R) (w : γ → R) :
    (assocKronMat α β γ R)ᵀ *ᵥ kronVec (kronVec u v) w = kronVec u (kronVec v w) := by
  ext ⟨a, b, c⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, assocKronMat_apply,
    ite_mul, one_mul, zero_mul, kronVec_apply]
  rw [Finset.sum_eq_single ((a, b), c)]
  · simp [mul_assoc]
  · intro p _ hp
    have hne : ¬((a, (b, c)) = (p.1.1, (p.1.2, p.2))) := by
      intro heq
      apply hp
      cases p with
      | mk p1 p2 =>
        cases p1 with
        | mk p11 p12 =>
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl⟩ := heq
          rfl
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private def reindexSymProd {ι κ R : Type*} {r : Type*} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (M : Matrix r (Sym ι a₁ × Sym κ b₁) R) :
    Matrix r (Sym ι a₂ × Sym κ b₂) R :=
  M.submatrix id fun p ↦
    (cast (congrArg (Sym ι) ha.symm) p.1, cast (congrArg (Sym κ) hb.symm) p.2)

private lemma reindexSymProd_mulVec {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    {r : Type*} {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (M : Matrix r (Sym ι a₁ × Sym κ b₁) R) (x : ι → R) (w : κ → R) :
    reindexSymProd ha hb M *ᵥ kronVec (monomialVec x a₂) (monomialVec w b₂) =
      M *ᵥ kronVec (monomialVec x a₁) (monomialVec w b₁) := by
  subst ha; subst hb; rfl

private lemma reindexSymProd_mulVec_const {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    {r : Type*} {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (M : Matrix r (Sym ι a₁ × Sym κ b₁) R) (v : Sym ι a₂ → R) :
    reindexSymProd ha hb M *ᵥ kronVec v (fun _ : Sym κ b₂ ↦ 1) =
      M *ᵥ kronVec (fun s ↦ v (cast (congrArg (Sym ι) ha) s)) (fun _ : Sym κ b₁ ↦ 1) := by
  subst ha; subst hb; rfl

private noncomputable def phiMulStep {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R] {j i : ℕ}
    (Φ₁₁ : Matrix ι ι R) (P : Matrix (Sym ι j) (Sym ι i × Sym κ (j - i)) R) :
    Matrix (Sym ι (j + 1)) (Sym ι (i + 1) × Sym κ (j - i)) R :=
  stepCompressMat ι R j * (Φ₁₁ ⊗ₖ P) *
    (assocKronMat ι (Sym ι i) (Sym κ (j - i)) R)ᵀ *
    (stepExpandMat ι R i ⊗ₖ (1 : Matrix (Sym κ (j - i)) (Sym κ (j - i)) R))

private noncomputable def phiDistStep {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R] {j i : ℕ}
    (Φ₁₀ : Matrix ι κ R) (P : Matrix (Sym ι j) (Sym ι i × Sym κ (j - i)) R) :
    Matrix (Sym ι (j + 1)) (Sym ι i × Sym κ ((j - i) + 1)) R :=
  stepCompressMat ι R j * (Φ₁₀ ⊗ₖ P) *
    commKronMat κ (Sym ι i) (Sym κ (j - i)) R *
    ((1 : Matrix (Sym ι i) (Sym ι i) R) ⊗ₖ stepExpandMat κ R (j - i))

/-- Inductive coefficient matrices `Φ_{j,i}` propagating `x_v^i ⊗ w^{j-i}` to `x_v^j(k + 1)`
in `x_v^j(k + 1) = ∑_{i=0}^j Φ_{j,i} (x_v^i(k) ⊗ w^{j-i}(k))`. -/
noncomputable def phiCoeff {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) :
    (j i : ℕ) → Matrix (Sym ι j) (Sym ι i × Sym κ (j - i)) R
  | 0, 0 => Matrix.of fun _ _ ↦ 1
  | 0, _ + 1 => 0
  | j + 1, i =>
      (if h1 : 1 ≤ i then
        have ha : (i - 1) + 1 = i := Nat.sub_add_cancel h1
        have hb : j - (i - 1) = (j + 1) - i := by omega
        reindexSymProd ha hb (phiMulStep Φ₁₁ (phiCoeff Φ₁₁ Φ₁₀ j (i - 1)))
      else 0) +
      (if h2 : i ≤ j then
        have hb : (j - i) + 1 = (j + 1) - i := (Nat.sub_add_comm h2).symm
        reindexSymProd rfl hb (phiDistStep Φ₁₀ (phiCoeff Φ₁₁ Φ₁₀ j i))
      else 0)

/-- Base case `(j, i) = (0, 0)` of `phiCoeff`. -/
theorem phiCoeff_zero_zero {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) :
    phiCoeff Φ₁₁ Φ₁₀ 0 0 = Matrix.of fun _ _ ↦ 1 := by
  ext s p; simp [phiCoeff]

/-- Base case `j = 0, i > 0` of `phiCoeff`. -/
theorem phiCoeff_zero_succ {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) (i : ℕ) :
    phiCoeff Φ₁₁ Φ₁₀ 0 (i + 1) = 0 := by
  ext s p; simp [phiCoeff]

private lemma phiMulStep_mulVec {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R] {j i : ℕ}
    (Φ₁₁ : Matrix ι ι R) (P : Matrix (Sym ι j) (Sym ι i × Sym κ (j - i)) R)
    (x_v : ι → R) (w : κ → R) :
    phiMulStep Φ₁₁ P *ᵥ kronVec (monomialVec x_v (i + 1)) (monomialVec w (j - i)) =
      stepCompressMat ι R j *ᵥ
        kronVec (Φ₁₁ *ᵥ x_v) (P *ᵥ kronVec (monomialVec x_v i) (monomialVec w (j - i))) := by
  rw [phiMulStep, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_kronVec, stepExpandMat_mulVec_monomialVec, Matrix.one_mulVec,
    assocKronMat_transpose_mulVec, kronecker_mulVec_kronVec]

private lemma phiDistStep_mulVec {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R] {j i : ℕ}
    (Φ₁₀ : Matrix ι κ R) (P : Matrix (Sym ι j) (Sym ι i × Sym κ (j - i)) R)
    (x_v : ι → R) (w : κ → R) :
    phiDistStep Φ₁₀ P *ᵥ kronVec (monomialVec x_v i) (monomialVec w ((j - i) + 1)) =
      stepCompressMat ι R j *ᵥ
        kronVec (Φ₁₀ *ᵥ w) (P *ᵥ kronVec (monomialVec x_v i) (monomialVec w (j - i))) := by
  rw [phiDistStep, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_kronVec, Matrix.one_mulVec, stepExpandMat_mulVec_monomialVec,
    commKronMat_mulVec, kronecker_mulVec_kronVec]

/-- Degree-`j` monomial propagation law (Eq. (13)):
`(Φ₁₁ *ᵥ x_v + Φ₁₀ *ᵥ w)^j = ∑_{i=0}^j Φ_{j,i} *ᵥ (x_v^i ⊗ w^{j-i})`. -/
theorem monomialVec_linearStep_eq_sum {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) (x_v : ι → R) (w : κ → R) (j : ℕ) :
    monomialVec (Φ₁₁ *ᵥ x_v + Φ₁₀ *ᵥ w) j =
      ∑ i ∈ Finset.range (j + 1),
        phiCoeff Φ₁₁ Φ₁₀ j i *ᵥ kronVec (monomialVec x_v i) (monomialVec w (j - i)) := by
  induction j with
  | zero =>
      ext s
      rw [Finset.range_one, Finset.sum_singleton, phiCoeff_zero_zero]
      have hs : s = Sym.nil := Sym.eq_nil_of_card_zero s
      subst hs
      have huniq : ∀ p : Sym ι 0 × Sym κ 0, p = (Sym.nil, Sym.nil) := by
        rintro ⟨p₁, p₂⟩
        exact Prod.ext (Sym.eq_nil_of_card_zero p₁) (Sym.eq_nil_of_card_zero p₂)
      simp only [monomialVec_zero, Pi.one_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        one_mul]
      rw [Finset.sum_eq_single (Sym.nil, Sym.nil)]
      · simp
      · intro p _ hp; exact (hp (huniq p)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
  | succ j ih =>
      have hstep :
          monomialVec (Φ₁₁ *ᵥ x_v + Φ₁₀ *ᵥ w) (j + 1) =
            (∑ i ∈ Finset.range (j + 1),
              phiMulStep Φ₁₁ (phiCoeff Φ₁₁ Φ₁₀ j i) *ᵥ
                kronVec (monomialVec x_v (i + 1)) (monomialVec w (j - i))) +
            (∑ i ∈ Finset.range (j + 1),
              phiDistStep Φ₁₀ (phiCoeff Φ₁₁ Φ₁₀ j i) *ᵥ
                kronVec (monomialVec x_v i) (monomialVec w ((j - i) + 1))) := by
        rw [← stepCompressMat_mulVec_kronVec (Φ₁₁ *ᵥ x_v + Φ₁₀ *ᵥ w) j,
          kronVec_add_left, ih, kronVec_sum_right, kronVec_sum_right,
          Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [phiMulStep_mulVec]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [phiDistStep_mulVec]
      rw [hstep]
      have hsum1 :
          (∑ i ∈ Finset.range (j + 1),
            phiMulStep Φ₁₁ (phiCoeff Φ₁₁ Φ₁₀ j i) *ᵥ
              kronVec (monomialVec x_v (i + 1)) (monomialVec w (j - i))) =
          ∑ i ∈ Finset.range (j + 2),
            (if h1 : 1 ≤ i then
              reindexSymProd (Nat.sub_add_cancel h1) (by omega)
                (phiMulStep Φ₁₁ (phiCoeff Φ₁₁ Φ₁₀ j (i - 1)))
            else 0) *ᵥ kronVec (monomialVec x_v i) (monomialVec w ((j + 1) - i)) := by
        symm
        rw [Finset.sum_range_succ']
        have h0 : ¬(1 ≤ 0) := Nat.not_succ_le_zero 0
        rw [dite_eq_right_of_eq_false (eq_false h0), Matrix.zero_mulVec, add_zero]
        symm
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
        rw [dite_eq_left_of_eq_true (eq_true h1), reindexSymProd_mulVec]
        rfl
      have hsum2 :
          (∑ i ∈ Finset.range (j + 1),
            phiDistStep Φ₁₀ (phiCoeff Φ₁₁ Φ₁₀ j i) *ᵥ
              kronVec (monomialVec x_v i) (monomialVec w ((j - i) + 1))) =
          ∑ i ∈ Finset.range (j + 2),
            (if h2 : i ≤ j then
              reindexSymProd rfl (Nat.sub_add_comm h2).symm
                (phiDistStep Φ₁₀ (phiCoeff Φ₁₁ Φ₁₀ j i))
            else 0) *ᵥ kronVec (monomialVec x_v i) (monomialVec w ((j + 1) - i)) := by
        symm
        rw [Finset.sum_range_succ]
        have hnot : ¬(j + 1 ≤ j) := Nat.not_succ_le_self j
        rw [dite_eq_right_of_eq_false (eq_false hnot), Matrix.zero_mulVec, add_zero]
        symm
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have h2 : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [dite_eq_left_of_eq_true (eq_true h2), reindexSymProd_mulVec]
      rw [hsum1, hsum2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Matrix.add_mulVec]
      simp [phiCoeff]

/-- Canonical element of `Sym κ (j - j)`. -/
def nilSymSub {κ : Type*} (j : ℕ) : Sym κ (j - j) :=
  cast (congrArg (Sym κ) (Nat.sub_self j).symm) Sym.nil

private lemma eq_nilSymSub {κ : Type*} (j : ℕ) (q : Sym κ (j - j)) : q = nilSymSub j := by
  have hsub : Subsingleton (Sym κ (j - j)) := by
    have h0 : j - j = 0 := Nat.sub_self j
    rw [h0]
    infer_instance
  exact Subsingleton.elim q (nilSymSub j)

/-- Diagonal coefficient block `Φ_{j,j}` reindexed onto `Sym ι j`. -/
noncomputable def phiDiagBlock {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) (j : ℕ) :
    Matrix (Sym ι j) (Sym ι j) R :=
  Matrix.of fun s₁ s₂ ↦ phiCoeff Φ₁₁ Φ₁₀ j j s₁ (s₂, nilSymSub j)

/-- Definitional unfolding of `phiDiagBlock`. -/
theorem phiDiagBlock_def {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) (j : ℕ) :
    phiDiagBlock Φ₁₁ Φ₁₀ j =
      Matrix.of fun s₁ s₂ ↦ phiCoeff Φ₁₁ Φ₁₀ j j s₁ (s₂, nilSymSub j) := by
  ext s₁ s₂; simp [phiDiagBlock]

/-- Entrywise evaluation of `phiDiagBlock`. -/
@[simp]
theorem phiDiagBlock_apply {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) (j : ℕ) (s₁ s₂ : Sym ι j) :
    phiDiagBlock Φ₁₁ Φ₁₀ j s₁ s₂ = phiCoeff Φ₁₁ Φ₁₀ j j s₁ (s₂, nilSymSub j) := by
  simp [phiDiagBlock]

private lemma phiDiagBlock_mulVec_eq {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) (j : ℕ) (v : Sym ι j → R) :
    phiDiagBlock Φ₁₁ Φ₁₀ j *ᵥ v =
      phiCoeff Φ₁₁ Φ₁₀ j j *ᵥ kronVec v (fun _ : Sym κ (j - j) ↦ 1) := by
  ext s₁
  simp only [Matrix.mulVec, dotProduct, phiDiagBlock_apply, kronVec_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  rw [Finset.sum_eq_single (nilSymSub j)]
  · simp
  · intro q _ hq
    exact (hq (eq_nilSymSub j q)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma compressMat_mul_entry {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (p : ℕ) (M : Matrix (Fin p → ι) κ R) (s : Sym ι p) (t : κ) :
    (compressMat ι R p * M) s t = M (repSym ι p s) t := by
  simp [Matrix.mul_apply]

private lemma stepCompressMat_mul_entry {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (j : ℕ) (M : Matrix (ι × Sym ι j) κ R) (s : Sym ι (j + 1)) (t : κ) :
    (stepCompressMat ι R j * M) s t = M (stepRepSym ι j s) t := by
  simp [Matrix.mul_apply]

private lemma exists_perm_of_toSym_eq' {ι : Type*} {p : ℕ}
    {f₁ f₂ : Fin p → ι} (h : toSym f₁ = toSym f₂) :
    ∃ σ : Equiv.Perm (Fin p), f₂ = f₁ ∘ σ := by
  classical
  have hmult : (List.ofFn f₁ : Multiset ι) = (List.ofFn f₂ : Multiset ι) := by
    have hc := congrArg (fun s : Sym ι p ↦ (s : Multiset ι)) h
    rw [coe_toSym, coe_toSym] at hc
    exact hc
  have hcard : ∀ x : ι,
      Fintype.card { k : Fin p // f₂ k = x } = Fintype.card { k : Fin p // f₁ k = x } := by
    intro x
    have hc := congrArg (Multiset.count x) hmult
    have hcount : ∀ f : Fin p → ι,
        Multiset.count x (List.ofFn f : Multiset ι) = Fintype.card { k : Fin p // f k = x } := by
      intro f; rw [Multiset.coe_count, List.count_ofFn]; simp [Fintype.card_subtype]
    rw [hcount f₁, hcount f₂] at hc
    exact hc.symm
  let σ : Equiv.Perm (Fin p) :=
    Equiv.ofFiberEquiv (fun x ↦ Fintype.equivOfCardEq (hcard x))
  refine ⟨σ, funext fun k ↦ ?_⟩
  exact (Equiv.ofFiberEquiv_map (fun x ↦ Fintype.equivOfCardEq (hcard x)) k).symm

private lemma kronPowMat_mul_expandMat_congr' {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (B : Matrix ι ι R) (p : ℕ) {f₁ f₂ : Fin p → ι}
    (hf : toSym f₁ = toSym f₂) (s : Sym ι p) :
    (kronPowMat B p * expandMat ι R p) f₁ s = (kronPowMat B p * expandMat ι R p) f₂ s := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_toSym_eq' hf
  simp only [Matrix.mul_apply, kronPowMat_apply, expandMat_apply]
  let e : (Fin p → ι) ≃ (Fin p → ι) :=
    { toFun := fun g ↦ g ∘ σ
      invFun := fun g ↦ g ∘ σ.symm
      left_inv := fun g ↦ funext fun k ↦ by simp
      right_inv := fun g ↦ funext fun k ↦ by simp }
  refine Fintype.sum_equiv e _ _ fun g ↦ ?_
  have hsym : toSym (e g) = toSym g := toSym_comp_perm g σ
  have hprod : (∏ k : Fin p, B (f₁ k) (g k)) =
      ∏ k : Fin p, B ((f₁ ∘ σ) k) (e g k) :=
    (Fintype.prod_equiv σ (fun k ↦ B ((f₁ ∘ σ) k) (e g k))
      (fun k ↦ B (f₁ k) (g k)) fun _ ↦ rfl).symm
  rw [hsym, hprod]

private lemma step_symPowerMat_eq_symPowerMat_succ {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (Φ₁₁ : Matrix ι ι R) (j : ℕ) :
    stepCompressMat ι R j * (Φ₁₁ ⊗ₖ symPowerMat Φ₁₁ j) * stepExpandMat ι R j =
      symPowerMat Φ₁₁ (j + 1) := by
  ext s₁ s₂
  rw [Matrix.mul_assoc, stepCompressMat_mul_entry]
  rcases hrep : stepRepSym ι j s₁ with ⟨a₁, t₁⟩
  have hcons : a₁ ::ₛ t₁ = s₁ := by
    have := stepRepSym_cons ι j s₁
    rw [hrep] at this
    exact this
  set g₁ : Fin j → ι := repSym ι j t₁
  have hg₁ : toSym g₁ = t₁ := toSym_repSym ι j t₁
  have hsym_eq : toSym (Fin.cons a₁ g₁ : Fin (j + 1) → ι) = s₁ := by
    rw [toSym_cons, hg₁, hcons]
  have hrhs :
      symPowerMat Φ₁₁ (j + 1) s₁ s₂ =
        (kronPowMat Φ₁₁ (j + 1) * expandMat ι R (j + 1))
          (Fin.cons a₁ g₁ : Fin (j + 1) → ι) s₂ := by
    rw [symPowerMat_def, Matrix.mul_assoc, compressMat_mul_entry]
    exact kronPowMat_mul_expandMat_congr' Φ₁₁ (j + 1)
      ((toSym_repSym ι (j + 1) s₁).trans hsym_eq.symm) s₂
  rw [hrhs]
  have hlhs :
      ((Φ₁₁ ⊗ₖ symPowerMat Φ₁₁ j) * stepExpandMat ι R j) (a₁, t₁) s₂ =
        ∑ a : ι, ∑ g : Fin j → ι,
          Φ₁₁ a₁ a * kronPowMat Φ₁₁ j g₁ g *
            (if toSym (Fin.cons a g : Fin (j + 1) → ι) = s₂ then 1 else 0) := by
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hrow_sym : ∀ t : Sym ι j,
        symPowerMat Φ₁₁ j t₁ t = (kronPowMat Φ₁₁ j * expandMat ι R j) g₁ t := by
      intro t
      rw [symPowerMat_def, Matrix.mul_assoc, compressMat_mul_entry]
    simp_rw [hrow_sym, Matrix.mul_apply, expandMat_apply, stepExpandMat_apply]
    calc
      ∑ t : Sym ι j,
          (Φ₁₁ a₁ a * ∑ g : Fin j → ι,
            kronPowMat Φ₁₁ j g₁ g * (if toSym g = t then 1 else 0)) *
            (if a ::ₛ t = s₂ then 1 else 0)
          = ∑ t : Sym ι j, ∑ g : Fin j → ι,
              Φ₁₁ a₁ a * kronPowMat Φ₁₁ j g₁ g *
                ((if toSym g = t then 1 else 0) * (if a ::ₛ t = s₂ then 1 else 0)) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun g _ ↦ by ring
      _ = ∑ g : Fin j → ι, ∑ t : Sym ι j,
              Φ₁₁ a₁ a * kronPowMat Φ₁₁ j g₁ g *
                ((if toSym g = t then 1 else 0) * (if a ::ₛ t = s₂ then 1 else 0)) :=
            Finset.sum_comm
      _ = ∑ g : Fin j → ι,
              Φ₁₁ a₁ a * kronPowMat Φ₁₁ j g₁ g *
                (if toSym (Fin.cons a g : Fin (j + 1) → ι) = s₂ then 1 else 0) := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [Finset.sum_eq_single (toSym g)]
            · simp [toSym_cons]
            · intro t _ ht; simp [ht.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hlhs, Matrix.mul_apply]
  let eCons : (ι × (Fin j → ι)) ≃ (Fin (j + 1) → ι) :=
    Fin.consEquiv fun _ : Fin (j + 1) ↦ ι
  rw [← Fintype.sum_prod_type (f := fun p : ι × (Fin j → ι) ↦
    Φ₁₁ a₁ p.1 * kronPowMat Φ₁₁ j g₁ p.2 *
      (if toSym (Fin.cons p.1 p.2 : Fin (j + 1) → ι) = s₂ then 1 else 0))]
  refine Fintype.sum_equiv eCons
    (fun p : ι × (Fin j → ι) ↦
      Φ₁₁ a₁ p.1 * kronPowMat Φ₁₁ j g₁ p.2 *
        (if toSym (Fin.cons p.1 p.2 : Fin (j + 1) → ι) = s₂ then 1 else 0))
    (fun f : Fin (j + 1) → ι ↦
      kronPowMat Φ₁₁ (j + 1) (Fin.cons a₁ g₁ : Fin (j + 1) → ι) f *
        expandMat ι R (j + 1) f s₂)
    fun ⟨a, g⟩ ↦ ?_
  have hkron :
      kronPowMat Φ₁₁ (j + 1) (Fin.cons a₁ g₁ : Fin (j + 1) → ι) (eCons (a, g)) =
        Φ₁₁ a₁ a * kronPowMat Φ₁₁ j g₁ g := by
    simp [eCons, kronPowMat_apply, Fin.prod_univ_succ]
  rw [hkron, expandMat_apply]
  rfl

/-- The diagonal coefficient block `Φ_{j,j}` (reindexed onto `Sym ι j`) coincides with the
induced symmetric matrix power `symPowerMat Φ₁₁ j`. -/
theorem phiDiagBlock_eq_symPowerMat {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) (j : ℕ) :
    phiDiagBlock Φ₁₁ Φ₁₀ j = symPowerMat Φ₁₁ j := by
  induction j with
  | zero =>
      ext s₁ s₂
      have hs₁ : s₁ = Sym.nil := Sym.eq_nil_of_card_zero s₁
      have hs₂ : s₂ = Sym.nil := Sym.eq_nil_of_card_zero s₂
      subst hs₁; subst hs₂
      have hsym0 : symPowerMat Φ₁₁ 0 = 1 := by
        rw [symPowerMat_def, kronPowMat_zero Φ₁₁, Matrix.mul_one, compressMat_mul_expandMat]
      rw [hsym0]
      simp [phiDiagBlock_apply, phiCoeff_zero_zero]
  | succ j ih =>
      rw [← step_symPowerMat_eq_symPowerMat_succ Φ₁₁ j]
      refine Matrix.ext_of_mulVec_single fun s₂ ↦ ?_
      have hmul : ∀ v : Sym ι (j + 1) → R,
          phiDiagBlock Φ₁₁ Φ₁₀ (j + 1) *ᵥ v =
            (stepCompressMat ι R j * (Φ₁₁ ⊗ₖ symPowerMat Φ₁₁ j) * stepExpandMat ι R j) *ᵥ v := by
        intro v
        rw [phiDiagBlock_mulVec_eq]
        have hcoeff :
            phiCoeff Φ₁₁ Φ₁₀ (j + 1) (j + 1) =
              reindexSymProd (Nat.add_sub_cancel (j + 1) 1) (by omega)
                (phiMulStep Φ₁₁ (phiCoeff Φ₁₁ Φ₁₀ j j)) := by
          simp [phiCoeff]
        rw [hcoeff]
        have hreidx :
            reindexSymProd (Nat.add_sub_cancel (j + 1) 1) (by omega)
              (phiMulStep Φ₁₁ (phiCoeff Φ₁₁ Φ₁₀ j j)) *ᵥ
                kronVec v (fun _ : Sym κ ((j + 1) - (j + 1)) ↦ 1) =
              phiMulStep Φ₁₁ (phiCoeff Φ₁₁ Φ₁₀ j j) *ᵥ
                kronVec (fun s ↦ v (cast (congrArg (Sym ι) (Nat.add_sub_cancel (j + 1) 1)) s))
                  (fun _ : Sym κ (j - j) ↦ 1) :=
          reindexSymProd_mulVec_const (Nat.add_sub_cancel (j + 1) 1) (by omega)
            (phiMulStep Φ₁₁ (phiCoeff Φ₁₁ Φ₁₀ j j)) v
        have hv_cast :
            (fun s : Sym ι (j + 1) ↦
              v (cast (congrArg (Sym ι) (Nat.add_sub_cancel (j + 1) 1)) s)) = v := by
          ext s; rfl
        rw [hreidx, hv_cast, phiMulStep,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          kronecker_mulVec_kronVec, Matrix.one_mulVec]
        let u : ι × Sym ι j → R := stepExpandMat ι R j *ᵥ v
        have hstep :
            (Φ₁₁ ⊗ₖ phiCoeff Φ₁₁ Φ₁₀ j j) *ᵥ
              ((assocKronMat ι (Sym ι j) (Sym κ (j - j)) R)ᵀ *ᵥ
                kronVec u (fun _ : Sym κ (j - j) ↦ 1)) =
            (Φ₁₁ ⊗ₖ symPowerMat Φ₁₁ j) *ᵥ u := by
          ext ⟨a', s'⟩
          simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
            Matrix.transpose_apply, assocKronMat_apply, ite_mul, one_mul, zero_mul,
            kronVec_apply, mul_one, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hinner :
              (∑ b : Sym ι j, ∑ c : Sym κ (j - j),
                phiCoeff Φ₁₁ Φ₁₀ j j s' (b, c) *
                  ∑ x : (ι × Sym ι j) × Sym κ (j - j),
                    if (a, (b, c)) = (x.1.1, (x.1.2, x.2)) then u x.1 else 0) =
              (phiDiagBlock Φ₁₁ Φ₁₀ j *ᵥ fun b ↦ u (a, b)) s' := by
            simp only [Matrix.mulVec, dotProduct, phiDiagBlock_apply]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_eq_single (nilSymSub j)]
            · rw [Finset.sum_eq_single ((a, b), nilSymSub j)]
              · simp
              · intro x _ hx
                have hne : ¬((a, (b, nilSymSub j)) = (x.1.1, (x.1.2, x.2))) := by
                  intro heq
                  apply hx
                  cases x with
                  | mk x1 x2 =>
                    cases x1 with
                    | mk x11 x12 =>
                      simp only [Prod.mk.injEq] at heq
                      obtain ⟨rfl, rfl, rfl⟩ := heq
                      rfl
                simp [hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro c _ hc; exact (hc (eq_nilSymSub j c)).elim
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hcomm :
              (∑ b : Sym ι j, ∑ c : Sym κ (j - j),
                Φ₁₁ a' a * phiCoeff Φ₁₁ Φ₁₀ j j s' (b, c) *
                  ∑ x : ι, ∑ y : Sym ι j, ∑ z : Sym κ (j - j),
                    if (a, (b, c)) = (x, (y, z)) then u (x, y) else 0) =
              Φ₁₁ a' a *
                (∑ b : Sym ι j, ∑ c : Sym κ (j - j),
                  phiCoeff Φ₁₁ Φ₁₀ j j s' (b, c) *
                    ∑ x : (ι × Sym ι j) × Sym κ (j - j),
                      if (a, (b, c)) = (x.1.1, (x.1.2, x.2)) then u x.1 else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [← mul_assoc]
            congr 1
            simp only [Fintype.sum_prod_type]
          rw [hcomm, hinner, ih]
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        exact congrArg (stepCompressMat ι R j *ᵥ ·) hstep
      exact hmul (Pi.single s₂ 1)

/-- Action of the diagonal block `Φ_{j,j}` on `x_v^j ⊗ w^{j-j}` recovers
`symPowerMat Φ₁₁ j *ᵥ x_v^j`. -/
theorem phiCoeff_diag_mulVec_monomialVec {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) (x_v : ι → R) (w : κ → R) (j : ℕ) :
    phiCoeff Φ₁₁ Φ₁₀ j j *ᵥ kronVec (monomialVec x_v j) (monomialVec w (j - j)) =
      symPowerMat Φ₁₁ j *ᵥ monomialVec x_v j := by
  have hw0 : monomialVec w (j - j) = fun _ : Sym κ (j - j) ↦ 1 := by
    ext q
    rw [eq_nilSymSub j q, monomialVec_apply]
    have h0 : j - j = 0 := Nat.sub_self j
    have hnil : ((nilSymSub (κ := κ) j : Sym κ (j - j)) : Multiset κ) = 0 := by
      have : ∀ (n : ℕ) (hn : n = 0),
          ((cast (congrArg (Sym κ) hn.symm) Sym.nil : Sym κ n) : Multiset κ) = 0 := by
        intro n hn; subst hn; rfl
      exact this (j - j) h0
    rw [Sym.val_eq_coe, hnil, Multiset.map_zero, Multiset.prod_zero]
  rw [hw0, ← phiDiagBlock_mulVec_eq, phiDiagBlock_eq_symPowerMat]

/-- For every positive degree `j > 0`, the diagonal coefficient block `Φ_{j,j}` is Schur stable
whenever `Φ₁₁` is Schur stable. -/
theorem isSchurStable_phiDiagBlock {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Φ₁₁ : Matrix ι ι ℝ} (hΦ : Φ₁₁.IsSchurStable)
    (Φ₁₀ : Matrix ι κ ℝ) {j : ℕ} (hj : 0 < j) :
    (phiDiagBlock Φ₁₁ Φ₁₀ j).IsSchurStable := by
  rw [phiDiagBlock_eq_symPowerMat]
  exact IsSchurStable.symPowerMat hΦ hj

end MonomialPropagation

/-! ### Extended polynomial state dynamics and Schur stability -/

section ExtendedState

/-- Index type `(j : Fin p) × Sym ι (j.1 + 1)` for the lifted state vector
`X_v = [x_v, x_v^2, ..., x_v^p]ᵀ`. -/
abbrev ExtIdx (ι : Type*) (p : ℕ) := (j : Fin p) × Sym ι (j.1 + 1)

/-- Index type `(i : Fin p) × Sym ι i.1` for the lower-degree lifted state vector
`X_{-1,v} = [1, x_v, ..., x_v^{p-1}]ᵀ`. -/
abbrev LowerExtIdx (ι : Type*) (p : ℕ) := (i : Fin p) × Sym ι i.1

/-- Lifted polynomial state vector `X_v = [x_v, x_v^2, ..., x_v^p]ᵀ` of degree `p`. -/
def extState {ι R : Type*} [CommSemiring R] (x_v : ι → R) (p : ℕ) (idx : ExtIdx ι p) : R :=
  monomialVec x_v (idx.1.1 + 1) idx.2

/-- Definitional unfolding of `extState`. -/
theorem extState_def {ι R : Type*} [CommSemiring R] (x_v : ι → R) (p : ℕ) :
    extState x_v p = fun idx ↦ monomialVec x_v (idx.1.1 + 1) idx.2 := by
  funext idx; simp [extState]

/-- Componentwise evaluation of `extState`. -/
@[simp]
theorem extState_apply {ι R : Type*} [CommSemiring R] (x_v : ι → R) (p : ℕ)
    (idx : ExtIdx ι p) :
    extState x_v p idx = monomialVec x_v (idx.1.1 + 1) idx.2 := by
  simp [extState]

/-- Lower-degree lifted vector `X_{-1,v} = [1, x_v, ..., x_v^{p-1}]ᵀ` of degree `p - 1`. -/
def lowerExtState {ι R : Type*} [CommSemiring R] (x_v : ι → R) (p : ℕ)
    (idx : LowerExtIdx ι p) : R :=
  monomialVec x_v idx.1.1 idx.2

/-- Definitional unfolding of `lowerExtState`. -/
theorem lowerExtState_def {ι R : Type*} [CommSemiring R] (x_v : ι → R) (p : ℕ) :
    lowerExtState x_v p = fun idx ↦ monomialVec x_v idx.1.1 idx.2 := by
  funext idx; simp [lowerExtState]

/-- Componentwise evaluation of `lowerExtState`. -/
@[simp]
theorem lowerExtState_apply {ι R : Type*} [CommSemiring R] (x_v : ι → R) (p : ℕ)
    (idx : LowerExtIdx ι p) :
    lowerExtState x_v p idx = monomialVec x_v idx.1.1 idx.2 := by
  simp [lowerExtState]

/-- Block-diagonal state transition matrix `Φ = diag(Φ_{1,1}^1, ..., Φ_{1,1}^p)` for the
extended polynomial state `X_v = [x_v, x_v^2, ..., x_v^p]ᵀ`. -/
noncomputable def extStateMat {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) (p : ℕ) :
    Matrix (ExtIdx ι p) (ExtIdx ι p) R :=
  Matrix.blockDiagonal' fun j : Fin p ↦ phiDiagBlock Φ₁₁ Φ₁₀ (j.1 + 1)

/-- Definitional unfolding of `extStateMat`. -/
theorem extStateMat_def {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) (p : ℕ) :
    extStateMat Φ₁₁ Φ₁₀ p =
      Matrix.blockDiagonal' fun j : Fin p ↦ phiDiagBlock Φ₁₁ Φ₁₀ (j.1 + 1) := by
  ext r c; simp [extStateMat]

/-- Entrywise evaluation of `extStateMat`. -/
@[simp]
theorem extStateMat_apply {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) (p : ℕ) (r c : ExtIdx ι p) :
    extStateMat Φ₁₁ Φ₁₀ p r c =
      if h : r.1 = c.1 then
        phiDiagBlock Φ₁₁ Φ₁₀ (r.1.1 + 1) r.2
          (cast (congrArg (fun j : Fin p ↦ Sym ι (j.1 + 1)) h.symm) c.2)
      else 0 := by
  simp [extStateMat, Matrix.blockDiagonal'_apply]

/-- Disturbance coupling matrix `Φ_w` mapping `X_{-1,v} ⊗ W` to the extended state
increment in `X_v(k + 1) = Φ X_v(k) + Φ_w (X_{-1,v}(k) ⊗ W(k))`. -/
noncomputable def extDistMat {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) (p : ℕ) :
    Matrix (ExtIdx ι p) (LowerExtIdx ι p × ExtIdx κ p) R :=
  Matrix.of fun r c ↦
    if h : c.1.1.1 + c.2.1.1 = r.1.1 then
      phiCoeff Φ₁₁ Φ₁₀ (r.1.1 + 1) c.1.1.1 r.2
        (c.1.2, cast (congrArg (Sym κ) (by omega)) c.2.2)
    else 0

/-- Definitional unfolding of `extDistMat`. -/
theorem extDistMat_def {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) (p : ℕ) :
    extDistMat Φ₁₁ Φ₁₀ p =
      Matrix.of fun r c ↦
        if h : c.1.1.1 + c.2.1.1 = r.1.1 then
          phiCoeff Φ₁₁ Φ₁₀ (r.1.1 + 1) c.1.1.1 r.2
            (c.1.2, cast (congrArg (Sym κ) (by omega)) c.2.2)
        else 0 := by
  ext r c; simp [extDistMat]

/-- Entrywise evaluation of `extDistMat`. -/
@[simp]
theorem extDistMat_apply {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) (p : ℕ)
    (r : ExtIdx ι p) (c : LowerExtIdx ι p × ExtIdx κ p) :
    extDistMat Φ₁₁ Φ₁₀ p r c =
      if h : c.1.1.1 + c.2.1.1 = r.1.1 then
        phiCoeff Φ₁₁ Φ₁₀ (r.1.1 + 1) c.1.1.1 r.2
          (c.1.2, cast (congrArg (Sym κ) (by omega)) c.2.2)
      else 0 := by
  simp [extDistMat]

private lemma monomialVec_cast {κ R : Type*} [CommSemiring R] (w : κ → R)
    {a b : ℕ} (h : a = b) (s : Sym κ a) :
    monomialVec w b (cast (congrArg (Sym κ) h) s) = monomialVec w a s := by
  subst h; rfl

/-- Extended polynomial state update (Eq. (19)):
`X_v(k + 1) = Φ X_v(k) + Φ_w (X_{-1,v}(k) ⊗ W(k))`. -/
theorem extState_linearStep {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (Φ₁₁ : Matrix ι ι R) (Φ₁₀ : Matrix ι κ R) (x_v : ι → R) (w : κ → R) (p : ℕ) :
    extState (Φ₁₁ *ᵥ x_v + Φ₁₀ *ᵥ w) p =
      extStateMat Φ₁₁ Φ₁₀ p *ᵥ extState x_v p +
        extDistMat Φ₁₁ Φ₁₀ p *ᵥ kronVec (lowerExtState x_v p) (extState w p) := by
  ext ⟨j, s⟩
  rw [extState_apply, monomialVec_linearStep_eq_sum, Finset.sum_apply, Finset.sum_range_succ]
  have hdiag :
      (phiCoeff Φ₁₁ Φ₁₀ (j.1 + 1) (j.1 + 1) *ᵥ
        kronVec (monomialVec x_v (j.1 + 1)) (monomialVec w ((j.1 + 1) - (j.1 + 1)))) s =
      (extStateMat Φ₁₁ Φ₁₀ p *ᵥ extState x_v p) ⟨j, s⟩ := by
    rw [phiCoeff_diag_mulVec_monomialVec, ← phiDiagBlock_eq_symPowerMat Φ₁₁ Φ₁₀ (j.1 + 1)]
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      simp [hj'.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdist :
      (∑ i ∈ Finset.range (j.1 + 1),
        (phiCoeff Φ₁₁ Φ₁₀ (j.1 + 1) i *ᵥ
          kronVec (monomialVec x_v i) (monomialVec w (j.1 + 1 - i))) s) =
      (extDistMat Φ₁₁ Φ₁₀ p *ᵥ kronVec (lowerExtState x_v p) (extState w p)) ⟨j, s⟩ := by
    have hsplit :
        (extDistMat Φ₁₁ Φ₁₀ p *ᵥ kronVec (lowerExtState x_v p) (extState w p)) ⟨j, s⟩ =
        ∑ i : Fin p,
          if hi : i.1 ≤ j.1 then
            (phiCoeff Φ₁₁ Φ₁₀ (j.1 + 1) i.1 *ᵥ
              kronVec (monomialVec x_v i.1) (monomialVec w (j.1 + 1 - i.1))) s
          else 0 := by
      simp only [Matrix.mulVec, dotProduct, extDistMat_apply, kronVec_apply,
        lowerExtState_apply, extState_apply]
      rw [Fintype.sum_prod_type, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.1 ≤ j.1
      · simp only [hi, ↓reduceDIte]
        let k₀ : Fin p := ⟨j.1 - i.1, by omega⟩
        symm
        rw [Fintype.sum_prod_type]
        symm
        refine Finset.sum_congr rfl fun s_x _ ↦ ?_
        rw [Fintype.sum_sigma, Finset.sum_eq_single k₀]
        · dsimp only
          have heq : i.1 + k₀.1 = j.1 := by simp [k₀]; omega
          simp only [heq, ↓reduceDIte]
          refine Fintype.sum_equiv (Equiv.cast (congrArg (Sym κ) (by omega))) _ _ fun s_w ↦ ?_
          simp only [Equiv.cast_apply]
          rw [monomialVec_cast w (by omega) s_w]
        · intro k _ hk
          dsimp only
          have hne : ¬(i.1 + k.1 = j.1) := by
            intro heq
            apply hk
            ext
            simp only [k₀]
            omega
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hi, ↓reduceDIte]
        refine Finset.sum_eq_zero fun s_x _ ↦ Finset.sum_eq_zero fun c₂ _ ↦ ?_
        have hne : ¬(i.1 + c₂.1.1 = j.1) := by omega
        simp [hne]
    rw [hsplit]
    have hrange :
        (∑ i ∈ Finset.range (j.1 + 1),
          (phiCoeff Φ₁₁ Φ₁₀ (j.1 + 1) i *ᵥ
            kronVec (monomialVec x_v i) (monomialVec w (j.1 + 1 - i))) s) =
        ∑ i ∈ Finset.range (j.1 + 1),
          if hi : i ≤ j.1 then
            (phiCoeff Φ₁₁ Φ₁₀ (j.1 + 1) i *ᵥ
              kronVec (monomialVec x_v i) (monomialVec w (j.1 + 1 - i))) s
          else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [hle]
    have hrange_p :
        (∑ i ∈ Finset.range (j.1 + 1),
          if hi : i ≤ j.1 then
            (phiCoeff Φ₁₁ Φ₁₀ (j.1 + 1) i *ᵥ
              kronVec (monomialVec x_v i) (monomialVec w (j.1 + 1 - i))) s
          else 0) =
        ∑ i ∈ Finset.range p,
          if hi : i ≤ j.1 then
            (phiCoeff Φ₁₁ Φ₁₀ (j.1 + 1) i *ᵥ
              kronVec (monomialVec x_v i) (monomialVec w (j.1 + 1 - i))) s
          else 0 := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.2)) fun i _ hnot ↦ ?_
      have hgt : ¬(i ≤ j.1) := by
        rw [Finset.mem_range] at hnot
        omega
      exact dite_eq_right_of_eq_false (eq_false hgt)
    rw [hrange, hrange_p]
    exact (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
      if hi : i ≤ j.1 then
        (phiCoeff Φ₁₁ Φ₁₀ (j.1 + 1) i *ᵥ
          kronVec (monomialVec x_v i) (monomialVec w (j.1 + 1 - i))) s
      else 0) p).symm
  rw [Pi.add_apply, hdiag, hdist, add_comm]

/-- The extended state matrix `Φ = diag(Φ_{1,1}^1, ..., Φ_{1,1}^p)` is Schur stable
whenever `Φ₁₁` is Schur stable. -/
theorem isSchurStable_extStateMat {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Φ₁₁ : Matrix ι ι ℝ} (hΦ : Φ₁₁.IsSchurStable)
    (Φ₁₀ : Matrix ι κ ℝ) (p : ℕ) :
    (extStateMat Φ₁₁ Φ₁₀ p).IsSchurStable := by
  refine Matrix.IsSchurStable.blockDiagonal' fun j : Fin p ↦ ?_
  exact isSchurStable_phiDiagBlock hΦ Φ₁₀ (Nat.succ_pos j.1)

end ExtendedState

/-! ### Nonzero constant reference equilibrium shift -/

section EquilibriumShift

/-- Unique steady-state equilibrium `x̄ = (I - A)⁻¹ B r` solving `x̄ = A x̄ + B r` for a
constant target reference `r` when `A` is Schur stable. -/
noncomputable def steadyStateEq {n_x n_v : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (r : Fin n_v → ℝ) : Fin n_x → ℝ :=
  (1 - A)⁻¹ *ᵥ (B *ᵥ r)

/-- Definitional unfolding of `steadyStateEq`. -/
theorem steadyStateEq_def {n_x n_v : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (r : Fin n_v → ℝ) :
    steadyStateEq A B r = (1 - A)⁻¹ *ᵥ (B *ᵥ r) := by
  ext i; simp [steadyStateEq]

/-- Fixed-point equation `A *ᵥ x̄ + B *ᵥ r = x̄` satisfied by `x̄ = steadyStateEq A B r`. -/
theorem mulVec_add_steadyStateEq_eq_self {n_x n_v : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} (hA : A.IsSchurStable)
    (B : Matrix (Fin n_x) (Fin n_v) ℝ) (r : Fin n_v → ℝ) :
    A *ᵥ steadyStateEq A B r + B *ᵥ r = steadyStateEq A B r :=
  (Matrix.mulVec_add_eq_self_iff_eq_one_sub_inv_mulVec hA B r (steadyStateEq A B r)).mpr rfl

/-- Shifted error dynamics around the steady-state equilibrium `x̄ = steadyStateEq A B r`:
`Δx(k + 1) = A Δx(k) + B Δv(k) + B_w w(k)` where `Δx(k) = x(k) - x̄` and `Δv(k) = v(k) - r`. -/
theorem shiftedPlantTraj_succ {n_x n_v n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} (hA : A.IsSchurStable)
    (B : Matrix (Fin n_x) (Fin n_v) ℝ) (Bw : Matrix (Fin n_x) (Fin n_w) ℝ)
    (x₀ : Fin n_x → ℝ) (v : ℕ → Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ)
    (r : Fin n_v → ℝ) (k : ℕ) :
    plantTraj A B Bw x₀ v w (k + 1) - steadyStateEq A B r =
      A *ᵥ (plantTraj A B Bw x₀ v w k - steadyStateEq A B r) +
        B *ᵥ (v k - r) + Bw *ᵥ w k := by
  have heq := mulVec_add_steadyStateEq_eq_self hA B r
  calc
    plantTraj A B Bw x₀ v w (k + 1) - steadyStateEq A B r
        = (A *ᵥ plantTraj A B Bw x₀ v w k + B *ᵥ v k + Bw *ᵥ w k) -
            (A *ᵥ steadyStateEq A B r + B *ᵥ r) := by
          rw [plantTraj_succ, heq]
    _ = (A *ᵥ plantTraj A B Bw x₀ v w k - A *ᵥ steadyStateEq A B r) +
          (B *ᵥ v k - B *ᵥ r) + Bw *ᵥ w k := by
          abel
    _ = A *ᵥ (plantTraj A B Bw x₀ v w k - steadyStateEq A B r) +
          B *ᵥ (v k - r) + Bw *ᵥ w k := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_sub]

/-- The shifted trajectory `k ↦ x(k) - x̄` coincides with `plantTraj` initialized at `x₀ - x̄`
driven by shifted reference `k ↦ v(k) - r` and disturbance `w`. -/
theorem shiftedPlantTraj_eq_plantTraj {n_x n_v n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} (hA : A.IsSchurStable)
    (B : Matrix (Fin n_x) (Fin n_v) ℝ) (Bw : Matrix (Fin n_x) (Fin n_w) ℝ)
    (x₀ : Fin n_x → ℝ) (v : ℕ → Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ)
    (r : Fin n_v → ℝ) (k : ℕ) :
    plantTraj A B Bw x₀ v w k - steadyStateEq A B r =
      plantTraj A B Bw (x₀ - steadyStateEq A B r) (fun m ↦ v m - r) w k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [shiftedPlantTraj_succ hA, ih, plantTraj_succ]

end EquilibriumShift

end Papers.arxiv_2211_06310
