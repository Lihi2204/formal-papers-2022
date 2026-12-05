module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. B. Drissi, S. Lounis, E. H. Saidi,
   "Higher order topological matter and fractional chiral states", arXiv:2211.02362 (v1),
   https://arxiv.org/abs/2211.02362, DOI: https://doi.org/10.1140/epjp/s13360-022-02975-2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02362.ChiralOperators

import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Tensor-Product Spinor Eigenstates of `Cᵢ` and `Γ₇`

Formalizes the two-component spinor projections `λ = λ₊ + λ₋`, tensor-product spinor states
`ζ ⊗ η ⊗ ξ`, fractional chiral charge eigenstates of `Cₓ, C_y, C_z` (Section 2.2.1), and
right- and left-handed chiral eigenstates `Ψ_R, Ψ_L` of `Γ₇` (Section 2.2.2) from
L. B. Drissi, S. Lounis, and E. H. Saidi, *Higher order topological matter and fractional
chiral states* (`arXiv:2211.02362v1`).

## Main declarations

- `ePlus`, `eMinus`, `spinorPlus`, `spinorMinus`: two-component spinor basis and projections.
- `tensorSpinor`, `chargeEigenSpinor`: triple tensor-product spinors and joint `Cᵢ`/`Γ₇`
  eigenbasis (`eqs. (3q), (7)`).
- `chiralOp_zero_eigenstate_pos`, `chiralOp_one_eigenstate_pos`, `chiralOp_two_eigenstate_pos`,
  `chiralOp_zero_eigenstate_neg`, `chiralOp_one_eigenstate_neg`, `chiralOp_two_eigenstate_neg`:
  general `±1` eigenstate families for `Cₓ, C_y, C_z` (`L476-505`).
- `psiR`, `psiL`: right-handed and left-handed chiral spinor families (`eqs. (pr), (pl)`).

## Source correspondence

- `1Manuscript.tex`: Section 2.1.2 `eq. (pm)`, Section 2.2
  `eqs. (3q), (7)`, Section 2.2.1 `L476-505`, and Section 2.2.2 `eqs. (pr), (pl)`.

## Formalization notes

See Papers/arxiv-2211.02362/README.md (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2211_02362

open Matrix Complex
open scoped Kronecker

section TensorSpinorEigenstates

/-- Standard `2`-component spinor basis vector `e₊ = (1, 0)ᵀ` (`σ₃ e₊ = +e₊`). -/
def ePlus : Fin 2 → ℂ := ![1, 0]

/-- Standard `2`-component spinor basis vector `e₋ = (0, 1)ᵀ` (`σ₃ e₋ = -e₋`). -/
def eMinus : Fin 2 → ℂ := ![0, 1]

/-- Upper projection `λ₊ = (λ₀, 0)ᵀ` of a two-component spinor (`eq. (pm)`). -/
def spinorPlus (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![v 0, 0]

/-- Lower projection `λ₋ = (0, λ₁)ᵀ` of a two-component spinor (`eq. (pm)`). -/
def spinorMinus (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![0, v 1]

/-- Decomposition `λ = λ₊ + λ₋` of a generic two-component spinor. -/
theorem spinorPlus_add_spinorMinus (v : Fin 2 → ℂ) :
    spinorPlus v + spinorMinus v = v := by
  ext i; fin_cases i <;> simp [spinorPlus, spinorMinus]

/-- `pauliMat 0` fixes every two-component spinor. -/
theorem pauliMat_zero_mulVec (v : Fin 2 → ℂ) : pauliMat 0 *ᵥ v = v := by
  simp [pauliMat_zero]

/-- `pauliMat 3` has `+1` eigenvalue on `spinorPlus v`. -/
@[simp]
theorem pauliMat_three_mulVec_spinorPlus (v : Fin 2 → ℂ) :
    pauliMat 3 *ᵥ spinorPlus v = spinorPlus v := by
  ext i; fin_cases i <;> simp [pauliMat_three_eq, spinorPlus, mulVec, dotProduct]

/-- `pauliMat 3` has `-1` eigenvalue on `spinorMinus v`. -/
@[simp]
theorem pauliMat_three_mulVec_spinorMinus (v : Fin 2 → ℂ) :
    pauliMat 3 *ᵥ spinorMinus v = -spinorMinus v := by
  ext i; fin_cases i <;> simp [pauliMat_three_eq, spinorMinus, mulVec, dotProduct]

/-- `pauliMat 3` has `+1` eigenvalue on `ePlus`. -/
@[simp]
theorem pauliMat_three_mulVec_ePlus : pauliMat 3 *ᵥ ePlus = ePlus := by
  simpa [ePlus, spinorPlus] using pauliMat_three_mulVec_spinorPlus ePlus

/-- `pauliMat 3` has `-1` eigenvalue on `eMinus`. -/
@[simp]
theorem pauliMat_three_mulVec_eMinus : pauliMat 3 *ᵥ eMinus = -eMinus := by
  simpa [eMinus, spinorMinus] using pauliMat_three_mulVec_spinorMinus eMinus

/-- Tensor-product 8-component spinor `a ⊗ b ⊗ c` on `SpinorIdx`. -/
def tensorSpinor (a b c : Fin 2 → ℂ) : SpinorVec :=
  fun i ↦ a i.1 * b i.2.1 * c i.2.2

/-- Entrywise evaluation of `tensorSpinor`. -/
@[simp]
theorem tensorSpinor_apply (a b c : Fin 2 → ℂ) (i : SpinorIdx) :
    tensorSpinor a b c i = a i.1 * b i.2.1 * c i.2.2 := by rfl

/-- Negating the first tensor slot negates `tensorSpinor`. -/
@[simp]
theorem tensorSpinor_neg_left (a b c : Fin 2 → ℂ) :
    tensorSpinor (-a) b c = -tensorSpinor a b c := by
  ext i; simp [tensorSpinor]

/-- Negating the middle tensor slot negates `tensorSpinor`. -/
@[simp]
theorem tensorSpinor_neg_mid (a b c : Fin 2 → ℂ) :
    tensorSpinor a (-b) c = -tensorSpinor a b c := by
  ext i; simp [tensorSpinor]

/-- Negating the right tensor slot negates `tensorSpinor`. -/
@[simp]
theorem tensorSpinor_neg_right (a b c : Fin 2 → ℂ) :
    tensorSpinor a b (-c) = -tensorSpinor a b c := by
  ext i; simp [tensorSpinor]

/-- Action of a triple Kronecker matrix `(A ⊗ₖ (B ⊗ₖ C))` on `tensorSpinor a b c`. -/
theorem mulVec_kronecker_tensorSpinor (A B C : Matrix (Fin 2) (Fin 2) ℂ)
    (a b c : Fin 2 → ℂ) :
    (A ⊗ₖ (B ⊗ₖ C)) *ᵥ tensorSpinor a b c =
      tensorSpinor (A *ᵥ a) (B *ᵥ b) (C *ᵥ c) := by
  ext ⟨i₁, i₂, i₃⟩
  simp only [tensorSpinor_apply, mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  ring

/-- Hermitian inner product of two `tensorSpinor` vectors factorizes across slots. -/
theorem dotProduct_star_tensorSpinor (a₁ b₁ c₁ a₂ b₂ c₂ : Fin 2 → ℂ) :
    star (tensorSpinor a₁ b₁ c₁) ⬝ᵥ tensorSpinor a₂ b₂ c₂ =
      (star a₁ ⬝ᵥ a₂) * (star b₁ ⬝ᵥ b₂) * (star c₁ ⬝ᵥ c₂) := by
  simp only [dotProduct, Pi.star_apply, tensorSpinor_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, star_mul']
  ring

/-- Unit norm `star e₊ ⬝ᵥ e₊ = 1`. -/
theorem dotProduct_star_ePlus : star ePlus ⬝ᵥ ePlus = 1 := by
  simp [ePlus, dotProduct]

/-- Unit norm `star e₋ ⬝ᵥ e₋ = 1`. -/
theorem dotProduct_star_eMinus : star eMinus ⬝ᵥ eMinus = 1 := by
  simp [eMinus, dotProduct]

/-- Charge eigenvalues of `tensorSpinor` basis vectors `a_{q_ϱ} ⊗ b_{q_τ} ⊗ c_{q_σ}` under
`Cₓ, C_y, C_z` and `Γ₇` (`eqs. (3q), (7)`). -/
def chargeEigenSpinor (q : Fin 3 → Bool) : SpinorVec :=
  tensorSpinor (if q 0 then ePlus else eMinus)
    (if q 1 then ePlus else eMinus) (if q 2 then ePlus else eMinus)

/-- Definitional unfolding of `chargeEigenSpinor`. -/
theorem chargeEigenSpinor_def (q : Fin 3 → Bool) :
    chargeEigenSpinor q =
      tensorSpinor (if q 0 then ePlus else eMinus)
        (if q 1 then ePlus else eMinus) (if q 2 then ePlus else eMinus) := by rfl

/-- Complex sign `±1` associated with a boolean charge `true ↦ 1`, `false ↦ -1`. -/
def boolSign (b : Bool) : ℂ := if b then 1 else -1

/-- Evaluation of `boolSign true`. -/
@[simp]
theorem boolSign_true : boolSign true = 1 := by rfl

/-- Evaluation of `boolSign false`. -/
@[simp]
theorem boolSign_false : boolSign false = -1 := by rfl

/-- Real sign `±1` associated with a boolean charge `true ↦ 1`, `false ↦ -1`. -/
def boolSignReal (b : Bool) : ℝ := if b then 1 else -1

/-- Coercion of `boolSignReal` to `ℂ` equals `boolSign`. -/
@[simp]
theorem boolSignReal_coe (b : Bool) : (boolSignReal b : ℂ) = boolSign b := by
  cases b <;> simp [boolSignReal, boolSign]

/-- Unit normalization `tr(Ω_q† Ω_q) = 1` of every basis spinor `chargeEigenSpinor q`. -/
@[simp]
theorem dotProduct_star_chargeEigenSpinor (q : Fin 3 → Bool) :
    star (chargeEigenSpinor q) ⬝ᵥ chargeEigenSpinor q = 1 := by
  unfold chargeEigenSpinor
  rw [dotProduct_star_tensorSpinor]
  cases q 0 <;> cases q 1 <;> cases q 2 <;> simp [ePlus, eMinus, dotProduct]

/-- Action of `Cᵢ` on `chargeEigenSpinor q` gives the fractional chiral charges
`θₓ = -q_σ`, `θ_y = q_τ q_σ`, `θ_z = q_ϱ` (`eq. (3q)`). -/
theorem chiralOp_mulVec_chargeEigenSpinor (q : Fin 3 → Bool) (i : Fin 3) :
    chiralOp i *ᵥ chargeEigenSpinor q =
      (match i with
        | 0 => -boolSign (q 2)
        | 1 => boolSign (q 1) * boolSign (q 2)
        | 2 => boolSign (q 0)) • chargeEigenSpinor q := by
  unfold chargeEigenSpinor
  fin_cases i <;> dsimp
  · rw [chiralOp_zero_eq, neg_mulVec, mulVec_kronecker_tensorSpinor]
    cases q 2 <;> ext ⟨a, b, c⟩ <;> simp [boolSign]
  · rw [chiralOp_one_eq, mulVec_kronecker_tensorSpinor]
    cases q 1 <;> cases q 2 <;> ext ⟨a, b, c⟩ <;> simp [boolSign]
  · rw [chiralOp_two_eq, mulVec_kronecker_tensorSpinor]
    cases q 0 <;> ext ⟨a, b, c⟩ <;> simp [boolSign]

/-- Action of `Γ₇` on `chargeEigenSpinor q` gives `q_{Γ₇} = -q_ϱ q_τ = θₓ θ_y θ_z` (`eq. (7)`). -/
theorem gamma7_mulVec_chargeEigenSpinor (q : Fin 3 → Bool) :
    gamma7 *ᵥ chargeEigenSpinor q =
      (-(boolSign (q 0) * boolSign (q 1))) • chargeEigenSpinor q := by
  unfold chargeEigenSpinor
  rw [gamma7_eq_pauli, neg_mulVec, mulVec_kronecker_tensorSpinor]
  cases q 0 <;> cases q 1 <;> ext ⟨a, b, c⟩ <;> simp [boolSign]

/-- General `+1` eigenstate of `Cₓ` (`L479-481`). -/
theorem chiralOp_zero_eigenstate_pos (z h x : Fin 2 → ℂ) :
    chiralOp 0 *ᵥ tensorSpinor z h (spinorMinus x) = tensorSpinor z h (spinorMinus x) := by
  rw [chiralOp_zero_eq, neg_mulVec, mulVec_kronecker_tensorSpinor]
  simp

/-- General `+1` eigenstate of `C_y` (`L482-484`). -/
theorem chiralOp_one_eigenstate_pos (z h x : Fin 2 → ℂ) :
    chiralOp 1 *ᵥ
      (tensorSpinor z (spinorMinus h) (spinorMinus x) +
        tensorSpinor z (spinorPlus h) (spinorPlus x)) =
      tensorSpinor z (spinorMinus h) (spinorMinus x) +
        tensorSpinor z (spinorPlus h) (spinorPlus x) := by
  rw [mulVec_add, chiralOp_one_eq, mulVec_kronecker_tensorSpinor, mulVec_kronecker_tensorSpinor]
  simp

/-- General `+1` eigenstate of `C_z` (`L485-487`). -/
theorem chiralOp_two_eigenstate_pos (z h x : Fin 2 → ℂ) :
    chiralOp 2 *ᵥ tensorSpinor (spinorPlus z) h x = tensorSpinor (spinorPlus z) h x := by
  rw [chiralOp_two_eq, mulVec_kronecker_tensorSpinor]
  simp

/-- General `-1` eigenstate of `Cₓ` (`L495-497`). -/
theorem chiralOp_zero_eigenstate_neg (z h x : Fin 2 → ℂ) :
    chiralOp 0 *ᵥ tensorSpinor z h (spinorPlus x) = -tensorSpinor z h (spinorPlus x) := by
  rw [chiralOp_zero_eq, neg_mulVec, mulVec_kronecker_tensorSpinor]
  simp

/-- General `-1` eigenstate of `C_y` (`L498-500`). -/
theorem chiralOp_one_eigenstate_neg (z h x : Fin 2 → ℂ) :
    chiralOp 1 *ᵥ
      (tensorSpinor z (spinorPlus h) (spinorMinus x) +
        tensorSpinor z (spinorMinus h) (spinorPlus x)) =
      -(tensorSpinor z (spinorPlus h) (spinorMinus x) +
        tensorSpinor z (spinorMinus h) (spinorPlus x)) := by
  rw [mulVec_add, chiralOp_one_eq, mulVec_kronecker_tensorSpinor, mulVec_kronecker_tensorSpinor]
  simp [add_comm]

/-- General `-1` eigenstate of `C_z` (`L501-503`). -/
theorem chiralOp_two_eigenstate_neg (z h x : Fin 2 → ℂ) :
    chiralOp 2 *ᵥ tensorSpinor (spinorMinus z) h x = -tensorSpinor (spinorMinus z) h x := by
  rw [chiralOp_two_eq, mulVec_kronecker_tensorSpinor]
  simp

/-- Illustrative right-handed eigenstate `ζ₊ ⊗ η₋ ⊗ ξ` (`eq. (351)`). -/
theorem gamma7_mulVec_tensorSpinor_pos_neg (z h x : Fin 2 → ℂ) :
    gamma7 *ᵥ tensorSpinor (spinorPlus z) (spinorMinus h) x =
      tensorSpinor (spinorPlus z) (spinorMinus h) x := by
  rw [gamma7_eq_pauli, neg_mulVec, mulVec_kronecker_tensorSpinor]
  simp

/-- Illustrative left-handed eigenstate `ζ₋ ⊗ η₋ ⊗ ξ` (`eq. (351)`). -/
theorem gamma7_mulVec_tensorSpinor_neg_neg (z h x : Fin 2 → ℂ) :
    gamma7 *ᵥ tensorSpinor (spinorMinus z) (spinorMinus h) x =
      -tensorSpinor (spinorMinus z) (spinorMinus h) x := by
  rw [gamma7_eq_pauli, neg_mulVec, mulVec_kronecker_tensorSpinor]
  simp

/-- Generic right-handed eigenstate `Ψ_R = (ζ₊ η₋ + ζ₋ η₊)(ξ₊ + ξ₋)` (`eq. (pr)`). -/
def psiR (z h x : Fin 2 → ℂ) : SpinorVec :=
  tensorSpinor (spinorPlus z) (spinorMinus h) x + tensorSpinor (spinorMinus z) (spinorPlus h) x

/-- Generic left-handed eigenstate `Ψ_L = (ζ₊ η₊ + ζ₋ η₋)(ξ₊ + ξ₋)` (`eq. (pl)`). -/
def psiL (z h x : Fin 2 → ℂ) : SpinorVec :=
  tensorSpinor (spinorPlus z) (spinorPlus h) x + tensorSpinor (spinorMinus z) (spinorMinus h) x

/-- Every `psiR z h x` satisfies `Γ₇ Ψ_R = +Ψ_R`. -/
theorem gamma7_mulVec_psiR (z h x : Fin 2 → ℂ) :
    gamma7 *ᵥ psiR z h x = psiR z h x := by
  unfold psiR
  rw [mulVec_add, gamma7_eq_pauli, neg_mulVec, neg_mulVec,
    mulVec_kronecker_tensorSpinor, mulVec_kronecker_tensorSpinor]
  simp

/-- Every `psiL z h x` satisfies `Γ₇ Ψ_L = -Ψ_L`. -/
theorem gamma7_mulVec_psiL (z h x : Fin 2 → ℂ) :
    gamma7 *ᵥ psiL z h x = -psiL z h x := by
  unfold psiL
  rw [mulVec_add, gamma7_eq_pauli, neg_mulVec, neg_mulVec,
    mulVec_kronecker_tensorSpinor, mulVec_kronecker_tensorSpinor]
  simp [add_comm]

end TensorSpinorEigenstates

end Papers.arxiv_2211_02362
