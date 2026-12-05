module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anilkumar Parsi, Andrea Iannelli, and Roy S. Smith, "Scalable tube model predictive control of
uncertain linear systems using ellipsoidal sets", arXiv:2204.02134 (v1),
https://arxiv.org/abs/2204.02134. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_02134.ConstraintReformulations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Cost LMI Reformulations (`arXiv:2204.02134v1`)

Formalization of Section 3.3 (Proposition 3) of *Scalable tube model predictive control of
uncertain linear systems using ellipsoidal sets* (`arXiv:2204.02134v1`):

1. **Worst-case stage cost LMI (`\eqref{eq:StageCostReform1}`–`\eqref{eq:StageCostReform2}`)**:
   `Papers.«arxiv-2204.02134».stageCostLMI`, soundness theorem
   `Papers.«arxiv-2204.02134».stageCost_le_of_stageCostLMI`, and constructive feasibility
   `Papers.«arxiv-2204.02134».exists_stageCostLMI_of_posDef`.
2. **Worst-case terminal cost LMI (`\eqref{eq:TermCostReform1}`–`\eqref{eq:TermCostReform2}`)**:
   `Papers.«arxiv-2204.02134».termCostLMI`, soundness theorem
   `Papers.«arxiv-2204.02134».termCost_le_of_termCostLMI`, and constructive feasibility
   `Papers.«arxiv-2204.02134».exists_termCostLMI_of_posDef`.

## Main declarations

- `Papers.«arxiv-2204.02134».StageCostIdx`, `Papers.«arxiv-2204.02134».stageCostLMI`,
  `Papers.«arxiv-2204.02134».dotProduct_stageCostLMI_mulVec`,
  `Papers.«arxiv-2204.02134».stageCost_le_of_stageCostLMI`,
  `Papers.«arxiv-2204.02134».exists_stageCostLMI_of_posDef`.
- `Papers.«arxiv-2204.02134».TermCostIdx`, `Papers.«arxiv-2204.02134».termCostLMI`,
  `Papers.«arxiv-2204.02134».dotProduct_termCostLMI_mulVec`,
  `Papers.«arxiv-2204.02134».termCost_le_of_termCostLMI`,
  `Papers.«arxiv-2204.02134».exists_termCostLMI_of_posDef`.

## Source correspondence

- Proposition 3 (`\label{Prop:CostReform}`, `\eqref{eq:StageCostReform1}`--
  `\eqref{eq:TermCostReform2}`, `main.tex`, lines 552--582):
  `Papers.«arxiv-2204.02134».stageCostLMI`, `Papers.«arxiv-2204.02134».termCostLMI`,
  `Papers.«arxiv-2204.02134».stageCost_le_of_stageCostLMI`,
  `Papers.«arxiv-2204.02134».termCost_le_of_termCostLMI`.

## Formalization notes

None in Section 3.3. In Proposition 3(ii) (`\eqref{eq:TermCostReform1}`), the `(1, 3)` block
`-τ_{2,T} I` is congruent to `+τ_{2,T} I` under negation of the first block coordinate, so
`\eqref{eq:TermCostReform1}` is valid as stated.
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped MatrixOrder

namespace Papers.arxiv_2204_02134

/-! ### Section 3.3: Worst-Case Stage and Terminal Cost Reformulations (`Prop:CostReform`) -/

section CostReformulations

variable {nx nu nw nc : Type*} {δ : ℕ} {nΔ : Fin δ → Type*}

/-- Index type for the 5-block stage cost LMI (`\eqref{eq:StageCostReform1}`). -/
abbrev StageCostIdx (nx nu : Type*) : Type _ :=
  (nx ⊕ Unit) ⊕ ((nx ⊕ nu) ⊕ Unit)

/-- Linear matrix inequality block matrix `\eqref{eq:StageCostReform1}` bounding the worst-case
quadratic stage cost `xᵀ Q_x x + uᵀ Q_u u ≤ γ` on `tubeEllipsoid P z α`. -/
def stageCostLMI [Fintype nx] [Fintype nu] [DecidableEq nx] [DecidableEq nu]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ)
    (z : nx → ℝ) (v : nu → ℝ) (α γ τ₄ : ℝ) :
    Matrix (StageCostIdx nx nu) (StageCostIdx nx nu) ℝ :=
  let M₁₁ := fromBlocks (-τ₄ • P) 0 0 (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -γ)
  let Btop : Matrix nx ((nx ⊕ nu) ⊕ Unit) ℝ :=
    Matrix.of fun i ↦
      Sum.elim
        (Sum.elim ((τ₄ • (1 : Matrix nx nx ℝ)) i) ((τ₄ • Kᵀ) i))
        (0 : Unit → ℝ)
  let Bbot : Matrix Unit ((nx ⊕ nu) ⊕ Unit) ℝ :=
    Matrix.of fun (_ : Unit) ↦
      Sum.elim (Sum.elim z v) (fun (_ : Unit) ↦ α)
  let M₁₂ : Matrix (nx ⊕ Unit) ((nx ⊕ nu) ⊕ Unit) ℝ := Matrix.of (Sum.elim Btop Bbot)
  let M₂₂ :=
    fromBlocks
      (fromBlocks (-plant.Qx⁻¹) 0 0 (-plant.Qu⁻¹))
      0
      0
      (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -τ₄)
  fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂

/-- Definitional expansion of `Papers.«arxiv-2204.02134».stageCostLMI`. -/
lemma stageCostLMI_def [Fintype nx] [Fintype nu] [DecidableEq nx] [DecidableEq nu]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ)
    (z : nx → ℝ) (v : nu → ℝ) (α γ τ₄ : ℝ) :
    stageCostLMI plant P K z v α γ τ₄ =
      let M₁₁ := fromBlocks (-τ₄ • P) 0 0 (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -γ)
      let Btop : Matrix nx ((nx ⊕ nu) ⊕ Unit) ℝ :=
        Matrix.of fun i ↦
          Sum.elim
            (Sum.elim ((τ₄ • (1 : Matrix nx nx ℝ)) i) ((τ₄ • Kᵀ) i))
            (0 : Unit → ℝ)
      let Bbot : Matrix Unit ((nx ⊕ nu) ⊕ Unit) ℝ :=
        Matrix.of fun (_ : Unit) ↦
          Sum.elim (Sum.elim z v) (fun (_ : Unit) ↦ α)
      let M₁₂ : Matrix (nx ⊕ Unit) ((nx ⊕ nu) ⊕ Unit) ℝ := Matrix.of (Sum.elim Btop Bbot)
      let M₂₂ :=
        fromBlocks
          (fromBlocks (-plant.Qx⁻¹) 0 0 (-plant.Qu⁻¹))
          0
          0
          (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -τ₄)
      fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ :=
  rfl

/-- Explicit quadratic-form expansion of `Papers.«arxiv-2204.02134».stageCostLMI`. -/
lemma dotProduct_stageCostLMI_mulVec [Fintype nx] [Fintype nu] [DecidableEq nx] [DecidableEq nu]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ)
    (z : nx → ℝ) (v : nu → ℝ) (α γ τ₄ : ℝ)
    (w₁ : nx → ℝ) (w₂ : ℝ) (w₃ : nx → ℝ) (w₄ : nu → ℝ) (w₅ : ℝ) :
    Sum.elim (Sum.elim w₁ fun _ ↦ w₂) (Sum.elim (Sum.elim w₃ w₄) fun _ ↦ w₅) ⬝ᵥ
        stageCostLMI plant P K z v α γ τ₄ *ᵥ
          Sum.elim (Sum.elim w₁ fun _ ↦ w₂) (Sum.elim (Sum.elim w₃ w₄) fun _ ↦ w₅) =
      -τ₄ * (w₁ ⬝ᵥ P *ᵥ w₁) - γ * w₂ ^ 2 -
        w₃ ⬝ᵥ plant.Qx⁻¹ *ᵥ w₃ - w₄ ⬝ᵥ plant.Qu⁻¹ *ᵥ w₄ - τ₄ * w₅ ^ 2 +
        2 * τ₄ * (w₁ ⬝ᵥ w₃) + 2 * τ₄ * ((K *ᵥ w₁) ⬝ᵥ w₄) +
        2 * w₂ * (z ⬝ᵥ w₃) + 2 * w₂ * (v ⬝ᵥ w₄) + 2 * α * w₂ * w₅ := by
  rw [stageCostLMI_def]
  dsimp only
  change _ ⬝ᵥ fromBlocks _ (fromRows₂ _ _) (fromRows₂ _ _)ᵀ _ *ᵥ _ = _
  rw [dotProduct_fromBlocks_symm_mulVec, dotProduct_fromBlocks_mulVec, dotProduct_fromBlocks_mulVec,
    dotProduct_fromBlocks_mulVec]
  rw [fromRows₂_transpose, fromCols₂_mulVec_elim]
  change _ + 2 * (_ ⬝ᵥ ((fromCols₂ (fromCols₂ (τ₄ • (1 : Matrix nx nx ℝ)) (τ₄ • Kᵀ))
      (0 : Matrix nx Unit ℝ))ᵀ *ᵥ w₁ +
    (fromCols₂ (fromCols₂ (Matrix.of fun (_ : Unit) j ↦ z j) (Matrix.of fun (_ : Unit) j ↦ v j))
      (Matrix.of fun (_ : Unit) (_ : Unit) ↦ α))ᵀ *ᵥ fun _ ↦ w₂)) + _ = _
  rw [fromCols₂_transpose, fromCols₂_transpose, fromCols₂_transpose, fromCols₂_transpose,
    fromRows₂_mulVec, fromRows₂_mulVec, fromRows₂_mulVec, fromRows₂_mulVec,
    dotProduct_add, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim,
    sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
  have hz_vec :
      (Matrix.of fun (_ : Unit) (j : nx) ↦ z j)ᵀ *ᵥ (fun _ ↦ w₂) = w₂ • z := by
    ext j
    simp [mulVec, dotProduct, mul_comm]
  have hv_vec :
      (Matrix.of fun (_ : Unit) (j : nu) ↦ v j)ᵀ *ᵥ (fun _ ↦ w₂) = w₂ • v := by
    ext j
    simp [mulVec, dotProduct, mul_comm]
  have hKw : (K *ᵥ w₁) ⬝ᵥ w₄ = w₄ ⬝ᵥ K *ᵥ w₁ := dotProduct_comm _ _
  have hw13 : w₁ ⬝ᵥ w₃ = w₃ ⬝ᵥ w₁ := dotProduct_comm _ _
  have hzw3 : z ⬝ᵥ w₃ = w₃ ⬝ᵥ z := dotProduct_comm _ _
  have hvw4 : v ⬝ᵥ w₄ = w₄ ⬝ᵥ v := dotProduct_comm _ _
  simp only [neg_mulVec, smul_mulVec, one_mulVec, zero_mulVec, dotProduct_neg, dotProduct_smul,
    smul_eq_mul, transpose_zero, transpose_smul, transpose_one, transpose_transpose,
    dotProduct_zero, add_zero, hz_vec, hv_vec]
  have hγ :
      (fun _ : Unit ↦ w₂) ⬝ᵥ
          (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -γ) *ᵥ (fun _ : Unit ↦ w₂) =
        -(γ * w₂ ^ 2) := by
    simp only [dotProduct, mulVec, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
    ring
  have hτ :
      (fun _ : Unit ↦ w₅) ⬝ᵥ
          (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -τ₄) *ᵥ (fun _ : Unit ↦ w₅) =
        -(τ₄ * w₅ ^ 2) := by
    simp only [dotProduct, mulVec, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
    ring
  have hα :
      (fun _ : Unit ↦ w₅) ⬝ᵥ
          (Matrix.of fun (_ : Unit) (_ : Unit) ↦ α)ᵀ *ᵥ (fun _ ↦ w₂) =
        α * w₂ * w₅ := by
    simp [dotProduct, mulVec, mul_comm, mul_left_comm]
  rw [hγ, hτ, hα, hKw, hw13, hzw3, hvw4]
  ring

private lemma isSymm_stageCostLMI [Fintype nx] [Fintype nu] [DecidableEq nx] [DecidableEq nu]
    (plant : LFTPlant nx nu nw nc δ nΔ) {P : Matrix nx nx ℝ} (hP_symm : P.IsSymm)
    (K : Matrix nu nx ℝ) (z : nx → ℝ) (v : nu → ℝ) (α γ τ₄ : ℝ) :
    (stageCostLMI plant P K z v α γ τ₄).IsSymm := by
  have hQx_symm : plant.Qx⁻¹.IsSymm :=
    isHermitian_iff_isSymm.mp (posDef_inv plant.hQx_pos).isHermitian
  have hQu_symm : plant.Qu⁻¹.IsSymm :=
    isHermitian_iff_isSymm.mp (posDef_inv plant.hQu_pos).isHermitian
  rw [stageCostLMI_def]
  exact isSymm_fromBlocks_symm
    (isSymm_fromBlocks_diag (by rw [IsSymm, transpose_smul, hP_symm.eq])
      (by ext ⟨⟩ ⟨⟩; rfl))
    (isSymm_fromBlocks_diag
      (isSymm_fromBlocks_diag (by rw [IsSymm, transpose_neg, hQx_symm.eq])
        (by rw [IsSymm, transpose_neg, hQu_symm.eq]))
      (by ext ⟨⟩ ⟨⟩; rfl))

/-- **Proposition 3(i) (`Prop:CostReform`, `\eqref{eq:StageCostReform1}`--
`\eqref{eq:StageCostReform2}`)**: if `stageCostLMI plant P K z v α γ τ₄ ≤ 0` with `0 ≤ γ`,
`0 ≤ τ₄`, and `P ≻ 0`, then `x ⬝ᵥ plant.Qx *ᵥ x + u ⬝ᵥ plant.Qu *ᵥ u ≤ γ` for all
`x ∈ tubeEllipsoid P z α` with `u = tubeControlLaw K z v x`. -/
theorem stageCost_le_of_stageCostLMI
    [Fintype nx] [Fintype nu] [DecidableEq nx] [DecidableEq nu]
    (plant : LFTPlant nx nu nw nc δ nΔ) {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) (z : nx → ℝ) (v : nu → ℝ) {α γ τ₄ : ℝ}
    (_hγ : 0 ≤ γ) (hτ₄ : 0 ≤ τ₄) (hLMI : stageCostLMI plant P K z v α γ τ₄ ≤ 0)
    {x : nx → ℝ} (hx : x ∈ tubeEllipsoid P z α) :
    x ⬝ᵥ plant.Qx *ᵥ x +
        tubeControlLaw K z v x ⬝ᵥ plant.Qu *ᵥ tubeControlLaw K z v x ≤ γ := by
  classical
  set e : nx → ℝ := x - z
  set u : nu → ℝ := tubeControlLaw K z v x
  rcases eq_or_lt_of_le hτ₄ with rfl | hτ₄_pos
  · have hdiag :
        stageCostLMI plant P K z v α γ 0 (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) = 0 := by
      change -0 = (0 : ℝ)
      simp
    have hrow := row_eq_zero_of_le_zero_diag_eq_zero hLMI hdiag
    have hα0 : α = 0 := by
      have h := (hrow (Sum.inl (Sum.inr ()))).2
      change α = 0 at h
      exact h
    have hx_le : e ⬝ᵥ P *ᵥ e ≤ 0 := by
      simpa [e, hα0] using (mem_tubeEllipsoid_iff P z α x).mp hx
    have hx_ge : 0 ≤ e ⬝ᵥ P *ᵥ e := by
      simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg e
    have he0 : e = 0 :=
      (posDef_dotProduct_mulVec_eq_zero_iff hP e).mp (le_antisymm hx_le hx_ge)
    have hx_eq_z : x = z := sub_eq_zero.mp he0
    let wvec0 : StageCostIdx nx nu → ℝ :=
      Sum.elim (Sum.elim (0 : nx → ℝ) fun _ ↦ (1 : ℝ))
        (Sum.elim (Sum.elim (plant.Qx *ᵥ z) (plant.Qu *ᵥ v)) fun _ ↦ (0 : ℝ))
    have hfull : wvec0 ⬝ᵥ stageCostLMI plant P K z v α γ 0 *ᵥ wvec0 ≤ 0 :=
      dotProduct_mulVec_nonpos_of_le_zero hLMI wvec0
    rw [dotProduct_stageCostLMI_mulVec] at hfull
    have hQx : (plant.Qx *ᵥ z) ⬝ᵥ plant.Qx⁻¹ *ᵥ (plant.Qx *ᵥ z) = z ⬝ᵥ plant.Qx *ᵥ z := by
      rw [posDef_inv_mul_mulVec plant.hQx_pos z, dotProduct_comm]
    have hQu : (plant.Qu *ᵥ v) ⬝ᵥ plant.Qu⁻¹ *ᵥ (plant.Qu *ᵥ v) = v ⬝ᵥ plant.Qu *ᵥ v := by
      rw [posDef_inv_mul_mulVec plant.hQu_pos v, dotProduct_comm]
    rw [hQx, hQu] at hfull
    have hcost_zv : z ⬝ᵥ plant.Qx *ᵥ z + v ⬝ᵥ plant.Qu *ᵥ v ≤ γ := by linarith
    have hu_eq_v : u = v := by simp [u, hx_eq_z]
    rw [hx_eq_z, hu_eq_v]
    exact hcost_zv
  · rw [mem_tubeEllipsoid_iff] at hx
    let wvec : StageCostIdx nx nu → ℝ :=
      Sum.elim (Sum.elim (τ₄ • e) fun _ ↦ τ₄ ^ 2)
        (Sum.elim (Sum.elim (τ₄ ^ 2 • (plant.Qx *ᵥ x)) (τ₄ ^ 2 • (plant.Qu *ᵥ u)))
          fun _ ↦ τ₄ * α)
    have hquad_nonpos : wvec ⬝ᵥ stageCostLMI plant P K z v α γ τ₄ *ᵥ wvec ≤ 0 :=
      dotProduct_mulVec_nonpos_of_le_zero hLMI wvec
    rw [dotProduct_stageCostLMI_mulVec] at hquad_nonpos
    have hQx_dot : (plant.Qx *ᵥ x) ⬝ᵥ plant.Qx⁻¹ *ᵥ (plant.Qx *ᵥ x) = x ⬝ᵥ plant.Qx *ᵥ x := by
      rw [posDef_inv_mul_mulVec plant.hQx_pos x, dotProduct_comm]
    have hQu_dot : (plant.Qu *ᵥ u) ⬝ᵥ plant.Qu⁻¹ *ᵥ (plant.Qu *ᵥ u) = u ⬝ᵥ plant.Qu *ᵥ u := by
      rw [posDef_inv_mul_mulVec plant.hQu_pos u, dotProduct_comm]
    have hex_dot : e ⬝ᵥ (plant.Qx *ᵥ x) + z ⬝ᵥ (plant.Qx *ᵥ x) = x ⬝ᵥ plant.Qx *ᵥ x := by
      rw [← add_dotProduct]
      change (x - z + z) ⬝ᵥ plant.Qx *ᵥ x = x ⬝ᵥ plant.Qx *ᵥ x
      rw [sub_add_cancel]
    have heu_dot :
        (K *ᵥ e) ⬝ᵥ (plant.Qu *ᵥ u) + v ⬝ᵥ (plant.Qu *ᵥ u) = u ⬝ᵥ plant.Qu *ᵥ u := by
      rw [← add_dotProduct]
      rfl
    have hstep :
        -τ₄ * (τ₄ * (τ₄ * (e ⬝ᵥ P *ᵥ e))) - γ * (τ₄ ^ 2) ^ 2 -
            τ₄ ^ 2 * (τ₄ ^ 2 * (x ⬝ᵥ plant.Qx *ᵥ x)) -
            τ₄ ^ 2 * (τ₄ ^ 2 * (u ⬝ᵥ plant.Qu *ᵥ u)) -
            τ₄ * (τ₄ * α) ^ 2 +
            2 * τ₄ * (τ₄ ^ 2 * (τ₄ * (e ⬝ᵥ (plant.Qx *ᵥ x)))) +
            2 * τ₄ * (τ₄ ^ 2 * (τ₄ * ((K *ᵥ e) ⬝ᵥ (plant.Qu *ᵥ u)))) +
            2 * τ₄ ^ 2 * (τ₄ ^ 2 * (z ⬝ᵥ (plant.Qx *ᵥ x))) +
            2 * τ₄ ^ 2 * (τ₄ ^ 2 * (v ⬝ᵥ (plant.Qu *ᵥ u))) +
            2 * α * τ₄ ^ 2 * (τ₄ * α) =
          τ₄ ^ 4 * (x ⬝ᵥ plant.Qx *ᵥ x + u ⬝ᵥ plant.Qu *ᵥ u - γ) +
            τ₄ ^ 3 * (α ^ 2 - e ⬝ᵥ P *ᵥ e) := by
      rw [← hex_dot, ← heu_dot]
      ring
    have hid :
        -τ₄ * ((τ₄ • e) ⬝ᵥ P *ᵥ (τ₄ • e)) - γ * (τ₄ ^ 2) ^ 2 -
            (τ₄ ^ 2 • (plant.Qx *ᵥ x)) ⬝ᵥ plant.Qx⁻¹ *ᵥ (τ₄ ^ 2 • (plant.Qx *ᵥ x)) -
            (τ₄ ^ 2 • (plant.Qu *ᵥ u)) ⬝ᵥ plant.Qu⁻¹ *ᵥ (τ₄ ^ 2 • (plant.Qu *ᵥ u)) -
            τ₄ * (τ₄ * α) ^ 2 +
            2 * τ₄ * ((τ₄ • e) ⬝ᵥ (τ₄ ^ 2 • (plant.Qx *ᵥ x))) +
            2 * τ₄ * ((K *ᵥ (τ₄ • e)) ⬝ᵥ (τ₄ ^ 2 • (plant.Qu *ᵥ u))) +
            2 * (τ₄ ^ 2) * (z ⬝ᵥ (τ₄ ^ 2 • (plant.Qx *ᵥ x))) +
            2 * (τ₄ ^ 2) * (v ⬝ᵥ (τ₄ ^ 2 • (plant.Qu *ᵥ u))) +
            2 * α * (τ₄ ^ 2) * (τ₄ * α) =
          τ₄ ^ 4 * (x ⬝ᵥ plant.Qx *ᵥ x + u ⬝ᵥ plant.Qu *ᵥ u - γ) +
            τ₄ ^ 3 * (α ^ 2 - e ⬝ᵥ P *ᵥ e) := by
      simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hQx_dot, hQu_dot]
      exact hstep
    rw [hid] at hquad_nonpos
    have hτ₄_pow3 : 0 < τ₄ ^ 3 := pow_pos hτ₄_pos 3
    have hτ₄_pow4 : 0 < τ₄ ^ 4 := pow_pos hτ₄_pos 4
    have hrem : 0 ≤ τ₄ ^ 3 * (α ^ 2 - e ⬝ᵥ P *ᵥ e) :=
      mul_nonneg hτ₄_pow3.le (sub_nonneg.mpr hx)
    have hmain : τ₄ ^ 4 * (x ⬝ᵥ plant.Qx *ᵥ x + u ⬝ᵥ plant.Qu *ᵥ u - γ) ≤ 0 := by linarith
    have hsub1 : x ⬝ᵥ plant.Qx *ᵥ x + u ⬝ᵥ plant.Qu *ᵥ u - γ ≤ 0 :=
      (mul_le_mul_iff_right₀ hτ₄_pow4).mp (by simpa using hmain)
    linarith

/-- Index type for the 4×4 block matrix in the terminal cost LMI (`\eqref{eq:TermCostReform1}`). -/
abbrev TermCostIdx (nx : Type*) : Type _ :=
  (nx ⊕ Unit) ⊕ (nx ⊕ Unit)

/-- Linear matrix inequality block matrix `\eqref{eq:TermCostReform1}` bounding the worst-case
quadratic terminal cost `xᵀ P_C x ≤ γ_T` on `tubeEllipsoid P z α`. -/
def termCostLMI [Fintype nx] [DecidableEq nx]
    (P PC : Matrix nx nx ℝ) (z : nx → ℝ) (α γT τ₂T : ℝ) :
    Matrix (TermCostIdx nx) (TermCostIdx nx) ℝ :=
  let M₁₁ := fromBlocks (-τ₂T • P) 0 0 (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -γT)
  let M₁₂ :=
    fromBlocks (-τ₂T • (1 : Matrix nx nx ℝ)) (0 : Matrix nx Unit ℝ)
      (Matrix.of fun (_ : Unit) j ↦ z j) (Matrix.of fun (_ : Unit) (_ : Unit) ↦ α)
  let M₂₂ := fromBlocks (-PC⁻¹) 0 0 (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -τ₂T)
  fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂

/-- Definitional expansion of `Papers.«arxiv-2204.02134».termCostLMI`. -/
lemma termCostLMI_def [Fintype nx] [DecidableEq nx]
    (P PC : Matrix nx nx ℝ) (z : nx → ℝ) (α γT τ₂T : ℝ) :
    termCostLMI P PC z α γT τ₂T =
      let M₁₁ := fromBlocks (-τ₂T • P) 0 0 (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -γT)
      let M₁₂ :=
        fromBlocks (-τ₂T • (1 : Matrix nx nx ℝ)) (0 : Matrix nx Unit ℝ)
          (Matrix.of fun (_ : Unit) j ↦ z j) (Matrix.of fun (_ : Unit) (_ : Unit) ↦ α)
      let M₂₂ := fromBlocks (-PC⁻¹) 0 0 (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -τ₂T)
      fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ :=
  rfl

/-- Explicit quadratic-form expansion of `Papers.«arxiv-2204.02134».termCostLMI`. -/
lemma dotProduct_termCostLMI_mulVec [Fintype nx] [DecidableEq nx]
    (P PC : Matrix nx nx ℝ) (z : nx → ℝ) (α γT τ₂T : ℝ)
    (w₁ : nx → ℝ) (w₂ : ℝ) (w₃ : nx → ℝ) (w₄ : ℝ) :
    Sum.elim (Sum.elim w₁ fun _ ↦ w₂) (Sum.elim w₃ fun _ ↦ w₄) ⬝ᵥ
        termCostLMI P PC z α γT τ₂T *ᵥ
          Sum.elim (Sum.elim w₁ fun _ ↦ w₂) (Sum.elim w₃ fun _ ↦ w₄) =
      -τ₂T * (w₁ ⬝ᵥ P *ᵥ w₁) - γT * w₂ ^ 2 - w₃ ⬝ᵥ PC⁻¹ *ᵥ w₃ - τ₂T * w₄ ^ 2 -
        2 * τ₂T * (w₁ ⬝ᵥ w₃) + 2 * w₂ * (z ⬝ᵥ w₃) + 2 * α * w₂ * w₄ := by
  rw [termCostLMI_def]
  dsimp only
  rw [dotProduct_fromBlocks_symm_mulVec, dotProduct_fromBlocks_mulVec, dotProduct_fromBlocks_mulVec]
  rw [fromBlocks_transpose_eq, fromBlocks_mulVec_elim, sumElim_dotProduct_sumElim]
  have hz_vec :
      (Matrix.of fun (_ : Unit) (j : nx) ↦ z j)ᵀ *ᵥ (fun _ ↦ w₂) = w₂ • z := by
    ext j
    simp [mulVec, dotProduct, mul_comm]
  have hw13 : w₁ ⬝ᵥ w₃ = w₃ ⬝ᵥ w₁ := dotProduct_comm _ _
  have hzw3 : z ⬝ᵥ w₃ = w₃ ⬝ᵥ z := dotProduct_comm _ _
  simp only [neg_mulVec, smul_mulVec, one_mulVec, zero_mulVec, dotProduct_neg, dotProduct_smul,
    smul_eq_mul, transpose_smul, transpose_one, transpose_zero, dotProduct_zero,
    add_zero, zero_add, hz_vec, dotProduct_add]
  have h1 :
      (fun _ : Unit ↦ w₂) ⬝ᵥ
          (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -γT) *ᵥ (fun _ : Unit ↦ w₂) =
        -(γT * w₂ ^ 2) := by
    simp only [dotProduct, mulVec, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
    ring
  have h2 :
      (fun _ : Unit ↦ w₄) ⬝ᵥ
          (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -τ₂T) *ᵥ (fun _ : Unit ↦ w₄) =
        -(τ₂T * w₄ ^ 2) := by
    simp only [dotProduct, mulVec, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
    ring
  have h3 :
      (fun _ : Unit ↦ w₄) ⬝ᵥ
          (Matrix.of fun (_ : Unit) (_ : Unit) ↦ α)ᵀ *ᵥ (fun _ ↦ w₂) =
        α * w₂ * w₄ := by
    simp [dotProduct, mulVec, mul_comm, mul_left_comm]
  rw [h1, h2, h3, hw13, hzw3]
  ring

private lemma isSymm_termCostLMI [Fintype nx] [DecidableEq nx]
    {P PC : Matrix nx nx ℝ} (hP_symm : P.IsSymm) (hPC_inv_symm : PC⁻¹.IsSymm)
    (z : nx → ℝ) (α γT τ₂T : ℝ) :
    (termCostLMI P PC z α γT τ₂T).IsSymm := by
  rw [termCostLMI_def]
  exact isSymm_fromBlocks_symm
    (isSymm_fromBlocks_diag (by rw [IsSymm, transpose_smul, hP_symm.eq])
      (by ext ⟨⟩ ⟨⟩; rfl))
    (isSymm_fromBlocks_diag (by rw [IsSymm, transpose_neg, hPC_inv_symm.eq])
      (by ext ⟨⟩ ⟨⟩; rfl))

/-- **Proposition 3(ii) (`Prop:CostReform`, `\eqref{eq:TermCostReform1}`--
`\eqref{eq:TermCostReform2}`)**: if `termCostLMI P PC z α γT τ₂T ≤ 0` with `0 ≤ γT`, `0 ≤ τ₂T`,
`P ≻ 0`, and `PC ≻ 0`, then `x ⬝ᵥ PC *ᵥ x ≤ γT` for all `x ∈ tubeEllipsoid P z α`. -/
theorem termCost_le_of_termCostLMI
    [Fintype nx] [DecidableEq nx]
    {P PC : Matrix nx nx ℝ} (hP : P.PosDef) (hPC : PC.PosDef)
    (z : nx → ℝ) {α γT τ₂T : ℝ}
    (_hγT : 0 ≤ γT) (hτ₂T : 0 ≤ τ₂T) (hLMI : termCostLMI P PC z α γT τ₂T ≤ 0)
    {x : nx → ℝ} (hx : x ∈ tubeEllipsoid P z α) :
    x ⬝ᵥ PC *ᵥ x ≤ γT := by
  classical
  set e : nx → ℝ := x - z
  rcases eq_or_lt_of_le hτ₂T with rfl | hτ₂T_pos
  · have hdiag :
        termCostLMI P PC z α γT 0 (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) = 0 := by
      change -0 = (0 : ℝ)
      simp
    have hrow := row_eq_zero_of_le_zero_diag_eq_zero hLMI hdiag
    have hα0 : α = 0 := by
      have h := (hrow (Sum.inl (Sum.inr ()))).2
      change α = 0 at h
      exact h
    have hx_le : e ⬝ᵥ P *ᵥ e ≤ 0 := by
      simpa [e, hα0] using (mem_tubeEllipsoid_iff P z α x).mp hx
    have hx_ge : 0 ≤ e ⬝ᵥ P *ᵥ e := by
      simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg e
    have he0 : e = 0 :=
      (posDef_dotProduct_mulVec_eq_zero_iff hP e).mp (le_antisymm hx_le hx_ge)
    have hx_eq_z : x = z := sub_eq_zero.mp he0
    let wvec0 : TermCostIdx nx → ℝ :=
      Sum.elim (Sum.elim (0 : nx → ℝ) fun _ ↦ (1 : ℝ)) (Sum.elim (PC *ᵥ z) fun _ ↦ (0 : ℝ))
    have hfull : wvec0 ⬝ᵥ termCostLMI P PC z α γT 0 *ᵥ wvec0 ≤ 0 :=
      dotProduct_mulVec_nonpos_of_le_zero hLMI wvec0
    rw [dotProduct_termCostLMI_mulVec] at hfull
    have hPCz : (PC *ᵥ z) ⬝ᵥ PC⁻¹ *ᵥ (PC *ᵥ z) = z ⬝ᵥ PC *ᵥ z := by
      rw [posDef_inv_mul_mulVec hPC z, dotProduct_comm]
    rw [hPCz] at hfull
    have hz_le : z ⬝ᵥ PC *ᵥ z ≤ γT := by linarith
    rwa [hx_eq_z]
  · rw [mem_tubeEllipsoid_iff] at hx
    let wvec : TermCostIdx nx → ℝ :=
      Sum.elim (Sum.elim (-(τ₂T • e)) fun _ ↦ τ₂T ^ 2)
        (Sum.elim (τ₂T ^ 2 • (PC *ᵥ x)) fun _ ↦ τ₂T * α)
    have hquad_nonpos : wvec ⬝ᵥ termCostLMI P PC z α γT τ₂T *ᵥ wvec ≤ 0 :=
      dotProduct_mulVec_nonpos_of_le_zero hLMI wvec
    rw [dotProduct_termCostLMI_mulVec] at hquad_nonpos
    have hPC_dot : (PC *ᵥ x) ⬝ᵥ PC⁻¹ *ᵥ (PC *ᵥ x) = x ⬝ᵥ PC *ᵥ x := by
      rw [posDef_inv_mul_mulVec hPC x, dotProduct_comm]
    have hex_dot : e ⬝ᵥ (PC *ᵥ x) + z ⬝ᵥ (PC *ᵥ x) = x ⬝ᵥ PC *ᵥ x := by
      rw [← add_dotProduct]
      change (x - z + z) ⬝ᵥ PC *ᵥ x = x ⬝ᵥ PC *ᵥ x
      rw [sub_add_cancel]
    have hstep :
        -τ₂T * -(τ₂T * -(τ₂T * (e ⬝ᵥ P *ᵥ e))) - γT * (τ₂T ^ 2) ^ 2 -
            τ₂T ^ 2 * (τ₂T ^ 2 * (x ⬝ᵥ PC *ᵥ x)) -
            τ₂T * (τ₂T * α) ^ 2 -
            2 * τ₂T * (τ₂T ^ 2 * -(τ₂T * (e ⬝ᵥ (PC *ᵥ x)))) +
            2 * τ₂T ^ 2 * (τ₂T ^ 2 * (z ⬝ᵥ (PC *ᵥ x))) +
            2 * α * τ₂T ^ 2 * (τ₂T * α) =
          τ₂T ^ 4 * (x ⬝ᵥ PC *ᵥ x - γT) + τ₂T ^ 3 * (α ^ 2 - e ⬝ᵥ P *ᵥ e) := by
      rw [← hex_dot]
      ring
    have hid :
        -τ₂T * ((-(τ₂T • e)) ⬝ᵥ P *ᵥ (-(τ₂T • e))) - γT * (τ₂T ^ 2) ^ 2 -
            (τ₂T ^ 2 • (PC *ᵥ x)) ⬝ᵥ PC⁻¹ *ᵥ (τ₂T ^ 2 • (PC *ᵥ x)) -
            τ₂T * (τ₂T * α) ^ 2 -
            2 * τ₂T * ((-(τ₂T • e)) ⬝ᵥ (τ₂T ^ 2 • (PC *ᵥ x))) +
            2 * (τ₂T ^ 2) * (z ⬝ᵥ (τ₂T ^ 2 • (PC *ᵥ x))) +
            2 * α * (τ₂T ^ 2) * (τ₂T * α) =
          τ₂T ^ 4 * (x ⬝ᵥ PC *ᵥ x - γT) + τ₂T ^ 3 * (α ^ 2 - e ⬝ᵥ P *ᵥ e) := by
      simp only [mulVec_neg, mulVec_smul, dotProduct_neg, neg_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hPC_dot]
      exact hstep
    rw [hid] at hquad_nonpos
    have hτ₂T_pow3 : 0 < τ₂T ^ 3 := pow_pos hτ₂T_pos 3
    have hτ₂T_pow4 : 0 < τ₂T ^ 4 := pow_pos hτ₂T_pos 4
    have hrem : 0 ≤ τ₂T ^ 3 * (α ^ 2 - e ⬝ᵥ P *ᵥ e) :=
      mul_nonneg hτ₂T_pow3.le (sub_nonneg.mpr hx)
    have hmain : τ₂T ^ 4 * (x ⬝ᵥ PC *ᵥ x - γT) ≤ 0 := by linarith
    have hsub1 : x ⬝ᵥ PC *ᵥ x - γT ≤ 0 :=
      (mul_le_mul_iff_right₀ hτ₂T_pow4).mp (by simpa using hmain)
    linarith

/-- Constructive existence of positive multipliers `(γ, τ₄)` satisfying
`stageCostLMI plant P K z (K *ᵥ z) α γ τ₄ ≤ 0` whenever `P ≻ 0` and `0 < α`. -/
theorem exists_stageCostLMI_of_posDef
    [Fintype nx] [Fintype nu] [DecidableEq nx] [DecidableEq nu]
    (plant : LFTPlant nx nu nw nc δ nΔ) {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) (z : nx → ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ γ τ₄ : ℝ, 0 < γ ∧ 0 < τ₄ ∧ stageCostLMI plant P K z (K *ᵥ z) α γ τ₄ ≤ 0 := by
  classical
  have hP_symm : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  have hQx_inv : plant.Qx⁻¹.PosDef := posDef_inv plant.hQx_pos
  have hQu_inv : plant.Qu⁻¹.PosDef := posDef_inv plant.hQu_pos
  have hQx_inv_symm : plant.Qx⁻¹.IsSymm := isHermitian_iff_isSymm.mp hQx_inv.isHermitian
  have hQu_inv_symm : plant.Qu⁻¹.IsSymm := isHermitian_iff_isSymm.mp hQu_inv.isHermitian
  let Qeff : Matrix nx nx ℝ := (2 : ℝ) • (plant.Qx + Kᵀ * plant.Qu * K)
  have hQeff_symm : Qeff.IsSymm := by
    rw [IsSymm, transpose_smul, transpose_add, transpose_mul, transpose_mul,
      transpose_transpose, (isHermitian_iff_isSymm.mp plant.hQx_pos.isHermitian).eq,
      (isHermitian_iff_isSymm.mp plant.hQu_pos.isHermitian).eq, ← Matrix.mul_assoc]
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_smul_posDef_le hP hQeff_symm
  let τ₄ : ℝ := (2 * c)⁻¹
  have hτ₄_pos : 0 < τ₄ := by positivity
  let γ : ℝ := 4 * (z ⬝ᵥ plant.Qx *ᵥ z + (K *ᵥ z) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ z)) + α ^ 2 / τ₄
  have hz_Qx : 0 ≤ z ⬝ᵥ plant.Qx *ᵥ z := by
    simpa only [star_trivial] using plant.hQx_pos.posSemidef.dotProduct_mulVec_nonneg z
  have hz_Qu : 0 ≤ (K *ᵥ z) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ z) := by
    simpa only [star_trivial] using plant.hQu_pos.posSemidef.dotProduct_mulVec_nonneg (K *ᵥ z)
  have hγ_pos : 0 < γ := by positivity
  refine ⟨γ, τ₄, hγ_pos, hτ₄_pos, ?_⟩
  rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  refine ⟨isSymm_stageCostLMI plant hP_symm K z (K *ᵥ z) α γ τ₄, ?_⟩
  intro w
  let w₁ : nx → ℝ := fun i ↦ w (Sum.inl (Sum.inl i))
  let w₂ : ℝ := w (Sum.inl (Sum.inr ()))
  let w₃ : nx → ℝ := fun i ↦ w (Sum.inr (Sum.inl (Sum.inl i)))
  let w₄ : nu → ℝ := fun i ↦ w (Sum.inr (Sum.inl (Sum.inr i)))
  let w₅ : ℝ := w (Sum.inr (Sum.inr ()))
  have hvec_eq :
      w = Sum.elim (Sum.elim w₁ fun _ ↦ w₂) (Sum.elim (Sum.elim w₃ w₄) fun _ ↦ w₅) := by
    ext ((i | ⟨⟩) | ((i | i) | ⟨⟩)) <;> rfl
  rw [hvec_eq, dotProduct_stageCostLMI_mulVec]
  let d3 : nx → ℝ := w₃ - 2 • (plant.Qx *ᵥ (τ₄ • w₁ + w₂ • z))
  let d4 : nu → ℝ := w₄ - 2 • (plant.Qu *ᵥ (K *ᵥ (τ₄ • w₁ + w₂ • z)))
  have hd3 : 0 ≤ d3 ⬝ᵥ plant.Qx⁻¹ *ᵥ d3 := by
    simpa only [star_trivial] using hQx_inv.posSemidef.dotProduct_mulVec_nonneg d3
  have hd4 : 0 ≤ d4 ⬝ᵥ plant.Qu⁻¹ *ᵥ d4 := by
    simpa only [star_trivial] using hQu_inv.posSemidef.dotProduct_mulVec_nonneg d4
  have hsplit3 : 0 ≤ w₃ ⬝ᵥ plant.Qx⁻¹ *ᵥ w₃ := by
    simpa only [star_trivial] using hQx_inv.posSemidef.dotProduct_mulVec_nonneg w₃
  have hsplit4 : 0 ≤ w₄ ⬝ᵥ plant.Qu⁻¹ *ᵥ w₄ := by
    simpa only [star_trivial] using hQu_inv.posSemidef.dotProduct_mulVec_nonneg w₄
  have hid3 :
      (1 / 2 : ℝ) * (d3 ⬝ᵥ plant.Qx⁻¹ *ᵥ d3) + (1 / 2 : ℝ) * (w₃ ⬝ᵥ plant.Qx⁻¹ *ᵥ w₃) =
        w₃ ⬝ᵥ plant.Qx⁻¹ *ᵥ w₃ - 2 * τ₄ * (w₁ ⬝ᵥ w₃) - 2 * w₂ * (z ⬝ᵥ w₃) +
          2 * ((τ₄ • w₁ + w₂ • z) ⬝ᵥ plant.Qx *ᵥ (τ₄ • w₁ + w₂ • z)) := by
    have hA : (plant.Qx *ᵥ (τ₄ • w₁ + w₂ • z)) ⬝ᵥ plant.Qx⁻¹ *ᵥ w₃ =
        τ₄ * (w₁ ⬝ᵥ w₃) + w₂ * (z ⬝ᵥ w₃) := by
      rw [dotProduct_comm_of_isSymm hQx_inv_symm, posDef_inv_mul_mulVec plant.hQx_pos,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm w₃ w₁, dotProduct_comm w₃ z]
    have hB : w₃ ⬝ᵥ plant.Qx⁻¹ *ᵥ (plant.Qx *ᵥ (τ₄ • w₁ + w₂ • z)) =
        τ₄ * (w₁ ⬝ᵥ w₃) + w₂ * (z ⬝ᵥ w₃) := by
      rw [posDef_inv_mul_mulVec plant.hQx_pos, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, dotProduct_comm w₃ w₁, dotProduct_comm w₃ z]
    have hC :
        (plant.Qx *ᵥ (τ₄ • w₁ + w₂ • z)) ⬝ᵥ
            plant.Qx⁻¹ *ᵥ (plant.Qx *ᵥ (τ₄ • w₁ + w₂ • z)) =
          (τ₄ • w₁ + w₂ • z) ⬝ᵥ plant.Qx *ᵥ (τ₄ • w₁ + w₂ • z) := by
      rw [posDef_inv_mul_mulVec plant.hQx_pos, dotProduct_comm]
    simp only [d3, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, hA, hB, hC]
    ring
  have hid4 :
      (1 / 2 : ℝ) * (d4 ⬝ᵥ plant.Qu⁻¹ *ᵥ d4) + (1 / 2 : ℝ) * (w₄ ⬝ᵥ plant.Qu⁻¹ *ᵥ w₄) =
        w₄ ⬝ᵥ plant.Qu⁻¹ *ᵥ w₄ - 2 * τ₄ * ((K *ᵥ w₁) ⬝ᵥ w₄) -
          2 * w₂ * ((K *ᵥ z) ⬝ᵥ w₄) +
          2 * ((K *ᵥ (τ₄ • w₁ + w₂ • z)) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ (τ₄ • w₁ + w₂ • z))) := by
    have hA : (plant.Qu *ᵥ (K *ᵥ (τ₄ • w₁ + w₂ • z))) ⬝ᵥ plant.Qu⁻¹ *ᵥ w₄ =
        τ₄ * ((K *ᵥ w₁) ⬝ᵥ w₄) + w₂ * ((K *ᵥ z) ⬝ᵥ w₄) := by
      rw [dotProduct_comm_of_isSymm hQu_inv_symm, posDef_inv_mul_mulVec plant.hQu_pos,
        mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, dotProduct_comm w₄ (K *ᵥ w₁), dotProduct_comm w₄ (K *ᵥ z)]
    have hB : w₄ ⬝ᵥ plant.Qu⁻¹ *ᵥ (plant.Qu *ᵥ (K *ᵥ (τ₄ • w₁ + w₂ • z))) =
        τ₄ * ((K *ᵥ w₁) ⬝ᵥ w₄) + w₂ * ((K *ᵥ z) ⬝ᵥ w₄) := by
      rw [posDef_inv_mul_mulVec plant.hQu_pos, mulVec_add, mulVec_smul, mulVec_smul,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm w₄ (K *ᵥ w₁), dotProduct_comm w₄ (K *ᵥ z)]
    have hC :
        (plant.Qu *ᵥ (K *ᵥ (τ₄ • w₁ + w₂ • z))) ⬝ᵥ
            plant.Qu⁻¹ *ᵥ (plant.Qu *ᵥ (K *ᵥ (τ₄ • w₁ + w₂ • z))) =
          (K *ᵥ (τ₄ • w₁ + w₂ • z)) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ (τ₄ • w₁ + w₂ • z)) := by
      rw [posDef_inv_mul_mulVec plant.hQu_pos, dotProduct_comm]
    simp only [d4, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, hA, hB, hC]
    ring
  have hsum34 :
      2 * ((τ₄ • w₁ + w₂ • z) ⬝ᵥ plant.Qx *ᵥ (τ₄ • w₁ + w₂ • z)) +
          2 * ((K *ᵥ (τ₄ • w₁ + w₂ • z)) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ (τ₄ • w₁ + w₂ • z))) ≤
        2 * τ₄ ^ 2 * (w₁ ⬝ᵥ Qeff *ᵥ w₁) +
          w₂ ^ 2 * (4 * (z ⬝ᵥ plant.Qx *ᵥ z + (K *ᵥ z) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ z))) := by
    have hsub :
        0 ≤ (τ₄ • w₁ - w₂ • z) ⬝ᵥ plant.Qx *ᵥ (τ₄ • w₁ - w₂ • z) +
          (K *ᵥ (τ₄ • w₁ - w₂ • z)) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ (τ₄ • w₁ - w₂ • z)) := by
      have h1 : 0 ≤ (τ₄ • w₁ - w₂ • z) ⬝ᵥ plant.Qx *ᵥ (τ₄ • w₁ - w₂ • z) := by
        simpa only [star_trivial] using
          plant.hQx_pos.posSemidef.dotProduct_mulVec_nonneg (τ₄ • w₁ - w₂ • z)
      have h2 :
          0 ≤ (K *ᵥ (τ₄ • w₁ - w₂ • z)) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ (τ₄ • w₁ - w₂ • z)) := by
        simpa only [star_trivial] using
          plant.hQu_pos.posSemidef.dotProduct_mulVec_nonneg (K *ᵥ (τ₄ • w₁ - w₂ • z))
      linarith
    have hQx_symm : plant.Qx.IsSymm := isHermitian_iff_isSymm.mp plant.hQx_pos.isHermitian
    have hQu_symm : plant.Qu.IsSymm := isHermitian_iff_isSymm.mp plant.hQu_pos.isHermitian
    have hQeff_eq : w₁ ⬝ᵥ Qeff *ᵥ w₁ =
        2 * (w₁ ⬝ᵥ plant.Qx *ᵥ w₁ + (K *ᵥ w₁) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ w₁)) := by
      have hK : w₁ ⬝ᵥ (Kᵀ * plant.Qu * K) *ᵥ w₁ = (K *ᵥ w₁) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ w₁) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      simp only [Qeff, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
        smul_eq_mul, hK]
    rw [hQeff_eq]
    simp only [mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, dotProduct_add,
      sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm_of_isSymm hQx_symm z w₁,
      dotProduct_comm_of_isSymm hQu_symm (K *ᵥ z) (K *ᵥ w₁)] at hsub ⊢
    linarith
  have hQeff_le : w₁ ⬝ᵥ Qeff *ᵥ w₁ ≤ c * (w₁ ⬝ᵥ P *ᵥ w₁) := by
    have hdiff : 0 ≤ w₁ ⬝ᵥ (c • P - Qeff) *ᵥ w₁ := by
      simpa only [star_trivial] using (Matrix.le_iff.mp hc_le).dotProduct_mulVec_nonneg w₁
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hdiff
    linarith
  have hquad1 : 2 * τ₄ ^ 2 * (w₁ ⬝ᵥ Qeff *ᵥ w₁) ≤ τ₄ * (w₁ ⬝ᵥ P *ᵥ w₁) := by
    have hmul : 2 * τ₄ ^ 2 * (w₁ ⬝ᵥ Qeff *ᵥ w₁) ≤ 2 * τ₄ ^ 2 * (c * (w₁ ⬝ᵥ P *ᵥ w₁)) :=
      mul_le_mul_of_nonneg_left hQeff_le (by positivity)
    have hqp : 0 ≤ w₁ ⬝ᵥ P *ᵥ w₁ := by
      simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg w₁
    have hcoef : 2 * τ₄ ^ 2 * c ≤ τ₄ := by
      have heq : 2 * τ₄ ^ 2 * c = τ₄ := by
        dsimp [τ₄]
        field_simp [hc_pos.ne']
      exact heq.le
    calc
      2 * τ₄ ^ 2 * (w₁ ⬝ᵥ Qeff *ᵥ w₁) ≤ 2 * τ₄ ^ 2 * (c * (w₁ ⬝ᵥ P *ᵥ w₁)) := hmul
      _ = (2 * τ₄ ^ 2 * c) * (w₁ ⬝ᵥ P *ᵥ w₁) := by ring
      _ ≤ τ₄ * (w₁ ⬝ᵥ P *ᵥ w₁) := mul_le_mul_of_nonneg_right hcoef hqp
  have hsq5 : 0 ≤ τ₄ * (w₅ - (α / τ₄) * w₂) ^ 2 := mul_nonneg hτ₄_pos.le (sq_nonneg _)
  have hexp5 :
      τ₄ * (w₅ - (α / τ₄) * w₂) ^ 2 =
        τ₄ * w₅ ^ 2 - 2 * α * w₂ * w₅ + (α ^ 2 / τ₄) * w₂ ^ 2 := by
    field_simp [hτ₄_pos.ne']
    ring
  have hγ_eq :
      w₂ ^ 2 * (4 * (z ⬝ᵥ plant.Qx *ᵥ z + (K *ᵥ z) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ z))) +
          (α ^ 2 / τ₄) * w₂ ^ 2 = γ * w₂ ^ 2 := by
    dsimp [γ]
    ring
  linarith

/-- Constructive existence of positive multipliers `(γT, τ₂T)` satisfying
`termCostLMI P PC z α γT τ₂T ≤ 0` whenever `P ≻ 0`, `PC ≻ 0`, and `0 < α`. -/
theorem exists_termCostLMI_of_posDef
    [Fintype nx] [DecidableEq nx]
    {P PC : Matrix nx nx ℝ} (hP : P.PosDef) (hPC : PC.PosDef)
    (z : nx → ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ γT τ₂T : ℝ, 0 < γT ∧ 0 < τ₂T ∧ termCostLMI P PC z α γT τ₂T ≤ 0 := by
  classical
  have hP_symm : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  have hPC_symm : PC.IsSymm := isHermitian_iff_isSymm.mp hPC.isHermitian
  have hPC_inv : PC⁻¹.PosDef := posDef_inv hPC
  have hPC_inv_symm : PC⁻¹.IsSymm := isHermitian_iff_isSymm.mp hPC_inv.isHermitian
  let Qeff : Matrix nx nx ℝ := (2 : ℝ) • PC
  have hQeff_symm : Qeff.IsSymm := by
    rw [IsSymm, transpose_smul, hPC_symm.eq]
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_smul_posDef_le hP hQeff_symm
  let τ₂T : ℝ := (2 * c)⁻¹
  have hτ₂T_pos : 0 < τ₂T := by positivity
  let γT : ℝ := 4 * (z ⬝ᵥ PC *ᵥ z) + α ^ 2 / τ₂T
  have hz_PC : 0 ≤ z ⬝ᵥ PC *ᵥ z := by
    simpa only [star_trivial] using hPC.posSemidef.dotProduct_mulVec_nonneg z
  have hγT_pos : 0 < γT := by positivity
  refine ⟨γT, τ₂T, hγT_pos, hτ₂T_pos, ?_⟩
  rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  refine ⟨isSymm_termCostLMI hP_symm hPC_inv_symm z α γT τ₂T, ?_⟩
  intro w
  let w₁ : nx → ℝ := fun i ↦ w (Sum.inl (Sum.inl i))
  let w₂ : ℝ := w (Sum.inl (Sum.inr ()))
  let w₃ : nx → ℝ := fun i ↦ w (Sum.inr (Sum.inl i))
  let w₄ : ℝ := w (Sum.inr (Sum.inr ()))
  have hvec_eq :
      w = Sum.elim (Sum.elim w₁ fun _ ↦ w₂) (Sum.elim w₃ fun _ ↦ w₄) := by
    ext ((i | ⟨⟩) | (i | ⟨⟩)) <;> rfl
  rw [hvec_eq, dotProduct_termCostLMI_mulVec]
  let diff3 : nx → ℝ := w₃ - 2 • (PC *ᵥ (-(τ₂T • w₁) + w₂ • z))
  have hdiff3 : 0 ≤ diff3 ⬝ᵥ PC⁻¹ *ᵥ diff3 := by
    simpa only [star_trivial] using hPC_inv.posSemidef.dotProduct_mulVec_nonneg diff3
  have hsplit3 : 0 ≤ w₃ ⬝ᵥ PC⁻¹ *ᵥ w₃ := by
    simpa only [star_trivial] using hPC_inv.posSemidef.dotProduct_mulVec_nonneg w₃
  have hid3 :
      (1 / 2 : ℝ) * (diff3 ⬝ᵥ PC⁻¹ *ᵥ diff3) + (1 / 2 : ℝ) * (w₃ ⬝ᵥ PC⁻¹ *ᵥ w₃) =
        w₃ ⬝ᵥ PC⁻¹ *ᵥ w₃ + 2 * τ₂T * (w₁ ⬝ᵥ w₃) - 2 * w₂ * (z ⬝ᵥ w₃) +
          2 * ((-(τ₂T • w₁) + w₂ • z) ⬝ᵥ PC *ᵥ (-(τ₂T • w₁) + w₂ • z)) := by
    have hA : (PC *ᵥ (-(τ₂T • w₁) + w₂ • z)) ⬝ᵥ PC⁻¹ *ᵥ w₃ =
        -(τ₂T * (w₁ ⬝ᵥ w₃)) + w₂ * (z ⬝ᵥ w₃) := by
      rw [dotProduct_comm_of_isSymm hPC_inv_symm, posDef_inv_mul_mulVec hPC,
        dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm w₃ w₁, dotProduct_comm w₃ z]
    have hB : w₃ ⬝ᵥ PC⁻¹ *ᵥ (PC *ᵥ (-(τ₂T • w₁) + w₂ • z)) =
        -(τ₂T * (w₁ ⬝ᵥ w₃)) + w₂ * (z ⬝ᵥ w₃) := by
      rw [posDef_inv_mul_mulVec hPC, dotProduct_add, dotProduct_neg, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm w₃ w₁, dotProduct_comm w₃ z]
    have hC :
        (PC *ᵥ (-(τ₂T • w₁) + w₂ • z)) ⬝ᵥ
            PC⁻¹ *ᵥ (PC *ᵥ (-(τ₂T • w₁) + w₂ • z)) =
          (-(τ₂T • w₁) + w₂ • z) ⬝ᵥ PC *ᵥ (-(τ₂T • w₁) + w₂ • z) := by
      rw [posDef_inv_mul_mulVec hPC, dotProduct_comm]
    simp only [diff3, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, hA, hB, hC]
    ring
  have hsum3 :
      2 * ((-(τ₂T • w₁) + w₂ • z) ⬝ᵥ PC *ᵥ (-(τ₂T • w₁) + w₂ • z)) ≤
        2 * τ₂T ^ 2 * (w₁ ⬝ᵥ Qeff *ᵥ w₁) + w₂ ^ 2 * (4 * (z ⬝ᵥ PC *ᵥ z)) := by
    have hsub : 0 ≤ (τ₂T • w₁ + w₂ • z) ⬝ᵥ PC *ᵥ (τ₂T • w₁ + w₂ • z) := by
      simpa only [star_trivial] using
        hPC.posSemidef.dotProduct_mulVec_nonneg (τ₂T • w₁ + w₂ • z)
    have hQeff_eq : w₁ ⬝ᵥ Qeff *ᵥ w₁ = 2 * (w₁ ⬝ᵥ PC *ᵥ w₁) := by
      simp [Qeff, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hQeff_eq]
    simp only [mulVec_add, mulVec_neg, mulVec_smul, add_dotProduct, dotProduct_add,
      neg_dotProduct, dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm_of_isSymm hPC_symm z w₁] at hsub ⊢
    linarith
  have hQeff_le : w₁ ⬝ᵥ Qeff *ᵥ w₁ ≤ c * (w₁ ⬝ᵥ P *ᵥ w₁) := by
    have hdiff : 0 ≤ w₁ ⬝ᵥ (c • P - Qeff) *ᵥ w₁ := by
      simpa only [star_trivial] using (Matrix.le_iff.mp hc_le).dotProduct_mulVec_nonneg w₁
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hdiff
    linarith
  have hquad1 : 2 * τ₂T ^ 2 * (w₁ ⬝ᵥ Qeff *ᵥ w₁) ≤ τ₂T * (w₁ ⬝ᵥ P *ᵥ w₁) := by
    have hmul : 2 * τ₂T ^ 2 * (w₁ ⬝ᵥ Qeff *ᵥ w₁) ≤ 2 * τ₂T ^ 2 * (c * (w₁ ⬝ᵥ P *ᵥ w₁)) :=
      mul_le_mul_of_nonneg_left hQeff_le (by positivity)
    have hqp : 0 ≤ w₁ ⬝ᵥ P *ᵥ w₁ := by
      simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg w₁
    have hcoef : 2 * τ₂T ^ 2 * c ≤ τ₂T := by
      have heq : 2 * τ₂T ^ 2 * c = τ₂T := by
        dsimp [τ₂T]
        field_simp [hc_pos.ne']
      exact heq.le
    calc
      2 * τ₂T ^ 2 * (w₁ ⬝ᵥ Qeff *ᵥ w₁) ≤ 2 * τ₂T ^ 2 * (c * (w₁ ⬝ᵥ P *ᵥ w₁)) := hmul
      _ = (2 * τ₂T ^ 2 * c) * (w₁ ⬝ᵥ P *ᵥ w₁) := by ring
      _ ≤ τ₂T * (w₁ ⬝ᵥ P *ᵥ w₁) := mul_le_mul_of_nonneg_right hcoef hqp
  have hsq4 : 0 ≤ τ₂T * (w₄ - (α / τ₂T) * w₂) ^ 2 := mul_nonneg hτ₂T_pos.le (sq_nonneg _)
  have hexp4 :
      τ₂T * (w₄ - (α / τ₂T) * w₂) ^ 2 =
        τ₂T * w₄ ^ 2 - 2 * α * w₂ * w₄ + (α ^ 2 / τ₂T) * w₂ ^ 2 := by
    field_simp [hτ₂T_pos.ne']
    ring
  have hγT_eq : w₂ ^ 2 * (4 * (z ⬝ᵥ PC *ᵥ z)) + (α ^ 2 / τ₂T) * w₂ ^ 2 = γT * w₂ ^ 2 := by
    dsimp [γT]
    ring
  linarith

end CostReformulations

end Papers.arxiv_2204_02134
