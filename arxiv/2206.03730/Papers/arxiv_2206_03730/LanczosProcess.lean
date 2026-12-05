module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Cipolla, S. Pozza, M. Redivo-Zaglia, N.
   Van Buggenhout, "A Lanczos-type procedure for tensors", arXiv:2206.03730 (v1),
   https://arxiv.org/abs/2206.03730. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2206_03730.KrylovSubspaces

/-!
# Non-Hermitian Tensor Lanczos Process, Jacobi Tensor, and Three-Term Recurrences

This file formalizes the non-Hermitian tensor Lanczos process with invertible slice-matrix
rescaling, its `⋆`-biorthonormality and Krylov spanning properties, the sparse 4-mode Jacobi
tensor, the compact 4-mode three-term recurrence representation, and the superdiagonal index-shift
counterexample from Section 3.2 and Section 3.3 of `arXiv:2206.03730` (`arXiv:2206.03730v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_03730.jacobiTensor`, `Papers.arxiv_2206_03730.residualTensorV`,
  `Papers.arxiv_2206_03730.residualTensorW`: sparse block-tridiagonal 4-mode Jacobi tensor and
  rank-one residual 4-mode tensors.
* `Papers.arxiv_2206_03730.lanczosRec`, `Papers.arxiv_2206_03730.lanczosV`,
  `Papers.arxiv_2206_03730.lanczosW`, `Papers.arxiv_2206_03730.lanczosAlpha`,
  `Papers.arxiv_2206_03730.lanczosBeta`, `Papers.arxiv_2206_03730.lanczosVHat`,
  `Papers.arxiv_2206_03730.lanczosWHat`, `Papers.arxiv_2206_03730.IsBreakdownFreeLanczos`:
  0-indexed non-Hermitian tensor Lanczos recurrence and breakdown-free predicate.
* `Papers.arxiv_2206_03730.lanczos_isStarBiorthonormal`,
  `Papers.arxiv_2206_03730.lanczos_span_eq_krylovSubspace`,
  `Papers.arxiv_2206_03730.lanczos_step_recurrence_unrescaled`,
  `Papers.arxiv_2206_03730.lanczos_three_term_recurrence_V`,
  `Papers.arxiv_2206_03730.lanczos_three_term_recurrence_W`,
  `Papers.arxiv_2206_03730.lanczos_three_term_recurrence_normalized`,
  `Papers.arxiv_2206_03730.lanczos_jacobiTensor_eq_proj`,
  `Papers.arxiv_2206_03730.unshifted_jacobiTensor_superdiag_counterexample`: biorthonormality,
  Krylov spanning, compact recurrences, Petrov–Galerkin projection, and superdiagonal index
  counterexample.

## Source correspondence

* Section 3.2 (`sec:tensorLanczos`, `alg:Lanczos`, `eq:3r`, `eq:3r:coeff`, lines 322–389 in
  `arXiv:2206.03730v1`): `lanczosRec`, `lanczosV`, `lanczosW`, `lanczosAlpha`, `lanczosBeta`,
  `lanczosVHat`, `lanczosWHat`, `IsBreakdownFreeLanczos`, `lanczos_isStarBiorthonormal`,
  `lanczosBeta_eq_starHyperVecInner`, `lanczos_gamma_eq_starHyperVecInner`,
  `lanczos_step_recurrence_unrescaled`, `lanczos_span_eq_krylovSubspace`.
* Section 3.3 (`sec:tensorLanczosProperties`, `eq:Tcoeff`, `thm:3TRR`, `eq:recurrences`,
  `eq:tridiagproj`, lines 391–447): `jacobiTensor`, `residualTensorV`, `residualTensorW`,
  `lanczos_three_term_recurrence_V`, `lanczos_three_term_recurrence_W`,
  `lanczos_three_term_recurrence_normalized`, `lanczos_jacobiTensor_eq_proj`.

## Formalization Notes

* In Section 3.3 Eq. `(eq:Tcoeff)` (line 396 of `arXiv:2206.03730v1`), the superdiagonal slice of
  `𝒯_n` at `i₂ = i₁ + 1` (`1 ≤ i₁ ≤ n - 1` in 1-based indexing) is written as `γ_{i₁}` rather than
  `γ_{i₁ + 1}` (`= γ_{i₂}`). In Algorithm 1 (`alg:Lanczos`, lines 335–340), step `k` subtracts
  `V_{k-1} × γ_k` (`γ_1` multiplies `V_0 = 0`, while `V_1` at `k = 2` is multiplied by `γ_2`) and
  rescales `W_{k+1}^D = γ_{k+1}⁻¹ × Ŵ_{k+1}^D`. Thus the `(i₁, i₁ + 1)` superdiagonal slice needed
  for Theorem 1 (`thm:3TRR`) is `γ_{i₁ + 1}` (`γ i₂.1` in 0-based indexing); using `γ_{i₁}` fails
  for non-constant `γ`, as witnessed over `ℂ` in `unshifted_jacobiTensor_superdiag_counterexample`.
-/

public section

namespace Papers.arxiv_2206_03730

open scoped Matrix

/-! ### Sparse 4-Mode Jacobi Tensor and Residual Tensors -/

section JacobiAndResiduals

variable {R : Type*} [Zero R] {N M : ℕ}

/-- The sparse `n × n × M × M` block-tridiagonal Jacobi tensor `𝒯_n` with 0-indexed diagonal `α`,
subdiagonal `β` (`i₁ = i₂ + 1`), and superdiagonal `γ i₂.1` (`i₂ = i₁ + 1`). -/
def jacobiTensor (n : ℕ) (α β γ : ℕ → Matrix (Fin M) (Fin M) R) : Tensor4 R n n M :=
  Matrix.of fun i₁ i₂ ↦
    if i₁.1 = i₂.1 then α i₁.1 else if i₂.1 = i₁.1 + 1 then γ i₂.1
    else if i₁.1 = i₂.1 + 1 then β i₁.1 else 0

theorem jacobiTensor_def (n : ℕ) (α β γ : ℕ → Matrix (Fin M) (Fin M) R) :
    jacobiTensor n α β γ = Matrix.of fun i₁ i₂ ↦
      if i₁.1 = i₂.1 then α i₁.1 else if i₂.1 = i₁.1 + 1 then γ i₂.1
      else if i₁.1 = i₂.1 + 1 then β i₁.1 else 0 := by rfl

@[simp, grind =]
theorem jacobiTensor_apply (n : ℕ) (α β γ : ℕ → Matrix (Fin M) (Fin M) R) (i₁ i₂ : Fin n) :
    jacobiTensor n α β γ i₁ i₂ =
      if i₁.1 = i₂.1 then α i₁.1 else if i₂.1 = i₁.1 + 1 then γ i₂.1
      else if i₁.1 = i₂.1 + 1 then β i₁.1 else 0 := by rfl

/-- Diagonal entry of `jacobiTensor`. -/
theorem jacobiTensor_diag (n : ℕ) (α β γ : ℕ → Matrix (Fin M) (Fin M) R) (i : Fin n) :
    jacobiTensor n α β γ i i = α i.1 := by simp

/-- Superdiagonal entry `i₂.1 = i₁.1 + 1` of `jacobiTensor`. -/
theorem jacobiTensor_superdiag {n : ℕ} (α β γ : ℕ → Matrix (Fin M) (Fin M) R) {i₁ i₂ : Fin n}
    (h : i₂.1 = i₁.1 + 1) : jacobiTensor n α β γ i₁ i₂ = γ i₂.1 := by
  rw [jacobiTensor_apply]; split_ifs <;> first | omega | rfl

/-- Subdiagonal entry `i₁.1 = i₂.1 + 1` of `jacobiTensor`. -/
theorem jacobiTensor_subdiag {n : ℕ} (α β γ : ℕ → Matrix (Fin M) (Fin M) R) {i₁ i₂ : Fin n}
    (h : i₁.1 = i₂.1 + 1) : jacobiTensor n α β γ i₁ i₂ = β i₁.1 := by
  rw [jacobiTensor_apply]; split_ifs <;> first | omega | rfl

/-- Off-tridiagonal entries of `jacobiTensor` vanish whenever `|i₁ - i₂| > 1`. -/
theorem jacobiTensor_eq_zero_of_dist_gt_one {n : ℕ} (α β γ : ℕ → Matrix (Fin M) (Fin M) R)
    {i₁ i₂ : Fin n} (h : 1 < Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ))) :
    jacobiTensor n α β γ i₁ i₂ = 0 := by
  rw [jacobiTensor_apply]; split_ifs <;> first | omega | rfl

/-- Right residual 4-mode tensor `𝒱̃_n`, placing `V_last` in the final column `k.1 + 1 = n`. -/
def residualTensorV (n : ℕ) (V_last : HyperVec R N M) : Tensor4 R N n M :=
  Matrix.of fun i k ↦ if k.1 + 1 = n then V_last i else 0

theorem residualTensorV_def (n : ℕ) (V_last : HyperVec R N M) :
    residualTensorV n V_last = Matrix.of fun i k ↦ if k.1 + 1 = n then V_last i else 0 := by rfl
@[simp, grind =]
theorem residualTensorV_apply (n : ℕ) (V_last : HyperVec R N M) (i : Fin N) (k : Fin n) :
    residualTensorV n V_last i k = if k.1 + 1 = n then V_last i else 0 := by rfl

/-- Left residual 4-mode tensor `𝒲̃_n`, placing `W_last` in the final row `k.1 + 1 = n`. -/
def residualTensorW (n : ℕ) (W_last : HyperVec R N M) : Tensor4 R n N M :=
  Matrix.of fun k i ↦ if k.1 + 1 = n then W_last i else 0

theorem residualTensorW_def (n : ℕ) (W_last : HyperVec R N M) :
    residualTensorW n W_last = Matrix.of fun k i ↦ if k.1 + 1 = n then W_last i else 0 := by rfl
@[simp, grind =]
theorem residualTensorW_apply (n : ℕ) (W_last : HyperVec R N M) (k : Fin n) (i : Fin N) :
    residualTensorW n W_last k i = if k.1 + 1 = n then W_last i else 0 := by rfl

end JacobiAndResiduals

/-! ### Non-Hermitian Tensor Lanczos Process and Three-Term Recurrences -/

section LanczosDefs

variable {R : Type*} [CommRing R] [Star R] {N M : ℕ}
  (𝒜 : Tensor4 R N N M) (v w : Fin N → R) (γ : ℕ → Matrix (Fin M) (Fin M) R)

private noncomputable def lanczosState :
    ℕ → HyperVec R N M × HyperVec R N M × HyperVec R N M × HyperVec R N M ×
      Matrix (Fin M) (Fin M) R
  | 0 => (v ⊗ᵢ 1, dualVecToHyperVec w 1, 0, 0, 0)
  | k + 1 =>
    let st := lanczosState k
    let Vk := st.1; let Wk := st.2.1; let alphak := Wk ⋆ₕ (𝒜 ⋆ᵥ Vk)
    let WHatNext := (Wk ᵥ⋆ 𝒜) - (alphak ᵥ× Wk) - (if k = 0 then 0 else st.2.2.2.2 ᵥ× st.2.2.2.1)
    let VHatNext := (𝒜 ⋆ᵥ Vk) - (Vk ×ᵥ alphak) - (if k = 0 then 0 else st.2.2.1 ×ᵥ γ k)
    let betaNext := (γ (k + 1))⁻¹ * (WHatNext ⋆ₕ VHatNext)
    (VHatNext ×ᵥ betaNext⁻¹, (γ (k + 1))⁻¹ ᵥ× WHatNext, Vk, Wk, betaNext)

/-- Bundled 0-indexed primal and dual hypervector pair `(V_k, W_k^D)` of the Lanczos process. -/
noncomputable def lanczosRec (k : ℕ) : HyperVec R N M × HyperVec R N M :=
  ((lanczosState 𝒜 v w γ k).1, (lanczosState 𝒜 v w γ k).2.1)

/-- The `k`-th normalized primal Lanczos hypervector `V_k` (`V_0 = v ⊗ᵢ 1`). -/
noncomputable def lanczosV (k : ℕ) : HyperVec R N M := (lanczosRec 𝒜 v w γ k).1

/-- The `k`-th normalized dual Lanczos hypervector `W_k^D` (`W_0^D = dualVecToHyperVec w 1`). -/
noncomputable def lanczosW (k : ℕ) : HyperVec R N M := (lanczosRec 𝒜 v w γ k).2

/-- Diagonal recurrence matrix `α_k = W_k^D ⋆ₕ (𝒜 ⋆ᵥ V_k)`. -/
noncomputable def lanczosAlpha (k : ℕ) : Matrix (Fin M) (Fin M) R :=
  lanczosW 𝒜 v w γ k ⋆ₕ (𝒜 ⋆ᵥ lanczosV 𝒜 v w γ k)

/-- Subdiagonal normalization matrix `β_k` (`β_0 = 0`,
`β_{k+1} = γ_{k+1}⁻¹ * (Ŵ_{k+1}^D ⋆ₕ V̂_{k+1})`). -/
noncomputable def lanczosBeta (k : ℕ) : Matrix (Fin M) (Fin M) R :=
  (lanczosState 𝒜 v w γ k).2.2.2.2

/-- Unnormalized dual residual hypervector `Ŵ_k^D`. -/
noncomputable def lanczosWHat : ℕ → HyperVec R N M
  | 0 => dualVecToHyperVec w 1
  | k + 1 =>
    (lanczosW 𝒜 v w γ k ᵥ⋆ 𝒜) - (lanczosAlpha 𝒜 v w γ k ᵥ× lanczosW 𝒜 v w γ k) -
      (if k = 0 then 0 else lanczosBeta 𝒜 v w γ k ᵥ× lanczosW 𝒜 v w γ (k - 1))

/-- Unnormalized primal residual hypervector `V̂_k`. -/
noncomputable def lanczosVHat : ℕ → HyperVec R N M
  | 0 => v ⊗ᵢ 1
  | k + 1 =>
    (𝒜 ⋆ᵥ lanczosV 𝒜 v w γ k) - (lanczosV 𝒜 v w γ k ×ᵥ lanczosAlpha 𝒜 v w γ k) -
      (if k = 0 then 0 else lanczosV 𝒜 v w γ (k - 1) ×ᵥ γ k)

@[simp] theorem lanczosV_zero : lanczosV 𝒜 v w γ 0 = v ⊗ᵢ 1 := by rfl
@[simp] theorem lanczosW_zero : lanczosW 𝒜 v w γ 0 = dualVecToHyperVec w 1 := by rfl
@[simp] theorem lanczosBeta_zero : lanczosBeta 𝒜 v w γ 0 = 0 := by rfl
theorem lanczosAlpha_def (k : ℕ) :
    lanczosAlpha 𝒜 v w γ k = lanczosW 𝒜 v w γ k ⋆ₕ (𝒜 ⋆ᵥ lanczosV 𝒜 v w γ k) := by rfl

/-- Equivalent dual-parenthesized expression `(W_k^D ᵥ⋆ 𝒜) ⋆ₕ V_k` for `lanczosAlpha`. -/
theorem lanczosAlpha_eq_left (k : ℕ) :
    lanczosAlpha 𝒜 v w γ k = (lanczosW 𝒜 v w γ k ᵥ⋆ 𝒜) ⋆ₕ lanczosV 𝒜 v w γ k := by
  exact (starHyperVec_assoc _ 𝒜 _).symm

theorem lanczosWHat_succ (k : ℕ) :
    lanczosWHat 𝒜 v w γ (k + 1) =
      (lanczosW 𝒜 v w γ k ᵥ⋆ 𝒜) - (lanczosAlpha 𝒜 v w γ k ᵥ× lanczosW 𝒜 v w γ k) -
        (if k = 0 then 0 else lanczosBeta 𝒜 v w γ k ᵥ× lanczosW 𝒜 v w γ (k - 1)) := by rfl
theorem lanczosVHat_succ (k : ℕ) :
    lanczosVHat 𝒜 v w γ (k + 1) =
      (𝒜 ⋆ᵥ lanczosV 𝒜 v w γ k) - (lanczosV 𝒜 v w γ k ×ᵥ lanczosAlpha 𝒜 v w γ k) -
        (if k = 0 then 0 else lanczosV 𝒜 v w γ (k - 1) ×ᵥ γ k) := by rfl
theorem lanczosBeta_succ (k : ℕ) :
    lanczosBeta 𝒜 v w γ (k + 1) =
      (γ (k + 1))⁻¹ * (lanczosWHat 𝒜 v w γ (k + 1) ⋆ₕ lanczosVHat 𝒜 v w γ (k + 1)) := by
  cases k <;> rfl
theorem lanczosV_succ (k : ℕ) :
    lanczosV 𝒜 v w γ (k + 1) =
      lanczosVHat 𝒜 v w γ (k + 1) ×ᵥ (lanczosBeta 𝒜 v w γ (k + 1))⁻¹ := by cases k <;> rfl
theorem lanczosW_succ (k : ℕ) :
    lanczosW 𝒜 v w γ (k + 1) = (γ (k + 1))⁻¹ ᵥ× lanczosWHat 𝒜 v w γ (k + 1) := by cases k <;> rfl

/-- Breakdown-free condition generating the first `n` normalized Lanczos basis pairs:
`star w ⬝ᵥ v = 1` together with invertibility of `γ_k` and `β_k` for all `1 ≤ k < n`. -/
def IsBreakdownFreeLanczos (n : ℕ) : Prop :=
  star w ⬝ᵥ v = 1 ∧ ∀ k, 1 ≤ k → k < n → IsUnit (γ k) ∧ IsUnit (lanczosBeta 𝒜 v w γ k)

theorem isBreakdownFreeLanczos_def (n : ℕ) :
    IsBreakdownFreeLanczos 𝒜 v w γ n ↔
      star w ⬝ᵥ v = 1 ∧ ∀ k, 1 ≤ k → k < n → IsUnit (γ k) ∧ IsUnit (lanczosBeta 𝒜 v w γ k) := by
  rfl

end LanczosDefs

private lemma mul_inv_of_isUnit {R : Type*} [CommRing R] {M : ℕ} {A : Matrix (Fin M) (Fin M) R}
    (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma inv_mul_of_isUnit {R : Type*} [CommRing R] {M : ℕ} {A : Matrix (Fin M) (Fin M) R}
    (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

section LanczosTheorems

variable {R : Type*} [CommRing R] [Star R] {N M : ℕ}
  {𝒜 : Tensor4 R N N M} {v w : Fin N → R} {γ : ℕ → Matrix (Fin M) (Fin M) R}

theorem IsBreakdownFreeLanczos.mono {m n : ℕ} (hmn : m ≤ n)
    (h : IsBreakdownFreeLanczos 𝒜 v w γ n) : IsBreakdownFreeLanczos 𝒜 v w γ m := by
  exact ⟨h.1, fun k hk1 hkm ↦ h.2 k hk1 (lt_of_lt_of_le hkm hmn)⟩

/-- Whenever `lanczosBeta 𝒜 v w γ (k + 1)` is invertible, `V̂_{k+1} = V_{k+1} ×ᵥ β_{k+1}`. -/
theorem lanczosVHat_eq_lanczosV_hyperVecMatRight {k : ℕ}
    (hβ : IsUnit (lanczosBeta 𝒜 v w γ (k + 1))) :
    lanczosVHat 𝒜 v w γ (k + 1) =
      lanczosV 𝒜 v w γ (k + 1) ×ᵥ lanczosBeta 𝒜 v w γ (k + 1) := by
  rw [lanczosV_succ, hyperVecMatRight_hyperVecMatRight, inv_mul_of_isUnit hβ, hyperVecMatRight_one]

/-- Whenever `γ (k + 1)` is invertible, `Ŵ_{k+1}^D = γ_{k+1} ᵥ× W_{k+1}^D`. -/
theorem lanczosWHat_eq_hyperVecMatLeft_lanczosW {k : ℕ} (hγ : IsUnit (γ (k + 1))) :
    lanczosWHat 𝒜 v w γ (k + 1) = γ (k + 1) ᵥ× lanczosW 𝒜 v w γ (k + 1) := by
  rw [lanczosW_succ, hyperVecMatLeft_hyperVecMatLeft, mul_inv_of_isUnit hγ, one_hyperVecMatLeft]

/-- Stepwise primal three-term recurrence when `β_{k+1}` is invertible. -/
theorem lanczos_step_recurrence_V {k : ℕ} (hβ : IsUnit (lanczosBeta 𝒜 v w γ (k + 1))) :
    𝒜 ⋆ᵥ lanczosV 𝒜 v w γ k =
      lanczosV 𝒜 v w γ k ×ᵥ lanczosAlpha 𝒜 v w γ k +
        (if k = 0 then 0 else lanczosV 𝒜 v w γ (k - 1) ×ᵥ γ k) +
        lanczosV 𝒜 v w γ (k + 1) ×ᵥ lanczosBeta 𝒜 v w γ (k + 1) := by
  rw [← lanczosVHat_eq_lanczosV_hyperVecMatRight hβ, lanczosVHat_succ]; abel

/-- Stepwise dual three-term recurrence when `γ_{k+1}` is invertible. -/
theorem lanczos_step_recurrence_W {k : ℕ} (hγ : IsUnit (γ (k + 1))) :
    lanczosW 𝒜 v w γ k ᵥ⋆ 𝒜 =
      lanczosAlpha 𝒜 v w γ k ᵥ× lanczosW 𝒜 v w γ k +
        (if k = 0 then 0 else lanczosBeta 𝒜 v w γ k ᵥ× lanczosW 𝒜 v w γ (k - 1)) +
        γ (k + 1) ᵥ× lanczosW 𝒜 v w γ (k + 1) := by
  rw [← lanczosWHat_eq_hyperVecMatLeft_lanczosW hγ, lanczosWHat_succ]; abel

/-- Unrescaled (`γ = fun _ ↦ 1`) three-term recurrences:
`W_{k+1}^D = W_k^D ᵥ⋆ 𝒜 - α_k ᵥ× W_k^D - β_k ᵥ× W_{k-1}^D` and
`V_{k+1} ×ᵥ β_{k+1} = 𝒜 ⋆ᵥ V_k - V_k ×ᵥ α_k - V_{k-1}`. -/
theorem lanczos_step_recurrence_unrescaled (𝒜 : Tensor4 R N N M) (v w : Fin N → R) (k : ℕ)
    (hβ : IsUnit (lanczosBeta 𝒜 v w (fun _ ↦ 1) (k + 1))) :
    lanczosW 𝒜 v w (fun _ ↦ 1) (k + 1) =
        (lanczosW 𝒜 v w (fun _ ↦ 1) k ᵥ⋆ 𝒜) -
          (lanczosAlpha 𝒜 v w (fun _ ↦ 1) k ᵥ× lanczosW 𝒜 v w (fun _ ↦ 1) k) -
          (if k = 0 then 0 else
            lanczosBeta 𝒜 v w (fun _ ↦ 1) k ᵥ× lanczosW 𝒜 v w (fun _ ↦ 1) (k - 1)) ∧
      lanczosV 𝒜 v w (fun _ ↦ 1) (k + 1) ×ᵥ lanczosBeta 𝒜 v w (fun _ ↦ 1) (k + 1) =
        (𝒜 ⋆ᵥ lanczosV 𝒜 v w (fun _ ↦ 1) k) -
          (lanczosV 𝒜 v w (fun _ ↦ 1) k ×ᵥ lanczosAlpha 𝒜 v w (fun _ ↦ 1) k) -
          (if k = 0 then 0 else lanczosV 𝒜 v w (fun _ ↦ 1) (k - 1)) := by
  refine ⟨?_, ?_⟩
  · have hW := lanczosWHat_eq_hyperVecMatLeft_lanczosW
      (𝒜 := 𝒜) (v := v) (w := w) (γ := fun _ ↦ 1) (k := k) isUnit_one
    rw [one_hyperVecMatLeft] at hW
    rw [← hW, lanczosWHat_succ]
  · rw [← lanczosVHat_eq_lanczosV_hyperVecMatRight hβ, lanczosVHat_succ]
    by_cases hk : k = 0 <;> simp [hk]

private lemma lanczosWHat_orth_of_biorth {k : ℕ}
    (hbio : ∀ i j, i ≤ k → j ≤ k →
      lanczosW 𝒜 v w γ i ⋆ₕ lanczosV 𝒜 v w γ j = if i = j then 1 else 0)
    (hunit : ∀ r, 1 ≤ r → r ≤ k → IsUnit (γ r) ∧ IsUnit (lanczosBeta 𝒜 v w γ r)) :
    ∀ j ≤ k, lanczosWHat 𝒜 v w γ (k + 1) ⋆ₕ lanczosV 𝒜 v w γ j = 0 := by
  intro j hj
  rw [lanczosWHat_succ, sub_starHyperVecInner, sub_starHyperVecInner, starHyperVec_assoc,
    hyperVecMatLeft_starHyperVecInner]
  rcases eq_or_lt_of_le hj with rfl | hjlt
  · have hjj : lanczosW 𝒜 v w γ j ⋆ₕ lanczosV 𝒜 v w γ j = 1 := by simpa using hbio j j le_rfl le_rfl
    rw [← lanczosAlpha_def, hjj, mul_one, sub_self, zero_sub, neg_eq_zero]
    split_ifs with hj0
    · simp
    · rw [hyperVecMatLeft_starHyperVecInner, hbio (j - 1) j (Nat.sub_le j 1) le_rfl]
      split_ifs <;> first | omega | simp
  · have hβj : IsUnit (lanczosBeta 𝒜 v w γ (j + 1)) := (hunit (j + 1) (by omega) (by omega)).2
    rw [lanczos_step_recurrence_V hβj, starHyperVecInner_add, starHyperVecInner_add,
      starHyperVecInner_hyperVecMatRight, starHyperVecInner_hyperVecMatRight,
      hbio k j le_rfl (by omega), hbio k (j + 1) le_rfl (by omega)]
    have hmid : (lanczosW 𝒜 v w γ k ⋆ₕ
        (if j = 0 then 0 else lanczosV 𝒜 v w γ (j - 1) ×ᵥ γ j)) = 0 := by
      split_ifs with hj0
      · exact starHyperVecInner_zero _
      · rw [starHyperVecInner_hyperVecMatRight, hbio k (j - 1) le_rfl (by omega)]
        split_ifs <;> first | omega | simp
    have hlast : ((if k = 0 then 0 else lanczosBeta 𝒜 v w γ k ᵥ× lanczosW 𝒜 v w γ (k - 1)) ⋆ₕ
        lanczosV 𝒜 v w γ j) = if k = j + 1 then lanczosBeta 𝒜 v w γ k else 0 := by
      by_cases hk0 : k = 0
      · omega
      · simp only [hk0, ↓reduceIte]
        rw [hyperVecMatLeft_starHyperVecInner, hbio (k - 1) j (by omega) (by omega)]
        split_ifs <;> first | omega | simp
    rw [hmid, hlast]
    have hne : k ≠ j := by omega
    by_cases hkj : k = j + 1 <;> simp [hne, hkj]

private lemma lanczosVHat_orth_of_biorth {k : ℕ}
    (hbio : ∀ i j, i ≤ k → j ≤ k →
      lanczosW 𝒜 v w γ i ⋆ₕ lanczosV 𝒜 v w γ j = if i = j then 1 else 0)
    (hunit : ∀ r, 1 ≤ r → r ≤ k → IsUnit (γ r) ∧ IsUnit (lanczosBeta 𝒜 v w γ r)) :
    ∀ i ≤ k, lanczosW 𝒜 v w γ i ⋆ₕ lanczosVHat 𝒜 v w γ (k + 1) = 0 := by
  intro i hi
  rw [lanczosVHat_succ, starHyperVecInner_sub, starHyperVecInner_sub,
    starHyperVecInner_hyperVecMatRight]
  rcases eq_or_lt_of_le hi with rfl | hilt
  · have hii : lanczosW 𝒜 v w γ i ⋆ₕ lanczosV 𝒜 v w γ i = 1 := by simpa using hbio i i le_rfl le_rfl
    rw [← lanczosAlpha_def, hii, one_mul, sub_self, zero_sub, neg_eq_zero]
    split_ifs with hi0
    · simp
    · rw [starHyperVecInner_hyperVecMatRight, hbio i (i - 1) le_rfl (Nat.sub_le i 1)]
      split_ifs <;> first | omega | simp
  · have hγi : IsUnit (γ (i + 1)) := (hunit (i + 1) (by omega) (by omega)).1
    rw [← starHyperVec_assoc, lanczos_step_recurrence_W hγi, add_starHyperVecInner,
      add_starHyperVecInner, hyperVecMatLeft_starHyperVecInner, hyperVecMatLeft_starHyperVecInner,
      hbio i k (by omega) le_rfl, hbio (i + 1) k (by omega) le_rfl]
    have hmid : ((if i = 0 then 0 else lanczosBeta 𝒜 v w γ i ᵥ× lanczosW 𝒜 v w γ (i - 1)) ⋆ₕ
        lanczosV 𝒜 v w γ k) = 0 := by
      split_ifs with hi0
      · exact zero_starHyperVecInner _
      · rw [hyperVecMatLeft_starHyperVecInner, hbio (i - 1) k (by omega) le_rfl]
        split_ifs <;> first | omega | simp
    have hlast : (lanczosW 𝒜 v w γ i ⋆ₕ
        (if k = 0 then 0 else lanczosV 𝒜 v w γ (k - 1) ×ᵥ γ k)) =
        if i + 1 = k then γ k else 0 := by
      by_cases hk0 : k = 0
      · omega
      · simp only [hk0, ↓reduceIte]
        rw [starHyperVecInner_hyperVecMatRight, hbio i (k - 1) (by omega) (by omega)]
        split_ifs <;> first | omega | simp
    rw [hmid, hlast]
    have hne : i ≠ k := by omega
    by_cases hik : i + 1 = k <;> simp [hne, hik]

private lemma lanczos_biorth_aux :
    ∀ n : ℕ, IsBreakdownFreeLanczos 𝒜 v w γ n →
      ∀ i j, i < n → j < n →
        lanczosW 𝒜 v w γ i ⋆ₕ lanczosV 𝒜 v w γ j = if i = j then 1 else 0
  | 0, _, i, _, hi, _ => absurd hi (Nat.not_lt_zero i)
  | 1, hbf, i, j, hi, hj => by
    cases i with
    | zero =>
      cases j with
      | zero => simp [hbf.1]
      | succ _ => omega
    | succ _ => omega
  | k + 2, hbf, i, j, hi, hj => by
    have ih := lanczos_biorth_aux (k + 1) (hbf.mono (Nat.le_succ (k + 1)))
    have hbio : ∀ a b, a ≤ k → b ≤ k →
        lanczosW 𝒜 v w γ a ⋆ₕ lanczosV 𝒜 v w γ b = if a = b then 1 else 0 :=
      fun a b ha hb ↦ ih a b (Nat.lt_succ_of_le ha) (Nat.lt_succ_of_le hb)
    have hunit : ∀ r, 1 ≤ r → r ≤ k → IsUnit (γ r) ∧ IsUnit (lanczosBeta 𝒜 v w γ r) :=
      fun r hr1 hrk ↦ hbf.2 r hr1 (by omega)
    have hW := lanczosWHat_orth_of_biorth hbio hunit
    have hV := lanczosVHat_orth_of_biorth hbio hunit
    have hstep := hbf.2 (k + 1) (by omega) (Nat.lt_succ_self (k + 1))
    by_cases hik : i ≤ k
    · by_cases hjk : j ≤ k
      · exact hbio i j hik hjk
      · obtain rfl : j = k + 1 := by omega
        rw [lanczosV_succ, starHyperVecInner_hyperVecMatRight, hV i hik, zero_mul]
        split_ifs <;> first | omega | rfl
    · obtain rfl : i = k + 1 := by omega
      by_cases hjk : j ≤ k
      · rw [lanczosW_succ, hyperVecMatLeft_starHyperVecInner, hW j hjk, mul_zero]
        split_ifs <;> first | omega | rfl
      · obtain rfl : j = k + 1 := by omega
        rw [lanczosW_succ, lanczosV_succ, hyperVecMatLeft_starHyperVecInner_hyperVecMatRight,
          ← lanczosBeta_succ, mul_inv_of_isUnit hstep.2]; simp

/-- Orthogonality `Ŵ_n^D ⋆ₕ V_j = 0` (`j < n`) under `IsBreakdownFreeLanczos 𝒜 v w γ n`. -/
theorem lanczosWHat_starHyperVecInner_lanczosV_eq_zero {n j : ℕ}
    (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) (hn : 1 ≤ n) (hj : j < n) :
    lanczosWHat 𝒜 v w γ n ⋆ₕ lanczosV 𝒜 v w γ j = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact lanczosWHat_orth_of_biorth
    (fun a b ha hb ↦ lanczos_biorth_aux (k + 1) hbf a b (by omega) (by omega))
    (fun r hr1 hrk ↦ hbf.2 r hr1 (by omega)) j (by omega)

/-- Orthogonality `W_i^D ⋆ₕ V̂_n = 0` (`i < n`) under `IsBreakdownFreeLanczos 𝒜 v w γ n`. -/
theorem lanczosW_starHyperVecInner_lanczosVHat_eq_zero {n i : ℕ}
    (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) (hn : 1 ≤ n) (hi : i < n) :
    lanczosW 𝒜 v w γ i ⋆ₕ lanczosVHat 𝒜 v w γ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact lanczosVHat_orth_of_biorth
    (fun a b ha hb ↦ lanczos_biorth_aux (k + 1) hbf a b (by omega) (by omega))
    (fun r hr1 hrk ↦ hbf.2 r hr1 (by omega)) i (by omega)

/-- Breakdown-free Lanczos up to `n` steps produces `⋆`-biorthonormal primal and dual bases. -/
theorem lanczos_isStarBiorthonormal {n : ℕ} (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) :
    IsStarBiorthonormal (fun k : Fin n ↦ lanczosV 𝒜 v w γ k.1)
      (fun k : Fin n ↦ lanczosW 𝒜 v w γ k.1) := by
  rw [isStarBiorthonormal_iff]; intro i j
  simpa only [Fin.ext_iff] using lanczos_biorth_aux n hbf i.1 j.1 i.2 j.2

/-- Subdiagonal Lanczos coefficient identity `β_{k+1} = W_{k+1}^D ⋆ₕ (𝒜 ⋆ᵥ V_k)` (`k + 1 < n`). -/
theorem lanczosBeta_eq_starHyperVecInner {n k : ℕ} (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n)
    (hk : k + 1 < n) :
    lanczosBeta 𝒜 v w γ (k + 1) =
      lanczosW 𝒜 v w γ (k + 1) ⋆ₕ (𝒜 ⋆ᵥ lanczosV 𝒜 v w γ k) := by
  have hbf' := hbf.mono (Nat.le_of_lt hk)
  rw [lanczosBeta_succ, lanczosW_succ, hyperVecMatLeft_starHyperVecInner]; congr 1
  rw [lanczosVHat_succ, starHyperVecInner_sub, starHyperVecInner_sub,
    starHyperVecInner_hyperVecMatRight,
    lanczosWHat_starHyperVecInner_lanczosV_eq_zero hbf' (by omega) (Nat.lt_succ_self k), zero_mul,
    sub_zero]
  split_ifs with hk0
  · rw [starHyperVecInner_zero, sub_zero]
  · rw [starHyperVecInner_hyperVecMatRight,
      lanczosWHat_starHyperVecInner_lanczosV_eq_zero hbf' (by omega) (by omega), zero_mul, sub_zero]

/-- Superdiagonal Lanczos coefficient identity `W_k^D ⋆ₕ (𝒜 ⋆ᵥ V_{k+1}) = γ_{k+1}` (`k + 1 < n`). -/
theorem lanczos_gamma_eq_starHyperVecInner {n k : ℕ} (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n)
    (hk : k + 1 < n) :
    lanczosW 𝒜 v w γ k ⋆ₕ (𝒜 ⋆ᵥ lanczosV 𝒜 v w γ (k + 1)) = γ (k + 1) := by
  have hγ : IsUnit (γ (k + 1)) := (hbf.2 (k + 1) (by omega) hk).1
  have hbio := lanczos_biorth_aux n hbf
  rw [← starHyperVec_assoc, lanczos_step_recurrence_W hγ, add_starHyperVecInner,
    add_starHyperVecInner, hyperVecMatLeft_starHyperVecInner, hyperVecMatLeft_starHyperVecInner,
    hbio k (k + 1) (by omega) hk, hbio (k + 1) (k + 1) hk hk]
  have hmid : ((if k = 0 then 0 else lanczosBeta 𝒜 v w γ k ᵥ× lanczosW 𝒜 v w γ (k - 1)) ⋆ₕ
      lanczosV 𝒜 v w γ (k + 1)) = 0 := by
    split_ifs with hk0
    · exact zero_starHyperVecInner _
    · rw [hyperVecMatLeft_starHyperVecInner, hbio (k - 1) (k + 1) (by omega) hk]
      split_ifs <;> first | omega | simp
  rw [hmid]; split_ifs <;> first | omega | simp

/-- Every primal Lanczos vector `lanczosV 𝒜 v w γ k` lies in `krylovSubspace 𝒜 (v ⊗ᵢ 1) (k + 1)`. -/
theorem lanczosV_mem_krylovSubspace (𝒜 : Tensor4 R N N M) (v w : Fin N → R)
    (γ : ℕ → Matrix (Fin M) (Fin M) R) (k : ℕ) :
    lanczosV 𝒜 v w γ k ∈ krylovSubspace 𝒜 (v ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R)) (k + 1) := by
  have hright : ∀ {m : ℕ} {x : HyperVec R N M},
      x ∈ krylovSubspace 𝒜 (v ⊗ᵢ 1) m → ∀ α : Matrix (Fin M) (Fin M) R,
        x ×ᵥ α ∈ krylovSubspace 𝒜 (v ⊗ᵢ 1) m := fun hx α ↦ by
    rw [krylovSubspace_vecToHyperVec_eq_rightHyperVecSpan] at hx ⊢
    exact hyperVecMatRight_mem_rightHyperVecSpan hx α
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · rw [lanczosV_zero, krylovSubspace_vecToHyperVec_eq_rightHyperVecSpan]
      simpa using mem_rightHyperVecSpan_self
        (fun j : Fin 1 ↦ starTensorPow 𝒜 j.1 ⋆ᵥ (v ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R))) 0
    · rw [lanczosV_succ]; apply hright; rw [lanczosVHat_succ]
      refine Submodule.sub_mem _ (Submodule.sub_mem _
        (starTensorHyperVec_mem_krylovSubspace_succ (ih k (Nat.lt_succ_self k))) ?_) ?_
      · exact krylovSubspace_mono (Nat.le_succ (k + 1)) (hright (ih k (Nat.lt_succ_self k)) _)
      · split_ifs
        · exact Submodule.zero_mem _
        · exact krylovSubspace_mono (by omega) (hright (ih (k - 1) (by omega)) _)

/-- Under `IsBreakdownFreeLanczos 𝒜 v w γ n`, the right slice-matrix span of `V_0, …, V_{n-1}`
equals `krylovSubspace 𝒜 (v ⊗ᵢ 1) n`. -/
theorem lanczos_rightSpan_eq_krylovSubspace {n : ℕ} (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) :
    rightHyperVecSpan (fun k : Fin n ↦ lanczosV 𝒜 v w γ k.1) =
      krylovSubspace 𝒜 (v ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R)) n := by
  apply le_antisymm
  · intro x hx
    rcases mem_rightHyperVecSpan_iff.mp hx with ⟨η, rfl⟩
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    have hk := krylovSubspace_mono (Nat.succ_le_of_lt k.2) (lanczosV_mem_krylovSubspace 𝒜 v w γ k.1)
    rw [krylovSubspace_vecToHyperVec_eq_rightHyperVecSpan] at hk ⊢
    exact hyperVecMatRight_mem_rightHyperVecSpan hk (η k)
  · rw [krylovSubspace_vecToHyperVec_eq_rightHyperVecSpan]
    suffices hpow : ∀ k < n, starTensorPow 𝒜 k ⋆ᵥ (v ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R)) ∈
        rightHyperVecSpan (fun j : Fin (k + 1) ↦ lanczosV 𝒜 v w γ j.1) by
      intro x hx
      rcases mem_rightHyperVecSpan_iff.mp hx with ⟨η, rfl⟩
      exact Submodule.sum_mem _ fun k _ ↦ hyperVecMatRight_mem_rightHyperVecSpan
        (rightHyperVecSpan_mono_nat (lanczosV 𝒜 v w γ) (Nat.succ_le_of_lt k.2) (hpow k.1 k.2))
        (η k)
    intro k; induction k with
    | zero =>
      intro _; simpa using mem_rightHyperVecSpan_self (fun j : Fin 1 ↦ lanczosV 𝒜 v w γ j.1) 0
    | succ k ih =>
      intro hk
      rcases mem_rightHyperVecSpan_iff.mp (ih (Nat.lt_of_succ_lt hk)) with ⟨η, hη⟩
      rw [starTensorPow_succ', starTensorHyperVec_assoc, hη, starTensorHyperVec_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [starTensorHyperVec_hyperVecMatRight]; apply hyperVecMatRight_mem_rightHyperVecSpan
      rw [lanczos_step_recurrence_V (hbf.2 (j.1 + 1) (by omega) (by omega)).2]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact hyperVecMatRight_mem_rightHyperVecSpan
          (mem_rightHyperVecSpan_self _ ⟨j.1, by omega⟩) _
      · split_ifs
        · exact Submodule.zero_mem _
        · exact hyperVecMatRight_mem_rightHyperVecSpan
            (mem_rightHyperVecSpan_self _ ⟨j.1 - 1, by omega⟩) _
      · exact hyperVecMatRight_mem_rightHyperVecSpan
          (mem_rightHyperVecSpan_self _ ⟨j.1 + 1, by omega⟩) _

end LanczosTheorems

private lemma jacobiTensor_decomp {R : Type*} [AddCommMonoid R] {M n : ℕ}
    (α β δ : ℕ → Matrix (Fin M) (Fin M) R) (i₁ i₂ : Fin n) :
    jacobiTensor n α β δ i₁ i₂ =
      (if i₁ = i₂ then α i₂.1 else 0) + (if i₂.1 = i₁.1 + 1 then δ i₂.1 else 0) +
        (if i₁.1 = i₂.1 + 1 then β i₁.1 else 0) := by
  rw [jacobiTensor_apply]
  by_cases h1 : i₁ = i₂
  · subst h1; simp
  · have h1' : i₁.1 ≠ i₂.1 := fun h ↦ h1 (Fin.ext h)
    simp only [h1, h1', ↓reduceIte, zero_add]
    by_cases h2 : i₂.1 = i₁.1 + 1
    · have h3 : ¬ (i₁.1 = i₁.1 + 1 + 1) := by omega
      simp [h2, h3]
    · simp [h2]

private lemma sum_fin_eq_pred {A : Type*} [AddCommMonoid A] {n : ℕ} (k : Fin n) (f : ℕ → A) :
    (∑ j : Fin n, if k.1 = j.1 + 1 then f j.1 else 0) = if k.1 = 0 then 0 else f (k.1 - 1) := by
  by_cases hk0 : k.1 = 0
  · simp [hk0]
  · have hconv : ∀ j : Fin n, (k.1 = j.1 + 1) ↔ j = ⟨k.1 - 1, by omega⟩ := fun j ↦
      ⟨fun h ↦ by ext; dsimp; omega, fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega⟩
    simp [hk0, hconv]

private lemma sum_fin_eq_succ {A : Type*} [AddCommMonoid A] {n : ℕ} (k : Fin n) (f : ℕ → A) :
    (∑ j : Fin n, if j.1 = k.1 + 1 then f j.1 else 0) =
      if k.1 + 1 = n then 0 else f (k.1 + 1) := by
  by_cases hkn : k.1 + 1 = n
  · simp only [hkn, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> [omega; rfl]
  · have hlt : k.1 + 1 < n := by omega
    have hconv : ∀ j : Fin n, (j.1 = k.1 + 1) ↔ j = ⟨k.1 + 1, hlt⟩ :=
      fun j ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congr_arg Fin.val h⟩
    simp [hkn, hconv]

section LanczosTheorems

variable {R : Type*} [CommRing R] [Star R] {N M : ℕ}
  {𝒜 : Tensor4 R N N M} {v w : Fin N → R} {γ : ℕ → Matrix (Fin M) (Fin M) R}

/-- Compact 4-mode three-term recurrence for the primal Lanczos basis tensor:
`𝒜 ⋆ₜ 𝒱_n = 𝒱_n ⋆ₜ 𝒯_n + residualTensorV n (lanczosVHat 𝒜 v w γ n)`. -/
theorem lanczos_three_term_recurrence_V {n : ℕ} (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) :
    𝒜 ⋆ₜ basisTensorV (fun k : Fin n ↦ lanczosV 𝒜 v w γ k.1) =
      basisTensorV (fun k : Fin n ↦ lanczosV 𝒜 v w γ k.1) ⋆ₜ
          jacobiTensor n (lanczosAlpha 𝒜 v w γ) (lanczosBeta 𝒜 v w γ) γ +
        residualTensorV n (lanczosVHat 𝒜 v w γ n) := by
  refine Matrix.ext fun i k ↦ ?_
  rw [starTensorMul_basisTensorV_apply, Matrix.add_apply, starTensorMul_apply,
    residualTensorV_apply]
  simp_rw [basisTensorV_apply, jacobiTensor_decomp, mul_add, Finset.sum_add_distrib, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sum_fin_eq_pred k (fun m ↦ lanczosV 𝒜 v w γ m i * γ k.1),
    sum_fin_eq_succ k (fun m ↦ lanczosV 𝒜 v w γ m i * lanczosBeta 𝒜 v w γ m)]
  have hsub : (if k.1 + 1 = n then 0
        else lanczosV 𝒜 v w γ (k.1 + 1) i * lanczosBeta 𝒜 v w γ (k.1 + 1)) +
      (if k.1 + 1 = n then lanczosVHat 𝒜 v w γ n i else 0) =
      lanczosVHat 𝒜 v w γ (k.1 + 1) i := by
    by_cases hkn : k.1 + 1 = n
    · simp [hkn]
    · have hβ : IsUnit (lanczosBeta 𝒜 v w γ (k.1 + 1)) := (hbf.2 (k.1 + 1) (by omega) (by omega)).2
      simp only [hkn, ite_false, add_zero, ← hyperVecMatRight_apply]
      exact (congr_fun (lanczosVHat_eq_lanczosV_hyperVecMatRight hβ) i).symm
  rw [add_assoc, hsub, lanczosVHat_succ]
  by_cases hk0 : k.1 = 0 <;> simp only [hk0, ite_true, ite_false, Pi.sub_apply, Pi.zero_apply,
    hyperVecMatRight_apply] <;> abel

/-- Compact 4-mode three-term recurrence for the dual Lanczos basis tensor:
`𝒲_n ⋆ₜ 𝒜 = 𝒯_n ⋆ₜ 𝒲_n + residualTensorW n (lanczosWHat 𝒜 v w γ n)`. -/
theorem lanczos_three_term_recurrence_W {n : ℕ} (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) :
    basisTensorW (fun k : Fin n ↦ lanczosW 𝒜 v w γ k.1) ⋆ₜ 𝒜 =
      jacobiTensor n (lanczosAlpha 𝒜 v w γ) (lanczosBeta 𝒜 v w γ) γ ⋆ₜ
          basisTensorW (fun k : Fin n ↦ lanczosW 𝒜 v w γ k.1) +
        residualTensorW n (lanczosWHat 𝒜 v w γ n) := by
  refine Matrix.ext fun k i ↦ ?_
  rw [basisTensorW_starTensorMul_apply, Matrix.add_apply, starTensorMul_apply,
    residualTensorW_apply]
  simp_rw [basisTensorW_apply, jacobiTensor_decomp, add_mul, Finset.sum_add_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    sum_fin_eq_succ k (fun m ↦ γ m * lanczosW 𝒜 v w γ m i),
    sum_fin_eq_pred k (fun m ↦ lanczosBeta 𝒜 v w γ k.1 * lanczosW 𝒜 v w γ m i)]
  have hsup : (if k.1 + 1 = n then 0 else γ (k.1 + 1) * lanczosW 𝒜 v w γ (k.1 + 1) i) +
      (if k.1 + 1 = n then lanczosWHat 𝒜 v w γ n i else 0) =
      lanczosWHat 𝒜 v w γ (k.1 + 1) i := by
    by_cases hkn : k.1 + 1 = n
    · simp [hkn]
    · have hγ : IsUnit (γ (k.1 + 1)) := (hbf.2 (k.1 + 1) (by omega) (by omega)).1
      simp only [hkn, ite_false, add_zero, ← hyperVecMatLeft_apply]
      exact (congr_fun (lanczosWHat_eq_hyperVecMatLeft_lanczosW hγ) i).symm
  rw [add_right_comm (_ * _), add_assoc, hsup, lanczosWHat_succ]
  by_cases hk0 : k.1 = 0 <;> simp only [hk0, ite_true, ite_false, Pi.sub_apply, Pi.zero_apply,
    hyperVecMatLeft_apply] <;> abel

/-- Normalized compact 4-mode three-term recurrences under `IsBreakdownFreeLanczos 𝒜 v w γ (n + 1)`
with residual slices `V_n ×ᵥ β_n` and `γ_n ᵥ× W_n^D`. -/
theorem lanczos_three_term_recurrence_normalized {n : ℕ}
    (hbf : IsBreakdownFreeLanczos 𝒜 v w γ (n + 1)) :
    𝒜 ⋆ₜ basisTensorV (fun k : Fin n ↦ lanczosV 𝒜 v w γ k.1) =
        basisTensorV (fun k : Fin n ↦ lanczosV 𝒜 v w γ k.1) ⋆ₜ
            jacobiTensor n (lanczosAlpha 𝒜 v w γ) (lanczosBeta 𝒜 v w γ) γ +
          residualTensorV n (lanczosV 𝒜 v w γ n ×ᵥ lanczosBeta 𝒜 v w γ n) ∧
      basisTensorW (fun k : Fin n ↦ lanczosW 𝒜 v w γ k.1) ⋆ₜ 𝒜 =
        jacobiTensor n (lanczosAlpha 𝒜 v w γ) (lanczosBeta 𝒜 v w γ) γ ⋆ₜ
            basisTensorW (fun k : Fin n ↦ lanczosW 𝒜 v w γ k.1) +
          residualTensorW n (γ n ᵥ× lanczosW 𝒜 v w γ n) := by
  rcases n with _ | m
  · exact ⟨Matrix.ext fun _ k ↦ Fin.elim0 k, Matrix.ext fun k _ ↦ Fin.elim0 k⟩
  · have hbf' := hbf.mono (Nat.le_succ (m + 1))
    have hstep := hbf.2 (m + 1) (by omega) (Nat.lt_succ_self (m + 1))
    rw [← lanczosVHat_eq_lanczosV_hyperVecMatRight hstep.2,
      ← lanczosWHat_eq_hyperVecMatLeft_lanczosW hstep.1]
    exact ⟨lanczos_three_term_recurrence_V hbf', lanczos_three_term_recurrence_W hbf'⟩

/-- Orthogonality `𝒲_n ⋆ₜ residualTensorV n (lanczosVHat 𝒜 v w γ n) = 0`. -/
theorem lanczos_basisTensorW_starTensorMul_residualTensorV {n : ℕ}
    (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) :
    basisTensorW (fun k : Fin n ↦ lanczosW 𝒜 v w γ k.1) ⋆ₜ
        residualTensorV n (lanczosVHat 𝒜 v w γ n) = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [starTensorMul_apply, Matrix.zero_apply]
  by_cases hjn : j.1 + 1 = n
  · simp only [basisTensorW_apply, residualTensorV_apply, hjn, ite_true, ← starHyperVecInner_eq_sum]
    exact lanczosW_starHyperVecInner_lanczosVHat_eq_zero hbf (by omega) i.2
  · simp [hjn]

/-- Petrov-Galerkin `⋆`-projection identity `𝒲_n ⋆ₜ (𝒜 ⋆ₜ 𝒱_n) = 𝒯_n`. -/
theorem lanczos_jacobiTensor_eq_proj {n : ℕ} (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) :
    basisTensorW (fun k : Fin n ↦ lanczosW 𝒜 v w γ k.1) ⋆ₜ
        (𝒜 ⋆ₜ basisTensorV (fun k : Fin n ↦ lanczosV 𝒜 v w γ k.1)) =
      jacobiTensor n (lanczosAlpha 𝒜 v w γ) (lanczosBeta 𝒜 v w γ) γ := by
  rw [lanczos_three_term_recurrence_V hbf, starTensorMul_add, ← starTensorMul_assoc,
    (isStarBiorthonormal_def _ _).mp (lanczos_isStarBiorthonormal hbf), starTensorId_starTensorMul,
    lanczos_basisTensorW_starTensorMul_residualTensorV hbf, add_zero]

end LanczosTheorems

section DualLanczosSpan

variable {R : Type*} [CommRing R] [StarRing R] {N M : ℕ}

/-- Every dual Lanczos vector `lanczosW 𝒜 v w γ k` lies in
`dualKrylovSubspace (dualVecToHyperVec w 1) 𝒜 (k + 1)`. -/
theorem lanczosW_mem_dualKrylovSubspace (𝒜 : Tensor4 R N N M) (v w : Fin N → R)
    (γ : ℕ → Matrix (Fin M) (Fin M) R) (k : ℕ) :
    lanczosW 𝒜 v w γ k ∈
      dualKrylovSubspace (dualVecToHyperVec w (1 : Matrix (Fin M) (Fin M) R)) 𝒜 (k + 1) := by
  have hleft : ∀ {m : ℕ} {x : HyperVec R N M},
      x ∈ dualKrylovSubspace (dualVecToHyperVec w 1) 𝒜 m → ∀ α : Matrix (Fin M) (Fin M) R,
        α ᵥ× x ∈ dualKrylovSubspace (dualVecToHyperVec w 1) 𝒜 m := fun hx α ↦ by
    rw [dualKrylovSubspace_dualVecToHyperVec_eq_leftHyperVecSpan] at hx ⊢
    exact hyperVecMatLeft_mem_leftHyperVecSpan hx α
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · rw [lanczosW_zero, dualKrylovSubspace_dualVecToHyperVec_eq_leftHyperVecSpan]
      simpa using mem_leftHyperVecSpan_self
        (fun j : Fin 1 ↦ dualVecToHyperVec w (1 : Matrix (Fin M) (Fin M) R) ᵥ⋆
          starTensorPow 𝒜 j.1) 0
    · rw [lanczosW_succ]; apply hleft; rw [lanczosWHat_succ]
      refine Submodule.sub_mem _ (Submodule.sub_mem _
        (starHyperVecTensor_mem_dualKrylovSubspace_succ (ih k (Nat.lt_succ_self k))) ?_) ?_
      · exact dualKrylovSubspace_mono (Nat.le_succ (k + 1)) (hleft (ih k (Nat.lt_succ_self k)) _)
      · split_ifs
        · exact Submodule.zero_mem _
        · exact dualKrylovSubspace_mono (by omega) (hleft (ih (k - 1) (by omega)) _)

/-- Under `IsBreakdownFreeLanczos 𝒜 v w γ n`, the left slice-matrix span of `W_0^D, …, W_{n-1}^D`
equals `dualKrylovSubspace (dualVecToHyperVec w 1) 𝒜 n`. -/
theorem lanczos_leftSpan_eq_dualKrylovSubspace {𝒜 : Tensor4 R N N M} {v w : Fin N → R}
    {γ : ℕ → Matrix (Fin M) (Fin M) R} {n : ℕ} (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) :
    leftHyperVecSpan (fun k : Fin n ↦ lanczosW 𝒜 v w γ k.1) =
      dualKrylovSubspace (dualVecToHyperVec w (1 : Matrix (Fin M) (Fin M) R)) 𝒜 n := by
  apply le_antisymm
  · intro x hx
    rcases mem_leftHyperVecSpan_iff.mp hx with ⟨η, rfl⟩
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    have hk := dualKrylovSubspace_mono (Nat.succ_le_of_lt k.2)
      (lanczosW_mem_dualKrylovSubspace 𝒜 v w γ k.1)
    rw [dualKrylovSubspace_dualVecToHyperVec_eq_leftHyperVecSpan] at hk ⊢
    exact hyperVecMatLeft_mem_leftHyperVecSpan hk (η k)
  · rw [dualKrylovSubspace_dualVecToHyperVec_eq_leftHyperVecSpan]
    suffices hpow : ∀ k < n,
        dualVecToHyperVec w (1 : Matrix (Fin M) (Fin M) R) ᵥ⋆ starTensorPow 𝒜 k ∈
          leftHyperVecSpan (fun j : Fin (k + 1) ↦ lanczosW 𝒜 v w γ j.1) by
      intro x hx
      rcases mem_leftHyperVecSpan_iff.mp hx with ⟨η, rfl⟩
      exact Submodule.sum_mem _ fun k _ ↦ hyperVecMatLeft_mem_leftHyperVecSpan
        (leftHyperVecSpan_mono_nat (lanczosW 𝒜 v w γ) (Nat.succ_le_of_lt k.2) (hpow k.1 k.2)) (η k)
    intro k; induction k with
    | zero =>
      intro _; simpa using mem_leftHyperVecSpan_self (fun j : Fin 1 ↦ lanczosW 𝒜 v w γ j.1) 0
    | succ k ih =>
      intro hk
      rcases mem_leftHyperVecSpan_iff.mp (ih (Nat.lt_of_succ_lt hk)) with ⟨η, hη⟩
      rw [starTensorPow_succ, starHyperVecTensor_assoc, hη, sum_starHyperVecTensor]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [hyperVecMatLeft_starHyperVecTensor]; apply hyperVecMatLeft_mem_leftHyperVecSpan
      rw [lanczos_step_recurrence_W (hbf.2 (j.1 + 1) (by omega) (by omega)).1]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact hyperVecMatLeft_mem_leftHyperVecSpan
          (mem_leftHyperVecSpan_self _ ⟨j.1, by omega⟩) _
      · split_ifs
        · exact Submodule.zero_mem _
        · exact hyperVecMatLeft_mem_leftHyperVecSpan
            (mem_leftHyperVecSpan_self _ ⟨j.1 - 1, by omega⟩) _
      · exact hyperVecMatLeft_mem_leftHyperVecSpan
          (mem_leftHyperVecSpan_self _ ⟨j.1 + 1, by omega⟩) _

/-- Breakdown-free Lanczos up to `n` steps spans both primal and dual `n`-th Krylov subspaces. -/
theorem lanczos_span_eq_krylovSubspace {𝒜 : Tensor4 R N N M} {v w : Fin N → R}
    {γ : ℕ → Matrix (Fin M) (Fin M) R} {n : ℕ} (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) :
    rightHyperVecSpan (fun k : Fin n ↦ lanczosV 𝒜 v w γ k.1) =
        krylovSubspace 𝒜 (v ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R)) n ∧
      leftHyperVecSpan (fun k : Fin n ↦ lanczosW 𝒜 v w γ k.1) =
        dualKrylovSubspace (dualVecToHyperVec w (1 : Matrix (Fin M) (Fin M) R)) 𝒜 n := by
  exact ⟨lanczos_rightSpan_eq_krylovSubspace hbf, lanczos_leftSpan_eq_dualKrylovSubspace hbf⟩

end DualLanczosSpan

/-! ### Superdiagonal Index-Shift Counterexample -/

section Counterexample

private lemma isUnit_and_inv_smul_one {R : Type*} [CommRing R] {M : ℕ} {c d : R}
    (hcd : c * d = 1) :
    IsUnit (c • (1 : Matrix (Fin M) (Fin M) R)) ∧
      (c • (1 : Matrix (Fin M) (Fin M) R))⁻¹ = d • 1 := by
  have h1 : (c • (1 : Matrix (Fin M) (Fin M) R)) * (d • 1) = 1 := by
    rw [smul_mul_smul_comm, mul_one, hcd, one_smul]
  have h2 : (d • (1 : Matrix (Fin M) (Fin M) R)) * (c • 1) = 1 := by
    rw [smul_mul_smul_comm, mul_one, mul_comm, hcd, one_smul]
  have hu : IsUnit (c • (1 : Matrix (Fin M) (Fin M) R)) := ⟨⟨_, _, h1, h2⟩, rfl⟩
  refine ⟨hu, calc
    (c • (1 : Matrix (Fin M) (Fin M) R))⁻¹ = (c • 1)⁻¹ * ((c • 1) * (d • 1)) := by
      rw [h1, Matrix.mul_one]
    _ = ((c • 1)⁻¹ * (c • 1)) * (d • 1) := by rw [Matrix.mul_assoc]
    _ = d • 1 := by rw [inv_mul_of_isUnit hu, Matrix.one_mul]⟩

/-- Breakdown-free counterexample over `ℂ` showing that if the superdiagonal `i₂ = i₁ + 1` of the
Jacobi tensor uses the unshifted rescaling matrix `γ i₁.1` rather than `γ i₂.1` (`γ (i₁.1 + 1)`),
both compact 4-mode three-term recurrences fail. -/
theorem unshifted_jacobiTensor_superdiag_counterexample :
    ∃ (𝒜 : Tensor4 ℂ 3 3 2) (v w : Fin 3 → ℂ) (γ : ℕ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k, IsUnit (γ k)) ∧
      IsBreakdownFreeLanczos 𝒜 v w γ 3 ∧
      let 𝒱₂ := basisTensorV (fun k : Fin 2 ↦ lanczosV 𝒜 v w γ k.1)
      let 𝒲₂ := basisTensorW (fun k : Fin 2 ↦ lanczosW 𝒜 v w γ k.1)
      let 𝒯'₂ : Tensor4 ℂ 2 2 2 := Matrix.of fun i₁ i₂ ↦
        if i₁.1 = i₂.1 then lanczosAlpha 𝒜 v w γ i₁.1
        else if i₂.1 = i₁.1 + 1 then γ i₁.1
        else if i₁.1 = i₂.1 + 1 then lanczosBeta 𝒜 v w γ i₁.1
        else 0
      𝒜 ⋆ₜ 𝒱₂ ≠ 𝒱₂ ⋆ₜ 𝒯'₂ + residualTensorV 2 (lanczosV 𝒜 v w γ 2 ×ᵥ lanczosBeta 𝒜 v w γ 2) ∧
      𝒲₂ ⋆ₜ 𝒜 ≠ 𝒯'₂ ⋆ₜ 𝒲₂ + residualTensorW 2 (γ 2 ᵥ× lanczosW 𝒜 v w γ 2) := by
  let 𝒜 : Tensor4 ℂ 3 3 2 :=
    Matrix.of fun i₁ i₂ ↦ if i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1 then 1 else 0
  let v : Fin 3 → ℂ := ![1, 0, 0]
  let γ : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ if k = 1 then (2 : ℂ) • 1 else 1
  have h2 := isUnit_and_inv_smul_one (R := ℂ) (M := 2) (c := 2) (d := 2⁻¹) (by norm_num)
  have h2inv := isUnit_and_inv_smul_one (R := ℂ) (M := 2) (c := 2⁻¹) (d := 2) (by norm_num)
  have hW0 : dualVecToHyperVec v (1 : Matrix (Fin 2) (Fin 2) ℂ) = v ⊗ᵢ 1 := by
    ext i j₁ j₂; fin_cases i <;> simp [v]
  have hAV0 : 𝒜 ⋆ᵥ (v ⊗ᵢ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (![0, 1, 0] : Fin 3 → ℂ) ⊗ᵢ 1 := by
    ext i j₁ j₂; fin_cases i <;> simp [𝒜, v, Fin.sum_univ_three]
  have hWA0 : dualVecToHyperVec v (1 : Matrix (Fin 2) (Fin 2) ℂ) ᵥ⋆ 𝒜 =
      (![0, 1, 0] : Fin 3 → ℂ) ⊗ᵢ 1 := by
    rw [hW0]; ext i j₁ j₂; fin_cases i <;> simp [𝒜, v, Fin.sum_univ_three]
  have hα0 : lanczosAlpha 𝒜 v v γ 0 = 0 := by
    rw [lanczosAlpha_def, lanczosW_zero, lanczosV_zero, hW0, hAV0,
      starHyperVecInner_vecToHyperVec_vecToHyperVec]; simp [v, dotProduct, Fin.sum_univ_three]
  have hVH1 : lanczosVHat 𝒜 v v γ 1 = (![0, 1, 0] : Fin 3 → ℂ) ⊗ᵢ 1 := by
    simp [lanczosVHat_succ, hAV0, hα0]
  have hWH1 : lanczosWHat 𝒜 v v γ 1 = (![0, 1, 0] : Fin 3 → ℂ) ⊗ᵢ 1 := by
    simp [lanczosWHat_succ, hWA0, hα0]
  have hβ1 : lanczosBeta 𝒜 v v γ 1 = (2⁻¹ : ℂ) • 1 := by
    rw [lanczosBeta_succ, hWH1, hVH1, starHyperVecInner_vecToHyperVec_vecToHyperVec]
    have hdot : ((![0, 1, 0] : Fin 3 → ℂ) ⬝ᵥ ![0, 1, 0]) = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    simp [γ, hdot, h2.2]
  have hV1 : lanczosV 𝒜 v v γ 1 = (![0, 2, 0] : Fin 3 → ℂ) ⊗ᵢ 1 := by
    rw [lanczosV_succ, hVH1, hβ1, h2inv.2]; ext i j₁ j₂; fin_cases i <;> simp
  have hW1 : lanczosW 𝒜 v v γ 1 = (![0, 2⁻¹, 0] : Fin 3 → ℂ) ⊗ᵢ 1 := by
    rw [lanczosW_succ, hWH1]; simp only [γ, ite_true, h2.2]; ext i j₁ j₂; fin_cases i <;> simp
  have hAV1 : 𝒜 ⋆ᵥ lanczosV 𝒜 v v γ 1 = (![2, 0, 2] : Fin 3 → ℂ) ⊗ᵢ 1 := by
    rw [hV1]; ext i j₁ j₂; fin_cases i <;> simp [𝒜, Fin.sum_univ_three]
  have hWA1 : lanczosW 𝒜 v v γ 1 ᵥ⋆ 𝒜 = (![2⁻¹, 0, 2⁻¹] : Fin 3 → ℂ) ⊗ᵢ 1 := by
    rw [hW1]; ext i j₁ j₂; fin_cases i <;> simp [𝒜, Fin.sum_univ_three]
  have hα1 : lanczosAlpha 𝒜 v v γ 1 = 0 := by
    rw [lanczosAlpha_def, hW1, hAV1, starHyperVecInner_vecToHyperVec_vecToHyperVec]
    simp [dotProduct, Fin.sum_univ_three]
  have hVH2 : lanczosVHat 𝒜 v v γ 2 = (![0, 0, 2] : Fin 3 → ℂ) ⊗ᵢ 1 := by
    rw [lanczosVHat_succ, hAV1, hα1, hyperVecMatRight_zero, sub_zero]
    simp only [Nat.one_ne_zero, ite_false, tsub_self, lanczosV_zero, γ]
    ext i j₁ j₂; fin_cases i <;> simp [v]
  have hWH2 : lanczosWHat 𝒜 v v γ 2 = (![0, 0, 2⁻¹] : Fin 3 → ℂ) ⊗ᵢ 1 := by
    rw [lanczosWHat_succ, hWA1, hα1, zero_hyperVecMatLeft, sub_zero]
    simp only [Nat.one_ne_zero, ite_false, tsub_self, lanczosW_zero, hW0, hβ1]
    ext i j₁ j₂; fin_cases i <;> simp [v]
  have hβ2 : lanczosBeta 𝒜 v v γ 2 = 1 := by
    rw [lanczosBeta_succ, hWH2, hVH2, starHyperVecInner_vecToHyperVec_vecToHyperVec]
    have hdot : ((![0, 0, 2⁻¹] : Fin 3 → ℂ) ⬝ᵥ ![0, 0, 2]) = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    simp [γ, hdot]
  refine ⟨𝒜, v, v, γ,
    fun k ↦ by by_cases hk : k = 1 <;> simp [γ, hk, h2.1, isUnit_one], ?_, ?_, ?_⟩
  · refine ⟨by simp [v, dotProduct, Fin.sum_univ_three], fun k hk1 hk3 ↦ ?_⟩
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · exact ⟨by simp [γ, h2.1], hβ1 ▸ h2inv.1⟩
    · exact ⟨by simp [γ, isUnit_one], hβ2 ▸ isUnit_one⟩
  · intro hVeq
    have hval := congr_fun (congr_fun (congr_fun (congr_fun hVeq 0) 1) 0) 0
    rw [← lanczosVHat_eq_lanczosV_hyperVecMatRight (hβ2 ▸ isUnit_one)] at hval
    simp [starTensorMul_apply, Fin.sum_univ_two, Fin.sum_univ_three, hV1, hVH2, hα1, γ, v, 𝒜]
      at hval
  · intro hWeq
    have hval := congr_fun (congr_fun (congr_fun (congr_fun hWeq 0) 1) 0) 0
    have hγ2 : IsUnit (γ 2) := by simp [γ, isUnit_one]
    rw [← lanczosWHat_eq_hyperVecMatLeft_lanczosW hγ2] at hval
    simp [starTensorMul_apply, Fin.sum_univ_two, Fin.sum_univ_three, hW1, hWH2, hα0, γ, v, 𝒜]
      at hval

end Counterexample

end Papers.arxiv_2206_03730
