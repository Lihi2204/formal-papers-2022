module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunter M. Schütz, "A reverse duality for
   the ASEP with open boundaries", arXiv:2211.02844 (v1), https://arxiv.org/abs/2211.02844, DOI:
   https://doi.org/10.1088/1751-8121/acda6a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02844.ShockMeasures

/-!
# Local Boundary Eigenvectors, Bulk Projection Relations, and Shock Boundary Splitting

Two-component vector fugacities and determinants, local eigenvector characterizations for the
open ASEP boundary matrices $h^\pm$ (`Lem:eigen`), boundary-factorized eigenvector splitting onto
$\mathcal{B}_N$ (`Cor:Nshockcond`), two-site bulk projection lemmas `(A)`–`(C)` and their zero-entry
non-existence criterion (`Lem:hbulk`), and the repaired boundary-eigenvalue identities
`\eref{epsmi}`–`\eref{epspi}` (`arXiv:2211.02844v1`, Section 4.1).

## Main declarations

- **Two-vectors, determinants, and generalized jump coefficients**:
  `Papers.arxiv_2211_02844.vecFugacity`, `Papers.arxiv_2211_02844.epsMinus`,
  `Papers.arxiv_2211_02844.epsPlus`, `Papers.arxiv_2211_02844.vecDet`,
  `Papers.arxiv_2211_02844.vecDet_ne_zero_iff_linearIndependent`,
  `Papers.arxiv_2211_02844.ne_zero_of_vecDet_ne_zero`,
  `Papers.arxiv_2211_02844.vecDet_eq_of_fugacity_q_sq`,
  `Papers.arxiv_2211_02844.dBulkVec`, `Papers.arxiv_2211_02844.dBulkTildeVec`,
  `Papers.arxiv_2211_02844.dMinusVec`, `Papers.arxiv_2211_02844.dMinusTildeVec`,
  `Papers.arxiv_2211_02844.dPlusVec`, `Papers.arxiv_2211_02844.dPlusTildeVec`,
  `Papers.arxiv_2211_02844.dBulkVec_bernoulliMarginal`,
  `Papers.arxiv_2211_02844.dBulkVec_bernoulliMarginal_symm`.
- **Local eigenvectors (`Lem:eigen` and `Cor:shockjumprates`)**:
  `Papers.arxiv_2211_02844.hBulkMat_mulVec_pairKet`,
  `Papers.arxiv_2211_02844.hBulkMat_mulVec_pairKet_eq_zero_iff`,
  `Papers.arxiv_2211_02844.hMinusMat_mulVec_decomp`,
  `Papers.arxiv_2211_02844.hPlusMat_mulVec_decomp`,
  `Papers.arxiv_2211_02844.hMinusMat_mulVec_eq_smul_imp_ne_zero`,
  `Papers.arxiv_2211_02844.hPlusMat_mulVec_eq_smul_imp_ne_zero`,
  `Papers.arxiv_2211_02844.not_isEigenvector_hMinusMat_of_zero_or_neg`,
  `Papers.arxiv_2211_02844.not_isEigenvector_hPlusMat_of_zero_or_neg`,
  `Papers.arxiv_2211_02844.hMinusMat_mulVec_eq_smul_iff_of_pos`,
  `Papers.arxiv_2211_02844.hPlusMat_mulVec_eq_smul_iff_of_pos`,
  `Papers.arxiv_2211_02844.epsMinus_eq_of_eigenvector`,
  `Papers.arxiv_2211_02844.epsPlus_eq_of_eigenvector`,
  `Papers.arxiv_2211_02844.epsMinus_eq_shockJumpLeft_sub_ell`,
  `Papers.arxiv_2211_02844.epsPlus_eq_shockJumpRight_sub_r`.
- **Boundary eigenvector splitting (`Cor:Nshockcond`)**:
  `Papers.arxiv_2211_02844.factorizedBoundaryVec`,
  `Papers.arxiv_2211_02844.boundaryOp_mulVec_factorizedBoundaryVec`,
  `Papers.arxiv_2211_02844.isEigenvector_boundaryOp_iff`,
  `Papers.arxiv_2211_02844.isEigenvector_boundaryOp_iff_inManifoldB`,
  `Papers.arxiv_2211_02844.isEigenvector_boundaryOp_iff_inManifoldB_of_boundary`,
  `Papers.arxiv_2211_02844.isEigenvector_boundaryOp_iff_inManifoldB_of_isProbDist`,
  `Papers.arxiv_2211_02844.isEigenvector_boundaryOp_iff_inManifoldB_of_boundary_isProbDist`.
- **Bulk two-site projections (`Lem:hbulk`) and formalization notes**:
  `Papers.arxiv_2211_02844.hBulkMat_proj_A_iff`,
  `Papers.arxiv_2211_02844.hBulkMat_proj_B_iff`,
  `Papers.arxiv_2211_02844.hBulkMat_proj_C_iff`,
  `Papers.arxiv_2211_02844.hBulkMat_proj_no_sol_of_zero`,
  `Papers.arxiv_2211_02844.erratum_cor_shockjumprates_eps_counterexample`,
  `Papers.arxiv_2211_02844.erratum_lem_hbulk_part_iii_counterexample`.

## Source correspondence

`main.tex`:
- `\label{zgendef}`–`\label{dpmdef}` (ll. 1498–1531):
  `Papers.arxiv_2211_02844.vecFugacity`, `Papers.arxiv_2211_02844.epsMinus`,
  `Papers.arxiv_2211_02844.epsPlus`, `Papers.arxiv_2211_02844.vecDet`,
  `Papers.arxiv_2211_02844.vecDet_eq_of_fugacity_q_sq`,
  `Papers.arxiv_2211_02844.dBulkVec`, `Papers.arxiv_2211_02844.dBulkTildeVec`,
  `Papers.arxiv_2211_02844.dMinusVec`, `Papers.arxiv_2211_02844.dMinusTildeVec`,
  `Papers.arxiv_2211_02844.dPlusVec`, `Papers.arxiv_2211_02844.dPlusTildeVec`.
- `\label{Lem:eigen}`, `\label{hib}`–`\label{hpcomp}` (ll. 1537–1681):
  `Papers.arxiv_2211_02844.hBulkMat_mulVec_pairKet`,
  `Papers.arxiv_2211_02844.hBulkMat_mulVec_pairKet_eq_zero_iff`,
  `Papers.arxiv_2211_02844.hMinusMat_mulVec_decomp`,
  `Papers.arxiv_2211_02844.hPlusMat_mulVec_decomp`,
  `Papers.arxiv_2211_02844.hMinusMat_mulVec_eq_smul_imp_ne_zero`,
  `Papers.arxiv_2211_02844.hPlusMat_mulVec_eq_smul_imp_ne_zero`,
  `Papers.arxiv_2211_02844.not_isEigenvector_hMinusMat_of_zero_or_neg`,
  `Papers.arxiv_2211_02844.not_isEigenvector_hPlusMat_of_zero_or_neg`,
  `Papers.arxiv_2211_02844.hMinusMat_mulVec_eq_smul_iff_of_pos`,
  `Papers.arxiv_2211_02844.hPlusMat_mulVec_eq_smul_iff_of_pos`,
  `Papers.arxiv_2211_02844.epsMinus_eq_of_eigenvector`,
  `Papers.arxiv_2211_02844.epsPlus_eq_of_eigenvector`.
- `\label{Cor:Nshockcond}` (ll. 1683–1690):
  `Papers.arxiv_2211_02844.factorizedBoundaryVec`,
  `Papers.arxiv_2211_02844.isEigenvector_boundaryOp_iff_inManifoldB`,
  `Papers.arxiv_2211_02844.isEigenvector_boundaryOp_iff_inManifoldB_of_boundary`,
  `Papers.arxiv_2211_02844.isEigenvector_boundaryOp_iff_inManifoldB_of_isProbDist`,
  `Papers.arxiv_2211_02844.isEigenvector_boundaryOp_iff_inManifoldB_of_boundary_isProbDist`.
- `\label{Lem:hbulk}`, `\label{hbulk1}`–`\label{hab2}` (ll. 1692–1883):
  `Papers.arxiv_2211_02844.hBulkMat_proj_A_iff`,
  `Papers.arxiv_2211_02844.hBulkMat_proj_B_iff`,
  `Papers.arxiv_2211_02844.hBulkMat_proj_C_iff`,
  `Papers.arxiv_2211_02844.hBulkMat_proj_no_sol_of_zero`.
- `\label{Cor:shockjumprates}`, `\label{epspi}`–`\label{epsmi}` (ll. 1909–1913):
  `Papers.arxiv_2211_02844.epsMinus_eq_shockJumpLeft_sub_ell`,
  `Papers.arxiv_2211_02844.epsPlus_eq_shockJumpRight_sub_r`.

## Formalization notes

See `Papers/arxiv_2211_02844/README.md` (`## Formalization Notes`) for full details:

1. **Boundary-fugacity hypotheses in `\label{epsmi}`–`\label{epspi}` (ll. 1909–1913)**:
   `Cor:shockjumprates` asserts `ε_-(ρ_{i-1}) = d_i^ℓ - ℓ` and `ε_+(ρ_i) = d_i^r - r` assuming
   only `\eref{shockcondi}`, which requires `z(ρ_{i-1}) = κ_+(α, γ)⁻¹` and
   `z(ρ_i) = κ_+(β, δ)`
   (`Papers.arxiv_2211_02844.erratum_cor_shockjumprates_eps_counterexample`; proved under the
   full hypotheses in `Papers.arxiv_2211_02844.epsMinus_eq_shockJumpLeft_sub_ell` and
   `Papers.arxiv_2211_02844.epsPlus_eq_shockJumpRight_sub_r`).
2. **Linear-independence hypotheses in `Lem:hbulk` part `(iii)` (ll. 1767–1770)**:
   without `a ≠ 0`, `\tilde{a} ≠ 0`, and `Δ(a, \tilde{a}) ≠ 0`, equation `(C)` has the trivial
   solution `0 = 0` when `a_0 a_1 = 0`
   (`Papers.arxiv_2211_02844.erratum_lem_hbulk_part_iii_counterexample`;
   proved under the full hypotheses in `Papers.arxiv_2211_02844.hBulkMat_proj_no_sol_of_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2211_02844

open Finset Matrix ProbabilityTheory

/-! ### 1. Two-vectors, determinants, and generalized jump coefficients -/

section LocalVectors

/-- Fugacity `z(a) = a true / a false` of a two-component vector (`\eref{zgendef}`). -/
noncomputable def vecFugacity (a : Bool → ℝ) : ℝ :=
  a true / a false

/-- Definitional expansion of `Papers.arxiv_2211_02844.vecFugacity`. -/
lemma vecFugacity_def (a : Bool → ℝ) : vecFugacity a = a true / a false := rfl

/-- Vector fugacity of `Papers.arxiv_2211_02844.bernoulliMarginal ρ` equals
`Papers.arxiv_2211_02844.fugacity ρ`. -/
@[simp] theorem vecFugacity_bernoulliMarginal (ρ : ℝ) :
    vecFugacity (bernoulliMarginal ρ) = fugacity ρ := rfl

/-- Left boundary eigenvalue function `ε_-(a) = α - γ z(a)` (`\eref{epspmdef}`). -/
noncomputable def epsMinus (α γ : ℝ) (a : Bool → ℝ) : ℝ :=
  α - γ * vecFugacity a

/-- Definitional expansion of `Papers.arxiv_2211_02844.epsMinus`. -/
lemma epsMinus_def (α γ : ℝ) (a : Bool → ℝ) : epsMinus α γ a = α - γ * vecFugacity a := rfl

/-- Right boundary eigenvalue function `ε_+(a) = δ - β z(a)` (`\eref{epspmdef}`). -/
noncomputable def epsPlus (β δ : ℝ) (a : Bool → ℝ) : ℝ :=
  δ - β * vecFugacity a

/-- Definitional expansion of `Papers.arxiv_2211_02844.epsPlus`. -/
lemma epsPlus_def (β δ : ℝ) (a : Bool → ℝ) : epsPlus β δ a = δ - β * vecFugacity a := rfl

/-- Two-by-two determinant `Δ(a, b) = a false * b true - a true * b false` (`\eref{detdef}`). -/
def vecDet (a b : Bool → ℝ) : ℝ :=
  a false * b true - a true * b false

/-- Definitional expansion of `Papers.arxiv_2211_02844.vecDet`. -/
lemma vecDet_def (a b : Bool → ℝ) : vecDet a b = a false * b true - a true * b false := rfl

/-- Determinant of two Bernoulli marginals `Δ(|ρ₁⟩, |ρ₂⟩) = ρ₂ - ρ₁`. -/
@[simp] theorem vecDet_bernoulliMarginal (ρ₁ ρ₂ : ℝ) :
    vecDet (bernoulliMarginal ρ₁) (bernoulliMarginal ρ₂) = ρ₂ - ρ₁ := by
  rw [vecDet_def, bernoulliMarginal_false, bernoulliMarginal_true,
    bernoulliMarginal_false, bernoulliMarginal_true]
  ring

/-- Alternating diagonal vanishing `vecDet a a = 0`. -/
theorem vecDet_self (a : Bool → ℝ) : vecDet a a = 0 := by
  rw [vecDet_def]; ring

/-- Antisymmetry `vecDet b a = -vecDet a b`. -/
theorem vecDet_skew (a b : Bool → ℝ) : vecDet b a = -vecDet a b := by
  rw [vecDet_def, vecDet_def]; ring

/-- Non-vanishing of `vecDet a b` is equivalent to linear independence of `![a, b]` over `ℝ`. -/
theorem vecDet_ne_zero_iff_linearIndependent (a b : Bool → ℝ) :
    vecDet a b ≠ 0 ↔ LinearIndependent ℝ ![a, b] := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hdet c hc
    have h0 := congr_fun hc false
    have h1 := congr_fun hc true
    simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    have hc0 : c 0 * vecDet a b = 0 := by
      rw [vecDet_def]; linear_combination b true * h0 - b false * h1
    have hc1 : c 1 * vecDet a b = 0 := by
      rw [vecDet_def]; linear_combination a false * h1 - a true * h0
    intro i; fin_cases i
    · exact (mul_eq_zero.mp hc0).resolve_right hdet
    · exact (mul_eq_zero.mp hc1).resolve_right hdet
  · intro hli hdet
    rw [vecDet_def] at hdet
    have hc1 := hli ![b true, -a true] (by
      ext s; cases s <;> simp [Fin.sum_univ_two] <;> linarith)
    have hc2 := hli ![-b false, a false] (by
      ext s; cases s <;> simp [Fin.sum_univ_two] <;> linarith)
    have ha0 : a false = 0 := by simpa using hc2 1
    have ha1 : a true = 0 := neg_eq_zero.mp (by simpa using hc1 1)
    have hzero : a = 0 := by ext s; cases s <;> simp [ha0, ha1]
    have hc := hli (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
      (by ext s; simp [Fin.sum_univ_two, hzero])
    have h0' := hc (0 : Fin 2)
    simp at h0'

/-- Any pair of linearly independent vectors `(a, b)` has `a ≠ 0` and `b ≠ 0`. -/
theorem ne_zero_of_vecDet_ne_zero {a b : Bool → ℝ} (h : vecDet a b ≠ 0) : a ≠ 0 ∧ b ≠ 0 :=
  ⟨fun ha ↦ h (by rw [vecDet_def, ha]; simp), fun hb ↦ h (by rw [vecDet_def, hb]; simp)⟩

/-- Determinant formula `\eref{Deltaq2}` when `z(b) = q^2 z(a)`. -/
theorem vecDet_eq_of_fugacity_q_sq {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) {a b : Bool → ℝ}
    (ha : a false ≠ 0) (hb : b false ≠ 0) (hz : vecFugacity b = asepQ r ℓ ^ 2 * vecFugacity a) :
    vecDet a b = (r - ℓ) * (a false * b true) / r ∧
      vecDet a b = (r - ℓ) * (a true * b false) / ℓ := by
  rw [vecFugacity_def, vecFugacity_def, asepQ_sq hr.le hℓ.le] at hz
  have hcross : ℓ * (a false * b true) = r * (a true * b false) := by field_simp at hz; linarith
  rw [vecDet_def]
  constructor <;> field_simp <;> linarith

/-- Generalized jump coefficient `d(a, b) = (r - ℓ) a_1 a_0 / Δ(a, b)` (`\eref{dbulkdef}`). -/
noncomputable def dBulkVec (r ℓ : ℝ) (a b : Bool → ℝ) : ℝ :=
  (r - ℓ) * (a true * a false) / vecDet a b

/-- Definitional expansion of `Papers.arxiv_2211_02844.dBulkVec`. -/
lemma dBulkVec_def (r ℓ : ℝ) (a b : Bool → ℝ) :
    dBulkVec r ℓ a b = (r - ℓ) * (a true * a false) / vecDet a b := rfl

/-- Generalized tilde jump coefficient `\tilde{d}(a, b) = (r - ℓ) a_1 b_0 / Δ(a, b)`
(`\eref{dbulkdef}`). -/
noncomputable def dBulkTildeVec (r ℓ : ℝ) (a b : Bool → ℝ) : ℝ :=
  (r - ℓ) * (a true * b false) / vecDet a b

/-- Definitional expansion of `Papers.arxiv_2211_02844.dBulkTildeVec`. -/
lemma dBulkTildeVec_def (r ℓ : ℝ) (a b : Bool → ℝ) :
    dBulkTildeVec r ℓ a b = (r - ℓ) * (a true * b false) / vecDet a b := rfl

/-- Generalized left-boundary coefficient `d_-(a, b)` (`\eref{dpmdef}`). -/
noncomputable def dMinusVec (α γ : ℝ) (a b : Bool → ℝ) : ℝ :=
  epsMinus α γ a * a false * (a false + a true) / vecDet a b

/-- Definitional expansion of `Papers.arxiv_2211_02844.dMinusVec`. -/
lemma dMinusVec_def (α γ : ℝ) (a b : Bool → ℝ) :
    dMinusVec α γ a b = epsMinus α γ a * a false * (a false + a true) / vecDet a b := rfl

/-- Generalized left-boundary tilde coefficient `\tilde{d}_-(a, b)` (`\eref{dpmdef}`). -/
noncomputable def dMinusTildeVec (α γ : ℝ) (a b : Bool → ℝ) : ℝ :=
  epsMinus α γ a * a false * (b false + b true) / vecDet a b

/-- Definitional expansion of `Papers.arxiv_2211_02844.dMinusTildeVec`. -/
lemma dMinusTildeVec_def (α γ : ℝ) (a b : Bool → ℝ) :
    dMinusTildeVec α γ a b = epsMinus α γ a * a false * (b false + b true) / vecDet a b := rfl

/-- Generalized right-boundary coefficient `d_+(a, b)` (`\eref{dpmdef}`). -/
noncomputable def dPlusVec (β δ : ℝ) (a b : Bool → ℝ) : ℝ :=
  epsPlus β δ a * a false * (a false + a true) / vecDet a b

/-- Definitional expansion of `Papers.arxiv_2211_02844.dPlusVec`. -/
lemma dPlusVec_def (β δ : ℝ) (a b : Bool → ℝ) :
    dPlusVec β δ a b = epsPlus β δ a * a false * (a false + a true) / vecDet a b := rfl

/-- Generalized right-boundary tilde coefficient `\tilde{d}_+(a, b)` (`\eref{dpmdef}`). -/
noncomputable def dPlusTildeVec (β δ : ℝ) (a b : Bool → ℝ) : ℝ :=
  epsPlus β δ a * a false * (b false + b true) / vecDet a b

/-- Definitional expansion of `Papers.arxiv_2211_02844.dPlusTildeVec`. -/
lemma dPlusTildeVec_def (β δ : ℝ) (a b : Bool → ℝ) :
    dPlusTildeVec β δ a b = epsPlus β δ a * a false * (b false + b true) / vecDet a b := rfl

/-- On Bernoulli marginals `(|ρ₁⟩, |ρ₂⟩)`, `dBulkVec` equals `shockJumpLeft`. -/
theorem dBulkVec_bernoulliMarginal (r ℓ ρ₁ ρ₂ : ℝ) :
    dBulkVec r ℓ (bernoulliMarginal ρ₁) (bernoulliMarginal ρ₂) = shockJumpLeft r ℓ ρ₁ ρ₂ := by
  rw [dBulkVec_def, vecDet_bernoulliMarginal, bernoulliMarginal_true, bernoulliMarginal_false,
    shockJumpLeft_def, asepCurrent_def]; ring_nf

/-- On reversed Bernoulli marginals `(|ρ₂⟩, |ρ₁⟩)`, `dBulkVec` equals `-shockJumpRight`. -/
theorem dBulkVec_bernoulliMarginal_symm (r ℓ ρ₁ ρ₂ : ℝ) :
    dBulkVec r ℓ (bernoulliMarginal ρ₂) (bernoulliMarginal ρ₁) = -shockJumpRight r ℓ ρ₁ ρ₂ := by
  rw [dBulkVec_def, vecDet_bernoulliMarginal, bernoulliMarginal_true, bernoulliMarginal_false,
    shockJumpRight_def, asepCurrent_def, show ρ₁ - ρ₂ = -(ρ₂ - ρ₁) by ring, div_neg]; ring_nf

end LocalVectors

/-! ### 2. Local eigenvector identities (`Lem:eigen` and `Cor:shockjumprates`) -/

section LocalEigenvectors

/-- Two-site bulk action (`\eref{hib}`): exact action of `hBulkMat` on `pairKet a b`. -/
theorem hBulkMat_mulVec_pairKet (r ℓ : ℝ) (a b : Bool → ℝ) :
    hBulkMat r ℓ *ᵥ pairKet a b =
      vecDet a b • fun p : Bool × Bool ↦
        match p with | (false, true) => r | (true, false) => -ℓ | _ => 0 := by
  ext ⟨x, y⟩
  cases x <;> cases y <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vecDet_def] <;> ring

/-- Two-site bulk kernel characterization: `hBulkMat r ℓ *ᵥ pairKet a b = 0 ↔ vecDet a b = 0`
when `r ≠ 0 ∨ ℓ ≠ 0`. -/
theorem hBulkMat_mulVec_pairKet_eq_zero_iff {r ℓ : ℝ} (h : r ≠ 0 ∨ ℓ ≠ 0) (a b : Bool → ℝ) :
    hBulkMat r ℓ *ᵥ pairKet a b = 0 ↔ vecDet a b = 0 := by
  rw [hBulkMat_mulVec_pairKet]
  constructor
  · intro hz
    rcases h with hr | hℓ
    · simpa [hr] using congr_fun hz (false, true)
    · simpa [hℓ] using congr_fun hz (true, false)
  · intro hdet; rw [hdet, zero_smul]

/-- Left boundary decomposition `\eref{hmcomp}` for `a false ≠ 0` and `vecDet a b ≠ 0`. -/
theorem hMinusMat_mulVec_decomp (r ℓ α γ : ℝ) {a b : Bool → ℝ}
    (ha : a false ≠ 0) (hdet : vecDet a b ≠ 0) :
    hMinusMat r ℓ α γ *ᵥ a =
      (dMinusTildeVec α γ a b - dBulkTildeVec r ℓ a b) • a -
        (dMinusVec α γ a b - dBulkVec r ℓ a b) • b := by
  ext s
  cases s <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, hMinusMat_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] <;>
    rw [dMinusTildeVec_def, dBulkTildeVec_def, dMinusVec_def, dBulkVec_def,
      epsMinus_def, vecFugacity_def, vecDet_def] <;>
    rw [vecDet_def] at hdet <;> field_simp <;> ring

/-- Right boundary decomposition `\eref{hpcomp}` for `a false ≠ 0` and `vecDet a b ≠ 0`. -/
theorem hPlusMat_mulVec_decomp (r ℓ β δ : ℝ) {a b : Bool → ℝ}
    (ha : a false ≠ 0) (hdet : vecDet a b ≠ 0) :
    hPlusMat r ℓ β δ *ᵥ a =
      (dPlusTildeVec β δ a b + dBulkTildeVec r ℓ a b) • a -
        (dPlusVec β δ a b + dBulkVec r ℓ a b) • b := by
  ext s
  cases s <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, hPlusMat_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] <;>
    rw [dPlusTildeVec_def, dBulkTildeVec_def, dPlusVec_def, dBulkVec_def,
      epsPlus_def, vecFugacity_def, vecDet_def] <;>
    rw [vecDet_def] at hdet <;> field_simp <;> ring

/-- Non-degeneracy for `hMinusMat`: nonzero eigenvectors for `0 < α, 0 < γ` and
`r ≠ ℓ` satisfy `a_0 a_1 ≠ 0` and `a_0 + a_1 ≠ 0`. -/
theorem hMinusMat_mulVec_eq_smul_imp_ne_zero {r ℓ α γ lam : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hne : r ≠ ℓ) {a : Bool → ℝ} (ha : a ≠ 0) (heig : hMinusMat r ℓ α γ *ᵥ a = lam • a) :
    a false * a true ≠ 0 ∧ a false + a true ≠ 0 := by
  have h0 := congr_fun heig false
  have h1 := congr_fun heig true
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, hMinusMat_apply,
    Pi.smul_apply, smul_eq_mul] at h0 h1
  have ha0 : a false ≠ 0 := by
    intro hf
    have ha1 : a true ≠ 0 := fun ht ↦ ha (by ext s; cases s <;> simp [hf, ht])
    have hγ0 : γ * a true = 0 := by rw [hf] at h0; linarith
    exact ha1 ((mul_eq_zero.mp hγ0).resolve_left hγ.ne')
  have ha1 : a true ≠ 0 := by
    intro ht
    have hα0 : α * a false = 0 := by rw [ht] at h1; linarith
    exact ha0 ((mul_eq_zero.mp hα0).resolve_left hα.ne')
  refine ⟨mul_ne_zero ha0 ha1, fun hsum ↦ ?_⟩
  have hadd : (r - ℓ) * a true = lam * (a false + a true) := by linarith
  rw [hsum, mul_zero] at hadd
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hadd).resolve_right ha1))

/-- Non-degeneracy for `hPlusMat`: nonzero eigenvectors for `0 < β, 0 < δ` and
`r ≠ ℓ` satisfy `a_0 a_1 ≠ 0` and `a_0 + a_1 ≠ 0`. -/
theorem hPlusMat_mulVec_eq_smul_imp_ne_zero {r ℓ β δ lam : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (hne : r ≠ ℓ) {a : Bool → ℝ} (ha : a ≠ 0) (heig : hPlusMat r ℓ β δ *ᵥ a = lam • a) :
    a false * a true ≠ 0 ∧ a false + a true ≠ 0 := by
  have h0 := congr_fun heig false
  have h1 := congr_fun heig true
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, hPlusMat_apply,
    Pi.smul_apply, smul_eq_mul] at h0 h1
  have ha0 : a false ≠ 0 := by
    intro hf
    have ha1 : a true ≠ 0 := fun ht ↦ ha (by ext s; cases s <;> simp [hf, ht])
    have hβ0 : β * a true = 0 := by rw [hf] at h0; linarith
    exact ha1 ((mul_eq_zero.mp hβ0).resolve_left hβ.ne')
  have ha1 : a true ≠ 0 := by
    intro ht
    have hδ0 : δ * a false = 0 := by rw [ht] at h1; linarith
    exact ha0 ((mul_eq_zero.mp hδ0).resolve_left hδ.ne')
  refine ⟨mul_ne_zero ha0 ha1, fun hsum ↦ ?_⟩
  have hadd : -(r - ℓ) * a true = lam * (a false + a true) := by linarith
  rw [hsum, mul_zero] at hadd
  exact hne (sub_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp hadd).resolve_right ha1)))

/-- `hMinusMat` has no nonzero eigenvector with `a_0 a_1 = 0` or `a_0 + a_1 = 0`
when `0 < α, γ` and `r ≠ ℓ`. -/
theorem not_isEigenvector_hMinusMat_of_zero_or_neg {r ℓ α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hne : r ≠ ℓ) {a : Bool → ℝ} (ha : a ≠ 0)
    (hdeg : a false * a true = 0 ∨ a false + a true = 0) :
    ¬ ∃ lam : ℝ, hMinusMat r ℓ α γ *ᵥ a = lam • a := by
  rintro ⟨lam, heig⟩
  have hnz := hMinusMat_mulVec_eq_smul_imp_ne_zero hα hγ hne ha heig
  rcases hdeg with h0 | h1
  · exact hnz.1 h0
  · exact hnz.2 h1

/-- `hPlusMat` has no nonzero eigenvector with `a_0 a_1 = 0` or `a_0 + a_1 = 0`
when `0 < β, δ` and `r ≠ ℓ`. -/
theorem not_isEigenvector_hPlusMat_of_zero_or_neg {r ℓ β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (hne : r ≠ ℓ) {a : Bool → ℝ} (ha : a ≠ 0)
    (hdeg : a false * a true = 0 ∨ a false + a true = 0) :
    ¬ ∃ lam : ℝ, hPlusMat r ℓ β δ *ᵥ a = lam • a := by
  rintro ⟨lam, heig⟩
  have hnz := hPlusMat_mulVec_eq_smul_imp_ne_zero hβ hδ hne ha heig
  rcases hdeg with h0 | h1
  · exact hnz.1 h0
  · exact hnz.2 h1

private lemma hMinusMat_mulVec_eq_epsMinus_of_quad {r ℓ α γ : ℝ} {a : Bool → ℝ}
    (ha0 : a false ≠ 0) (ha1 : a true ≠ 0)
    (hq : α * (vecFugacity a)⁻¹ ^ 2 - (γ - α + r - ℓ) * (vecFugacity a)⁻¹ - γ = 0) :
    hMinusMat r ℓ α γ *ᵥ a = epsMinus α γ a • a := by
  ext s
  cases s <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, hMinusMat_apply,
      Pi.smul_apply, smul_eq_mul] <;>
    rw [epsMinus_def, vecFugacity_def]
  · field_simp; ring
  · rw [vecFugacity_def] at hq; field_simp at hq ⊢; linarith

private lemma hMinusMat_mulVec_eq_smul_iff_quad {r ℓ α γ : ℝ} {a : Bool → ℝ}
    (ha0 : a false ≠ 0) (ha1 : a true ≠ 0) :
    (∃ lam : ℝ, hMinusMat r ℓ α γ *ᵥ a = lam • a) ↔
      α * (vecFugacity a)⁻¹ ^ 2 - (γ - α + r - ℓ) * (vecFugacity a)⁻¹ - γ = 0 := by
  constructor
  · rintro ⟨lam, heig⟩
    have h0 := congr_fun heig false
    have h1 := congr_fun heig true
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, hMinusMat_apply,
      Pi.smul_apply, smul_eq_mul] at h0 h1
    have hlam : lam = α - γ * (a true / a false) := by field_simp; linarith
    rw [hlam] at h1
    rw [vecFugacity_def]; field_simp at h1 ⊢; linarith
  · intro hq; exact ⟨epsMinus α γ a, hMinusMat_mulVec_eq_epsMinus_of_quad ha0 ha1 hq⟩

/-- Left boundary eigenvector characterization (`\eref{eigen}`): among vectors with
`a false ≠ 0` and `z(a) > 0`, `a` is an eigenvector of `hMinusMat` iff `z(a) = (κ_+(α, γ))⁻¹`. -/
theorem hMinusMat_mulVec_eq_smul_iff_of_pos {r ℓ α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {a : Bool → ℝ} (ha0 : a false ≠ 0) (hz : 0 < vecFugacity a) :
    (∃ lam : ℝ, hMinusMat r ℓ α γ *ᵥ a = lam • a) ↔
      vecFugacity a = (kappaPlus r ℓ α γ)⁻¹ := by
  have ha1 : a true ≠ 0 := fun ht ↦ by
    rw [vecFugacity_def, ht, zero_div] at hz; exact lt_irrefl 0 hz
  rw [hMinusMat_mulVec_eq_smul_iff_quad ha0 ha1]
  refine ⟨fun hq ↦ ?_, fun hzf ↦ ?_⟩
  · rw [← eq_kappaPlus_of_quadratic_of_pos hα hγ (inv_pos.mpr hz) hq, inv_inv]
  · rw [hzf, inv_inv]; exact kappaPlus_quadratic hα.ne' (by nlinarith)

/-- Eigenvalue identity `\eref{epsm}` for `hMinusMat` at `vecFugacity a = (κ_+(α, γ))⁻¹`. -/
theorem epsMinus_eq_of_eigenvector {r ℓ α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {a : Bool → ℝ} (ha0 : a false ≠ 0) (hz : 0 < vecFugacity a)
    (heq : vecFugacity a = (kappaPlus r ℓ α γ)⁻¹) :
    hMinusMat r ℓ α γ *ᵥ a = epsMinus α γ a • a ∧
      epsMinus α γ a = (r - ℓ) * vecFugacity a / (1 + vecFugacity a) := by
  have ha1 : a true ≠ 0 := fun ht ↦ by
    rw [vecFugacity_def, ht, zero_div] at hz; exact lt_irrefl 0 hz
  have hquad : α * (vecFugacity a)⁻¹ ^ 2 - (γ - α + r - ℓ) * (vecFugacity a)⁻¹ - γ = 0 := by
    rw [heq, inv_inv]; exact kappaPlus_quadratic hα.ne' (by nlinarith)
  have heig := hMinusMat_mulVec_eq_epsMinus_of_quad ha0 ha1 hquad
  refine ⟨heig, ?_⟩
  have h0 := congr_fun heig false
  have h1 := congr_fun heig true
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, hMinusMat_apply,
    Pi.smul_apply, smul_eq_mul] at h0 h1
  have hsum_pos : 0 < 1 + vecFugacity a := by linarith
  have hsum_ne : a false + a true ≠ 0 := fun hs ↦ by
    apply hsum_pos.ne'; rw [vecFugacity_def]; field_simp; rw [hs, mul_zero]
  rw [vecFugacity_def]; field_simp; linarith

private lemma hPlusMat_mulVec_eq_epsPlus_of_quad {r ℓ β δ : ℝ} {a : Bool → ℝ} (ha0 : a false ≠ 0)
    (hq : β * vecFugacity a ^ 2 - (δ - β + r - ℓ) * vecFugacity a - δ = 0) :
    hPlusMat r ℓ β δ *ᵥ a = epsPlus β δ a • a := by
  ext s
  cases s <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, hPlusMat_apply,
      Pi.smul_apply, smul_eq_mul] <;>
    rw [epsPlus_def, vecFugacity_def]
  · field_simp; ring
  · rw [vecFugacity_def] at hq; field_simp at hq ⊢; linarith

private lemma hPlusMat_mulVec_eq_smul_iff_quad {r ℓ β δ : ℝ} {a : Bool → ℝ} (ha0 : a false ≠ 0) :
    (∃ lam : ℝ, hPlusMat r ℓ β δ *ᵥ a = lam • a) ↔
      β * vecFugacity a ^ 2 - (δ - β + r - ℓ) * vecFugacity a - δ = 0 := by
  constructor
  · rintro ⟨lam, heig⟩
    have h0 := congr_fun heig false
    have h1 := congr_fun heig true
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, hPlusMat_apply,
      Pi.smul_apply, smul_eq_mul] at h0 h1
    have hlam : lam = δ - β * (a true / a false) := by field_simp; linarith
    rw [hlam] at h1
    rw [vecFugacity_def]; field_simp at h1 ⊢; linarith
  · intro hq; exact ⟨epsPlus β δ a, hPlusMat_mulVec_eq_epsPlus_of_quad ha0 hq⟩

/-- Right boundary eigenvector characterization (`\eref{eigen}`): among vectors with
`a false ≠ 0` and `z(a) > 0`, `a` is an eigenvector of `hPlusMat` iff `z(a) = κ_+(β, δ)`. -/
theorem hPlusMat_mulVec_eq_smul_iff_of_pos {r ℓ β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    {a : Bool → ℝ} (ha0 : a false ≠ 0) (hz : 0 < vecFugacity a) :
    (∃ lam : ℝ, hPlusMat r ℓ β δ *ᵥ a = lam • a) ↔
      vecFugacity a = kappaPlus r ℓ β δ := by
  rw [hPlusMat_mulVec_eq_smul_iff_quad ha0]
  exact ⟨eq_kappaPlus_of_quadratic_of_pos hβ hδ hz,
    fun hzf ↦ by rw [hzf]; exact kappaPlus_quadratic hβ.ne' (by nlinarith)⟩

/-- Eigenvalue identity `\eref{epsp}` for `hPlusMat` at `vecFugacity a = κ_+(β, δ)`. -/
theorem epsPlus_eq_of_eigenvector {r ℓ β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    {a : Bool → ℝ} (ha0 : a false ≠ 0) (hz : 0 < vecFugacity a)
    (heq : vecFugacity a = kappaPlus r ℓ β δ) :
    hPlusMat r ℓ β δ *ᵥ a = epsPlus β δ a • a ∧
      epsPlus β δ a = -(r - ℓ) * vecFugacity a / (1 + vecFugacity a) := by
  have hquad : β * vecFugacity a ^ 2 - (δ - β + r - ℓ) * vecFugacity a - δ = 0 := by
    rw [heq]; exact kappaPlus_quadratic hβ.ne' (by nlinarith)
  have heig := hPlusMat_mulVec_eq_epsPlus_of_quad ha0 hquad
  refine ⟨heig, ?_⟩
  have h0 := congr_fun heig false
  have h1 := congr_fun heig true
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, hPlusMat_apply,
    Pi.smul_apply, smul_eq_mul] at h0 h1
  have hsum_pos : 0 < 1 + vecFugacity a := by linarith
  have hsum_ne : a false + a true ≠ 0 := fun hs ↦ by
    apply hsum_pos.ne'; rw [vecFugacity_def]; field_simp; rw [hs, mul_zero]
  rw [vecFugacity_def]; field_simp; linarith

/-- Repaired `\eref{epsmi}` (`Cor:shockjumprates`): `ε_-(ρ_{i-1}) = d_i^ℓ - ℓ` when
`z(ρ_{i-1}) = (κ_+(α, γ))⁻¹`. -/
theorem epsMinus_eq_shockJumpLeft_sub_ell {r ℓ α γ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hα : 0 < α) (hγ : 0 < γ) (hs : IsShockStableStep r ℓ ρPrev ρNext)
    (hbc : fugacity ρPrev = (kappaPlus r ℓ α γ)⁻¹) :
    epsMinus α γ (bernoulliMarginal ρPrev) = shockJumpLeft r ℓ ρPrev ρNext - ℓ := by
  have ha0 : bernoulliMarginal ρPrev false ≠ 0 := by
    rw [bernoulliMarginal_false]; exact sub_ne_zero.mpr hs.2.1.ne'
  have hz : 0 < vecFugacity (bernoulliMarginal ρPrev) := by
    rw [vecFugacity_bernoulliMarginal]; exact fugacity_pos hs.1 hs.2.1
  have heps := (epsMinus_eq_of_eigenvector hα hγ ha0 hz
    (by simpa [vecFugacity_bernoulliMarginal] using hbc)).2
  rw [heps, vecFugacity_bernoulliMarginal, shockJumpLeft_sub_ell hr hℓ hne hs, fugacity_def]
  have h10 : 1 - ρPrev ≠ 0 := sub_ne_zero.mpr hs.2.1.ne'
  field_simp; ring

/-- Repaired `\eref{epspi}` (`Cor:shockjumprates`): `ε_+(ρ_i) = d_i^r - r` when
`z(ρ_i) = κ_+(β, δ)`. -/
theorem epsPlus_eq_shockJumpRight_sub_r {r ℓ β δ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hβ : 0 < β) (hδ : 0 < δ) (hs : IsShockStableStep r ℓ ρPrev ρNext)
    (hbc : fugacity ρNext = kappaPlus r ℓ β δ) :
    epsPlus β δ (bernoulliMarginal ρNext) = shockJumpRight r ℓ ρPrev ρNext - r := by
  have ha0 : bernoulliMarginal ρNext false ≠ 0 := by
    rw [bernoulliMarginal_false]; exact sub_ne_zero.mpr hs.2.2.2.1.ne'
  have hz : 0 < vecFugacity (bernoulliMarginal ρNext) := by
    rw [vecFugacity_bernoulliMarginal]; exact fugacity_pos hs.2.2.1 hs.2.2.2.1
  have heps := (epsPlus_eq_of_eigenvector hβ hδ ha0 hz
    (by simpa [vecFugacity_bernoulliMarginal] using hbc)).2
  rw [heps, vecFugacity_bernoulliMarginal, shockJumpRight_sub_r hr hℓ hne hs, fugacity_def]
  have h11 : 1 - ρNext ≠ 0 := sub_ne_zero.mpr hs.2.2.2.1.ne'
  field_simp; ring

/-- Counterexample for `\label{epsmi}`–`\label{epspi}` (`Cor:shockjumprates`, ll. 1909–1913;
see `Papers/arxiv_2211_02844/README.md` `## Formalization Notes`): without the
boundary-fugacity conditions `z_{i-1} = κ_+(α, γ)⁻¹` and `z_i = κ_+(β, δ)`, both `\eref{epsmi}`
and `\eref{epspi}` fail even under `IsShockStableStep`. -/
theorem erratum_cor_shockjumprates_eps_counterexample :
    ∃ (r ℓ α β γ δ ρPrev ρNext : ℝ),
      0 < r ∧ 0 < ℓ ∧ r ≠ ℓ ∧ 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧
        IsShockStableStep r ℓ ρPrev ρNext ∧
        epsMinus α γ (bernoulliMarginal ρPrev) ≠ shockJumpLeft r ℓ ρPrev ρNext - ℓ ∧
        epsPlus β δ (bernoulliMarginal ρNext) ≠ shockJumpRight r ℓ ρPrev ρNext - r := by
  refine ⟨4, 1, 1, 1, 1, 1, 1 / 5, 1 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [isShockStableStep_def]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [fugacity_def, fugacity_def, asepQ_sq (by norm_num) (by norm_num)]; norm_num
  · rw [epsMinus_def, vecFugacity_bernoulliMarginal, fugacity_def, shockJumpLeft_def,
      asepCurrent_def]; norm_num
  · rw [epsPlus_def, vecFugacity_bernoulliMarginal, fugacity_def, shockJumpRight_def,
      asepCurrent_def]; norm_num

end LocalEigenvectors

/-! ### 3. Boundary eigenvector splitting (`Cor:Nshockcond`) -/

section BoundaryEigenvectors

/-- Boundary-factorized vector `|a⟩ ⊗ |mid⟩ ⊗ |b⟩` on `SpinConfig L` for `2 ≤ L`
(`Cor:Nshockcond`). -/
def factorizedBoundaryVec {L : ℕ} (hL : 2 ≤ L) (a : Bool → ℝ)
    (mid : (Fin (L - 2) → Bool) → ℝ) (b : Bool → ℝ) (η : SpinConfig L) : ℝ :=
  a (η ⟨0, by omega⟩) * mid (fun k ↦ η ⟨k.val + 1, by omega⟩) * b (η ⟨L - 1, by omega⟩)

/-- Definitional expansion of `Papers.arxiv_2211_02844.factorizedBoundaryVec`. -/
lemma factorizedBoundaryVec_def {L : ℕ} (hL : 2 ≤ L) (a : Bool → ℝ)
    (mid : (Fin (L - 2) → Bool) → ℝ) (b : Bool → ℝ) (η : SpinConfig L) :
    factorizedBoundaryVec hL a mid b η =
      a (η ⟨0, by omega⟩) * mid (fun k ↦ η ⟨k.val + 1, by omega⟩) * b (η ⟨L - 1, by omega⟩) := rfl

private lemma localOp_mulVec_apply {L : ℕ} (k : Fin L) (A : Matrix Bool Bool ℝ)
    (v : SpinConfig L → ℝ) (η : SpinConfig L) :
    (localOp k A *ᵥ v) η = ∑ b : Bool, A (η k) b * v (Function.update η k b) := by
  rw [Matrix.mulVec, dotProduct]
  have hrew : ∑ η' : SpinConfig L, localOp k A η η' * v η' =
      ∑ η' : SpinConfig L,
        if ∀ j : Fin L, j ≠ k → η j = η' j then A (η k) (η' k) * v η' else 0 :=
    Finset.sum_congr rfl fun η' _ ↦ by rw [localOp_apply]; split_ifs <;> simp
  rw [hrew, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun b _ ↦ Function.update η k b)
    (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ by
      simp [Function.update_of_ne hj]⟩)
    (fun b₁ _ b₂ _ h ↦ by simpa using congr_fun h k)
    (fun γ hγ ↦ ⟨γ k, Finset.mem_univ _, funext fun j ↦ by
      by_cases hj : j = k
      · subst hj; simp
      · simp [Function.update_of_ne hj, (Finset.mem_filter.mp hγ).2 j hj]⟩)
    (fun _ _ ↦ by simp)).symm

private lemma update_boundary_mid {L : ℕ} (hL : 2 ≤ L) (η : SpinConfig L) (p : Fin L)
    (hp : p.val = 0 ∨ p.val = L - 1) (x : Bool) :
    (fun k : Fin (L - 2) ↦ Function.update η p x ⟨k.val + 1, by omega⟩) =
      fun k ↦ η ⟨k.val + 1, by omega⟩ := by
  ext k
  have hk := k.isLt
  have hne : (⟨k.val + 1, by omega⟩ : Fin L) ≠ p := by
    intro h
    have hv := congr_arg Fin.val h
    dsimp at hv
    omega
  exact Function.update_of_ne hne x η

/-- Action of the boundary operator `localOp 0 A + localOp (L - 1) B` on `factorizedBoundaryVec`. -/
theorem boundaryOp_mulVec_factorizedBoundaryVec {L : ℕ} (hL : 2 ≤ L) (A B : Matrix Bool Bool ℝ)
    (a : Bool → ℝ) (mid : (Fin (L - 2) → Bool) → ℝ) (b : Bool → ℝ) :
    (localOp ⟨0, by omega⟩ A + localOp ⟨L - 1, by omega⟩ B) *ᵥ
        factorizedBoundaryVec hL a mid b =
      factorizedBoundaryVec hL (A *ᵥ a) mid b + factorizedBoundaryVec hL a mid (B *ᵥ b) := by
  ext η
  rw [Matrix.add_mulVec, Pi.add_apply, localOp_mulVec_apply, localOp_mulVec_apply, Pi.add_apply]
  have h0_ne_L : (⟨0, by omega⟩ : Fin L) ≠ ⟨L - 1, by omega⟩ :=
    Fin.ext_iff.ne.mpr (by dsimp; omega)
  have hL_ne_0 : (⟨L - 1, by omega⟩ : Fin L) ≠ ⟨0, by omega⟩ := h0_ne_L.symm
  have h1 : ∑ x : Bool, A (η ⟨0, by omega⟩) x *
        factorizedBoundaryVec hL a mid b (Function.update η ⟨0, by omega⟩ x) =
      factorizedBoundaryVec hL (A *ᵥ a) mid b η := by
    simp only [factorizedBoundaryVec_def, Matrix.mulVec, dotProduct, Fintype.sum_bool,
      Function.update_self, Function.update_of_ne hL_ne_0,
      update_boundary_mid hL η ⟨0, by omega⟩ (Or.inl rfl)]
    ring
  have h2 : ∑ x : Bool, B (η ⟨L - 1, by omega⟩) x *
        factorizedBoundaryVec hL a mid b (Function.update η ⟨L - 1, by omega⟩ x) =
      factorizedBoundaryVec hL a mid (B *ᵥ b) η := by
    simp only [factorizedBoundaryVec_def, Matrix.mulVec, dotProduct, Fintype.sum_bool,
      Function.update_self, Function.update_of_ne h0_ne_L,
      update_boundary_mid hL η ⟨L - 1, by omega⟩ (Or.inr rfl)]
    ring
  rw [h1, h2]

/-- Factorized eigenvector splitting for `localOp 0 A + localOp (L - 1) B`. -/
theorem isEigenvector_boundaryOp_iff {L : ℕ} (hL : 2 ≤ L) (A B : Matrix Bool Bool ℝ)
    {a b : Bool → ℝ} {mid : (Fin (L - 2) → Bool) → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hmid : mid ≠ 0) :
    (∃ lam : ℝ, (localOp ⟨0, by omega⟩ A + localOp ⟨L - 1, by omega⟩ B) *ᵥ
        factorizedBoundaryVec hL a mid b = lam • factorizedBoundaryVec hL a mid b) ↔
      (∃ μ₁ : ℝ, A *ᵥ a = μ₁ • a) ∧ (∃ μ₂ : ℝ, B *ᵥ b = μ₂ • b) := by
  constructor
  · rintro ⟨lam, heig⟩
    obtain ⟨m0, hm0⟩ := Function.ne_iff.mp hmid
    obtain ⟨x0, hx0⟩ := Function.ne_iff.mp ha
    obtain ⟨y0, hy0⟩ := Function.ne_iff.mp hb
    simp only [Pi.zero_apply] at hm0 hx0 hy0
    let ηOf (x y : Bool) : SpinConfig L := fun k ↦
      if h0 : k.val = 0 then x else
        if hL1 : k.val = L - 1 then y else m0 ⟨k.val - 1, by have hk := k.isLt; omega⟩
    have heval : ∀ (f g : Bool → ℝ) (x y : Bool),
        factorizedBoundaryVec hL f mid g (ηOf x y) = f x * mid m0 * g y := fun f g x y ↦ by
      have hm : (fun k : Fin (L - 2) ↦ ηOf x y ⟨k.val + 1, by omega⟩) = m0 := funext fun k ↦ by
        have hk := k.isLt
        simp [ηOf, show k.val + 1 ≠ L - 1 by omega]
      have hL1 : ηOf x y ⟨L - 1, by omega⟩ = y := by simp [ηOf, show L - 1 ≠ 0 by omega]
      rw [factorizedBoundaryVec_def, hm, hL1]; simp [ηOf]
    have hact :=
      congr_fun ((boundaryOp_mulVec_factorizedBoundaryVec hL A B a mid b).symm.trans heig)
    refine ⟨⟨lam - (B *ᵥ b) y0 / b y0, funext fun x ↦ ?_⟩,
      ⟨lam - (A *ᵥ a) x0 / a x0, funext fun y ↦ ?_⟩⟩
    · have hxy := hact (ηOf x y0)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heval] at hxy ⊢
      have hxy' : (A *ᵥ a) x * b y0 + a x * (B *ᵥ b) y0 = lam * (a x * b y0) :=
        mul_right_cancel₀ hm0 (by linear_combination hxy)
      field_simp; linear_combination hxy'
    · have hxy := hact (ηOf x0 y)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heval] at hxy ⊢
      have hxy' : (A *ᵥ a) x0 * b y + a x0 * (B *ᵥ b) y = lam * (a x0 * b y) :=
        mul_right_cancel₀ hm0 (by linear_combination hxy)
      field_simp; linear_combination hxy'
  · rintro ⟨⟨μ₁, ha'⟩, ⟨μ₂, hb'⟩⟩
    refine ⟨μ₁ + μ₂, ?_⟩
    rw [boundaryOp_mulVec_factorizedBoundaryVec, ha', hb']
    ext η; simp [factorizedBoundaryVec_def]; ring

/-- Boundary eigenvector characterization (`Cor:Nshockcond`): for arbitrary boundary densities
`ρm, ρp ∈ (0, 1)` with `z(ρp) = q^(2N) z(ρm)`, the factorized boundary vector is an eigenvector of
`h^-_{0} + h^+_{L-1}` iff `z(ρm) = κ_+(α, γ)⁻¹`, `z(ρp) = κ_+(β, δ)`, and
`InManifoldB N r ℓ α β γ δ`. -/
theorem isEigenvector_boundaryOp_iff_inManifoldB {L N : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ ρm ρp : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hρm0 : 0 < ρm) (hρm1 : ρm < 1)
    (hρp0 : 0 < ρp) (hρp1 : ρp < 1) {mid : (Fin (L - 2) → Bool) → ℝ} (hmid : mid ≠ 0)
    (hz : fugacity ρp = asepQ r ℓ ^ (2 * N) * fugacity ρm) :
    (∃ lam : ℝ, (localOp ⟨0, by omega⟩ (hMinusMat r ℓ α γ) +
        localOp ⟨L - 1, by omega⟩ (hPlusMat r ℓ β δ)) *ᵥ
        factorizedBoundaryVec hL (bernoulliMarginal ρm) mid (bernoulliMarginal ρp) =
        lam • factorizedBoundaryVec hL (bernoulliMarginal ρm) mid (bernoulliMarginal ρp)) ↔
      fugacity ρm = (kappaPlus r ℓ α γ)⁻¹ ∧ fugacity ρp = kappaPlus r ℓ β δ ∧
        InManifoldB N r ℓ α β γ δ := by
  have ham0 : bernoulliMarginal ρm false ≠ 0 := by
    rw [bernoulliMarginal_false]; exact sub_ne_zero.mpr hρm1.ne'
  have hap0 : bernoulliMarginal ρp false ≠ 0 := by
    rw [bernoulliMarginal_false]; exact sub_ne_zero.mpr hρp1.ne'
  rw [isEigenvector_boundaryOp_iff hL _ _ (fun h ↦ ham0 (congr_fun h false))
      (fun h ↦ hap0 (congr_fun h false)) hmid,
    hMinusMat_mulVec_eq_smul_iff_of_pos hα hγ ham0 (by simpa using fugacity_pos hρm0 hρm1),
    hPlusMat_mulVec_eq_smul_iff_of_pos hβ hδ hap0 (by simpa using fugacity_pos hρp0 hρp1)]
  simp only [vecFugacity_bernoulliMarginal]
  constructor
  · rintro ⟨hzm, hzp⟩
    refine ⟨hzm, hzp, ?_⟩
    rw [inManifoldB_iff, ← hzp, hz, hzm, mul_comm (asepQ r ℓ ^ (2 * N)) _, ← mul_assoc,
      mul_inv_cancel₀ (kappaPlus_pos hα hγ).ne', one_mul]
  · rintro ⟨hzm, hzp, _⟩; exact ⟨hzm, hzp⟩

/-- Boundary-marginal eigenvector characterization (`Cor:Nshockcond`): for
`ρ_- = leftDensity r ℓ α γ`, `ρ_+ = rightDensity r ℓ β δ` and `z_+ = q^(2N) z_-`, the factorized
state is an eigenvector of `h^-_{0} + h^+_{L-1}` iff `InManifoldB N r ℓ α β γ δ`. -/
theorem isEigenvector_boundaryOp_iff_inManifoldB_of_boundary {L N : ℕ} (hL : 2 ≤ L)
    {r ℓ α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    {mid : (Fin (L - 2) → Bool) → ℝ} (hmid : mid ≠ 0)
    (hz : fugacity (rightDensity r ℓ β δ) =
      asepQ r ℓ ^ (2 * N) * fugacity (leftDensity r ℓ α γ)) :
    (∃ lam : ℝ, (localOp ⟨0, by omega⟩ (hMinusMat r ℓ α γ) +
        localOp ⟨L - 1, by omega⟩ (hPlusMat r ℓ β δ)) *ᵥ
        factorizedBoundaryVec hL (bernoulliMarginal (leftDensity r ℓ α γ)) mid
          (bernoulliMarginal (rightDensity r ℓ β δ)) =
        lam • factorizedBoundaryVec hL (bernoulliMarginal (leftDensity r ℓ α γ)) mid
          (bernoulliMarginal (rightDensity r ℓ β δ))) ↔
      InManifoldB N r ℓ α β γ δ := by
  rw [isEigenvector_boundaryOp_iff_inManifoldB hL hα hβ hγ hδ (leftDensity_pos hα hγ)
    (leftDensity_lt_one hα hγ) (rightDensity_pos hβ hδ) (rightDensity_lt_one hβ hδ) hmid hz]
  exact ⟨fun ⟨_, _, hB⟩ ↦ hB,
    fun hB ↦ ⟨fugacity_leftDensity hα hγ, fugacity_rightDensity hβ hδ, hB⟩⟩

private lemma ne_zero_of_isProbDist {α : Type*} [Fintype α] {μ : α → ℝ} (hμ : IsProbDist μ) :
    μ ≠ 0 := fun h0 ↦ by
  have hs := hμ.sum_eq_one
  simp [h0] at hs

/-- Probability-distribution specialization of `Cor:Nshockcond` for general `(ρm, ρp)` when the
interior block `mid` satisfies `IsProbDist mid`. -/
theorem isEigenvector_boundaryOp_iff_inManifoldB_of_isProbDist {L N : ℕ} (hL : 2 ≤ L)
    {r ℓ α β γ δ ρm ρp : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hρm0 : 0 < ρm) (hρm1 : ρm < 1) (hρp0 : 0 < ρp) (hρp1 : ρp < 1)
    {mid : (Fin (L - 2) → Bool) → ℝ} (hmid : IsProbDist mid)
    (hz : fugacity ρp = asepQ r ℓ ^ (2 * N) * fugacity ρm) :
    (∃ lam : ℝ, (localOp ⟨0, by omega⟩ (hMinusMat r ℓ α γ) +
        localOp ⟨L - 1, by omega⟩ (hPlusMat r ℓ β δ)) *ᵥ
        factorizedBoundaryVec hL (bernoulliMarginal ρm) mid (bernoulliMarginal ρp) =
        lam • factorizedBoundaryVec hL (bernoulliMarginal ρm) mid (bernoulliMarginal ρp)) ↔
      fugacity ρm = (kappaPlus r ℓ α γ)⁻¹ ∧ fugacity ρp = kappaPlus r ℓ β δ ∧
        InManifoldB N r ℓ α β γ δ :=
  isEigenvector_boundaryOp_iff_inManifoldB hL hα hβ hγ hδ hρm0 hρm1 hρp0 hρp1
    (ne_zero_of_isProbDist hmid) hz

/-- Probability-distribution specialization of `Cor:Nshockcond` at `ρ_- = leftDensity` and
`ρ_+ = rightDensity` when the interior block `mid` satisfies `IsProbDist mid`. -/
theorem isEigenvector_boundaryOp_iff_inManifoldB_of_boundary_isProbDist {L N : ℕ} (hL : 2 ≤ L)
    {r ℓ α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    {mid : (Fin (L - 2) → Bool) → ℝ} (hmid : IsProbDist mid)
    (hz : fugacity (rightDensity r ℓ β δ) =
      asepQ r ℓ ^ (2 * N) * fugacity (leftDensity r ℓ α γ)) :
    (∃ lam : ℝ, (localOp ⟨0, by omega⟩ (hMinusMat r ℓ α γ) +
        localOp ⟨L - 1, by omega⟩ (hPlusMat r ℓ β δ)) *ᵥ
        factorizedBoundaryVec hL (bernoulliMarginal (leftDensity r ℓ α γ)) mid
          (bernoulliMarginal (rightDensity r ℓ β δ)) =
        lam • factorizedBoundaryVec hL (bernoulliMarginal (leftDensity r ℓ α γ)) mid
          (bernoulliMarginal (rightDensity r ℓ β δ))) ↔
      InManifoldB N r ℓ α β γ δ :=
  isEigenvector_boundaryOp_iff_inManifoldB_of_boundary hL hα hβ hγ hδ
    (ne_zero_of_isProbDist hmid) hz

end BoundaryEigenvectors

/-! ### 4. Bulk two-site projections (`Lem:hbulk`) and counterexample -/

section BulkProjection

private lemma hBulkMat_proj_A_sub (r ℓ : ℝ) (a aTilde b bTilde : Bool → ℝ)
    (hdet_b : vecDet b bTilde ≠ 0) :
    hBulkMat r ℓ *ᵥ pairKet a b -
      ((ℓ - dBulkTildeVec r ℓ b bTilde) • pairKet a b -
        dBulkVec r ℓ a aTilde • pairKet b aTilde -
        (-dBulkVec r ℓ b bTilde) • pairKet a bTilde) =
      pairKet b (fun s ↦ match s with
        | false => dBulkVec r ℓ a aTilde * aTilde false - ℓ * a false
        | true => dBulkVec r ℓ a aTilde * aTilde true - r * a true) := by
  ext ⟨x, y⟩
  have hL := congr_fun (hBulkMat_mulVec_pairKet r ℓ a b) (x, y)
  have hb1 : dBulkTildeVec r ℓ b bTilde =
      (r - ℓ) * (b true * bTilde false) / (b false * bTilde true - b true * bTilde false) := rfl
  have hb2 : dBulkVec r ℓ b bTilde =
      (r - ℓ) * (b true * b false) / (b false * bTilde true - b true * bTilde false) := rfl
  rw [vecDet_def] at hdet_b
  cases x <;> cases y <;>
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pairKet_apply, hL,
      hb1, hb2, vecDet_def] <;>
    field_simp <;> ring

private lemma hBulkMat_proj_B_sub (r ℓ : ℝ) (a aTilde b bTilde : Bool → ℝ)
    (hdet_b : vecDet b bTilde ≠ 0) :
    hBulkMat r ℓ *ᵥ pairKet b aTilde -
      ((r + dBulkTildeVec r ℓ b bTilde) • pairKet b aTilde -
        (-dBulkVec r ℓ aTilde a) • pairKet a b -
        dBulkVec r ℓ b bTilde • pairKet bTilde aTilde) =
      pairKet (fun s ↦ match s with
        | false => -(r * aTilde false + dBulkVec r ℓ aTilde a * a false)
        | true => -(ℓ * aTilde true + dBulkVec r ℓ aTilde a * a true)) b := by
  ext ⟨x, y⟩
  have hL := congr_fun (hBulkMat_mulVec_pairKet r ℓ b aTilde) (x, y)
  have hb1 : dBulkTildeVec r ℓ b bTilde =
      (r - ℓ) * (b true * bTilde false) / (b false * bTilde true - b true * bTilde false) := rfl
  have hb2 : dBulkVec r ℓ b bTilde =
      (r - ℓ) * (b true * b false) / (b false * bTilde true - b true * bTilde false) := rfl
  rw [vecDet_def] at hdet_b
  cases x <;> cases y <;>
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pairKet_apply, hL,
      hb1, hb2, vecDet_def] <;>
    field_simp <;> ring

private lemma hBulkMat_proj_C_sub (r ℓ : ℝ) (a aTilde c cTilde : Bool → ℝ)
    (hdet1 : vecDet a cTilde ≠ 0) (hdet2 : vecDet aTilde c ≠ 0) :
    hBulkMat r ℓ *ᵥ pairKet a aTilde -
      ((dBulkTildeVec r ℓ a cTilde - dBulkTildeVec r ℓ aTilde c) • pairKet a aTilde -
        (-dBulkVec r ℓ aTilde c) • pairKet a c -
        dBulkVec r ℓ a cTilde • pairKet cTilde aTilde) =
      fun p : Bool × Bool ↦ match p with
        | (false, true) => ℓ * a false * aTilde true - r * a true * aTilde false
        | (true, false) => -(ℓ * a false * aTilde true - r * a true * aTilde false)
        | _ => 0 := by
  ext ⟨x, y⟩
  have hL := congr_fun (hBulkMat_mulVec_pairKet r ℓ a aTilde) (x, y)
  cases x <;> cases y <;>
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pairKet_apply, hL,
      dBulkTildeVec_def, dBulkVec_def, vecDet_def] <;>
    rw [vecDet_def] at hdet1 hdet2 <;> field_simp <;> ring

private lemma proj_A_eq01 {r ℓ : ℝ} {a aTilde b bTilde : Bool → ℝ} (hdet_b : vecDet b bTilde ≠ 0)
    (hA : hBulkMat r ℓ *ᵥ pairKet a b =
      (ℓ - dBulkTildeVec r ℓ b bTilde) • pairKet a b - dBulkVec r ℓ a aTilde • pairKet b aTilde -
        (-dBulkVec r ℓ b bTilde) • pairKet a bTilde) :
    dBulkVec r ℓ a aTilde * aTilde false = ℓ * a false ∧
      dBulkVec r ℓ a aTilde * aTilde true = r * a true := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp (ne_zero_of_vecDet_ne_zero hdet_b).1
  have hsub := sub_eq_zero.mpr hA
  rw [hBulkMat_proj_A_sub r ℓ a aTilde b bTilde hdet_b] at hsub
  have h0 := congr_fun hsub (s, false); have h1 := congr_fun hsub (s, true)
  simp only [pairKet_apply, Pi.zero_apply, mul_eq_zero] at h0 h1
  exact ⟨by linarith [h0.resolve_left hs], by linarith [h1.resolve_left hs]⟩

private lemma proj_B_eq01 {r ℓ : ℝ} {a aTilde b bTilde : Bool → ℝ} (hdet_b : vecDet b bTilde ≠ 0)
    (hB : hBulkMat r ℓ *ᵥ pairKet b aTilde =
      (r + dBulkTildeVec r ℓ b bTilde) • pairKet b aTilde -
        (-dBulkVec r ℓ aTilde a) • pairKet a b -
        dBulkVec r ℓ b bTilde • pairKet bTilde aTilde) :
    dBulkVec r ℓ aTilde a * a false = -(r * aTilde false) ∧
      dBulkVec r ℓ aTilde a * a true = -(ℓ * aTilde true) := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp (ne_zero_of_vecDet_ne_zero hdet_b).1
  have hsub := sub_eq_zero.mpr hB
  rw [hBulkMat_proj_B_sub r ℓ a aTilde b bTilde hdet_b] at hsub
  have h0 := congr_fun hsub (false, s); have h1 := congr_fun hsub (true, s)
  simp only [pairKet_apply, Pi.zero_apply, neg_eq_zero, mul_eq_zero] at h0 h1
  exact ⟨by linarith [h0.resolve_right hs], by linarith [h1.resolve_right hs]⟩

private lemma fugacity_q_sq_iff_cross {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) {a aTilde : Bool → ℝ}
    (ha0 : a false ≠ 0) (hat0 : aTilde false ≠ 0) :
    vecFugacity aTilde = asepQ r ℓ ^ 2 * vecFugacity a ↔
      ℓ * a false * aTilde true = r * a true * aTilde false := by
  rw [vecFugacity_def, vecFugacity_def, asepQ_sq hr.le hℓ.le]
  exact ⟨fun h ↦ by field_simp at h; linarith, fun h ↦ by field_simp; linarith⟩

/-- Two-site bulk projection (`Lem:hbulk`, `\eref{hbulk1}`): for linearly independent `(a, aTilde)`
and `(b, bTilde)`, projection `(A)` holds iff `z(aTilde) = q^2 * z(a)`. -/
theorem hBulkMat_proj_A_iff {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    {a aTilde b bTilde : Bool → ℝ} (ha : a false * a true ≠ 0)
    (hat : aTilde false * aTilde true ≠ 0) (hdet_a : vecDet a aTilde ≠ 0)
    (hdet_b : vecDet b bTilde ≠ 0) :
    hBulkMat r ℓ *ᵥ pairKet a b =
        (ℓ - dBulkTildeVec r ℓ b bTilde) • pairKet a b -
          dBulkVec r ℓ a aTilde • pairKet b aTilde -
          (-dBulkVec r ℓ b bTilde) • pairKet a bTilde ↔
      vecFugacity aTilde = asepQ r ℓ ^ 2 * vecFugacity a := by
  have ha0 : a false ≠ 0 := left_ne_zero_of_mul ha
  have ha1 : a true ≠ 0 := right_ne_zero_of_mul ha
  have hat0 : aTilde false ≠ 0 := left_ne_zero_of_mul hat
  have hat1 : aTilde true ≠ 0 := right_ne_zero_of_mul hat
  rw [fugacity_q_sq_iff_cross hr hℓ ha0 hat0]
  constructor
  · intro hA
    obtain ⟨eq0, eq1⟩ := proj_A_eq01 hdet_b hA
    have hmul : ℓ * a false * (dBulkVec r ℓ a aTilde * aTilde true) =
        r * a true * (dBulkVec r ℓ a aTilde * aTilde false) := by rw [eq0, eq1]; ring
    have hd_ne : dBulkVec r ℓ a aTilde ≠ 0 := by
      rw [dBulkVec_def]
      exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) (mul_comm (a false) (a true) ▸ ha))
        hdet_a
    exact (mul_eq_mul_right_iff.mp (by linear_combination hmul)).resolve_right hd_ne
  · intro hcross
    have hq := vecDet_eq_of_fugacity_q_sq hr hℓ ha0 hat0
      ((fugacity_q_sq_iff_cross hr hℓ ha0 hat0).mpr hcross)
    rw [← sub_eq_zero, hBulkMat_proj_A_sub r ℓ a aTilde b bTilde hdet_b]
    ext ⟨x, y⟩; cases y <;> simp only [pairKet_apply, Pi.zero_apply]
    · rw [show dBulkVec r ℓ a aTilde * aTilde false - ℓ * a false = 0 by
        rw [dBulkVec_def, hq.2]; field_simp; ring, mul_zero]
    · rw [show dBulkVec r ℓ a aTilde * aTilde true - r * a true = 0 by
        rw [dBulkVec_def, hq.1]; field_simp; ring, mul_zero]

/-- Two-site bulk projection (`Lem:hbulk`, `\eref{hbulk3}`): for linearly independent `(a, aTilde)`
and `(b, bTilde)`, projection `(B)` holds iff `z(aTilde) = q^2 * z(a)`. -/
theorem hBulkMat_proj_B_iff {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    {a aTilde b bTilde : Bool → ℝ} (ha : a false * a true ≠ 0)
    (hat : aTilde false * aTilde true ≠ 0) (hdet_a : vecDet a aTilde ≠ 0)
    (hdet_b : vecDet b bTilde ≠ 0) :
    hBulkMat r ℓ *ᵥ pairKet b aTilde =
        (r + dBulkTildeVec r ℓ b bTilde) • pairKet b aTilde -
          (-dBulkVec r ℓ aTilde a) • pairKet a b -
          dBulkVec r ℓ b bTilde • pairKet bTilde aTilde ↔
      vecFugacity aTilde = asepQ r ℓ ^ 2 * vecFugacity a := by
  have ha0 : a false ≠ 0 := left_ne_zero_of_mul ha
  have ha1 : a true ≠ 0 := right_ne_zero_of_mul ha
  have hat0 : aTilde false ≠ 0 := left_ne_zero_of_mul hat
  have hat1 : aTilde true ≠ 0 := right_ne_zero_of_mul hat
  have hdet_ta : vecDet aTilde a ≠ 0 := by rw [vecDet_skew]; exact neg_ne_zero.mpr hdet_a
  rw [fugacity_q_sq_iff_cross hr hℓ ha0 hat0]
  constructor
  · intro hB
    obtain ⟨eq0, eq1⟩ := proj_B_eq01 hdet_b hB
    have hmul : ℓ * aTilde true * (dBulkVec r ℓ aTilde a * a false) =
        r * aTilde false * (dBulkVec r ℓ aTilde a * a true) := by rw [eq0, eq1]; ring
    have hd_ne : dBulkVec r ℓ aTilde a ≠ 0 := by
      rw [dBulkVec_def]
      exact div_ne_zero
        (mul_ne_zero (sub_ne_zero.mpr hne) (mul_comm (aTilde false) (aTilde true) ▸ hat))
        hdet_ta
    have hmul' : (ℓ * a false * aTilde true) * dBulkVec r ℓ aTilde a =
        (r * a true * aTilde false) * dBulkVec r ℓ aTilde a := by linear_combination hmul
    exact (mul_eq_mul_right_iff.mp hmul').resolve_right hd_ne
  · intro hcross
    have hq := vecDet_eq_of_fugacity_q_sq hr hℓ ha0 hat0
      ((fugacity_q_sq_iff_cross hr hℓ ha0 hat0).mpr hcross)
    have hq0 : vecDet aTilde a = -(r - ℓ) * (a false * aTilde true) / r := by
      rw [vecDet_skew, hq.1]; ring
    have hq1 : vecDet aTilde a = -(r - ℓ) * (a true * aTilde false) / ℓ := by
      rw [vecDet_skew, hq.2]; ring
    rw [← sub_eq_zero, hBulkMat_proj_B_sub r ℓ a aTilde b bTilde hdet_b]
    ext ⟨x, y⟩; cases x <;> simp only [pairKet_apply, Pi.zero_apply]
    · rw [show -(r * aTilde false + dBulkVec r ℓ aTilde a * a false) = 0 by
        rw [dBulkVec_def, hq0]; field_simp; ring, zero_mul]
    · rw [show -(ℓ * aTilde true + dBulkVec r ℓ aTilde a * a true) = 0 by
        rw [dBulkVec_def, hq1]; field_simp; ring, zero_mul]

/-- Two-site bulk projection (`Lem:hbulk`, `\eref{hbulk2}`): projection `(C)` holds iff
`z(aTilde) = q^2 * z(a)`. -/
theorem hBulkMat_proj_C_iff {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    {a aTilde c cTilde : Bool → ℝ} (ha : a false * a true ≠ 0)
    (hat : aTilde false * aTilde true ≠ 0) (hdet1 : vecDet a cTilde ≠ 0)
    (hdet2 : vecDet aTilde c ≠ 0) :
    hBulkMat r ℓ *ᵥ pairKet a aTilde =
        (dBulkTildeVec r ℓ a cTilde - dBulkTildeVec r ℓ aTilde c) • pairKet a aTilde -
          (-dBulkVec r ℓ aTilde c) • pairKet a c -
          dBulkVec r ℓ a cTilde • pairKet cTilde aTilde ↔
      vecFugacity aTilde = asepQ r ℓ ^ 2 * vecFugacity a := by
  have ha0 : a false ≠ 0 := left_ne_zero_of_mul ha
  have hat0 : aTilde false ≠ 0 := left_ne_zero_of_mul hat
  rw [← sub_eq_zero, hBulkMat_proj_C_sub r ℓ a aTilde c cTilde hdet1 hdet2,
    fugacity_q_sq_iff_cross hr hℓ ha0 hat0]
  constructor
  · intro hzero; have h01 := congr_fun hzero (false, true); simp only [Pi.zero_apply] at h01
    linarith
  · intro hcross; ext ⟨x, y⟩; cases x <;> cases y <;> simp only [Pi.zero_apply] <;> linarith

/-- Zero-entry projection obstruction (`Lem:hbulk` part `(iii)`): if
`a_0 a_1 = 0 ∨ aTilde_0 aTilde_1 = 0` with `a, aTilde ≠ 0` and `vecDet a aTilde ≠ 0`, none of the
projection equations `(A)`, `(B)`, `(C)` can hold for `0 < r`, `0 < ℓ`. -/
theorem hBulkMat_proj_no_sol_of_zero {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    {a aTilde b bTilde c cTilde : Bool → ℝ} (ha_ne : a ≠ 0) (hat_ne : aTilde ≠ 0)
    (hdet_a : vecDet a aTilde ≠ 0) (hzero : a false * a true = 0 ∨ aTilde false * aTilde true = 0) :
    (vecDet b bTilde ≠ 0 →
      hBulkMat r ℓ *ᵥ pairKet a b ≠
        (ℓ - dBulkTildeVec r ℓ b bTilde) • pairKet a b -
          dBulkVec r ℓ a aTilde • pairKet b aTilde -
          (-dBulkVec r ℓ b bTilde) • pairKet a bTilde) ∧
    (vecDet b bTilde ≠ 0 →
      hBulkMat r ℓ *ᵥ pairKet b aTilde ≠
        (r + dBulkTildeVec r ℓ b bTilde) • pairKet b aTilde -
          (-dBulkVec r ℓ aTilde a) • pairKet a b -
          dBulkVec r ℓ b bTilde • pairKet bTilde aTilde) ∧
    (vecDet a cTilde ≠ 0 → vecDet aTilde c ≠ 0 →
      hBulkMat r ℓ *ᵥ pairKet a aTilde ≠
        (dBulkTildeVec r ℓ a cTilde - dBulkTildeVec r ℓ aTilde c) • pairKet a aTilde -
          (-dBulkVec r ℓ aTilde c) • pairKet a c -
          dBulkVec r ℓ a cTilde • pairKet cTilde aTilde) := by
  refine ⟨fun hdet_b hA ↦ ?_, fun hdet_b hB ↦ ?_, fun hdet1 hdet2 hC ↦ ?_⟩
  · obtain ⟨eq0, eq1⟩ := proj_A_eq01 hdet_b hA
    rcases hzero with h | h
    · rcases mul_eq_zero.mp h with ha0 | ha1
      · have ha1 : a true ≠ 0 := fun ht ↦ ha_ne (by ext u; cases u <;> simp [ha0, ht])
        rw [dBulkVec_def, ha0, mul_zero, mul_zero, zero_div, zero_mul] at eq1
        exact mul_ne_zero hr.ne' ha1 eq1.symm
      · have ha0 : a false ≠ 0 := fun hf ↦ ha_ne (by ext u; cases u <;> simp [hf, ha1])
        rw [dBulkVec_def, ha1, zero_mul, mul_zero, zero_div, zero_mul] at eq0
        exact mul_ne_zero hℓ.ne' ha0 eq0.symm
    · rcases mul_eq_zero.mp h with hat0 | hat1
      · rw [hat0, mul_zero] at eq0
        exact mul_ne_zero hℓ.ne' (fun h' ↦ hdet_a (by rw [vecDet_def, h', hat0]; ring)) eq0.symm
      · rw [hat1, mul_zero] at eq1
        exact mul_ne_zero hr.ne' (fun h' ↦ hdet_a (by rw [vecDet_def, h', hat1]; ring)) eq1.symm
  · obtain ⟨eq0, eq1⟩ := proj_B_eq01 hdet_b hB
    rcases hzero with h | h
    · rcases mul_eq_zero.mp h with ha0 | ha1
      · rw [ha0, mul_zero] at eq0
        exact mul_ne_zero hr.ne' (fun h' ↦ hdet_a (by rw [vecDet_def, ha0, h']; ring))
          (neg_eq_zero.mp eq0.symm)
      · rw [ha1, mul_zero] at eq1
        exact mul_ne_zero hℓ.ne' (fun h' ↦ hdet_a (by rw [vecDet_def, ha1, h']; ring))
          (neg_eq_zero.mp eq1.symm)
    · rcases mul_eq_zero.mp h with hat0 | hat1
      · have hat1 : aTilde true ≠ 0 := fun ht ↦ hat_ne (by ext u; cases u <;> simp [hat0, ht])
        rw [dBulkVec_def, hat0, mul_zero, mul_zero, zero_div, zero_mul] at eq1
        exact mul_ne_zero hℓ.ne' hat1 (neg_eq_zero.mp eq1.symm)
      · have hat0 : aTilde false ≠ 0 := fun hf ↦ hat_ne (by ext u; cases u <;> simp [hf, hat1])
        rw [dBulkVec_def, hat1, zero_mul, mul_zero, zero_div, zero_mul] at eq0
        exact mul_ne_zero hr.ne' hat0 (neg_eq_zero.mp eq0.symm)
  · have hC' : hBulkMat r ℓ *ᵥ pairKet a aTilde - _ = 0 := sub_eq_zero.mpr hC
    rw [hBulkMat_proj_C_sub r ℓ a aTilde c cTilde hdet1 hdet2] at hC'
    have h01 := congr_fun hC' (false, true); simp only [Pi.zero_apply] at h01
    rcases hzero with h | h
    · rcases mul_eq_zero.mp h with ha0 | ha1
      · have hat0 : aTilde false ≠ 0 := fun h' ↦ hdet_a (by rw [vecDet_def, ha0, h']; ring)
        have ha1 : a true ≠ 0 := fun ht ↦ ha_ne (by ext s; cases s <;> simp [ha0, ht])
        rw [ha0] at h01; exact mul_ne_zero (mul_ne_zero hr.ne' ha1) hat0 (by linarith)
      · have hat1 : aTilde true ≠ 0 := fun h' ↦ hdet_a (by rw [vecDet_def, ha1, h']; ring)
        have ha0 : a false ≠ 0 := fun hf ↦ ha_ne (by ext s; cases s <;> simp [hf, ha1])
        rw [ha1] at h01; exact mul_ne_zero (mul_ne_zero hℓ.ne' ha0) hat1 (by linarith)
    · rcases mul_eq_zero.mp h with hat0 | hat1
      · have ha0 : a false ≠ 0 := fun h' ↦ hdet_a (by rw [vecDet_def, h', hat0]; ring)
        have hat1 : aTilde true ≠ 0 := fun ht ↦ hat_ne (by ext s; cases s <;> simp [hat0, ht])
        rw [hat0] at h01; exact mul_ne_zero (mul_ne_zero hℓ.ne' ha0) hat1 (by linarith)
      · have ha1 : a true ≠ 0 := fun h' ↦ hdet_a (by rw [vecDet_def, h', hat1]; ring)
        have hat0 : aTilde false ≠ 0 := fun hf ↦ hat_ne (by ext s; cases s <;> simp [hf, hat1])
        rw [hat1] at h01; exact mul_ne_zero (mul_ne_zero hr.ne' ha1) hat0 (by linarith)

/-- Counterexample for `Lem:hbulk` (iii) (ll. 1767–1770; see `Papers/arxiv_2211_02844/README.md`
`## Formalization Notes`): omitting the non-proportionality condition `vecDet a aTilde ≠ 0`
lets projection `(C)` hold trivially at `a = (1, 0)`, `aTilde = (2, 0)` even with
`vecDet a cTilde ≠ 0`, `vecDet aTilde c ≠ 0`, and `0 < r, 0 < ℓ`, `r ≠ ℓ`. -/
theorem erratum_lem_hbulk_part_iii_counterexample :
    ∃ (r ℓ : ℝ) (a aTilde c cTilde : Bool → ℝ),
      0 < r ∧ 0 < ℓ ∧ r ≠ ℓ ∧
        a ≠ 0 ∧ aTilde ≠ 0 ∧ vecDet a cTilde ≠ 0 ∧ vecDet aTilde c ≠ 0 ∧
        (a false * a true = 0 ∨ aTilde false * aTilde true = 0) ∧
        hBulkMat r ℓ *ᵥ pairKet a aTilde =
          (dBulkTildeVec r ℓ a cTilde - dBulkTildeVec r ℓ aTilde c) • pairKet a aTilde -
            (-dBulkVec r ℓ aTilde c) • pairKet a c -
            dBulkVec r ℓ a cTilde • pairKet cTilde aTilde := by
  let a : Bool → ℝ := fun s ↦ if s then 0 else 1
  let aTilde : Bool → ℝ := fun s ↦ if s then 0 else 2
  let e1 : Bool → ℝ := fun s ↦ if s then 1 else 0
  refine ⟨4, 1, a, aTilde, e1, e1, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simpa [a] using congr_fun h false
  · intro h; simpa [aTilde] using congr_fun h false
  · simp [vecDet_def, a, e1]
  · simp [vecDet_def, aTilde, e1]
  · exact Or.inl (by simp [a])
  · have hdet1 : vecDet a e1 ≠ 0 := by simp [vecDet_def, a, e1]
    have hdet2 : vecDet aTilde e1 ≠ 0 := by simp [vecDet_def, aTilde, e1]
    rw [← sub_eq_zero, hBulkMat_proj_C_sub 4 1 a aTilde e1 e1 hdet1 hdet2]
    ext ⟨x, y⟩; cases x <;> cases y <;> simp [a, aTilde]

end BulkProjection

end Papers.arxiv_2211_02844
