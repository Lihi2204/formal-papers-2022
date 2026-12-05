module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perfect Y. Gidisu, Michiel E. Hochstenbach,
   "A Restricted SVD Type CUR Decomposition for Matrix Triplets", arXiv:2204.02113 (v5),
   https://arxiv.org/abs/2204.02113, DOI: https://doi.org/10.1137/22m1500666. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02113.Basic
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.NumericalAnalysis.LinearAlgebra.ColumnPermutedQR

import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# RSVD-CUR Decomposition, DEIM/Q-DEIM Algorithms, and CUR/GCUR Connections

Formalization of Section 1 (CUR Frobenius optimality) and Section 4.1 (`Dfn1`, Algorithms 1–3,
RSVD-ID, and Proposition `pp3`) of *A Restricted SVD Type CUR Decomposition for Matrix Triplets*
(`arXiv:2204.02113v5`):

1. CUR middle-matrix formula `curMiddlePinv`, full-rank least-squares equivalence
   `curMiddlePinv_eq_curMiddleLS`, and Stewart's Frobenius optimality theorem
   (`stewart_frobenius_pythagoras`, `stewart_frobenius_optimality`).
2. Rank-`k` RSVD-CUR (`RsvdCurSelectors`, `RsvdCurResult`, coupling invariants, full-rank middle
   formulas, and column/row RSVD-ID).
3. DEIM (Algorithm 1: relational `IsDeimSelection`, deterministic tie-broken `detDeimIndices`,
   unconditional diagonal-scaling invariance `detDeimIndices_mul_diagonal`), Q-DEIM
   (Algorithm 2: `QDeimSpec`, `qdeimIndices`, `exists_qdeim`), and RSVD-CUR-DEIM (Algorithm 3).
4. Generalized CUR (`GsvdPair`) and Proposition `\label{pp3}` (i)–(iii) connecting RSVD-CUR to
   DEIM-CUR of `B⁻¹ * A * G⁻¹`, standard CUR of `A`, and GCUR of `(A, G)` / `(Aᵀ, Bᵀ)`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2204_02113

/-! ### 1. CUR Middle Matrix and Stewart's Frobenius Optimality (§1, `\eqref{eq: cur}`) -/

section CURFrobenius

/-- Canonical CUR middle matrix `M_* = C⁺ * A * R⁺` (`RSVD_CUR.tex` L144, L283, L472). -/
noncomputable def curMiddlePinv {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin k) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  C.pinv * A * R.pinv

/-- Definitional equation for `curMiddlePinv`. -/
theorem curMiddlePinv_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin k) (Fin n) ℝ) :
    curMiddlePinv A C R = C.pinv * A * R.pinv := by rfl

/-- Explicit normal-equation CUR middle matrix `(Cᵀ * C)⁻¹ * Cᵀ * A * Rᵀ * (R * Rᵀ)⁻¹`. -/
noncomputable def curMiddleLS {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin k) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (Cᵀ * C)⁻¹ * Cᵀ * A * Rᵀ * (R * Rᵀ)⁻¹

/-- Definitional equation for `curMiddleLS`. -/
theorem curMiddleLS_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin k) (Fin n) ℝ) :
    curMiddleLS A C R = (Cᵀ * C)⁻¹ * Cᵀ * A * Rᵀ * (R * Rᵀ)⁻¹ := by rfl

/-- When `C` has full column rank (`k`) and `R` has full row rank (`k`), `C⁺ A R⁺` equals
`(Cᵀ C)⁻¹ Cᵀ A Rᵀ (R Rᵀ)⁻¹`. -/
theorem curMiddlePinv_eq_curMiddleLS {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin m) (Fin k) ℝ} {R : Matrix (Fin k) (Fin n) ℝ}
    (hC : C.rank = k) (hR : R.rank = k) :
    curMiddlePinv A C R = curMiddleLS A C R := by
  have hC_inj : Function.Injective C.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective C).mp (hC.trans (Fintype.card_fin k).symm)
  have hR_inj : Function.Injective R.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective R).mp (hR.trans (Fintype.card_fin k).symm)
  have hC_pinv : C.pinv = (Cᵀ * C)⁻¹ * Cᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hC_inj
  have hR_pinv : R.pinv = Rᵀ * (R * Rᵀ)⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective hR_inj
  simp only [curMiddlePinv, curMiddleLS, hC_pinv, hR_pinv, Matrix.mul_assoc]

/-- Orthogonality of the Frobenius optimal residual:
`Cᵀ * (A - C * (C⁺ A R⁺) * R) * Rᵀ = 0` unconditionally for any `A, C, R`. -/
theorem transpose_mul_cur_residual_mul_transpose {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin m) (Fin k) ℝ)
    (R : Matrix (Fin k) (Fin n) ℝ) :
    Cᵀ * (A - C * curMiddlePinv A C R * R) * Rᵀ = 0 := by
  have hCC : Cᵀ * (C * C.pinv) = Cᵀ := by
    have hh : (C * C.pinv)ᵀ = C * C.pinv := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv C).eq
    calc Cᵀ * (C * C.pinv) = Cᵀ * (C * C.pinv)ᵀ := by rw [hh]
      _ = (C * C.pinv * C)ᵀ := (Matrix.transpose_mul (C * C.pinv) C).symm
      _ = Cᵀ := by rw [Matrix.mul_pinv_mul_self]
  have hRR : (R.pinv * R) * Rᵀ = Rᵀ := by
    have hh : (R.pinv * R)ᵀ = R.pinv * R := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul R).eq
    calc (R.pinv * R) * Rᵀ = (R.pinv * R)ᵀ * Rᵀ := by rw [hh]
      _ = (R * (R.pinv * R))ᵀ := (Matrix.transpose_mul R (R.pinv * R)).symm
      _ = Rᵀ := by rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  calc Cᵀ * (A - C * (C.pinv * A * R.pinv) * R) * Rᵀ
      = Cᵀ * A * Rᵀ - (Cᵀ * (C * C.pinv)) * A * ((R.pinv * R) * Rᵀ) := by
          rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
    _ = Cᵀ * A * Rᵀ - Cᵀ * A * Rᵀ := by rw [hCC, hRR]
    _ = 0 := sub_self _

private lemma frobenius_sq_eq_trace {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖X‖ ^ 2 = Matrix.trace (Xᵀ * X) := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.diag_apply, Matrix.mul_apply]

/-- **Pythagorean identity in Frobenius norm for `M_* = C⁺ A R⁺`** (Stewart [27]):
for any `M : Matrix (Fin k) (Fin k) ℝ`,
`‖A - C * M * R‖_F ^ 2 = ‖A - C * M_* * R‖_F ^ 2 + ‖C * (M_* - M) * R‖_F ^ 2`. -/
theorem stewart_frobenius_pythagoras {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin m) (Fin k) ℝ)
    (R : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    let Mstar := curMiddlePinv A C R
    ‖A - C * M * R‖ ^ 2 = ‖A - C * Mstar * R‖ ^ 2 + ‖C * (Mstar - M) * R‖ ^ 2 := by
  intro Mstar
  let E := A - C * Mstar * R
  let D := C * (Mstar - M) * R
  have hdecomp : A - C * M * R = E + D := by
    simp only [E, D, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have horth_mat : R * Eᵀ * C = 0 := by
    have htr := congrArg Matrix.transpose (transpose_mul_cur_residual_mul_transpose A C R)
    simpa [E, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using htr
  have htrace_ED : Matrix.trace (Eᵀ * D) = 0 := by
    calc Matrix.trace (Eᵀ * (C * (Mstar - M) * R))
        = Matrix.trace ((Eᵀ * C) * ((Mstar - M) * R)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((Mstar - M) * R) * (Eᵀ * C)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Mstar - M) * (R * Eᵀ * C)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [horth_mat, Matrix.mul_zero, Matrix.trace_zero]
  have htrace_DE : Matrix.trace (Dᵀ * E) = 0 := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, htrace_ED]
  rw [hdecomp, frobenius_sq_eq_trace, frobenius_sq_eq_trace, frobenius_sq_eq_trace]
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htrace_ED, htrace_DE]
  ring

/-- **Stewart's CUR Frobenius optimality theorem**: `M_* = C⁺ A R⁺` (and hence
`(Cᵀ C)⁻¹ Cᵀ A Rᵀ (R Rᵀ)⁻¹` when `C, R` have full rank) minimizes `‖A - C M R‖_F`. -/
theorem stewart_frobenius_optimality {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin m) (Fin k) ℝ)
    (R : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    ‖A - C * curMiddlePinv A C R * R‖ ≤ ‖A - C * M * R‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hpy := stewart_frobenius_pythagoras A C R M
  dsimp only at hpy
  linarith [hpy, sq_nonneg ‖C * (curMiddlePinv A C R - M) * R‖]

end CURFrobenius

/-! ### 2. Rank-`k` RSVD-CUR Definition (`\label{Dfn1}`) and RSVD-ID (§4.1) -/

section RsvdCurDef

/-- Index-selection tuple `(s, s_G, p, p_B)` for a rank-`k` RSVD-CUR approximation of `(A, B, G)`
(`RSVD_CUR.tex` L271–283). -/
structure RsvdCurSelectors (m n l d k : ℕ) where
  /-- Row selection vector `s` for `A` and `B` (`m`-rows). -/
  s : Fin k → Fin m
  /-- Row selection vector `s_G` for `G` (`d`-rows). -/
  sG : Fin k → Fin d
  /-- Column selection vector `p` for `A` and `G` (`n`-cols). -/
  p : Fin k → Fin n
  /-- Column selection vector `p_B` for `B` (`l`-cols). -/
  pB : Fin k → Fin l

/-- Selection matrix `S = I(:, s)` (`m × k`). -/
def RsvdCurSelectors.S {m n l d k : ℕ} (sel : RsvdCurSelectors m n l d k) :
    Matrix (Fin m) (Fin k) ℝ := Matrix.deimSelectionMatrix sel.s

theorem RsvdCurSelectors.S_def {m n l d k : ℕ} (sel : RsvdCurSelectors m n l d k) :
    sel.S = Matrix.deimSelectionMatrix sel.s := by rfl

/-- Selection matrix `S_G = I(:, s_G)` (`d × k`). -/
def RsvdCurSelectors.SG {m n l d k : ℕ} (sel : RsvdCurSelectors m n l d k) :
    Matrix (Fin d) (Fin k) ℝ := Matrix.deimSelectionMatrix sel.sG

theorem RsvdCurSelectors.SG_def {m n l d k : ℕ} (sel : RsvdCurSelectors m n l d k) :
    sel.SG = Matrix.deimSelectionMatrix sel.sG := by rfl

/-- Selection matrix `P = I(:, p)` (`n × k`). -/
def RsvdCurSelectors.P {m n l d k : ℕ} (sel : RsvdCurSelectors m n l d k) :
    Matrix (Fin n) (Fin k) ℝ := Matrix.deimSelectionMatrix sel.p

theorem RsvdCurSelectors.P_def {m n l d k : ℕ} (sel : RsvdCurSelectors m n l d k) :
    sel.P = Matrix.deimSelectionMatrix sel.p := by rfl

/-- Selection matrix `P_B = I(:, p_B)` (`l × k`). -/
def RsvdCurSelectors.PB {m n l d k : ℕ} (sel : RsvdCurSelectors m n l d k) :
    Matrix (Fin l) (Fin k) ℝ := Matrix.deimSelectionMatrix sel.pB

theorem RsvdCurSelectors.PB_def {m n l d k : ℕ} (sel : RsvdCurSelectors m n l d k) :
    sel.PB = Matrix.deimSelectionMatrix sel.pB := by rfl

/-- Factors and rank-`k` approximations `(A_k, B_k, G_k)` of a coupled RSVD-CUR decomposition
(`\eqref{eq: rsvd-cur}`). -/
structure RsvdCurResult (m n l d k : ℕ) where
  /-- Selected columns `C_A = A P`. -/
  CA : Matrix (Fin m) (Fin k) ℝ
  /-- Selected rows `R_A = Sᵀ A`. -/
  RA : Matrix (Fin k) (Fin n) ℝ
  /-- Middle matrix `M_A = C_A⁺ A R_A⁺`. -/
  MA : Matrix (Fin k) (Fin k) ℝ
  /-- Selected columns `C_B = B P_B`. -/
  CB : Matrix (Fin m) (Fin k) ℝ
  /-- Selected rows `R_B = Sᵀ B`. -/
  RB : Matrix (Fin k) (Fin l) ℝ
  /-- Middle matrix `M_B = C_B⁺ B R_B⁺`. -/
  MB : Matrix (Fin k) (Fin k) ℝ
  /-- Selected columns `C_G = G P`. -/
  CG : Matrix (Fin d) (Fin k) ℝ
  /-- Selected rows `R_G = S_Gᵀ G`. -/
  RG : Matrix (Fin k) (Fin n) ℝ
  /-- Middle matrix `M_G = C_G⁺ G R_G⁺`. -/
  MG : Matrix (Fin k) (Fin k) ℝ
  /-- Rank-`k` approximation `A_k = C_A M_A R_A`. -/
  Ak : Matrix (Fin m) (Fin n) ℝ
  /-- Rank-`k` approximation `B_k = C_B M_B R_B`. -/
  Bk : Matrix (Fin m) (Fin l) ℝ
  /-- Rank-`k` approximation `G_k = C_G M_G R_G`. -/
  Gk : Matrix (Fin d) (Fin n) ℝ

/-- Construct the rank-`k` RSVD-CUR approximation (`\label{Dfn1}`) from `(A, B, G)` and selectors
`sel`. -/
noncomputable def rsvdCurOf {m n l d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin l) ℝ) (G : Matrix (Fin d) (Fin n) ℝ)
    (sel : RsvdCurSelectors m n l d k) : RsvdCurResult m n l d k :=
  let CA := A * sel.P
  let RA := sel.Sᵀ * A
  let MA := curMiddlePinv A CA RA
  let CB := B * sel.PB
  let RB := sel.Sᵀ * B
  let MB := curMiddlePinv B CB RB
  let CG := G * sel.P
  let RG := sel.SGᵀ * G
  let MG := curMiddlePinv G CG RG
  ⟨CA, RA, MA, CB, RB, MB, CG, RG, MG, CA * MA * RA, CB * MB * RB, CG * MG * RG⟩

/-- Definitional equation for `rsvdCurOf`. -/
theorem rsvdCurOf_def {m n l d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin l) ℝ) (G : Matrix (Fin d) (Fin n) ℝ)
    (sel : RsvdCurSelectors m n l d k) :
    rsvdCurOf A B G sel =
      let CA := A * sel.P
      let RA := sel.Sᵀ * A
      let MA := curMiddlePinv A CA RA
      let CB := B * sel.PB
      let RB := sel.Sᵀ * B
      let MB := curMiddlePinv B CB RB
      let CG := G * sel.P
      let RG := sel.SGᵀ * G
      let MG := curMiddlePinv G CG RG
      ⟨CA, RA, MA, CB, RB, MB, CG, RG, MG, CA * MA * RA, CB * MB * RB, CG * MG * RG⟩ := by rfl

/-- Coupling invariants of `rsvdCurOf` (`RSVD_CUR.tex` L282): `A` and `B` share row selector `s`,
while `A` and `G` share column selector `p`. -/
theorem rsvdCurOf_coupling {m n l d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin l) ℝ) (G : Matrix (Fin d) (Fin n) ℝ)
    (sel : RsvdCurSelectors m n l d k) :
    let res := rsvdCurOf A B G sel
    res.CA = A.submatrix id sel.p ∧
      res.CG = G.submatrix id sel.p ∧
      res.RA = A.submatrix sel.s id ∧
      res.RB = B.submatrix sel.s id := by
  intro res
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; simp [res, rsvdCurOf, RsvdCurSelectors.P, Matrix.mul_apply]
  · ext i j; simp [res, rsvdCurOf, RsvdCurSelectors.P, Matrix.mul_apply]
  · simp [res, rsvdCurOf, RsvdCurSelectors.S, Matrix.transpose_deimSelectionMatrix_mul]
  · simp [res, rsvdCurOf, RsvdCurSelectors.S, Matrix.transpose_deimSelectionMatrix_mul]

/-- Column-ID and row-ID reconstructions (`RSVD_CUR.tex` L341–345): `Mtilde = C⁺ A`,
`Mhat = A R⁺`. -/
noncomputable def rsvdColID {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin k) (Fin n) ℝ := C.pinv * A

/-- Definitional equation for `rsvdColID`. -/
theorem rsvdColID_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin k) ℝ) : rsvdColID A C = C.pinv * A := by rfl

/-- Row-ID reconstruction `Mhat = A * R⁺` (`RSVD_CUR.tex` L343–345). -/
noncomputable def rsvdRowID {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin k) (Fin n) ℝ) : Matrix (Fin m) (Fin k) ℝ := A * R.pinv

/-- Definitional equation for `rsvdRowID`. -/
theorem rsvdRowID_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin k) (Fin n) ℝ) : rsvdRowID A R = A * R.pinv := by rfl

theorem rsvdColID_eq_transpose_ls {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin m) (Fin k) ℝ} (hC : C.rank = k) :
    rsvdColID A C = (Cᵀ * C)⁻¹ * Cᵀ * A := by
  have hC_inj : Function.Injective C.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective C).mp (hC.trans (Fintype.card_fin k).symm)
  have hC_pinv : C.pinv = (Cᵀ * C)⁻¹ * Cᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hC_inj
  simp [rsvdColID, hC_pinv, Matrix.mul_assoc]

end RsvdCurDef

/-! ### 3. DEIM (Alg. 1), Q-DEIM (Alg. 2), Diagonal Scaling Invariance, and Alg. 3 -/

section DeimAndQDeim

/-- Exact relational specification of Algorithm 1 (greedy DEIM, `RSVD_CUR.tex` L291–303):
for every `j : Fin k`, `p j` maximizes `|r_j i|` where `r_j` is the DEIM residual of column `j`
with respect to the prefix `p_{<j}`. -/
def IsDeimSelection {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℝ) (p : Fin k → Fin n) : Prop :=
  ∀ (j : Fin k) (i : Fin n),
    let U_prev := Matrix.deimPrefixMatrix U j.1 (Nat.le_of_lt j.2)
    let p_prev : Fin j.1 → Fin n := fun a ↦ p (Fin.castLE (Nat.le_of_lt j.2) a)
    |Matrix.deimResidual U_prev p_prev (fun t ↦ U t j) i| ≤
      |Matrix.deimResidual U_prev p_prev (fun t ↦ U t j) (p j)|

/-- Unfolded characterization of `IsDeimSelection`. -/
theorem isDeimSelection_iff {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℝ) (p : Fin k → Fin n) :
    IsDeimSelection U p ↔
      ∀ (j : Fin k) (i : Fin n),
        let U_prev := Matrix.deimPrefixMatrix U j.1 (Nat.le_of_lt j.2)
        let p_prev : Fin j.1 → Fin n := fun a ↦ p (Fin.castLE (Nat.le_of_lt j.2) a)
        |Matrix.deimResidual U_prev p_prev (fun t ↦ U t j) i| ≤
          |Matrix.deimResidual U_prev p_prev (fun t ↦ U t j) (p j)| := Iff.rfl

private lemma deimIndicesPrefix_castLE {n k : ℕ} [Nonempty (Fin n)]
    (U : Matrix (Fin n) (Fin k) ℝ) :
    ∀ (j : ℕ) (hj : j ≤ k) (a : Fin j),
      Matrix.deimIndicesPrefix U j hj a =
        Matrix.deimIndices U (Fin.castLE hj a) := by
  have hprefix_eq : ∀ (j₂ j₁ : ℕ) (h₁ : j₁ ≤ k) (h₂ : j₂ ≤ k) (h₁₂ : j₁ ≤ j₂) (a : Fin j₁),
      Matrix.deimIndicesPrefix U j₁ h₁ a =
        Matrix.deimIndicesPrefix U j₂ h₂ (Fin.castLE h₁₂ a) := by
    intro j₂
    induction j₂ with
    | zero =>
        intro j₁ h₁ h₂ h₁₂ a
        have h0 : j₁ = 0 := by omega
        subst h0
        exact Fin.elim0 a
    | succ j₂ ih =>
        intro j₁ h₁ h₂ h₁₂ a
        rcases Nat.eq_or_lt_of_le h₁₂ with rfl | hlt
        · rfl
        · have hle' : j₁ ≤ j₂ := Nat.le_of_lt_succ hlt
          have hstep := ih j₁ h₁ (Nat.le_of_succ_le h₂) hle' a
          rw [hstep, Matrix.deimIndicesPrefix_succ, Matrix.deimGreedyStep_def]
          have hcast : Fin.castLE h₁₂ a = (Fin.castLE hle' a).castSucc := by ext; rfl
          rw [hcast, Fin.snoc_castSucc]
  intro j hj a
  rw [Matrix.deimIndices_def]
  exact hprefix_eq k j hj le_rfl hj a

/-- `Matrix.deimIndices U` from `PaperLib` always satisfies `IsDeimSelection U`. -/
theorem deimIndices_isDeimSelection {n k : ℕ} [NeZero n] (U : Matrix (Fin n) (Fin k) ℝ) :
    IsDeimSelection U (Matrix.deimIndices U) := by
  intro j i
  dsimp only
  have hp_eq : (fun a : Fin j.1 ↦ Matrix.deimIndices U (Fin.castLE (Nat.le_of_lt j.2) a)) =
      Matrix.deimIndicesPrefix U j.1 (Nat.le_of_lt j.2) := by
    funext a
    exact (deimIndicesPrefix_castLE U j.1 (Nat.le_of_lt j.2) a).symm
  have harg : Matrix.deimIndices U j =
      Matrix.deimArgmax (Matrix.deimResidual
        (Matrix.deimPrefixMatrix U j.1 (Nat.le_of_lt j.2))
        (Matrix.deimIndicesPrefix U j.1 (Nat.le_of_lt j.2)) (fun t ↦ U t j)) := by
    have heq := (deimIndicesPrefix_castLE U (j.1 + 1) j.2 ⟨j.1, Nat.lt_succ_self j.1⟩).symm
    have hcast : Fin.castLE j.2 ⟨j.1, Nat.lt_succ_self j.1⟩ = j := by ext; rfl
    rw [hcast] at heq
    have hlast : (⟨j.1, Nat.lt_succ_self j.1⟩ : Fin (j.1 + 1)) = Fin.last j.1 := rfl
    rw [hlast] at heq
    rw [heq, Matrix.deimIndicesPrefix_succ, Matrix.deimGreedyStep_def, Fin.snoc_last]
  rw [hp_eq, harg]
  exact Matrix.le_abs_deimArgmax _ i

/-- Unconditional injectivity and invertibility for ANY selector satisfying `IsDeimSelection U p`
when `U.col` is linearly independent. -/
theorem isDeimSelection_injective_and_isUnit {n k : ℕ}
    {U : Matrix (Fin n) (Fin k) ℝ} (hU : LinearIndependent ℝ U.col)
    {p : Fin k → Fin n} (hp : IsDeimSelection U p) :
    Function.Injective p ∧ IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * U) := by
  have hprefix : ∀ (j : ℕ) (hj : j ≤ k),
      Function.Injective (fun a : Fin j ↦ p (Fin.castLE hj a)) ∧
        IsUnit ((Matrix.deimSelectionMatrix (fun a : Fin j ↦ p (Fin.castLE hj a)))ᵀ *
          Matrix.deimPrefixMatrix U j hj) := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨fun a _ ↦ a.elim0, ?_⟩
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_isEmpty]
        exact isUnit_one
    | succ j ih =>
        intro hj
        have hj' : j ≤ k := Nat.le_of_succ_le hj
        obtain ⟨hinj_prev, hInv_prev⟩ := ih hj'
        let U_prev := Matrix.deimPrefixMatrix U j hj'
        let p_prev : Fin j → Fin n := fun a ↦ p (Fin.castLE hj' a)
        let u : Fin n → ℝ := fun i ↦ U i ⟨j, hj⟩
        let r : Fin n → ℝ := Matrix.deimResidual U_prev p_prev u
        have hr_ne : r ≠ 0 := by
          intro h0
          dsimp only [r] at h0
          rw [Matrix.deimResidual_def] at h0
          obtain ⟨c, hc⟩ : ∃ c : Fin j → ℝ, u = U_prev *ᵥ c := ⟨_, sub_eq_zero.mp h0⟩
          have hcol : U.col ⟨j, hj⟩ = ∑ a : Fin j, c a • U.col (Fin.castLE hj' a) := by
            ext i; simpa [U_prev, u, Matrix.mulVec, dotProduct, mul_comm] using congrFun hc i
          have hmem : U.col ⟨j, hj⟩ ∈ Submodule.span ℝ (U.col '' Set.range (Fin.castLE hj')) := by
            rw [hcol]
            exact Submodule.sum_mem _ fun a _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castLE hj' a, ⟨a, rfl⟩, rfl⟩)
          have hnotmem : (⟨j, hj⟩ : Fin k) ∉ Set.range (Fin.castLE hj') := by
            rintro ⟨a, ha⟩; exact absurd (congrArg Fin.val ha) (Nat.ne_of_lt a.isLt)
          exact hU.notMem_span_image hnotmem hmem
        have hr_last_ne : r (p ⟨j, hj⟩) ≠ 0 := by
          intro h0
          apply hr_ne
          ext i
          have hle := hp ⟨j, hj⟩ i
          change |r i| ≤ |r (p ⟨j, hj⟩)| at hle
          rw [h0, abs_zero] at hle
          exact abs_nonpos_iff.mp hle
        have hr_prev0 : ∀ a : Fin j, r (p_prev a) = 0 := fun a ↦ by
          let E := Matrix.deimSelectionMatrix p_prev
          have hE : Eᵀ *ᵥ r = 0 := by
            dsimp only [r]
            rw [Matrix.deimResidual_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (Eᵀ * U_prev)
                ((Matrix.isUnit_iff_isUnit_det _).mp hInv_prev),
              Matrix.one_mulVec, sub_self]
          have ha := congrFun hE a
          rwa [Matrix.transpose_deimSelectionMatrix_mulVec] at ha
        have hnotmem : ∀ a : Fin j, p_prev a ≠ p ⟨j, hj⟩ := fun a heq ↦
          hr_last_ne (heq ▸ hr_prev0 a)
        let p_next : Fin (j + 1) → Fin n := fun a ↦ p (Fin.castLE hj a)
        have hp_snoc : p_next = Fin.snoc p_prev (p ⟨j, hj⟩) := by
          ext a
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · have hl : Fin.castLE hj (Fin.last j) = ⟨j, hj⟩ := rfl
            simp [p_next, hl]
          · have hc : Fin.castLE hj a'.castSucc = Fin.castLE hj' a' := rfl
            simp [p_next, p_prev, hc]
        have hinj_next : Function.Injective p_next := by
          rw [hp_snoc]
          intro a b
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · refine Fin.lastCases (fun _ ↦ rfl) (fun b' hab' ↦ ?_) b
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab'
            exact absurd hab'.symm (hnotmem b')
          · refine Fin.lastCases (fun hab' ↦ ?_) (fun b' hab' ↦ ?_) b
            · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab'
              exact absurd hab' (hnotmem a')
            · simp only [Fin.snoc_castSucc] at hab'
              exact congrArg Fin.castSucc (hinj_prev hab')
        let M_next := (Matrix.deimSelectionMatrix p_next)ᵀ * Matrix.deimPrefixMatrix U (j + 1) hj
        let A₀ := (Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev
        let B₀ : Matrix (Fin j) (Fin 1) ℝ := Matrix.of fun a _ ↦ u (p_prev a)
        let C₀ : Matrix (Fin 1) (Fin j) ℝ := Matrix.of fun _ b ↦ U_prev (p ⟨j, hj⟩) b
        let D₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ u (p ⟨j, hj⟩)
        have hsub : M_next.submatrix finSumFinEquiv finSumFinEquiv =
            Matrix.fromBlocks A₀ B₀ C₀ D₀ := by
          ext (a | a) (b | b)
          · simp only [M_next, A₀, U_prev, Matrix.transpose_deimSelectionMatrix_mul,
              Matrix.submatrix_apply, id_eq, Matrix.deimPrefixMatrix_apply,
              Matrix.fromBlocks_apply₁₁, finSumFinEquiv_apply_left, hp_snoc]
            rw [show Fin.castAdd 1 a = a.castSucc from rfl, Fin.snoc_castSucc]
            rfl
          · fin_cases b
            simp only [M_next, B₀, u, Matrix.transpose_deimSelectionMatrix_mul,
              Matrix.submatrix_apply, id_eq, Matrix.deimPrefixMatrix_apply,
              Matrix.fromBlocks_apply₁₂, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
              hp_snoc, Matrix.of_apply]
            rw [show Fin.castAdd 1 a = a.castSucc from rfl, Fin.snoc_castSucc]
            rfl
          · fin_cases a
            simp only [M_next, C₀, U_prev, Matrix.transpose_deimSelectionMatrix_mul,
              Matrix.submatrix_apply, id_eq, Matrix.deimPrefixMatrix_apply,
              Matrix.fromBlocks_apply₂₁, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
              hp_snoc, Matrix.of_apply]
            rw [show (Fin.natAdd j ⟨0, Nat.zero_lt_one⟩ : Fin (j + 1)) = Fin.last j from rfl,
              Fin.snoc_last]
            rfl
          · fin_cases a; fin_cases b
            simp only [M_next, D₀, u, Matrix.transpose_deimSelectionMatrix_mul,
              Matrix.submatrix_apply, id_eq, Matrix.deimPrefixMatrix_apply,
              Matrix.fromBlocks_apply₂₂, finSumFinEquiv_apply_right, hp_snoc, Matrix.of_apply]
            rw [show (Fin.natAdd j ⟨0, Nat.zero_lt_one⟩ : Fin (j + 1)) = Fin.last j from rfl,
              Fin.snoc_last]
            rfl
        have hC₀ : C₀ * A₀⁻¹ * A₀ = C₀ := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A₀
            ((Matrix.isUnit_iff_isUnit_det A₀).mp hInv_prev), Matrix.mul_one]
        have hdet : M_next.det = A₀.det * (D₀ - C₀ * A₀⁻¹ * B₀).det := by
          rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv M_next, hsub]
          exact Matrix.det_fromBlocks_of_mul_eq_left B₀ D₀ hC₀
        have hschur : (D₀ - C₀ * A₀⁻¹ * B₀).det = r (p ⟨j, hj⟩) := by
          rw [Matrix.det_unique]
          dsimp only [r]
          rw [Matrix.deimResidual_def]
          change D₀ default default - (C₀ * A₀⁻¹ * B₀) default default =
            u (p ⟨j, hj⟩) - (U_prev *ᵥ (A₀⁻¹ *ᵥ ((Matrix.deimSelectionMatrix p_prev)ᵀ *ᵥ u)))
              (p ⟨j, hj⟩)
          have hD₀ : D₀ default default = u (p ⟨j, hj⟩) := rfl
          rw [hD₀]
          congr 1
          rw [Matrix.transpose_deimSelectionMatrix_mulVec]
          simp only [C₀, B₀, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
            Function.comp_apply]
          calc ∑ x : Fin j, (∑ y : Fin j, U_prev (p ⟨j, hj⟩) y * A₀⁻¹ y x) * u (p_prev x)
              = ∑ x : Fin j, ∑ y : Fin j, U_prev (p ⟨j, hj⟩) y * (A₀⁻¹ y x * u (p_prev x)) :=
                  Finset.sum_congr rfl fun x _ ↦ by
                    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by ring
            _ = ∑ y : Fin j, ∑ x : Fin j, U_prev (p ⟨j, hj⟩) y * (A₀⁻¹ y x * u (p_prev x)) :=
                  Finset.sum_comm
            _ = ∑ y : Fin j, U_prev (p ⟨j, hj⟩) y * ∑ x : Fin j, A₀⁻¹ y x * u (p_prev x) :=
                  Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum ..).symm
        have hdet_unit : IsUnit M_next.det := by
          rw [hdet, hschur]
          exact ((Matrix.isUnit_iff_isUnit_det _).mp hInv_prev).mul (Ne.isUnit hr_last_ne)
        exact ⟨hinj_next, (Matrix.isUnit_iff_isUnit_det _).mpr hdet_unit⟩
  simpa [Matrix.deimPrefixMatrix_self] using hprefix k le_rfl

/-- Diagonal column-scaling invariance of DEIM residuals: scaling columns of `U` by nonzero
entries `d j ≠ 0` preserves the relational DEIM condition `IsDeimSelection`. -/
theorem isDeimSelection_mul_diagonal_iff {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℝ)
    {d : Fin k → ℝ} (hd : ∀ j, d j ≠ 0) (p : Fin k → Fin n) :
    IsDeimSelection (U * Matrix.diagonal d) p ↔ IsDeimSelection U p := by
  let U' := U * Matrix.diagonal d
  have hres : ∀ j : Fin k,
      let U_prev := Matrix.deimPrefixMatrix U j.1 (Nat.le_of_lt j.2)
      let U'_prev := Matrix.deimPrefixMatrix U' j.1 (Nat.le_of_lt j.2)
      let p_prev : Fin j.1 → Fin n := fun a ↦ p (Fin.castLE (Nat.le_of_lt j.2) a)
      Matrix.deimResidual U'_prev p_prev (fun t ↦ U' t j) =
        d j • Matrix.deimResidual U_prev p_prev (fun t ↦ U t j) := fun j ↦ by
    intro U_prev U'_prev p_prev
    let d_prev : Fin j.1 → ℝ := fun a ↦ d (Fin.castLE (Nat.le_of_lt j.2) a)
    let D_prev : Matrix (Fin j.1) (Fin j.1) ℝ := Matrix.diagonal d_prev
    have hD_unit : IsUnit D_prev := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ hd _
    have hD_det : IsUnit D_prev.det := (Matrix.isUnit_iff_isUnit_det _).mp hD_unit
    have hU'p : U'_prev = U_prev * D_prev := by
      ext i a
      simp [U'_prev, U_prev, U', D_prev, d_prev, Matrix.mul_diagonal]
    have hcol : (fun t : Fin n ↦ U' t j) = d j • (fun t ↦ U t j) := by
      ext t; simp [U', Matrix.mul_diagonal, mul_comm]
    rw [Matrix.deimResidual_def, Matrix.deimResidual_def, hU'p, hcol, Matrix.mulVec_smul]
    by_cases hEU : IsUnit ((Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev).det
    · have hinv : ((Matrix.deimSelectionMatrix p_prev)ᵀ * (U_prev * D_prev))⁻¹ =
          D_prev⁻¹ * ((Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev)⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.mul_inv_rev]
      have hmul : (U_prev * D_prev) *
            ((Matrix.deimSelectionMatrix p_prev)ᵀ * (U_prev * D_prev))⁻¹ =
          U_prev * ((Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev)⁻¹ := by
        rw [hinv]
        calc (U_prev * D_prev) * (D_prev⁻¹ * ((Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev)⁻¹)
            = U_prev * (D_prev * D_prev⁻¹) *
                ((Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev)⁻¹ := by
                simp only [Matrix.mul_assoc]
          _ = U_prev * ((Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev)⁻¹ := by
              rw [Matrix.mul_nonsing_inv D_prev hD_det, Matrix.mul_one]
      calc (d j • fun t ↦ U t j) -
            (U_prev * D_prev) *ᵥ
              (((Matrix.deimSelectionMatrix p_prev)ᵀ * (U_prev * D_prev))⁻¹ *ᵥ
                (d j • ((Matrix.deimSelectionMatrix p_prev)ᵀ *ᵥ fun t ↦ U t j)))
          = (d j • fun t ↦ U t j) -
              ((U_prev * D_prev) *
                ((Matrix.deimSelectionMatrix p_prev)ᵀ * (U_prev * D_prev))⁻¹) *ᵥ
                (d j • ((Matrix.deimSelectionMatrix p_prev)ᵀ *ᵥ fun t ↦ U t j)) := by
              rw [Matrix.mulVec_mulVec]
        _ = (d j • fun t ↦ U t j) -
              (U_prev * ((Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev)⁻¹) *ᵥ
                (d j • ((Matrix.deimSelectionMatrix p_prev)ᵀ *ᵥ fun t ↦ U t j)) := by rw [hmul]
        _ = (d j • fun t ↦ U t j) -
              d j • (U_prev *ᵥ (((Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev)⁻¹ *ᵥ
                ((Matrix.deimSelectionMatrix p_prev)ᵀ *ᵥ fun t ↦ U t j))) := by
              rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
        _ = d j • ((fun t ↦ U t j) -
              U_prev *ᵥ (((Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev)⁻¹ *ᵥ
                ((Matrix.deimSelectionMatrix p_prev)ᵀ *ᵥ fun t ↦ U t j))) := by
              rw [smul_sub]
    · have h0 : ((Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev)⁻¹ = 0 :=
        Matrix.nonsing_inv_apply_not_isUnit _ hEU
      have h0' : ((Matrix.deimSelectionMatrix p_prev)ᵀ * (U_prev * D_prev))⁻¹ = 0 := by
        apply Matrix.nonsing_inv_apply_not_isUnit
        rw [← Matrix.mul_assoc, Matrix.det_mul]
        intro hmul
        exact hEU (isUnit_of_mul_isUnit_left hmul)
      simp [h0, h0']
  constructor <;> intro hp j i
  · have h := hp j i
    dsimp only at h ⊢
    rw [hres j] at h
    simpa only [Pi.smul_apply, smul_eq_mul, abs_mul,
      mul_le_mul_iff_right₀ (abs_pos.mpr (hd j))] using h
  · have h := hp j i
    dsimp only at h ⊢
    rw [hres j]
    simpa only [Pi.smul_apply, smul_eq_mul, abs_mul,
      mul_le_mul_iff_right₀ (abs_pos.mpr (hd j))] using h

/-- Deterministic tie-broken argmax choosing the smallest index maximizing `|r i|`. -/
noncomputable def detDeimArgmax {n : ℕ} [NeZero n] (r : Fin n → ℝ) : Fin n :=
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ ∀ t : Fin n, |r t| ≤ |r i|
  have hne : S.Nonempty := by
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ |r i|)
      Finset.univ_nonempty
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun t ↦ hm t (Finset.mem_univ t)⟩⟩
  S.min' hne

theorem le_abs_detDeimArgmax {n : ℕ} [NeZero n] (r : Fin n → ℝ) (i : Fin n) :
    |r i| ≤ |r (detDeimArgmax r)| := by
  dsimp only [detDeimArgmax]
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ ∀ t : Fin n, |r t| ≤ |r i|
  have hne : S.Nonempty := by
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ |r i|)
      Finset.univ_nonempty
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun t ↦ hm t (Finset.mem_univ t)⟩⟩
  exact (Finset.mem_filter.mp (S.min'_mem hne)).2 i

theorem detDeimArgmax_smul {n : ℕ} [NeZero n] {c : ℝ} (hc : c ≠ 0) (r : Fin n → ℝ) :
    detDeimArgmax (c • r) = detDeimArgmax r := by
  have hfilter : (Finset.univ.filter fun i : Fin n ↦ ∀ t : Fin n, |(c • r) t| ≤ |(c • r) i|) =
      Finset.univ.filter fun i : Fin n ↦ ∀ t : Fin n, |r t| ≤ |r i| := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul, abs_mul,
      mul_le_mul_iff_right₀ (abs_pos.mpr hc)]
  simp only [detDeimArgmax, hfilter]

/-- Deterministic tie-broken greedy DEIM prefix indices (`Algorithm 1`). -/
noncomputable def detDeimIndicesPrefix {n k : ℕ} [NeZero n] (U : Matrix (Fin n) (Fin k) ℝ) :
    (j : ℕ) → j ≤ k → (Fin j → Fin n)
  | 0, _ => Fin.elim0
  | j + 1, hj =>
      let U_prev := Matrix.deimPrefixMatrix U j (Nat.le_of_succ_le hj)
      let p_prev := detDeimIndicesPrefix U j (Nat.le_of_succ_le hj)
      Fin.snoc p_prev (detDeimArgmax (Matrix.deimResidual U_prev p_prev (fun i ↦ U i ⟨j, hj⟩)))

/-- Deterministic tie-broken greedy DEIM indices `detDeimIndices U : Fin k → Fin n`. -/
noncomputable def detDeimIndices {n k : ℕ} [NeZero n] (U : Matrix (Fin n) (Fin k) ℝ) :
    Fin k → Fin n :=
  detDeimIndicesPrefix U k le_rfl

private lemma detDeimIndicesPrefix_castLE {n k : ℕ} [NeZero n]
    (U : Matrix (Fin n) (Fin k) ℝ) :
    ∀ (j : ℕ) (hj : j ≤ k) (a : Fin j),
      detDeimIndicesPrefix U j hj a = detDeimIndices U (Fin.castLE hj a) := by
  have hprefix : ∀ (j₁ j₂ : ℕ) (h₁ : j₁ ≤ k) (h₂ : j₂ ≤ k) (h₁₂ : j₁ ≤ j₂) (a : Fin j₁),
      detDeimIndicesPrefix U j₁ h₁ a =
        detDeimIndicesPrefix U j₂ h₂ (Fin.castLE h₁₂ a) := by
    intro j₁ j₂ h₁ h₂ h₁₂
    induction j₂ generalizing j₁ with
    | zero =>
        intro a; exact Fin.elim0 (a.cast (by omega))
    | succ j₂ ih =>
        intro a
        rcases Nat.eq_or_lt_of_le h₁₂ with rfl | hlt
        · rfl
        · have hle' : j₁ ≤ j₂ := Nat.le_of_lt_succ hlt
          rw [ih j₁ h₁ (Nat.le_of_succ_le h₂) hle' a]
          simp only [detDeimIndicesPrefix]
          have hcast : Fin.castLE h₁₂ a = (Fin.castLE hle' a).castSucc := by ext; rfl
          rw [hcast, Fin.snoc_castSucc]
  intro j hj a
  exact hprefix j k hj le_rfl hj a

theorem detDeimIndices_isDeimSelection {n k : ℕ} [NeZero n] (U : Matrix (Fin n) (Fin k) ℝ) :
    IsDeimSelection U (detDeimIndices U) := by
  intro j i
  dsimp only
  have hp_eq : (fun a : Fin j.1 ↦ detDeimIndices U (Fin.castLE (Nat.le_of_lt j.2) a)) =
      detDeimIndicesPrefix U j.1 (Nat.le_of_lt j.2) := by
    funext a; exact (detDeimIndicesPrefix_castLE U j.1 (Nat.le_of_lt j.2) a).symm
  have harg : detDeimIndices U j =
      detDeimArgmax (Matrix.deimResidual
        (Matrix.deimPrefixMatrix U j.1 (Nat.le_of_lt j.2))
        (detDeimIndicesPrefix U j.1 (Nat.le_of_lt j.2)) (fun t ↦ U t j)) := by
    have heq := (detDeimIndicesPrefix_castLE U (j.1 + 1) j.2 ⟨j.1, Nat.lt_succ_self j.1⟩).symm
    have hcast : Fin.castLE j.2 ⟨j.1, Nat.lt_succ_self j.1⟩ = j := by ext; rfl
    have hlast : (⟨j.1, Nat.lt_succ_self j.1⟩ : Fin (j.1 + 1)) = Fin.last j.1 := rfl
    rw [hcast, hlast] at heq
    rw [heq]
    dsimp only [detDeimIndicesPrefix]
    exact Fin.snoc_last _ _
  rw [hp_eq, harg]
  exact le_abs_detDeimArgmax _ i

/-- Exact diagonal column-scaling invariance for `detDeimIndices`: scaling columns of `U` by
any invertible diagonal matrix `Matrix.diagonal d` (`∀ j, d j ≠ 0`) produces the exact same
DEIM index tuple. -/
theorem detDeimIndices_mul_diagonal {n k : ℕ} [NeZero n] (U : Matrix (Fin n) (Fin k) ℝ)
    {d : Fin k → ℝ} (hd : ∀ j, d j ≠ 0) :
    detDeimIndices (U * Matrix.diagonal d) = detDeimIndices U := by
  let U' := U * Matrix.diagonal d
  have hprefix : ∀ (j : ℕ) (hj : j ≤ k),
      detDeimIndicesPrefix U' j hj = detDeimIndicesPrefix U j hj := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
        intro hj
        have hj' : j ≤ k := Nat.le_of_succ_le hj
        have hprev : detDeimIndicesPrefix U' j hj' = detDeimIndicesPrefix U j hj' := ih hj'
        let U_prev := Matrix.deimPrefixMatrix U j hj'
        let U'_prev := Matrix.deimPrefixMatrix U' j hj'
        let p_prev := detDeimIndicesPrefix U j hj'
        let d_prev : Fin j → ℝ := fun a ↦ d (Fin.castLE hj' a)
        let D_prev : Matrix (Fin j) (Fin j) ℝ := Matrix.diagonal d_prev
        have hD_det : IsUnit D_prev.det := by
          rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
          exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ hd _
        have hU'p : U'_prev = U_prev * D_prev := by
          ext i a; simp [U'_prev, U_prev, U', D_prev, d_prev, Matrix.mul_diagonal]
        have hcol : (fun t : Fin n ↦ U' t ⟨j, hj⟩) = d ⟨j, hj⟩ • (fun t ↦ U t ⟨j, hj⟩) := by
          ext t; simp [U', Matrix.mul_diagonal, mul_comm]
        have hres : Matrix.deimResidual U'_prev p_prev (fun t ↦ U' t ⟨j, hj⟩) =
            d ⟨j, hj⟩ • Matrix.deimResidual U_prev p_prev (fun t ↦ U t ⟨j, hj⟩) := by
          rw [Matrix.deimResidual_def, Matrix.deimResidual_def, hU'p, hcol, Matrix.mulVec_smul]
          by_cases hEU : IsUnit ((Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev).det
          · have hmul : (U_prev * D_prev) *
                  ((Matrix.deimSelectionMatrix p_prev)ᵀ * (U_prev * D_prev))⁻¹ =
                U_prev * ((Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev)⁻¹ := by
              rw [← Matrix.mul_assoc, Matrix.mul_inv_rev]
              calc (U_prev * D_prev) *
                      (D_prev⁻¹ * ((Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev)⁻¹)
                  = U_prev * (D_prev * D_prev⁻¹) *
                      ((Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev)⁻¹ := by
                      simp only [Matrix.mul_assoc]
                _ = U_prev * ((Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev)⁻¹ := by
                    rw [Matrix.mul_nonsing_inv D_prev hD_det, Matrix.mul_one]
            rw [Matrix.mulVec_mulVec, hmul, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul,
              Matrix.mulVec_smul, ← smul_sub]
          · have h0 : ((Matrix.deimSelectionMatrix p_prev)ᵀ * U_prev)⁻¹ = 0 :=
              Matrix.nonsing_inv_apply_not_isUnit _ hEU
            have h0' : ((Matrix.deimSelectionMatrix p_prev)ᵀ * (U_prev * D_prev))⁻¹ = 0 := by
              apply Matrix.nonsing_inv_apply_not_isUnit
              rw [← Matrix.mul_assoc, Matrix.det_mul]
              intro hmul; exact hEU (isUnit_of_mul_isUnit_left hmul)
            simp [h0, h0']
        dsimp only [detDeimIndicesPrefix]
        rw [hprev]
        congr 1
        rw [hres, detDeimArgmax_smul (hd ⟨j, hj⟩)]
  exact hprefix k le_rfl

/-- Q-DEIM (Algorithm 2, `RSVD_CUR.tex` L306–314) specification: a column permutation `σ` of `Uᵀ`
whose QR factorization `Uᵀ * P_σ = Q * R` has invertible leading `k × k` block `R₁₁`. -/
structure QDeimSpec {n k : ℕ} (hk : k ≤ n) (U : Matrix (Fin n) (Fin k) ℝ)
    (σ : Equiv.Perm (Fin n)) where
  /-- Orthogonal `k × k` factor `Q`. -/
  Q : Matrix (Fin k) (Fin k) ℝ
  /-- Upper-trapezoidal `k × n` factor `R`. -/
  R : Matrix (Fin k) (Fin n) ℝ
  /-- Orthogonality of `Q`. -/
  hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ
  /-- Upper triangularity of the leading `k × k` block `R₁₁`. -/
  hR_tri : (leftCols hk R).IsUpperTriangular
  /-- Invertibility (strict positivity of diagonal) of `R₁₁`. -/
  hR_unit : IsUnit (leftCols hk R)
  /-- QR identity `Uᵀ * P_σ = Q * R`. -/
  hEq : Uᵀ * Matrix.permMatrixHom σ = Q * R

/-- Q-DEIM selected indices `qdeimIndices hk σ = σ ∘ Fin.castLE hk` (`Algorithm 2` line 2). -/
def qdeimIndices {n k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin n)) : Fin k → Fin n :=
  fun j ↦ σ (Fin.castLE hk j)

/-- Q-DEIM yields injective indices and invertible `Eᵀ * U`. -/
theorem qdeim_injective_and_isUnit {n k : ℕ} {hk : k ≤ n} {U : Matrix (Fin n) (Fin k) ℝ}
    {σ : Equiv.Perm (Fin n)} (spec : QDeimSpec hk U σ) :
    Function.Injective (qdeimIndices hk σ) ∧
      IsUnit ((Matrix.deimSelectionMatrix (qdeimIndices hk σ))ᵀ * U) := by
  have hinj : Function.Injective (qdeimIndices hk σ) :=
    σ.injective.comp (Fin.castLE_injective hk)
  have hprod : ((Matrix.deimSelectionMatrix (qdeimIndices hk σ))ᵀ * U)ᵀ =
      spec.Q * leftCols hk spec.R := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.transpose_deimSelectionMatrix_mul, Matrix.submatrix_apply,
      id_eq]
    have hmul := congrFun (congrFun spec.hEq i) (Fin.castLE hk j)
    rw [Matrix.mul_permMatrixHom_apply] at hmul
    simpa [qdeimIndices, leftCols_apply, Matrix.mul_apply] using hmul
  have hunitT : IsUnit ((Matrix.deimSelectionMatrix (qdeimIndices hk σ))ᵀ * U)ᵀ := by
    rw [hprod]
    exact (isUnit_of_mem_orthogonalGroup spec.hQ).mul spec.hR_unit
  exact ⟨hinj, (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [← Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunitT)⟩

/-- Existence of a Q-DEIM factorization (`Algorithm 2`) whenever `U : Fin n × Fin k` (`k ≤ n`)
has full column rank `k`. -/
theorem exists_qdeim {n k : ℕ} (hk : k ≤ n) {U : Matrix (Fin n) (Fin k) ℝ}
    (hU : U.rank = k) :
    ∃ (σ : Equiv.Perm (Fin n)), Nonempty (QDeimSpec hk U σ) := by
  cases k with
  | zero =>
      exact ⟨Equiv.refl _, ⟨⟨1, 0, by simp, fun i _ _ ↦ i.elim0,
        by rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_isEmpty]; exact isUnit_one,
        by ext i; exact i.elim0⟩⟩⟩
  | succ k' =>
      let _ : NeZero n := ⟨by omega⟩
      let p : Fin (k' + 1) → Fin n := detDeimIndices U
      have hU_li : LinearIndependent ℝ U.col := Matrix.mulVec_injective_iff.mp
        ((Matrix.rank_eq_card_iff_mulVec_injective U).mp (hU.trans (Fintype.card_fin _).symm))
      obtain ⟨hp_inj, hEpU⟩ := isDeimSelection_injective_and_isUnit hU_li
        (detDeimIndices_isDeimSelection U)
      let e_fin := Equiv.ofInjective p hp_inj
      classical
      let rest : Finset (Fin n) := Finset.univ \ Finset.univ.image p
      have hrest_card : rest.card = n - (k' + 1) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_image_of_injective _ hp_inj]
        simp
      let embRest := rest.orderEmbOfFin hrest_card
      let σ : Equiv.Perm (Fin n) :=
        Equiv.ofBijective (fun j : Fin n ↦ match (finSplitEquiv hk).symm j with
          | Sum.inl a => p a
          | Sum.inr b => embRest b) (by
            refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ h ↦ ?_, rfl⟩
            cases hj₁ : (finSplitEquiv hk).symm j₁ with
            | inl a₁ =>
                cases hj₂ : (finSplitEquiv hk).symm j₂ with
                | inl a₂ =>
                    simp only [hj₁, hj₂] at h
                    have ha := hp_inj h; subst ha
                    exact (finSplitEquiv hk).symm.injective (hj₁.trans hj₂.symm)
                | inr b₂ =>
                    simp only [hj₁, hj₂] at h
                    have hmem : embRest b₂ ∈ rest := Finset.orderEmbOfFin_mem rest hrest_card b₂
                    rw [← h] at hmem
                    exact absurd (Finset.mem_image_of_mem p (Finset.mem_univ a₁))
                      (Finset.mem_sdiff.mp hmem).2
            | inr b₁ =>
                cases hj₂ : (finSplitEquiv hk).symm j₂ with
                | inl a₂ =>
                    simp only [hj₁, hj₂] at h
                    have hmem : embRest b₁ ∈ rest := Finset.orderEmbOfFin_mem rest hrest_card b₁
                    rw [h] at hmem
                    exact absurd (Finset.mem_image_of_mem p (Finset.mem_univ a₂))
                      (Finset.mem_sdiff.mp hmem).2
                | inr b₂ =>
                    simp only [hj₁, hj₂] at h
                    have hb := embRest.injective h; subst hb
                    exact (finSplitEquiv hk).symm.injective (hj₁.trans hj₂.symm))
      let M : Matrix (Fin (k' + 1)) (Fin n) ℝ := Uᵀ * Matrix.permMatrixHom σ
      let M₁ := leftCols hk M
      have hM₁_eq : M₁ = ((Matrix.deimSelectionMatrix p)ᵀ * U)ᵀ := by
        ext i j
        have hσj : σ (Fin.castLE hk j) = p j := by
          have heq : (finSplitEquiv hk).symm (Fin.castLE hk j) = Sum.inl j :=
            (finSplitEquiv hk).symm_apply_eq.mpr (finSplitEquiv_inl hk j).symm
          simp [σ, heq]
        dsimp only [M₁, M]
        rw [leftCols_apply, Matrix.mul_permMatrixHom_apply, hσj, Matrix.transpose_apply,
          Matrix.transpose_apply, Matrix.transpose_deimSelectionMatrix_mul,
          Matrix.submatrix_apply, id_eq]
      have hM₁_rank : M₁.rank = k' + 1 := by
        rw [hM₁_eq, Matrix.rank_transpose,
          (Matrix.rank_eq_card_iff_mulVec_injective _).mpr
            (Matrix.mulVec_injective_iff_isUnit.mpr hEpU), Fintype.card_fin]
      obtain ⟨Q, R₁, hQ_u, hR₁_tri, _, hM₁_qr, hR₁_pos⟩ :=
        Matrix.exists_thin_qr_factorization (le_refl (k' + 1)) M₁
      have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin (k' + 1)) ℝ := by
        rw [Matrix.mem_orthogonalGroup_iff', ← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact Matrix.isUnitaryCols_iff.mp hQ_u
      let R : Matrix (Fin (k' + 1)) (Fin n) ℝ := Qᵀ * M
      have hR_left : leftCols hk R = R₁ := by
        ext i j
        have h1 : (Qᵀ * M₁) i j = (Qᵀ * (Q * R₁)) i j := by rw [← hM₁_qr]
        have hQQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (k' + 1)) ℝ).mp hQ_orth
        rw [← Matrix.mul_assoc, hQQ, Matrix.one_mul] at h1
        simpa [R, leftCols_apply, M₁, Matrix.mul_apply] using h1
      have hR₁_unit : IsUnit R₁ := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hR₁_tri,
          isUnit_iff_ne_zero]
        exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR₁_pos hM₁_rank j).ne'
      have hQR_eq : Uᵀ * Matrix.permMatrixHom σ = Q * R := by
        have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (k' + 1)) ℝ).mp hQ_orth
        simp only [M, R, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]
      exact ⟨σ, ⟨⟨Q, R, hQ_orth, hR_left ▸ hR₁_tri, hR_left ▸ hR₁_unit, hQR_eq⟩⟩⟩

/-- **Algorithm 3 (`RSVD-CUR-DEIM`, `RSVD_CUR.tex` L319–338)**: construct the coupled rank-`k`
RSVD-CUR selectors and decomposition using `detDeimIndices` on the leading `k` columns of
`W, Z, U, V`. -/
noncomputable def rsvdCurDeimSelectors {m n l d k : ℕ} [NeZero m] [NeZero n] [NeZero l] [NeZero d]
    (hm : k ≤ m) (hn : k ≤ n) (hl : k ≤ l) (hd : k ≤ d) (R : RestrictedSVD m n l d) :
    RsvdCurSelectors m n l d k :=
  ⟨detDeimIndices (leftCols hm R.Z),
    detDeimIndices (leftCols hd R.V),
    detDeimIndices (leftCols hn R.W),
    detDeimIndices (leftCols hl R.U)⟩

/-- Definitional equation for `rsvdCurDeimSelectors`. -/
theorem rsvdCurDeimSelectors_def {m n l d k : ℕ} [NeZero m] [NeZero n] [NeZero l] [NeZero d]
    (hm : k ≤ m) (hn : k ≤ n) (hl : k ≤ l) (hd : k ≤ d) (R : RestrictedSVD m n l d) :
    rsvdCurDeimSelectors hm hn hl hd R =
      ⟨detDeimIndices (leftCols hm R.Z),
        detDeimIndices (leftCols hd R.V),
        detDeimIndices (leftCols hn R.W),
        detDeimIndices (leftCols hl R.U)⟩ := by rfl

/-- Well-definedness of Algorithm 3: all four projected matrices `W_kᵀ P`, `Sᵀ Z_k`, `U_kᵀ P_B`,
`S_Gᵀ V_k` are unconditionally invertible. -/
theorem rsvdCurDeim_isUnit {m n l d k : ℕ} [NeZero m] [NeZero n] [NeZero l] [NeZero d]
    (hm : k ≤ m) (hn : k ≤ n) (hl : k ≤ l) (hd : k ≤ d)
    {R : RestrictedSVD m n l d} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin m) (Fin l) ℝ} {G : Matrix (Fin d) (Fin n) ℝ}
    (hR : R.IsRestrictedSVD A B G) :
    let sel := rsvdCurDeimSelectors hm hn hl hd R
    IsUnit (sel.Sᵀ * leftCols hm R.Z) ∧
      IsUnit (sel.SGᵀ * leftCols hd R.V) ∧
      IsUnit ((leftCols hn R.W)ᵀ * sel.P) ∧
      IsUnit ((leftCols hl R.U)ᵀ * sel.PB) := by
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨hU, hV, hZ, hW, _⟩
  intro sel
  have hcol_li : ∀ {p : ℕ} (hp : k ≤ p) {M : Matrix (Fin p) (Fin p) ℝ},
      IsUnit M → LinearIndependent ℝ (leftCols hp M).col := fun hp M hM ↦ by
    apply Matrix.mulVec_injective_iff.mp
    intro x y hxy
    have hxy' : M *ᵥ (fun i ↦ if h : i.1 < k then x ⟨i.1, h⟩ else 0) =
        M *ᵥ (fun i ↦ if h : i.1 < k then y ⟨i.1, h⟩ else 0) := by
      ext r
      have hsum : ∀ z : Fin k → ℝ,
          (M *ᵥ (fun i ↦ if h : i.1 < k then z ⟨i.1, h⟩ else 0)) r =
            ((leftCols hp M) *ᵥ z) r := fun z ↦ by
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
          ← Equiv.sum_comp (finSplitEquiv hp), Fintype.sum_sum_type]
        have hz0 : (∑ b : Fin (_ - k), M r (finSplitEquiv hp (Sum.inr b)) *
            (if h : (finSplitEquiv hp (Sum.inr b) : ℕ) < k then
              z ⟨_, h⟩ else 0)) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by
            have hnot : ¬ (finSplitEquiv hp (Sum.inr b) : ℕ) < k := by
              simp only [finSplitEquiv_inr]; omega
            rw [dite_eq_right hnot, mul_zero]
        rw [hz0, add_zero]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [a.2, leftCols_apply]
      rw [hsum x, hsum y, hxy]
    have hvec := (Matrix.mulVec_injective_iff_isUnit.mpr hM) hxy'
    ext a
    have ha := congrFun hvec (Fin.castLE hp a)
    simpa [a.2] using ha
  have hSZ := (isDeimSelection_injective_and_isUnit (hcol_li hm hZ)
    (detDeimIndices_isDeimSelection (leftCols hm R.Z))).2
  have hSGV := (isDeimSelection_injective_and_isUnit (hcol_li hd (isUnit_of_mem_orthogonalGroup hV))
    (detDeimIndices_isDeimSelection (leftCols hd R.V))).2
  have hWP := (isDeimSelection_injective_and_isUnit (hcol_li hn hW)
    (detDeimIndices_isDeimSelection (leftCols hn R.W))).2
  have hUPB := (isDeimSelection_injective_and_isUnit (hcol_li hl (isUnit_of_mem_orthogonalGroup hU))
    (detDeimIndices_isDeimSelection (leftCols hl R.U))).2
  refine ⟨hSZ, hSGV, ?_, ?_⟩
  · have htr : ((leftCols hn R.W)ᵀ * sel.P)ᵀ = sel.Pᵀ * leftCols hn R.W := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [← Matrix.det_transpose, htr]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hWP)
  · have htr : ((leftCols hl R.U)ᵀ * sel.PB)ᵀ = sel.PBᵀ * leftCols hl R.U := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [← Matrix.det_transpose, htr]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hUPB)

end DeimAndQDeim

/-! ### 4. Connections to Standard CUR and Generalized CUR (Proposition `\label{pp3}`) -/

section Prop3

/-- GSVD of a matrix pair `(A, G)` in the GCUR convention (`RSVD_CUR.tex` L361,
cf. Gidisu–Hochstenbach 2021 Def. 4.1): `A = U * DA * Wᵀ`, `G = V * DG * Wᵀ` with `U, V`
orthogonal, `W` invertible, and `DA, DG` quasi-diagonal. -/
structure GsvdPair (m n d : ℕ) where
  /-- Left orthogonal `m × m` factor `U`. -/
  U : Matrix (Fin m) (Fin m) ℝ
  /-- Left orthogonal `d × d` factor `V` for `G`. -/
  V : Matrix (Fin d) (Fin d) ℝ
  /-- Common invertible `n × n` right factor `W`. -/
  W : Matrix (Fin n) (Fin n) ℝ
  /-- Quasi-diagonal `m × n` factor `DA`. -/
  DA : Matrix (Fin m) (Fin n) ℝ
  /-- Quasi-diagonal `d × n` factor `DG`. -/
  DG : Matrix (Fin d) (Fin n) ℝ

/-- Validity predicate for a GSVD of a matrix pair `(A, G)`. -/
def GsvdPair.IsGsvdPair {m n d : ℕ} (P : GsvdPair m n d)
    (A : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  P.U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
    P.V ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
    IsUnit P.W ∧
    IsQuasiDiagonal P.DA ∧
    IsQuasiDiagonal P.DG ∧
    A = P.U * P.DA * P.Wᵀ ∧
    G = P.V * P.DG * P.Wᵀ

/-- Definitional characterization of `GsvdPair.IsGsvdPair`. -/
theorem GsvdPair.isGsvdPair_def {m n d : ℕ} (P : GsvdPair m n d)
    (A : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin d) (Fin n) ℝ) :
    P.IsGsvdPair A G ↔
      P.U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
        P.V ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
        IsUnit P.W ∧ IsQuasiDiagonal P.DA ∧ IsQuasiDiagonal P.DG ∧
        A = P.U * P.DA * P.Wᵀ ∧ G = P.V * P.DG * P.Wᵀ := Iff.rfl

/-- DEIM-GCUR selectors `(s, s_G, p)` for a matrix pair `(A, G)`. -/
noncomputable def gcurDeimSelectors {m n d k : ℕ} [NeZero m] [NeZero n] [NeZero d]
    (hm : k ≤ m) (hn : k ≤ n) (hd : k ≤ d) (P : GsvdPair m n d) :
    (Fin k → Fin m) × (Fin k → Fin d) × (Fin k → Fin n) :=
  (detDeimIndices (leftCols hm P.U),
    detDeimIndices (leftCols hd P.V),
    detDeimIndices (leftCols hn P.W))

/-- Definitional equation for `gcurDeimSelectors`. -/
theorem gcurDeimSelectors_def {m n d k : ℕ} [NeZero m] [NeZero n] [NeZero d]
    (hm : k ≤ m) (hn : k ≤ n) (hd : k ≤ d) (P : GsvdPair m n d) :
    gcurDeimSelectors hm hn hd P =
      (detDeimIndices (leftCols hm P.U),
        detDeimIndices (leftCols hd P.V),
        detDeimIndices (leftCols hn P.W)) := by rfl

private lemma isQuasiDiagonal_square_eq_diagonal {m : ℕ} {D : Matrix (Fin m) (Fin m) ℝ}
    (hD : IsQuasiDiagonal D) : D = Matrix.diagonal (fun i ↦ D i i) := by
  rw [isQuasiDiagonal_def] at hD
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, hD i j (Fin.val_ne_of_ne hij)]

private lemma isUnit_square_diagonal_of_mul_orth_eq {m : ℕ}
    {B Z D U : Matrix (Fin m) (Fin m) ℝ} (hB : IsUnit B) (hZ : IsUnit Z)
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hD : IsQuasiDiagonal D)
    (heq : B = Z * D * Uᵀ) :
    IsUnit D ∧ (∀ i : Fin m, D i i ≠ 0) ∧ B⁻¹ = U * D⁻¹ * Z⁻¹ := by
  have hU_unit : IsUnit U := isUnit_of_mem_orthogonalGroup hU
  have hZ_det : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det _).mp hZ
  have hUt_det : IsUnit Uᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hU_unit
  have hD_eq : D = Z⁻¹ * B * (Uᵀ)⁻¹ := by
    calc D = (Z⁻¹ * Z) * D * (Uᵀ * (Uᵀ)⁻¹) := by
          rw [Matrix.nonsing_inv_mul Z hZ_det, Matrix.mul_nonsing_inv Uᵀ hUt_det,
            Matrix.one_mul, Matrix.mul_one]
      _ = Z⁻¹ * (Z * D * Uᵀ) * (Uᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Z⁻¹ * B * (Uᵀ)⁻¹ := by rw [← heq]
  have hZ_inv : IsUnit Z⁻¹ :=
    ⟨⟨Z⁻¹, Z, Matrix.nonsing_inv_mul Z hZ_det, Matrix.mul_nonsing_inv Z hZ_det⟩, rfl⟩
  have hUt_inv : IsUnit (Uᵀ)⁻¹ :=
    ⟨⟨(Uᵀ)⁻¹, Uᵀ, Matrix.nonsing_inv_mul Uᵀ hUt_det, Matrix.mul_nonsing_inv Uᵀ hUt_det⟩, rfl⟩
  have hD_unit : IsUnit D := hD_eq ▸ (hZ_inv.mul hB).mul hUt_inv
  have hdiag := isQuasiDiagonal_square_eq_diagonal hD
  have hD_ne : ∀ i : Fin m, D i i ≠ 0 := by
    have hdet : D.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det D).mp hD_unit).ne_zero
    rw [hdiag, Matrix.det_diagonal] at hdet
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i)
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det _).mp hD_unit
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hmul : B * (U * D⁻¹ * Z⁻¹) = 1 := by
    calc B * (U * D⁻¹ * Z⁻¹) = (Z * D * Uᵀ) * (U * D⁻¹ * Z⁻¹) := by rw [heq]
      _ = Z * D * (Uᵀ * U) * D⁻¹ * Z⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Z * (D * D⁻¹) * Z⁻¹ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv D hD_det, Matrix.mul_one, Matrix.mul_nonsing_inv Z hZ_det]
  exact ⟨hD_unit, hD_ne, Matrix.inv_eq_right_inv hmul⟩

private lemma isUnit_square_diagonal_of_mul_orth_eq_one {m : ℕ}
    {Z D U : Matrix (Fin m) (Fin m) ℝ} (hZ : IsUnit Z)
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hD : IsQuasiDiagonal D)
    (heq : 1 = Z * D * Uᵀ) :
    IsUnit D ∧ (∀ i : Fin m, D i i ≠ 0) ∧ Z = U * D⁻¹ := by
  obtain ⟨hD_unit, hD_ne, h1inv⟩ :=
    isUnit_square_diagonal_of_mul_orth_eq isUnit_one hZ hU hD heq
  have hZ_det : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det _).mp hZ
  rw [inv_one] at h1inv
  have hZ_eq : Z = U * D⁻¹ := by
    calc Z = 1 * Z := (Matrix.one_mul Z).symm
      _ = (U * D⁻¹ * Z⁻¹) * Z := by rw [h1inv]
      _ = U * D⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Z hZ_det, Matrix.mul_one]
  exact ⟨hD_unit, hD_ne, hZ_eq⟩

private lemma detDeimIndices_leftCols_mul_diagonal {m k : ℕ} [NeZero m] (hk : k ≤ m)
    (U : Matrix (Fin m) (Fin m) ℝ) {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) :
    detDeimIndices (leftCols hk (U * Matrix.diagonal d)) = detDeimIndices (leftCols hk U) := by
  have hleft : leftCols hk (U * Matrix.diagonal d) =
      leftCols hk U * Matrix.diagonal (fun j ↦ d (Fin.castLE hk j)) := by
    ext i j
    simp [leftCols_apply, Matrix.mul_diagonal]
  rw [hleft]
  exact detDeimIndices_mul_diagonal _ fun j ↦ hd (Fin.castLE hk j)

private lemma square_quasiDiagonal_inv_eq {m : ℕ} {D : Matrix (Fin m) (Fin m) ℝ}
    (hD : IsQuasiDiagonal D) (hd : ∀ i : Fin m, D i i ≠ 0) :
    D⁻¹ = Matrix.diagonal (fun i ↦ (D i i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  conv_lhs => rw [isQuasiDiagonal_square_eq_diagonal hD]
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply, hd i]

private lemma inv_mul_quasiDiagonal_mul_inv_eq {m n : ℕ}
    {DB : Matrix (Fin m) (Fin m) ℝ} {DA : Matrix (Fin m) (Fin n) ℝ}
    {DG : Matrix (Fin n) (Fin n) ℝ} (hDB : IsQuasiDiagonal DB) (hDA : IsQuasiDiagonal DA)
    (hDG : IsQuasiDiagonal DG) (hDB_ne : ∀ i, DB i i ≠ 0) (hDG_ne : ∀ j, DG j j ≠ 0)
    (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) :
    let s : Fin (min m n) → ℝ := fun t ↦
      DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t) /
        (DB (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_left m n) t) *
          DG (Fin.castLE (min_le_right m n) t) (Fin.castLE (min_le_right m n) t))
    IsQuasiDiagonal (DB⁻¹ * DA * DG⁻¹) ∧
      DB⁻¹ * DA * DG⁻¹ = (Matrix.FullSVD.mk U s V).sigmaMatrix := by
  intro s
  have hDB_inv : DB⁻¹ = Matrix.diagonal (fun i ↦ (DB i i)⁻¹) :=
    square_quasiDiagonal_inv_eq hDB hDB_ne
  have hDG_inv : DG⁻¹ = Matrix.diagonal (fun j ↦ (DG j j)⁻¹) :=
    square_quasiDiagonal_inv_eq hDG hDG_ne
  have hentry : ∀ (i : Fin m) (j : Fin n),
      (DB⁻¹ * DA * DG⁻¹) i j = (DB i i)⁻¹ * DA i j * (DG j j)⁻¹ := fun i j ↦ by
    rw [hDB_inv, hDG_inv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hqd : IsQuasiDiagonal (DB⁻¹ * DA * DG⁻¹) := (isQuasiDiagonal_def _).mpr fun i j hij ↦ by
    rw [hentry, (isQuasiDiagonal_def DA).mp hDA i j hij, mul_zero, zero_mul]
  refine ⟨hqd, ?_⟩
  ext i j
  rw [hentry, Matrix.FullSVD.sigmaMatrix_apply]
  split_ifs with h
  · have hi : Fin.castLE (min_le_left m n) ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ = i := rfl
    have hj : Fin.castLE (min_le_right m n) ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ = j :=
      Fin.ext h
    dsimp only [s]
    rw [hi, hj]
    ring
  · rw [(isQuasiDiagonal_def DA).mp hDA i j h, mul_zero, zero_mul]

/-- **Proposition 1(i) (`RSVD_CUR.tex` L349, L356)**: if `B : m × m` and `G : n × n` are
invertible, any Restricted SVD `R` of `(A, B, G)` yields explicit inverses
`B⁻¹ = R.U * R.DB⁻¹ * R.Z⁻¹` and `G⁻¹ = (R.Wᵀ)⁻¹ * R.DG⁻¹ * R.Vᵀ`, and factorizes
`B⁻¹ * A * G⁻¹ = R.U * (R.DB⁻¹ * R.DA * R.DG⁻¹) * R.Vᵀ` with quasi-diagonal middle factor.
When the resulting diagonal `s t = R.DA t t / (R.DB t t * R.DG t t)` is nonnegative and
nonincreasing (`\eqref{eq:diagmat}`), `⟨R.U, s, R.V⟩` is a full ordered SVD of `B⁻¹ * A * G⁻¹`
whose DEIM-CUR row and column selectors coincide with `(sel.pB, sel.sG)`. -/
theorem prop1_i_cur_connection {m n k : ℕ} [NeZero m] [NeZero n] (hm : k ≤ m) (hn : k ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin m) ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B) (hG : IsUnit G) {R : RestrictedSVD m n m n}
    (hR : R.IsRestrictedSVD A B G) :
    let s : Fin (min m n) → ℝ := fun t ↦
      R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t) /
        (R.DB (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_left m n) t) *
          R.DG (Fin.castLE (min_le_right m n) t) (Fin.castLE (min_le_right m n) t))
    let F : Matrix.FullSVD m n := ⟨R.U, s, R.V⟩
    let sel := rsvdCurDeimSelectors hm hn hm hn R
    IsUnit R.DB ∧ IsUnit R.DG ∧
      B⁻¹ = R.U * R.DB⁻¹ * R.Z⁻¹ ∧ G⁻¹ = (R.Wᵀ)⁻¹ * R.DG⁻¹ * R.Vᵀ ∧
      B⁻¹ * A * G⁻¹ = R.U * (R.DB⁻¹ * R.DA * R.DG⁻¹) * R.Vᵀ ∧
      IsQuasiDiagonal (R.DB⁻¹ * R.DA * R.DG⁻¹) ∧
      B⁻¹ * A * G⁻¹ = F.eval ∧
      ((∀ t, 0 ≤ s t) → Antitone s → F.IsFullSVD (B⁻¹ * A * G⁻¹)) ∧
      detDeimIndices (leftCols hm F.U) = sel.pB ∧
      detDeimIndices (leftCols hn F.V) = sel.sG := by
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨hU, hV, hZ, hW, hDA, hDB, hDG, hA_eq, hB_eq, hG_eq⟩
  obtain ⟨hDB_unit, hDB_ne, hB_inv⟩ := isUnit_square_diagonal_of_mul_orth_eq hB hZ hU hDB hB_eq
  have hGt_unit : IsUnit Gᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hG
  have hDG_diag := isQuasiDiagonal_square_eq_diagonal hDG
  have hDG_symm : R.DGᵀ = R.DG := by rw [hDG_diag, Matrix.diagonal_transpose]
  have hGt_eq : Gᵀ = R.W * R.DG * R.Vᵀ := by
    calc Gᵀ = (R.V * R.DG * R.Wᵀ)ᵀ := by rw [hG_eq]
      _ = R.W * R.DGᵀ * R.Vᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = R.W * R.DG * R.Vᵀ := by rw [hDG_symm]
  obtain ⟨hDG_unit, hDG_ne, hGt_inv⟩ :=
    isUnit_square_diagonal_of_mul_orth_eq hGt_unit hW hV hDG hGt_eq
  have hG_inv : G⁻¹ = (R.Wᵀ)⁻¹ * R.DG⁻¹ * R.Vᵀ := by
    have h1 := congrArg Matrix.transpose hGt_inv
    have hDG_inv_symm : (R.DG⁻¹)ᵀ = R.DG⁻¹ := by rw [Matrix.transpose_nonsing_inv, hDG_symm]
    rw [Matrix.transpose_nonsing_inv] at h1
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
      hDG_inv_symm, Matrix.mul_assoc] using h1
  have hZ_det : IsUnit R.Z.det := (Matrix.isUnit_iff_isUnit_det _).mp hZ
  have hWt_det : IsUnit R.Wᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hW
  have hmid : B⁻¹ * A * G⁻¹ = R.U * (R.DB⁻¹ * R.DA * R.DG⁻¹) * R.Vᵀ := by
    calc B⁻¹ * A * G⁻¹
        = (R.U * R.DB⁻¹ * R.Z⁻¹) * (R.Z * R.DA * R.Wᵀ) * ((R.Wᵀ)⁻¹ * R.DG⁻¹ * R.Vᵀ) := by
            rw [hB_inv, hA_eq, hG_inv]
      _ = R.U * (R.DB⁻¹ * (R.Z⁻¹ * R.Z) * R.DA * (R.Wᵀ * (R.Wᵀ)⁻¹) * R.DG⁻¹) * R.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = R.U * (R.DB⁻¹ * R.DA * R.DG⁻¹) * R.Vᵀ := by
            rw [Matrix.nonsing_inv_mul R.Z hZ_det, Matrix.mul_nonsing_inv R.Wᵀ hWt_det,
              Matrix.mul_one, Matrix.mul_one]
  obtain ⟨hqd, hsigma⟩ := inv_mul_quasiDiagonal_mul_inv_eq hDB hDA hDG hDB_ne hDG_ne R.U R.V
  intro s F sel
  have hFeval : B⁻¹ * A * G⁻¹ = F.eval := by rw [hmid, hsigma, Matrix.FullSVD.eval_def]
  refine ⟨hDB_unit, hDG_unit, hB_inv, hG_inv, hmid, hqd, hFeval, ?_, rfl, rfl⟩
  intro hs_nn hs_anti
  exact (Matrix.FullSVD.isFullSVD_def F (B⁻¹ * A * G⁻¹)).mpr ⟨hU, hV, hs_nn, hs_anti, hFeval⟩

/-- Uniqueness addendum to **Proposition 1(i)**: when the singular values of `B⁻¹ * A * G⁻¹` are
positive and distinct on the top `k` indices, *any* ordered full SVD `D` of `B⁻¹ * A * G⁻¹` yields
the exact same DEIM-CUR row and column selectors `(sel.pB, sel.sG)`. -/
theorem prop1_i_cur_selectors_eq {m n k : ℕ} [NeZero m] [NeZero n] (hm : k ≤ m) (hn : k ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin m) ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B) (hG : IsUnit G) {R : RestrictedSVD m n m n}
    (hR : R.IsRestrictedSVD A B G)
    (hs_nn : ∀ t : Fin (min m n), 0 ≤
      R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t) /
        (R.DB (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_left m n) t) *
          R.DG (Fin.castLE (min_le_right m n) t) (Fin.castLE (min_le_right m n) t)))
    (hs_anti : Antitone fun t : Fin (min m n) ↦
      R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t) /
        (R.DB (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_left m n) t) *
          R.DG (Fin.castLE (min_le_right m n) t) (Fin.castLE (min_le_right m n) t)))
    (hs_pos : ∀ t : Fin (min m n), t.1 < k → 0 <
      R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t) /
        (R.DB (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_left m n) t) *
          R.DG (Fin.castLE (min_le_right m n) t) (Fin.castLE (min_le_right m n) t)))
    (hs_simple : ∀ i j : Fin (min m n), i.1 < k → j ≠ i →
      R.DA (Fin.castLE (min_le_left m n) j) (Fin.castLE (min_le_right m n) j) /
        (R.DB (Fin.castLE (min_le_left m n) j) (Fin.castLE (min_le_left m n) j) *
          R.DG (Fin.castLE (min_le_right m n) j) (Fin.castLE (min_le_right m n) j)) ≠
      R.DA (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) /
        (R.DB (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_left m n) i) *
          R.DG (Fin.castLE (min_le_right m n) i) (Fin.castLE (min_le_right m n) i)))
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD (B⁻¹ * A * G⁻¹)) :
    let sel := rsvdCurDeimSelectors hm hn hm hn R
    detDeimIndices (leftCols hm D.U) = sel.pB ∧
      detDeimIndices (leftCols hn D.V) = sel.sG := by
  obtain ⟨_, _, _, _, _, _, _, hF_fn, _, _⟩ := prop1_i_cur_connection hm hn hB hG hR
  let s : Fin (min m n) → ℝ := fun t ↦
    R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t) /
      (R.DB (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_left m n) t) *
        R.DG (Fin.castLE (min_le_right m n) t) (Fin.castLE (min_le_right m n) t))
  let F : Matrix.FullSVD m n := ⟨R.U, s, R.V⟩
  have hF_thin := (hF_fn hs_nn hs_anti).toOrderedThinSVD
  have hD_thin := hD.toOrderedThinSVD
  have hs_eq : F.toThin.s = D.toThin.s := hF_thin.singularValues_unique hD_thin
  have hex : ∀ j : Fin k, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ i, D.U i (Fin.castLE hm j) = ε * R.U i (Fin.castLE hm j)) ∧
      (∀ l, D.V l (Fin.castLE hn j) = ε * R.V l (Fin.castLE hn j)) := fun j ↦ by
    let t : Fin (min m n) := ⟨j.1, Nat.lt_min.2 ⟨lt_of_lt_of_le j.2 hm, lt_of_lt_of_le j.2 hn⟩⟩
    obtain ⟨ε, hε, hU_col, hV_col⟩ := hF_thin.1.exists_sign_col_eq_of_simple_pos hD_thin.1 t
      (hs_pos t j.2) hs_eq (fun a ha ↦ hs_simple t a j.2 ha)
    refine ⟨ε, hε, fun i ↦ ?_, fun l ↦ ?_⟩
    · have hu := congrFun hU_col i
      simp only [Matrix.FullSVD.toThin_U, Pi.smul_apply, smul_eq_mul] at hu
      exact hu
    · have hv := congrFun hV_col l
      simp only [Matrix.FullSVD.toThin_V, Pi.smul_apply, smul_eq_mul] at hv
      exact hv
  choose ε hε hUε hVε using hex
  have hε_ne : ∀ j : Fin k, ε j ≠ 0 := fun j ↦ by rcases hε j with h | h <;> simp [h]
  have hDU : leftCols hm D.U = leftCols hm R.U * Matrix.diagonal ε := by
    ext i j; simp [leftCols_apply, Matrix.mul_diagonal, hUε j i, mul_comm]
  have hDV : leftCols hn D.V = leftCols hn R.V * Matrix.diagonal ε := by
    ext l j; simp [leftCols_apply, Matrix.mul_diagonal, hVε j l, mul_comm]
  rw [rsvdCurDeimSelectors_def, hDU, hDV]
  exact ⟨detDeimIndices_mul_diagonal _ hε_ne, detDeimIndices_mul_diagonal _ hε_ne⟩

/-- **Proposition 1(ii) (`RSVD_CUR.tex` L351, L359)**: when `B = 1` and `G = 1`, the RSVD-CUR
selectors satisfy `sel.s = sel.pB` and `sel.p = sel.sG`, `R.Z = R.U * R.DB⁻¹`,
`R.W = R.V * R.DG⁻¹`, `A = R.U * (R.DB⁻¹ * R.DA * R.DG⁻¹) * R.Vᵀ`, and the first approximation
line `(res.CA, res.RA, res.MA, res.Ak)` of `rsvdCurOf A 1 1 sel` coincides identically with the
DEIM-CUR factors of `A`. -/
theorem prop1_ii_std_cur {m n k : ℕ} [NeZero m] [NeZero n] (hm : k ≤ m) (hn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) {R : RestrictedSVD m n m n}
    (hR : R.IsRestrictedSVD A 1 1) :
    let sel := rsvdCurDeimSelectors hm hn hm hn R
    let res := rsvdCurOf A 1 1 sel
    let sCur := detDeimIndices (leftCols hm R.U)
    let pCur := detDeimIndices (leftCols hn R.V)
    let Pcur := Matrix.deimSelectionMatrix pCur
    let Scur := Matrix.deimSelectionMatrix sCur
    let Ccur := A * Pcur
    let Rcur := Scurᵀ * A
    let Mcur := curMiddlePinv A Ccur Rcur
    sel.s = sCur ∧ sel.p = pCur ∧ sel.s = sel.pB ∧ sel.p = sel.sG ∧
      IsUnit R.DB ∧ IsUnit R.DG ∧
      R.Z = R.U * R.DB⁻¹ ∧ R.W = R.V * R.DG⁻¹ ∧
      A = R.U * (R.DB⁻¹ * R.DA * R.DG⁻¹) * R.Vᵀ ∧
      res.CA = Ccur ∧ res.RA = Rcur ∧ res.MA = Mcur ∧ res.Ak = Ccur * Mcur * Rcur := by
  have hR' := hR
  rw [RestrictedSVD.isRestrictedSVD_def] at hR'
  rcases hR' with ⟨hU, hV, hZ, hW, _, hDB, hDG, hA_eq, hB_eq, hG_eq⟩
  obtain ⟨hDB_unit, hDB_ne, hZ_eq⟩ := isUnit_square_diagonal_of_mul_orth_eq_one hZ hU hDB hB_eq
  have hDG_diag := isQuasiDiagonal_square_eq_diagonal hDG
  have hDG_symm : R.DGᵀ = R.DG := by rw [hDG_diag, Matrix.diagonal_transpose]
  have h1_G : (1 : Matrix (Fin n) (Fin n) ℝ) = R.W * R.DG * R.Vᵀ := by
    calc (1 : Matrix (Fin n) (Fin n) ℝ) = 1ᵀ := Matrix.transpose_one.symm
      _ = (R.V * R.DG * R.Wᵀ)ᵀ := by rw [← hG_eq]
      _ = R.W * R.DGᵀ * R.Vᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = R.W * R.DG * R.Vᵀ := by rw [hDG_symm]
  obtain ⟨hDG_unit, hDG_ne, hW_eq⟩ := isUnit_square_diagonal_of_mul_orth_eq_one hW hV hDG h1_G
  have hs_eq : detDeimIndices (leftCols hm R.Z) = detDeimIndices (leftCols hm R.U) := by
    rw [hZ_eq, square_quasiDiagonal_inv_eq hDB hDB_ne]
    exact detDeimIndices_leftCols_mul_diagonal hm R.U fun i ↦ inv_ne_zero (hDB_ne i)
  have hp_eq : detDeimIndices (leftCols hn R.W) = detDeimIndices (leftCols hn R.V) := by
    rw [hW_eq, square_quasiDiagonal_inv_eq hDG hDG_ne]
    exact detDeimIndices_leftCols_mul_diagonal hn R.V fun j ↦ inv_ne_zero (hDG_ne j)
  have hA_svd : A = R.U * (R.DB⁻¹ * R.DA * R.DG⁻¹) * R.Vᵀ := by
    have hW_t : R.Wᵀ = R.DG⁻¹ * R.Vᵀ := by
      rw [hW_eq, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hDG_symm]
    rw [hA_eq, hZ_eq, hW_t]; simp only [Matrix.mul_assoc]
  intro sel res sCur pCur Pcur Scur Ccur Rcur Mcur
  have hsel_s : sel.s = sCur := hs_eq
  have hsel_p : sel.p = pCur := hp_eq
  refine ⟨hsel_s, hsel_p, hsel_s, hsel_p, hDB_unit, hDG_unit, hZ_eq, hW_eq,
      hA_svd, ?_, ?_, ?_, ?_⟩ <;>
    simp only [res, rsvdCurOf_def, RsvdCurSelectors.P_def, RsvdCurSelectors.S_def,
      hsel_p, hsel_s, Mcur, Ccur, Rcur, Pcur, Scur]

/-- **Proposition 1(iii) (`RSVD_CUR.tex` L353, L361)**: when `B = 1` (`l = m`), a Restricted SVD
`R` of `(A, 1, G)` induces a GSVD `P = ⟨R.U, R.V, R.W, R.DB⁻¹ * R.DA, R.DG⟩` of `(A, G)` whose
DEIM-GCUR selectors `(s, s_G, p)` coincide with the RSVD-CUR selectors `(sel.s, sel.sG, sel.p)`
(and `sel.s = sel.pB`), yielding identical `A` and `G` CUR factors. -/
theorem prop1_iii_gcur {m n d k : ℕ} [NeZero m] [NeZero n] [NeZero d]
    (hm : k ≤ m) (hn : k ≤ n) (hd : k ≤ d)
    (A : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin d) (Fin n) ℝ)
    {R : RestrictedSVD m n m d} (hR : R.IsRestrictedSVD A 1 G) :
    let P : GsvdPair m n d := ⟨R.U, R.V, R.W, R.DB⁻¹ * R.DA, R.DG⟩
    let sel := rsvdCurDeimSelectors hm hn hm hd R
    let res := rsvdCurOf A 1 G sel
    let gs := gcurDeimSelectors hm hn hd P
    let sGcur := gs.1
    let sGGcur := gs.2.1
    let pGcur := gs.2.2
    let CA_g := A * Matrix.deimSelectionMatrix pGcur
    let RA_g := (Matrix.deimSelectionMatrix sGcur)ᵀ * A
    let MA_g := curMiddlePinv A CA_g RA_g
    let CG_g := G * Matrix.deimSelectionMatrix pGcur
    let RG_g := (Matrix.deimSelectionMatrix sGGcur)ᵀ * G
    let MG_g := curMiddlePinv G CG_g RG_g
    P.IsGsvdPair A G ∧
      sel.s = sGcur ∧ sel.sG = sGGcur ∧ sel.p = pGcur ∧ sel.s = sel.pB ∧
      res.CA = CA_g ∧ res.RA = RA_g ∧ res.MA = MA_g ∧ res.Ak = CA_g * MA_g * RA_g ∧
      res.CG = CG_g ∧ res.RG = RG_g ∧ res.MG = MG_g ∧ res.Gk = CG_g * MG_g * RG_g := by
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨hU, hV, hZ, hW, hDA, hDB, hDG, hA_eq, hB_eq, hG_eq⟩
  obtain ⟨_, hDB_ne, hZ_eq⟩ := isUnit_square_diagonal_of_mul_orth_eq_one hZ hU hDB hB_eq
  have hDBinv_qd : IsQuasiDiagonal (R.DB⁻¹ * R.DA) :=
    (isQuasiDiagonal_def _).mpr fun i j hij ↦ by
      rw [square_quasiDiagonal_inv_eq hDB hDB_ne, Matrix.diagonal_mul]
      simp [(isQuasiDiagonal_def R.DA).mp hDA i j hij]
  have hA_gsvd : A = R.U * (R.DB⁻¹ * R.DA) * R.Wᵀ := by
    rw [hA_eq, hZ_eq]; simp only [Matrix.mul_assoc]
  have hs_eq : detDeimIndices (leftCols hm R.Z) = detDeimIndices (leftCols hm R.U) := by
    rw [hZ_eq, square_quasiDiagonal_inv_eq hDB hDB_ne]
    exact detDeimIndices_leftCols_mul_diagonal hm R.U fun i ↦ inv_ne_zero (hDB_ne i)
  intro P sel res gs sGcur sGGcur pGcur CA_g RA_g MA_g CG_g RG_g MG_g
  have hP : P.IsGsvdPair A G :=
    (P.isGsvdPair_def A G).mpr ⟨hU, hV, hW, hDBinv_qd, hDG, hA_gsvd, hG_eq⟩
  have hsel_s : sel.s = sGcur := hs_eq
  have hsel_sG : sel.sG = sGGcur := rfl
  have hsel_p : sel.p = pGcur := rfl
  refine ⟨hP, hsel_s, hsel_sG, hsel_p, hsel_s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [res, rsvdCurOf_def, RsvdCurSelectors.P_def, RsvdCurSelectors.S_def,
      RsvdCurSelectors.SG_def, hsel_s, hsel_sG, hsel_p, CA_g, RA_g, MA_g, CG_g, RG_g, MG_g]

/-- **Dual Proposition 1(iii) (`RSVD_CUR.tex` L353, L811)**: when `G = 1` (`d = n`), a Restricted
SVD `R` of `(A, B, 1)` induces a GSVD `Pdual = ⟨R.V, R.U, R.Z, R.DG⁻¹ * R.DAᵀ, R.DBᵀ⟩` of the
transposed pair `(Aᵀ, Bᵀ)` whose DEIM-GCUR selectors `(s, s_B, p)` match `(sel.p, sel.pB, sel.s)`
(and `sel.p = sel.sG`), so the GCUR factors of `(Aᵀ, Bᵀ)` equal the transposes of `(A_k, B_k)`. -/
theorem prop1_iii_dual_gcur {m n l k : ℕ} [NeZero m] [NeZero n] [NeZero l]
    (hm : k ≤ m) (hn : k ≤ n) (hl : k ≤ l)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin l) ℝ)
    {R : RestrictedSVD m n l n} (hR : R.IsRestrictedSVD A B 1) :
    let Pdual : GsvdPair n m l := ⟨R.V, R.U, R.Z, R.DG⁻¹ * R.DAᵀ, R.DBᵀ⟩
    let sel := rsvdCurDeimSelectors hm hn hl hn R
    let res := rsvdCurOf A B 1 sel
    let gs := gcurDeimSelectors hn hm hl Pdual
    let sGcur := gs.1
    let sBGcur := gs.2.1
    let pGcur := gs.2.2
    let CAt_g := Aᵀ * Matrix.deimSelectionMatrix pGcur
    let RAt_g := (Matrix.deimSelectionMatrix sGcur)ᵀ * Aᵀ
    let MAt_g := curMiddlePinv Aᵀ CAt_g RAt_g
    let CBt_g := Bᵀ * Matrix.deimSelectionMatrix pGcur
    let RBt_g := (Matrix.deimSelectionMatrix sBGcur)ᵀ * Bᵀ
    let MBt_g := curMiddlePinv Bᵀ CBt_g RBt_g
    Pdual.IsGsvdPair Aᵀ Bᵀ ∧
      sel.p = sGcur ∧ sel.pB = sBGcur ∧ sel.s = pGcur ∧ sel.p = sel.sG ∧
      CAt_g = res.RAᵀ ∧ RAt_g = res.CAᵀ ∧ MAt_g = res.MAᵀ ∧ CAt_g * MAt_g * RAt_g = res.Akᵀ ∧
      CBt_g = res.RBᵀ ∧ RBt_g = res.CBᵀ ∧ MBt_g = res.MBᵀ ∧ CBt_g * MBt_g * RBt_g = res.Bkᵀ := by
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨hU, hV, hZ, hW, hDA, hDB, hDG, hA_eq, hB_eq, hG_eq⟩
  have hDG_diag := isQuasiDiagonal_square_eq_diagonal hDG
  have hDG_symm : R.DGᵀ = R.DG := by rw [hDG_diag, Matrix.diagonal_transpose]
  have h1_G : (1 : Matrix (Fin n) (Fin n) ℝ) = R.W * R.DG * R.Vᵀ := by
    calc (1 : Matrix (Fin n) (Fin n) ℝ) = 1ᵀ := Matrix.transpose_one.symm
      _ = (R.V * R.DG * R.Wᵀ)ᵀ := by rw [← hG_eq]
      _ = R.W * R.DGᵀ * R.Vᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = R.W * R.DG * R.Vᵀ := by rw [hDG_symm]
  obtain ⟨_, hDG_ne, hW_eq⟩ := isUnit_square_diagonal_of_mul_orth_eq_one hW hV hDG h1_G
  have hDGinv_qd : IsQuasiDiagonal (R.DG⁻¹ * R.DAᵀ) :=
    (isQuasiDiagonal_def _).mpr fun i j hij ↦ by
      rw [square_quasiDiagonal_inv_eq hDG hDG_ne, Matrix.diagonal_mul]
      have h0 := (isQuasiDiagonal_def _).mp (isQuasiDiagonal_transpose hDA) i j hij
      rw [Matrix.transpose_apply] at h0
      simp [h0]
  have hAt_gsvd : Aᵀ = R.V * (R.DG⁻¹ * R.DAᵀ) * R.Zᵀ := by
    calc Aᵀ = (R.Z * R.DA * R.Wᵀ)ᵀ := by rw [hA_eq]
      _ = R.W * R.DAᵀ * R.Zᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = R.V * (R.DG⁻¹ * R.DAᵀ) * R.Zᵀ := by rw [hW_eq]; simp only [Matrix.mul_assoc]
  have hBt_gsvd : Bᵀ = R.U * R.DBᵀ * R.Zᵀ := by
    calc Bᵀ = (R.Z * R.DB * R.Uᵀ)ᵀ := by rw [hB_eq]
      _ = R.U * R.DBᵀ * R.Zᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hp_eq : detDeimIndices (leftCols hn R.W) = detDeimIndices (leftCols hn R.V) := by
    rw [hW_eq, square_quasiDiagonal_inv_eq hDG hDG_ne]
    exact detDeimIndices_leftCols_mul_diagonal hn R.V fun j ↦ inv_ne_zero (hDG_ne j)
  have hpinv_tr : ∀ {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ), Xᵀ.pinv = X.pinvᵀ := fun X ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose X
  intro Pdual sel res gs sGcur sBGcur pGcur CAt_g RAt_g MAt_g CBt_g RBt_g MBt_g
  have hP : Pdual.IsGsvdPair Aᵀ Bᵀ :=
    (Pdual.isGsvdPair_def Aᵀ Bᵀ).mpr
      ⟨hV, hU, hZ, hDGinv_qd, isQuasiDiagonal_transpose hDB, hAt_gsvd, hBt_gsvd⟩
  have hsel_p : sel.p = sGcur := hp_eq
  have hsel_pB : sel.pB = sBGcur := rfl
  have hsel_s : sel.s = pGcur := rfl
  have hCAt : CAt_g = res.RAᵀ := by
    simp only [CAt_g, res, rsvdCurOf_def, RsvdCurSelectors.S_def, hsel_s, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hRAt : RAt_g = res.CAᵀ := by
    simp only [RAt_g, res, rsvdCurOf_def, RsvdCurSelectors.P_def, hsel_p, Matrix.transpose_mul]
  have hMAt : MAt_g = res.MAᵀ := by
    simp only [MAt_g, curMiddlePinv_def, hCAt, hRAt, hpinv_tr]
    simp only [res, rsvdCurOf_def, curMiddlePinv_def, Matrix.transpose_mul, Matrix.mul_assoc]
  have hCBt : CBt_g = res.RBᵀ := by
    simp only [CBt_g, res, rsvdCurOf_def, RsvdCurSelectors.S_def, hsel_s, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hRBt : RBt_g = res.CBᵀ := by
    simp only [RBt_g, res, rsvdCurOf_def, RsvdCurSelectors.PB_def, hsel_pB, Matrix.transpose_mul]
  have hMBt : MBt_g = res.MBᵀ := by
    simp only [MBt_g, curMiddlePinv_def, hCBt, hRBt, hpinv_tr]
    simp only [res, rsvdCurOf_def, curMiddlePinv_def, Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨hP, hsel_p, rfl, rfl, hsel_p, hCAt, hRAt, hMAt, ?_, hCBt, hRBt, hMBt, ?_⟩ <;>
    simp only [hCAt, hMAt, hRAt, hCBt, hMBt, hRBt, res, rsvdCurOf_def, Matrix.transpose_mul,
      Matrix.mul_assoc]

end Prop3

end Papers.arxiv_2204_02113
