module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02240.Prelims

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PowersStormer
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap

/-!
# Continuity of the Petz Recovery Map in Infidelity and Trace Distance (Section 3 & Corollary 6.1)

Formalizes the Hilbert–Schmidt, infidelity, trace-distance, and general-channel Petz continuity
theorems of Section 3 (and Corollary 6.1 of Section 6) of Li Gao and Nengkun Yu, *Sample optimal
tomography of quantum Markov chains* (`arXiv:2209.02240`):

* **Lemma 3.1** (`distance`, `main.tex` L565–616) and **Remark 3.1** (`main.tex` L618–634):
  Hilbert–Schmidt continuity of the tripartite Petz factor `ρ_{BC}^{1/2} ρ_B^{-1/2} ρ_{AB}^{1/2}`,
  together with exact Pythagorean identities for the dropped support masses when `ρ_B, σ_B` are
  singular.
* **Lemma 3.2** (`f-1`, `main.tex` L637–656): Equivalence between `√(1 - F(ρ, σ))` and
  `‖ρ^{1/2} - σ^{1/2}‖₂`.
* **Lemma 3.3** (`fidelity`, `main.tex` L658–685): Fidelity lower bound from Hilbert–Schmidt
  closeness of square-root factors.
* **Lemma 3.4** (`Bhatia`, `main.tex` L688–693): Powers–Størmer lower bound for arbitrary positive
  semidefinite operators, upper bound for density matrices, and an explicit counterexample
  `lemma_3_4_unnormalized_counterexample` to the literal unnormalized upper bound.
* **Theorem 3.6** (`petz:fidelity`, `main.tex` L712–739) and **Corollary 3.7** (`qmc:fidelity`,
  `main.tex` L741–747): Continuity of the tripartite Petz recovery map and quantum Markov chains in
  infidelity, proved for all density matrices (including singular marginals) via a 3-dimensional
  Pythagorean decomposition.
* **Theorem 3.8** (`petz:distance`, `main.tex` L754–778) and **Corollary 3.9** (`cor:L2`,
  `main.tex` L779–783): Continuity of the tripartite Petz recovery map and quantum Markov chains in
  trace distance.
* **Corollary 6.1** (`cor:L2-new`, `main.tex` L1192–1209) together with
  `cor_6_1_missing_marginal_counterexample` documenting the tacit `ρ_B = Tr_C(ρ_{BC})` assumption.

General channel Petz continuity (**Theorem 3.10**) is formalized in
`Papers.arxiv_2209_02240.GeneralPetzContinuity`, and Schatten-`p` estimates (**Lemma 3.5**,
**Theorem 3.11** and its Schatten-`p` remark) plus multipartite Petz telescoping for **Theorem 4**
are formalized in `Papers.arxiv_2209_02240.PetzContinuityLp`.
-/

public section

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder ENNReal Kronecker MatrixOrder InnerProductSpace

namespace Papers.arxiv_2209_02240

/-! ### Helper identities: Hilbert–Schmidt expansion, projections, and trace-norm difference -/

section Helpers

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Expanding `‖A - B‖₂² = ‖A‖₂² + ‖B‖₂² - 2 Re Tr(Aᴴ B)`. -/
theorem hilbertSchmidtNorm_sub_sq (A B : Matrix m n ℂ) :
    hilbertSchmidtNorm (A - B) ^ 2 =
      hilbertSchmidtNorm A ^ 2 + hilbertSchmidtNorm B ^ 2 - 2 * (Aᴴ * B).trace.re := by
  have h1 : ((A - B)ᴴ * (A - B)).trace =
      (Aᴴ * A).trace + (Bᴴ * B).trace - (Aᴴ * B).trace - (Bᴴ * A).trace := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
      trace_sub]
    ring
  have hba : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
    have hct : (Bᴴ * A)ᴴ = Aᴴ * B := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have htr : (Aᴴ * B).trace = star (Bᴴ * A).trace := by rw [← trace_conjTranspose, hct]
    rw [htr, Complex.star_def, Complex.conj_re]
  rw [hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq, h1]
  simp only [Complex.sub_re, Complex.add_re, hba]
  ring

/-- For Hermitian `A`, the support projection is idempotent: `P_{supp(A)}² = P_{supp(A)}`. -/
theorem supportProj_mul_supportProj [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    supportProj A * supportProj A = supportProj A := by
  rw [supportProj_spectral hA]
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  set d : n → ℂ := RCLike.ofReal ∘ fun i => supportFn (hA.eigenvalues i)
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hD2 : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [d, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    by_cases hpos : 0 < hA.eigenvalues i
    · rw [supportFn_of_pos hpos]; simp
    · rw [supportFn_of_nonpos (not_lt.mp hpos)]; simp
  calc U * Matrix.diagonal d * Uᴴ * (U * Matrix.diagonal d * Uᴴ)
      = U * Matrix.diagonal d * ((Uᴴ * U) * Matrix.diagonal d) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᴴ := by
        rw [hUU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal d * Uᴴ := by rw [hD2]

/-- Right orthogonal projection Pythagorean identity: for an orthogonal projection `P`
(`Pᴴ = P` and `P * P = P`), `‖M * P‖₂² + ‖M * (1 - P)‖₂² = ‖M‖₂²`. -/
theorem hilbertSchmidtNorm_sq_mul_proj_add [DecidableEq n] (M : Matrix m n ℂ) {P : Matrix n n ℂ}
    (hPh : Pᴴ = P) (hPid : P * P = P) :
    hilbertSchmidtNorm (M * P) ^ 2 + hilbertSchmidtNorm (M * (1 - P)) ^ 2 =
      hilbertSchmidtNorm M ^ 2 := by
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  have hQid : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPid]
    abel
  have hproj : ∀ Q : Matrix n n ℂ, Qᴴ = Q → Q * Q = Q →
      ((M * Q)ᴴ * (M * Q)).trace = (Q * (Mᴴ * M)).trace := by
    intro Q hQ1 hQ2
    calc ((M * Q)ᴴ * (M * Q)).trace
        = ((Q * (Mᴴ * M)) * Q).trace := by
          rw [conjTranspose_mul, hQ1]; simp only [Matrix.mul_assoc]
      _ = (Q * (Q * (Mᴴ * M))).trace := trace_mul_comm _ Q
      _ = ((Q * Q) * (Mᴴ * M)).trace := by rw [Matrix.mul_assoc]
      _ = (Q * (Mᴴ * M)).trace := by rw [hQ2]
  rw [hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq,
    hproj P hPh hPid, hproj (1 - P) hQh hQid, ← Complex.add_re, ← trace_add, ← Matrix.add_mul,
    add_sub_cancel, Matrix.one_mul]

/-- Left orthogonal projection Pythagorean identity: for an orthogonal projection `P`
(`Pᴴ = P` and `P * P = P`), `‖P * M‖₂² + ‖(1 - P) * M‖₂² = ‖M‖₂²`. -/
theorem hilbertSchmidtNorm_sq_proj_mul_add [DecidableEq m] (M : Matrix m n ℂ) {P : Matrix m m ℂ}
    (hPh : Pᴴ = P) (hPid : P * P = P) :
    hilbertSchmidtNorm (P * M) ^ 2 + hilbertSchmidtNorm ((1 - P) * M) ^ 2 =
      hilbertSchmidtNorm M ^ 2 := by
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  have h1 : hilbertSchmidtNorm (P * M) = hilbertSchmidtNorm (Mᴴ * P) := by
    rw [← hilbertSchmidtNorm_conjTranspose, conjTranspose_mul, hPh]
  have h2 : hilbertSchmidtNorm ((1 - P) * M) = hilbertSchmidtNorm (Mᴴ * (1 - P)) := by
    rw [← hilbertSchmidtNorm_conjTranspose, conjTranspose_mul, hQh]
  rw [h1, h2, ← hilbertSchmidtNorm_conjTranspose M]
  exact hilbertSchmidtNorm_sq_mul_proj_add Mᴴ hPh hPid

/-- General purification overlap inequality: for arbitrary matrices `A, B : Matrix m n ℂ`,
`Re Tr(Aᴴ B) ≤ F(A Aᴴ, B Bᴴ)`. -/
theorem re_trace_conjTranspose_mul_le_rootFidelity_mul_conjTranspose [DecidableEq m]
    (A B : Matrix m n ℂ) :
    (Aᴴ * B).trace.re ≤ rootFidelity (A * Aᴴ) (B * Bᴴ) := by
  classical
  let ψ : EuclideanSpace ℂ (m × n) := WithLp.toLp 2 fun p => A p.1 p.2
  let φ : EuclideanSpace ℂ (m × n) := WithLp.toLp 2 fun p => B p.1 p.2
  have h1 : (1 : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by simp
  have hle := inner_localUnitary_re_le_rootFidelity ψ φ 1 h1
  have hact : WithLp.toLp 2 (((1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ ψ.ofLp) = ψ := by
    rw [one_kronecker_one, Matrix.one_mulVec]
  rw [hact, inner_eq_trace_coefficients, partialTraceRight_pureState_eq_coefficients,
    partialTraceRight_pureState_eq_coefficients] at hle
  exact hle

/-- Symmetric form: for arbitrary matrices `X, Y : Matrix m n ℂ`,
`Re Tr(Xᴴ Y) ≤ F(Xᴴ X, Yᴴ Y)`. -/
theorem re_trace_conjTranspose_mul_le_rootFidelity_conjTranspose_mul [DecidableEq n]
    (X Y : Matrix m n ℂ) :
    (Xᴴ * Y).trace.re ≤ rootFidelity (Xᴴ * X) (Yᴴ * Y) := by
  have h := re_trace_conjTranspose_mul_le_rootFidelity_mul_conjTranspose Xᴴ Yᴴ
  rw [conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h
  have htr : (X * Yᴴ).trace.re = (Xᴴ * Y).trace.re := by
    have hct : (X * Yᴴ)ᴴ = Y * Xᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have h1 : (X * Yᴴ).trace.re = (Y * Xᴴ).trace.re := by
      rw [← hct, trace_conjTranspose, Complex.star_def, Complex.conj_re]
    rw [h1, trace_mul_comm]
  rwa [htr] at h

/-- Bilinear trace-norm difference bound: for any rectangular complex matrices `X, Y`,
`‖X Xᴴ - Y Yᴴ‖₁ ≤ (‖X‖₂ + ‖Y‖₂) ‖X - Y‖₂`. -/
theorem traceNorm_mul_conjTranspose_sub_le [DecidableEq m] (X Y : Matrix m n ℂ) :
    (X * Xᴴ - Y * Yᴴ).traceNorm ≤
      (hilbertSchmidtNorm X + hilbertSchmidtNorm Y) * hilbertSchmidtNorm (X - Y) := by
  obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace (X * Xᴴ - Y * Yᴴ)
  rw [← hmax]
  have hsplit : X * Xᴴ - Y * Yᴴ = (X - Y) * Xᴴ + Y * (X - Y)ᴴ := by
    rw [Matrix.sub_mul, conjTranspose_sub, Matrix.mul_sub]
    abel
  rw [hsplit, Matrix.mul_add, trace_add, Complex.add_re]
  have hUiso : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hUhiso : Uᴴᴴ * Uᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have h1 : (Uᴴ * ((X - Y) * Xᴴ)).trace.re ≤
      hilbertSchmidtNorm X * hilbertSchmidtNorm (X - Y) := by
    have htr : (Uᴴ * ((X - Y) * Xᴴ)).trace = ((U * X)ᴴ * (X - Y)).trace := by
      calc (Uᴴ * ((X - Y) * Xᴴ)).trace
          = ((Uᴴ * (X - Y)) * Xᴴ).trace := by rw [Matrix.mul_assoc]
        _ = (Xᴴ * (Uᴴ * (X - Y))).trace := trace_mul_comm _ Xᴴ
        _ = ((Xᴴ * Uᴴ) * (X - Y)).trace := by rw [Matrix.mul_assoc]
        _ = ((U * X)ᴴ * (X - Y)).trace := by rw [conjTranspose_mul]
    rw [htr]
    calc ((U * X)ᴴ * (X - Y)).trace.re
        ≤ hilbertSchmidtNorm (U * X) * hilbertSchmidtNorm (X - Y) :=
          re_trace_conjTranspose_mul_le_hilbertSchmidtNorm _ _
      _ = hilbertSchmidtNorm X * hilbertSchmidtNorm (X - Y) := by
          rw [hilbertSchmidtNorm_isometry_mul hUiso]
  have h2 : (Uᴴ * (Y * (X - Y)ᴴ)).trace.re ≤
      hilbertSchmidtNorm Y * hilbertSchmidtNorm (X - Y) := by
    have htr : (Uᴴ * (Y * (X - Y)ᴴ)).trace = ((X - Y)ᴴ * (Uᴴ * Y)).trace := by
      rw [← Matrix.mul_assoc, trace_mul_comm]
    rw [htr]
    calc ((X - Y)ᴴ * (Uᴴ * Y)).trace.re
        ≤ hilbertSchmidtNorm (X - Y) * hilbertSchmidtNorm (Uᴴ * Y) :=
          re_trace_conjTranspose_mul_le_hilbertSchmidtNorm _ _
      _ = hilbertSchmidtNorm Y * hilbertSchmidtNorm (X - Y) := by
          rw [hilbertSchmidtNorm_isometry_mul hUhiso, mul_comm]
  linarith

/-- Symmetric `Xᴴ X - Yᴴ Y` trace-norm difference bound:
`‖Xᴴ X - Yᴴ Y‖₁ ≤ (‖X‖₂ + ‖Y‖₂) ‖X - Y‖₂`. -/
theorem traceNorm_conjTranspose_mul_sub_le [DecidableEq n] (X Y : Matrix m n ℂ) :
    (Xᴴ * X - Yᴴ * Y).traceNorm ≤
      (hilbertSchmidtNorm X + hilbertSchmidtNorm Y) * hilbertSchmidtNorm (X - Y) := by
  have h := traceNorm_mul_conjTranspose_sub_le Xᴴ Yᴴ
  rw [conjTranspose_conjTranspose, conjTranspose_conjTranspose, ← conjTranspose_sub,
    hilbertSchmidtNorm_conjTranspose, hilbertSchmidtNorm_conjTranspose,
    hilbertSchmidtNorm_conjTranspose] at h
  exact h

/-- Elementary 3-term Cauchy–Schwarz inequality in `ℝ³` used in the singular-marginal proof of
Theorem 3.6 (`petz:fidelity`):
`(t₁ + t₂ + t₃)² + (a₁ + a₂)² + (b₂ + b₃)² ≤ (r₁ + r₂ + r₃)²`
whenever `t₁² + a₁² = r₁²`, `t₂² + a₂² + b₂² = r₂²`, and `t₃² + b₃² = r₃²`. -/
private theorem sq_sum3_pythagorean_le {t₁ t₂ t₃ a₁ a₂ b₂ b₃ r₁ r₂ r₃ : ℝ}
    (ht₃ : 0 ≤ t₃) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃)
    (h1 : t₁ ^ 2 + a₁ ^ 2 = r₁ ^ 2)
    (h2 : t₂ ^ 2 + a₂ ^ 2 + b₂ ^ 2 = r₂ ^ 2)
    (h3 : t₃ ^ 2 + b₃ ^ 2 = r₃ ^ 2) :
    (t₁ + t₂ + t₃) ^ 2 + (a₁ + a₂) ^ 2 + (b₂ + b₃) ^ 2 ≤ (r₁ + r₂ + r₃) ^ 2 := by
  have h12 : t₁ * t₂ + a₁ * a₂ ≤ r₁ * r₂ := by
    have hsq : (t₁ * t₂ + a₁ * a₂) ^ 2 ≤ (r₁ * r₂) ^ 2 := by
      have hdiff : (r₁ * r₂) ^ 2 - (t₁ * t₂ + a₁ * a₂) ^ 2 =
          (t₁ * a₂ - a₁ * t₂) ^ 2 + (t₁ ^ 2 + a₁ ^ 2) * b₂ ^ 2 := by
        calc (r₁ * r₂) ^ 2 - (t₁ * t₂ + a₁ * a₂) ^ 2
            = r₁ ^ 2 * r₂ ^ 2 - (t₁ * t₂ + a₁ * a₂) ^ 2 := by ring
          _ = (t₁ ^ 2 + a₁ ^ 2) * (t₂ ^ 2 + a₂ ^ 2 + b₂ ^ 2) - (t₁ * t₂ + a₁ * a₂) ^ 2 := by
              rw [h1, h2]
          _ = (t₁ * a₂ - a₁ * t₂) ^ 2 + (t₁ ^ 2 + a₁ ^ 2) * b₂ ^ 2 := by ring
      nlinarith [sq_nonneg (t₁ * a₂ - a₁ * t₂), sq_nonneg t₁, sq_nonneg a₁, sq_nonneg b₂]
    nlinarith [mul_nonneg hr₁ hr₂]
  have h23 : t₂ * t₃ + b₂ * b₃ ≤ r₂ * r₃ := by
    have hsq : (t₂ * t₃ + b₂ * b₃) ^ 2 ≤ (r₂ * r₃) ^ 2 := by
      have hdiff : (r₂ * r₃) ^ 2 - (t₂ * t₃ + b₂ * b₃) ^ 2 =
          (t₂ * b₃ - b₂ * t₃) ^ 2 + a₂ ^ 2 * (t₃ ^ 2 + b₃ ^ 2) := by
        calc (r₂ * r₃) ^ 2 - (t₂ * t₃ + b₂ * b₃) ^ 2
            = r₂ ^ 2 * r₃ ^ 2 - (t₂ * t₃ + b₂ * b₃) ^ 2 := by ring
          _ = (t₂ ^ 2 + a₂ ^ 2 + b₂ ^ 2) * (t₃ ^ 2 + b₃ ^ 2) - (t₂ * t₃ + b₂ * b₃) ^ 2 := by
              rw [h2, h3]
          _ = (t₂ * b₃ - b₂ * t₃) ^ 2 + a₂ ^ 2 * (t₃ ^ 2 + b₃ ^ 2) := by ring
      nlinarith [sq_nonneg (t₂ * b₃ - b₂ * t₃), sq_nonneg a₂, sq_nonneg t₃, sq_nonneg b₃]
    nlinarith [mul_nonneg hr₂ hr₃]
  have h13 : t₁ * t₃ ≤ r₁ * r₃ := by
    have ht1r : t₁ ≤ r₁ := by nlinarith [sq_nonneg a₁]
    have ht3r : t₃ ≤ r₃ := by nlinarith [sq_nonneg b₃]
    exact mul_le_mul ht1r ht3r ht₃ hr₁
  nlinarith

/-- Trace pairing of `1_A ⊗ Z` with a bipartite matrix `X`:
`Tr((1_A ⊗ Z) * X) = Tr(Z * Tr_A(X))`. -/
private theorem trace_one_kronecker_mul {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Z : Matrix B B ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    (((1 : Matrix A A ℂ) ⊗ₖ Z) * X).trace = (Z * partialTraceLeft X).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, partialTraceLeft_apply]
  calc ∑ a : A, ∑ b : B, ∑ a' : A, ∑ b' : B,
          (if a = a' then 1 else 0) * Z b b' * X (a', b') (a, b)
      = ∑ a : A, ∑ b : B, ∑ b' : B, Z b b' * X (a, b') (a, b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ => by simp [Ne.symm ha']
        · simp
    _ = ∑ b : B, ∑ b' : B, Z b b' * ∑ a : A, X (a, b') (a, b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.mul_sum]

end Helpers

/-! ### Lemma 3.1 and Remark 3.1: Hilbert–Schmidt continuity of the tripartite Petz factor -/

section Lemma31

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Exact Pythagorean identity for Term 1 of Lemma 3.1 (`main.tex` L590–596):
`‖(ρ_{BC}^{1/2} - σ_{BC}^{1/2}) ρ_B^{-1/2} ρ_{AB}^{1/2}‖₂² +
  ‖(ρ_{BC}^{1/2} - σ_{BC}^{1/2}) ((1 - P_{ρ_B}) ⊗ I_C)‖₂² = ‖ρ_{BC}^{1/2} - σ_{BC}^{1/2}‖₂²`. -/
theorem petz_factor_term1_pythagorean
    {ρAB : Matrix (A × B) (A × B) ℂ} {ρBC σBC : Matrix (B × C) (B × C) ℂ}
    {ρB : Matrix B B ℂ}
    (hρAB : ρAB.PosSemidef) (hρB_eq : ρB = partialTraceLeft ρAB) :
    hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt ρBC - CFC.sqrt σBC) *
        liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftAB (C := C) (CFC.sqrt ρAB)) ^ 2 +
      hilbertSchmidtNorm ((CFC.sqrt ρBC - CFC.sqrt σBC) *
        ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ))) ^ 2 =
      hilbertSchmidtNorm (CFC.sqrt ρBC - CFC.sqrt σBC) ^ 2 := by
  have hρB : ρB.PosSemidef := hρB_eq ▸ posSemidef_partialTraceLeft hρAB
  have hABs : (CFC.sqrt ρAB)ᴴ = CFC.sqrt ρAB :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρAB)).isHermitian.eq
  have hBCs : (CFC.sqrt ρBC)ᴴ = CFC.sqrt ρBC :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρBC)).isHermitian.eq
  have hσBCs : (CFC.sqrt σBC)ᴴ = CFC.sqrt σBC :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σBC)).isHermitian.eq
  have hBi : (matrixInvSqrt ρB)ᴴ = matrixInvSqrt ρB := (isHermitian_matrixInvSqrt ρB).eq
  let D : Matrix (B × C) (B × C) ℂ := CFC.sqrt ρBC - CFC.sqrt σBC
  have hDh : Dᴴ = D := by rw [conjTranspose_sub, hBCs, hσBCs]
  let P : Matrix (B × C) (B × C) ℂ := supportProj ρB ⊗ₖ (1 : Matrix C C ℂ)
  have hPh : Pᴴ = P := by
    rw [conjTranspose_kronecker, conjTranspose_one, (posSemidef_supportProj ρB).isHermitian.eq]
  have hPid : P * P = P := by
    rw [← mul_kronecker_mul, supportProj_mul_supportProj hρB.isHermitian, Matrix.mul_one]
  have h1P : (1 : Matrix (B × C) (B × C) ℂ) - P = (1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ) := by
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    by_cases hb : b₁ = b₂ <;> by_cases hc : c₁ = c₂ <;>
      simp [P, kroneckerMap_apply, hb, hc]
  have hterm :
      hilbertSchmidtNorm (liftBC (A := A) D * liftB (A := A) (C := C) (matrixInvSqrt ρB) *
          liftAB (C := C) (CFC.sqrt ρAB)) ^ 2 =
        hilbertSchmidtNorm (D * P) ^ 2 := by
    rw [hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq]
    congr 1
    let LBC := liftBC (A := A) D
    let LB := liftB (A := A) (C := C) (matrixInvSqrt ρB)
    let LAB := liftAB (C := C) (CFC.sqrt ρAB)
    calc ((LBC * LB * LAB)ᴴ * (LBC * LB * LAB)).trace
        = (liftBC (A := A) (D * D) * (LB * liftAB (C := C) ρAB * LB)).trace := by
          have hLBC : LBCᴴ = LBC := by simp [LBC, hDh]
          have hLB : LBᴴ = LB := by simp [LB, hBi]
          have hLAB : LABᴴ = LAB := by simp [LAB, hABs]
          rw [conjTranspose_mul, conjTranspose_mul, hLAB, hLB, hLBC]
          calc (LAB * (LB * LBC) * (LBC * LB * LAB)).trace
              = ((LAB * LB * LBC * LBC * LB) * LAB).trace := by simp only [Matrix.mul_assoc]
            _ = (LAB * (LAB * LB * LBC * LBC * LB)).trace := trace_mul_comm _ LAB
            _ = ((LAB * LAB) * (LB * (LBC * LBC) * LB)).trace := by simp only [Matrix.mul_assoc]
            _ = (liftAB (C := C) ρAB * (LB * liftBC (A := A) (D * D) * LB)).trace := by
                rw [show LAB * LAB = liftAB (C := C) ρAB by
                    rw [← liftAB_mul, CFC.sqrt_mul_sqrt_self ρAB hρAB.nonneg],
                  show LBC * LBC = liftBC (A := A) (D * D) by rw [← liftBC_mul]]
            _ = ((liftAB (C := C) ρAB * LB) * (liftBC (A := A) (D * D) * LB)).trace := by
                simp only [Matrix.mul_assoc]
            _ = ((liftBC (A := A) (D * D) * LB) * (liftAB (C := C) ρAB * LB)).trace :=
                trace_mul_comm _ _
            _ = (liftBC (A := A) (D * D) * (LB * liftAB (C := C) ρAB * LB)).trace := by
                simp only [Matrix.mul_assoc]
      _ = (liftBC (A := A) (D * D) * liftAB (C := C) (((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB) *
            ρAB * ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB))).trace := by
          simp only [LB]
          rw [liftB_eq_liftAB (C := C), ← liftAB_mul, ← liftAB_mul]
      _ = (partialTraceRight (D * D) *
            partialTraceLeft (((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB) * ρAB *
              ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB))).trace := trace_liftBC_mul_liftAB _ _
      _ = (partialTraceRight (D * D) * (matrixInvSqrt ρB * ρB * matrixInvSqrt ρB)).trace := by
          have hpt : partialTraceLeft (((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB) * ρAB *
              ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB)) =
              matrixInvSqrt ρB * ρB * matrixInvSqrt ρB := by
            let Z : Matrix B B ℂ := matrixInvSqrt ρB
            change partialTraceLeft (((1 : Matrix A A ℂ) ⊗ₖ Z) * ρAB *
              ((1 : Matrix A A ℂ) ⊗ₖ Z)) = Z * ρB * Z
            rw [hρB_eq]
            ext b₁ b₂
            simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
              kroneckerMap_apply, Matrix.one_apply]
            calc ∑ a : A, ∑ a₁ : A, ∑ b' : B,
                    (∑ a₂ : A, ∑ b'' : B,
                      (if a = a₂ then 1 else 0) * Z b₁ b'' * ρAB (a₂, b'') (a₁, b')) *
                    ((if a₁ = a then 1 else 0) * Z b' b₂)
                = ∑ a : A, ∑ b' : B,
                    (∑ b'' : B, Z b₁ b'' * ρAB (a, b'') (a, b')) * Z b' b₂ := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_eq_single a]
                  · simp only [ite_true, one_mul]
                    refine Finset.sum_congr rfl fun b' _ => ?_
                    congr 1
                    rw [Finset.sum_eq_single a]
                    · simp
                    · intro a₂ _ ha₂
                      exact Finset.sum_eq_zero fun b'' _ => by simp [Ne.symm ha₂]
                    · simp
                  · intro a₁ _ ha₁
                    exact Finset.sum_eq_zero fun b' _ => by simp [ha₁]
                  · simp
              _ = ∑ b' : B, (∑ b'' : B, Z b₁ b'' *
                    ∑ a : A, ρAB (a, b'') (a, b')) * Z b' b₂ := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun b' _ => ?_
                  rw [← Finset.sum_mul]
                  congr 1
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun b'' _ => ?_
                  rw [Finset.mul_sum]
          rw [hpt]
      _ = (partialTraceRight (D * D) * supportProj ρB).trace := by
          rw [matrixInvSqrt_mul_self_mul_matrixInvSqrt hρB]
      _ = (P * (D * D)).trace := by
          rw [trace_mul_comm, trace_kronecker_one_mul]
      _ = ((D * P)ᴴ * (D * P)).trace := by
          calc (P * (D * D)).trace
              = ((P * P) * (D * D)).trace := by rw [hPid]
            _ = (P * (P * (D * D))).trace := by rw [Matrix.mul_assoc]
            _ = ((P * (D * D)) * P).trace := trace_mul_comm P _
            _ = ((D * P)ᴴ * (D * P)).trace := by
                rw [conjTranspose_mul, hPh, hDh]; simp only [Matrix.mul_assoc]
  rw [hterm, ← h1P]
  exact hilbertSchmidtNorm_sq_mul_proj_add D hPh hPid

/-- Exact Pythagorean identity for Term 3 of Lemma 3.1 (`main.tex` L598–604):
`‖σ_{BC}^{1/2} σ_B^{-1/2} (ρ_{AB}^{1/2} - σ_{AB}^{1/2})‖₂² +
  ‖(I_A ⊗ (1 - P_{σ_B})) (ρ_{AB}^{1/2} - σ_{AB}^{1/2})‖₂² = ‖ρ_{AB}^{1/2} - σ_{AB}^{1/2}‖₂²`. -/
theorem petz_factor_term3_pythagorean
    {ρAB σAB : Matrix (A × B) (A × B) ℂ} {σBC : Matrix (B × C) (B × C) ℂ}
    {σB : Matrix B B ℂ}
    (hσBC : σBC.PosSemidef) (hσB_eq : σB = partialTraceRight σBC) :
    hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt σBC) *
        liftB (A := A) (C := C) (matrixInvSqrt σB) *
        liftAB (C := C) (CFC.sqrt ρAB - CFC.sqrt σAB)) ^ 2 +
      hilbertSchmidtNorm (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) *
        (CFC.sqrt ρAB - CFC.sqrt σAB)) ^ 2 =
      hilbertSchmidtNorm (CFC.sqrt ρAB - CFC.sqrt σAB) ^ 2 := by
  have hσB : σB.PosSemidef := hσB_eq ▸ posSemidef_partialTraceRight hσBC
  have hABs : (CFC.sqrt ρAB)ᴴ = CFC.sqrt ρAB :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρAB)).isHermitian.eq
  have hσABs : (CFC.sqrt σAB)ᴴ = CFC.sqrt σAB :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σAB)).isHermitian.eq
  have hσBCs : (CFC.sqrt σBC)ᴴ = CFC.sqrt σBC :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σBC)).isHermitian.eq
  have hBi : (matrixInvSqrt σB)ᴴ = matrixInvSqrt σB := (isHermitian_matrixInvSqrt σB).eq
  let D : Matrix (A × B) (A × B) ℂ := CFC.sqrt ρAB - CFC.sqrt σAB
  have hDh : Dᴴ = D := by rw [conjTranspose_sub, hABs, hσABs]
  let P : Matrix (A × B) (A × B) ℂ := (1 : Matrix A A ℂ) ⊗ₖ supportProj σB
  have hPh : Pᴴ = P := by
    rw [conjTranspose_kronecker, conjTranspose_one, (posSemidef_supportProj σB).isHermitian.eq]
  have hPid : P * P = P := by
    rw [← mul_kronecker_mul, Matrix.mul_one, supportProj_mul_supportProj hσB.isHermitian]
  have h1P : (1 : Matrix (A × B) (A × B) ℂ) - P =
      (1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
      simp [P, kroneckerMap_apply, ha, hb]
  have hterm :
      hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt σBC) *
          liftB (A := A) (C := C) (matrixInvSqrt σB) * liftAB (C := C) D) ^ 2 =
        hilbertSchmidtNorm (P * D) ^ 2 := by
    rw [hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq]
    congr 1
    let LBC := liftBC (A := A) (CFC.sqrt σBC)
    let LB := liftB (A := A) (C := C) (matrixInvSqrt σB)
    let LAB := liftAB (C := C) D
    calc ((LBC * LB * LAB)ᴴ * (LBC * LB * LAB)).trace
        = ((LB * liftBC (A := A) σBC * LB) * liftAB (C := C) (D * D)).trace := by
          have hLBC : LBCᴴ = LBC := by simp [LBC, hσBCs]
          have hLB : LBᴴ = LB := by simp [LB, hBi]
          have hLAB : LABᴴ = LAB := by simp [LAB, hDh]
          rw [conjTranspose_mul, conjTranspose_mul, hLAB, hLB, hLBC]
          calc (LAB * (LB * LBC) * (LBC * LB * LAB)).trace
              = (LAB * (LB * (LBC * LBC) * LB * LAB)).trace := by simp only [Matrix.mul_assoc]
            _ = (LAB * (LB * liftBC (A := A) σBC * LB * LAB)).trace := by
                rw [show LBC * LBC = liftBC (A := A) σBC by
                  rw [← liftBC_mul, CFC.sqrt_mul_sqrt_self σBC hσBC.nonneg]]
            _ = ((LB * liftBC (A := A) σBC * LB * LAB) * LAB).trace := trace_mul_comm LAB _
            _ = ((LB * liftBC (A := A) σBC * LB) * (LAB * LAB)).trace := by
                simp only [Matrix.mul_assoc]
            _ = ((LB * liftBC (A := A) σBC * LB) * liftAB (C := C) (D * D)).trace := by
                rw [show LAB * LAB = liftAB (C := C) (D * D) by rw [← liftAB_mul]]
      _ = (liftBC (A := A) ((matrixInvSqrt σB ⊗ₖ (1 : Matrix C C ℂ)) * σBC *
            (matrixInvSqrt σB ⊗ₖ (1 : Matrix C C ℂ))) * liftAB (C := C) (D * D)).trace := by
          simp only [LB]
          rw [liftB_eq_liftBC (A := A), ← liftBC_mul, ← liftBC_mul]
      _ = (partialTraceRight ((matrixInvSqrt σB ⊗ₖ (1 : Matrix C C ℂ)) * σBC *
            (matrixInvSqrt σB ⊗ₖ (1 : Matrix C C ℂ))) * partialTraceLeft (D * D)).trace :=
          trace_liftBC_mul_liftAB _ _
      _ = ((matrixInvSqrt σB * σB * matrixInvSqrt σB) * partialTraceLeft (D * D)).trace := by
          rw [partialTraceRight_mul_kronecker_one, partialTraceRight_kronecker_one_mul, ← hσB_eq]
      _ = (supportProj σB * partialTraceLeft (D * D)).trace := by
          rw [matrixInvSqrt_mul_self_mul_matrixInvSqrt hσB]
      _ = (P * (D * D)).trace := by
          rw [trace_one_kronecker_mul]
      _ = ((P * D)ᴴ * (P * D)).trace := by
          calc (P * (D * D)).trace
              = ((P * P) * (D * D)).trace := by rw [hPid]
            _ = ((P * P * D) * D).trace := by simp only [Matrix.mul_assoc]
            _ = (D * (P * P * D)).trace := trace_mul_comm _ D
            _ = ((P * D)ᴴ * (P * D)).trace := by
                rw [conjTranspose_mul, hPh, hDh]; simp only [Matrix.mul_assoc]
  rw [hterm, ← h1P]
  exact hilbertSchmidtNorm_sq_proj_mul_add D hPh hPid

/-- Exact Pythagorean identity for Term 2 of Lemma 3.1 (`main.tex` L606–614):
`‖σ_{BC}^{1/2} (ρ_B^{-1/2} - σ_B^{-1/2}) ρ_{AB}^{1/2}‖₂² +
  ‖σ_{BC}^{1/2} ((1 - P_{ρ_B}) ⊗ I_C)‖₂² + ‖(I_A ⊗ (1 - P_{σ_B})) ρ_{AB}^{1/2}‖₂² =
  ‖ρ_B^{1/2} - σ_B^{1/2}‖₂²`. -/
theorem petz_factor_term2_pythagorean
    {ρAB : Matrix (A × B) (A × B) ℂ} {σBC : Matrix (B × C) (B × C) ℂ}
    {ρB σB : Matrix B B ℂ}
    (hρAB : IsDensityMatrix ρAB) (hσBC : IsDensityMatrix σBC)
    (hρB_eq : ρB = partialTraceLeft ρAB) (hσB_eq : σB = partialTraceRight σBC) :
    hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt σBC) *
        liftB (A := A) (C := C) (matrixInvSqrt ρB - matrixInvSqrt σB) *
        liftAB (C := C) (CFC.sqrt ρAB)) ^ 2 +
      hilbertSchmidtNorm (CFC.sqrt σBC * ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ))) ^ 2 +
      hilbertSchmidtNorm (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * CFC.sqrt ρAB) ^ 2 =
      hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB) ^ 2 := by
  have hρB : IsDensityMatrix ρB := hρB_eq ▸ hρAB.partialTraceLeft
  have hσB : IsDensityMatrix σB := hσB_eq ▸ hσBC.partialTraceRight
  have hABs : (CFC.sqrt ρAB)ᴴ = CFC.sqrt ρAB :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρAB)).isHermitian.eq
  have hσBCs : (CFC.sqrt σBC)ᴴ = CFC.sqrt σBC :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σBC)).isHermitian.eq
  have hρBi : (matrixInvSqrt ρB)ᴴ = matrixInvSqrt ρB := (isHermitian_matrixInvSqrt ρB).eq
  have hσBi : (matrixInvSqrt σB)ᴴ = matrixInvSqrt σB := (isHermitian_matrixInvSqrt σB).eq
  let K : Matrix B B ℂ := matrixInvSqrt ρB - matrixInvSqrt σB
  have hKh : Kᴴ = K := by rw [conjTranspose_sub, hρBi, hσBi]
  have hmain :
      ((liftBC (A := A) (CFC.sqrt σBC) * liftB (A := A) (C := C) K *
          liftAB (C := C) (CFC.sqrt ρAB))ᴴ *
        (liftBC (A := A) (CFC.sqrt σBC) * liftB (A := A) (C := C) K *
          liftAB (C := C) (CFC.sqrt ρAB))).trace =
      (σB * K * ρB * K).trace := by
    let LBC := liftBC (A := A) (CFC.sqrt σBC)
    let LB := liftB (A := A) (C := C) K
    let LAB := liftAB (C := C) (CFC.sqrt ρAB)
    calc ((LBC * LB * LAB)ᴴ * (LBC * LB * LAB)).trace
        = ((liftBC (A := A) σBC * LB) * (liftAB (C := C) ρAB * LB)).trace := by
          have hLBC : LBCᴴ = LBC := by simp [LBC, hσBCs]
          have hLB : LBᴴ = LB := by simp [LB, hKh]
          have hLAB : LABᴴ = LAB := by simp [LAB, hABs]
          rw [conjTranspose_mul, conjTranspose_mul, hLAB, hLB, hLBC]
          calc (LAB * (LB * LBC) * (LBC * LB * LAB)).trace
              = ((LAB * LB * LBC * LBC * LB) * LAB).trace := by simp only [Matrix.mul_assoc]
            _ = (LAB * (LAB * LB * LBC * LBC * LB)).trace := trace_mul_comm _ LAB
            _ = ((LAB * LAB) * (LB * (LBC * LBC) * LB)).trace := by simp only [Matrix.mul_assoc]
            _ = (liftAB (C := C) ρAB * (LB * liftBC (A := A) σBC * LB)).trace := by
                rw [show LAB * LAB = liftAB (C := C) ρAB by
                    rw [← liftAB_mul, CFC.sqrt_mul_sqrt_self ρAB hρAB.posSemidef.nonneg],
                  show LBC * LBC = liftBC (A := A) σBC by
                    rw [← liftBC_mul, CFC.sqrt_mul_sqrt_self σBC hσBC.posSemidef.nonneg]]
            _ = ((liftAB (C := C) ρAB * LB) * (liftBC (A := A) σBC * LB)).trace := by
                simp only [Matrix.mul_assoc]
            _ = ((liftBC (A := A) σBC * LB) * (liftAB (C := C) ρAB * LB)).trace :=
                trace_mul_comm _ _
      _ = (liftBC (A := A) (σBC * (K ⊗ₖ (1 : Matrix C C ℂ))) *
            liftAB (C := C) (ρAB * ((1 : Matrix A A ℂ) ⊗ₖ K))).trace := by
          simp only [LB]
          conv_lhs =>
            rw [liftB_eq_liftBC (A := A) (C := C) K]
          rw [← liftBC_mul]
          have hlift2 : liftAB (C := C) ρAB * liftBC (A := A) (K ⊗ₖ (1 : Matrix C C ℂ)) =
              liftAB (ρAB * ((1 : Matrix A A ℂ) ⊗ₖ K)) := by
            rw [← liftB_eq_liftBC, liftB_eq_liftAB, ← liftAB_mul]
          rw [hlift2]
      _ = (partialTraceRight (σBC * (K ⊗ₖ (1 : Matrix C C ℂ))) *
            partialTraceLeft (ρAB * ((1 : Matrix A A ℂ) ⊗ₖ K))).trace :=
          trace_liftBC_mul_liftAB _ _
      _ = (σB * K * (ρB * K)).trace := by
          rw [partialTraceRight_mul_kronecker_one, ← hσB_eq]
          have hpt : partialTraceLeft (ρAB * ((1 : Matrix A A ℂ) ⊗ₖ K)) = ρB * K := by
            rw [hρB_eq]
            ext b₁ b₂
            simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
              kroneckerMap_apply, Matrix.one_apply]
            calc ∑ a : A, ∑ a₁ : A, ∑ b' : B,
                    ρAB (a, b₁) (a₁, b') * ((if a₁ = a then 1 else 0) * K b' b₂)
                = ∑ a : A, ∑ b' : B, ρAB (a, b₁) (a, b') * K b' b₂ := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_eq_single a]
                  · simp
                  · intro a₁ _ ha₁; exact Finset.sum_eq_zero fun b' _ => by simp [ha₁]
                  · simp
              _ = ∑ b' : B, (∑ a : A, ρAB (a, b₁) (a, b')) * K b' b₂ := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun b' _ => (Finset.sum_mul ..).symm
          rw [hpt]
      _ = (σB * K * ρB * K).trace := by simp only [Matrix.mul_assoc]
  have hexp : (σB * K * ρB * K).trace =
      (σB * supportProj ρB).trace + (supportProj σB * ρB).trace -
        (CFC.sqrt σB * CFC.sqrt ρB).trace - (CFC.sqrt ρB * CFC.sqrt σB).trace := by
    have h1 : (σB * matrixInvSqrt ρB * ρB * matrixInvSqrt ρB).trace =
        (σB * supportProj ρB).trace := by
      rw [Matrix.mul_assoc σB (matrixInvSqrt ρB) ρB, Matrix.mul_assoc σB,
        matrixInvSqrt_mul_self_mul_matrixInvSqrt hρB.posSemidef]
    have h2 : (σB * matrixInvSqrt σB * ρB * matrixInvSqrt σB).trace =
        (supportProj σB * ρB).trace := by
      calc (σB * matrixInvSqrt σB * ρB * matrixInvSqrt σB).trace
          = (matrixInvSqrt σB * (σB * matrixInvSqrt σB * ρB)).trace :=
            trace_mul_comm _ (matrixInvSqrt σB)
        _ = ((matrixInvSqrt σB * σB * matrixInvSqrt σB) * ρB).trace := by
            simp only [Matrix.mul_assoc]
        _ = (supportProj σB * ρB).trace := by
            rw [matrixInvSqrt_mul_self_mul_matrixInvSqrt hσB.posSemidef]
    have h3 : (σB * matrixInvSqrt ρB * ρB * matrixInvSqrt σB).trace =
        (CFC.sqrt σB * CFC.sqrt ρB).trace := by
      calc (σB * matrixInvSqrt ρB * ρB * matrixInvSqrt σB).trace
          = (matrixInvSqrt σB * (σB * (matrixInvSqrt ρB * ρB))).trace := by
            rw [trace_mul_comm _ (matrixInvSqrt σB)]; simp only [Matrix.mul_assoc]
        _ = ((matrixInvSqrt σB * σB) * (matrixInvSqrt ρB * ρB)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (CFC.sqrt σB * CFC.sqrt ρB).trace := by
            rw [matrixInvSqrt_mul_self hσB.posSemidef, matrixInvSqrt_mul_self hρB.posSemidef]
    have h4 : (σB * matrixInvSqrt σB * ρB * matrixInvSqrt ρB).trace =
        (CFC.sqrt σB * CFC.sqrt ρB).trace := by
      rw [self_mul_matrixInvSqrt hσB.posSemidef, Matrix.mul_assoc (CFC.sqrt σB) ρB,
        self_mul_matrixInvSqrt hρB.posSemidef]
    have h4' : (CFC.sqrt σB * CFC.sqrt ρB).trace = (CFC.sqrt ρB * CFC.sqrt σB).trace :=
      trace_mul_comm _ _
    simp only [K, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
    rw [h1, h2, h3, h4]
    conv_rhs => rw [← h4']
    ring
  have ha2 : hilbertSchmidtNorm (CFC.sqrt σBC *
      ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ))) ^ 2 =
      1 - (σB * supportProj ρB).trace.re := by
    have hQ : (1 - supportProj ρB)ᴴ = 1 - supportProj ρB := by
      rw [conjTranspose_sub, conjTranspose_one, (posSemidef_supportProj ρB).isHermitian.eq]
    have hQ2 : (1 - supportProj ρB) * (1 - supportProj ρB) = 1 - supportProj ρB := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        supportProj_mul_supportProj hρB.posSemidef.isHermitian]
      abel
    rw [hilbertSchmidtNorm_sq]
    have htr : ((CFC.sqrt σBC * ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ)))ᴴ *
        (CFC.sqrt σBC * ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ)))).trace =
        (1 : ℂ) - (σB * supportProj ρB).trace := by
      calc ((CFC.sqrt σBC * ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ)))ᴴ *
              (CFC.sqrt σBC * ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ)))).trace
          = ((((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ)) * σBC) *
              ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ))).trace := by
            rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hQ, hσBCs]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (CFC.sqrt σBC) (CFC.sqrt σBC),
              CFC.sqrt_mul_sqrt_self σBC hσBC.posSemidef.nonneg]
        _ = ((((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ)) *
              ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ))) * σBC).trace := by
            rw [trace_mul_comm _ ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ)), Matrix.mul_assoc]
        _ = (((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ)) * σBC).trace := by
            rw [← mul_kronecker_mul, hQ2, Matrix.mul_one]
        _ = ((1 - supportProj ρB) * σB).trace := by
            rw [trace_kronecker_one_mul, ← hσB_eq]
        _ = σB.trace - (σB * supportProj ρB).trace := by
            rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, trace_mul_comm (supportProj ρB) σB]
        _ = 1 - (σB * supportProj ρB).trace := by rw [hσB.trace_eq_one]
    rw [htr, Complex.sub_re, Complex.one_re]
  have hb2 : hilbertSchmidtNorm (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) *
      CFC.sqrt ρAB) ^ 2 =
      1 - (supportProj σB * ρB).trace.re := by
    have hQ : (1 - supportProj σB)ᴴ = 1 - supportProj σB := by
      rw [conjTranspose_sub, conjTranspose_one, (posSemidef_supportProj σB).isHermitian.eq]
    have hQ2 : (1 - supportProj σB) * (1 - supportProj σB) = 1 - supportProj σB := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        supportProj_mul_supportProj hσB.posSemidef.isHermitian]
      abel
    rw [hilbertSchmidtNorm_sq]
    have htr : ((((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * CFC.sqrt ρAB)ᴴ *
        (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * CFC.sqrt ρAB)).trace =
        (1 : ℂ) - (supportProj σB * ρB).trace := by
      calc ((((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * CFC.sqrt ρAB)ᴴ *
              (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * CFC.sqrt ρAB)).trace
          = (CFC.sqrt ρAB * ((((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) *
              ((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB))) * CFC.sqrt ρAB)).trace := by
            rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hQ, hABs]
            simp only [Matrix.mul_assoc]
        _ = (CFC.sqrt ρAB * (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) *
              CFC.sqrt ρAB)).trace := by
            rw [← mul_kronecker_mul, Matrix.mul_one, hQ2]
        _ = (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) *
              (CFC.sqrt ρAB * CFC.sqrt ρAB)).trace := by
            rw [trace_mul_comm (CFC.sqrt ρAB), Matrix.mul_assoc]
        _ = (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * ρAB).trace := by
            rw [CFC.sqrt_mul_sqrt_self ρAB hρAB.posSemidef.nonneg]
        _ = ((1 - supportProj σB) * ρB).trace := by
            rw [trace_one_kronecker_mul, ← hρB_eq]
        _ = ρB.trace - (supportProj σB * ρB).trace := by
            rw [Matrix.sub_mul, Matrix.one_mul, trace_sub]
        _ = 1 - (supportProj σB * ρB).trace := by rw [hρB.trace_eq_one]
    rw [htr, Complex.sub_re, Complex.one_re]
  have hsqB : hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB) ^ 2 =
      2 - 2 * (CFC.sqrt ρB * CFC.sqrt σB).trace.re := by
    have hρBs : (CFC.sqrt ρB)ᴴ = CFC.sqrt ρB :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρB)).isHermitian.eq
    have hσBs : (CFC.sqrt σB)ᴴ = CFC.sqrt σB :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σB)).isHermitian.eq
    rw [hilbertSchmidtNorm_sub_sq, hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq, hρBs, hσBs,
      CFC.sqrt_mul_sqrt_self ρB hρB.posSemidef.nonneg,
      CFC.sqrt_mul_sqrt_self σB hσB.posSemidef.nonneg,
      hρB.trace_eq_one, hσB.trace_eq_one, Complex.one_re]
    ring
  rw [hilbertSchmidtNorm_sq, hmain, hexp, ha2, hb2, hsqB]
  have htr_comm : (CFC.sqrt σB * CFC.sqrt ρB).trace.re = (CFC.sqrt ρB * CFC.sqrt σB).trace.re := by
    rw [trace_mul_comm]
  simp only [Complex.sub_re, Complex.add_re, htr_comm]
  ring

/-- **Lemma 3.1** (`distance`, `main.tex` L565–616): For density matrices `ρ_{AB}, σ_{BC}` and
arbitrary matrices `σ_{AB}, ρ_{BC}` (in particular all density matrices) with `ρ_B = Tr_A(ρ_{AB})`
and `σ_B = Tr_C(σ_{BC})`,
`‖ρ_{BC}^{1/2} ρ_B^{-1/2} ρ_{AB}^{1/2} - σ_{BC}^{1/2} σ_B^{-1/2} σ_{AB}^{1/2}‖₂ ≤
  ‖ρ_{AB}^{1/2} - σ_{AB}^{1/2}‖₂ + ‖ρ_{BC}^{1/2} - σ_{BC}^{1/2}‖₂ + ‖ρ_B^{1/2} - σ_B^{1/2}‖₂`.
Holds unconditionally for all density matrices (even with singular `ρ_B, σ_B`). -/
theorem lemma_3_1_petz_factor_diff
    {ρAB σAB : Matrix (A × B) (A × B) ℂ} {ρBC σBC : Matrix (B × C) (B × C) ℂ}
    {ρB σB : Matrix B B ℂ}
    (hρAB : IsDensityMatrix ρAB) (hσBC : IsDensityMatrix σBC)
    (hρB_eq : ρB = partialTraceLeft ρAB) (hσB_eq : σB = partialTraceRight σBC) :
    hilbertSchmidtNorm (petzTripartiteFactor ρAB ρBC ρB - petzTripartiteFactor σAB σBC σB) ≤
      hilbertSchmidtNorm (CFC.sqrt ρAB - CFC.sqrt σAB) +
        hilbertSchmidtNorm (CFC.sqrt ρBC - CFC.sqrt σBC) +
        hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB) := by
  have hsplit :
      petzTripartiteFactor ρAB ρBC ρB - petzTripartiteFactor σAB σBC σB =
        liftBC (A := A) (CFC.sqrt ρBC - CFC.sqrt σBC) * liftB (A := A) (C := C) (matrixInvSqrt ρB) *
          liftAB (C := C) (CFC.sqrt ρAB) +
        liftBC (A := A) (CFC.sqrt σBC) *
          liftB (A := A) (C := C) (matrixInvSqrt ρB - matrixInvSqrt σB) *
          liftAB (C := C) (CFC.sqrt ρAB) +
        liftBC (A := A) (CFC.sqrt σBC) * liftB (A := A) (C := C) (matrixInvSqrt σB) *
          liftAB (C := C) (CFC.sqrt ρAB - CFC.sqrt σAB) := by
    rw [petzTripartiteFactor_eq, petzTripartiteFactor_eq, liftBC_sub, liftB_sub, liftAB_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have htri :
      hilbertSchmidtNorm (petzTripartiteFactor ρAB ρBC ρB - petzTripartiteFactor σAB σBC σB) ≤
        hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt ρBC - CFC.sqrt σBC) *
            liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftAB (C := C) (CFC.sqrt ρAB)) +
          hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt σBC) *
            liftB (A := A) (C := C) (matrixInvSqrt ρB - matrixInvSqrt σB) *
            liftAB (C := C) (CFC.sqrt ρAB)) +
          hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt σBC) *
            liftB (A := A) (C := C) (matrixInvSqrt σB) *
            liftAB (C := C) (CFC.sqrt ρAB - CFC.sqrt σAB)) := by
    rw [hsplit]
    set P₁ := liftBC (A := A) (CFC.sqrt ρBC - CFC.sqrt σBC) *
      liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftAB (C := C) (CFC.sqrt ρAB)
    set P₂ := liftBC (A := A) (CFC.sqrt σBC) *
      liftB (A := A) (C := C) (matrixInvSqrt ρB - matrixInvSqrt σB) *
      liftAB (C := C) (CFC.sqrt ρAB)
    set P₃ := liftBC (A := A) (CFC.sqrt σBC) * liftB (A := A) (C := C) (matrixInvSqrt σB) *
      liftAB (C := C) (CFC.sqrt ρAB - CFC.sqrt σAB)
    linarith [hilbertSchmidtNorm_add_le (P₁ + P₂) P₃, hilbertSchmidtNorm_add_le P₁ P₂]
  have h1sq := petz_factor_term1_pythagorean (ρBC := ρBC) (σBC := σBC) hρAB.posSemidef hρB_eq
  have h2sq := petz_factor_term2_pythagorean hρAB hσBC hρB_eq hσB_eq
  have h3sq := petz_factor_term3_pythagorean (ρAB := ρAB) (σAB := σAB) hσBC.posSemidef hσB_eq
  have ht1 : hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt ρBC - CFC.sqrt σBC) *
      liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftAB (C := C) (CFC.sqrt ρAB)) ≤
      hilbertSchmidtNorm (CFC.sqrt ρBC - CFC.sqrt σBC) := by
    nlinarith [hilbertSchmidtNorm_nonneg (liftBC (A := A) (CFC.sqrt ρBC - CFC.sqrt σBC) *
        liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftAB (C := C) (CFC.sqrt ρAB)),
      hilbertSchmidtNorm_nonneg (CFC.sqrt ρBC - CFC.sqrt σBC),
      sq_nonneg (hilbertSchmidtNorm ((CFC.sqrt ρBC - CFC.sqrt σBC) *
        ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ))))]
  have ht2 : hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt σBC) *
      liftB (A := A) (C := C) (matrixInvSqrt ρB - matrixInvSqrt σB) *
      liftAB (C := C) (CFC.sqrt ρAB)) ≤
      hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB) := by
    nlinarith [hilbertSchmidtNorm_nonneg (liftBC (A := A) (CFC.sqrt σBC) *
        liftB (A := A) (C := C) (matrixInvSqrt ρB - matrixInvSqrt σB) *
        liftAB (C := C) (CFC.sqrt ρAB)),
      hilbertSchmidtNorm_nonneg (CFC.sqrt ρB - CFC.sqrt σB),
      sq_nonneg (hilbertSchmidtNorm (CFC.sqrt σBC *
        ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ)))),
      sq_nonneg (hilbertSchmidtNorm (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) *
        CFC.sqrt ρAB))]
  have ht3 : hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt σBC) *
      liftB (A := A) (C := C) (matrixInvSqrt σB) *
      liftAB (C := C) (CFC.sqrt ρAB - CFC.sqrt σAB)) ≤
      hilbertSchmidtNorm (CFC.sqrt ρAB - CFC.sqrt σAB) := by
    nlinarith [hilbertSchmidtNorm_nonneg (liftBC (A := A) (CFC.sqrt σBC) *
        liftB (A := A) (C := C) (matrixInvSqrt σB) *
        liftAB (C := C) (CFC.sqrt ρAB - CFC.sqrt σAB)),
      hilbertSchmidtNorm_nonneg (CFC.sqrt ρAB - CFC.sqrt σAB),
      sq_nonneg (hilbertSchmidtNorm (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) *
        (CFC.sqrt ρAB - CFC.sqrt σAB)))]
  linarith

/-- **Remark 3.1 (symmetric condition)** (`main.tex` L623–627): By symmetry between `ρ` and `σ`,
Lemma 3.1 also holds under `ρ_B = Tr_C(ρ_{BC})` and `σ_B = Tr_A(σ_{AB})`. -/
theorem remark_3_1_petz_factor_diff_symm
    {ρAB σAB : Matrix (A × B) (A × B) ℂ} {ρBC σBC : Matrix (B × C) (B × C) ℂ}
    {ρB σB : Matrix B B ℂ}
    (hσAB : IsDensityMatrix σAB) (hρBC : IsDensityMatrix ρBC)
    (hρB_eq : ρB = partialTraceRight ρBC) (hσB_eq : σB = partialTraceLeft σAB) :
    hilbertSchmidtNorm (petzTripartiteFactor ρAB ρBC ρB - petzTripartiteFactor σAB σBC σB) ≤
      hilbertSchmidtNorm (CFC.sqrt ρAB - CFC.sqrt σAB) +
        hilbertSchmidtNorm (CFC.sqrt ρBC - CFC.sqrt σBC) +
        hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB) := by
  have h := lemma_3_1_petz_factor_diff (σAB := ρAB) (ρBC := σBC) hσAB hρBC hσB_eq hρB_eq
  rw [show petzTripartiteFactor σAB σBC σB - petzTripartiteFactor ρAB ρBC ρB =
        -(petzTripartiteFactor ρAB ρBC ρB - petzTripartiteFactor σAB σBC σB) by abel,
    show CFC.sqrt σAB - CFC.sqrt ρAB = -(CFC.sqrt ρAB - CFC.sqrt σAB) by abel,
    show CFC.sqrt σBC - CFC.sqrt ρBC = -(CFC.sqrt ρBC - CFC.sqrt σBC) by abel,
    show CFC.sqrt σB - CFC.sqrt ρB = -(CFC.sqrt ρB - CFC.sqrt σB) by abel,
    hilbertSchmidtNorm_neg, hilbertSchmidtNorm_neg, hilbertSchmidtNorm_neg,
    hilbertSchmidtNorm_neg] at h
  exact h

/-- **Remark 3.1 (simplified case)** (`main.tex` L628–632): When `σ_{AB} = ρ_{AB}`, the first term
vanishes: `‖ρ_{BC}^{1/2} ρ_B^{-1/2} ρ_{AB}^{1/2} - σ_{BC}^{1/2} σ_B^{-1/2} ρ_{AB}^{1/2}‖₂ ≤
  ‖ρ_{BC}^{1/2} - σ_{BC}^{1/2}‖₂ + ‖ρ_B^{1/2} - σ_B^{1/2}‖₂`. -/
theorem remark_3_1_petz_factor_diff_same_AB
    {ρAB : Matrix (A × B) (A × B) ℂ} {ρBC σBC : Matrix (B × C) (B × C) ℂ}
    {ρB σB : Matrix B B ℂ}
    (hρAB : IsDensityMatrix ρAB) (hσBC : IsDensityMatrix σBC)
    (hρB_eq : ρB = partialTraceLeft ρAB) (hσB_eq : σB = partialTraceRight σBC) :
    hilbertSchmidtNorm (petzTripartiteFactor ρAB ρBC ρB - petzTripartiteFactor ρAB σBC σB) ≤
      hilbertSchmidtNorm (CFC.sqrt ρBC - CFC.sqrt σBC) +
        hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB) := by
  have h := lemma_3_1_petz_factor_diff (σAB := ρAB) (ρBC := ρBC) hρAB hσBC hρB_eq hσB_eq
  simpa only [sub_self, hilbertSchmidtNorm_zero, zero_add] using h

/-- Exact dropped-mass identity for `X = petzTripartiteFactor ρAB ρBC ρB`:
`‖X‖₂² + ‖ρ_{BC}^{1/2} ((1 - P_{ρ_B}) ⊗ I_C)‖₂² = 1` when `ρ_B = Tr_A(ρ_{AB})`. -/
theorem hilbertSchmidtNorm_petzTripartiteFactor_sq_add_dropped
    {ρAB : Matrix (A × B) (A × B) ℂ} {ρBC : Matrix (B × C) (B × C) ℂ} {ρB : Matrix B B ℂ}
    (hρAB : IsDensityMatrix ρAB) (hρBC : IsDensityMatrix ρBC)
    (hρB_eq : ρB = partialTraceLeft ρAB) :
    hilbertSchmidtNorm (petzTripartiteFactor ρAB ρBC ρB) ^ 2 +
      hilbertSchmidtNorm (CFC.sqrt ρBC * ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ))) ^ 2 = 1 := by
  have h0 := petz_factor_term1_pythagorean (ρBC := ρBC) (σBC := 0) hρAB.posSemidef hρB_eq
  have hsqrt0 : CFC.sqrt (0 : Matrix (B × C) (B × C) ℂ) = 0 := CFC.sqrt_zero
  have hBCs : (CFC.sqrt ρBC)ᴴ = CFC.sqrt ρBC :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρBC)).isHermitian.eq
  have h1 : hilbertSchmidtNorm (CFC.sqrt ρBC) ^ 2 = 1 := by
    rw [hilbertSchmidtNorm_sq, hBCs, CFC.sqrt_mul_sqrt_self ρBC hρBC.posSemidef.nonneg,
      hρBC.trace_eq_one, Complex.one_re]
  rw [hsqrt0, sub_zero, ← petzTripartiteFactor_eq, h1] at h0
  exact h0

/-- Exact dropped-mass identity for `Y = petzTripartiteFactor σAB σBC σB`:
`‖Y‖₂² + ‖(I_A ⊗ (1 - P_{σ_B})) σ_{AB}^{1/2}‖₂² = 1` when `σ_B = Tr_C(σ_{BC})`. -/
theorem hilbertSchmidtNorm_petzTripartiteFactor_sq_add_dropped_right
    {σAB : Matrix (A × B) (A × B) ℂ} {σBC : Matrix (B × C) (B × C) ℂ} {σB : Matrix B B ℂ}
    (hσAB : IsDensityMatrix σAB) (hσBC : IsDensityMatrix σBC)
    (hσB_eq : σB = partialTraceRight σBC) :
    hilbertSchmidtNorm (petzTripartiteFactor σAB σBC σB) ^ 2 +
      hilbertSchmidtNorm (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * CFC.sqrt σAB) ^ 2 = 1 := by
  have h0 := petz_factor_term3_pythagorean (ρAB := 0) (σAB := σAB) hσBC.posSemidef hσB_eq
  have hsqrt0 : CFC.sqrt (0 : Matrix (A × B) (A × B) ℂ) = 0 := CFC.sqrt_zero
  have hABs : (CFC.sqrt σAB)ᴴ = CFC.sqrt σAB :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σAB)).isHermitian.eq
  have h1 : hilbertSchmidtNorm (CFC.sqrt σAB) ^ 2 = 1 := by
    rw [hilbertSchmidtNorm_sq, hABs, CFC.sqrt_mul_sqrt_self σAB hσAB.posSemidef.nonneg,
      hσAB.trace_eq_one, Complex.one_re]
  rw [hsqrt0, zero_sub] at h0
  have hneg1 : liftBC (A := A) (CFC.sqrt σBC) * liftB (A := A) (C := C) (matrixInvSqrt σB) *
      liftAB (C := C) (-CFC.sqrt σAB) =
      -petzTripartiteFactor σAB σBC σB := by
    have hlab : liftAB (C := C) (-CFC.sqrt σAB) = -liftAB (CFC.sqrt σAB) := by
      ext ⟨a, b, c⟩ ⟨a', b', c'⟩
      by_cases hc : c = c' <;> simp [hc]
    rw [petzTripartiteFactor_eq, hlab, Matrix.mul_neg]
  have hneg2 : ((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * (-CFC.sqrt σAB) =
      -(((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * CFC.sqrt σAB) := Matrix.mul_neg _ _
  rw [hneg1, hneg2, hilbertSchmidtNorm_neg, hilbertSchmidtNorm_neg,
    hilbertSchmidtNorm_neg, h1] at h0
  exact h0

/-- The Hilbert–Schmidt norm of `petzTripartiteFactor` is at most `1` whenever
`ρ_B = Tr_A(ρ_{AB})`. -/
theorem hilbertSchmidtNorm_petzTripartiteFactor_le_one_left
    {ρAB : Matrix (A × B) (A × B) ℂ} {ρBC : Matrix (B × C) (B × C) ℂ} {ρB : Matrix B B ℂ}
    (hρAB : IsDensityMatrix ρAB) (hρBC : IsDensityMatrix ρBC)
    (hρB_eq : ρB = partialTraceLeft ρAB) :
    hilbertSchmidtNorm (petzTripartiteFactor ρAB ρBC ρB) ≤ 1 := by
  have h := hilbertSchmidtNorm_petzTripartiteFactor_sq_add_dropped hρAB hρBC hρB_eq
  nlinarith [hilbertSchmidtNorm_nonneg (petzTripartiteFactor ρAB ρBC ρB),
    sq_nonneg (hilbertSchmidtNorm (CFC.sqrt ρBC * ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ))))]

/-- The Hilbert–Schmidt norm of `petzTripartiteFactor` is at most `1` whenever
`σ_B = Tr_C(σ_{BC})`. -/
theorem hilbertSchmidtNorm_petzTripartiteFactor_le_one_right
    {σAB : Matrix (A × B) (A × B) ℂ} {σBC : Matrix (B × C) (B × C) ℂ} {σB : Matrix B B ℂ}
    (hσAB : IsDensityMatrix σAB) (hσBC : IsDensityMatrix σBC)
    (hσB_eq : σB = partialTraceRight σBC) :
    hilbertSchmidtNorm (petzTripartiteFactor σAB σBC σB) ≤ 1 := by
  have h := hilbertSchmidtNorm_petzTripartiteFactor_sq_add_dropped_right hσAB hσBC hσB_eq
  nlinarith [hilbertSchmidtNorm_nonneg (petzTripartiteFactor σAB σBC σB),
    sq_nonneg (hilbertSchmidtNorm (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * CFC.sqrt σAB))]

end Lemma31

/-! ### Lemmas 3.2, 3.3, and 3.4: Infidelity, square-root, and trace-norm bridges -/

section Lemmas32to34

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Lemma 3.2** (`f-1`, `main.tex` L637–656): For density matrices `ρ, σ`,
`√2 √(1 - F(ρ, σ)) ≤ ‖ρ^{1/2} - σ^{1/2}‖₂ ≤ 2 √(1 - F(ρ, σ))`. -/
theorem lemma_3_2_fidelity_sqrt_equiv [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    Real.sqrt 2 * Real.sqrt (1 - rootFidelity ρ σ) ≤
        hilbertSchmidtNorm (CFC.sqrt ρ - CFC.sqrt σ) ∧
      hilbertSchmidtNorm (CFC.sqrt ρ - CFC.sqrt σ) ≤
        2 * Real.sqrt (1 - rootFidelity ρ σ) := by
  have hF0 : 0 ≤ rootFidelity ρ σ := rootFidelity_nonneg ρ σ
  have hF1 : rootFidelity ρ σ ≤ 1 := rootFidelity_le_one hρ hσ
  have h1F : 0 ≤ 1 - rootFidelity ρ σ := sub_nonneg.mpr hF1
  have h21c := lemma_2_1_c hρ hσ
  have hsq : hilbertSchmidtNorm (CFC.sqrt ρ - CFC.sqrt σ) ^ 2 =
      2 - 2 * (CFC.sqrt ρ * CFC.sqrt σ).trace.re := by
    have hρs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
    have hσs : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
    rw [hilbertSchmidtNorm_sub_sq, hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq, hρs, hσs,
      CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg,
      CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg,
      hρ.trace_eq_one, hσ.trace_eq_one, Complex.one_re]
    ring
  have hhs0 : 0 ≤ hilbertSchmidtNorm (CFC.sqrt ρ - CFC.sqrt σ) := hilbertSchmidtNorm_nonneg _
  constructor
  · have hlo : (Real.sqrt 2 * Real.sqrt (1 - rootFidelity ρ σ)) ^ 2 ≤
        hilbertSchmidtNorm (CFC.sqrt ρ - CFC.sqrt σ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h1F, hsq]
      linarith [h21c.2]
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (1 - rootFidelity ρ σ)]
  · have hhi : hilbertSchmidtNorm (CFC.sqrt ρ - CFC.sqrt σ) ^ 2 ≤
        (2 * Real.sqrt (1 - rootFidelity ρ σ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1F, hsq]
      nlinarith [h21c.1]
    nlinarith [Real.sqrt_nonneg (1 - rootFidelity ρ σ)]

/-- **Lemma 3.3** (`fidelity`, `main.tex` L658–685): For operators `X, Y` with
`‖X‖₂ = 1`, `‖Y‖₂ = 1`, and `‖X - Y‖₂ ≤ δ`, `F(Xᴴ X, Yᴴ Y) ≥ 1 - δ² / 2`. -/
theorem lemma_3_3_fidelity_of_hs_close [DecidableEq κ]
    {X Y : Matrix ι κ ℂ} {δ : ℝ}
    (hX : hilbertSchmidtNorm X = 1) (hY : hilbertSchmidtNorm Y = 1)
    (hdist : hilbertSchmidtNorm (X - Y) ≤ δ) :
    1 - δ ^ 2 / 2 ≤ rootFidelity (Xᴴ * X) (Yᴴ * Y) := by
  have hsq : hilbertSchmidtNorm (X - Y) ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hdist 2
  have hexp := hilbertSchmidtNorm_sub_sq X Y
  rw [hX, hY] at hexp
  have hre : 1 - δ ^ 2 / 2 ≤ (Xᴴ * Y).trace.re := by linarith
  exact hre.trans (re_trace_conjTranspose_mul_le_rootFidelity_conjTranspose_mul X Y)

/-- **Lemma 3.4 (lower bound)** (`Bhatia`, `main.tex` L688–693, Powers–Størmer inequality):
For any two positive semidefinite operators `ρ, σ`, `‖ρ^{1/2} - σ^{1/2}‖₂² ≤ ‖ρ - σ‖₁`. -/
theorem lemma_3_4_lower [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    hilbertSchmidtNorm (CFC.sqrt ρ - CFC.sqrt σ) ^ 2 ≤ (ρ - σ).traceNorm := by
  have hρs : (CFC.sqrt ρ).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hσs : (CFC.sqrt σ).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hps := Matrix.trace_sub_mul_self_le_traceNorm_mul_self_sub (CFC.sqrt ρ) (CFC.sqrt σ) hρs hσs
  rw [CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, CFC.sqrt_mul_sqrt_self σ hσ.nonneg] at hps
  rw [hilbertSchmidtNorm_sq, conjTranspose_sub, hρs.isHermitian.eq, hσs.isHermitian.eq]
  exact hps

/-- **Lemma 3.4 (upper bound, normalized)** (`Bhatia`, `main.tex` L688–693): For density matrices
`ρ, σ` (or positive semidefinite operators with `Tr(ρ), Tr(σ) ≤ 1`),
`‖ρ - σ‖₁ ≤ 2 ‖ρ^{1/2} - σ^{1/2}‖₂`.
Note: the literal source statement omits normalization (`Tr(ρ), Tr(σ) ≤ 1`); see
`lemma_3_4_unnormalized_counterexample` and `README.md` (`## Formalization Notes`). -/
theorem lemma_3_4_upper [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (ρ - σ).traceNorm ≤ 2 * hilbertSchmidtNorm (CFC.sqrt ρ - CFC.sqrt σ) := by
  have hρs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hσs : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  have h1 : hilbertSchmidtNorm (CFC.sqrt ρ) = 1 := by
    have hsq : hilbertSchmidtNorm (CFC.sqrt ρ) ^ 2 = 1 := by
      rw [hilbertSchmidtNorm_sq, hρs, CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg,
        hρ.trace_eq_one, Complex.one_re]
    nlinarith [hilbertSchmidtNorm_nonneg (CFC.sqrt ρ)]
  have h2 : hilbertSchmidtNorm (CFC.sqrt σ) = 1 := by
    have hsq : hilbertSchmidtNorm (CFC.sqrt σ) ^ 2 = 1 := by
      rw [hilbertSchmidtNorm_sq, hσs, CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg,
        hσ.trace_eq_one, Complex.one_re]
    nlinarith [hilbertSchmidtNorm_nonneg (CFC.sqrt σ)]
  have hbd := traceNorm_mul_conjTranspose_sub_le (CFC.sqrt ρ) (CFC.sqrt σ)
  rw [hρs, hσs, CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg,
    CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg, h1, h2] at hbd
  linarith

/-- Counterexample disproving the literal unnormalized upper bound
`‖ρ - σ‖₁ ≤ 2 ‖ρ^{1/2} - σ^{1/2}‖₂` for arbitrary positive semidefinite operators in Lemma 3.4
(`main.tex` L688–690): take `ρ = 4 I₂` and `σ = 0` on `Fin 2`, where
`‖ρ - σ‖₁ = 8 > 4 √2 = 2 ‖ρ^{1/2} - σ^{1/2}‖₂`. -/
theorem lemma_3_4_unnormalized_counterexample :
    ∃ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ),
      ρ.PosSemidef ∧ σ.PosSemidef ∧
      2 * hilbertSchmidtNorm (CFC.sqrt ρ - CFC.sqrt σ) < (ρ - σ).traceNorm := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(4 : ℂ), (4 : ℂ)]
  let σ : Matrix (Fin 2) (Fin 2) ℂ := 0
  have h4nn : (0 : ℂ) ≤ (4 : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2nn : (0 : ℂ) ≤ (2 : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  have hρ : ρ.PosSemidef := Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> exact h4nn
  have hσ : σ.PosSemidef := Matrix.PosSemidef.zero
  refine ⟨ρ, σ, hρ, hσ, ?_⟩
  have hsqrtρ : CFC.sqrt ρ = Matrix.diagonal ![(2 : ℂ), (2 : ℂ)] := by
    have hD : (Matrix.diagonal ![(2 : ℂ), (2 : ℂ)]).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> exact h2nn
    have hDsq : (Matrix.diagonal ![(2 : ℂ), (2 : ℂ)]) *
        (Matrix.diagonal ![(2 : ℂ), (2 : ℂ)]) = ρ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ρ] <;> norm_num
    rw [← hDsq]
    exact CFC.sqrt_mul_self _ hD.nonneg
  have hsqrtσ : CFC.sqrt σ = 0 := CFC.sqrt_zero
  have hhs : hilbertSchmidtNorm (CFC.sqrt ρ - CFC.sqrt σ) ^ 2 = 8 := by
    rw [hsqrtρ, hsqrtσ, sub_zero, hilbertSchmidtNorm_sq_eq_sum]
    simp [Fin.sum_univ_two]
    norm_num
  have htr : (ρ - σ).traceNorm = 8 := by
    rw [sub_zero]
    unfold Matrix.traceNorm
    rw [hρ.isHermitian.eq, CFC.sqrt_mul_self ρ hρ.nonneg]
    simp [ρ, Matrix.trace, Fin.sum_univ_two]
    norm_num
  rw [htr]
  have hhs0 : 0 ≤ hilbertSchmidtNorm (CFC.sqrt ρ - CFC.sqrt σ) := hilbertSchmidtNorm_nonneg _
  nlinarith

end Lemmas32to34

/-! ### Theorems 3.6 & 3.8 and Corollaries 3.7, 3.9 & 6.1: Tripartite Petz continuity -/

section TripartiteContinuity

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- **Theorem 3.6** (`petz:fidelity`, `main.tex` L712–739): For density matrices
`ρ_{AB}, σ_{AB}, ρ_{BC}, σ_{BC}, ρ_B, σ_B` with `ρ_B = Tr_A(ρ_{AB})` and `σ_B = Tr_C(σ_{BC})`, if
`F(ρ_{AB}, σ_{AB}) ≥ 1 - δ₁`, `F(ρ_{BC}, σ_{BC}) ≥ 1 - δ₂`, `F(ρ_B, σ_B) ≥ 1 - δ₃`, then
`F(petzTripartiteState ρ_{AB} ρ_{BC} ρ_B, petzTripartiteState σ_{AB} σ_{BC} σ_B) ≥
  1 - 2 (√δ₁ + √δ₂ + √δ₃)²`.
Holds unconditionally for all density matrices (even when `ρ_B, σ_B` are singular). -/
theorem theorem_3_6_petz_fidelity
    {ρAB σAB : Matrix (A × B) (A × B) ℂ} {ρBC σBC : Matrix (B × C) (B × C) ℂ}
    {ρB σB : Matrix B B ℂ} {δ₁ δ₂ δ₃ : ℝ}
    (hρAB : IsDensityMatrix ρAB) (hσAB : IsDensityMatrix σAB)
    (hρBC : IsDensityMatrix ρBC) (hσBC : IsDensityMatrix σBC)
    (hρB_eq : ρB = partialTraceLeft ρAB) (hσB_eq : σB = partialTraceRight σBC)
    (hF1 : 1 - δ₁ ≤ rootFidelity ρAB σAB)
    (hF2 : 1 - δ₂ ≤ rootFidelity ρBC σBC)
    (hF3 : 1 - δ₃ ≤ rootFidelity ρB σB) :
    1 - 2 * (Real.sqrt δ₁ + Real.sqrt δ₂ + Real.sqrt δ₃) ^ 2 ≤
      rootFidelity (petzTripartiteState ρAB ρBC ρB) (petzTripartiteState σAB σBC σB) := by
  have hρB : IsDensityMatrix ρB := hρB_eq ▸ hρAB.partialTraceLeft
  have hσB : IsDensityMatrix σB := hσB_eq ▸ hσBC.partialTraceRight
  set X := petzTripartiteFactor ρAB ρBC ρB
  set Y := petzTripartiteFactor σAB σBC σB
  have hXX : X * Xᴴ = petzTripartiteState ρAB ρBC ρB :=
    petzTripartiteFactor_mul_conjTranspose hρAB.posSemidef
  have hYY : Y * Yᴴ = petzTripartiteState σAB σBC σB :=
    petzTripartiteFactor_mul_conjTranspose hσAB.posSemidef
  set t₁ := hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt ρBC - CFC.sqrt σBC) *
      liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftAB (C := C) (CFC.sqrt ρAB))
  set t₂ := hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt σBC) *
      liftB (A := A) (C := C) (matrixInvSqrt ρB - matrixInvSqrt σB) *
      liftAB (C := C) (CFC.sqrt ρAB))
  set t₃ := hilbertSchmidtNorm (liftBC (A := A) (CFC.sqrt σBC) *
      liftB (A := A) (C := C) (matrixInvSqrt σB) *
      liftAB (C := C) (CFC.sqrt ρAB - CFC.sqrt σAB))
  set a₁ := hilbertSchmidtNorm ((CFC.sqrt ρBC - CFC.sqrt σBC) *
      ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ)))
  set a₂ := hilbertSchmidtNorm (CFC.sqrt σBC *
      ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ)))
  set b₂ := hilbertSchmidtNorm (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) *
      CFC.sqrt ρAB)
  set b₃ := hilbertSchmidtNorm (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) *
      (CFC.sqrt ρAB - CFC.sqrt σAB))
  set r₁ := hilbertSchmidtNorm (CFC.sqrt ρBC - CFC.sqrt σBC)
  set r₂ := hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB)
  set r₃ := hilbertSchmidtNorm (CFC.sqrt ρAB - CFC.sqrt σAB)
  have hX_Y : hilbertSchmidtNorm (X - Y) ≤ t₁ + t₂ + t₃ := by
    have hsplit : X - Y =
        liftBC (A := A) (CFC.sqrt ρBC - CFC.sqrt σBC) * liftB (A := A) (C := C) (matrixInvSqrt ρB) *
          liftAB (C := C) (CFC.sqrt ρAB) +
        liftBC (A := A) (CFC.sqrt σBC) *
          liftB (A := A) (C := C) (matrixInvSqrt ρB - matrixInvSqrt σB) *
          liftAB (C := C) (CFC.sqrt ρAB) +
        liftBC (A := A) (CFC.sqrt σBC) * liftB (A := A) (C := C) (matrixInvSqrt σB) *
          liftAB (C := C) (CFC.sqrt ρAB - CFC.sqrt σAB) := by
      rw [show X = petzTripartiteFactor ρAB ρBC ρB from rfl,
        show Y = petzTripartiteFactor σAB σBC σB from rfl,
        petzTripartiteFactor_eq, petzTripartiteFactor_eq, liftBC_sub, liftB_sub, liftAB_sub]
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hsplit]
    set P₁ := liftBC (A := A) (CFC.sqrt ρBC - CFC.sqrt σBC) *
      liftB (A := A) (C := C) (matrixInvSqrt ρB) * liftAB (C := C) (CFC.sqrt ρAB)
    set P₂ := liftBC (A := A) (CFC.sqrt σBC) *
      liftB (A := A) (C := C) (matrixInvSqrt ρB - matrixInvSqrt σB) *
      liftAB (C := C) (CFC.sqrt ρAB)
    set P₃ := liftBC (A := A) (CFC.sqrt σBC) * liftB (A := A) (C := C) (matrixInvSqrt σB) *
      liftAB (C := C) (CFC.sqrt ρAB - CFC.sqrt σAB)
    linarith [hilbertSchmidtNorm_add_le (P₁ + P₂) P₃, hilbertSchmidtNorm_add_le P₁ P₂]
  have hdropX : 1 - hilbertSchmidtNorm X ^ 2 ≤ (a₁ + a₂) ^ 2 := by
    have hd := hilbertSchmidtNorm_petzTripartiteFactor_sq_add_dropped hρAB hρBC hρB_eq
    have hle : hilbertSchmidtNorm (CFC.sqrt ρBC * ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ))) ≤
        a₁ + a₂ := by
      have hsub : CFC.sqrt ρBC * ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ)) =
          (CFC.sqrt ρBC - CFC.sqrt σBC) * ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ)) +
            CFC.sqrt σBC * ((1 - supportProj ρB) ⊗ₖ (1 : Matrix C C ℂ)) := by
        rw [Matrix.sub_mul]; abel
      rw [hsub]
      exact hilbertSchmidtNorm_add_le _ _
    have hsq := pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hle 2
    linarith
  have hdropY : 1 - hilbertSchmidtNorm Y ^ 2 ≤ (b₂ + b₃) ^ 2 := by
    have hd := hilbertSchmidtNorm_petzTripartiteFactor_sq_add_dropped_right hσAB hσBC hσB_eq
    have hle : hilbertSchmidtNorm (((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * CFC.sqrt σAB) ≤
        b₂ + b₃ := by
      have hsub : ((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * CFC.sqrt σAB =
          ((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * CFC.sqrt ρAB +
            (-(((1 : Matrix A A ℂ) ⊗ₖ (1 - supportProj σB)) * (CFC.sqrt ρAB - CFC.sqrt σAB))) := by
        rw [Matrix.mul_sub]; abel
      rw [hsub]
      exact (hilbertSchmidtNorm_add_le _ _).trans_eq (by rw [hilbertSchmidtNorm_neg])
    have hsq := pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hle 2
    linarith
  have hpyth := sq_sum3_pythagorean_le
    (hilbertSchmidtNorm_nonneg _)
    (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)
    (petz_factor_term1_pythagorean (ρBC := ρBC) (σBC := σBC) hρAB.posSemidef hρB_eq)
    (petz_factor_term2_pythagorean hρAB hσBC hρB_eq hσB_eq)
    (petz_factor_term3_pythagorean (ρAB := ρAB) (σAB := σAB) hσBC.posSemidef hσB_eq)
  have hXY_sq : hilbertSchmidtNorm (X - Y) ^ 2 ≤ (t₁ + t₂ + t₃) ^ 2 :=
    pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hX_Y 2
  have h2sub : 2 - 2 * (Xᴴ * Y).trace.re ≤ (r₁ + r₂ + r₃) ^ 2 := by
    have hexp := hilbertSchmidtNorm_sub_sq X Y
    linarith
  have hr3 : r₃ ≤ 2 * Real.sqrt δ₁ := by
    have h := (lemma_3_2_fidelity_sqrt_equiv hρAB hσAB).2
    refine h.trans ?_
    gcongr
    linarith
  have hr1 : r₁ ≤ 2 * Real.sqrt δ₂ := by
    have h := (lemma_3_2_fidelity_sqrt_equiv hρBC hσBC).2
    refine h.trans ?_
    gcongr
    linarith
  have hr2 : r₂ ≤ 2 * Real.sqrt δ₃ := by
    have h := (lemma_3_2_fidelity_sqrt_equiv hρB hσB).2
    refine h.trans ?_
    gcongr
    linarith
  have hrsum : (r₁ + r₂ + r₃) ^ 2 ≤ 4 * (Real.sqrt δ₁ + Real.sqrt δ₂ + Real.sqrt δ₃) ^ 2 := by
    have hsum : r₁ + r₂ + r₃ ≤ 2 * (Real.sqrt δ₁ + Real.sqrt δ₂ + Real.sqrt δ₃) := by linarith
    have hnn : 0 ≤ r₁ + r₂ + r₃ :=
      add_nonneg (add_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))
        (hilbertSchmidtNorm_nonneg _)
    calc (r₁ + r₂ + r₃) ^ 2
        ≤ (2 * (Real.sqrt δ₁ + Real.sqrt δ₂ + Real.sqrt δ₃)) ^ 2 := pow_le_pow_left₀ hnn hsum 2
      _ = 4 * (Real.sqrt δ₁ + Real.sqrt δ₂ + Real.sqrt δ₃) ^ 2 := by ring
  have hF_ge := re_trace_conjTranspose_mul_le_rootFidelity_mul_conjTranspose X Y
  rw [hXX, hYY] at hF_ge
  linarith

/-- **Corollary 3.7** (`qmc:fidelity`, `main.tex` L741–747): For two quantum Markov chains
`ρ, σ` on `A × B × C` with `F(ρ_{AB}, σ_{AB}) ≥ 1 - δ₁`, `F(ρ_{BC}, σ_{BC}) ≥ 1 - δ₂`, and
`F(ρ_B, σ_B) ≥ 1 - δ₃`, `F(ρ, σ) ≥ 1 - 2 (√δ₁ + √δ₂ + √δ₃)²`. -/
theorem corollary_3_7_qmc_fidelity
    {ρ σ : Matrix (A × B × C) (A × B × C) ℂ} {δ₁ δ₂ δ₃ : ℝ}
    (hρ : IsQuantumMarkovChain ρ) (hσ : IsQuantumMarkovChain σ)
    (hF1 : 1 - δ₁ ≤ rootFidelity (partialTraceC ρ) (partialTraceC σ))
    (hF2 : 1 - δ₂ ≤ rootFidelity (partialTraceA ρ) (partialTraceA σ))
    (hF3 : 1 - δ₃ ≤ rootFidelity (marginalB ρ) (marginalB σ)) :
    1 - 2 * (Real.sqrt δ₁ + Real.sqrt δ₂ + Real.sqrt δ₃) ^ 2 ≤ rootFidelity ρ σ := by
  have h := theorem_3_6_petz_fidelity
    (isDensityMatrix_partialTraceC hρ.isDensity) (isDensityMatrix_partialTraceC hσ.isDensity)
    (isDensityMatrix_partialTraceA hρ.isDensity) (isDensityMatrix_partialTraceA hσ.isDensity)
    (marginalB_eq_partialTraceLeft_partialTraceC ρ) (marginalB_eq σ) hF1 hF2 hF3
  rw [← petzRecoveryState_eq ρ, ← petzRecoveryState_eq σ, ← hρ.eq_petzRecovery,
    ← hσ.eq_petzRecovery] at h
  exact h

/-- **Theorem 3.8** (`petz:distance`, `main.tex` L754–778): For density matrices
`ρ_{AB}, σ_{AB}, ρ_{BC}, σ_{BC}, ρ_B, σ_B` with `ρ_B = Tr_A(ρ_{AB})` and `σ_B = Tr_C(σ_{BC})`, if
`‖ρ_{AB} - σ_{AB}‖₁ ≤ ε₁`, `‖ρ_{BC} - σ_{BC}‖₁ ≤ ε₂`, `‖ρ_B - σ_B‖₁ ≤ ε₃`, then
`‖petzTripartiteState ρ_{AB} ρ_{BC} ρ_B - petzTripartiteState σ_{AB} σ_{BC} σ_B‖₁ ≤
  2 (√ε₁ + √ε₂ + √ε₃)`.
Holds unconditionally for all density matrices (even when `ρ_B, σ_B` are singular). -/
theorem theorem_3_8_petz_distance
    {ρAB σAB : Matrix (A × B) (A × B) ℂ} {ρBC σBC : Matrix (B × C) (B × C) ℂ}
    {ρB σB : Matrix B B ℂ} {ε₁ ε₂ ε₃ : ℝ}
    (hρAB : IsDensityMatrix ρAB) (hσAB : IsDensityMatrix σAB)
    (hρBC : IsDensityMatrix ρBC) (hσBC : IsDensityMatrix σBC)
    (hρB_eq : ρB = partialTraceLeft ρAB) (hσB_eq : σB = partialTraceRight σBC)
    (h1 : (ρAB - σAB).traceNorm ≤ ε₁)
    (h2 : (ρBC - σBC).traceNorm ≤ ε₂)
    (h3 : (ρB - σB).traceNorm ≤ ε₃) :
    (petzTripartiteState ρAB ρBC ρB - petzTripartiteState σAB σBC σB).traceNorm ≤
      2 * (Real.sqrt ε₁ + Real.sqrt ε₂ + Real.sqrt ε₃) := by
  have hρB : IsDensityMatrix ρB := hρB_eq ▸ hρAB.partialTraceLeft
  have hσB : IsDensityMatrix σB := hσB_eq ▸ hσBC.partialTraceRight
  set X := petzTripartiteFactor ρAB ρBC ρB
  set Y := petzTripartiteFactor σAB σBC σB
  have hbd := traceNorm_mul_conjTranspose_sub_le X Y
  rw [petzTripartiteFactor_mul_conjTranspose hρAB.posSemidef,
    petzTripartiteFactor_mul_conjTranspose hσAB.posSemidef] at hbd
  have hX1 := hilbertSchmidtNorm_petzTripartiteFactor_le_one_left hρAB hρBC hρB_eq
  have hY1 := hilbertSchmidtNorm_petzTripartiteFactor_le_one_right hσAB hσBC hσB_eq
  have hXY := lemma_3_1_petz_factor_diff (σAB := σAB) (ρBC := ρBC) hρAB hσBC hρB_eq hσB_eq
  have hs1 : hilbertSchmidtNorm (CFC.sqrt ρAB - CFC.sqrt σAB) ≤ Real.sqrt ε₁ := by
    have hps := (lemma_3_4_lower hρAB.posSemidef hσAB.posSemidef).trans h1
    have hε1 : 0 ≤ ε₁ :=
      ((hilbertSchmidtNorm_nonneg _).trans (hilbertSchmidtNorm_le_traceNorm _)).trans h1
    nlinarith [hilbertSchmidtNorm_nonneg (CFC.sqrt ρAB - CFC.sqrt σAB),
      Real.sqrt_nonneg ε₁, Real.sq_sqrt hε1]
  have hs2 : hilbertSchmidtNorm (CFC.sqrt ρBC - CFC.sqrt σBC) ≤ Real.sqrt ε₂ := by
    have hps := (lemma_3_4_lower hρBC.posSemidef hσBC.posSemidef).trans h2
    have hε2 : 0 ≤ ε₂ :=
      ((hilbertSchmidtNorm_nonneg _).trans (hilbertSchmidtNorm_le_traceNorm _)).trans h2
    nlinarith [hilbertSchmidtNorm_nonneg (CFC.sqrt ρBC - CFC.sqrt σBC),
      Real.sqrt_nonneg ε₂, Real.sq_sqrt hε2]
  have hs3 : hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB) ≤ Real.sqrt ε₃ := by
    have hps := (lemma_3_4_lower hρB.posSemidef hσB.posSemidef).trans h3
    have hε3 : 0 ≤ ε₃ :=
      ((hilbertSchmidtNorm_nonneg _).trans (hilbertSchmidtNorm_le_traceNorm _)).trans h3
    nlinarith [hilbertSchmidtNorm_nonneg (CFC.sqrt ρB - CFC.sqrt σB),
      Real.sqrt_nonneg ε₃, Real.sq_sqrt hε3]
  have hXY_le : hilbertSchmidtNorm (X - Y) ≤ Real.sqrt ε₁ + Real.sqrt ε₂ + Real.sqrt ε₃ := by
    linarith
  calc (petzTripartiteState ρAB ρBC ρB - petzTripartiteState σAB σBC σB).traceNorm
      ≤ (hilbertSchmidtNorm X + hilbertSchmidtNorm Y) * hilbertSchmidtNorm (X - Y) := hbd
    _ ≤ 2 * hilbertSchmidtNorm (X - Y) := by
        nlinarith [hilbertSchmidtNorm_nonneg (X - Y)]
    _ ≤ 2 * (Real.sqrt ε₁ + Real.sqrt ε₂ + Real.sqrt ε₃) := by linarith

/-- **Corollary 3.9** (`cor:L2`, `main.tex` L779–783): For two quantum Markov chains `ρ, σ` on
`A × B × C` with `‖ρ_{AB} - σ_{AB}‖₁ ≤ ε₁`, `‖ρ_{BC} - σ_{BC}‖₁ ≤ ε₂`, `‖ρ_B - σ_B‖₁ ≤ ε₃`,
`‖ρ - σ‖₁ ≤ 2 (√ε₁ + √ε₂ + √ε₃)`. -/
theorem corollary_3_9_qmc_distance
    {ρ σ : Matrix (A × B × C) (A × B × C) ℂ} {ε₁ ε₂ ε₃ : ℝ}
    (hρ : IsQuantumMarkovChain ρ) (hσ : IsQuantumMarkovChain σ)
    (h1 : (partialTraceC ρ - partialTraceC σ).traceNorm ≤ ε₁)
    (h2 : (partialTraceA ρ - partialTraceA σ).traceNorm ≤ ε₂)
    (h3 : (marginalB ρ - marginalB σ).traceNorm ≤ ε₃) :
    (ρ - σ).traceNorm ≤ 2 * (Real.sqrt ε₁ + Real.sqrt ε₂ + Real.sqrt ε₃) := by
  have h := theorem_3_8_petz_distance
    (isDensityMatrix_partialTraceC hρ.isDensity) (isDensityMatrix_partialTraceC hσ.isDensity)
    (isDensityMatrix_partialTraceA hρ.isDensity) (isDensityMatrix_partialTraceA hσ.isDensity)
    (marginalB_eq_partialTraceLeft_partialTraceC ρ) (marginalB_eq σ) h1 h2 h3
  rw [← petzRecoveryState_eq ρ, ← petzRecoveryState_eq σ, ← hρ.eq_petzRecovery,
    ← hσ.eq_petzRecovery] at h
  exact h

/-- **Corollary 6.1** (`cor:L2-new`, `main.tex` L1192–1209): For density matrices
`ρ_{AB}, ρ_{BC}, σ_{BC}, ρ_B, σ_B` with `ρ_B = Tr_A(ρ_{AB}) = Tr_C(ρ_{BC})`,
`σ_B = Tr_C(σ_{BC})`, and `F(ρ_{BC}, σ_{BC}) ≥ 1 - δ`,
`‖petzTripartiteState ρ_{AB} ρ_{BC} ρ_B - petzTripartiteState ρ_{AB} σ_{BC} σ_B‖₂ ≤ 8 √δ`.
Note: the proof in `main.tex` L1200 uses `F(ρ_B, σ_B) ≥ F(ρ_{BC}, σ_{BC})`, which requires
`ρ_B = Tr_C(ρ_{BC})` (automatically satisfied whenever `ρ_{AB}, ρ_{BC}, ρ_B` are marginals of a
tripartite state `ρ_{ABC}` as in Theorem 3); see `cor_6_1_missing_marginal_counterexample`. -/
theorem corollary_6_1_petz_l2_same_AB
    {ρAB : Matrix (A × B) (A × B) ℂ} {ρBC σBC : Matrix (B × C) (B × C) ℂ}
    {ρB σB : Matrix B B ℂ} {δ : ℝ}
    (hρAB : IsDensityMatrix ρAB) (hρBC : IsDensityMatrix ρBC) (hσBC : IsDensityMatrix σBC)
    (hρB_left : ρB = partialTraceLeft ρAB) (hρB_right : ρB = partialTraceRight ρBC)
    (hσB_eq : σB = partialTraceRight σBC)
    (hF : 1 - δ ≤ rootFidelity ρBC σBC) :
    hilbertSchmidtNorm (petzTripartiteState ρAB ρBC ρB - petzTripartiteState ρAB σBC σB) ≤
      8 * Real.sqrt δ := by
  have hρB : IsDensityMatrix ρB := hρB_left ▸ hρAB.partialTraceLeft
  have hσB : IsDensityMatrix σB := hσB_eq ▸ hσBC.partialTraceRight
  have hF_B : 1 - δ ≤ rootFidelity ρB σB := by
    rw [hρB_right, hσB_eq]
    exact hF.trans (rootFidelity_le_partialTraceRight hρBC.posSemidef hσBC.posSemidef)
  set X := petzTripartiteFactor ρAB ρBC ρB
  set Y := petzTripartiteFactor ρAB σBC σB
  have hbd := traceNorm_mul_conjTranspose_sub_le X Y
  rw [petzTripartiteFactor_mul_conjTranspose hρAB.posSemidef,
    petzTripartiteFactor_mul_conjTranspose hρAB.posSemidef] at hbd
  have hX1 := hilbertSchmidtNorm_petzTripartiteFactor_le_one_left hρAB hρBC hρB_left
  have hY1 := hilbertSchmidtNorm_petzTripartiteFactor_le_one_right hρAB hσBC hσB_eq
  have hXY := remark_3_1_petz_factor_diff_same_AB (ρBC := ρBC) hρAB hσBC hρB_left hσB_eq
  have hBC_hs : hilbertSchmidtNorm (CFC.sqrt ρBC - CFC.sqrt σBC) ≤ 2 * Real.sqrt δ := by
    refine (lemma_3_2_fidelity_sqrt_equiv hρBC hσBC).2.trans ?_
    gcongr
    linarith
  have hB_hs : hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB) ≤ 2 * Real.sqrt δ := by
    refine (lemma_3_2_fidelity_sqrt_equiv hρB hσB).2.trans ?_
    gcongr
    linarith
  calc hilbertSchmidtNorm (petzTripartiteState ρAB ρBC ρB - petzTripartiteState ρAB σBC σB)
      ≤ (petzTripartiteState ρAB ρBC ρB - petzTripartiteState ρAB σBC σB).traceNorm :=
        hilbertSchmidtNorm_le_traceNorm _
    _ ≤ (hilbertSchmidtNorm X + hilbertSchmidtNorm Y) * hilbertSchmidtNorm (X - Y) := hbd
    _ ≤ 2 * hilbertSchmidtNorm (X - Y) := by
        nlinarith [hilbertSchmidtNorm_nonneg (X - Y)]
    _ ≤ 2 * (2 * Real.sqrt δ + 2 * Real.sqrt δ) := by linarith
    _ = 8 * Real.sqrt δ := by ring

/-- Counterexample showing that Corollary 6.1 (`main.tex` L1192–1196) fails without the tacit
marginal consistency condition `ρ_B = Tr_C(ρ_{BC})`: on `Fin 1 × Fin 2 × Fin 1`, taking
`ρ_{AB} = I₂ / 2`, `ρ_{BC} = σ_{BC} = |0⟩⟨0|`, `ρ_B = Tr_A(ρ_{AB}) = I₂ / 2`, and
`σ_B = Tr_C(σ_{BC}) = |0⟩⟨0|`, we have `F(ρ_{BC}, σ_{BC}) = 1 ≥ 1 - 0`, while
`‖petzTripartiteState ρ_{AB} ρ_{BC} ρ_B - petzTripartiteState ρ_{AB} σ_{BC} σ_B‖₂ = 1 / 2 > 0`. -/
theorem cor_6_1_missing_marginal_counterexample :
    ∃ (ρAB : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ)
      (ρBC σBC : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ)
      (ρB σB : Matrix (Fin 2) (Fin 2) ℂ),
      IsDensityMatrix ρAB ∧ IsDensityMatrix ρBC ∧ IsDensityMatrix σBC ∧
      ρB = partialTraceLeft ρAB ∧ σB = partialTraceRight σBC ∧
      1 - (0 : ℝ) ≤ rootFidelity ρBC σBC ∧
      8 * Real.sqrt 0 <
        hilbertSchmidtNorm (petzTripartiteState ρAB ρBC ρB - petzTripartiteState ρAB σBC σB) := by
  let ρAB : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ :=
    Matrix.diagonal fun _ => (1 / 2 : ℂ)
  let ρBC : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
    Matrix.diagonal fun p => if p.1 = 0 then (1 : ℂ) else 0
  let ρB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun _ => (1 / 2 : ℂ)
  let σB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun b => if b = 0 then (1 : ℂ) else 0
  have hhalf_nn : (0 : ℂ) ≤ (1 / 2 : ℂ) :=
    Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  have hρAB : IsDensityMatrix ρAB := by
    refine ⟨Matrix.PosSemidef.diagonal fun _ => hhalf_nn, ?_⟩
    simp only [ρAB, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
    norm_num
  have hρBC : IsDensityMatrix ρBC := by
    refine ⟨Matrix.PosSemidef.diagonal fun p => by
      rcases p with ⟨b, c⟩; fin_cases b <;> simp, ?_⟩
    simp only [ρBC, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
    simp
  have hρB_eq : ρB = partialTraceLeft ρAB := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ρB, ρAB, partialTraceLeft_apply]
  have hσB_eq : σB = partialTraceRight ρBC := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σB, ρBC, partialTraceRight_apply]
  refine ⟨ρAB, ρBC, ρBC, ρB, σB, hρAB, hρBC, hρBC, hρB_eq, hσB_eq, ?_, ?_⟩
  · rw [rootFidelity_self hρBC, sub_zero]
  · have hsqrtBC : CFC.sqrt ρBC = ρBC := by
      have hsq : ρBC * ρBC = ρBC := by
        ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
        fin_cases b₁ <;> fin_cases c₁ <;> fin_cases b₂ <;> fin_cases c₂ <;>
          simp [ρBC, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      conv_lhs => rw [← hsq]
      exact CFC.sqrt_mul_self ρBC hρBC.posSemidef.nonneg
    have hρB_psd : ρB.PosSemidef := Matrix.PosSemidef.diagonal fun _ => hhalf_nn
    have hσB_psd : σB.PosSemidef := Matrix.PosSemidef.diagonal fun b => by fin_cases b <;> simp
    have hinvρB : matrixInvSqrt ρB = Matrix.diagonal fun _ => ((Real.sqrt 2 : ℝ) : ℂ) := by
      have hsqrtρB : CFC.sqrt ρB = Matrix.diagonal fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        have hD : (Matrix.diagonal fun _ : Fin 2 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)).PosSemidef :=
          Matrix.PosSemidef.diagonal fun _ =>
            Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (Real.sqrt_nonneg 2), rfl⟩
        have hDsq : (Matrix.diagonal fun _ : Fin 2 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (Matrix.diagonal fun _ : Fin 2 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = ρB := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          funext i
          norm_cast
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
          norm_num
        rw [← hDsq]
        exact CFC.sqrt_mul_self _ hD.nonneg
      have hpos : ρB.PosDef := Matrix.PosDef.diagonal fun _ =>
        Complex.pos_iff.mpr ⟨by norm_num, by norm_num⟩
      have hprod : matrixInvSqrt ρB * CFC.sqrt ρB = 1 := by
        rw [matrixInvSqrt_mul_sqrt hρB_psd, supportProj_eq_one_of_posDef hpos]
      have hinv : CFC.sqrt ρB * Matrix.diagonal (fun _ : Fin 2 => ((Real.sqrt 2 : ℝ) : ℂ)) = 1 := by
        rw [hsqrtρB, Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases h : i = j
        · subst h
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          norm_cast
          exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
        · simp [h]
      calc matrixInvSqrt ρB
          = matrixInvSqrt ρB * 1 := (Matrix.mul_one _).symm
        _ = matrixInvSqrt ρB * (CFC.sqrt ρB *
              Matrix.diagonal fun _ : Fin 2 => ((Real.sqrt 2 : ℝ) : ℂ)) := by rw [← hinv]
        _ = (matrixInvSqrt ρB * CFC.sqrt ρB) *
              Matrix.diagonal fun _ : Fin 2 => ((Real.sqrt 2 : ℝ) : ℂ) := by rw [Matrix.mul_assoc]
        _ = Matrix.diagonal fun _ : Fin 2 => ((Real.sqrt 2 : ℝ) : ℂ) := by
            rw [hprod, Matrix.one_mul]
    have hinvσB : matrixInvSqrt σB = σB := by
      have hsq : σB * σB = σB := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [σB, Matrix.mul_apply, Fin.sum_univ_two]
      have h1 : ∀ k : Fin 2,
          invSqrtFn (hσB_psd.isHermitian.eigenvalues k) = hσB_psd.isHermitian.eigenvalues k := by
        intro k
        have hv := hσB_psd.isHermitian.mulVec_eigenvectorBasis k
        have hv2 : σB *ᵥ (σB *ᵥ (hσB_psd.isHermitian.eigenvectorBasis k).ofLp) =
            σB *ᵥ (hσB_psd.isHermitian.eigenvectorBasis k).ofLp := by
          rw [Matrix.mulVec_mulVec, hsq]
        rw [hv, Matrix.mulVec_smul, hv, smul_smul] at hv2
        have hv_ne : (hσB_psd.isHermitian.eigenvectorBasis k).ofLp ≠ 0 := by
          intro h0
          have hn := hσB_psd.isHermitian.eigenvectorBasis.orthonormal.1 k
          have h0' : hσB_psd.isHermitian.eigenvectorBasis k = 0 := by ext i; exact congrFun h0 i
          rw [h0', norm_zero] at hn
          norm_num at hn
        have hsub : (hσB_psd.isHermitian.eigenvalues k * hσB_psd.isHermitian.eigenvalues k -
            hσB_psd.isHermitian.eigenvalues k) •
            (hσB_psd.isHermitian.eigenvectorBasis k).ofLp = 0 := by
          rw [sub_smul, sub_eq_zero]; exact hv2
        have hscalar : hσB_psd.isHermitian.eigenvalues k *
            (hσB_psd.isHermitian.eigenvalues k - 1) = 0 := by
          have := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
          linarith
        rcases mul_eq_zero.mp hscalar with h0 | h1'
        · rw [h0, invSqrtFn_of_nonpos le_rfl]
        · have hk1 : hσB_psd.isHermitian.eigenvalues k = 1 := by linarith
          rw [hk1, invSqrtFn_of_pos zero_lt_one, Real.sqrt_one, inv_one]
      have hsp := matrixInvSqrt_spectral hσB_psd.isHermitian
      have hσsp := hσB_psd.isHermitian.spectral_theorem
      rw [hsp]
      have hdiag : (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘
          fun i => invSqrtFn (hσB_psd.isHermitian.eigenvalues i))) =
          Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hσB_psd.isHermitian.eigenvalues) := by
        congr 1; funext k
        simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, h1 k]
      rw [hdiag]
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hσsp.symm
    have hdiff_entry :
        (petzTripartiteState ρAB ρBC ρB - petzTripartiteState ρAB ρBC σB) (0, 0, 0) (0, 0, 0) =
          (1 / 2 : ℂ) := by
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        norm_cast; exact Real.mul_self_sqrt (by norm_num)
      have hcalc : (petzTripartiteState ρAB ρBC ρB - petzTripartiteState ρAB ρBC σB)
          (0, 0, 0) (0, 0, 0) =
          (1 / 2 : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) - (1 / 2 : ℂ) := by
        rw [Matrix.sub_apply, petzTripartiteState_eq, petzTripartiteState_eq, hsqrtBC, hinvρB,
          hinvσB]
        simp [Matrix.mul_apply, Fintype.sum_prod_type, liftBC_apply, liftB_apply, liftAB_apply,
          Fin.sum_univ_two, ρAB, ρBC, σB, Matrix.diagonal_apply]
        ring
      rw [hcalc, h2]
      norm_num
    have hpos : (1 / 2 : ℝ) ≤
        hilbertSchmidtNorm (petzTripartiteState ρAB ρBC ρB - petzTripartiteState ρAB ρBC σB) := by
      have hsq : (1 / 2 : ℝ) ^ 2 ≤
          hilbertSchmidtNorm (petzTripartiteState ρAB ρBC ρB -
            petzTripartiteState ρAB ρBC σB) ^ 2 := by
        rw [hilbertSchmidtNorm_sq_eq_sum]
        have hmem : (0, 0, 0) ∈ (Finset.univ : Finset (Fin 1 × Fin 2 × Fin 1)) := Finset.mem_univ _
        have h1 : ‖(petzTripartiteState ρAB ρBC ρB - petzTripartiteState ρAB ρBC σB)
            (0, 0, 0) (0, 0, 0)‖ ^ 2 ≤
            ∑ j : Fin 1 × Fin 2 × Fin 1,
              ‖(petzTripartiteState ρAB ρBC ρB - petzTripartiteState ρAB ρBC σB) (0, 0, 0) j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j => ‖(petzTripartiteState ρAB ρBC ρB -
            petzTripartiteState ρAB ρBC σB) (0, 0, 0) j‖ ^ 2) (fun j _ => sq_nonneg _) hmem
        have h2 : (∑ j : Fin 1 × Fin 2 × Fin 1,
              ‖(petzTripartiteState ρAB ρBC ρB - petzTripartiteState ρAB ρBC σB) (0, 0, 0) j‖ ^ 2) ≤
            ∑ i : Fin 1 × Fin 2 × Fin 1, ∑ j : Fin 1 × Fin 2 × Fin 1,
              ‖(petzTripartiteState ρAB ρBC ρB - petzTripartiteState ρAB ρBC σB) i j‖ ^ 2 :=
          Finset.single_le_sum (f := fun i => ∑ j : Fin 1 × Fin 2 × Fin 1,
            ‖(petzTripartiteState ρAB ρBC ρB - petzTripartiteState ρAB ρBC σB) i j‖ ^ 2)
            (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) hmem
        have hnorm : ‖(petzTripartiteState ρAB ρBC ρB - petzTripartiteState ρAB ρBC σB)
            (0, 0, 0) (0, 0, 0)‖ = 1 / 2 := by
          rw [hdiff_entry]; norm_num
        linarith [h1.trans h2, show ‖(petzTripartiteState ρAB ρBC ρB -
            petzTripartiteState ρAB ρBC σB) (0, 0, 0) (0, 0, 0)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 by
              rw [hnorm]]
      nlinarith [hilbertSchmidtNorm_nonneg (petzTripartiteState ρAB ρBC ρB -
        petzTripartiteState ρAB ρBC σB)]
    rw [Real.sqrt_zero, mul_zero]
    linarith

end TripartiteContinuity

end Papers.arxiv_2209_02240
