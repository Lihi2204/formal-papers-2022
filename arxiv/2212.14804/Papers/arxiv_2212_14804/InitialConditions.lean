module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Šindelka, Pavel Stránský, Pavel
   Cejnar, "Equations of motion governing the dynamics of the exceptional points of
   parameterically dependent nonhermitian Hamiltonians", arXiv:2212.14804 (v1),
   https://arxiv.org/abs/2212.14804, DOI: https://doi.org/10.1088/1751-8121/acc0ea. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14804.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A: Initial Conditions for the Exceptional Point Equations of Motion

Formalization of Appendix A ("Initial conditions for the EOM") of Šindelka, Stránský, and Cejnar
(2022), `arXiv:2212.14804v1`: the exact $2 \times 2$ complex symmetric diagonalization criterion,
the initial `BinaryEPBasis` construction at a Hermitian binary crossing multiplet, sign-flip
conjugation and velocity consistency, and the Case-1 indexing erratum and sharp repair.

## Main declarations

* `Papers.arxiv_2212_14804.symm2x2`,
  `Papers.arxiv_2212_14804.exists_cOrthonormal_eigenbasis_symm2x2`
* `Papers.arxiv_2212_14804.InitialCrossingData`, `Papers.arxiv_2212_14804.initialEPBasis`,
  `Papers.arxiv_2212_14804.initialEPBasis_decoupled`,
  `Papers.arxiv_2212_14804.exists_initialEPBasis_decoupled`
* `Papers.arxiv_2212_14804.initialVelocity_conj`,
  `Papers.arxiv_2212_14804.initialVelocity_consistency_iff`
* `Papers.arxiv_2212_14804.erratum_appendixA_deg_lhs_out_of_bounds`,
  `Papers.arxiv_2212_14804.erratum_appendixA_deg_lhs_collision`,
  `Papers.arxiv_2212_14804.erratum_appendixA_deg_lhs_iff_eq`

## Source correspondence & errata

* `jpa-paper.tex:943-1174` (Appendix A) and `jpa-paper.tex:738-754` (complex-conjugate curves).
* Case-1 indexing erratum at `jpa-paper.tex:1094,1099,1112,1133,1135` proved below under standard
  Lean axioms.
-/

public section

namespace Papers.arxiv_2212_14804

open scoped Matrix

/-! ### 2×2 Complex Symmetric Diagonalization -/

section Symm2x2

private lemma exists_sq_eq_complex (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  set r : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
  have habs_le : |z.re| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hplus : 0 ≤ (r + z.re) / 2 := by linarith [neg_abs_le z.re]
  have hminus : 0 ≤ (r - z.re) / 2 := by linarith [le_abs_self z.re]
  set x : ℝ := Real.sqrt ((r + z.re) / 2)
  set sgn : ℝ := if 0 ≤ z.im then 1 else -1
  set y : ℝ := sgn * Real.sqrt ((r - z.re) / 2)
  refine ⟨⟨x, y⟩, ?_⟩
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hx_sq : x ^ 2 = (r + z.re) / 2 := Real.sq_sqrt hplus
  have hy_sq : y ^ 2 = (r - z.re) / 2 := by
    dsimp [y]; rw [mul_pow, hsgn_sq, one_mul, Real.sq_sqrt hminus]
  have hxy : 2 * x * y = z.im := by
    have hprod : ((r + z.re) / 2) * ((r - z.re) / 2) = (z.im / 2) ^ 2 := by
      have : (r + z.re) * (r - z.re) = z.im ^ 2 := by nlinarith [hr_sq]
      linarith
    have hsqrt : Real.sqrt ((r + z.re) / 2) * Real.sqrt ((r - z.re) / 2) = |z.im / 2| := by
      rw [← Real.sqrt_mul hplus, hprod, Real.sqrt_sq_eq_abs]
    have hcalc : 2 * x * y = 2 * sgn * |z.im / 2| := by dsimp [x, y]; rw [← hsqrt]; ring
    rw [hcalc]; dsimp [sgn]
    split_ifs with him
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  apply Complex.ext
  · simp only [sq, Complex.mul_re]; linarith [hx_sq, hy_sq]
  · simp only [sq, Complex.mul_im]; linarith [hxy]

/-- The $2 \times 2$ complex symmetric matrix $\begin{pmatrix} a & b \\ b & d \end{pmatrix}$. -/
def symm2x2 (a b d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, b; b, d]

theorem symm2x2_def (a b d : ℂ) : symm2x2 a b d = !![a, b; b, d] := by rw [symm2x2]

@[simp] theorem symm2x2_zero_zero (a b d : ℂ) : symm2x2 a b d 0 0 = a := by simp [symm2x2]
@[simp] theorem symm2x2_zero_one (a b d : ℂ) : symm2x2 a b d 0 1 = b := by simp [symm2x2]
@[simp] theorem symm2x2_one_zero (a b d : ℂ) : symm2x2 a b d 1 0 = b := by simp [symm2x2]
@[simp] theorem symm2x2_one_one (a b d : ℂ) : symm2x2 a b d 1 1 = d := by simp [symm2x2]

theorem isSymm_symm2x2 (a b d : ℂ) : (symm2x2 a b d).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

theorem symm2x2_mulVec (a b d : ℂ) (v : Fin 2 → ℂ) :
    symm2x2 a b d *ᵥ v = ![a * v 0 + b * v 1, b * v 0 + d * v 1] := by
  ext i; fin_cases i <;> simp [symm2x2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Every $c$-orthonormal pair in $\mathbb{C}^2$ satisfies closure
$|w_1)(w_1| + |w_2)(w_2| = I_2$. -/
theorem closure_of_cOrthonormal_fin2 {w₁ w₂ : Fin 2 → ℂ}
    (h1 : w₁ ⬝ᵥ w₁ = 1) (h2 : w₂ ⬝ᵥ w₂ = 1) (h12 : w₁ ⬝ᵥ w₂ = 0) :
    Matrix.vecMulVec w₁ w₁ + Matrix.vecMulVec w₂ w₂ = 1 := by
  set x := w₁ 0; set y := w₂ 0; set z := w₁ 1; set w := w₂ 1
  have hx : x ^ 2 + z ^ 2 = 1 := by simpa [dotProduct, Fin.sum_univ_two, sq] using h1
  have hy : y ^ 2 + w ^ 2 = 1 := by simpa [dotProduct, Fin.sum_univ_two, sq] using h2
  have hxy : x * y + z * w = 0 := by simpa [dotProduct, Fin.sum_univ_two] using h12
  set ε : ℂ := x * w - y * z
  have hε2 : ε ^ 2 = 1 := by
    have : ε ^ 2 = (x ^ 2 + z ^ 2) * (y ^ 2 + w ^ 2) - (x * y + z * w) ^ 2 := by dsimp [ε]; ring
    rw [this, hx, hy, hxy]; ring
  have hw : w = ε * x := by
    have h0 : (x ^ 2 + z ^ 2) * w - x * ε - z * (x * y + z * w) = 0 := by dsimp [ε]; ring
    rw [hx, hxy] at h0; linear_combination h0
  have hy_eq : y = -(ε * z) := by
    have h0 : (x ^ 2 + z ^ 2) * y + z * ε - x * (x * y + z * w) = 0 := by dsimp [ε]; ring
    rw [hx, hxy] at h0; linear_combination h0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.one_apply, ↓reduceIte]
  · change x * x + y * y = 1; rw [hy_eq]; linear_combination hx + z ^ 2 * hε2
  · change x * z + y * w = 0; rw [hy_eq, hw]; linear_combination -(x * z * hε2)
  · change z * x + w * y = 0; rw [hy_eq, hw]; linear_combination -(x * z * hε2)
  · change z * z + w * w = 1; rw [hw]; linear_combination hx + x ^ 2 * hε2

/-- Exact diagonalizability criterion for a $2 \times 2$ complex symmetric matrix:
`symm2x2 a b d` admits a $c$-orthonormal eigenbasis satisfying closure and decoupling
iff $(a - d)^2 + 4 b^2 \ne 0 \lor b = 0$ (Eq. `V-matrix-2-by-2` and footnote, lines 1116–1124). -/
theorem exists_cOrthonormal_eigenbasis_symm2x2 (a b d : ℂ) :
    (∃ (w₁ w₂ : Fin 2 → ℂ) (μ₁ μ₂ : ℂ),
      symm2x2 a b d *ᵥ w₁ = μ₁ • w₁ ∧ symm2x2 a b d *ᵥ w₂ = μ₂ • w₂ ∧
      w₁ ⬝ᵥ w₁ = 1 ∧ w₂ ⬝ᵥ w₂ = 1 ∧ w₁ ⬝ᵥ w₂ = 0 ∧
      Matrix.vecMulVec w₁ w₁ + Matrix.vecMulVec w₂ w₂ = 1 ∧
      w₁ ⬝ᵥ (symm2x2 a b d *ᵥ w₂) = 0) ↔
    (a - d) ^ 2 + 4 * b ^ 2 ≠ 0 ∨ b = 0 := by
  constructor
  · rintro ⟨w₁, _, μ₁, _, hmul₁, _, hnorm₁, _, _, _, _⟩
    by_contra h; push Not at h; rcases h with ⟨hdisc, hb⟩
    set x := w₁ 0; set y := w₁ 1
    have hx0 : a * x + b * y = μ₁ * x := by simpa [symm2x2_mulVec, x, y] using congrFun hmul₁ 0
    have hx1 : b * x + d * y = μ₁ * y := by simpa [symm2x2_mulVec, x, y] using congrFun hmul₁ 1
    have hxy1 : x ^ 2 + y ^ 2 = 1 := by simpa [dotProduct, Fin.sum_univ_two, sq, x, y] using hnorm₁
    have hdet : (a - μ₁) * (d - μ₁) - b ^ 2 = 0 := by
      have hdx : ((a - μ₁) * (d - μ₁) - b ^ 2) * x = 0 := by
        linear_combination (d - μ₁) * hx0 - b * hx1
      have hdy : ((a - μ₁) * (d - μ₁) - b ^ 2) * y = 0 := by
        linear_combination (a - μ₁) * hx1 - b * hx0
      have hsq : ((a - μ₁) * (d - μ₁) - b ^ 2) * (x ^ 2 + y ^ 2) = 0 := by
        linear_combination x * hdx + y * hdy
      rwa [hxy1, mul_one] at hsq
    have hmu0 : 2 * μ₁ = a + d :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination 4 * hdet + hdisc))
    have hrel : (a - d) * x + 2 * b * y = 0 := by linear_combination 2 * hx0 + x * hmu0
    have h4b : 4 * b ^ 2 * (x ^ 2 + y ^ 2) = 0 := by
      linear_combination x ^ 2 * hdisc + (2 * b * y - (a - d) * x) * hrel
    rw [hxy1, mul_one] at h4b
    exact hb (sq_eq_zero_iff.mp ((mul_eq_zero.mp h4b).resolve_left (by norm_num)))
  · intro h
    by_cases hb : b = 0
    · subst hb
      refine ⟨![1, 0], ![0, 1], a, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [symm2x2_mulVec]
      · ext i; fin_cases i <;> simp [symm2x2_mulVec]
      · simp [dotProduct, Fin.sum_univ_two]
      · simp [dotProduct, Fin.sum_univ_two]
      · simp [dotProduct, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;> simp
      · simp [symm2x2_mulVec, dotProduct, Fin.sum_univ_two]
    · have hdisc : (a - d) ^ 2 + 4 * b ^ 2 ≠ 0 := h.resolve_right hb
      obtain ⟨s, hs⟩ := exists_sq_eq_complex ((a - d) ^ 2 + 4 * b ^ 2)
      have hs0 : s ≠ 0 := fun h0 ↦ hdisc (by rw [← hs, h0]; norm_num)
      set u₁ : Fin 2 → ℂ := ![a - d + s, 2 * b]
      set u₂ : Fin 2 → ℂ := ![a - d - s, 2 * b]
      set μ₁ : ℂ := (a + d + s) / 2; set μ₂ : ℂ := (a + d - s) / 2
      have hu₁_dot : u₁ ⬝ᵥ u₁ = 2 * s * (s + (a - d)) := by
        simp only [u₁, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -hs
      have hu₂_dot : u₂ ⬝ᵥ u₂ = 2 * s * (s - (a - d)) := by
        simp only [u₂, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -hs
      have hu₁₂_dot : u₁ ⬝ᵥ u₂ = 0 := by
        simp only [u₁, u₂, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -hs
      have hprod_ne : (s + (a - d)) * (s - (a - d)) ≠ 0 := by
        rw [show (s + (a - d)) * (s - (a - d)) = 4 * b ^ 2 by linear_combination hs]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)
      have hne₁ : u₁ ⬝ᵥ u₁ ≠ 0 := by
        rw [hu₁_dot]
        exact mul_ne_zero (mul_ne_zero two_ne_zero hs0) (left_ne_zero_of_mul hprod_ne)
      have hne₂ : u₂ ⬝ᵥ u₂ ≠ 0 := by
        rw [hu₂_dot]
        exact mul_ne_zero (mul_ne_zero two_ne_zero hs0) (right_ne_zero_of_mul hprod_ne)
      obtain ⟨n₁, hn₁⟩ := exists_sq_eq_complex (u₁ ⬝ᵥ u₁)
      obtain ⟨n₂, hn₂⟩ := exists_sq_eq_complex (u₂ ⬝ᵥ u₂)
      have hn₁0 : n₁ ≠ 0 := fun h0 ↦ hne₁ (by rw [← hn₁, h0]; norm_num)
      have hn₂0 : n₂ ≠ 0 := fun h0 ↦ hne₂ (by rw [← hn₂, h0]; norm_num)
      have hmul_u₁ : symm2x2 a b d *ᵥ u₁ = μ₁ • u₁ := by
        rw [symm2x2_mulVec]; ext i; fin_cases i
        · simp only [u₁, μ₁, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.smul_apply, smul_eq_mul]; linear_combination -(1 / 2 : ℂ) * hs
        · simp only [u₁, μ₁, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.smul_apply, smul_eq_mul]; ring
      have hmul_u₂ : symm2x2 a b d *ᵥ u₂ = μ₂ • u₂ := by
        rw [symm2x2_mulVec]; ext i; fin_cases i
        · simp only [u₂, μ₂, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.smul_apply, smul_eq_mul]; linear_combination -(1 / 2 : ℂ) * hs
        · simp only [u₂, μ₂, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.smul_apply, smul_eq_mul]; ring
      set w₁ : Fin 2 → ℂ := n₁⁻¹ • u₁; set w₂ : Fin 2 → ℂ := n₂⁻¹ • u₂
      have hmul₁ : symm2x2 a b d *ᵥ w₁ = μ₁ • w₁ := by
        dsimp [w₁]; rw [Matrix.mulVec_smul, hmul_u₁, smul_comm]
      have hmul₂ : symm2x2 a b d *ᵥ w₂ = μ₂ • w₂ := by
        dsimp [w₂]; rw [Matrix.mulVec_smul, hmul_u₂, smul_comm]
      have hw₁ : w₁ ⬝ᵥ w₁ = 1 := by
        dsimp [w₁]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hn₁]
        field_simp [hn₁0]
      have hw₂ : w₂ ⬝ᵥ w₂ = 1 := by
        dsimp [w₂]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hn₂]
        field_simp [hn₂0]
      have hw₁₂ : w₁ ⬝ᵥ w₂ = 0 := by
        dsimp [w₁, w₂]; rw [smul_dotProduct, dotProduct_smul, hu₁₂_dot, smul_zero, smul_zero]
      refine ⟨w₁, w₂, μ₁, μ₂, hmul₁, hmul₂, hw₁, hw₂, hw₁₂,
        closure_of_cOrthonormal_fin2 hw₁ hw₂ hw₁₂, ?_⟩
      rw [hmul₂, dotProduct_smul, hw₁₂, smul_zero]

end Symm2x2

/-! ### Appendix A Initial Conditions Construction -/

section InitialCrossing

/-- Spectral data of a real symmetric starting Hamiltonian
$\hat{H}(\lambda_{\mathrm{in}}, \delta_{\mathrm{in}})$ possessing $M_{\mathrm{in}}$ simple binary
crossings (Eq. `binary-degeneracies`), of which the first $M$ form the tracked EP cluster. -/
structure InitialCrossingData {N M M_in : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) where
  /-- At least one binary EP in the cluster ($1 \le M$). -/
  hM : 1 ≤ M
  /-- The cluster is a subset of the $M_{\mathrm{in}}$ crossings ($M \le M_{\mathrm{in}}$). -/
  hM_le : M ≤ M_in
  /-- Total crossing states fit inside the Hilbert space ($2 M_{\mathrm{in}} \le N$). -/
  hM_in : 2 * M_in ≤ N
  /-- Real eigenvalues $E_r(\lambda_{\mathrm{in}}, \delta_{\mathrm{in}})$ (0-indexed). -/
  eigs : Fin N → ℝ
  /-- Real orthonormal eigenvectors $|v_r(\lambda_{\mathrm{in}}, \delta_{\mathrm{in}})\rangle$. -/
  vecs : Fin N → Fin N → ℝ
  /-- Eigenvalue equation $\hat{H} |v_r\rangle = E_r |v_r\rangle$ in $\mathbb{C}^N$. -/
  mulVec_vecs :
    ∀ r, H *ᵥ (fun i ↦ (vecs r i : ℂ)) = (eigs r : ℂ) • (fun i ↦ (vecs r i : ℂ))
  /-- Real orthonormality $\langle v_r | v_s \rangle = \delta_{rs}$. -/
  dot_vecs : ∀ r s, vecs r ⬝ᵥ vecs s = if r = s then 1 else 0
  /-- Completeness $\sum_r |v_r\rangle\langle v_r| = \hat{1}$. -/
  closure_vecs : ∑ r, Matrix.vecMulVec (vecs r) (vecs r) = 1
  /-- Binary degeneracies $E_{2\kappa} = E_{2\kappa+1}$ for $\kappa < M_{\mathrm{in}}$. -/
  deg_pairs : ∀ κ : Fin M_in, eigs ⟨2 * κ.1, by omega⟩ = eigs ⟨2 * κ.1 + 1, by omega⟩

namespace InitialCrossingData

variable {N M M_in : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}

/-- Complex-cast real eigenvector $|v_r(\lambda_{\mathrm{in}}, \delta_{\mathrm{in}})\rangle$. -/
def vecC (D : InitialCrossingData (N := N) (M := M) (M_in := M_in) H) (r : Fin N) : Fin N → ℂ :=
  fun i ↦ (D.vecs r i : ℂ)

@[simp]
theorem vecC_apply (D : InitialCrossingData (N := N) (M := M) (M_in := M_in) H) (r i : Fin N) :
    D.vecC r i = (D.vecs r i : ℂ) := by rw [vecC]

theorem hM_dim (D : InitialCrossingData (N := N) (M := M) (M_in := M_in) H) : 2 * M ≤ N := by
  have := D.hM_le; have := D.hM_in; omega

theorem mulVec_vecC (D : InitialCrossingData (N := N) (M := M) (M_in := M_in) H) (r : Fin N) :
    H *ᵥ D.vecC r = (D.eigs r : ℂ) • D.vecC r := D.mulVec_vecs r

theorem dot_vecC (D : InitialCrossingData (N := N) (M := M) (M_in := M_in) H) (r s : Fin N) :
    D.vecC r ⬝ᵥ D.vecC s = if r = s then 1 else 0 := by
  have hcast : D.vecC r ⬝ᵥ D.vecC s = ((D.vecs r ⬝ᵥ D.vecs s : ℝ) : ℂ) := by
    simp [vecC, dotProduct]
  rw [hcast, D.dot_vecs r s]; split_ifs <;> simp

theorem closure_vecC (D : InitialCrossingData (N := N) (M := M) (M_in := M_in) H) :
    ∑ r : Fin N, Matrix.vecMulVec (D.vecC r) (D.vecC r) = 1 := by
  ext i j
  have hij := congrFun (congrFun D.closure_vecs i) j
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply] at hij ⊢
  have hcast : (∑ r : Fin N, D.vecC r i * D.vecC r j) =
      ((∑ r : Fin N, D.vecs r i * D.vecs r j : ℝ) : ℂ) := by simp [vecC]
  rw [hcast, hij]; split_ifs <;> simp

/-- The $2 \times 2$ projected matrix of `V` on the $p$-th excluded degenerate pair
(Eq. `V-matrix-2-by-2`). -/
def projectedV2x2 (D : InitialCrossingData (N := N) (M := M) (M_in := M_in) H)
    (V : Matrix (Fin N) (Fin N) ℂ) (p : Fin (M_in - M)) : Matrix (Fin 2) (Fin 2) ℂ :=
  let v₁ := D.vecC ⟨2 * (M + p.1), by have := D.hM_le; have := D.hM_in; omega⟩
  let v₂ := D.vecC ⟨2 * (M + p.1) + 1, by have := D.hM_le; have := D.hM_in; omega⟩
  !![v₁ ⬝ᵥ (V *ᵥ v₁), v₁ ⬝ᵥ (V *ᵥ v₂); v₂ ⬝ᵥ (V *ᵥ v₁), v₂ ⬝ᵥ (V *ᵥ v₂)]

/-- When `V` is complex symmetric, `D.projectedV2x2 V p` equals a `symm2x2` matrix. -/
theorem projectedV2x2_eq_symm2x2 (D : InitialCrossingData (N := N) (M := M) (M_in := M_in) H)
    {V : Matrix (Fin N) (Fin N) ℂ} (hV : V.IsSymm) (p : Fin (M_in - M)) :
    D.projectedV2x2 V p =
      symm2x2
        (D.vecC ⟨2 * (M + p.1), by have := D.hM_le; have := D.hM_in; omega⟩ ⬝ᵥ
          (V *ᵥ D.vecC ⟨2 * (M + p.1), by have := D.hM_le; have := D.hM_in; omega⟩))
        (D.vecC ⟨2 * (M + p.1), by have := D.hM_le; have := D.hM_in; omega⟩ ⬝ᵥ
          (V *ᵥ D.vecC ⟨2 * (M + p.1) + 1, by have := D.hM_le; have := D.hM_in; omega⟩))
        (D.vecC ⟨2 * (M + p.1) + 1, by have := D.hM_le; have := D.hM_in; omega⟩ ⬝ᵥ
          (V *ᵥ D.vecC ⟨2 * (M + p.1) + 1, by have := D.hM_le; have := D.hM_in; omega⟩)) := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [projectedV2x2, symm2x2]
  · simp [projectedV2x2, symm2x2]
  · simp only [projectedV2x2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    exact hV.dotProduct_mulVec_comm
  · simp [projectedV2x2, symm2x2]

end InitialCrossingData

private lemma inv_sqrt_two_sq : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
  have hrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := fun h0 ↦
    (two_ne_zero : (2 : ℂ) ≠ 0) (by simpa [h0] using hrt2.symm)
  field_simp [hne]; exact hrt2.symm

private lemma sign_I_sq {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    (σ * Complex.I) * (σ * Complex.I) = -1 := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  linear_combination Complex.I ^ 2 * hσ2 + Complex.I_sq

private lemma dot_vecC_lincomb_same {N M M_in : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (D : InitialCrossingData (N := N) (M := M) (M_in := M_in) H)
    {r₁ r₂ : Fin N} (hne : r₁ ≠ r₂) (a b c d : ℂ) :
    (a • D.vecC r₁ + b • D.vecC r₂) ⬝ᵥ (c • D.vecC r₁ + d • D.vecC r₂) = a * c + b * d := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, D.dot_vecC, D.dot_vecC, D.dot_vecC, D.dot_vecC]
  simp [hne, hne.symm]

private lemma dot_vecC_lincomb_disjoint {N M M_in : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (D : InitialCrossingData (N := N) (M := M) (M_in := M_in) H)
    {r₁ r₂ s₁ s₂ : Fin N} (h11 : r₁ ≠ s₁) (h12 : r₁ ≠ s₂) (h21 : r₂ ≠ s₁) (h22 : r₂ ≠ s₂)
    (a b c d : ℂ) :
    (a • D.vecC r₁ + b • D.vecC r₂) ⬝ᵥ (c • D.vecC s₁ + d • D.vecC s₂) = 0 := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, D.dot_vecC, D.dot_vecC, D.dot_vecC, D.dot_vecC]
  simp [h11, h12, h21, h22]

private lemma sum_fin_split {α : Type*} [AddCommMonoid α] {n a b : ℕ} (h : a + b = n)
    (f : Fin n → α) :
    ∑ i : Fin n, f i =
      (∑ i : Fin a, f ⟨i.1, by omega⟩) + ∑ j : Fin b, f ⟨a + j.1, by omega⟩ := by
  subst h; rw [Fin.sum_univ_add]; rfl

private lemma sum_fin_pairs {α : Type*} [AddCommMonoid α] (k : ℕ) (f : Fin (2 * k) → α) :
    ∑ i : Fin (2 * k), f i =
      ∑ p : Fin k, (f ⟨2 * p.1, by omega⟩ + f ⟨2 * p.1 + 1, by omega⟩) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_fin_split (show 2 * k + 2 = 2 * (k + 1) by omega), ih]
    have h2 : ∑ j : Fin 2, f ⟨2 * k + j.1, by omega⟩ =
        f ⟨2 * k, by omega⟩ + f ⟨2 * k + 1, by omega⟩ := by simp [Fin.sum_univ_two]
    rw [h2, Fin.sum_univ_castSucc]; rfl

private lemma ep_pair_closure {N : ℕ} (v₁ v₂ : Fin N → ℂ) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) :
    let c := (1 / (Real.sqrt 2 : ℂ)) • (v₁ + (σ * Complex.I) • v₂)
    let b := (1 / (Real.sqrt 2 : ℂ)) • (v₁ - (σ * Complex.I) • v₂)
    Matrix.vecMulVec c b + Matrix.vecMulVec b c =
      Matrix.vecMulVec v₁ v₁ + Matrix.vecMulVec v₂ v₂ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    smul_eq_mul]
  calc
    1 / ↑(Real.sqrt 2) * (v₁ i + σ * Complex.I * v₂ i) *
          (1 / ↑(Real.sqrt 2) * (v₁ j - σ * Complex.I * v₂ j)) +
        1 / ↑(Real.sqrt 2) * (v₁ i - σ * Complex.I * v₂ i) *
          (1 / ↑(Real.sqrt 2) * (v₁ j + σ * Complex.I * v₂ j))
      = (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) *
          (2 * (v₁ i * v₁ j) - 2 * ((σ * Complex.I) * (σ * Complex.I)) * (v₂ i * v₂ j)) := by ring
    _ = (1 / 2 : ℂ) * (2 * (v₁ i * v₁ j) - 2 * (-1) * (v₂ i * v₂ j)) := by
          rw [inv_sqrt_two_sq, sign_I_sq hσ]
    _ = v₁ i * v₁ j + v₂ i * v₂ j := by ring

private lemma deg_pair_closure {N : ℕ} (v₁ v₂ : Fin N → ℂ) {w₁ w₂ : Fin 2 → ℂ}
    (hw₁ : w₁ ⬝ᵥ w₁ = 1) (hw₂ : w₂ ⬝ᵥ w₂ = 1) (hw₁₂ : w₁ ⬝ᵥ w₂ = 0) :
    Matrix.vecMulVec (w₁ 0 • v₁ + w₁ 1 • v₂) (w₁ 0 • v₁ + w₁ 1 • v₂) +
        Matrix.vecMulVec (w₂ 0 • v₁ + w₂ 1 • v₂) (w₂ 0 • v₁ + w₂ 1 • v₂) =
      Matrix.vecMulVec v₁ v₁ + Matrix.vecMulVec v₂ v₂ := by
  have hcl := closure_of_cOrthonormal_fin2 hw₁ hw₂ hw₁₂
  have h00 : w₁ 0 * w₁ 0 + w₂ 0 * w₂ 0 = 1 := by
    simpa [Matrix.add_apply, Matrix.vecMulVec_apply] using congrFun (congrFun hcl 0) 0
  have h01 : w₁ 0 * w₁ 1 + w₂ 0 * w₂ 1 = 0 := by
    simpa [Matrix.add_apply, Matrix.vecMulVec_apply] using congrFun (congrFun hcl 0) 1
  have h11 : w₁ 1 * w₁ 1 + w₂ 1 * w₂ 1 = 1 := by
    simpa [Matrix.add_apply, Matrix.vecMulVec_apply] using congrFun (congrFun hcl 1) 1
  ext i j
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (v₁ i * v₁ j) * h00 + (v₁ i * v₂ j + v₂ i * v₁ j) * h01 +
    (v₂ i * v₂ j) * h11

private lemma dot_epComb_epComb {N M M_in : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (D : InitialCrossingData (N := N) (M := M) (M_in := M_in) H)
    (α β : Fin M → ℂ) (m m' : Fin M) :
    ((1 / (Real.sqrt 2 : ℂ)) •
        (D.vecC ⟨2 * m.1, by have := D.hM_dim; omega⟩ +
          α m • D.vecC ⟨2 * m.1 + 1, by have := D.hM_dim; omega⟩)) ⬝ᵥ
      ((1 / (Real.sqrt 2 : ℂ)) •
        (D.vecC ⟨2 * m'.1, by have := D.hM_dim; omega⟩ +
          β m' • D.vecC ⟨2 * m'.1 + 1, by have := D.hM_dim; omega⟩)) =
      if m = m' then (1 / 2 : ℂ) * (1 + α m * β m) else 0 := by
  have hM_dim := D.hM_dim
  rw [smul_dotProduct, dotProduct_smul]
  by_cases hm : m = m'
  · subst hm
    have h := dot_vecC_lincomb_same D (r₁ := ⟨2 * m.1, by omega⟩)
      (r₂ := ⟨2 * m.1 + 1, by omega⟩) (by simp [Fin.ext_iff]) 1 (α m) 1 (β m)
    simp only [one_smul, one_mul] at h
    rw [h]; simp only [↓reduceIte, smul_eq_mul]
    rw [← mul_assoc, inv_sqrt_two_sq]
  · have hmv : m.1 ≠ m'.1 := fun h ↦ hm (Fin.ext h)
    have h := dot_vecC_lincomb_disjoint D
      (r₁ := ⟨2 * m.1, by omega⟩) (r₂ := ⟨2 * m.1 + 1, by omega⟩)
      (s₁ := ⟨2 * m'.1, by omega⟩) (s₂ := ⟨2 * m'.1 + 1, by omega⟩)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) 1 (α m) 1 (β m')
    simp only [one_smul] at h
    rw [h, smul_zero, smul_zero]; simp only [hm, ↓reduceIte]

private lemma dot_ord_epComb {N M M_in : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (D : InitialCrossingData (N := N) (M := M) (M_in := M_in) H)
    (w₁ w₂ : Fin (M_in - M) → Fin 2 → ℂ) (α : ℂ) (j : Fin (N - 2 * M)) (m : Fin M) :
    (if hj : j.1 < N - 2 * M_in then D.vecC ⟨j.1 + 2 * M_in, by omega⟩
      else
        let k := j.1 - (N - 2 * M_in)
        let p : Fin (M_in - M) := ⟨k / 2, by have := D.hM_le; have := D.hM_in; omega⟩
        let w := if k % 2 = 0 then w₁ p else w₂ p
        w 0 • D.vecC ⟨2 * (M + p.1), by have := D.hM_le; have := D.hM_in; omega⟩ +
          w 1 • D.vecC ⟨2 * (M + p.1) + 1, by have := D.hM_le; have := D.hM_in; omega⟩) ⬝ᵥ
      ((1 / (Real.sqrt 2 : ℂ)) •
        (D.vecC ⟨2 * m.1, by have := D.hM_dim; omega⟩ +
          α • D.vecC ⟨2 * m.1 + 1, by have := D.hM_dim; omega⟩)) = 0 := by
  have hM_le := D.hM_le; have hM_in := D.hM_in
  split_ifs with hj
  · rw [dotProduct_smul, dotProduct_add, dotProduct_smul, D.dot_vecC, D.dot_vecC]
    have h1 : (⟨j.1 + 2 * M_in, by omega⟩ : Fin N) ≠ ⟨2 * m.1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have h2 : (⟨j.1 + 2 * M_in, by omega⟩ : Fin N) ≠ ⟨2 * m.1 + 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    simp [h1, h2]
  · rw [dotProduct_smul]
    set k := j.1 - (N - 2 * M_in)
    have h0 := dot_vecC_lincomb_disjoint D
      (r₁ := ⟨2 * (M + k / 2), by omega⟩) (r₂ := ⟨2 * (M + k / 2) + 1, by omega⟩)
      (s₁ := ⟨2 * m.1, by omega⟩) (s₂ := ⟨2 * m.1 + 1, by omega⟩)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      ((if k % 2 = 0 then w₁ ⟨k / 2, by omega⟩ else w₂ ⟨k / 2, by omega⟩) 0)
      ((if k % 2 = 0 then w₁ ⟨k / 2, by omega⟩ else w₂ ⟨k / 2, by omega⟩) 1) 1 α
    simpa [one_smul] using congrArg (fun x ↦ (1 / (Real.sqrt 2 : ℂ)) • x) h0

/-- Complete biorthogonal initial-condition basis `BinaryEPBasis` constructed in Appendix A
(Eqs. `IC-E-m-EP`, `IC-c-m-EP`, `IC-b-m-EP`, `IC-E-j-nondeg`, `IC-c-j-nondeg`, repaired
`IC-E-j-deg`, `IC-c-j-deg-1`, `IC-c-j-deg-2`, and `ICS-f-m`). -/
noncomputable def initialEPBasis {N M M_in : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (D : InitialCrossingData (N := N) (M := M) (M_in := M_in) H)
    (σ : Fin M → ℂ) (hσ : ∀ m, σ m = 1 ∨ σ m = -1)
    (w₁ w₂ : Fin (M_in - M) → Fin 2 → ℂ)
    (hw₁ : ∀ p, w₁ p ⬝ᵥ w₁ p = 1) (hw₂ : ∀ p, w₂ p ⬝ᵥ w₂ p = 1)
    (hw₁₂ : ∀ p, w₁ p ⬝ᵥ w₂ p = 0) :
    BinaryEPBasis (N := N) (M := M) H where
  hM := D.hM_dim
  eigsEP m := (D.eigs ⟨2 * m.1, by have := D.hM_dim; omega⟩ : ℂ)
  cEP m := (1 / (Real.sqrt 2 : ℂ)) •
    (D.vecC ⟨2 * m.1, by have := D.hM_dim; omega⟩ +
      (σ m * Complex.I) • D.vecC ⟨2 * m.1 + 1, by have := D.hM_dim; omega⟩)
  bEP m := (1 / (Real.sqrt 2 : ℂ)) •
    (D.vecC ⟨2 * m.1, by have := D.hM_dim; omega⟩ -
      (σ m * Complex.I) • D.vecC ⟨2 * m.1 + 1, by have := D.hM_dim; omega⟩)
  fEP _ := 0
  eigsOrd j :=
    if hj : j.1 < N - 2 * M_in then (D.eigs ⟨j.1 + 2 * M_in, by omega⟩ : ℂ)
    else (D.eigs ⟨2 * (M + (j.1 - (N - 2 * M_in)) / 2), by
      have := D.hM_le; have := D.hM_in; omega⟩ : ℂ)
  cOrd j :=
    if hj : j.1 < N - 2 * M_in then D.vecC ⟨j.1 + 2 * M_in, by omega⟩
    else
      let k := j.1 - (N - 2 * M_in)
      let p : Fin (M_in - M) := ⟨k / 2, by have := D.hM_le; have := D.hM_in; omega⟩
      let w := if k % 2 = 0 then w₁ p else w₂ p
      w 0 • D.vecC ⟨2 * (M + p.1), by have := D.hM_le; have := D.hM_in; omega⟩ +
        w 1 • D.vecC ⟨2 * (M + p.1) + 1, by have := D.hM_le; have := D.hM_in; omega⟩
  mulVec_cEP m := by
    have hdeg := D.deg_pairs ⟨m.1, by have := D.hM_le; omega⟩
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, D.mulVec_vecC, D.mulVec_vecC]
    change (1 / (Real.sqrt 2 : ℂ)) •
        ((D.eigs ⟨2 * m.1, _⟩ : ℂ) • D.vecC ⟨2 * m.1, _⟩ +
          (σ m * Complex.I) • ((D.eigs ⟨2 * m.1 + 1, _⟩ : ℂ) • D.vecC ⟨2 * m.1 + 1, _⟩)) = _
    rw [← hdeg, smul_comm (σ m * Complex.I), ← smul_add, smul_comm]
  mulVec_cOrd j := by
    split_ifs with hj
    · exact D.mulVec_vecC ⟨j.1 + 2 * M_in, by omega⟩
    · dsimp only
      set p : Fin (M_in - M) :=
        ⟨(j.1 - (N - 2 * M_in)) / 2, by have := D.hM_le; have := D.hM_in; omega⟩
      have hdeg := D.deg_pairs ⟨M + p.1, by have := D.hM_le; have := D.hM_in; omega⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, D.mulVec_vecC, D.mulVec_vecC]
      change _ • ((D.eigs ⟨2 * (M + p.1), _⟩ : ℂ) • D.vecC ⟨2 * (M + p.1), _⟩) +
          _ • ((D.eigs ⟨2 * (M + p.1) + 1, _⟩ : ℂ) • D.vecC ⟨2 * (M + p.1) + 1, _⟩) = _
      rw [← hdeg, smul_comm _ (D.eigs ⟨2 * (M + p.1), _⟩ : ℂ),
        smul_comm _ (D.eigs ⟨2 * (M + p.1), _⟩ : ℂ), ← smul_add]
  sub_smul_mulVec_bEP m := by
    have hdeg := D.deg_pairs ⟨m.1, by have := D.hM_le; omega⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, zero_smul,
      Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, D.mulVec_vecC, D.mulVec_vecC]
    change (1 / (Real.sqrt 2 : ℂ)) •
        ((D.eigs ⟨2 * m.1, _⟩ : ℂ) • D.vecC ⟨2 * m.1, _⟩ -
          (σ m * Complex.I) • ((D.eigs ⟨2 * m.1 + 1, _⟩ : ℂ) • D.vecC ⟨2 * m.1 + 1, _⟩)) - _ = 0
    rw [← hdeg, smul_comm (σ m * Complex.I), ← smul_sub, smul_comm, sub_self]
  dot_cOrd_cOrd j j' := by
    have hM_le := D.hM_le; have hM_in := D.hM_in
    by_cases hj : j.1 < N - 2 * M_in <;> by_cases hj' : j'.1 < N - 2 * M_in
    · simp only [hj, hj', ↓reduceDIte, D.dot_vecC]
      have hiff : (⟨j.1 + 2 * M_in, by omega⟩ : Fin N) = ⟨j'.1 + 2 * M_in, by omega⟩ ↔ j = j' := by
        simp [Fin.ext_iff]
      simp [hiff]
    · simp only [hj, hj', ↓reduceDIte]
      have hne : j ≠ j' := fun h ↦ hj' (h ▸ hj)
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, D.dot_vecC, D.dot_vecC]
      have h1 : (⟨j.1 + 2 * M_in, by omega⟩ : Fin N) ≠
          ⟨2 * (M + (j'.1 - (N - 2 * M_in)) / 2), by omega⟩ := by simp [Fin.ext_iff]; omega
      have h2 : (⟨j.1 + 2 * M_in, by omega⟩ : Fin N) ≠
          ⟨2 * (M + (j'.1 - (N - 2 * M_in)) / 2) + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
      simp [hne, h1, h2]
    · simp only [hj, hj', ↓reduceDIte]
      have hne : j ≠ j' := fun h ↦ hj (h ▸ hj')
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, D.dot_vecC, D.dot_vecC]
      have h1 : (⟨2 * (M + (j.1 - (N - 2 * M_in)) / 2), by omega⟩ : Fin N) ≠
          ⟨j'.1 + 2 * M_in, by omega⟩ := by simp [Fin.ext_iff]; omega
      have h2 : (⟨2 * (M + (j.1 - (N - 2 * M_in)) / 2) + 1, by omega⟩ : Fin N) ≠
          ⟨j'.1 + 2 * M_in, by omega⟩ := by simp [Fin.ext_iff]; omega
      simp [hne, h1, h2]
    · simp only [hj, hj', ↓reduceDIte]
      set k := j.1 - (N - 2 * M_in); set k' := j'.1 - (N - 2 * M_in)
      set p : Fin (M_in - M) := ⟨k / 2, by omega⟩
      set p' : Fin (M_in - M) := ⟨k' / 2, by omega⟩
      change ((if k % 2 = 0 then w₁ p else w₂ p) 0 • D.vecC ⟨2 * (M + p.1), _⟩ +
            (if k % 2 = 0 then w₁ p else w₂ p) 1 • D.vecC ⟨2 * (M + p.1) + 1, _⟩) ⬝ᵥ
          ((if k' % 2 = 0 then w₁ p' else w₂ p') 0 • D.vecC ⟨2 * (M + p'.1), _⟩ +
            (if k' % 2 = 0 then w₁ p' else w₂ p') 1 • D.vecC ⟨2 * (M + p'.1) + 1, _⟩) = _
      by_cases hp : p = p'
      · have hpv : p.1 = p'.1 := congrArg Fin.val hp
        have hidx0 : (⟨2 * (M + p'.1), by omega⟩ : Fin N) = ⟨2 * (M + p.1), by omega⟩ := by
          simp [hpv]
        have hidx1 : (⟨2 * (M + p'.1) + 1, by omega⟩ : Fin N) = ⟨2 * (M + p.1) + 1, by omega⟩ := by
          simp [hpv]
        rw [hidx0, hidx1, dot_vecC_lincomb_same D (by simp [Fin.ext_iff]), hp]
        have hdot : ∀ u v : Fin 2 → ℂ, u 0 * v 0 + u 1 * v 1 = u ⬝ᵥ v := fun u v ↦ by
          simp [dotProduct, Fin.sum_univ_two]
        rw [hdot]
        by_cases hk : k % 2 = 0 <;> by_cases hk' : k' % 2 = 0
        · have heq : j = j' := Fin.ext (by dsimp [p, p', k, k'] at hpv; omega)
          simp [hk, hk', heq, hw₁ p']
        · have hne : j ≠ j' := fun h ↦ hk' (by have := congrArg Fin.val h; dsimp [k, k']; omega)
          simp [hk, hk', hne, hw₁₂ p']
        · have hne : j ≠ j' := fun h ↦ hk (by have := congrArg Fin.val h; dsimp [k, k']; omega)
          simp [hk, hk', hne, dotProduct_comm, hw₁₂ p']
        · have heq : j = j' := Fin.ext (by dsimp [p, p', k, k'] at hpv; omega)
          simp [hk, hk', heq, hw₂ p']
      · have hne : j ≠ j' := by
          intro h; apply hp; exact Fin.ext (by subst h; rfl)
        have hpv : p.1 ≠ p'.1 := fun h ↦ hp (Fin.ext h)
        simp only [hne, ↓reduceIte]
        exact dot_vecC_lincomb_disjoint D
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) _ _ _ _
  dot_cOrd_cEP j m := dot_ord_epComb D w₁ w₂ (σ m * Complex.I) j m
  dot_cOrd_bEP j m := by
    rw [sub_eq_add_neg, ← neg_smul]
    exact dot_ord_epComb D w₁ w₂ (-(σ m * Complex.I)) j m
  dot_cEP_cEP m m' := by
    rw [dot_epComb_epComb D (fun k ↦ σ k * Complex.I) (fun k ↦ σ k * Complex.I) m m']
    split_ifs with hm
    · rw [sign_I_sq (hσ m)]; ring
    · rfl
  dot_cEP_bEP m m' := by
    rw [sub_eq_add_neg, ← neg_smul,
      dot_epComb_epComb D (fun k ↦ σ k * Complex.I) (fun k ↦ -(σ k * Complex.I)) m m']
    split_ifs with hm
    · rw [mul_neg, sign_I_sq (hσ m)]; ring
    · rfl
  dot_bEP_bEP m m' := by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul,
      dot_epComb_epComb D (fun k ↦ -(σ k * Complex.I)) (fun k ↦ -(σ k * Complex.I)) m m']
    split_ifs with hm
    · rw [neg_mul_neg, sign_I_sq (hσ m)]; ring
    · rfl
  closure := by
    have hM_le := D.hM_le; have hM_in := D.hM_in
    let P : Fin N → Matrix (Fin N) (Fin N) ℂ := fun r ↦ Matrix.vecMulVec (D.vecC r) (D.vecC r)
    let ordVec : Fin (N - 2 * M) → Fin N → ℂ := fun j ↦
      if hj : j.1 < N - 2 * M_in then D.vecC ⟨j.1 + 2 * M_in, by omega⟩
      else
        let k := j.1 - (N - 2 * M_in)
        let p : Fin (M_in - M) := ⟨k / 2, by omega⟩
        let w := if k % 2 = 0 then w₁ p else w₂ p
        w 0 • D.vecC ⟨2 * (M + p.1), by omega⟩ + w 1 • D.vecC ⟨2 * (M + p.1) + 1, by omega⟩
    change (∑ j : Fin (N - 2 * M), Matrix.vecMulVec (ordVec j) (ordVec j)) + _ = 1
    have hEP :
        ∑ m : Fin M,
          (Matrix.vecMulVec
              ((1 / (Real.sqrt 2 : ℂ)) •
                (D.vecC ⟨2 * m.1, by omega⟩ + (σ m * Complex.I) • D.vecC ⟨2 * m.1 + 1, by omega⟩))
              ((1 / (Real.sqrt 2 : ℂ)) •
                (D.vecC ⟨2 * m.1, by omega⟩ - (σ m * Complex.I) • D.vecC ⟨2 * m.1 + 1, by omega⟩)) +
            Matrix.vecMulVec
              ((1 / (Real.sqrt 2 : ℂ)) •
                (D.vecC ⟨2 * m.1, by omega⟩ - (σ m * Complex.I) • D.vecC ⟨2 * m.1 + 1, by omega⟩))
              ((1 / (Real.sqrt 2 : ℂ)) •
                (D.vecC ⟨2 * m.1, by omega⟩ +
                  (σ m * Complex.I) • D.vecC ⟨2 * m.1 + 1, by omega⟩))) =
        ∑ m : Fin M, (P ⟨2 * m.1, by omega⟩ + P ⟨2 * m.1 + 1, by omega⟩) :=
      Finset.sum_congr rfl fun m _ ↦ ep_pair_closure _ _ (σ m) (hσ m)
    rw [hEP, sum_fin_split (show (N - 2 * M_in) + 2 * (M_in - M) = N - 2 * M by omega)]
    have hnondeg :
        (∑ i : Fin (N - 2 * M_in),
            Matrix.vecMulVec (ordVec ⟨i.1, by omega⟩) (ordVec ⟨i.1, by omega⟩)) =
        ∑ i : Fin (N - 2 * M_in), P ⟨2 * M_in + i.1, by omega⟩ :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [ordVec, i.isLt, ↓reduceDIte, P]
        congr 2 <;> exact Fin.ext (add_comm i.1 (2 * M_in))
    rw [hnondeg, sum_fin_pairs (M_in - M)]
    have hdeg :
        (∑ p : Fin (M_in - M),
            (Matrix.vecMulVec (ordVec ⟨(N - 2 * M_in) + 2 * p.1, by omega⟩)
                (ordVec ⟨(N - 2 * M_in) + 2 * p.1, by omega⟩) +
              Matrix.vecMulVec (ordVec ⟨(N - 2 * M_in) + (2 * p.1 + 1), by omega⟩)
                (ordVec ⟨(N - 2 * M_in) + (2 * p.1 + 1), by omega⟩))) =
        ∑ p : Fin (M_in - M), (P ⟨2 * (M + p.1), by omega⟩ + P ⟨2 * (M + p.1) + 1, by omega⟩) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h1 : ¬ ((N - 2 * M_in) + 2 * p.1 < N - 2 * M_in) := by omega
      have h2 : ¬ ((N - 2 * M_in) + (2 * p.1 + 1) < N - 2 * M_in) := by omega
      simp only [ordVec, h1, h2, ↓reduceDIte]
      have hk1 : (N - 2 * M_in) + 2 * p.1 - (N - 2 * M_in) = 2 * p.1 := by omega
      have hk2 : (N - 2 * M_in) + (2 * p.1 + 1) - (N - 2 * M_in) = 2 * p.1 + 1 := by omega
      have hdiv1 : (2 * p.1) / 2 = p.1 := by omega
      have hdiv2 : (2 * p.1 + 1) / 2 = p.1 := by omega
      have hmod1 : (2 * p.1) % 2 = 0 := by omega
      have hmod2 : (2 * p.1 + 1) % 2 ≠ 0 := by omega
      simp only [hk1, hk2, hdiv1, hdiv2, hmod1, hmod2, ↓reduceIte, Fin.eta]
      exact deg_pair_closure _ _ (hw₁ p) (hw₂ p) (hw₁₂ p)
    rw [hdeg]
    have hcomb_M :
        (∑ m : Fin M, (P ⟨2 * m.1, by omega⟩ + P ⟨2 * m.1 + 1, by omega⟩)) +
          (∑ p : Fin (M_in - M),
            (P ⟨2 * (M + p.1), by omega⟩ + P ⟨2 * (M + p.1) + 1, by omega⟩)) =
        ∑ κ : Fin M_in, (P ⟨2 * κ.1, by omega⟩ + P ⟨2 * κ.1 + 1, by omega⟩) := by
      rw [sum_fin_split (show M + (M_in - M) = M_in by omega)
        (fun κ : Fin M_in ↦ P ⟨2 * κ.1, by omega⟩ + P ⟨2 * κ.1 + 1, by omega⟩)]
    have hcomb_all :
        (∑ κ : Fin M_in, (P ⟨2 * κ.1, by omega⟩ + P ⟨2 * κ.1 + 1, by omega⟩)) +
          (∑ i : Fin (N - 2 * M_in), P ⟨2 * M_in + i.1, by omega⟩) =
        ∑ r : Fin N, P r := by
      rw [sum_fin_split (show 2 * M_in + (N - 2 * M_in) = N by omega) P, sum_fin_pairs M_in]
    calc
      (∑ i : Fin (N - 2 * M_in), P ⟨2 * M_in + i.1, by omega⟩) +
          (∑ p : Fin (M_in - M),
            (P ⟨2 * (M + p.1), by omega⟩ + P ⟨2 * (M + p.1) + 1, by omega⟩)) +
          (∑ m : Fin M, (P ⟨2 * m.1, by omega⟩ + P ⟨2 * m.1 + 1, by omega⟩))
        = ((∑ m : Fin M, (P ⟨2 * m.1, by omega⟩ + P ⟨2 * m.1 + 1, by omega⟩)) +
            (∑ p : Fin (M_in - M),
              (P ⟨2 * (M + p.1), by omega⟩ + P ⟨2 * (M + p.1) + 1, by omega⟩))) +
          (∑ i : Fin (N - 2 * M_in), P ⟨2 * M_in + i.1, by omega⟩) := by abel
      _ = ∑ r : Fin N, P r := by rw [hcomb_M, hcomb_all]
      _ = 1 := D.closure_vecC

end InitialCrossing

section InitialEPBasisAPI

variable {N M M_in : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
  (D : InitialCrossingData (N := N) (M := M) (M_in := M_in) H)
  (σ : Fin M → ℂ) (hσ : ∀ m, σ m = 1 ∨ σ m = -1)
  (w₁ w₂ : Fin (M_in - M) → Fin 2 → ℂ)
  (hw₁ : ∀ p, w₁ p ⬝ᵥ w₁ p = 1) (hw₂ : ∀ p, w₂ p ⬝ᵥ w₂ p = 1)
  (hw₁₂ : ∀ p, w₁ p ⬝ᵥ w₂ p = 0)

/-- Eq. `IC-E-m-EP`: initial EP eigenvalue $\tilde{E}_m^{\delta_{\mathrm{in}}} = E_{2m-1}$. -/
@[simp]
theorem initialEPBasis_eigsEP (m : Fin M) :
    (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).eigsEP m =
      (D.eigs ⟨2 * m.1, by have := D.hM_dim; omega⟩ : ℂ) := by rw [initialEPBasis]

/-- Eq. `IC-c-m-EP`: initial EP eigenvector
$|\tilde{c}_m^{\delta_{\mathrm{in}}}) = \frac{1}{\sqrt{2}} (|v_{2m-1}\rangle +
\sigma_m i |v_{2m}\rangle)$. -/
@[simp]
theorem initialEPBasis_cEP (m : Fin M) :
    (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).cEP m =
      (1 / (Real.sqrt 2 : ℂ)) •
        (D.vecC ⟨2 * m.1, by have := D.hM_dim; omega⟩ +
          (σ m * Complex.I) • D.vecC ⟨2 * m.1 + 1, by have := D.hM_dim; omega⟩) := by
  rw [initialEPBasis]

/-- Eq. `IC-b-m-EP`: initial complementary Jordan vector
$|\tilde{b}_m^{\delta_{\mathrm{in}}}) = \frac{1}{\sqrt{2}} (|v_{2m-1}\rangle -
\sigma_m i |v_{2m}\rangle)$. -/
@[simp]
theorem initialEPBasis_bEP (m : Fin M) :
    (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).bEP m =
      (1 / (Real.sqrt 2 : ℂ)) •
        (D.vecC ⟨2 * m.1, by have := D.hM_dim; omega⟩ -
          (σ m * Complex.I) • D.vecC ⟨2 * m.1 + 1, by have := D.hM_dim; omega⟩) := by
  rw [initialEPBasis]

/-- Eq. `ICS-f-m`: initial complementary scalar $f_m^{\delta_{\mathrm{in}}} = 0$. -/
@[simp]
theorem initialEPBasis_fEP (m : Fin M) :
    (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).fEP m = 0 := by rw [initialEPBasis]

/-- Eq. `IC-E-j-nondeg`: non-degenerate ordinary eigenvalue for $j < N - 2 M_{\mathrm{in}}$. -/
theorem initialEPBasis_eigsOrd_nondeg (j : Fin (N - 2 * M)) (hj : j.1 < N - 2 * M_in) :
    (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).eigsOrd j =
      (D.eigs ⟨j.1 + 2 * M_in, by omega⟩ : ℂ) := by rw [initialEPBasis]; simp [hj]

/-- Eq. `IC-c-j-nondeg`: non-degenerate ordinary eigenvector for $j < N - 2 M_{\mathrm{in}}$. -/
theorem initialEPBasis_cOrd_nondeg (j : Fin (N - 2 * M)) (hj : j.1 < N - 2 * M_in) :
    (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).cOrd j =
      D.vecC ⟨j.1 + 2 * M_in, by omega⟩ := by rw [initialEPBasis]; simp [hj]

/-- Repaired Eq. `IC-E-j-deg`: excluded-degenerate ordinary eigenvalue for
$j \ge N - 2 M_{\mathrm{in}}$. -/
theorem initialEPBasis_eigsOrd_deg (j : Fin (N - 2 * M)) (hj : N - 2 * M_in ≤ j.1) :
    (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).eigsOrd j =
      (D.eigs ⟨2 * M + (j.1 - (N - 2 * M_in)), by
        have := D.hM_le; have := D.hM_in; omega⟩ : ℂ) := by
  rw [initialEPBasis]
  have hnot : ¬ j.1 < N - 2 * M_in := by omega
  simp only [hnot, ↓reduceDIte]
  have hM_le := D.hM_le; have hM_in := D.hM_in
  by_cases hmod : (j.1 - (N - 2 * M_in)) % 2 = 0
  · congr 2; simp [Fin.ext_iff]; omega
  · have hdeg := D.deg_pairs ⟨M + (j.1 - (N - 2 * M_in)) / 2, by omega⟩
    have h1 : (⟨2 * (M + (j.1 - (N - 2 * M_in)) / 2) + 1, by omega⟩ : Fin N) =
        ⟨2 * M + (j.1 - (N - 2 * M_in)), by omega⟩ := by simp [Fin.ext_iff]; omega
    rw [hdeg, h1]

/-- Repaired Eq. `IC-c-j-deg-1`: first rectified ordinary eigenvector for excluded pair `p`. -/
theorem initialEPBasis_cOrd_deg_even (p : Fin (M_in - M)) :
    (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).cOrd
        ⟨N - 2 * M_in + 2 * p.1, by have := D.hM_le; have := D.hM_in; omega⟩ =
      w₁ p 0 • D.vecC ⟨2 * (M + p.1), by have := D.hM_le; have := D.hM_in; omega⟩ +
        w₁ p 1 • D.vecC ⟨2 * (M + p.1) + 1, by have := D.hM_le; have := D.hM_in; omega⟩ := by
  rw [initialEPBasis]
  have hnot : ¬ (N - 2 * M_in + 2 * p.1 < N - 2 * M_in) := by omega
  simp only [hnot, ↓reduceDIte]
  have hk : N - 2 * M_in + 2 * p.1 - (N - 2 * M_in) = 2 * p.1 := by omega
  have hdiv : (2 * p.1) / 2 = p.1 := by omega
  have hmod : (2 * p.1) % 2 = 0 := by omega
  simp [hk, hdiv, hmod]

/-- Repaired Eq. `IC-c-j-deg-2`: second rectified ordinary eigenvector for excluded pair `p`. -/
theorem initialEPBasis_cOrd_deg_odd (p : Fin (M_in - M)) :
    (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).cOrd
        ⟨N - 2 * M_in + 2 * p.1 + 1, by have := D.hM_le; have := D.hM_in; omega⟩ =
      w₂ p 0 • D.vecC ⟨2 * (M + p.1), by have := D.hM_le; have := D.hM_in; omega⟩ +
        w₂ p 1 • D.vecC ⟨2 * (M + p.1) + 1, by have := D.hM_le; have := D.hM_in; omega⟩ := by
  rw [initialEPBasis]
  have hnot : ¬ (N - 2 * M_in + 2 * p.1 + 1 < N - 2 * M_in) := by omega
  simp only [hnot, ↓reduceDIte]
  have hk : N - 2 * M_in + 2 * p.1 + 1 - (N - 2 * M_in) = 2 * p.1 + 1 := by omega
  have hdiv : (2 * p.1 + 1) / 2 = p.1 := by omega
  simp [hk, hdiv]

/-- Decoupling identity (`jpa-paper.tex:1112`): when `(w₁ p, w₂ p)` decouples `D.projectedV2x2 V p`,
the two rectified ordinary eigenstates satisfy $(c_j | \hat{V}(\delta_{\mathrm{in}}) | c_{j+1}) =
  0$. -/
theorem initialEPBasis_decoupled (V : Matrix (Fin N) (Fin N) ℂ) (p : Fin (M_in - M))
    (hdec : w₁ p ⬝ᵥ (D.projectedV2x2 V p *ᵥ w₂ p) = 0) :
    (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).cOrd
        ⟨N - 2 * M_in + 2 * p.1, by have := D.hM_le; have := D.hM_in; omega⟩ ⬝ᵥ
      (V *ᵥ (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).cOrd
        ⟨N - 2 * M_in + 2 * p.1 + 1, by have := D.hM_le; have := D.hM_in; omega⟩) = 0 := by
  rw [initialEPBasis_cOrd_deg_even, initialEPBasis_cOrd_deg_odd,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
  have hexp :
      w₁ p ⬝ᵥ (D.projectedV2x2 V p *ᵥ w₂ p) =
        w₁ p 0 * (w₂ p 0 *
            (D.vecC ⟨2 * (M + p.1), by have := D.hM_le; have := D.hM_in; omega⟩ ⬝ᵥ
              (V *ᵥ D.vecC ⟨2 * (M + p.1), by have := D.hM_le; have := D.hM_in; omega⟩))) +
          w₁ p 0 * (w₂ p 1 *
            (D.vecC ⟨2 * (M + p.1), by have := D.hM_le; have := D.hM_in; omega⟩ ⬝ᵥ
              (V *ᵥ D.vecC ⟨2 * (M + p.1) + 1, by have := D.hM_le; have := D.hM_in; omega⟩))) +
          (w₁ p 1 * (w₂ p 0 *
            (D.vecC ⟨2 * (M + p.1) + 1, by have := D.hM_le; have := D.hM_in; omega⟩ ⬝ᵥ
              (V *ᵥ D.vecC ⟨2 * (M + p.1), by have := D.hM_le; have := D.hM_in; omega⟩))) +
          w₁ p 1 * (w₂ p 1 *
            (D.vecC ⟨2 * (M + p.1) + 1, by have := D.hM_le; have := D.hM_in; omega⟩ ⬝ᵥ
              (V *ᵥ D.vecC ⟨2 * (M + p.1) + 1, by have := D.hM_le; have := D.hM_in; omega⟩)))) := by
    simp only [InitialCrossingData.projectedV2x2, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  simpa only [smul_eq_mul] using hexp.symm.trans hdec

/-- Full Appendix A existence theorem: given a complex symmetric operator `V` whose $2 \times 2$
projected blocks on all excluded degenerate pairs are non-defective, there exist $c$-orthonormal
pairs `(w₁, w₂)` yielding a complete `BinaryEPBasis` with every excluded pair decoupled by `V`. -/
theorem exists_initialEPBasis_decoupled (V : Matrix (Fin N) (Fin N) ℂ) (hV : V.IsSymm)
    (hnondef : ∀ p : Fin (M_in - M),
      let B2 := D.projectedV2x2 V p
      (B2 0 0 - B2 1 1) ^ 2 + 4 * (B2 0 1) ^ 2 ≠ 0 ∨ B2 0 1 = 0) :
    ∃ (w₁ w₂ : Fin (M_in - M) → Fin 2 → ℂ)
      (hw₁ : ∀ p, w₁ p ⬝ᵥ w₁ p = 1) (hw₂ : ∀ p, w₂ p ⬝ᵥ w₂ p = 1)
      (hw₁₂ : ∀ p, w₁ p ⬝ᵥ w₂ p = 0),
      ∀ p : Fin (M_in - M),
        (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).cOrd
            ⟨N - 2 * M_in + 2 * p.1, by have := D.hM_le; have := D.hM_in; omega⟩ ⬝ᵥ
          (V *ᵥ (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).cOrd
            ⟨N - 2 * M_in + 2 * p.1 + 1, by have := D.hM_le; have := D.hM_in; omega⟩) = 0 := by
  have hex : ∀ p : Fin (M_in - M),
      ∃ w : (Fin 2 → ℂ) × (Fin 2 → ℂ),
        w.1 ⬝ᵥ w.1 = 1 ∧ w.2 ⬝ᵥ w.2 = 1 ∧ w.1 ⬝ᵥ w.2 = 0 ∧
          w.1 ⬝ᵥ (D.projectedV2x2 V p *ᵥ w.2) = 0 := fun p ↦ by
    have hsymm := D.projectedV2x2_eq_symm2x2 hV p
    have hcond := hnondef p; dsimp only at hcond; rw [hsymm] at hcond
    simp only [symm2x2_zero_zero, symm2x2_one_one, symm2x2_zero_one] at hcond
    obtain ⟨u₁, u₂, _, _, _, _, h1, h2, h12, _, hdec⟩ :=
      (exists_cOrthonormal_eigenbasis_symm2x2 _ _ _).mpr hcond
    exact ⟨(u₁, u₂), h1, h2, h12, by rwa [hsymm]⟩
  choose w hw using hex
  exact ⟨fun p ↦ (w p).1, fun p ↦ (w p).2,
    fun p ↦ (hw p).1, fun p ↦ (hw p).2.1, fun p ↦ (hw p).2.2.1,
    fun p ↦ initialEPBasis_decoupled D σ hσ _ _ _ _ _ V p (hw p).2.2.2⟩

/-- Quadratic form of a complex symmetric operator `A` on an initial EP eigenvector `cEP m`. -/
theorem initialEPBasis_cEP_quadForm {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsSymm) (m : Fin M) :
    (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).cEP m ⬝ᵥ
        (A *ᵥ (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).cEP m) =
      (1 / 2 : ℂ) *
        (D.vecC ⟨2 * m.1, by have := D.hM_dim; omega⟩ ⬝ᵥ
            (A *ᵥ D.vecC ⟨2 * m.1, by have := D.hM_dim; omega⟩) -
          D.vecC ⟨2 * m.1 + 1, by have := D.hM_dim; omega⟩ ⬝ᵥ
            (A *ᵥ D.vecC ⟨2 * m.1 + 1, by have := D.hM_dim; omega⟩) +
          2 * σ m * Complex.I *
            (D.vecC ⟨2 * m.1, by have := D.hM_dim; omega⟩ ⬝ᵥ
              (A *ᵥ D.vecC ⟨2 * m.1 + 1, by have := D.hM_dim; omega⟩))) := by
  rw [initialEPBasis_cEP]
  set v₁ := D.vecC ⟨2 * m.1, by have := D.hM_dim; omega⟩
  set v₂ := D.vecC ⟨2 * m.1 + 1, by have := D.hM_dim; omega⟩
  have hsymm : v₂ ⬝ᵥ (A *ᵥ v₁) = v₁ ⬝ᵥ (A *ᵥ v₂) := hA.dotProduct_mulVec_comm
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hsymm]
  simp only [smul_eq_mul]
  calc
    1 / ↑(Real.sqrt 2) * (1 / ↑(Real.sqrt 2) *
        (v₁ ⬝ᵥ (A *ᵥ v₁) + σ m * Complex.I * (v₁ ⬝ᵥ (A *ᵥ v₂)) +
          (σ m * Complex.I * (v₁ ⬝ᵥ (A *ᵥ v₂)) +
            σ m * Complex.I * (σ m * Complex.I * (v₂ ⬝ᵥ (A *ᵥ v₂))))))
      = (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) *
          (v₁ ⬝ᵥ (A *ᵥ v₁) + ((σ m * Complex.I) * (σ m * Complex.I)) * (v₂ ⬝ᵥ (A *ᵥ v₂)) +
            2 * σ m * Complex.I * (v₁ ⬝ᵥ (A *ᵥ v₂))) := by ring
    _ = (1 / 2 : ℂ) * (v₁ ⬝ᵥ (A *ᵥ v₁) - v₂ ⬝ᵥ (A *ᵥ v₂) +
          2 * σ m * Complex.I * (v₁ ⬝ᵥ (A *ᵥ v₂))) := by
        rw [inv_sqrt_two_sq, sign_I_sq (hσ m)]; ring

end InitialEPBasisAPI

/-! ### Sign-Flip Conjugation & Initial Velocity Consistency -/

section ConjugationAndVelocity

/-- Initial EP trajectory velocity at $\delta_{\mathrm{in}}$ (Eq. `bm-dot-lambda-consistent`):
$-(\tilde{c} | \partial_\delta \hat{H} | \tilde{c}) /
  (\tilde{c} | \partial_\lambda \hat{H} | \tilde{c})$. -/
noncomputable def initialVelocity {N : ℕ}
    (dH_lam dH_delta : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ) : ℂ :=
  -(c ⬝ᵥ (dH_delta *ᵥ c)) / (c ⬝ᵥ (dH_lam *ᵥ c))

theorem initialVelocity_def {N : ℕ}
    (dH_lam dH_delta : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ) :
    initialVelocity dH_lam dH_delta c =
      -(c ⬝ᵥ (dH_delta *ᵥ c)) / (c ⬝ᵥ (dH_lam *ᵥ c)) := by rw [initialVelocity]

/-- Negating a valid $\pm 1$ sign assignment preserves validity. -/
theorem neg_sign_valid {M : ℕ} {σ : Fin M → ℂ} (hσ : ∀ m, σ m = 1 ∨ σ m = -1) :
    ∀ m, (-σ) m = 1 ∨ (-σ) m = -1 := fun m ↦ by
  rcases hσ m with h | h
  · right; simp [h]
  · left; simp [h]

section SignFlip

variable {N M M_in : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
  (D : InitialCrossingData (N := N) (M := M) (M_in := M_in) H)
  (σ : Fin M → ℂ) (hσ : ∀ m, σ m = 1 ∨ σ m = -1)
  (w₁ w₂ : Fin (M_in - M) → Fin 2 → ℂ)
  (hw₁ : ∀ p, w₁ p ⬝ᵥ w₁ p = 1) (hw₂ : ∀ p, w₂ p ⬝ᵥ w₂ p = 1)
  (hw₁₂ : ∀ p, w₁ p ⬝ᵥ w₂ p = 0)

/-- Negating $\sigma \mapsto -\sigma$ swaps `cEP` to `bEP` and applies entrywise complex
conjugation (footnote at `jpa-paper.tex:738-740` and Fig. 4 caption). -/
theorem initialEPBasis_conj_cEP (m : Fin M) :
    (initialEPBasis D (-σ) (neg_sign_valid hσ) w₁ w₂ hw₁ hw₂ hw₁₂).cEP m =
        (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).bEP m ∧
      (initialEPBasis D (-σ) (neg_sign_valid hσ) w₁ w₂ hw₁ hw₂ hw₁₂).cEP m =
        fun i ↦ starRingEnd ℂ ((initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).cEP m i) := by
  have hσ_conj : starRingEnd ℂ (σ m) = σ m := by rcases hσ m with h | h <;> simp [h]
  refine ⟨by ext i; simp [initialEPBasis_cEP, initialEPBasis_bEP, sub_eq_add_neg], ?_⟩
  ext i
  simp only [initialEPBasis_cEP, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
    InitialCrossingData.vecC_apply, map_mul, map_div₀, map_one, map_add,
    Complex.conj_ofReal, Complex.conj_I, hσ_conj]
  ring

/-- Negating $\sigma \mapsto -\sigma$ swaps `bEP` to `cEP` and applies entrywise conjugation. -/
theorem initialEPBasis_conj_bEP (m : Fin M) :
    (initialEPBasis D (-σ) (neg_sign_valid hσ) w₁ w₂ hw₁ hw₂ hw₁₂).bEP m =
        (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).cEP m ∧
      (initialEPBasis D (-σ) (neg_sign_valid hσ) w₁ w₂ hw₁ hw₂ hw₁₂).bEP m =
        fun i ↦ starRingEnd ℂ ((initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).bEP m i) := by
  have hσ_conj : starRingEnd ℂ (σ m) = σ m := by rcases hσ m with h | h <;> simp [h]
  refine ⟨by ext i; simp [initialEPBasis_cEP, initialEPBasis_bEP, sub_eq_add_neg], ?_⟩
  ext i
  simp only [initialEPBasis_bEP, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul,
    InitialCrossingData.vecC_apply, map_mul, map_div₀, map_one, map_sub,
    Complex.conj_ofReal, Complex.conj_I, hσ_conj]
  ring

/-- When $\partial_\lambda \hat{H}$ and $\partial_\delta \hat{H}$ have real entries at
$(\lambda_{\mathrm{in}}, \delta_{\mathrm{in}})$, flipping $\sigma \mapsto -\sigma$ conjugates
the initial trajectory velocity $\dot{\lambda}(\delta_{\mathrm{in}})$
(`jpa-paper.tex:738-754`). -/
theorem initialVelocity_conj {dH_lam dH_delta : Matrix (Fin N) (Fin N) ℂ}
    (hlam_real : ∀ i j, starRingEnd ℂ (dH_lam i j) = dH_lam i j)
    (hdelta_real : ∀ i j, starRingEnd ℂ (dH_delta i j) = dH_delta i j) (m : Fin M) :
    initialVelocity dH_lam dH_delta
        ((initialEPBasis D (-σ) (neg_sign_valid hσ) w₁ w₂ hw₁ hw₂ hw₁₂).cEP m) =
      starRingEnd ℂ (initialVelocity dH_lam dH_delta
        ((initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).cEP m)) := by
  have hconj := (initialEPBasis_conj_cEP D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂ m).2
  set c := (initialEPBasis D σ hσ w₁ w₂ hw₁ hw₂ hw₁₂).cEP m
  have hquad : ∀ (A : Matrix (Fin N) (Fin N) ℂ),
      (∀ i j, starRingEnd ℂ (A i j) = A i j) →
      (fun i ↦ starRingEnd ℂ (c i)) ⬝ᵥ (A *ᵥ (fun i ↦ starRingEnd ℂ (c i))) =
        starRingEnd ℂ (c ⬝ᵥ (A *ᵥ c)) := fun A hA ↦ by
    simp only [dotProduct, Matrix.mulVec, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [hA i j])
  rw [hconj, initialVelocity_def, initialVelocity_def, map_div₀, map_neg,
    hquad dH_delta hdelta_real, hquad dH_lam hlam_real]

end SignFlip

/-- Characterization of Eq. `bm-dot-lambda-consistent` (`jpa-paper.tex:1050`):
a cluster sign assignment yields a common initial velocity $\dot{\lambda}(\delta_{\mathrm{in}})$
independent of $m$ iff numerator-denominator cross-products agree across all $m_1, m_2$. -/
theorem initialVelocity_consistency_iff {N M : ℕ}
    (dH_lam dH_delta : Matrix (Fin N) (Fin N) ℂ) (c : Fin M → Fin N → ℂ)
    (hden : ∀ m, c m ⬝ᵥ (dH_lam *ᵥ c m) ≠ 0) :
    (∃ lamDot : ℂ, ∀ m : Fin M, initialVelocity dH_lam dH_delta (c m) = lamDot) ↔
      ∀ m₁ m₂ : Fin M,
        (c m₁ ⬝ᵥ (dH_delta *ᵥ c m₁)) * (c m₂ ⬝ᵥ (dH_lam *ᵥ c m₂)) =
          (c m₂ ⬝ᵥ (dH_delta *ᵥ c m₂)) * (c m₁ ⬝ᵥ (dH_lam *ᵥ c m₁)) := by
  constructor
  · rintro ⟨lamDot, hlam⟩ m₁ m₂
    have heq : -(c m₁ ⬝ᵥ (dH_delta *ᵥ c m₁)) / (c m₁ ⬝ᵥ (dH_lam *ᵥ c m₁)) =
        -(c m₂ ⬝ᵥ (dH_delta *ᵥ c m₂)) / (c m₂ ⬝ᵥ (dH_lam *ᵥ c m₂)) := by
      rw [← initialVelocity_def, ← initialVelocity_def, hlam m₁, hlam m₂]
    have hcross := (div_eq_div_iff (hden m₁) (hden m₂)).mp heq
    linear_combination -hcross
  · intro hcross
    by_cases hM : IsEmpty (Fin M)
    · exact ⟨0, fun m ↦ hM.elim m⟩
    · obtain ⟨m₀⟩ := not_isEmpty_iff.mp hM
      refine ⟨initialVelocity dH_lam dH_delta (c m₀), fun m ↦ ?_⟩
      rw [initialVelocity_def, initialVelocity_def, div_eq_div_iff (hden m) (hden m₀)]
      linear_combination -(hcross m m₀)

end ConjugationAndVelocity

/-! ### Appendix A Subscript Shift Disproofs & Sharp Repair (`jpa-paper.tex:1094-1135`) -/

section AppendixAErratum

/-- The 1-indexed left-hand-side subscript $2M + j - N + 2M_{\mathrm{in}}$ printed in
Appendix A (`jpa-paper.tex:1094,1099,1112,1133,1135`), evaluated in `ℕ`. -/
def paperDegLHSIndex (N M M_in j : ℕ) : ℕ := 2 * M + j + 2 * M_in - N

theorem paperDegLHSIndex_def (N M M_in j : ℕ) :
    paperDegLHSIndex N M M_in j = 2 * M + j + 2 * M_in - N := by rw [paperDegLHSIndex]

/-- Signed integer version of the Appendix A left-hand-side subscript
$2M + j - N + 2M_{\mathrm{in}}$ (`jpa-paper.tex:1094,1099,1112,1133,1135`), immune to
natural-number subtraction truncation. -/
def paperDegLHSIndexInt (N M M_in j : ℤ) : ℤ := 2 * M + j - N + 2 * M_in

theorem paperDegLHSIndexInt_def (N M M_in j : ℤ) :
    paperDegLHSIndexInt N M M_in j = 2 * M + j - N + 2 * M_in := by rw [paperDegLHSIndexInt]

/-- Subscript shift disproof (out of bounds): for `N = 4, M = 1, M_in = 2` and `j = 1`,
`paperDegLHSIndexInt 4 1 2 1 = 3 > N - 2 * M = 2`. -/
theorem erratum_appendixA_deg_lhs_out_of_bounds :
    ¬ (∀ N M M_in j : ℤ,
        1 ≤ M → M ≤ M_in → 2 * M_in ≤ N →
        N - 2 * M_in + 1 ≤ j → j ≤ N - 2 * M - 1 →
        paperDegLHSIndexInt N M M_in j ≤ N - 2 * M) := by
  intro h
  have hbad := h 4 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [paperDegLHSIndexInt] at hbad

/-- Subscript shift disproof (collision): for `N = 8, M = 1, M_in = 2` and `j = 5`,
`paperDegLHSIndexInt 8 1 2 5 = 3 ≤ N - 2 * M_in = 4`, colliding with non-degenerate ordinary
state index `3` from Eq. `IC-E-j-nondeg` and leaving index `5` unassigned. -/
theorem erratum_appendixA_deg_lhs_collision :
    ¬ (∀ N M M_in j : ℤ,
        1 ≤ M → M ≤ M_in → 2 * M_in ≤ N →
        N - 2 * M_in + 1 ≤ j → j ≤ N - 2 * M - 1 →
        N - 2 * M_in + 1 ≤ paperDegLHSIndexInt N M M_in j) := by
  intro h
  have hbad := h 8 1 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [paperDegLHSIndexInt] at hbad

/-- Sharp characterization and repair: `paperDegLHSIndexInt N M M_in j = j` iff
$N = 2(M + M_{\mathrm{in}})$, whereas pairing LHS index $j$ with RHS source index
`paperDegLHSIndexInt N M M_in j` bijects $[N - 2M_{\mathrm{in}} + 1, N - 2M]$ onto
$[2M + 1, 2M_{\mathrm{in}}]$ for all $1 \le M \le M_{\mathrm{in}}$ with $2M_{\mathrm{in}} \le N$. -/
theorem erratum_appendixA_deg_lhs_iff_eq (N M M_in j : ℤ) :
    (paperDegLHSIndexInt N M M_in j = j ↔ N = 2 * (M + M_in)) ∧
      (1 ≤ M → M ≤ M_in → 2 * M_in ≤ N →
        (∀ k : ℤ, N - 2 * M_in + 1 ≤ k ∧ k ≤ N - 2 * M ↔
          2 * M + 1 ≤ paperDegLHSIndexInt N M M_in k ∧
            paperDegLHSIndexInt N M M_in k ≤ 2 * M_in) ∧
        (∀ r : ℤ, paperDegLHSIndexInt N M M_in (r - 2 * M + N - 2 * M_in) = r)) := by
  refine ⟨by rw [paperDegLHSIndexInt_def]; omega, fun _ _ _ ↦ ⟨fun k ↦ ?_, fun r ↦ ?_⟩⟩
  · rw [paperDegLHSIndexInt_def]; omega
  · rw [paperDegLHSIndexInt_def]; omega

end AppendixAErratum

/-! ### Non-Vacuity Witness -/

section NonVacuity

/-- Unconditional non-degenerate witness inhabiting `InitialCrossingData` and
`exists_initialEPBasis_decoupled` with $N = 6, M = 1, M_{\mathrm{in}} = 2$, eigenvalues
$(0, 0, 2, 2, 5, 7)$, and a non-diagonal complex symmetric perturbation whose excluded
$2 \times 2$ block is non-defective. -/
theorem exists_initialCrossingData_nondegenerate :
    let eigs : Fin 6 → ℝ := ![0, 0, 2, 2, 5, 7]
    let H : Matrix (Fin 6) (Fin 6) ℂ := Matrix.diagonal fun i ↦ (eigs i : ℂ)
    let V : Matrix (Fin 6) (Fin 6) ℂ :=
      Matrix.of fun i j ↦
        if (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2) then (1 : ℂ)
        else if i = j then (i.1 : ℂ) else 0
    ∃ D : InitialCrossingData (N := 6) (M := 1) (M_in := 2) H,
      D.eigs = eigs ∧ V.IsSymm ∧
      ∀ p : Fin (2 - 1),
        let B2 := D.projectedV2x2 V p
        (B2 0 0 - B2 1 1) ^ 2 + 4 * (B2 0 1) ^ 2 ≠ 0 ∨ B2 0 1 = 0 := by
  intro eigs H V
  let vecs : Fin 6 → Fin 6 → ℝ := fun r i ↦ if r = i then 1 else 0
  let D : InitialCrossingData (N := 6) (M := 1) (M_in := 2) H :=
    { hM := by omega, hM_le := by omega, hM_in := by omega, eigs := eigs, vecs := vecs,
      mulVec_vecs := fun r ↦ by
        ext i; fin_cases r <;> fin_cases i <;>
          simp [H, vecs, eigs, Matrix.mulVec, dotProduct, Matrix.diagonal]
      dot_vecs := fun r s ↦ by fin_cases r <;> fin_cases s <;> simp [vecs, dotProduct]
      closure_vecs := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [vecs, Matrix.vecMulVec_apply]
      deg_pairs := fun κ ↦ by fin_cases κ <;> simp [eigs] }
  refine ⟨D, rfl, Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [V], ?_⟩
  intro p; have hp : p = ⟨0, by omega⟩ := Fin.ext (by omega); subst hp; left
  have h00 : D.projectedV2x2 V ⟨0, by omega⟩ 0 0 = 2 := by
    simp [InitialCrossingData.projectedV2x2, InitialCrossingData.vecC, D, vecs, V,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  have h11 : D.projectedV2x2 V ⟨0, by omega⟩ 1 1 = 3 := by
    simp [InitialCrossingData.projectedV2x2, InitialCrossingData.vecC, D, vecs, V,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  have h01 : D.projectedV2x2 V ⟨0, by omega⟩ 0 1 = 1 := by
    simp [InitialCrossingData.projectedV2x2, InitialCrossingData.vecC, D, vecs, V,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  change (D.projectedV2x2 V ⟨0, by omega⟩ 0 0 - D.projectedV2x2 V ⟨0, by omega⟩ 1 1) ^ 2 +
    4 * (D.projectedV2x2 V ⟨0, by omega⟩ 0 1) ^ 2 ≠ 0
  rw [h00, h11, h01]; norm_num

end NonVacuity

end Papers.arxiv_2212_14804
