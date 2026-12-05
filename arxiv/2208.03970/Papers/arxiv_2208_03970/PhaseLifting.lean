module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chikun Liao, Feng Wang, Vincent K. N. Lau,
   "Optimized Design for IRS-Assisted Integrated Sensing and Communication Systems in Clutter
   Environments", arXiv:2208.03970 (v1), https://arxiv.org/abs/2208.03970v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03970.SystemModel

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# IRS Phase-Vector Lifting, Block-Matrix Identities, and $(0, 2\pi]$ Extraction

Shared conjugate IRS phase-vector representation $\boldsymbol{\psi} = \boldsymbol{\phi}^*$,
$(N+1) \times (N+1)$ Hermitian block-matrix lifting identities for cascaded-plus-direct effective
channels, $(0, 2\pi]$-valued rank-one unit-diagonal phase extraction, and Gaussian randomization
phase projection used by both Type-I (`Section III.B`) and Type-II (`Section IV.B`) IRS phase
subproblems, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_03970.conjPhaseVec`, `Papers.arxiv_2208_03970.augVec`,
  `Papers.arxiv_2208_03970.augPhaseVec`, and `Papers.arxiv_2208_03970.augBlockMatrix`:
  conjugate IRS phase vector $\boldsymbol{\psi} = \boldsymbol{\phi}^*$, $(N+1)$-dimensional lifted
  vector $\bar{\boldsymbol{\psi}} = [\boldsymbol{\psi}^H, 1]^H$, and $(N+1) \times (N+1)$ Hermitian
  block matrices $[\boldsymbol{R}, \boldsymbol{b}; \boldsymbol{b}^H, 0]$.
- `Papers.arxiv_2208_03970.quadFormRe_affine_eq_augBlockMatrix` and
  `Papers.arxiv_2208_03970.bilinearForm_linear_eq_augBlockMatrix`: universal block-quadratic
  and block-sesquilinear lifting identities.
- `Papers.arxiv_2208_03970.effectiveCuChannel_eq_mulVec_add`,
  `Papers.arxiv_2208_03970.effectiveTargetChannel_eq_mulVec`, and
  `Papers.arxiv_2208_03970.effectiveClutterChannel_eq_mulVec_add`: affine/linear channel
  factorizations in `conjPhaseVec φ`.
- `Papers.arxiv_2208_03970.wrapAngleIoc`, `Papers.arxiv_2208_03970.extractUnitDiagPhase`,
  `Papers.arxiv_2208_03970.gaussianProjectPhase`, and
  `Papers.arxiv_2208_03970.exists_augPhaseVec_of_posSemidef_unitDiag_rankOne`: $(0, 2\pi]$-valued
  rank-one unit-diagonal phase extraction and Gaussian randomization projection.

## Source correspondence

- `arXiv:2208.03970v1`, Section III.B (`main.tex`, lines 227–262) & Section IV.B (`main.tex`,
  lines 326–344).

## Formalization Notes

See `README.md#formalization-notes` (Item 1) regarding the conjugate phase vector
$\boldsymbol{\psi} = \boldsymbol{\phi}^*$ in eqs. (14)–(15).
-/

@[expose] public section

namespace Papers.arxiv_2208_03970

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Conjugate Phase Vectors and Augmented $(N+1) \times (N+1)$ Block Matrices -/

/-- Conjugate IRS phase-shift vector $\boldsymbol{\psi} = \boldsymbol{\phi}^* =
[e^{-j\phi_1}, \dots, e^{-j\phi_N}]^T$, matching $\boldsymbol{\Phi}^H =
\mathrm{diag}(\boldsymbol{\psi})$. -/
noncomputable def conjPhaseVec {N : ℕ} (φ : Fin N → ℝ) : Fin N → ℂ :=
  fun n ↦ Complex.exp (-((φ n : ℂ) * Complex.I))

lemma conjPhaseVec_def {N : ℕ} (φ : Fin N → ℝ) :
    conjPhaseVec φ = fun n ↦ Complex.exp (-((φ n : ℂ) * Complex.I)) := rfl

@[grind =]
lemma conjPhaseVec_apply {N : ℕ} (φ : Fin N → ℝ) (n : Fin N) :
    conjPhaseVec φ n = Complex.exp (-((φ n : ℂ) * Complex.I)) := rfl

/-- Every entry of `conjPhaseVec φ` has unit modulus. -/
@[simp]
theorem norm_conjPhaseVec_apply {N : ℕ} (φ : Fin N → ℝ) (n : Fin N) :
    ‖conjPhaseVec φ n‖ = 1 := by
  have hneg : -((φ n : ℂ) * Complex.I) = (((-φ n : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [conjPhaseVec_apply, hneg]
  exact Complex.norm_exp_ofReal_mul_I (-φ n)

/-- Lifted $(N+1)$-dimensional vector $[\boldsymbol{u}^T, 1]^T$. -/
def augVec {N : ℕ} (u : Fin N → ℂ) : Fin (N + 1) → ℂ :=
  Fin.snoc u (1 : ℂ)

lemma augVec_def {N : ℕ} (u : Fin N → ℂ) :
    augVec u = Fin.snoc u (1 : ℂ) := rfl

@[simp, grind =]
lemma augVec_castSucc {N : ℕ} (u : Fin N → ℂ) (n : Fin N) :
    augVec u (Fin.castSucc n) = u n := by
  simp [augVec_def]

@[simp, grind =]
lemma augVec_last {N : ℕ} (u : Fin N → ℂ) :
    augVec u (Fin.last N) = 1 := by
  simp [augVec_def]

/-- Lifted $(N+1)$-dimensional phase vector $\bar{\boldsymbol{\psi}} =
[\boldsymbol{\psi}^H, 1]^H = [e^{-j\phi_1}, \dots, e^{-j\phi_N}, 1]^T$. -/
noncomputable def augPhaseVec {N : ℕ} (φ : Fin N → ℝ) : Fin (N + 1) → ℂ :=
  augVec (conjPhaseVec φ)

lemma augPhaseVec_def {N : ℕ} (φ : Fin N → ℝ) :
    augPhaseVec φ = augVec (conjPhaseVec φ) := rfl

/-- Every entry of `augPhaseVec φ` has unit modulus. -/
@[simp]
theorem norm_augPhaseVec_apply {N : ℕ} (φ : Fin N → ℝ) (n : Fin (N + 1)) :
    ‖augPhaseVec φ n‖ = 1 := by
  induction n using Fin.lastCases with
  | last => rw [augPhaseVec_def, augVec_last, norm_one]
  | cast n => rw [augPhaseVec_def, augVec_castSucc, norm_conjPhaseVec_apply]

/-- Diagonal entries of $\bar{\boldsymbol{\psi}}\bar{\boldsymbol{\psi}}^H$ equal `1`. -/
theorem vecMulVec_augPhaseVec_diag {N : ℕ} (φ : Fin N → ℝ) (n : Fin (N + 1)) :
    Matrix.vecMulVec (augPhaseVec φ) (star (augPhaseVec φ)) n n = 1 := by
  rw [Matrix.vecMulVec_apply, Pi.star_apply, ← starRingEnd_apply,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_augPhaseVec_apply]
  norm_num

/-- Augmented $(N+1) \times (N+1)$ block matrix
$\begin{bmatrix} \boldsymbol{R} & \boldsymbol{b} \\ \boldsymbol{b}^H & 0 \end{bmatrix}$. -/
def augBlockMatrix {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of (Fin.lastCases (Fin.lastCases 0 (fun j ↦ star (b j)))
    (fun i ↦ Fin.lastCases (b i) (fun j ↦ R i j)))

lemma augBlockMatrix_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ) :
    augBlockMatrix R b =
      Matrix.of (Fin.lastCases (Fin.lastCases 0 (fun j ↦ star (b j)))
        (fun i ↦ Fin.lastCases (b i) (fun j ↦ R i j))) := rfl

@[simp, grind =]
lemma augBlockMatrix_castSucc_castSucc {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (b : Fin N → ℂ) (i j : Fin N) :
    augBlockMatrix R b (Fin.castSucc i) (Fin.castSucc j) = R i j := by
  simp [augBlockMatrix_def]

@[simp, grind =]
lemma augBlockMatrix_castSucc_last {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (b : Fin N → ℂ) (i : Fin N) :
    augBlockMatrix R b (Fin.castSucc i) (Fin.last N) = b i := by
  simp [augBlockMatrix_def]

@[simp, grind =]
lemma augBlockMatrix_last_castSucc {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (b : Fin N → ℂ) (j : Fin N) :
    augBlockMatrix R b (Fin.last N) (Fin.castSucc j) = star (b j) := by
  simp [augBlockMatrix_def]

@[simp, grind =]
lemma augBlockMatrix_last_last {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ) :
    augBlockMatrix R b (Fin.last N) (Fin.last N) = 0 := by
  simp [augBlockMatrix_def]

/-- `augBlockMatrix R b` is Hermitian whenever `R` is Hermitian. -/
theorem isHermitian_augBlockMatrix {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.IsHermitian) (b : Fin N → ℂ) :
    (augBlockMatrix R b).IsHermitian := by
  ext p q
  induction p using Fin.lastCases <;> induction q using Fin.lastCases
  · simp
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]
  · simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hR.eq _) _

/-- Sesquilinear form of `augBlockMatrix R b` on lifted vectors `augVec u` and `augVec v`. -/
theorem bilinearForm_augBlockMatrix {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (b u v : Fin N → ℂ) :
    bilinearForm (augBlockMatrix R b) (augVec u) (augVec v) =
      bilinearForm R u v + (star u ⬝ᵥ b) + (star b ⬝ᵥ v) := by
  simp only [bilinearForm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
    Pi.star_apply, augVec_castSucc, augVec_last, augBlockMatrix_castSucc_castSucc,
    augBlockMatrix_castSucc_last, augBlockMatrix_last_castSucc, augBlockMatrix_last_last,
    star_one, mul_one, one_mul, add_zero]
  have hsplit : (∑ x : Fin N, star (u x) * ((∑ x_1 : Fin N, R x x_1 * v x_1) + b x)) =
      (∑ x : Fin N, star (u x) * ∑ x_1 : Fin N, R x x_1 * v x_1) +
        ∑ x : Fin N, star (u x) * b x := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsplit]

/-- Quadratic form of `augBlockMatrix R b` on `augVec u`. -/
theorem quadForm_augBlockMatrix {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (b u : Fin N → ℂ) :
    quadForm (augBlockMatrix R b) (augVec u) =
      quadForm R u + (star u ⬝ᵥ b) + (star b ⬝ᵥ u) := by
  rw [← bilinearForm_self, bilinearForm_augBlockMatrix, bilinearForm_self]

/-- Real quadratic form of `augBlockMatrix R b` on `augVec u`. -/
theorem quadFormRe_augBlockMatrix {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (b u : Fin N → ℂ) :
    quadFormRe (augBlockMatrix R b) (augVec u) =
      quadFormRe R u + (star u ⬝ᵥ b).re + (star b ⬝ᵥ u).re := by
  simp [quadFormRe_def, quadForm_augBlockMatrix]

private theorem star_conjTranspose_mul_mulVec_dot {M N : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (B : Matrix (Fin M) (Fin N) ℂ) (c : Fin M → ℂ) (u : Fin N → ℂ) :
    star ((Bᴴ * A) *ᵥ c) ⬝ᵥ u = star c ⬝ᵥ (A *ᵥ (B *ᵥ u)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Pi.star_apply, star_sum, star_mul', star_star]
  have hA_entry : ∀ i j : Fin M, star (A j i) = A i j := fun i j ↦ by
    have h := congr_fun (congr_fun hA.eq i) j
    simpa [Matrix.conjTranspose_apply] using h
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hA_entry n m]
  ring

private theorem dotProduct_conjTranspose_mul_mulVec {M N : ℕ}
    (A : Matrix (Fin M) (Fin M) ℂ) (B : Matrix (Fin M) (Fin N) ℂ) (c : Fin M → ℂ) (u : Fin N → ℂ) :
    star u ⬝ᵥ ((Bᴴ * A) *ᵥ c) = star (B *ᵥ u) ⬝ᵥ (A *ᵥ c) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

/-- Universal affine quadratic form lifting identity for a Hermitian matrix `A`:
$\mathrm{Re}((\boldsymbol{B}\boldsymbol{u} + \boldsymbol{c})^H \boldsymbol{A}
(\boldsymbol{B}\boldsymbol{u} + \boldsymbol{c})) =
\mathrm{Re}\!\left(\begin{bmatrix}\boldsymbol{u}^H & 1\end{bmatrix}
\begin{bmatrix}\boldsymbol{B}^H\boldsymbol{A}\boldsymbol{B} &
\boldsymbol{B}^H\boldsymbol{A}\boldsymbol{c} \\
(\boldsymbol{B}^H\boldsymbol{A}\boldsymbol{c})^H & 0\end{bmatrix}
\begin{bmatrix}\boldsymbol{u} \\ 1\end{bmatrix}\right) +
\mathrm{Re}(\boldsymbol{c}^H \boldsymbol{A} \boldsymbol{c})$. -/
theorem quadFormRe_affine_eq_augBlockMatrix {M N : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (B : Matrix (Fin M) (Fin N) ℂ) (c : Fin M → ℂ) (u : Fin N → ℂ) :
    quadFormRe A (B *ᵥ u + c) =
      quadFormRe (augBlockMatrix (Bᴴ * A * B) ((Bᴴ * A) *ᵥ c)) (augVec u) +
        quadFormRe A c := by
  have hq : quadForm A (B *ᵥ u + c) =
      quadForm (augBlockMatrix (Bᴴ * A * B) ((Bᴴ * A) *ᵥ c)) (augVec u) + quadForm A c := by
    rw [quadForm_augBlockMatrix, quadForm_conjTranspose_mul_mul A B u,
      dotProduct_conjTranspose_mul_mulVec A B c u, star_conjTranspose_mul_mulVec_dot hA B c u]
    simp only [quadForm_def, star_add, dotProduct_add, add_dotProduct, Matrix.mulVec_add]
    ring
  rw [quadFormRe_def, hq, Complex.add_re, quadFormRe_def, quadFormRe_def]

/-- Linear quadratic form lifting identity (`c = 0` specialization of
`quadFormRe_affine_eq_augBlockMatrix`). -/
theorem quadFormRe_linear_eq_augBlockMatrix {M N : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (B : Matrix (Fin M) (Fin N) ℂ) (u : Fin N → ℂ) :
    quadFormRe A (B *ᵥ u) =
      quadFormRe (augBlockMatrix (Bᴴ * A * B) 0) (augVec u) := by
  simpa using quadFormRe_affine_eq_augBlockMatrix hA B 0 u

/-- Linear sesquilinear form lifting identity for target cross-correlations. -/
theorem bilinearForm_linear_eq_augBlockMatrix {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (B₁ B₂ : Matrix (Fin M) (Fin N) ℂ) (u v : Fin N → ℂ) :
    bilinearForm A (B₁ *ᵥ u) (B₂ *ᵥ v) =
      bilinearForm (augBlockMatrix (B₁ᴴ * A * B₂) 0) (augVec u) (augVec v) := by
  rw [bilinearForm_augBlockMatrix]
  simp only [dotProduct_zero, star_zero, zero_dotProduct, add_zero, bilinearForm_def]
  rw [← Matrix.mulVec_mulVec, ← dotProduct_conjTranspose_mul_mulVec]

/-! ### Effective Channel Factorization in `conjPhaseVec φ` -/

private lemma diagonal_mulVec_comm {N : ℕ} (d x : Fin N → ℂ) :
    Matrix.diagonal d *ᵥ x = Matrix.diagonal x *ᵥ d := by
  ext n
  simp only [Matrix.mulVec_diagonal, mul_comm]

/-- Effective BS-to-CU channel expressed linearly in `conjPhaseVec φ`. -/
theorem effectiveCuChannel_eq_mulVec_add {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (φ : Fin N → ℝ) (k : Fin K) :
    effectiveCuChannel ch (phaseMatrix φ) k =
      (ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToCu k)) *ᵥ conjPhaseVec φ + ch.bsToCu k := by
  rw [effectiveCuChannel_def, ← Matrix.mulVec_mulVec, conjTranspose_phaseMatrix]
  have hdiag : (Matrix.diagonal fun n ↦ Complex.exp (-((φ n : ℂ) * Complex.I))) *ᵥ ch.irsToCu k =
      Matrix.diagonal (ch.irsToCu k) *ᵥ conjPhaseVec φ := by
    simpa [conjPhaseVec_def] using
      diagonal_mulVec_comm (fun n ↦ Complex.exp (-((φ n : ℂ) * Complex.I))) (ch.irsToCu k)
  rw [hdiag, Matrix.mulVec_mulVec]

/-- Effective BS-to-target channel expressed linearly in `conjPhaseVec φ`. -/
theorem effectiveTargetChannel_eq_mulVec {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (φ : Fin N → ℝ) (l : Fin L) :
    effectiveTargetChannel ch (phaseMatrix φ) l =
      (ch.bsToIrsᴴ * Matrix.diagonal (steeringVec ch l)) *ᵥ conjPhaseVec φ := by
  rw [effectiveTargetChannel_def, ← Matrix.mulVec_mulVec, conjTranspose_phaseMatrix]
  have hdiag : (Matrix.diagonal fun n ↦ Complex.exp (-((φ n : ℂ) * Complex.I))) *ᵥ
      steeringVec ch l = Matrix.diagonal (steeringVec ch l) *ᵥ conjPhaseVec φ := by
    simpa [conjPhaseVec_def] using
      diagonal_mulVec_comm (fun n ↦ Complex.exp (-((φ n : ℂ) * Complex.I))) (steeringVec ch l)
  rw [hdiag, Matrix.mulVec_mulVec]

/-- Effective BS-to-clutter channel expressed linearly in `conjPhaseVec φ`. -/
theorem effectiveClutterChannel_eq_mulVec_add {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (φ : Fin N → ℝ) (q : Fin Q) :
    effectiveClutterChannel ch (phaseMatrix φ) q =
      (ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToClutter q)) *ᵥ conjPhaseVec φ +
        ch.bsToClutter q := by
  rw [effectiveClutterChannel_def, ← Matrix.mulVec_mulVec, conjTranspose_phaseMatrix]
  have hdiag : (Matrix.diagonal fun n ↦ Complex.exp (-((φ n : ℂ) * Complex.I))) *ᵥ
      ch.irsToClutter q = Matrix.diagonal (ch.irsToClutter q) *ᵥ conjPhaseVec φ := by
    simpa [conjPhaseVec_def] using
      diagonal_mulVec_comm (fun n ↦ Complex.exp (-((φ n : ℂ) * Complex.I))) (ch.irsToClutter q)
  rw [hdiag, Matrix.mulVec_mulVec]

/-! ### $(0, 2\pi]$ Phase Extraction & Gaussian Randomization Projection -/

/-- Canonical angle wrapper shifting angles in $[-\pi, \pi]$ into $(0, 2\pi]$. -/
noncomputable def wrapAngleIoc (θ : ℝ) : ℝ :=
  if 0 < θ then θ else θ + 2 * Real.pi

lemma wrapAngleIoc_def (θ : ℝ) :
    wrapAngleIoc θ = if 0 < θ then θ else θ + 2 * Real.pi := rfl

/-- `wrapAngleIoc` preserves $e^{j\theta}$ identically for every real angle `θ`. -/
@[simp]
theorem exp_wrapAngleIoc_mul_I (θ : ℝ) :
    Complex.exp (((wrapAngleIoc θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [wrapAngleIoc_def]
  split_ifs with h
  · rfl
  · push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Any angle `θ ∈ [-π, π]` maps into `(0, 2π]` under `wrapAngleIoc`. -/
theorem wrapAngleIoc_mem_Ioc {θ : ℝ} (hlow : -Real.pi ≤ θ) (hhigh : θ ≤ Real.pi) :
    wrapAngleIoc θ ∈ Set.Ioc 0 (2 * Real.pi) := by
  rw [wrapAngleIoc_def]
  split_ifs with h
  · exact ⟨h, hhigh.trans (by linarith [Real.pi_pos])⟩
  · exact ⟨by linarith [Real.pi_pos], by linarith⟩

/-- Explicit IRS phase-angle extraction into $(0, 2\pi]^N$ from any $(N+1)$-dimensional vector
$\boldsymbol{u}$: $\phi_n = \mathrm{wrapAngleIoc}(-\arg(u_n \overline{u_{N+1}}))$. -/
noncomputable def extractUnitDiagPhase {N : ℕ} (u : Fin (N + 1) → ℂ) : Fin N → ℝ :=
  fun n ↦ wrapAngleIoc (-(Complex.arg (u (Fin.castSucc n) * star (u (Fin.last N)))))

/-- Every extracted phase angle lies in $(0, 2\pi]$. -/
theorem extractUnitDiagPhase_mem_Ioc {N : ℕ} (u : Fin (N + 1) → ℂ) (n : Fin N) :
    extractUnitDiagPhase u n ∈ Set.Ioc 0 (2 * Real.pi) := by
  set z := u (Fin.castSucc n) * star (u (Fin.last N))
  exact wrapAngleIoc_mem_Ioc (by linarith [Complex.arg_le_pi z])
    (by linarith [Complex.neg_pi_lt_arg z])

/-- Gaussian randomization phase projection into $(0, 2\pi]^N$: given any sample vector
$\boldsymbol{r} \in \mathbb{C}^{N+1}$, projects $[\boldsymbol{r}/r_{N+1}]_{(1:N)}$ onto
unit-modulus IRS phase angles. -/
noncomputable def gaussianProjectPhase {N : ℕ} (r : Fin (N + 1) → ℂ) : Fin N → ℝ :=
  fun n ↦ wrapAngleIoc (-(Complex.arg (r (Fin.castSucc n) / r (Fin.last N))))

/-- Every Gaussian-projected phase angle lies in $(0, 2\pi]$. -/
theorem gaussianProjectPhase_mem_Ioc {N : ℕ} (r : Fin (N + 1) → ℂ) (n : Fin N) :
    gaussianProjectPhase r n ∈ Set.Ioc 0 (2 * Real.pi) := by
  set z := r (Fin.castSucc n) / r (Fin.last N)
  exact wrapAngleIoc_mem_Ioc (by linarith [Complex.arg_le_pi z])
    (by linarith [Complex.neg_pi_lt_arg z])

private lemma norm_eq_one_of_mul_star_eq_one {z : ℂ} (h : z * star z = 1) : ‖z‖ = 1 := by
  have hsq : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hns : (Complex.normSq z : ℂ) = 1 := by
      rw [← Complex.mul_conj, starRingEnd_apply]
      exact h
    exact Complex.ofReal_inj.mp hns
  nlinarith [norm_nonneg z]

/-- Any $(N+1) \times (N+1)$ unit-diagonal positive-semidefinite matrix of rank at most `1`
factors as $\bar{\boldsymbol{\psi}}\bar{\boldsymbol{\psi}}^H$ for an explicit phase vector
$\boldsymbol{\varphi} \in (0, 2\pi]^N$. -/
theorem exists_augPhaseVec_of_posSemidef_unitDiag_rankOne {N : ℕ}
    {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hV : V.PosSemidef)
    (hdiag : ∀ n : Fin (N + 1), V n n = 1) (hrank : V.rank ≤ 1) :
    ∃ φ : Fin N → ℝ,
      (∀ n : Fin N, φ n ∈ Set.Ioc 0 (2 * Real.pi)) ∧
      Matrix.vecMulVec (augPhaseVec φ) (star (augPhaseVec φ)) = V := by
  obtain ⟨u, rfl⟩ := exists_vecMulVec_of_posSemidef_rank_le_one hV hrank
  have hunorm : ∀ n : Fin (N + 1), ‖u n‖ = 1 := fun n ↦
    norm_eq_one_of_mul_star_eq_one (by simpa [Matrix.vecMulVec_apply] using hdiag n)
  set φ := extractUnitDiagPhase u
  have haug_eq : ∀ p : Fin (N + 1), augPhaseVec φ p = u p * star (u (Fin.last N)) := by
    intro p
    induction p using Fin.lastCases with
    | last =>
      have hlast : u (Fin.last N) * star (u (Fin.last N)) = 1 := by
        simpa [Matrix.vecMulVec_apply] using hdiag (Fin.last N)
      rw [augPhaseVec_def, augVec_last, hlast]
    | cast n =>
      set zn : ℂ := u (Fin.castSucc n) * star (u (Fin.last N))
      have hzn : ‖zn‖ = 1 := by
        rw [norm_mul, norm_star, hunorm (Fin.castSucc n), hunorm (Fin.last N), mul_one]
      have hexp : Complex.exp ((Complex.arg zn : ℂ) * Complex.I) = zn := by
        simpa [hzn] using Complex.norm_mul_exp_arg_mul_I zn
      rw [augPhaseVec_def, augVec_castSucc, conjPhaseVec_apply]
      have hneg_exp : Complex.exp (-((φ n : ℂ) * Complex.I)) =
          star (Complex.exp ((φ n : ℂ) * Complex.I)) := by
        rw [RCLike.star_def, ← Complex.exp_conj]
        simp
      rw [hneg_exp]
      dsimp only [φ, extractUnitDiagPhase]
      rw [exp_wrapAngleIoc_mul_I]
      have hconj : star (Complex.exp (((-(Complex.arg zn) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp ((Complex.arg zn : ℂ) * Complex.I) := by
        rw [RCLike.star_def, ← Complex.exp_conj]
        congr 1
        push_cast
        simp
      rw [hconj]
      exact hexp
  refine ⟨φ, extractUnitDiagPhase_mem_Ioc u, ?_⟩
  ext p q
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, haug_eq]
  have hlast : star (u (Fin.last N)) * u (Fin.last N) = 1 := by
    rw [mul_comm]
    simpa [Matrix.vecMulVec_apply] using hdiag (Fin.last N)
  calc (u p * star (u (Fin.last N))) * star (u q * star (u (Fin.last N)))
      = u p * (star (u (Fin.last N)) * u (Fin.last N)) * star (u q) := by
        rw [star_mul, star_star]; ring
    _ = u p * 1 * star (u q) := by rw [hlast]
    _ = u p * star (u q) := by ring

end Papers.arxiv_2208_03970
