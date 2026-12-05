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

public import Papers.arxiv_2205_04080.GaussianSkewInformation

/-!
# Finite-Cutoff Thermal Fock State Bridge for Wigner–Yanase Skew Information

Formalizes the finite-cutoff Galerkin bridge on $\mathrm{span}\{|0\rangle, \dots, |N\rangle\}
\subset \Gamma_s(\mathbb{C})$ connecting `modePosOp`, `modeMomOp`, and `modeNumberState` to the
matrix Wigner–Yanase skew information and Luo uncertainty relation from
`Papers.«arxiv-2205.04080».GaussianSkewInformation` (Subsection 4.3 of Guofeng Zhang and Zhiyuan
Dong, *"Linear quantum systems: a tutorial"*, `arXiv:2205.04080v1`, under standard Lean axioms).

## Main declarations
- `thermalWeight`, `thermalCutoffNorm`, `thermalCutoffProb`, `thermalCutoffMat`,
  `truncPosMat`, `truncMomMat`: single-mode thermal Fock weights and truncated quadrature matrices.
- `thermalCutoffMat_luo_and_heisenberg`, `quantumVariance_thermalCutoffMat_truncPosMat`,
  `quantumVariance_thermalCutoffMat_truncMomMat`,
  `wignerYanaseSkewInfo_thermalCutoffMat_truncPosMat`,
  `wignerYanaseSkewInfo_thermalCutoffMat_truncMomMat`, `trace_thermalCutoffMat_comm_truncPos_mom`.
- `tendsto_thermalCutoffNorm`, `tendsto_quantumVariance_thermalCutoffMat`,
  `tendsto_wignerYanaseSkewInfo_thermalCutoffMat`,
  `tendsto_luoUncertainty_and_comm_thermalCutoffMat`.
-/

public section

namespace Papers.arxiv_2205_04080

open Matrix SymmetricFock Filter Topology
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder

section FiniteCutoffThermalBridge

/-- Orthonormality of single-mode Fock number states $|a\rangle, |b\rangle \in
\Gamma_s(\mathbb{C})$. -/
theorem inner_modeNumberState_fin1 (a b : ℕ) :
    ⟪modeNumberState (0 : Fin 1) a, modeNumberState (0 : Fin 1) b⟫_ℂ =
      if a = b then 1 else 0 := by
  rw [lp.inner_eq_tsum]
  have hterm : ∀ n : ℕ,
      ⟪modeNumberState (0 : Fin 1) a n, modeNumberState (0 : Fin 1) b n⟫_ℂ =
        if n = a then (if a = b then 1 else 0) else 0 := fun n ↦
    if hna : n = a then by
      subst hna
      exact if hab : n = b then by
        subst hab; simp [modeNumberState_def, sectorIncl_apply_same]
      else by simp [modeNumberState_def, sectorIncl_apply_of_ne hab, hab]
    else by simp [modeNumberState_def, sectorIncl_apply_of_ne hna, hna]
  simp_rw [hterm, tsum_ite_eq]

/-- Single-mode thermal Fock weight $p_k(t) = (1 - t^2) t^{2k}$ for $t \in [0, 1)$. -/
def thermalWeight (t : ℝ) (k : ℕ) : ℝ := (1 - t ^ 2) * (t ^ 2) ^ k

theorem thermalWeight_def (t : ℝ) (k : ℕ) :
    thermalWeight t k = (1 - t ^ 2) * (t ^ 2) ^ k := by rfl

/-- Finite-cutoff normalization constant $Z_N(t) = \sum_{j=0}^N (1 - t^2) t^{2j}$. -/
def thermalCutoffNorm (N : ℕ) (t : ℝ) : ℝ := ∑ j : Fin (N + 1), thermalWeight t j.1

theorem thermalCutoffNorm_def (N : ℕ) (t : ℝ) :
    thermalCutoffNorm N t = ∑ j : Fin (N + 1), thermalWeight t j.1 := by rfl

/-- Normalized finite-cutoff thermal Fock eigenvalue $p_{N,k}(t) = p_k(t) / Z_N(t)$. -/
noncomputable def thermalCutoffProb (N : ℕ) (t : ℝ) (k : Fin (N + 1)) : ℝ :=
  thermalWeight t k.1 / thermalCutoffNorm N t

theorem thermalCutoffProb_def (N : ℕ) (t : ℝ) (k : Fin (N + 1)) :
    thermalCutoffProb N t k = thermalWeight t k.1 / thermalCutoffNorm N t := by rfl

/-- Finite-cutoff Fock thermal density matrix $\rho_N(t) = \mathrm{diag}(p_{N,0}(t), \dots,
p_{N,N}(t))$ on $\mathbb{C}^{N+1}$. -/
noncomputable def thermalCutoffMat (N : ℕ) (t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal fun k ↦ (thermalCutoffProb N t k : ℂ)

theorem thermalCutoffMat_def (N : ℕ) (t : ℝ) :
    thermalCutoffMat N t = Matrix.diagonal fun k ↦ (thermalCutoffProb N t k : ℂ) := by rfl

/-- Finite-cutoff Galerkin matrix of the single-mode position quadrature $\mathbf{q}_0$ on
$\mathrm{span}\{|0\rangle, \dots, |N\rangle\}$. -/
noncomputable def truncPosMat (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun i j ↦
    ⟪modeNumberState (0 : Fin 1) i.1,
      modePosOp 0 ⟨modeNumberState 0 j.1, modeNumberState_mem_numberOpSqrt_domain 0 j.1⟩⟫_ℂ

/-- Finite-cutoff Galerkin matrix of the single-mode momentum quadrature $\mathbf{p}_0$ on
$\mathrm{span}\{|0\rangle, \dots, |N\rangle\}$. -/
noncomputable def truncMomMat (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun i j ↦
    ⟪modeNumberState (0 : Fin 1) i.1,
      modeMomOp 0 ⟨modeNumberState 0 j.1, modeNumberState_mem_numberOpSqrt_domain 0 j.1⟩⟫_ℂ

private lemma thermalWeight_nonneg {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    0 ≤ thermalWeight t k := by
  have ht2_1 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  exact mul_nonneg (by linarith) (pow_nonneg (sq_nonneg t) k)

private lemma thermalCutoffNorm_pos {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (N : ℕ) :
    0 < thermalCutoffNorm N t := by
  rw [thermalCutoffNorm, Fin.sum_univ_succ]
  have h0 : thermalWeight t (0 : Fin (N + 1)).1 = 1 - t ^ 2 := by simp [thermalWeight]
  have ht2_1 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have htail : 0 ≤ ∑ x : Fin N, thermalWeight t x.succ.1 :=
    Finset.sum_nonneg fun _ _ ↦ thermalWeight_nonneg ht _
  linarith

private lemma thermalCutoffProb_nonneg {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (N : ℕ)
    (k : Fin (N + 1)) : 0 ≤ thermalCutoffProb N t k :=
  div_nonneg (thermalWeight_nonneg ht k.1) (thermalCutoffNorm_pos ht N).le

private lemma sum_thermalCutoffProb {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (N : ℕ) :
    ∑ k : Fin (N + 1), thermalCutoffProb N t k = 1 := by
  simp only [thermalCutoffProb, ← Finset.sum_div]
  exact div_self (thermalCutoffNorm_pos ht N).ne'

/-- Positive semidefiniteness of `thermalCutoffMat N t` for $t \in [0, 1)$. -/
theorem thermalCutoffMat_posSemidef {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (N : ℕ) :
    (thermalCutoffMat N t).PosSemidef :=
  PosSemidef.diagonal fun k ↦ by
    simpa [Complex.nonneg_iff] using thermalCutoffProb_nonneg ht N k

/-- Unit trace $\mathrm{Tr}(\rho_N(t)) = 1$ for `thermalCutoffMat N t` when $t \in [0, 1)$. -/
theorem thermalCutoffMat_trace {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (N : ℕ) :
    (thermalCutoffMat N t).trace = 1 := by
  rw [thermalCutoffMat, trace_diagonal, ← Complex.ofReal_sum, sum_thermalCutoffProb ht N,
    Complex.ofReal_one]

/-- Exact diagonal matrix square root of `thermalCutoffMat N t`. -/
theorem cfcSqrt_thermalCutoffMat {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (N : ℕ) :
    CFC.sqrt (thermalCutoffMat N t) =
      Matrix.diagonal fun k : Fin (N + 1) ↦ ((Real.sqrt (thermalCutoffProb N t k) : ℝ) : ℂ) := by
  let S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    Matrix.diagonal fun k ↦ ((Real.sqrt (thermalCutoffProb N t k) : ℝ) : ℂ)
  refine CFC.sqrt_unique (b := S) ?_ ?_
  · rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [thermalCutoffMat, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (thermalCutoffProb_nonneg ht N i)]
    · simp [thermalCutoffMat, hij]
  · rw [Matrix.nonneg_iff_posSemidef]
    exact PosSemidef.diagonal fun k ↦ by simp [Complex.nonneg_iff]

private lemma tridiag_quad_entry {N : ℕ}
    (op : (numberOpSqrt (H := EuclideanSpace ℂ (Fin 1))).domain → ModeFock (Fin 1))
    (c₁ c₂ : ℂ)
    (hop : ∀ n : ℕ, op ⟨modeNumberState 0 n, modeNumberState_mem_numberOpSqrt_domain 0 n⟩ =
      c₁ • createOpLinear (modeBasis 0)
        ⟨modeNumberState 0 n, modeNumberState_mem_numberOpSqrt_domain 0 n⟩ +
      c₂ • annihilOpLinear (modeBasis 0)
        ⟨modeNumberState 0 n, modeNumberState_mem_numberOpSqrt_domain 0 n⟩)
    (i j : Fin (N + 1)) :
    ⟪modeNumberState (0 : Fin 1) i.1,
      op ⟨modeNumberState 0 j.1, modeNumberState_mem_numberOpSqrt_domain 0 j.1⟩⟫_ℂ =
      if i.1 = j.1 + 1 then c₁ * ((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ)
      else if j.1 = i.1 + 1 then c₂ * ((Real.sqrt (i.1 + 1 : ℝ) : ℝ) : ℂ)
      else 0 := by
  let ket (n : ℕ) : (numberOpSqrt (H := EuclideanSpace ℂ (Fin 1))).domain :=
    ⟨modeNumberState 0 n, modeNumberState_mem_numberOpSqrt_domain 0 n⟩
  have hcr : createOpLinear (modeBasis 0) (ket j.1) =
      ((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ) • modeNumberState 0 (j.1 + 1) :=
    modeCreateOp_numberState 0 j.1
  have han : annihilOpLinear (modeBasis 0) (ket j.1) =
      ((Real.sqrt (j.1 : ℝ) : ℝ) : ℂ) • modeNumberState 0 (j.1 - 1) := by
    cases hj : j.1 with
    | zero =>
      rw [show ket 0 = ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ from
        Subtype.ext (modeNumberState_zero 0).symm]
      exact (annihilOp_vacuum (modeBasis 0)).trans (by simp)
    | succ m =>
      rw [Nat.cast_add_one]
      exact modeAnnihilOp_numberState_succ 0 m
  rw [hop j.1, inner_add_right, inner_smul_right, inner_smul_right, hcr, han,
    inner_smul_right, inner_smul_right, inner_modeNumberState_fin1, inner_modeNumberState_fin1]
  by_cases h1 : i.1 = j.1 + 1
  · have hne1 : i.1 ≠ j.1 - 1 := by omega
    have hne2 : j.1 ≠ i.1 + 1 := by omega
    simp only [eq_true h1, eq_false hne1, ↓reduceIte, mul_one, mul_zero, add_zero]
  · by_cases h2 : j.1 = i.1 + 1
    · have heq : i.1 = j.1 - 1 := by omega
      have hjr : (j.1 : ℝ) = (i.1 : ℝ) + 1 := by exact_mod_cast h2
      simp only [eq_false h1, eq_true heq, eq_true h2, ↓reduceIte, mul_zero, mul_one, zero_add,
        hjr]
    · by_cases hj0 : j.1 = 0
      · have hne1 : i.1 ≠ 1 := by omega
        simp [hj0, hne1]
      · have hne1 : i.1 ≠ j.1 - 1 := by omega
        simp only [eq_false h1, eq_false hne1, eq_false h2, ↓reduceIte, mul_zero, add_zero]

/-- Closed-form tridiagonal matrix entries of `truncPosMat N`. -/
theorem truncPosMat_apply (N : ℕ) (i j : Fin (N + 1)) :
    truncPosMat N i j =
      if i.1 = j.1 + 1 then ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ)
      else if j.1 = i.1 + 1 then ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt (i.1 + 1 : ℝ) : ℝ) : ℂ)
      else 0 :=
  tridiag_quad_entry (modePosOp 0) ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ)
    (fun n ↦
      (congrArg (((1 / Real.sqrt 2 : ℝ) : ℂ) • ·)
        (fieldOp_apply (modeBasis 0)
          ⟨modeNumberState 0 n, modeNumberState_mem_numberOpSqrt_domain 0 n⟩)).trans
        (smul_add _ _ _)) i j

/-- Closed-form tridiagonal matrix entries of `truncMomMat N`. -/
theorem truncMomMat_apply (N : ℕ) (i j : Fin (N + 1)) :
    truncMomMat N i j =
      if i.1 = j.1 + 1 then
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) * ((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ)
      else if j.1 = i.1 + 1 then
        -(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) * ((Real.sqrt (i.1 + 1 : ℝ) : ℝ) : ℂ)
      else 0 :=
  tridiag_quad_entry (modeMomOp 0) (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)
    (-(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I))
    (fun n ↦
      (congrArg ((((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) • ·)
        (antiFieldOp_apply (modeBasis 0)
          ⟨modeNumberState 0 n, modeNumberState_mem_numberOpSqrt_domain 0 n⟩)).trans
        (by rw [smul_sub, sub_eq_add_neg, neg_smul]; rfl)) i j

private lemma isHermitian_tridiag {N : ℕ} (c : ℂ) (X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hX : ∀ i j, X i j =
      if i.1 = j.1 + 1 then c * ((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ)
      else if j.1 = i.1 + 1 then star c * ((Real.sqrt (i.1 + 1 : ℝ) : ℝ) : ℂ)
      else 0) : X.IsHermitian := by
  change Xᴴ = X
  ext i j
  rw [conjTranspose_apply, hX j i, hX i j]
  by_cases h1 : i.1 = j.1 + 1
  · have h2 : j.1 ≠ i.1 + 1 := by omega
    simp [eq_true h1, eq_false h2]
  · by_cases h2 : j.1 = i.1 + 1
    · simp [eq_false h1, eq_true h2]
    · simp [eq_false h1, eq_false h2]

/-- `truncPosMat N` is Hermitian for every cutoff `N`. -/
theorem isHermitian_truncPosMat (N : ℕ) : (truncPosMat N).IsHermitian :=
  isHermitian_tridiag ((1 / Real.sqrt 2 : ℝ) : ℂ) (truncPosMat N) fun i j ↦ by
    simpa using truncPosMat_apply N i j

/-- `truncMomMat N` is Hermitian for every cutoff `N`. -/
theorem isHermitian_truncMomMat (N : ℕ) : (truncMomMat N).IsHermitian :=
  isHermitian_tridiag (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) (truncMomMat N) fun i j ↦ by
    simpa [Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_mul] using
      truncMomMat_apply N i j

/-- Direct instantiation of Luo's uncertainty relation (`luo_uncertainty_relation`) and Heisenberg's
uncertainty bound (`heisenberg_density_uncertainty`) on the finite-cutoff Fock thermal state
`thermalCutoffMat N t` and truncated quadratures `(truncPosMat N, truncMomMat N)` for every `N`. -/
theorem thermalCutoffMat_luo_and_heisenberg {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (N : ℕ) :
    (1 / 4 : ℝ) * ‖(thermalCutoffMat N t * (truncPosMat N * truncMomMat N -
        truncMomMat N * truncPosMat N)).trace‖ ^ 2 ≤
      luoUncertainty (thermalCutoffMat N t) (truncPosMat N) *
        luoUncertainty (thermalCutoffMat N t) (truncMomMat N) ∧
    (1 / 2 : ℝ) * ‖(thermalCutoffMat N t * (truncPosMat N * truncMomMat N -
        truncMomMat N * truncPosMat N)).trace‖ ≤
      Real.sqrt (quantumVariance (thermalCutoffMat N t) (truncPosMat N)) *
        Real.sqrt (quantumVariance (thermalCutoffMat N t) (truncMomMat N)) :=
  ⟨luo_uncertainty_relation (thermalCutoffMat_posSemidef ht N) (thermalCutoffMat_trace ht N)
      (isHermitian_truncPosMat N) (isHermitian_truncMomMat N),
    heisenberg_density_uncertainty (thermalCutoffMat_posSemidef ht N) (thermalCutoffMat_trace ht N)
      (isHermitian_truncPosMat N) (isHermitian_truncMomMat N)⟩

private lemma sq_mul_sqrt_nat_add_one (k : ℕ) :
    ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) = ((k + 1 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]

private lemma norm_sq_invSqrt2C : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
    Real.sq_sqrt (by norm_num)]

private lemma invSqrt2_sq_C :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma invSqrt2I_mul_neg_C :
    (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) *
      (-(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)) = (1 / 2 : ℂ) := by
  linear_combination (1 / 2 : ℂ) * Complex.I_sq.symm + (-Complex.I * Complex.I) * invSqrt2_sq_C

/-- Diagonal entries of a zero-diagonal tridiagonal matrix and its square. -/
theorem diag_tridiag_mul_self (N : ℕ) (c₁ c₂ : ℂ) (hc : c₁ * c₂ = (1 / 2 : ℂ))
    (X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hX : ∀ i j, X i j =
      if i.1 = j.1 + 1 then c₁ * ((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ)
      else if j.1 = i.1 + 1 then c₂ * ((Real.sqrt (i.1 + 1 : ℝ) : ℝ) : ℂ)
      else 0) :
    (∀ k : Fin (N + 1), X k k = 0) ∧
    (∀ k : Fin (N + 1), (X ^ 2) k k =
      (((if k.1 < N then (k.1 : ℝ) + 1 / 2 else (N : ℝ) / 2) : ℝ) : ℂ)) := by
  refine ⟨fun k ↦ by rw [hX k k]; simp, fun k ↦ ?_⟩
  rw [sq, Matrix.mul_apply]
  have hterm : ∀ j : Fin (N + 1), X k j * X j k =
      (if j.1 = k.1 + 1 then ((1 / 2 : ℝ) : ℂ) * ((k.1 + 1 : ℝ) : ℂ) else 0) +
      (if k.1 = j.1 + 1 then ((1 / 2 : ℝ) : ℂ) * ((j.1 + 1 : ℝ) : ℂ) else 0) := fun j ↦ by
    rw [hX k j, hX j k]
    by_cases h1 : j.1 = k.1 + 1
    · have h2 : k.1 ≠ j.1 + 1 := by omega
      have h3 : j.1 ≠ k.1 + 1 → False := fun h ↦ h h1
      simp only [eq_false h2, eq_true h1, ↓reduceIte]
      calc (c₂ * ((Real.sqrt (k.1 + 1 : ℝ) : ℝ) : ℂ)) *
            (c₁ * ((Real.sqrt (k.1 + 1 : ℝ) : ℝ) : ℂ))
          = (c₁ * c₂) * (((Real.sqrt (k.1 + 1 : ℝ) : ℝ) : ℂ) *
              ((Real.sqrt (k.1 + 1 : ℝ) : ℝ) : ℂ)) := by ring
        _ = ((1 / 2 : ℝ) : ℂ) * ((k.1 + 1 : ℝ) : ℂ) + 0 := by
            rw [hc, sq_mul_sqrt_nat_add_one]; norm_num
    · by_cases h2 : k.1 = j.1 + 1
      · simp only [eq_false h1, eq_true h2, ↓reduceIte]
        calc (c₁ * ((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ)) *
              (c₂ * ((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ))
            = (c₁ * c₂) * (((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ) *
                ((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ)) := by ring
          _ = 0 + ((1 / 2 : ℝ) : ℂ) * ((j.1 + 1 : ℝ) : ℂ) := by
            rw [hc, sq_mul_sqrt_nat_add_one]; norm_num
      · simp only [eq_false h1, eq_false h2, ↓reduceIte, mul_zero, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin (N + 1),
      if j.1 = k.1 + 1 then ((1 / 2 : ℝ) : ℂ) * ((k.1 + 1 : ℝ) : ℂ) else 0) =
      if k.1 < N then ((1 / 2 : ℝ) : ℂ) * ((k.1 + 1 : ℝ) : ℂ) else 0 := by
    by_cases hk : k.1 < N
    · rw [Finset.sum_eq_single ⟨k.1 + 1, by omega⟩]
      · simp [eq_true hk]
      · intro j _ hj; simp [show j.1 ≠ k.1 + 1 from fun h ↦ hj (Fin.ext h)]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [eq_false hk]
      · intro j _; simp [show j.1 ≠ k.1 + 1 by omega]
  have hs2 : (∑ j : Fin (N + 1),
      if k.1 = j.1 + 1 then ((1 / 2 : ℝ) : ℂ) * ((j.1 + 1 : ℝ) : ℂ) else 0) =
      if 0 < k.1 then ((1 / 2 : ℝ) : ℂ) * ((k.1 : ℝ) : ℂ) else 0 := by
    by_cases hk0 : 0 < k.1
    · rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
      · simp [eq_true hk0, Nat.sub_add_cancel hk0, Nat.cast_sub hk0]
      · intro j _ hj
        have hne : j.1 ≠ k.1 - 1 := fun h ↦ hj (Fin.ext h)
        simp [show k.1 ≠ j.1 + 1 by omega]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [eq_false hk0]
      · intro j _; simp [show k.1 ≠ j.1 + 1 by omega]
  rw [hs1, hs2]
  by_cases hk : k.1 < N <;> by_cases hk0 : 0 < k.1
  · simp [eq_true hk, eq_true hk0]; ring
  · have hkz : k.1 = 0 := by omega
    have h0N : 0 < N := by omega
    simp [hkz, eq_true h0N]
  · have hkN : k.1 = N := by omega
    have h0N : 0 < N := by omega
    simp [hkN, eq_true h0N]; ring
  · have hN0 : N = 0 := by omega
    have hkz : k.1 = 0 := by omega
    simp [hN0, hkz]

private lemma skewInfo_diag_tridiag {N : ℕ} {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (hX_herm : X.IsHermitian) (c₁ c₂ : ℂ)
    (hc₁ : ‖c₁‖ ^ 2 = 1 / 2) (hc₂ : ‖c₂‖ ^ 2 = 1 / 2)
    (hX : ∀ i j, X i j =
      if i.1 = j.1 + 1 then c₁ * ((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ)
      else if j.1 = i.1 + 1 then c₂ * ((Real.sqrt (i.1 + 1 : ℝ) : ℝ) : ℂ)
      else 0) :
    wignerYanaseSkewInfo (thermalCutoffMat N t) X =
      (1 / 2 : ℝ) * ∑ k : Fin N,
        (Real.sqrt (thermalCutoffProb N t k.castSucc) -
          Real.sqrt (thermalCutoffProb N t k.succ)) ^ 2 * ((k.1 : ℝ) + 1) := by
  let s : Fin (N + 1) → ℝ := fun k ↦ Real.sqrt (thermalCutoffProb N t k)
  let S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := diagonal fun k ↦ (s k : ℂ)
  have hS : CFC.sqrt (thermalCutoffMat N t) = S := cfcSqrt_thermalCutoffMat ht N
  rw [wignerYanaseSkewInfo_eq_half_hs hX_herm, hS, hs_trace_re, Finset.sum_comm]
  have hcomm_entry : ∀ j i : Fin (N + 1),
      ‖(S * X - X * S) j i‖ ^ 2 = (s j - s i) ^ 2 * ‖X j i‖ ^ 2 := fun j i ↦ by
    simp only [S, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [show (s j : ℂ) * X j i - X j i * (s i : ℂ) = ((s j - s i : ℝ) : ℂ) * X j i by
        push_cast; ring,
      norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have hX_norm : ∀ j i : Fin (N + 1), ‖X j i‖ ^ 2 =
      (if j.1 + 1 = i.1 then ((j.1 : ℝ) + 1) / 2 else 0) +
      (if i.1 + 1 = j.1 then ((i.1 : ℝ) + 1) / 2 else 0) := fun j i ↦ by
    rw [hX j i]
    by_cases h1 : j.1 = i.1 + 1
    · have h2 : j.1 + 1 ≠ i.1 := by omega
      have h3 : i.1 + 1 = j.1 := h1.symm
      simp only [eq_true h1, eq_false h2, eq_true h3, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, hc₁,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ i.1 + 1)]
      ring
    · by_cases h2 : j.1 + 1 = i.1
      · have h1' : i.1 = j.1 + 1 := h2.symm
        have h3 : i.1 + 1 ≠ j.1 := by omega
        simp only [eq_false h1, eq_true h1', eq_true h2, eq_false h3, ↓reduceIte, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, hc₂,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ j.1 + 1)]
        ring
      · have h1' : i.1 ≠ j.1 + 1 := by omega
        have h3 : i.1 + 1 ≠ j.1 := by omega
        simp only [eq_false h1, eq_false h1', eq_false h2, eq_false h3, ↓reduceIte, norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have hsplit : (∑ y : Fin (N + 1), ∑ x : Fin (N + 1), ‖(S * X - X * S) y x‖ ^ 2) =
      (∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
        if j.1 + 1 = i.1 then (s j - s i) ^ 2 * (((j.1 : ℝ) + 1) / 2) else 0) +
      (∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
        if i.1 + 1 = j.1 then (s j - s i) ^ 2 * (((i.1 : ℝ) + 1) / 2) else 0) := by
    simp_rw [hcomm_entry, hX_norm, mul_add, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      split_ifs <;> simp
  have hsumA : (∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
      if j.1 + 1 = i.1 then (s j - s i) ^ 2 * (((j.1 : ℝ) + 1) / 2) else 0) =
      ∑ k : Fin N, (s k.castSucc - s k.succ) ^ 2 * (((k.1 : ℝ) + 1) / 2) := by
    have hinner : ∀ j : Fin (N + 1),
        (∑ i : Fin (N + 1),
          if j.1 + 1 = i.1 then (s j - s i) ^ 2 * (((j.1 : ℝ) + 1) / 2) else 0) =
          ∑ i : Fin N,
            if j.1 = i.1 then (s j - s i.succ) ^ 2 * (((j.1 : ℝ) + 1) / 2) else 0 := fun j ↦ by
      rw [Fin.sum_univ_succ]; simp [Nat.add_right_cancel_iff]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i.castSucc]
    · simp
    · intro j _ hj; simp [show j.1 ≠ i.1 from fun h ↦ hj (Fin.ext h)]
    · simp
  have hsumB : (∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
      if i.1 + 1 = j.1 then (s j - s i) ^ 2 * (((i.1 : ℝ) + 1) / 2) else 0) =
      ∑ k : Fin N, (s k.castSucc - s k.succ) ^ 2 * (((k.1 : ℝ) + 1) / 2) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Finset.sum_const_zero, zero_add, Fin.val_succ, Nat.add_right_cancel_iff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k.castSucc]
    · simp [sub_sq_comm]
    · intro i _ hi; simp [show i.1 ≠ k.1 from fun h ↦ hi (Fin.ext h)]
    · simp
  rw [hsplit, hsumA, hsumB, ← two_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by dsimp [s]; ring

private lemma quantumVariance_thermalCutoffMat_tridiag (N : ℕ) (t : ℝ) (c₁ c₂ : ℂ)
    (hc : c₁ * c₂ = (1 / 2 : ℂ)) (X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hX : ∀ i j, X i j =
      if i.1 = j.1 + 1 then c₁ * ((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ)
      else if j.1 = i.1 + 1 then c₂ * ((Real.sqrt (i.1 + 1 : ℝ) : ℝ) : ℂ)
      else 0) :
    quantumVariance (thermalCutoffMat N t) X =
      (∑ k : Fin N, thermalCutoffProb N t k.castSucc * ((k.1 : ℝ) + 1 / 2)) +
        thermalCutoffProb N t (Fin.last N) * ((N : ℝ) / 2) := by
  have hd := diag_tridiag_mul_self N c₁ c₂ hc X hX
  have hmean : (thermalCutoffMat N t * X).trace = 0 := by
    simp_rw [thermalCutoffMat, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hd.1 k]
  rw [quantumVariance_def]
  simp only [hmean, Complex.zero_re, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero]
  simp_rw [thermalCutoffMat, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, hd.2,
    Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Fin.sum_univ_castSucc]
  simp

/-- Exact finite-cutoff quantum variance of `truncPosMat N` in `thermalCutoffMat N t`. -/
theorem quantumVariance_thermalCutoffMat_truncPosMat {t : ℝ} (_ht : t ∈ Set.Ico (0 : ℝ) 1)
    (N : ℕ) :
    quantumVariance (thermalCutoffMat N t) (truncPosMat N) =
      (∑ k : Fin N, thermalCutoffProb N t k.castSucc * ((k.1 : ℝ) + 1 / 2)) +
        thermalCutoffProb N t (Fin.last N) * ((N : ℝ) / 2) :=
  quantumVariance_thermalCutoffMat_tridiag N t _ _ invSqrt2_sq_C (truncPosMat N)
    (truncPosMat_apply N)

/-- Exact finite-cutoff quantum variance of `truncMomMat N` in `thermalCutoffMat N t`. -/
theorem quantumVariance_thermalCutoffMat_truncMomMat {t : ℝ} (_ht : t ∈ Set.Ico (0 : ℝ) 1)
    (N : ℕ) :
    quantumVariance (thermalCutoffMat N t) (truncMomMat N) =
      (∑ k : Fin N, thermalCutoffProb N t k.castSucc * ((k.1 : ℝ) + 1 / 2)) +
        thermalCutoffProb N t (Fin.last N) * ((N : ℝ) / 2) :=
  quantumVariance_thermalCutoffMat_tridiag N t _ _ invSqrt2I_mul_neg_C (truncMomMat N)
    (truncMomMat_apply N)

/-- Exact finite-cutoff Wigner–Yanase skew information of `truncPosMat N` in
`thermalCutoffMat N t`. -/
theorem wignerYanaseSkewInfo_thermalCutoffMat_truncPosMat {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (N : ℕ) :
    wignerYanaseSkewInfo (thermalCutoffMat N t) (truncPosMat N) =
      (1 / 2 : ℝ) * ∑ k : Fin N,
        (Real.sqrt (thermalCutoffProb N t k.castSucc) -
          Real.sqrt (thermalCutoffProb N t k.succ)) ^ 2 * ((k.1 : ℝ) + 1) :=
  skewInfo_diag_tridiag ht (truncPosMat N) (isHermitian_truncPosMat N)
    ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) norm_sq_invSqrt2C norm_sq_invSqrt2C
    (truncPosMat_apply N)

/-- Exact finite-cutoff Wigner–Yanase skew information of `truncMomMat N` in
`thermalCutoffMat N t`. -/
theorem wignerYanaseSkewInfo_thermalCutoffMat_truncMomMat {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (N : ℕ) :
    wignerYanaseSkewInfo (thermalCutoffMat N t) (truncMomMat N) =
      (1 / 2 : ℝ) * ∑ k : Fin N,
        (Real.sqrt (thermalCutoffProb N t k.castSucc) -
          Real.sqrt (thermalCutoffProb N t k.succ)) ^ 2 * ((k.1 : ℝ) + 1) := by
  have hcp : ‖((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I‖ ^ 2 = 1 / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one]; exact norm_sq_invSqrt2C
  exact skewInfo_diag_tridiag ht (truncMomMat N) (isHermitian_truncMomMat N)
    (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) (-(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I))
    hcp (by rwa [norm_neg]) (truncMomMat_apply N)

/-- Diagonal entries of the truncated canonical commutator `[Q_N, P_N]`. -/
theorem diag_truncPos_comm_truncMom (N : ℕ) (k : Fin (N + 1)) :
    (truncPosMat N * truncMomMat N - truncMomMat N * truncPosMat N) k k =
      Complex.I * (((if k.1 < N then (1 : ℝ) else -(N : ℝ)) : ℝ) : ℂ) := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin (N + 1),
      truncPosMat N k j * truncMomMat N j k - truncMomMat N k j * truncPosMat N j k =
        (if j.1 = k.1 + 1 then Complex.I * ((k.1 + 1 : ℝ) : ℂ) else 0) +
        (if k.1 = j.1 + 1 then -Complex.I * ((j.1 + 1 : ℝ) : ℂ) else 0) := fun j ↦ by
    rw [truncPosMat_apply N k j, truncMomMat_apply N j k, truncMomMat_apply N k j,
      truncPosMat_apply N j k]
    by_cases h1 : j.1 = k.1 + 1
    · have h2 : k.1 ≠ j.1 + 1 := by omega
      simp only [eq_false h2, eq_true h1, ↓reduceIte]
      calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt (k.1 + 1 : ℝ) : ℝ) : ℂ) *
            ((((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) *
              ((Real.sqrt (k.1 + 1 : ℝ) : ℝ) : ℂ)) -
            (-(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) *
                ((Real.sqrt (k.1 + 1 : ℝ) : ℝ) : ℂ)) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt (k.1 + 1 : ℝ) : ℝ) : ℂ))
          = (2 * Complex.I) *
              ((((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                (((Real.sqrt (k.1 + 1 : ℝ) : ℝ) : ℂ) *
                  ((Real.sqrt (k.1 + 1 : ℝ) : ℝ) : ℂ))) := by ring
        _ = (2 * Complex.I) * ((1 / 2 : ℂ) * ((k.1 + 1 : ℝ) : ℂ)) := by
            rw [invSqrt2_sq_C, sq_mul_sqrt_nat_add_one]
        _ = Complex.I * ((k.1 + 1 : ℝ) : ℂ) + 0 := by ring
    · by_cases h2 : k.1 = j.1 + 1
      · simp only [eq_false h1, eq_true h2, ↓reduceIte]
        calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ) *
              (-(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) *
                ((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ)) -
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) *
                ((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ) *
                (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ))
            = -(2 * Complex.I) *
                ((((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                  (((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ) *
                    ((Real.sqrt (j.1 + 1 : ℝ) : ℝ) : ℂ))) := by ring
          _ = -(2 * Complex.I) * ((1 / 2 : ℂ) * ((j.1 + 1 : ℝ) : ℂ)) := by
              rw [invSqrt2_sq_C, sq_mul_sqrt_nat_add_one]
          _ = 0 + -Complex.I * ((j.1 + 1 : ℝ) : ℂ) := by ring
      · simp only [eq_false h1, eq_false h2, ↓reduceIte, mul_zero, sub_self, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin (N + 1), if j.1 = k.1 + 1 then Complex.I * ((k.1 + 1 : ℝ) : ℂ) else 0) =
      if k.1 < N then Complex.I * ((k.1 + 1 : ℝ) : ℂ) else 0 := by
    by_cases hk : k.1 < N
    · rw [Finset.sum_eq_single ⟨k.1 + 1, by omega⟩]
      · simp [eq_true hk]
      · intro j _ hj; simp [show j.1 ≠ k.1 + 1 from fun h ↦ hj (Fin.ext h)]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [eq_false hk]
      · intro j _; simp [show j.1 ≠ k.1 + 1 by omega]
  have hs2 : (∑ j : Fin (N + 1),
      if k.1 = j.1 + 1 then -Complex.I * ((j.1 + 1 : ℝ) : ℂ) else 0) =
      if 0 < k.1 then -Complex.I * ((k.1 : ℝ) : ℂ) else 0 := by
    by_cases hk0 : 0 < k.1
    · rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
      · simp [eq_true hk0, Nat.sub_add_cancel hk0, Nat.cast_sub hk0]
      · intro j _ hj
        have hne : j.1 ≠ k.1 - 1 := fun h ↦ hj (Fin.ext h)
        simp [show k.1 ≠ j.1 + 1 by omega]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [eq_false hk0]
      · intro j _; simp [show k.1 ≠ j.1 + 1 by omega]
  rw [hs1, hs2]
  by_cases hk : k.1 < N <;> by_cases hk0 : 0 < k.1
  · simp [eq_true hk, eq_true hk0]; ring
  · have hkz : k.1 = 0 := by omega
    have h0N : 0 < N := by omega
    simp [hkz, eq_true h0N]
  · have hkN : k.1 = N := by omega
    have h0N : 0 < N := by omega
    simp [hkN, eq_true h0N]
  · have hN0 : N = 0 := by omega
    have hkz : k.1 = 0 := by omega
    simp [hN0, hkz]

/-- Exact finite-cutoff commutator expectation trace
$\mathrm{Tr}(\rho_N(t) [Q_N, P_N]) = \imath\bigl(1 - (N + 1) p_{N,N}(t)\bigr)$. -/
theorem trace_thermalCutoffMat_comm_truncPos_mom {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (N : ℕ) :
    (thermalCutoffMat N t * (truncPosMat N * truncMomMat N - truncMomMat N * truncPosMat N)).trace =
      Complex.I * ((1 - ((N : ℝ) + 1) * thermalCutoffProb N t (Fin.last N) : ℝ) : ℂ) := by
  simp_rw [thermalCutoffMat, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    diag_truncPos_comm_truncMom]
  rw [Fin.sum_univ_castSucc]
  have hsum_cast : ∑ k : Fin N, thermalCutoffProb N t k.castSucc =
      1 - thermalCutoffProb N t (Fin.last N) := by
    have h := sum_thermalCutoffProb ht N
    rw [Fin.sum_univ_castSucc] at h
    linarith
  have h1 : (∑ x : Fin N,
      (thermalCutoffProb N t x.castSucc : ℂ) * (Complex.I *
        ((if x.castSucc.1 < N then (1 : ℝ) else -(N : ℝ) : ℝ) : ℂ))) =
      Complex.I * ((∑ x : Fin N, thermalCutoffProb N t x.castSucc : ℝ) : ℂ) := by
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Complex.ofReal_one, mul_one,
      ← Finset.sum_mul, ← Complex.ofReal_sum]
    rw [mul_comm]
  have h2 : (thermalCutoffProb N t (Fin.last N) : ℂ) *
      (Complex.I * ((if (Fin.last N).1 < N then (1 : ℝ) else -(N : ℝ) : ℝ) : ℂ)) =
      Complex.I * ((-((N : ℝ) * thermalCutoffProb N t (Fin.last N)) : ℝ) : ℂ) := by
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, Complex.ofReal_neg,
      Complex.ofReal_natCast, Complex.ofReal_mul]
    ring
  rw [h1, h2, hsum_cast, ← mul_add, ← Complex.ofReal_add]
  congr 2; ring

/-- Geometric normalization sum $\sum_{k=0}^\infty p_k(t) = 1$ for $t \in [0, 1)$. -/
theorem hasSum_thermalWeight {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (thermalWeight t) 1 := by
  have ht2_0 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2_1 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have h1t2 : 0 < 1 - t ^ 2 := by linarith
  have h := (hasSum_geometric_of_lt_one ht2_0 ht2_1).mul_left (1 - t ^ 2)
  rwa [mul_inv_cancel₀ h1t2.ne'] at h

/-- Exact infinite thermal variance series $\sum_{k=0}^\infty p_k(t)(k + 1/2) =
\frac{1 + t^2}{2(1 - t^2)}$. -/
theorem hasSum_thermalWeight_var {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ thermalWeight t k * ((k : ℝ) + 1 / 2))
      ((1 + t ^ 2) / (2 * (1 - t ^ 2))) := by
  have ht2_0 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2_1 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have h1t2 : 0 < 1 - t ^ 2 := by linarith
  have hs_lin := hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_of_nonneg ht2_0] : ‖t ^ 2‖ < 1)
  have hs_geo := hasSum_geometric_of_lt_one ht2_0 ht2_1
  have hsum := (hs_lin.add (hs_geo.mul_left (1 / 2 : ℝ))).mul_left (1 - t ^ 2)
  convert hsum using 1
  · ext k; dsimp [thermalWeight]; ring
  · field_simp [h1t2.ne']; ring

/-- Exact infinite thermal skew-information series $\frac{1}{2}\sum_{k=0}^\infty (\sqrt{p_k} -
\sqrt{p_{k+1}})^2 (k + 1) = \frac{1 - t}{2(1 + t)}$. -/
theorem hasSum_thermalWeight_skew {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) *
      ((Real.sqrt (thermalWeight t k) - Real.sqrt (thermalWeight t (k + 1))) ^ 2 *
        ((k : ℝ) + 1)))
      ((1 - t) / (2 * (1 + t))) := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t < 1 := ht.2
  have ht2_0 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2_1 : t ^ 2 < 1 := by nlinarith
  have h1t2 : 0 < 1 - t ^ 2 := by linarith
  have hs_lin := hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_of_nonneg ht2_0] : ‖t ^ 2‖ < 1)
  have hs_geo := hasSum_geometric_of_lt_one ht2_0 ht2_1
  have hdiff : ∀ k : ℕ, (Real.sqrt (thermalWeight t k) - Real.sqrt (thermalWeight t (k + 1))) ^ 2 =
      (1 - t ^ 2) * (1 - t) ^ 2 * (t ^ 2) ^ k := fun k ↦ by
    have hpk : ∀ n : ℕ, Real.sqrt (thermalWeight t n) = Real.sqrt (1 - t ^ 2) * t ^ n := fun n ↦ by
      dsimp [thermalWeight]
      rw [Real.sqrt_mul h1t2.le, ← pow_mul, mul_comm 2 n, pow_mul,
        Real.sqrt_sq (pow_nonneg ht0 n)]
    rw [show Real.sqrt (thermalWeight t k) - Real.sqrt (thermalWeight t (k + 1)) =
        Real.sqrt (1 - t ^ 2) * (1 - t) * t ^ k by
      rw [hpk k, hpk (k + 1), pow_succ]; ring,
      mul_pow, mul_pow, Real.sq_sqrt h1t2.le, ← pow_mul, mul_comm k 2, pow_mul]
  have hsum := ((hs_lin.add hs_geo).mul_left ((1 / 2 : ℝ) * ((1 - t ^ 2) * (1 - t) ^ 2)))
  convert hsum using 1
  · ext k; rw [hdiff k]; ring
  · rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
    field_simp [show 1 + t ≠ 0 by linarith, show 1 - t ≠ 0 by linarith]; ring

/-- Convergence of the finite-cutoff normalization $Z_N(t) \to 1$ as $N \to \infty$. -/
theorem tendsto_thermalCutoffNorm {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun N ↦ thermalCutoffNorm N t) atTop (𝓝 1) := by
  have heq : (fun N ↦ thermalCutoffNorm N t) =
      fun N ↦ ∑ j ∈ Finset.range (N + 1), thermalWeight t j := by
    ext N; rw [thermalCutoffNorm, Fin.sum_univ_eq_sum_range]
  rw [heq]
  exact (hasSum_thermalWeight ht).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private lemma tendsto_thermalWeight_tail {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * thermalWeight t N) atTop (𝓝 0) := by
  have ht2_0 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2_1 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have hs_lin := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_of_nonneg ht2_0] : ‖t ^ 2‖ < 1)).summable
  have hs_geo := (hasSum_geometric_of_lt_one ht2_0 ht2_1).summable
  have h0 := ((hs_lin.add hs_geo).mul_left (1 - t ^ 2)).tendsto_atTop_zero
  refine h0.congr fun N ↦ ?_
  dsimp [thermalWeight]; ring

/-- Finite-cutoff convergence of quantum variance $V(\rho_N(t), Q_N), V(\rho_N(t), P_N) \to
\frac{1 + t^2}{2(1 - t^2)}$ as $N \to \infty$. -/
theorem tendsto_quantumVariance_thermalCutoffMat {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun N ↦ quantumVariance (thermalCutoffMat N t) (truncPosMat N)) atTop
      (𝓝 ((1 + t ^ 2) / (2 * (1 - t ^ 2)))) ∧
    Tendsto (fun N ↦ quantumVariance (thermalCutoffMat N t) (truncMomMat N)) atTop
      (𝓝 ((1 + t ^ 2) / (2 * (1 - t ^ 2)))) := by
  have h_eq : ∀ N : ℕ, quantumVariance (thermalCutoffMat N t) (truncPosMat N) =
      ((∑ k ∈ Finset.range N, thermalWeight t k * ((k : ℝ) + 1 / 2)) +
        thermalWeight t N * ((N : ℝ) / 2)) / thermalCutoffNorm N t := fun N ↦ by
    rw [quantumVariance_thermalCutoffMat_truncPosMat ht N]
    simp only [thermalCutoffProb, div_mul_eq_mul_div, ← Finset.sum_div, ← add_div,
      Fin.val_castSucc, Fin.val_last]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ thermalWeight t k * ((k : ℝ) + 1 / 2))]
  have h_eq_mom : ∀ N : ℕ, quantumVariance (thermalCutoffMat N t) (truncMomMat N) =
      quantumVariance (thermalCutoffMat N t) (truncPosMat N) := fun N ↦ by
    rw [quantumVariance_thermalCutoffMat_truncMomMat ht N,
      quantumVariance_thermalCutoffMat_truncPosMat ht N]
  have htail_zero : Tendsto (fun N ↦ thermalWeight t N * ((N : ℝ) / 2)) atTop (𝓝 0) :=
    squeeze_zero (fun N ↦ mul_nonneg (thermalWeight_nonneg ht N) (by positivity))
      (fun N ↦ by
        nlinarith [thermalWeight_nonneg ht N, (by positivity : (0 : ℝ) ≤ (N : ℝ))])
      (tendsto_thermalWeight_tail ht)
  have hmain : Tendsto (fun N ↦ quantumVariance (thermalCutoffMat N t) (truncPosMat N)) atTop
      (𝓝 ((1 + t ^ 2) / (2 * (1 - t ^ 2)))) := by
    simp_rw [h_eq]
    convert ((hasSum_thermalWeight_var ht).tendsto_sum_nat.add htail_zero).div
      (tendsto_thermalCutoffNorm ht) one_ne_zero using 1
    simp
  exact ⟨hmain, hmain.congr fun N ↦ (h_eq_mom N).symm⟩

/-- Finite-cutoff convergence of Wigner–Yanase skew information
$I(\rho_N(t), Q_N), I(\rho_N(t), P_N) \to \frac{1 - t}{2(1 + t)}$ as $N \to \infty$. -/
theorem tendsto_wignerYanaseSkewInfo_thermalCutoffMat {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun N ↦ wignerYanaseSkewInfo (thermalCutoffMat N t) (truncPosMat N)) atTop
      (𝓝 ((1 - t) / (2 * (1 + t)))) ∧
    Tendsto (fun N ↦ wignerYanaseSkewInfo (thermalCutoffMat N t) (truncMomMat N)) atTop
      (𝓝 ((1 - t) / (2 * (1 + t)))) := by
  have h_eq : ∀ N : ℕ, wignerYanaseSkewInfo (thermalCutoffMat N t) (truncPosMat N) =
      (∑ k ∈ Finset.range N, (1 / 2 : ℝ) *
        ((Real.sqrt (thermalWeight t k) - Real.sqrt (thermalWeight t (k + 1))) ^ 2 *
          ((k : ℝ) + 1))) / thermalCutoffNorm N t := fun N ↦ by
    rw [wignerYanaseSkewInfo_thermalCutoffMat_truncPosMat ht N]
    have hZ := thermalCutoffNorm_pos ht N
    have hsqrt_div : ∀ n, Real.sqrt (thermalWeight t n / thermalCutoffNorm N t) =
        Real.sqrt (thermalWeight t n) / Real.sqrt (thermalCutoffNorm N t) := fun n ↦
      Real.sqrt_div (thermalWeight_nonneg ht n) _
    have hsum : (1 / 2 : ℝ) * ∑ k : Fin N,
        (Real.sqrt (thermalCutoffProb N t k.castSucc) -
          Real.sqrt (thermalCutoffProb N t k.succ)) ^ 2 * ((k.1 : ℝ) + 1) =
        (∑ k : Fin N, (1 / 2 : ℝ) *
          ((Real.sqrt (thermalWeight t k.1) - Real.sqrt (thermalWeight t (k.1 + 1))) ^ 2 *
            ((k.1 : ℝ) + 1))) / thermalCutoffNorm N t := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [thermalCutoffProb]
      rw [hsqrt_div k.1, hsqrt_div (k.1 + 1), ← sub_div, div_pow,
        Real.sq_sqrt hZ.le]
      ring
    rw [hsum, Fin.sum_univ_eq_sum_range (fun k ↦ (1 / 2 : ℝ) *
      ((Real.sqrt (thermalWeight t k) - Real.sqrt (thermalWeight t (k + 1))) ^ 2 * ((k : ℝ) + 1)))]
  have h_eq_mom : ∀ N : ℕ, wignerYanaseSkewInfo (thermalCutoffMat N t) (truncMomMat N) =
      wignerYanaseSkewInfo (thermalCutoffMat N t) (truncPosMat N) := fun N ↦ by
    rw [wignerYanaseSkewInfo_thermalCutoffMat_truncMomMat ht N,
      wignerYanaseSkewInfo_thermalCutoffMat_truncPosMat ht N]
  have hmain : Tendsto (fun N ↦ wignerYanaseSkewInfo (thermalCutoffMat N t) (truncPosMat N)) atTop
      (𝓝 ((1 - t) / (2 * (1 + t)))) := by
    simp_rw [h_eq]
    convert (hasSum_thermalWeight_skew ht).tendsto_sum_nat.div
      (tendsto_thermalCutoffNorm ht) one_ne_zero using 1
    simp
  exact ⟨hmain, hmain.congr fun N ↦ (h_eq_mom N).symm⟩

/-- Finite-cutoff convergence of Luo's uncertainty $U(\rho_N(t), Q_N), U(\rho_N(t), P_N) \to
\frac{1}{2}$ and commutator expectation $\|\mathrm{Tr}(\rho_N(t)[Q_N, P_N])\| \to 1$ as
$N \to \infty$. -/
theorem tendsto_luoUncertainty_and_comm_thermalCutoffMat {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun N ↦ luoUncertainty (thermalCutoffMat N t) (truncPosMat N)) atTop (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto (fun N ↦ luoUncertainty (thermalCutoffMat N t) (truncMomMat N)) atTop (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto (fun N ↦ ‖(thermalCutoffMat N t * (truncPosMat N * truncMomMat N -
        truncMomMat N * truncPosMat N)).trace‖) atTop (𝓝 (1 : ℝ)) := by
  let Vval := (1 + t ^ 2) / (2 * (1 - t ^ 2))
  let Ival := (1 - t) / (2 * (1 + t))
  have hVI_sq : Real.sqrt (Vval ^ 2 - (Vval - Ival) ^ 2) = 1 / 2 := by
    have hsq : Vval ^ 2 - (Vval - Ival) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      dsimp [Vval, Ival]
      rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
      field_simp [show 1 + t ≠ 0 by linarith [ht.1], show 1 - t ≠ 0 by linarith [ht.2]]
      ring
    rw [hsq, Real.sqrt_sq (by norm_num)]
  obtain ⟨hVq, hVp⟩ := tendsto_quantumVariance_thermalCutoffMat ht
  obtain ⟨hIq, hIp⟩ := tendsto_wignerYanaseSkewInfo_thermalCutoffMat ht
  have hUq : Tendsto (fun N ↦ luoUncertainty (thermalCutoffMat N t) (truncPosMat N)) atTop
      (𝓝 (1 / 2 : ℝ)) := by
    simp_rw [luoUncertainty_def]; rw [← hVI_sq]
    exact (((hVq.pow 2).sub ((hVq.sub hIq).pow 2)).sqrt)
  have hUp : Tendsto (fun N ↦ luoUncertainty (thermalCutoffMat N t) (truncMomMat N)) atTop
      (𝓝 (1 / 2 : ℝ)) := by
    simp_rw [luoUncertainty_def]; rw [← hVI_sq]
    exact (((hVp.pow 2).sub ((hVp.sub hIp).pow 2)).sqrt)
  have hcomm_eq : ∀ N : ℕ, ‖(thermalCutoffMat N t * (truncPosMat N * truncMomMat N -
        truncMomMat N * truncPosMat N)).trace‖ =
      |1 - ((N : ℝ) + 1) * thermalCutoffProb N t (Fin.last N)| := fun N ↦ by
    rw [trace_thermalCutoffMat_comm_truncPos_mom ht N, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  have htail_prob : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * thermalCutoffProb N t (Fin.last N))
      atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ ((N : ℝ) + 1) * thermalCutoffProb N t (Fin.last N)) =
        fun N : ℕ ↦ (((N : ℝ) + 1) * thermalWeight t N) / thermalCutoffNorm N t := by
      ext N; simp [thermalCutoffProb, mul_div_assoc']
    rw [heq]
    convert (tendsto_thermalWeight_tail ht).div (tendsto_thermalCutoffNorm ht) one_ne_zero using 1
    simp
  have hcomm : Tendsto (fun N ↦ ‖(thermalCutoffMat N t * (truncPosMat N * truncMomMat N -
      truncMomMat N * truncPosMat N)).trace‖) atTop (𝓝 (1 : ℝ)) := by
    simp_rw [hcomm_eq]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htail_prob).abs
  exact ⟨hUq, hUp, hcomm⟩

end FiniteCutoffThermalBridge

end Papers.arxiv_2205_04080
