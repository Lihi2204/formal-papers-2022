module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wu, Mario E. Villanueva, Boris Houska,
   "Ambiguity Tube MPC", arXiv:2206.09085, https://arxiv.org/abs/2206.09085. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Papers.arxiv_2206_09085.WassersteinHyperspace

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Schur Stability, Discrete Stein Equations, and Minimal RPI Sets

Linear-systems Lyapunov infrastructure for ambiguity tube MPC on genuine `Mathlib` carriers:
1. Schur stability (`IsSchurStable`), spectral-radius equivalence, Gelfand geometric decay,
   `steinMatrix M`, `Mᵀ * (steinMatrix M) * M + 1 = steinMatrix M`, uniqueness, and positive
   definiteness (`posDef_steinMatrix`).
2. Weighted norm `weightedNorm Sigma x`, norm equivalence, sharp contraction factor
   `steinContractionFactor M < 1`, and the non-normal Jordan-block witness `nilpotentShift2`
   refuting the paper's $\overline{\lambda}$ contraction and Lyapunov descent at `1 / 10`.
3. Minimal RPI limit set `minimalRPI M W` via Tychonoff compactness of `ℕ → ↥W`, fixed-point
   invariance `mem_minimalRPI_iff_step`, and Lipschitzness and descent of `steinTerminalCost`.

## Main declarations

- `Papers.«arxiv-2206.09085».IsSchurStable`,
  `Papers.«arxiv-2206.09085».exists_norm_pow_le_mul_pow_of_isSchurStable`,
  `Papers.«arxiv-2206.09085».steinMatrix`, `Papers.«arxiv-2206.09085».steinMatrix_lyapunov_eq`,
  `Papers.«arxiv-2206.09085».posDef_steinMatrix`, `Papers.«arxiv-2206.09085».weightedNorm`,
  `Papers.«arxiv-2206.09085».exists_norm_equiv_weightedNorm`,
  `Papers.«arxiv-2206.09085».steinContractionFactor`,
  `Papers.«arxiv-2206.09085».weightedNorm_mulVec_steinMatrix_le`,
  `Papers.«arxiv-2206.09085».nilpotentShift2`,
  `Papers.«arxiv-2206.09085».not_lyapunovDescent_paperBound_nilpotentShift2`.
- `Papers.«arxiv-2206.09085».minimalRPI`, `Papers.«arxiv-2206.09085».minimalRPIDomain`,
  `Papers.«arxiv-2206.09085».mem_minimalRPI_iff_step`,
  `Papers.«arxiv-2206.09085».weightedInfDist`, `Papers.«arxiv-2206.09085».steinTerminalCost`,
  `Papers.«arxiv-2206.09085».steinTerminalCost_max_descent`.

## Source correspondence

- `paper.tex` (`arXiv:2206.09085`): Section 4
  (`\label{sec::implementation}`, `\label{sec::terminalCost}`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2206_09085

/-! ### 1. Schur stability and the discrete Stein/Lyapunov equation -/

section SchurAndStein

/-- A real square matrix `M` is Schur stable if every complex eigenvalue lies strictly inside the
open unit disc. -/
@[expose] def IsSchurStable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z ∈ spectrum ℂ (M.map Complex.ofReal), ‖z‖ < 1

theorem isSchurStable_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsSchurStable M ↔ ∀ z ∈ spectrum ℂ (M.map Complex.ofReal), ‖z‖ < 1 := Iff.rfl

theorem isSchurStable_iff_isRoot_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsSchurStable M ↔
      ∀ z : ℂ, Polynomial.IsRoot (M.map Complex.ofReal).charpoly z → ‖z‖ < 1 := by
  simp_rw [IsSchurStable, Matrix.mem_spectrum_iff_isRoot_charpoly]

/-- `IsSchurStable M` holds iff `spectralRadius ℂ (M.map Complex.ofReal) < 1`. -/
theorem isSchurStable_iff_spectralRadius_lt_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsSchurStable M ↔ spectralRadius ℂ (M.map Complex.ofReal) < 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (Matrix (Fin 0) (Fin 0) ℂ) := inferInstance
    rw [spectrum.SpectralRadius.of_subsingleton]
    exact ⟨fun _ ↦ zero_lt_one, fun _ z hz ↦
      False.elim ((spectrum.mem_iff.1 hz) (isUnit_of_subsingleton _))⟩
  · have : NeZero n := ⟨hn.ne'⟩
    have : Nontrivial (Matrix (Fin n) (Fin n) ℂ) := inferInstance
    rw [spectralRadius_eq_of_unital]
    classical
    let s : Finset ℂ := (M.map Complex.ofReal).finite_spectrum.toFinset
    have hs : ∀ z, z ∈ s ↔ z ∈ spectrum ℂ (M.map Complex.ofReal) := fun z ↦
      (M.map Complex.ofReal).finite_spectrum.mem_toFinset
    have hiSup : (⨆ k ∈ spectrum ℂ (M.map Complex.ofReal), (‖k‖₊ : ℝ≥0∞)) =
        s.sup (fun k ↦ (‖k‖₊ : ℝ≥0∞)) := le_antisymm
      (iSup₂_le fun k hk ↦ Finset.le_sup (f := fun k : ℂ ↦ (‖k‖₊ : ℝ≥0∞)) ((hs k).2 hk))
      (Finset.sup_le fun k hk ↦ le_iSup₂ (f := fun k _ ↦ (‖k‖₊ : ℝ≥0∞)) k ((hs k).1 hk))
    rw [hiSup, Finset.sup_lt_iff zero_lt_one]
    refine ⟨fun h z hz ↦
        ENNReal.coe_lt_coe.2 (NNReal.coe_lt_coe.1 (by simpa using h z ((hs z).1 hz))),
      fun h z hz ↦
        NNReal.coe_lt_coe.1 (ENNReal.coe_lt_coe.1 (by simpa using h z ((hs z).2 hz)))⟩

theorem isSchurStable_transpose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchurStable M) :
    IsSchurStable Mᵀ := fun z hz ↦ by
  rw [show Mᵀ.map Complex.ofReal = (M.map Complex.ofReal)ᵀ from rfl,
    Matrix.spectrum_transpose] at hz
  exact hM z hz

/-- If `M ^ k = c • 1` for some `k` and `|c| < 1`, then `M` is Schur stable. -/
theorem isSchurStable_of_pow_eq_smul_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    {c : ℝ} (hc : |c| < 1) (hpow : M ^ k = c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    IsSchurStable M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (Matrix (Fin 0) (Fin 0) ℂ) := inferInstance
    intro z hz; exfalso; exact (spectrum.mem_iff.1 hz) (isUnit_of_subsingleton _)
  · have : NeZero n := ⟨hn.ne'⟩
    intro z hz
    have hpowC : (M.map Complex.ofRealHom) ^ k =
        algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (c : ℂ) := by
      rw [← Matrix.map_pow M Complex.ofRealHom k, hpow, Algebra.algebraMap_eq_smul_one]
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hzk : z ^ k ∈ spectrum ℂ ((M.map Complex.ofRealHom) ^ k) :=
      spectrum.pow_mem_pow (M.map Complex.ofRealHom) k hz
    rw [hpowC] at hzk
    have hzc : z ^ k = (c : ℂ) := by
      by_contra hne
      have hu : IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (z ^ k - (c : ℂ))) :=
        (IsUnit.mk0 _ (sub_ne_zero.2 hne)).map (algebraMap ℂ _)
      rw [map_sub] at hu; exact hzk hu
    have hnorm : ‖z‖ ^ k < 1 := by
      simpa [← norm_pow, hzc, Complex.norm_real, Real.norm_eq_abs] using hc
    by_contra! hge; exact not_lt_of_ge (one_le_pow₀ hge) hnorm

private theorem l2_opNorm_real_le_complex {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let xC : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i ↦ (x i : ℂ)
  have hxC : ‖xC‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.norm_sq_eq, xC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hy : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal) xC‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct, Matrix.map_apply, xC]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : (∑ j : Fin n, (A i j : ℂ) * (x.ofLp j : ℂ)) =
        ((∑ j : Fin n, A i j * x.ofLp j : ℝ) : ℂ) := by push_cast; rfl
    rw [hs, Complex.norm_real]
  rw [hy, ← hxC]; exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal)).le_opNorm xC

/-- A Schur-stable matrix has exponentially decaying operator norm powers. -/
theorem exists_norm_pow_le_mul_pow_of_isSchurStable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSchurStable M) :
    ∃ C > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
      ∀ k : ℕ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ k)‖ ≤ C * r ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, 0, ⟨le_rfl, zero_lt_one⟩, fun k ↦ ?_⟩
    have : Subsingleton (EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0)) := inferInstance
    rw [Subsingleton.elim (Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ k)) 0, norm_zero]; positivity
  · have : NeZero n := ⟨hn.ne'⟩
    open scoped Matrix.Norms.L2Operator in
    have hspec := (isSchurStable_iff_spectralRadius_lt_one M).1 hM
    open scoped Matrix.Norms.L2Operator in
    have : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.completeSpace ℂ _
    open scoped Matrix.Norms.L2Operator in
    have hgelf_lt : gelfandRadius (M.map Complex.ofReal) < 1 := by
      rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_one] at hspec
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).1 hspec
    open scoped Matrix.Norms.L2Operator in
    let r : ℝ := (gelfandRadius (M.map Complex.ofReal) + 1) / 2
    open scoped Matrix.Norms.L2Operator in
    have hr_mem : r ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by dsimp [r]; linarith [gelfandRadius_nonneg (M.map Complex.ofReal)], by dsimp [r]; linarith⟩
    open scoped Matrix.Norms.L2Operator in
    obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (M.map Complex.ofReal)
      (show gelfandRadius (M.map Complex.ofReal) < r by dsimp [r]; linarith)
    refine ⟨C, hC, r, hr_mem, fun k ↦ ?_⟩
    have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ k)‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((M ^ k).map Complex.ofRealHom)‖ :=
      l2_opNorm_real_le_complex (M ^ k)
    rw [Matrix.map_pow M Complex.ofRealHom k] at hle; exact hle.trans (hpow k)

private theorem abs_entry_le_l2_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |A i j| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  let ej : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hej : ‖ej‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [ej, Pi.single_apply]
  have hpt : |(Matrix.toEuclideanCLM (𝕜 := ℝ) A ej) i| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ej‖ :=
    by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Matrix.toEuclideanCLM (𝕜 := ℝ) A ej) i
  calc
    |A i j| = |(Matrix.toEuclideanCLM (𝕜 := ℝ) A ej) i| := by simp [ej]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ej‖ := hpt
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖ej‖ := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm ej
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by rw [hej, mul_one]

/-- The canonical discrete Stein (Lyapunov) series `steinMatrix M = ∑' k, (Mᵀ ^ k) * (M ^ k)`. -/
@[expose] def steinMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑' k : ℕ, (Mᵀ ^ k) * (M ^ k)

theorem steinMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    steinMatrix M = ∑' k : ℕ, (Mᵀ ^ k) * (M ^ k) := rfl

/-- Summability of `k ↦ (Mᵀ ^ k) * (M ^ k)` when `M` is Schur stable. -/
theorem summable_steinSeries {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchurStable M) :
    Summable fun k : ℕ ↦ (Mᵀ ^ k) * (M ^ k) := by
  obtain ⟨C, _, r, ⟨hr0, hr1⟩, hpow⟩ := exists_norm_pow_le_mul_pow_of_isSchurStable hM
  refine Pi.summable.2 fun i ↦ Pi.summable.2 fun j ↦
    ((summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left
      (C ^ 2)).of_norm_bounded fun k ↦ ?_
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((Mᵀ ^ k) * (M ^ k))‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ k)‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ k)‖ := by
    rw [show Mᵀ ^ k = (M ^ k)ᴴ by
      rw [← Matrix.transpose_pow, Matrix.conjTranspose_eq_transpose_of_trivial]]
    open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_conjTranspose_mul_self (M ^ k)
  calc
    ‖((Mᵀ ^ k) * (M ^ k)) i j‖ = |((Mᵀ ^ k) * (M ^ k)) i j| := rfl
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((Mᵀ ^ k) * (M ^ k))‖ := abs_entry_le_l2_opNorm _ i j
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ k)‖ ^ 2 := by rw [hnorm, sq]
    _ ≤ (C * r ^ k) ^ 2 := by gcongr; exact hpow k
    _ = C ^ 2 * (r ^ 2) ^ k := by ring

theorem steinMatrix_apply {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchurStable M)
    (i j : Fin n) : (steinMatrix M) i j = ∑' k : ℕ, ((Mᵀ ^ k) * (M ^ k)) i j := by
  let ev : Matrix (Fin n) (Fin n) ℝ →+ ℝ :=
    { toFun := fun A ↦ A i j, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact ((summable_steinSeries hM).hasSum.map ev
    ((continuous_apply j).comp (continuous_apply i))).tsum_eq.symm

theorem transpose_steinMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (steinMatrix M)ᵀ = steinMatrix M := by
  rw [steinMatrix_def, Matrix.transpose_tsum]
  exact tsum_congr fun k ↦ by
    rw [Matrix.transpose_mul, ← Matrix.transpose_pow, Matrix.transpose_transpose]

theorem isHermitian_steinMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (steinMatrix M).IsHermitian := transpose_steinMatrix M

private theorem mul_left_tsum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {f : ℕ → Matrix (Fin n) (Fin n) ℝ} (hf : Summable f) :
    A * (∑' k : ℕ, f k) = ∑' k : ℕ, A * f k :=
  (hf.hasSum.map (AddMonoidHom.mulLeft A)
    (Continuous.matrix_mul continuous_const continuous_id)).tsum_eq.symm

private theorem mul_right_tsum {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {f : ℕ → Matrix (Fin n) (Fin n) ℝ} (hf : Summable f) :
    (∑' k : ℕ, f k) * B = ∑' k : ℕ, f k * B :=
  (hf.hasSum.map (AddMonoidHom.mulRight B)
    (Continuous.matrix_mul continuous_id continuous_const)).tsum_eq.symm

/-- Discrete Stein / Lyapunov identity: `Mᵀ * (steinMatrix M) * M + 1 = steinMatrix M`. -/
theorem steinMatrix_lyapunov_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchurStable M) :
    Mᵀ * steinMatrix M * M + 1 = steinMatrix M := by
  have hs := summable_steinSeries hM
  have hsL : Summable fun k : ℕ ↦ Mᵀ * (Mᵀ ^ k * M ^ k) :=
    hs.map (AddMonoidHom.mulLeft Mᵀ) (Continuous.matrix_mul continuous_const continuous_id)
  have hshift : Mᵀ * steinMatrix M * M = ∑' k : ℕ, (Mᵀ ^ (k + 1)) * (M ^ (k + 1)) := by
    rw [steinMatrix_def, mul_left_tsum Mᵀ hs, mul_right_tsum M hsL]
    refine tsum_congr fun k ↦ ?_
    calc Mᵀ * (Mᵀ ^ k * M ^ k) * M = (Mᵀ * Mᵀ ^ k) * (M ^ k * M) := by simp only [Matrix.mul_assoc]
      _ = Mᵀ ^ (k + 1) * M ^ (k + 1) := by rw [← pow_succ', ← pow_succ]
  rw [hshift, add_comm, steinMatrix_def, hs.tsum_eq_zero_add]; simp

/-- Any matrix `P` solving `Mᵀ * P * M + 1 = P` for a Schur-stable `M` equals `steinMatrix M`. -/
theorem steinMatrix_unique {n : ℕ} {M P : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchurStable M)
    (hP : Mᵀ * P * M + 1 = P) : P = steinMatrix M := by
  have hiter : ∀ N : ℕ, P = (∑ k ∈ Finset.range N, (Mᵀ ^ k) * (M ^ k)) + (Mᵀ ^ N) * P * (M ^ N) :=
    fun N ↦ by induction N with
    | zero => simp
    | succ k hk =>
      rw [Finset.sum_range_succ, add_assoc]; conv_lhs => rw [hk, ← hP]
      have hterm : (Mᵀ ^ (k + 1)) * P * (M ^ (k + 1)) = Mᵀ ^ k * (Mᵀ * P * M) * M ^ k := by
        rw [pow_succ, pow_succ']; simp only [Matrix.mul_assoc]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hterm]; abel
  obtain ⟨C, _, r, ⟨hr0, hr1⟩, hpow⟩ := exists_norm_pow_le_mul_pow_of_isSchurStable hM
  have hrem_tendsto : Tendsto (fun N : ℕ ↦ (Mᵀ ^ N) * P * (M ^ N)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    have hbd : ∀ N : ℕ, ‖((Mᵀ ^ N) * P * (M ^ N)) i j‖ ≤
        (C ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖) * (r ^ 2) ^ N := fun N ↦ by
      have hMT : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Mᵀ ^ N)‖ =
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ N)‖ := by
        rw [show Mᵀ ^ N = (M ^ N)ᴴ by
          rw [← Matrix.transpose_pow, Matrix.conjTranspose_eq_transpose_of_trivial]]
        open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_conjTranspose (M ^ N)
      have hmul : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((Mᵀ ^ N) * P * (M ^ N))‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Mᵀ ^ N)‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ N)‖ := by
        rw [map_mul, map_mul]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      calc ‖((Mᵀ ^ N) * P * (M ^ N)) i j‖ = |((Mᵀ ^ N) * P * (M ^ N)) i j| := rfl
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((Mᵀ ^ N) * P * (M ^ N))‖ :=
            abs_entry_le_l2_opNorm _ i j
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ N)‖ ^ 2 *
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ := hmul.trans_eq (by rw [hMT]; ring)
        _ ≤ (C * r ^ N) ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ := by gcongr; exact hpow N
        _ = (C ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖) * (r ^ 2) ^ N := by ring
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) (by nlinarith)).const_mul
      (C ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖)
  have hlim : Tendsto (fun _ : ℕ ↦ P) atTop (𝓝 (steinMatrix M + 0)) :=
    ((summable_steinSeries hM).hasSum.tendsto_sum_nat.add hrem_tendsto).congr
      fun N ↦ (hiter N).symm
  rw [add_zero] at hlim; exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Quadratic-form series expansion of `x ⬝ᵥ (steinMatrix M *ᵥ x)`. -/
theorem dotProduct_steinMatrix_mulVec_eq_tsum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSchurStable M) (x : Fin n → ℝ) :
    dotProduct x (steinMatrix M *ᵥ x) =
      ∑' k : ℕ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ k) (WithLp.toLp 2 x)‖ ^ 2 := by
  have hs := summable_steinSeries hM
  have hcont : Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ dotProduct x (A *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  let L : Matrix (Fin n) (Fin n) ℝ →+ ℝ :=
    { toFun := fun A ↦ dotProduct x (A *ᵥ x), map_zero' := by simp,
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add] }
  rw [show dotProduct x (steinMatrix M *ᵥ x) = L (∑' k : ℕ, (Mᵀ ^ k) * (M ^ k)) from rfl,
    (hs.hasSum.map L hcont).tsum_eq.symm]
  refine tsum_congr fun k ↦ ?_
  change dotProduct x (((Mᵀ ^ k) * (M ^ k)) *ᵥ x) = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.transpose_pow, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, sq, Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, abs_mul_abs_self]

theorem norm_sq_le_dotProduct_steinMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSchurStable M) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 ≤ dotProduct x.ofLp (steinMatrix M *ᵥ x.ofLp) := by
  rw [dotProduct_steinMatrix_mulVec_eq_tsum hM x.ofLp]
  have hs : Summable fun k : ℕ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ k) x‖ ^ 2 := by
    obtain ⟨C, _, r, ⟨hr0, hr1⟩, hpow⟩ := exists_norm_pow_le_mul_pow_of_isSchurStable hM
    refine ((summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left
      ((C * ‖x‖) ^ 2)).of_norm_bounded fun k ↦ ?_
    have hle := ((Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ k)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg x))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ k) x‖ ^ 2 ≤ (C * r ^ k * ‖x‖) ^ 2 := by gcongr
      _ = (C * ‖x‖) ^ 2 * (r ^ 2) ^ k := by ring
  simpa using hs.le_tsum 0 fun k _ ↦ sq_nonneg _

theorem posDef_steinMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchurStable M) :
    (steinMatrix M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_steinMatrix M, fun x hx ↦ ?_⟩
  have hxE : WithLp.toLp 2 x ≠ 0 :=
    fun h ↦ hx (by ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h)
  simpa using (sq_pos_of_pos (norm_pos_iff.2 hxE)).trans_le
    (norm_sq_le_dotProduct_steinMatrix hM (WithLp.toLp 2 x))

end SchurAndStein

/-! ### 2. Weighted $\Sigma$-norm, sharp contraction factor, and non-normal counterexample -/

section WeightedNormAndCounterexample

/-- Weighted Euclidean $\Sigma$-norm `weightedNorm Sigma x = √(xᵀ Sigma x)`. -/
@[expose] def weightedNorm {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (dotProduct x.ofLp (Sigma *ᵥ x.ofLp))

theorem weightedNorm_def {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedNorm Sigma x = Real.sqrt (dotProduct x.ofLp (Sigma *ᵥ x.ofLp)) := rfl

theorem weightedNorm_nonneg {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ weightedNorm Sigma x := Real.sqrt_nonneg _

theorem weightedNorm_sq {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ} (hS : Sigma.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedNorm Sigma x ^ 2 = dotProduct x.ofLp (Sigma *ᵥ x.ofLp) :=
  Real.sq_sqrt (by simpa using hS.dotProduct_mulVec_nonneg x.ofLp)

@[simp] theorem weightedNorm_zero {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    weightedNorm Sigma 0 = 0 := by simp [weightedNorm]

@[simp] theorem weightedNorm_neg {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedNorm Sigma (-x) = weightedNorm Sigma x := by simp [weightedNorm, Matrix.mulVec_neg]

theorem weightedNorm_eq_zero_iff {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ} (hS : Sigma.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) : weightedNorm Sigma x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ weightedNorm_zero Sigma⟩
  by_contra hx
  have hxLp : x.ofLp ≠ 0 := fun h0 ↦ hx (by ext i; exact congrFun h0 i)
  have hpos : 0 < dotProduct x.ofLp (Sigma *ᵥ x.ofLp) := by
    simpa using hS.dotProduct_mulVec_pos hxLp
  have hsq : weightedNorm Sigma x ^ 2 = 0 := by rw [h]; norm_num
  rw [weightedNorm_sq hS.posSemidef] at hsq; linarith

theorem weightedNorm_pos {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ} (hS : Sigma.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < weightedNorm Sigma x :=
  lt_of_le_of_ne (weightedNorm_nonneg Sigma x) (Ne.symm ((weightedNorm_eq_zero_iff hS x).not.2 hx))

theorem weightedNorm_smul {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weightedNorm Sigma (c • x) = |c| * weightedNorm Sigma x := by
  rw [weightedNorm_def]
  have hdot : dotProduct (c • x).ofLp (Sigma *ᵥ (c • x).ofLp) =
      c ^ 2 * dotProduct x.ofLp (Sigma *ᵥ x.ofLp) := by
    simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]; ring
  rw [hdot, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, weightedNorm_def]

/-- Triangle inequality for `weightedNorm Sigma` when `Sigma.PosSemidef`. -/
theorem weightedNorm_add_le {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ} (hS : Sigma.PosSemidef)
    (x y : EuclideanSpace ℝ (Fin n)) :
    weightedNorm Sigma (x + y) ≤ weightedNorm Sigma x + weightedNorm Sigma y := by
  let a := dotProduct x.ofLp (Sigma *ᵥ x.ofLp)
  let b := dotProduct x.ofLp (Sigma *ᵥ y.ofLp)
  let c := dotProduct y.ofLp (Sigma *ᵥ y.ofLp)
  have ha : 0 ≤ a := by simpa using hS.dotProduct_mulVec_nonneg x.ofLp
  have hc : 0 ≤ c := by simpa using hS.dotProduct_mulVec_nonneg y.ofLp
  have hsym : dotProduct y.ofLp (Sigma *ᵥ x.ofLp) = b := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      show Sigmaᵀ = Sigma from hS.isHermitian, dotProduct_comm]
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * b * t + c * t ^ 2 := fun t ↦ by
    have ht : 0 ≤ dotProduct (x.ofLp + t • y.ofLp) (Sigma *ᵥ (x.ofLp + t • y.ofLp)) := by
      simpa using hS.dotProduct_mulVec_nonneg (x.ofLp + t • y.ofLp)
    have hexp : dotProduct (x.ofLp + t • y.ofLp) (Sigma *ᵥ (x.ofLp + t • y.ofLp)) =
        a + 2 * b * t + c * t ^ 2 := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym, a, b, c]; ring
    exact hexp ▸ ht
  have hcs : b ^ 2 ≤ a * c := by
    by_cases hc0 : c = 0
    · have hb0 : b = 0 := by
        by_contra hb
        have := hquad (-(a + 1) / (2 * b))
        rw [hc0, zero_mul, add_zero, show 2 * b * (-(a + 1) / (2 * b)) = -(a + 1) by
          field_simp [hb]] at this; linarith
      rw [hb0, hc0]; norm_num
    · have hmin := mul_le_mul_of_nonneg_left (hquad (-b / c))
        (lt_of_le_of_ne hc (Ne.symm hc0)).le
      have halg : c * (a + 2 * b * (-b / c) + c * (-b / c) ^ 2) = a * c - b ^ 2 := by
        field_simp [hc0]; ring
      linarith
  have hbc : b ≤ Real.sqrt a * Real.sqrt c := by
    by_cases hb0 : b ≤ 0
    · exact hb0.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · rw [← Real.sqrt_mul ha]; exact Real.le_sqrt_of_sq_le hcs
  have hsum : dotProduct (x + y).ofLp (Sigma *ᵥ (x + y).ofLp) ≤
      (Real.sqrt a + Real.sqrt c) ^ 2 := by
    have ho : (x + y).ofLp = x.ofLp + y.ofLp := rfl
    rw [ho, show dotProduct (x.ofLp + y.ofLp) (Sigma *ᵥ (x.ofLp + y.ofLp)) = a + 2 * b + c by
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsym, a, b, c]; ring,
      add_sq, Real.sq_sqrt ha, Real.sq_sqrt hc]; linarith
  rw [weightedNorm_def, weightedNorm_def, weightedNorm_def]
  exact Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsum⟩

theorem abs_weightedNorm_sub_le {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ} (hS : Sigma.PosSemidef)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |weightedNorm Sigma x - weightedNorm Sigma y| ≤ weightedNorm Sigma (x - y) := by
  have h1 : weightedNorm Sigma x - weightedNorm Sigma y ≤ weightedNorm Sigma (x - y) := by
    simpa [sub_add_cancel] using weightedNorm_add_le hS (x - y) y
  have h2 : weightedNorm Sigma y - weightedNorm Sigma x ≤ weightedNorm Sigma (x - y) := by
    have := weightedNorm_add_le hS (y - x) x
    rw [sub_add_cancel, show y - x = -(x - y) by abel, weightedNorm_neg] at this; linarith
  exact abs_sub_le_iff.2 ⟨h1, h2⟩

theorem weightedNorm_le_sqrt_opNorm_mul_norm {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedNorm Sigma x ≤ Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Sigma‖ * ‖x‖ := by
  have hcs : dotProduct x.ofLp (Sigma *ᵥ x.ofLp) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Sigma‖ * ‖x‖ ^ 2 := by
    rw [← Matrix.inner_toEuclideanCLM Sigma x x]
    calc @inner ℝ (EuclideanSpace ℝ (Fin n)) _ x (Matrix.toEuclideanCLM (𝕜 := ℝ) Sigma x)
        ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Sigma x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) Sigma‖ * ‖x‖) := by
          gcongr; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) Sigma).le_opNorm x
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Sigma‖ * ‖x‖ ^ 2 := by ring
  rw [weightedNorm_def]
  calc Real.sqrt (dotProduct x.ofLp (Sigma *ᵥ x.ofLp))
      ≤ Real.sqrt (‖Matrix.toEuclideanCLM (𝕜 := ℝ) Sigma‖ * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Sigma‖ * ‖x‖ := by
        rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem norm_le_weightedNorm_steinMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSchurStable M) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ weightedNorm (steinMatrix M) x := by
  rw [← Real.sqrt_sq (norm_nonneg x), weightedNorm_def]
  exact Real.sqrt_le_sqrt (norm_sq_le_dotProduct_steinMatrix hM x)

/-- Norm equivalence `∃ c₁ > 0, ∃ c₂ > 0, ∀ x, c₁ * ‖x‖ ≤ weightedNorm Sigma x ≤ c₂ * ‖x‖`. -/
theorem exists_norm_equiv_weightedNorm {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sigma.PosDef) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      c₁ * ‖x‖ ≤ weightedNorm Sigma x ∧ weightedNorm Sigma x ≤ c₂ * ‖x‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x ↦ ?_⟩; simp [Subsingleton.elim x 0]
  · let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨WithLp.toLp 2 (Pi.single ⟨0, hn⟩ 1), by
      rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.norm_sq_eq]; simp [Pi.single_apply]⟩
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ weightedNorm Sigma z := by
      change Continuous fun z : EuclideanSpace ℝ (Fin n) ↦
        Real.sqrt (dotProduct z.ofLp (Sigma *ᵥ z.ofLp))
      refine Real.continuous_sqrt.comp ?_; simp only [dotProduct, Matrix.mulVec]; fun_prop
    obtain ⟨u, huS, hmin⟩ := (isCompact_sphere 0 1).exists_isMinOn hS_ne hcont.continuousOn
    have hu_norm : ‖u‖ = 1 := by simpa [S] using huS
    have hc1 : 0 < weightedNorm Sigma u := weightedNorm_pos hS (fun h0 ↦ by simp [h0] at hu_norm)
    let c2 : ℝ := max (Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Sigma‖) 1
    refine ⟨weightedNorm Sigma u, hc1, c2, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun x ↦ ⟨?_, (weightedNorm_le_sqrt_opNorm_mul_norm Sigma x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))⟩⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hle : weightedNorm Sigma u ≤ weightedNorm Sigma ((‖x‖⁻¹) • x) :=
        hmin (by simp [norm_smul, inv_mul_cancel₀ hx_pos.ne'])
      rw [weightedNorm_smul, abs_of_pos (inv_pos.2 hx_pos)] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hx_pos.le
      rwa [mul_assoc, mul_comm (weightedNorm Sigma x), ← mul_assoc,
        inv_mul_cancel₀ hx_pos.ne', one_mul] at hmul

/-- Sharp discrete Stein contraction factor `√(1 - ‖Matrix.toEuclideanCLM (steinMatrix M)‖⁻¹)`. -/
@[expose] def steinContractionFactor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (1 - ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (steinMatrix M)‖⁻¹)

theorem steinContractionFactor_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ steinContractionFactor M := Real.sqrt_nonneg _

theorem one_le_opNorm_steinMatrix {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSchurStable M) : 1 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (steinMatrix M)‖ := by
  let e0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ 1)
  have he0 : ‖e0‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [e0, Pi.single_apply]
  have h12 := (norm_le_weightedNorm_steinMatrix hM e0).trans
    (weightedNorm_le_sqrt_opNorm_mul_norm (steinMatrix M) e0)
  rw [he0, mul_one] at h12
  have hsq := (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).2 h12
  rwa [one_pow, Real.sq_sqrt (norm_nonneg _)] at hsq

theorem steinContractionFactor_lt_one {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSchurStable M) : steinContractionFactor M < 1 := by
  have hop := lt_of_lt_of_le zero_lt_one (one_le_opNorm_steinMatrix hn hM)
  rw [steinContractionFactor, Real.sqrt_lt' zero_lt_one, one_pow]; linarith [inv_pos.2 hop]

/-- Exact Stein contraction inequality. -/
theorem weightedNorm_mulVec_steinMatrix_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSchurStable M) (x : EuclideanSpace ℝ (Fin n)) :
    weightedNorm (steinMatrix M) (WithLp.toLp 2 (M *ᵥ x.ofLp)) ≤
      steinContractionFactor M * weightedNorm (steinMatrix M) x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hx0 : x = 0 := Subsingleton.elim x 0; subst hx0; simp [weightedNorm]
  · have hposDef := posDef_steinMatrix hM
    have hop1 := one_le_opNorm_steinMatrix hn hM
    have hop_pos := lt_of_lt_of_le zero_lt_one hop1
    have hsub_nonneg : 0 ≤ 1 - ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (steinMatrix M)‖⁻¹ := by
      linarith [inv_le_one_of_one_le₀ hop1]
    have hx2 : dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    have hdot_step :
        weightedNorm (steinMatrix M) (WithLp.toLp 2 (M *ᵥ x.ofLp)) ^ 2 + ‖x‖ ^ 2 =
          weightedNorm (steinMatrix M) x ^ 2 := by
      rw [weightedNorm_sq hposDef.posSemidef, weightedNorm_sq hposDef.posSemidef,
        WithLp.ofLp_toLp, ← hx2]
      calc dotProduct (M *ᵥ x.ofLp) (steinMatrix M *ᵥ (M *ᵥ x.ofLp)) + dotProduct x.ofLp x.ofLp
          = dotProduct x.ofLp (Mᵀ *ᵥ (steinMatrix M *ᵥ (M *ᵥ x.ofLp))) +
              dotProduct x.ofLp x.ofLp := by
            rw [← Matrix.vecMul_transpose M x.ofLp, ← Matrix.dotProduct_mulVec]
        _ = dotProduct x.ofLp ((Mᵀ * steinMatrix M * M + 1) *ᵥ x.ofLp) := by
            simp only [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec,
              Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct x.ofLp (steinMatrix M *ᵥ x.ofLp) := by rw [steinMatrix_lyapunov_eq hM]
    have hup : weightedNorm (steinMatrix M) x ^ 2 ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (steinMatrix M)‖ * ‖x‖ ^ 2 := by
      calc weightedNorm (steinMatrix M) x ^ 2
          ≤ (Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (steinMatrix M)‖ * ‖x‖) ^ 2 :=
            (sq_le_sq₀ (weightedNorm_nonneg _ _) (by positivity)).2
              (weightedNorm_le_sqrt_opNorm_mul_norm _ _)
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (steinMatrix M)‖ * ‖x‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    have hx_lower : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (steinMatrix M)‖⁻¹ *
        weightedNorm (steinMatrix M) x ^ 2 ≤ ‖x‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hup (inv_nonneg.2 hop_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hop_pos.ne', one_mul] at hmul
    have hsq_bound :
        weightedNorm (steinMatrix M) (WithLp.toLp 2 (M *ᵥ x.ofLp)) ^ 2 ≤
          (steinContractionFactor M * weightedNorm (steinMatrix M) x) ^ 2 := by
      rw [mul_pow, steinContractionFactor, Real.sq_sqrt hsub_nonneg]; linarith
    exact (sq_le_sq₀ (weightedNorm_nonneg _ _)
      (mul_nonneg (steinContractionFactor_nonneg M) (weightedNorm_nonneg _ _))).1 hsq_bound

/-- Non-normal `2 × 2` nilpotent Jordan block `[[0, 1], [0, 0]]`. -/
@[expose] def nilpotentShift2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

theorem nilpotentShift2_def :
    nilpotentShift2 = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0 := rfl

@[simp]
theorem nilpotentShift2_apply (i j : Fin 2) :
    nilpotentShift2 i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl

theorem nilpotentShift2_sq : nilpotentShift2 ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply]

theorem isSchurStable_nilpotentShift2 : IsSchurStable nilpotentShift2 :=
  isSchurStable_of_pow_eq_smul_one (k := 2) (c := 0) (by norm_num) (by simp [nilpotentShift2_sq])

theorem spectralRadius_nilpotentShift2 :
    spectralRadius ℂ (nilpotentShift2.map Complex.ofReal) = 0 := by
  open scoped Matrix.Norms.L2Operator in
  have : CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ) := FiniteDimensional.completeSpace ℂ _
  open scoped Matrix.Norms.L2Operator in
  have hsq : (nilpotentShift2.map Complex.ofRealHom) ^ 2 = 0 := by
    rw [← Matrix.map_pow nilpotentShift2 Complex.ofRealHom 2, nilpotentShift2_sq]; ext i j; simp
  open scoped Matrix.Norms.L2Operator in
  have hg0 : gelfandRadius (nilpotentShift2.map Complex.ofRealHom) = 0 := by
    have hpow := gelfandRadius_pow_of_ne_zero (nilpotentShift2.map Complex.ofRealHom) two_ne_zero
    rw [hsq, gelfandRadius_zero] at hpow; exact sq_eq_zero_iff.1 hpow.symm
  open scoped Matrix.Norms.L2Operator in
  rw [spectrum.spectralRadius_eq_gelfandRadius]
  change ENNReal.ofReal (gelfandRadius (nilpotentShift2.map Complex.ofRealHom)) = 0
  rw [hg0, ENNReal.ofReal_zero]

theorem steinMatrix_nilpotentShift2 :
    steinMatrix nilpotentShift2 = Matrix.diagonal ![1, 2] := by
  refine (steinMatrix_unique isSchurStable_nilpotentShift2 ?_).symm
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, nilpotentShift2]; norm_num

theorem steinContractionFactor_nilpotentShift2 :
    steinContractionFactor nilpotentShift2 = 1 / Real.sqrt 2 := by
  have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (steinMatrix nilpotentShift2)‖ = 2 := by
    rw [steinMatrix_nilpotentShift2]
    open scoped Matrix.Norms.L2Operator in
    have hdiag : ‖(Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ)‖ = ‖(![1, 2] : Fin 2 → ℝ)‖ :=
      Matrix.l2_opNorm_diagonal _
    change ‖(Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 2
    rw [hdiag, Pi.norm_def]; norm_num [Fin.univ_succ]
  rw [steinContractionFactor, hop, show (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_one]

theorem weightedNorm_nilpotentShift2_e2 :
    weightedNorm (steinMatrix nilpotentShift2) (WithLp.toLp 2 ![0, 1]) = Real.sqrt 2 := by
  rw [weightedNorm_def, steinMatrix_nilpotentShift2]
  simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]

theorem weightedNorm_nilpotentShift2_mulVec_e2 :
    weightedNorm (steinMatrix nilpotentShift2)
      (WithLp.toLp 2 (nilpotentShift2 *ᵥ ![0, 1])) = 1 := by
  have hvec : nilpotentShift2 *ᵥ ![0, 1] = ![1, 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, nilpotentShift2]
  rw [hvec, weightedNorm_def, steinMatrix_nilpotentShift2]
  simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]

theorem weightedNorm_nilpotentShift2_sharp :
    weightedNorm (steinMatrix nilpotentShift2) (WithLp.toLp 2 (nilpotentShift2 *ᵥ ![0, 1])) =
      (1 / Real.sqrt 2) * weightedNorm (steinMatrix nilpotentShift2) (WithLp.toLp 2 ![0, 1]) := by
  rw [weightedNorm_nilpotentShift2_mulVec_e2, weightedNorm_nilpotentShift2_e2,
    one_div, inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 zero_lt_two)]

/-- Counterexample refuting the paper's spectral-radius contraction bound at `λ̄ = 1 / 10`. -/
theorem not_weightedNorm_contraction_paperBound_nilpotentShift2 :
    (1 / 10 : ℝ) * weightedNorm (steinMatrix nilpotentShift2) (WithLp.toLp 2 ![0, 1]) <
      weightedNorm (steinMatrix nilpotentShift2) (WithLp.toLp 2 (nilpotentShift2 *ᵥ ![0, 1])) := by
  rw [weightedNorm_nilpotentShift2_e2, weightedNorm_nilpotentShift2_mulVec_e2]
  have hlt : Real.sqrt 2 < 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Counterexample refuting the paper's ancillary Lyapunov descent claim for `λ̄ = 1 / 10`. -/
theorem not_lyapunovDescent_paperBound_nilpotentShift2 :
    let Sigma := steinMatrix nilpotentShift2
    let Pi : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / (1 - (1 / 10 : ℝ))) * weightedNorm Sigma x
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    Pi e₂ < weightedNorm Sigma e₂ + Pi (WithLp.toLp 2 (nilpotentShift2 *ᵥ e₂.ofLp)) := by
  dsimp only; rw [weightedNorm_nilpotentShift2_e2, weightedNorm_nilpotentShift2_mulVec_e2]
  have hlt : Real.sqrt 2 < 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end WeightedNormAndCounterexample

/-! ### 3. Minimal robust positively invariant limit set and terminal cost descent -/

section MinimalRPI

/-- Minimal RPI limit set $Y^\star = \bigoplus_{k=0}^\infty M^k W$. -/
@[expose] def minimalRPI {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (W : EuclideanDomain n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ w : ℕ → ↥(W : Set (EuclideanSpace ℝ (Fin n))),
    y = ∑' k : ℕ, WithLp.toLp 2 (M ^ k *ᵥ (w k).1.ofLp)}

theorem mem_minimalRPI_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (W : EuclideanDomain n)
    (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ minimalRPI M W ↔
      ∃ w : ℕ → ↥(W : Set (EuclideanSpace ℝ (Fin n))),
        y = ∑' k : ℕ, WithLp.toLp 2 (M ^ k *ᵥ (w k).1.ofLp) := Iff.rfl

private theorem exists_norm_le_of_euclideanDomain {n : ℕ} (W : EuclideanDomain n) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ w ∈ (W : Set (EuclideanSpace ℝ (Fin n))), ‖w‖ ≤ R := by
  obtain ⟨R, hR⟩ := W.isCompact.isBounded.exists_norm_le
  exact ⟨max R 0, le_max_right _ _, fun w hw ↦ (hR w hw).trans (le_max_left _ _)⟩

private theorem norm_minimalRPI_term_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {C R r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r)
    (hpow : ∀ k : ℕ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ k)‖ ≤ C * r ^ k)
    {W : EuclideanDomain n} (hR : ∀ w ∈ (W : Set (EuclideanSpace ℝ (Fin n))), ‖w‖ ≤ R)
    (k : ℕ) (w : ↥(W : Set (EuclideanSpace ℝ (Fin n)))) :
    ‖WithLp.toLp 2 (M ^ k *ᵥ w.1.ofLp)‖ ≤ C * R * r ^ k := by
  calc ‖WithLp.toLp 2 (M ^ k *ᵥ w.1.ofLp)‖
      = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ k) w.1‖ := rfl
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ k)‖ * ‖w.1‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ k)).le_opNorm w.1
    _ ≤ (C * r ^ k) * R := mul_le_mul (hpow k) (hR w.1 w.2) (norm_nonneg _)
        (mul_nonneg hC (pow_nonneg hr0 k))
    _ = C * R * r ^ k := by ring

theorem summable_minimalRPI_series {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchurStable M)
    (W : EuclideanDomain n) (w : ℕ → ↥(W : Set (EuclideanSpace ℝ (Fin n)))) :
    Summable fun k : ℕ ↦ WithLp.toLp 2 (M ^ k *ᵥ (w k).1.ofLp) := by
  obtain ⟨C, hC, r, ⟨hr0, hr1⟩, hpow⟩ := exists_norm_pow_le_mul_pow_of_isSchurStable hM
  obtain ⟨R, _, hR⟩ := exists_norm_le_of_euclideanDomain W
  exact ((summable_geometric_of_lt_one hr0 hr1).mul_left (C * R)).of_norm_bounded fun k ↦
    norm_minimalRPI_term_le hC.le hr0 hpow hR k (w k)

theorem continuous_minimalRPI_series {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchurStable M)
    (W : EuclideanDomain n) :
    Continuous fun w : ℕ → ↥(W : Set (EuclideanSpace ℝ (Fin n))) ↦
      ∑' k : ℕ, WithLp.toLp 2 (M ^ k *ᵥ (w k).1.ofLp) := by
  obtain ⟨C, hC, r, ⟨hr0, hr1⟩, hpow⟩ := exists_norm_pow_le_mul_pow_of_isSchurStable hM
  obtain ⟨R, _, hR⟩ := exists_norm_le_of_euclideanDomain W
  exact continuous_tsum (u := fun k ↦ C * R * r ^ k) (fun k ↦
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ k)).continuous.comp
      (continuous_subtype_val.comp (continuous_apply k)))
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (C * R)) fun k w ↦
    norm_minimalRPI_term_le hC.le hr0 hpow hR k (w k)

theorem nonempty_minimalRPI {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (W : EuclideanDomain n) :
    (minimalRPI M W).Nonempty := by
  obtain ⟨w₀, hw₀⟩ := W.nonempty
  exact ⟨_, (mem_minimalRPI_def M W _).2 ⟨fun _ ↦ ⟨w₀, hw₀⟩, rfl⟩⟩

theorem isCompact_minimalRPI {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchurStable M)
    (W : EuclideanDomain n) : IsCompact (minimalRPI M W) := by
  have : CompactSpace ↥(W : Set (EuclideanSpace ℝ (Fin n))) :=
    isCompact_iff_compactSpace.1 W.isCompact
  have : CompactSpace (ℕ → ↥(W : Set (EuclideanSpace ℝ (Fin n)))) := Pi.compactSpace
  have hrange : minimalRPI M W =
      Set.range fun w : ℕ → ↥(W : Set (EuclideanSpace ℝ (Fin n))) ↦
        ∑' k : ℕ, WithLp.toLp 2 (M ^ k *ᵥ (w k).1.ofLp) := by ext y; simp [minimalRPI, eq_comm]
  rw [hrange]; exact isCompact_range (continuous_minimalRPI_series hM W)

/-- The minimal RPI set `minimalRPI M W` packaged as a `EuclideanDomain n`. -/
@[expose] def minimalRPIDomain {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchurStable M)
    (W : EuclideanDomain n) : EuclideanDomain n where
  carrier := minimalRPI M W
  isCompact' := isCompact_minimalRPI hM W
  nonempty' := nonempty_minimalRPI M W

@[simp] theorem coe_minimalRPIDomain {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchurStable M)
    (W : EuclideanDomain n) :
    (minimalRPIDomain hM W : Set (EuclideanSpace ℝ (Fin n))) = minimalRPI M W := rfl

/-- Exact fixed-point invariance identity $Y^\star = M Y^\star \oplus W$. -/
theorem mem_minimalRPI_iff_step {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchurStable M)
    (W : EuclideanDomain n) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ minimalRPI M W ↔
      ∃ y' ∈ minimalRPI M W, ∃ w ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
        y = WithLp.toLp 2 (M *ᵥ y'.ofLp) + w := by
  refine ⟨?_, ?_⟩
  · intro hy; rw [mem_minimalRPI_def] at hy; obtain ⟨v, rfl⟩ := hy
    have hs := summable_minimalRPI_series hM W v
    have hs_tail := summable_minimalRPI_series hM W (fun k ↦ v (k + 1))
    let y' : EuclideanSpace ℝ (Fin n) := ∑' k : ℕ, WithLp.toLp 2 (M ^ k *ᵥ (v (k + 1)).1.ofLp)
    refine ⟨y', (mem_minimalRPI_def M W _).2 ⟨fun k ↦ v (k + 1), rfl⟩, (v 0).1, (v 0).2, ?_⟩
    rw [hs.tsum_eq_zero_add]
    have h0 : WithLp.toLp 2 (M ^ 0 *ᵥ (v 0).1.ofLp) = (v 0).1 := by ext i; simp
    have htail : (∑' k : ℕ, WithLp.toLp 2 (M ^ (k + 1) *ᵥ (v (k + 1)).1.ofLp)) =
        WithLp.toLp 2 (M *ᵥ y'.ofLp) := by
      have hmap : (∑' k : ℕ, WithLp.toLp 2 (M ^ (k + 1) *ᵥ (v (k + 1)).1.ofLp)) =
          ∑' k : ℕ, Matrix.toEuclideanCLM (𝕜 := ℝ) M
            (WithLp.toLp 2 (M ^ k *ᵥ (v (k + 1)).1.ofLp)) :=
        tsum_congr fun k ↦ by rw [pow_succ', Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec]
      rw [hmap, ← (Matrix.toEuclideanCLM (𝕜 := ℝ) M).map_tsum hs_tail]; rfl
    rw [h0, htail, add_comm]
  · rintro ⟨y', hy', w, hw, rfl⟩
    rw [mem_minimalRPI_def] at hy'; obtain ⟨v, rfl⟩ := hy'
    let v' : ℕ → ↥(W : Set (EuclideanSpace ℝ (Fin n))) :=
      fun k ↦ match k with | 0 => ⟨w, hw⟩ | k + 1 => v k
    have hs' := summable_minimalRPI_series hM W v'
    have hs := summable_minimalRPI_series hM W v
    refine (mem_minimalRPI_def M W _).2 ⟨v', ?_⟩
    rw [hs'.tsum_eq_zero_add]
    have h0 : WithLp.toLp 2 (M ^ 0 *ᵥ (v' 0).1.ofLp) = w := by ext i; simp [v']
    have htail : (∑' k : ℕ, WithLp.toLp 2 (M ^ (k + 1) *ᵥ (v' (k + 1)).1.ofLp)) =
        WithLp.toLp 2 (M *ᵥ (∑' k : ℕ, WithLp.toLp 2 (M ^ k *ᵥ (v k).1.ofLp)).ofLp) := by
      have hmap : (∑' k : ℕ, WithLp.toLp 2 (M ^ (k + 1) *ᵥ (v' (k + 1)).1.ofLp)) =
          ∑' k : ℕ, Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 (M ^ k *ᵥ (v k).1.ofLp)) :=
        tsum_congr fun k ↦ by
          simp only [v', pow_succ', Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec]
      rw [hmap, ← (Matrix.toEuclideanCLM (𝕜 := ℝ) M).map_tsum hs]; rfl
    rw [h0, htail, add_comm]

theorem add_mem_minimalRPI {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchurStable M)
    {W : EuclideanDomain n} {y' w : EuclideanSpace ℝ (Fin n)} (hy' : y' ∈ minimalRPI M W)
    (hw : w ∈ (W : Set (EuclideanSpace ℝ (Fin n)))) :
    WithLp.toLp 2 (M *ᵥ y'.ofLp) + w ∈ minimalRPI M W :=
  (mem_minimalRPI_iff_step hM W _).2 ⟨y', hy', w, hw, rfl⟩

theorem zero_mem_minimalRPI {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {W : EuclideanDomain n}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ (W : Set (EuclideanSpace ℝ (Fin n)))) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ minimalRPI M W :=
  (mem_minimalRPI_def M W _).2 ⟨fun _ ↦ ⟨0, h0⟩, by simp⟩

/-- Weighted $\Sigma$-distance $\inf_{y' \in S} \|x - y'\|_\Sigma$ from `x` to a set `S`. -/
@[expose] def weightedInfDist {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf ((fun y' : EuclideanSpace ℝ (Fin n) ↦ weightedNorm Sigma (x - y')) '' S)

theorem weightedInfDist_def {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (S : Set (EuclideanSpace ℝ (Fin n))) :
    weightedInfDist Sigma x S =
      sInf ((fun y' : EuclideanSpace ℝ (Fin n) ↦ weightedNorm Sigma (x - y')) '' S) := rfl

theorem weightedInfDist_nonneg {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (S : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ weightedInfDist Sigma x S := by
  rw [weightedInfDist_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ weightedNorm_nonneg Sigma _

theorem weightedInfDist_le_weightedNorm_of_mem {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin n))}
    {y' : EuclideanSpace ℝ (Fin n)} (hy' : y' ∈ S) :
    weightedInfDist Sigma x S ≤ weightedNorm Sigma (x - y') := by
  rw [weightedInfDist_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ weightedNorm_nonneg Sigma _⟩ ⟨y', hy', rfl⟩

theorem le_weightedInfDist_iff {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : S.Nonempty)
    (r : ℝ) : r ≤ weightedInfDist Sigma x S ↔ ∀ y' ∈ S, r ≤ weightedNorm Sigma (x - y') := by
  rw [weightedInfDist_def]
  exact ⟨fun h y' hy' ↦ h.trans (weightedInfDist_le_weightedNorm_of_mem Sigma x hy'),
    fun h ↦ le_csInf (hS.image _) (by rintro _ ⟨y', hy', rfl⟩; exact h y' hy')⟩

theorem exists_mem_weightedInfDist_eq {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_cpt : IsCompact S) :
    ∃ y' ∈ S, weightedInfDist Sigma x S = weightedNorm Sigma (x - y') := by
  have hcont : Continuous fun y' : EuclideanSpace ℝ (Fin n) ↦ weightedNorm Sigma (x - y') := by
    change Continuous fun y' : EuclideanSpace ℝ (Fin n) ↦
      Real.sqrt (dotProduct (x - y').ofLp (Sigma *ᵥ (x - y').ofLp))
    refine Real.continuous_sqrt.comp ?_; simp only [dotProduct, Matrix.mulVec]; fun_prop
  obtain ⟨y', hy', hmin⟩ := hS_cpt.exists_isMinOn hS_ne hcont.continuousOn
  exact ⟨y', hy', le_antisymm (weightedInfDist_le_weightedNorm_of_mem Sigma x hy')
    ((le_weightedInfDist_iff Sigma x hS_ne _).2 fun z hz ↦ hmin hz)⟩

theorem weightedInfDist_eq_zero_iff_mem {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sigma.PosDef) (x : EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_cpt : IsCompact S) : weightedInfDist Sigma x S = 0 ↔ x ∈ S := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ le_antisymm
    (by simpa using weightedInfDist_le_weightedNorm_of_mem Sigma x hx)
    (weightedInfDist_nonneg Sigma x S)⟩
  obtain ⟨y', hy', hEq⟩ := exists_mem_weightedInfDist_eq Sigma x hS_ne hS_cpt
  rw [h0, eq_comm, weightedNorm_eq_zero_iff hS, sub_eq_zero] at hEq; exact hEq ▸ hy'

theorem abs_weightedInfDist_sub_le {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sigma.PosSemidef) {T : Set (EuclideanSpace ℝ (Fin n))} (hT : T.Nonempty)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |weightedInfDist Sigma x T - weightedInfDist Sigma y T| ≤ weightedNorm Sigma (x - y) := by
  have hdir : ∀ u v : EuclideanSpace ℝ (Fin n),
      weightedInfDist Sigma u T - weightedInfDist Sigma v T ≤ weightedNorm Sigma (u - v) :=
    fun u v ↦ by
    have h1 :
        weightedInfDist Sigma u T - weightedNorm Sigma (u - v) ≤ weightedInfDist Sigma v T := by
      rw [le_weightedInfDist_iff Sigma v hT]; intro y' hy'
      have htri := weightedNorm_add_le hS (u - v) (v - y')
      rw [show (u - v) + (v - y') = u - y' by abel] at htri
      linarith [weightedInfDist_le_weightedNorm_of_mem Sigma u hy']
    linarith
  exact abs_sub_le_iff.2 ⟨hdir x y, by
    rw [show x - y = -(y - x) by abel, weightedNorm_neg]; exact hdir y x⟩

theorem lipschitzWith_weightedInfDist {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sigma.PosSemidef) {T : Set (EuclideanSpace ℝ (Fin n))} (hT : T.Nonempty) :
    LipschitzWith (Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Sigma‖).toNNReal
      (fun x : EuclideanSpace ℝ (Fin n) ↦ weightedInfDist Sigma x T) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm]
  exact (abs_weightedInfDist_sub_le hS hT x y).trans (weightedNorm_le_sqrt_opNorm_mul_norm Sigma _)

theorem weightedInfDist_minimalRPI_step_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSchurStable M) (W : EuclideanDomain n) (x : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ (W : Set (EuclideanSpace ℝ (Fin n)))) :
    weightedInfDist (steinMatrix M) (WithLp.toLp 2 (M *ᵥ x.ofLp) + w) (minimalRPI M W) ≤
      steinContractionFactor M * weightedInfDist (steinMatrix M) x (minimalRPI M W) := by
  obtain ⟨y', hy', hEq⟩ := exists_mem_weightedInfDist_eq (steinMatrix M) x
    (nonempty_minimalRPI M W) (isCompact_minimalRPI hM W)
  have hdiff : (WithLp.toLp 2 (M *ᵥ x.ofLp) + w) - (WithLp.toLp 2 (M *ᵥ y'.ofLp) + w) =
      WithLp.toLp 2 (M *ᵥ (x - y').ofLp) := by ext i; simp [Matrix.mulVec_sub]
  calc weightedInfDist (steinMatrix M) (WithLp.toLp 2 (M *ᵥ x.ofLp) + w) (minimalRPI M W)
      ≤ weightedNorm (steinMatrix M)
          ((WithLp.toLp 2 (M *ᵥ x.ofLp) + w) - (WithLp.toLp 2 (M *ᵥ y'.ofLp) + w)) :=
        weightedInfDist_le_weightedNorm_of_mem _ _ (add_mem_minimalRPI hM hy' hw)
    _ = weightedNorm (steinMatrix M) (WithLp.toLp 2 (M *ᵥ (x - y').ofLp)) := by rw [hdiff]
    _ ≤ steinContractionFactor M * weightedNorm (steinMatrix M) (x - y') :=
        weightedNorm_mulVec_steinMatrix_le hM (x - y')
    _ = steinContractionFactor M * weightedInfDist (steinMatrix M) x (minimalRPI M W) := by
        rw [← hEq]

/-- Repaired Stein terminal cost
$\Pi(x) = \frac{\Lambda}{1 - \alpha} \mathrm{dist}_\Sigma(x, Y^\star)$. -/
@[expose] def steinTerminalCost {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (W : EuclideanDomain n)
    (Λ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Λ / (1 - steinContractionFactor M)) * weightedInfDist (steinMatrix M) x (minimalRPI M W)

theorem steinTerminalCost_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (W : EuclideanDomain n)
    (Λ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    steinTerminalCost M W Λ x =
      (Λ / (1 - steinContractionFactor M)) *
        weightedInfDist (steinMatrix M) x (minimalRPI M W) := rfl

theorem steinTerminalCost_nonneg {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSchurStable M) (W : EuclideanDomain n) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ steinTerminalCost M W Λ x :=
  mul_nonneg (div_nonneg hΛ (sub_pos.2 (steinContractionFactor_lt_one hn hM)).le)
    (weightedInfDist_nonneg _ _ _)

theorem steinTerminalCost_eq_zero_of_mem {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {W : EuclideanDomain n} (Λ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ minimalRPI M W) :
    steinTerminalCost M W Λ x = 0 := by
  have h0 : weightedInfDist (steinMatrix M) x (minimalRPI M W) = 0 :=
    le_antisymm (by simpa using weightedInfDist_le_weightedNorm_of_mem (steinMatrix M) x hx)
      (weightedInfDist_nonneg _ _ _)
  simp [steinTerminalCost_def, h0]

theorem steinTerminalCost_eq_zero_iff_mem {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSchurStable M) (W : EuclideanDomain n) {Λ : ℝ} (hΛ : 0 < Λ)
    (x : EuclideanSpace ℝ (Fin n)) : steinTerminalCost M W Λ x = 0 ↔ x ∈ minimalRPI M W := by
  have hcoef : 0 < Λ / (1 - steinContractionFactor M) :=
    div_pos hΛ (sub_pos.2 (steinContractionFactor_lt_one hn hM))
  rw [steinTerminalCost_def, mul_eq_zero, or_iff_right hcoef.ne']
  exact weightedInfDist_eq_zero_iff_mem (posDef_steinMatrix hM) x
    (nonempty_minimalRPI M W) (isCompact_minimalRPI hM W)

theorem lipschitzWith_steinTerminalCost {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSchurStable M) (W : EuclideanDomain n) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    LipschitzWith ((Λ / (1 - steinContractionFactor M)) *
      Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (steinMatrix M)‖).toNNReal
      (steinTerminalCost M W Λ) := by
  have hcoef := div_nonneg hΛ (sub_pos.2 (steinContractionFactor_lt_one hn hM)).le
  have hd := fun x y ↦ (lipschitzWith_weightedInfDist (posDef_steinMatrix hM).posSemidef
    (nonempty_minimalRPI M W)).dist_le_mul x y
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg hcoef (Real.sqrt_nonneg _)),
    steinTerminalCost_def, steinTerminalCost_def, ← mul_sub, abs_mul, abs_of_nonneg hcoef]
  have hxy := hd x y
  rw [Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hxy
  calc (Λ / (1 - steinContractionFactor M)) *
      |weightedInfDist (steinMatrix M) x (minimalRPI M W) -
        weightedInfDist (steinMatrix M) y (minimalRPI M W)|
      ≤ (Λ / (1 - steinContractionFactor M)) *
          (Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (steinMatrix M)‖ * dist x y) := by gcongr
    _ = (Λ / (1 - steinContractionFactor M) *
          Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (steinMatrix M)‖) * dist x y := by ring

theorem steinTerminalCost_step_le {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSchurStable M) (W : EuclideanDomain n) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {Θ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n))
    (hΘ : Θ₀ x ≤ Λ * weightedInfDist (steinMatrix M) x (minimalRPI M W))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ (W : Set (EuclideanSpace ℝ (Fin n)))) :
    Θ₀ x + steinTerminalCost M W Λ (WithLp.toLp 2 (M *ᵥ x.ofLp) + w) ≤
      steinTerminalCost M W Λ x := by
  have h1α : 0 < 1 - steinContractionFactor M := sub_pos.2 (steinContractionFactor_lt_one hn hM)
  have hcoef : 0 ≤ Λ / (1 - steinContractionFactor M) := div_nonneg hΛ h1α.le
  have hstep := weightedInfDist_minimalRPI_step_le hM W x hw
  rw [steinTerminalCost_def, steinTerminalCost_def]
  calc Θ₀ x + (Λ / (1 - steinContractionFactor M)) *
      weightedInfDist (steinMatrix M) (WithLp.toLp 2 (M *ᵥ x.ofLp) + w) (minimalRPI M W)
      ≤ Λ * weightedInfDist (steinMatrix M) x (minimalRPI M W) +
          (Λ / (1 - steinContractionFactor M)) *
            (steinContractionFactor M *
              weightedInfDist (steinMatrix M) x (minimalRPI M W)) := by gcongr
    _ = (Λ / (1 - steinContractionFactor M)) *
          weightedInfDist (steinMatrix M) x (minimalRPI M W) := by field_simp [h1α.ne']; ring

/-- Worst-case ancillary Lyapunov descent for `steinTerminalCost`. -/
theorem steinTerminalCost_max_descent {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSchurStable M) (W : EuclideanDomain n) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {Θ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n))
    (hΘ : Θ₀ x ≤ Λ * weightedInfDist (steinMatrix M) x (minimalRPI M W)) :
    Θ₀ x + sSup ((fun w : EuclideanSpace ℝ (Fin n) ↦
      steinTerminalCost M W Λ (WithLp.toLp 2 (M *ᵥ x.ofLp) + w)) ''
        (W : Set (EuclideanSpace ℝ (Fin n)))) ≤ steinTerminalCost M W Λ x := by
  have hle : sSup ((fun w : EuclideanSpace ℝ (Fin n) ↦
      steinTerminalCost M W Λ (WithLp.toLp 2 (M *ᵥ x.ofLp) + w)) ''
        (W : Set (EuclideanSpace ℝ (Fin n)))) ≤ steinTerminalCost M W Λ x - Θ₀ x :=
    csSup_le (W.nonempty.image _) fun _ ⟨w, hw, hw_eq⟩ ↦
      hw_eq ▸ by linarith [steinTerminalCost_step_le hn hM W hΛ x hΘ hw]
  linarith

end MinimalRPI

end Papers.arxiv_2206_09085

end

