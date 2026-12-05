module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Hong Wang, Yaru Fu, Guanghua
   Yang, Shaodan Ma, Xinrong Ye, "Outage Performance and Optimal Design of MIMO-NOMA Enhanced
   Small Cell Networks With Imperfect Channel-State Information", arXiv:2209.11390 (v1),
   https://arxiv.org/abs/2209.11390. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2209_11390.Defs
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Optimal System Design, Signal Alignment, and Non-Vacuity Witness

This module formalizes Section V and Algorithm 1 of Zheng Shi, Hong Wang, Yaru Fu, Guanghua Yang,
Shaodan Ma, and Xinrong Ye, *Outage Performance and Optimal Design of MIMO-NOMA Enhanced Small
Cell Networks With Imperfect Channel-State Information* (`arXiv:2209.11390v1`), together with a
joint non-vacuity witness instantiating the Table 1 simulation parameters:

1. Antenna-selection matrices `Y_i`, their cardinality `M! / (M - K)!`
   (`card_antennaSelections`, `card_antennaSelections_eq_div_factorial`), isometry `Lᴴ L = I_K`,
   and column/row sparsity properties (Algorithm 1).
2. Signal-alignment nullspace dimension bound `2N - K` and existence of nonzero aligned receiver
   filters `(u_k, u_{k̃})` when `0 < N` and `K ≤ N` (eqs. (74)–(75)).
3. Zero-forcing precoding `V = L G⁻¹ᴴ D` (eq. (76)), verifying positivity of effective channel
   gains, unit column norms `‖v_k‖ = 1`, exact cancellation of inter-pair interference, and exact
   effective channel gains `|uᴴ Ĥ v_k|^2 = γ_k`. (Note: we follow eq. (76)'s convention
   `G = (g_1, ..., g_K)` rather than the typographical conjugate-transpose in Algorithm 1 Step 4.)
4. Algorithm 1 max-min antenna selection and precoder properties.
5. Decoupling of the `2K`-variable conditional goodput maximization into `K` independent
   2-variable per-pair subproblems (eqs. (77)–(78)).
6. Joint non-vacuity witness at exact Table 1 parameters (`M = 3, N = 2, K = 2, α = 7/2, c = 5/4,
   λ_b = 10⁻⁵, P = 10⁻¹ W, ρ_I = 10^(-3/2) W, σ² = 10^(-129/10) W, K_{zk} = 100, β_k² = 3/10`)
   with Toeplitz exponential correlation matrices `R_r, R_t` (`κ = 9/10`).

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11390

open Real
open scoped Matrix ComplexOrder

/-! ### 1. Antenna Selection Matrices (Algorithm 1) -/

/-- Antenna-selection matrix `Y_e ∈ ℂ^{M × K}` associated with an injection `e : Fin K ↪ Fin M`,
having entry `1` at `(e k, k)` and `0` elsewhere (Algorithm 1). -/
def antennaSelectionMatrix {M K : ℕ} (e : Fin K ↪ Fin M) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun m k ↦ if m = e k then 1 else 0

/-- Evaluation lemma for `antennaSelectionMatrix`. -/
@[simp]
theorem antennaSelectionMatrix_apply {M K : ℕ} (e : Fin K ↪ Fin M) (m : Fin M) (k : Fin K) :
    antennaSelectionMatrix e m k = if m = e k then 1 else 0 := by rfl

/-- The number of candidate `M × K` antenna-selection matrices is the falling factorial
`M.descFactorial K`. -/
theorem card_antennaSelections (M K : ℕ) :
    Fintype.card (Fin K ↪ Fin M) = M.descFactorial K := by
  simp [Fintype.card_embedding_eq]

/-- For `K ≤ M`, the number of candidate antenna-selection matrices equals `M! / (M - K)!`
(Algorithm 1). -/
theorem card_antennaSelections_eq_div_factorial {M K : ℕ} (hKM : K ≤ M) :
    Fintype.card (Fin K ↪ Fin M) = M.factorial / (M - K).factorial := by
  rw [card_antennaSelections, Nat.descFactorial_eq_div hKM]

/-- Every antenna-selection matrix is an isometry: `Y_eᴴ Y_e = I_K` (Section V). -/
theorem antennaSelectionMatrix_conjTranspose_mul_self {M K : ℕ} (e : Fin K ↪ Fin M) :
    (antennaSelectionMatrix e)ᴴ * antennaSelectionMatrix e = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, antennaSelectionMatrix_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : e i ≠ e j := fun h ↦ hij (e.injective h)
      simp [hij, hne]
  · intro m _ hm
    simp [hm]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Each column of `antennaSelectionMatrix e` contains a unique `1` and `0`s elsewhere
(Algorithm 1). -/
theorem antennaSelectionMatrix_column_one {M K : ℕ} (e : Fin K ↪ Fin M) (k : Fin K) :
    (∃! m : Fin M, antennaSelectionMatrix e m k = 1) ∧
      ∀ m : Fin M, antennaSelectionMatrix e m k = 0 ∨ antennaSelectionMatrix e m k = 1 := by
  refine ⟨⟨e k, by simp, fun m hm ↦ ?_⟩, fun m ↦ ?_⟩
  · by_contra hne
    simp [hne] at hm
  · by_cases hm : m = e k
    · exact Or.inr (by simp [hm])
    · exact Or.inl (by simp [hm])

/-- Each row of `antennaSelectionMatrix e` contains at most one `1` and `0`s elsewhere
(Algorithm 1). -/
theorem antennaSelectionMatrix_row_at_most_one {M K : ℕ} (e : Fin K ↪ Fin M) (m : Fin M) :
    (∀ k₁ k₂ : Fin K, antennaSelectionMatrix e m k₁ = 1 →
      antennaSelectionMatrix e m k₂ = 1 → k₁ = k₂) ∧
      ∀ k : Fin K, antennaSelectionMatrix e m k = 0 ∨ antennaSelectionMatrix e m k = 1 := by
  refine ⟨fun k₁ k₂ h₁ h₂ ↦ ?_, fun k ↦ ?_⟩
  · have hm₁ : m = e k₁ := by
      by_contra hne; simp [hne] at h₁
    have hm₂ : m = e k₂ := by
      by_contra hne; simp [hne] at h₂
    exact e.injective (hm₁.symm.trans hm₂)
  · by_cases hm : m = e k
    · exact Or.inr (by simp [hm])
    · exact Or.inl (by simp [hm])

/-! ### 2. Signal Alignment and Receiver Filter Existence (eqs. (74)–(75)) -/

/-- The `K × 2N` signal-alignment matrix `((Hnear * L)ᴴ, -(Hfar * L)ᴴ)` whose kernel consists of
aligned receiver filter pairs `(uNear, uFar)` satisfying `g_k = g_{k̃}` (Section V). -/
def alignmentMatrix {N M K : ℕ} (Hnear Hfar : Matrix (Fin N) (Fin M) ℂ)
    (L : Matrix (Fin M) (Fin K) ℂ) : Matrix (Fin K) (Fin N ⊕ Fin N) ℂ :=
  Matrix.of fun k j ↦ Sum.elim (fun n ↦ (Hnear * L)ᴴ k n) (fun n ↦ -((Hfar * L)ᴴ k n)) j

/-- Evaluation lemma for `alignmentMatrix` on left-block columns. -/
@[simp]
theorem alignmentMatrix_apply_inl {N M K : ℕ} (Hnear Hfar : Matrix (Fin N) (Fin M) ℂ)
    (L : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) (n : Fin N) :
    alignmentMatrix Hnear Hfar L k (Sum.inl n) = (Hnear * L)ᴴ k n := by rfl

/-- Evaluation lemma for `alignmentMatrix` on right-block columns. -/
@[simp]
theorem alignmentMatrix_apply_inr {N M K : ℕ} (Hnear Hfar : Matrix (Fin N) (Fin M) ℂ)
    (L : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) (n : Fin N) :
    alignmentMatrix Hnear Hfar L k (Sum.inr n) = -((Hfar * L)ᴴ k n) := by rfl

/-- Kernel characterization: `(uNear, uFar)` lies in the kernel of `alignmentMatrix Hnear Hfar L`
if and only if `(Hnear * L)ᴴ *ᵥ uNear = (Hfar * L)ᴴ *ᵥ uFar`, i.e., `g_k = g_{k̃}`. -/
theorem alignmentMatrix_mulVec_eq_zero_iff {N M K : ℕ} (Hnear Hfar : Matrix (Fin N) (Fin M) ℂ)
    (L : Matrix (Fin M) (Fin K) ℂ) (uNear uFar : Fin N → ℂ) :
    alignmentMatrix Hnear Hfar L *ᵥ Sum.elim uNear uFar = 0 ↔
      (Hnear * L)ᴴ *ᵥ uNear = (Hfar * L)ᴴ *ᵥ uFar := by
  constructor
  · intro h
    ext k
    have hk := congr_fun h k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_sum_type,
      alignmentMatrix_apply_inl, alignmentMatrix_apply_inr, Sum.elim_inl, Sum.elim_inr,
      neg_mul, Finset.sum_neg_distrib] at hk ⊢
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hk)
  · intro h
    ext k
    have hk := congr_fun h k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_sum_type,
      alignmentMatrix_apply_inl, alignmentMatrix_apply_inr, Sum.elim_inl, Sum.elim_inr,
      neg_mul, Finset.sum_neg_distrib] at hk ⊢
    rw [hk, add_neg_cancel]

/-- Conjugate-transpose inner-product identity `star u ⬝ᵥ (A *ᵥ x) = star (Aᴴ *ᵥ u) ⬝ᵥ x`. -/
private theorem star_dotProduct_mulVec {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (u : Fin N → ℂ) (x : Fin K → ℂ) :
    star u ⬝ᵥ (A *ᵥ x) = star (Aᴴ *ᵥ u) ⬝ᵥ x := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Equivalent inner-product characterization of signal alignment:
`g_k = g_{k̃}` iff `u_kᴴ (Hnear L) x = u_{k̃}ᴴ (Hfar L) x` for all `x ∈ ℂ^K`. -/
theorem aligned_filters_iff_dotProduct {N M K : ℕ} (Hnear Hfar : Matrix (Fin N) (Fin M) ℂ)
    (L : Matrix (Fin M) (Fin K) ℂ) (uNear uFar : Fin N → ℂ) :
    (Hnear * L)ᴴ *ᵥ uNear = (Hfar * L)ᴴ *ᵥ uFar ↔
      ∀ x : Fin K → ℂ, star uNear ⬝ᵥ (Hnear * L) *ᵥ x = star uFar ⬝ᵥ (Hfar * L) *ᵥ x := by
  constructor
  · intro h x
    rw [star_dotProduct_mulVec, star_dotProduct_mulVec, h]
  · intro h
    ext k
    have hk := h (Pi.single k 1)
    rw [star_dotProduct_mulVec, star_dotProduct_mulVec] at hk
    simp only [dotProduct, Pi.star_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
    exact star_injective hk

/-- Nullity lower bound: the signal-alignment kernel has complex dimension at least `2N - K`
(Section V, eq. (75)). -/
theorem finrank_ker_alignmentMatrix_ge {N M K : ℕ} (Hnear Hfar : Matrix (Fin N) (Fin M) ℂ)
    (L : Matrix (Fin M) (Fin K) ℂ) :
    2 * N - K ≤
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (alignmentMatrix Hnear Hfar L))) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toLin' (alignmentMatrix Hnear Hfar L))
  have hdom : Module.finrank ℂ (Fin N ⊕ Fin N → ℂ) = 2 * N := by
    rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin]
    omega
  have hrng : Module.finrank ℂ
      (LinearMap.range (Matrix.toLin' (alignmentMatrix Hnear Hfar L))) ≤ K := by
    calc Module.finrank ℂ (LinearMap.range (Matrix.toLin' (alignmentMatrix Hnear Hfar L)))
        ≤ Module.finrank ℂ (Fin K → ℂ) := Submodule.finrank_le _
      _ = K := by rw [Module.finrank_pi, Fintype.card_fin]
  omega

/-- Existence of a nonzero aligned receiver filter pair `(uNear, uFar)` whenever `0 < N` and
`K ≤ N` (Section V, eq. (75)). -/
theorem exists_nonzero_aligned_filters {N M K : ℕ} (hN : 0 < N) (hKN : K ≤ N)
    (Hnear Hfar : Matrix (Fin N) (Fin M) ℂ) (L : Matrix (Fin M) (Fin K) ℂ) :
    ∃ uNear uFar : Fin N → ℂ, (uNear ≠ 0 ∨ uFar ≠ 0) ∧
      (Hnear * L)ᴴ *ᵥ uNear = (Hfar * L)ᴴ *ᵥ uFar := by
  have hpos : 0 < Module.finrank ℂ
      (LinearMap.ker (Matrix.toLin' (alignmentMatrix Hnear Hfar L))) := by
    have hge := finrank_ker_alignmentMatrix_ge Hnear Hfar L
    omega
  have hne : LinearMap.ker (Matrix.toLin' (alignmentMatrix Hnear Hfar L)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨w ∘ Sum.inl, w ∘ Sum.inr, ?_, ?_⟩
  · by_contra hboth
    push Not at hboth
    apply hw_ne
    ext j
    cases j with
    | inl n => exact congr_fun hboth.1 n
    | inr n => exact congr_fun hboth.2 n
  · have hsum : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by
      ext j; cases j <;> rfl
    rw [← alignmentMatrix_mulVec_eq_zero_iff, hsum]
    simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hw_mem

/-! ### 3. Zero-Forcing Precoding Matrix `V = L G^(-H) D` (eq. (76)) -/

/-- The `K × K` aligned effective channel matrix `G = (g_1, ..., g_K)` whose `k`-th column is
`g_k = (Hnear_k * L)ᴴ *ᵥ uNear_k` (Section V, eq. (76)).
We follow eq. (76)'s convention `G = (g_1, ..., g_K)` rather than the typographical extra
conjugate-transpose in Algorithm 1 Step 4. -/
def alignedChannelMatrix {N M K : ℕ} (Hnear : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (L : Matrix (Fin M) (Fin K) ℂ) (uNear : Fin K → Fin N → ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun j k ↦ ((Hnear k * L)ᴴ *ᵥ uNear k) j

/-- Evaluation lemma for `alignedChannelMatrix`. -/
@[simp]
theorem alignedChannelMatrix_apply {N M K : ℕ} (Hnear : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (L : Matrix (Fin M) (Fin K) ℂ) (uNear : Fin K → Fin N → ℂ) (j k : Fin K) :
    alignedChannelMatrix Hnear L uNear j k = ((Hnear k * L)ᴴ *ᵥ uNear k) j := by rfl

/-- Effective channel gain `γ_k = 1 / ((G⁻¹ G⁻¹ᴴ)_{k,k}).re` for user pair `k`
(eq. (76) and Algorithm 1 Step 5). -/
def effChannelGain {K : ℕ} (G : Matrix (Fin K) (Fin K) ℂ) (k : Fin K) : ℝ :=
  1 / ((G⁻¹ * G⁻¹ᴴ) k k).re

/-- Unfolding lemma for `effChannelGain`. -/
theorem effChannelGain_def {K : ℕ} (G : Matrix (Fin K) (Fin K) ℂ) (k : Fin K) :
    effChannelGain G k = 1 / ((G⁻¹ * G⁻¹ᴴ) k k).re := by rfl

/-- Column-normalization diagonal matrix `D = diag(√γ_1, ..., √γ_K)` ensuring unit-norm precoding
vectors `‖v_k‖ = ‖p_k‖ = 1` (eq. (76)). -/
def normDiag {K : ℕ} (G : Matrix (Fin K) (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun k ↦ ((Real.sqrt (effChannelGain G k) : ℝ) : ℂ)

/-- Unfolding lemma for `normDiag`. -/
theorem normDiag_def {K : ℕ} (G : Matrix (Fin K) (Fin K) ℂ) :
    normDiag G = Matrix.diagonal fun k ↦ ((Real.sqrt (effChannelGain G k) : ℝ) : ℂ) := by rfl

/-- Entry evaluation for `normDiag`. -/
@[simp]
theorem normDiag_apply {K : ℕ} (G : Matrix (Fin K) (Fin K) ℂ) (i j : Fin K) :
    normDiag G i j = if i = j then ((Real.sqrt (effChannelGain G i) : ℝ) : ℂ) else 0 := by
  simp [normDiag_def, Matrix.diagonal_apply]

/-- Zero-forcing precoding matrix `V = L G⁻¹ᴴ D` (eq. (76)). -/
def zfPrecoder {M K : ℕ} (L : Matrix (Fin M) (Fin K) ℂ) (G : Matrix (Fin K) (Fin K) ℂ) :
    Matrix (Fin M) (Fin K) ℂ :=
  L * G⁻¹ᴴ * normDiag G

/-- Unfolding lemma for `zfPrecoder`. -/
theorem zfPrecoder_def {M K : ℕ} (L : Matrix (Fin M) (Fin K) ℂ) (G : Matrix (Fin K) (Fin K) ℂ) :
    zfPrecoder L G = L * G⁻¹ᴴ * normDiag G := by rfl

/-- Real part of diagonal entries of `A * Aᴴ` equals the row squared Euclidean norm. -/
private theorem mul_conjTranspose_diag_re {K : ℕ} (A : Matrix (Fin K) (Fin K) ℂ) (k : Fin K) :
    ((A * Aᴴ) k k).re = ∑ j : Fin K, ‖A k j‖ ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
  simp

/-- Real part of diagonal entries of `Aᴴ * A` equals the column squared Euclidean norm. -/
private theorem conjTranspose_mul_diag_re {M K : ℕ} (A : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    ((Aᴴ * A) k k).re = ∑ m : Fin M, ‖A m k‖ ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
  simp

/-- For invertible `G`, every diagonal entry of `G⁻¹ * G⁻¹ᴴ` has strictly positive real part. -/
theorem inv_mul_inv_conjTranspose_diag_pos {K : ℕ} {G : Matrix (Fin K) (Fin K) ℂ}
    (hG : IsUnit G.det) (k : Fin K) :
    0 < ((G⁻¹ * G⁻¹ᴴ) k k).re := by
  rw [mul_conjTranspose_diag_re]
  have hrow : ∃ j : Fin K, G⁻¹ k j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hmul : (G⁻¹ * G) k k = 1 := by
      rw [Matrix.nonsing_inv_mul G hG]
      simp
    have hzero : (G⁻¹ * G) k k = 0 := by
      simp [Matrix.mul_apply, hall]
    rw [hzero] at hmul
    exact zero_ne_one hmul
  obtain ⟨j, hj⟩ := hrow
  calc 0 < ‖G⁻¹ k j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj)
    _ ≤ ∑ i : Fin K, ‖G⁻¹ k i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖G⁻¹ k i‖) (Finset.mem_univ j)

/-- For invertible `G`, every effective channel gain `γ_k` is strictly positive. -/
theorem effChannelGain_pos {K : ℕ} {G : Matrix (Fin K) (Fin K) ℂ}
    (hG : IsUnit G.det) (k : Fin K) :
    0 < effChannelGain G k := by
  rw [effChannelGain_def]
  exact one_div_pos.mpr (inv_mul_inv_conjTranspose_diag_pos hG k)

/-- Every column of `zfPrecoder L G = L G⁻¹ᴴ D` has unit Euclidean norm (`‖v_k‖ = ‖p_k‖ = 1`)
whenever `G` is invertible and `Lᴴ L = I_K` (Section V, eq. (76)). -/
theorem zfPrecoder_col_norm_sq {M K : ℕ} {L : Matrix (Fin M) (Fin K) ℂ}
    {G : Matrix (Fin K) (Fin K) ℂ} (hG : IsUnit G.det) (hL : Lᴴ * L = 1) (k : Fin K) :
    ∑ m : Fin M, ‖zfPrecoder L G m k‖ ^ 2 = 1 := by
  rw [← conjTranspose_mul_diag_re]
  have hD : (normDiag G)ᴴ = normDiag G := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.conjTranspose_apply, normDiag_apply]
    · have h' : j ≠ i := Ne.symm h
      simp [Matrix.conjTranspose_apply, normDiag_apply, h, h']
  have hVV : (zfPrecoder L G)ᴴ * zfPrecoder L G =
      normDiag G * (G⁻¹ * G⁻¹ᴴ) * normDiag G := by
    rw [zfPrecoder_def]
    calc (L * G⁻¹ᴴ * normDiag G)ᴴ * (L * G⁻¹ᴴ * normDiag G)
        = (normDiag G)ᴴ * (G⁻¹ᴴ)ᴴ * Lᴴ * (L * G⁻¹ᴴ * normDiag G) := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = normDiag G * G⁻¹ * (Lᴴ * L) * G⁻¹ᴴ * normDiag G := by
          rw [hD, Matrix.conjTranspose_conjTranspose]
          simp [Matrix.mul_assoc]
      _ = normDiag G * (G⁻¹ * G⁻¹ᴴ) * normDiag G := by
          rw [hL, Matrix.mul_one]
          simp [Matrix.mul_assoc]
  rw [hVV]
  have hdiag : (normDiag G * (G⁻¹ * G⁻¹ᴴ) * normDiag G) k k =
      ((effChannelGain G k : ℝ) : ℂ) * (G⁻¹ * G⁻¹ᴴ) k k := by
    simp only [normDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hsq : ((Real.sqrt (effChannelGain G k) : ℝ) : ℂ) *
        ((Real.sqrt (effChannelGain G k) : ℝ) : ℂ) = ((effChannelGain G k : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (effChannelGain_pos hG k))]
    calc ((Real.sqrt (effChannelGain G k) : ℝ) : ℂ) * (G⁻¹ * G⁻¹ᴴ) k k *
          ((Real.sqrt (effChannelGain G k) : ℝ) : ℂ)
        = (((Real.sqrt (effChannelGain G k) : ℝ) : ℂ) *
            ((Real.sqrt (effChannelGain G k) : ℝ) : ℂ)) * (G⁻¹ * G⁻¹ᴴ) k k := by ring
      _ = ((effChannelGain G k : ℝ) : ℂ) * (G⁻¹ * G⁻¹ᴴ) k k := by rw [hsq]
  rw [hdiag, Complex.re_ofReal_mul, effChannelGain_def]
  have hpos : ((G⁻¹ * G⁻¹ᴴ) k k).re ≠ 0 :=
    ne_of_gt (inv_mul_inv_conjTranspose_diag_pos hG k)
  field_simp [hpos]

/-- Column factorization of `zfPrecoder L G = L * (G⁻¹ᴴ * normDiag G)`. -/
private theorem zfPrecoder_col {M K : ℕ} (L : Matrix (Fin M) (Fin K) ℂ)
    (G : Matrix (Fin K) (Fin K) ℂ) (i : Fin K) :
    (fun m ↦ zfPrecoder L G m i) = L *ᵥ (fun j ↦ (G⁻¹ᴴ * normDiag G) j i) := by
  ext m
  rw [zfPrecoder_def, Matrix.mul_assoc, Matrix.mul_apply]
  rfl

/-- Exact projection formula `uNear_kᴴ Hnear_k V e_i = D_{k,i}` for the zero-forcing precoder
`V = L G⁻¹ᴴ D`. -/
private theorem projMean_zfPrecoder_eq_normDiag {N M K : ℕ}
    {Hnear : Fin K → Matrix (Fin N) (Fin M) ℂ} {L : Matrix (Fin M) (Fin K) ℂ}
    {uNear : Fin K → Fin N → ℂ} {G : Matrix (Fin K) (Fin K) ℂ}
    (hG : IsUnit G.det)
    (hGeq : G = Matrix.of fun j k ↦ ((Hnear k * L)ᴴ *ᵥ uNear k) j) (k i : Fin K) :
    projMean (uNear k) (Hnear k) (zfPrecoder L G) i = normDiag G k i := by
  rw [projMean_apply, zfPrecoder_col, Matrix.mulVec_mulVec, star_dotProduct_mulVec]
  have hdot : star ((Hnear k * L)ᴴ *ᵥ uNear k) ⬝ᵥ (fun j ↦ (G⁻¹ᴴ * normDiag G) j i) =
      (Gᴴ * (G⁻¹ᴴ * normDiag G)) k i := by
    simp only [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply, hGeq,
      Matrix.of_apply]
  rw [hdot, ← Matrix.mul_assoc]
  have hGG : Gᴴ * G⁻¹ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul G hG, Matrix.conjTranspose_one]
  rw [hGG, Matrix.one_mul]

/-- Exact cancellation of inter-pair interference (`μ_i = μ_{ĩ} = 0` for `i ≠ k`, eq. (74)) for
the zero-forcing precoder `V = L G⁻¹ᴴ D` with aligned receiver filters. -/
theorem zfPrecoder_zero_interPair_interference {N M K : ℕ}
    {Hnear Hfar : Fin K → Matrix (Fin N) (Fin M) ℂ} {L : Matrix (Fin M) (Fin K) ℂ}
    {uNear uFar : Fin K → Fin N → ℂ} {G : Matrix (Fin K) (Fin K) ℂ}
    (hG : IsUnit G.det)
    (hGeq : G = Matrix.of fun j k ↦ ((Hnear k * L)ᴴ *ᵥ uNear k) j)
    (halign : ∀ k : Fin K, (Hnear k * L)ᴴ *ᵥ uNear k = (Hfar k * L)ᴴ *ᵥ uFar k)
    {k i : Fin K} (hki : k ≠ i) :
    projMean (uNear k) (Hnear k) (zfPrecoder L G) i = 0 ∧
      projMean (uFar k) (Hfar k) (zfPrecoder L G) i = 0 := by
  have hnear : projMean (uNear k) (Hnear k) (zfPrecoder L G) i = 0 := by
    rw [projMean_zfPrecoder_eq_normDiag hG hGeq k i, normDiag_apply]
    simp [hki]
  have hfarEq : projMean (uFar k) (Hfar k) (zfPrecoder L G) i =
      projMean (uNear k) (Hnear k) (zfPrecoder L G) i := by
    rw [projMean_apply, projMean_apply, zfPrecoder_col, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact ((aligned_filters_iff_dotProduct (Hnear k) (Hfar k) L (uNear k) (uFar k)).mp
      (halign k) _).symm
  exact ⟨hnear, hfarEq.trans hnear⟩

/-- Exact effective channel gain identity `|u_kᴴ Hnear_k v_k|^2 = |u_{k̃}ᴴ Hfar_k v_k|^2 = γ_k`
for the zero-forcing precoder `V = L G⁻¹ᴴ D` with aligned receiver filters (Algorithm 1 Step 5). -/
theorem zfPrecoder_effective_channel_gain {N M K : ℕ}
    {Hnear Hfar : Fin K → Matrix (Fin N) (Fin M) ℂ} {L : Matrix (Fin M) (Fin K) ℂ}
    {uNear uFar : Fin K → Fin N → ℂ} {G : Matrix (Fin K) (Fin K) ℂ}
    (hG : IsUnit G.det)
    (hGeq : G = Matrix.of fun j k ↦ ((Hnear k * L)ᴴ *ᵥ uNear k) j)
    (halign : ∀ k : Fin K, (Hnear k * L)ᴴ *ᵥ uNear k = (Hfar k * L)ᴴ *ᵥ uFar k)
    (k : Fin K) :
    ‖projMean (uNear k) (Hnear k) (zfPrecoder L G) k‖ ^ 2 = effChannelGain G k ∧
      ‖projMean (uFar k) (Hfar k) (zfPrecoder L G) k‖ ^ 2 = effChannelGain G k := by
  have hnear : ‖projMean (uNear k) (Hnear k) (zfPrecoder L G) k‖ ^ 2 = effChannelGain G k := by
    rw [projMean_zfPrecoder_eq_normDiag hG hGeq k k, normDiag_apply]
    simp [Real.sq_sqrt (le_of_lt (effChannelGain_pos hG k))]
  have hfarEq : projMean (uFar k) (Hfar k) (zfPrecoder L G) k =
      projMean (uNear k) (Hnear k) (zfPrecoder L G) k := by
    rw [projMean_apply, projMean_apply, zfPrecoder_col, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact ((aligned_filters_iff_dotProduct (Hnear k) (Hfar k) L (uNear k) (uFar k)).mp
      (halign k) _).symm
  exact ⟨hnear, by rw [hfarEq, hnear]⟩

/-! ### 4. Algorithm 1: Max-Min Antenna Selection and Precoder Construction -/

/-- Minimum effective channel gain `γ_{min,e} = min_{k} γ_k` achieved by candidate antenna
selection `e : Fin K ↪ Fin M` and receiver-filter map `filtersOf` (Algorithm 1 Step 6). -/
def minEffGain {N M K : ℕ} (hK : 0 < K) (Hnear : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (filtersOf : (Fin K ↪ Fin M) → (Fin K → (Fin N → ℂ) × (Fin N → ℂ)))
    (e : Fin K ↪ Fin M) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
    effChannelGain (alignedChannelMatrix Hnear (antennaSelectionMatrix e)
      (fun j ↦ (filtersOf e j).1)) k

/-- Unfolding lemma for `minEffGain`. -/
theorem minEffGain_def {N M K : ℕ} (hK : 0 < K) (Hnear : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (filtersOf : (Fin K ↪ Fin M) → (Fin K → (Fin N → ℂ) × (Fin N → ℂ)))
    (e : Fin K ↪ Fin M) :
    minEffGain hK Hnear filtersOf e =
      Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
        effChannelGain (alignedChannelMatrix Hnear (antennaSelectionMatrix e)
          (fun j ↦ (filtersOf e j).1)) k := by rfl

/-- Existence of an antenna selection maximizing `minEffGain` over all `M! / (M - K)!`
candidates. -/
private theorem exists_bestAntennaSelection {N M K : ℕ} (hK : 0 < K) (hKM : K ≤ M)
    (Hnear : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (filtersOf : (Fin K ↪ Fin M) → (Fin K → (Fin N → ℂ) × (Fin N → ℂ))) :
    ∃ e ∈ (Finset.univ : Finset (Fin K ↪ Fin M)),
      ∀ e' ∈ (Finset.univ : Finset (Fin K ↪ Fin M)),
        minEffGain hK Hnear filtersOf e' ≤ minEffGain hK Hnear filtersOf e :=
  Finset.exists_max_image Finset.univ (minEffGain hK Hnear filtersOf)
    ⟨Fin.castLEEmb hKM, Finset.mem_univ _⟩

/-- Optimal antenna selection `e* = argmax_e γ_{min,e}` returned by Algorithm 1 Step 8. -/
def bestAntennaSelection {N M K : ℕ} (hK : 0 < K) (hKM : K ≤ M)
    (Hnear : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (filtersOf : (Fin K ↪ Fin M) → (Fin K → (Fin N → ℂ) × (Fin N → ℂ))) : Fin K ↪ Fin M :=
  (exists_bestAntennaSelection hK hKM Hnear filtersOf).choose

/-- Optimality of `bestAntennaSelection`: its minimum effective gain dominates every candidate
antenna selection `e : Fin K ↪ Fin M`. -/
theorem minEffGain_le_bestAntennaSelection {N M K : ℕ} (hK : 0 < K) (hKM : K ≤ M)
    (Hnear : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (filtersOf : (Fin K ↪ Fin M) → (Fin K → (Fin N → ℂ) × (Fin N → ℂ)))
    (e : Fin K ↪ Fin M) :
    minEffGain hK Hnear filtersOf e ≤
      minEffGain hK Hnear filtersOf (bestAntennaSelection hK hKM Hnear filtersOf) :=
  (exists_bestAntennaSelection hK hKM Hnear filtersOf).choose_spec.2 e (Finset.mem_univ e)

/-- Precoding matrix `V = Y_{e*} G⁻¹ᴴ D` produced by Algorithm 1 Step 9. -/
def algorithm1Precoder {N M K : ℕ} (hK : 0 < K) (hKM : K ≤ M)
    (Hnear : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (filtersOf : (Fin K ↪ Fin M) → (Fin K → (Fin N → ℂ) × (Fin N → ℂ))) :
    Matrix (Fin M) (Fin K) ℂ :=
  let eStar := bestAntennaSelection hK hKM Hnear filtersOf
  let L := antennaSelectionMatrix eStar
  zfPrecoder L (alignedChannelMatrix Hnear L (fun k ↦ (filtersOf eStar k).1))

/-- Unfolding lemma for `algorithm1Precoder`. -/
theorem algorithm1Precoder_def {N M K : ℕ} (hK : 0 < K) (hKM : K ≤ M)
    (Hnear : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (filtersOf : (Fin K ↪ Fin M) → (Fin K → (Fin N → ℂ) × (Fin N → ℂ))) :
    algorithm1Precoder hK hKM Hnear filtersOf =
      zfPrecoder (antennaSelectionMatrix (bestAntennaSelection hK hKM Hnear filtersOf))
        (alignedChannelMatrix Hnear
          (antennaSelectionMatrix (bestAntennaSelection hK hKM Hnear filtersOf))
          (fun k ↦ (filtersOf (bestAntennaSelection hK hKM Hnear filtersOf) k).1)) := by rfl

/-- Algorithm 1 correctness: `bestAntennaSelection` maximizes `minEffGain` over all candidates,
and whenever the selected aligned channel matrix is invertible with aligned filters,
`algorithm1Precoder` achieves unit column norms and exact zero inter-pair interference. -/
theorem algorithm1Precoder_maximizes_minEffGain {N M K : ℕ} (hK : 0 < K) (hKM : K ≤ M)
    (Hnear Hfar : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (filtersOf : (Fin K ↪ Fin M) → (Fin K → (Fin N → ℂ) × (Fin N → ℂ)))
    (hG : IsUnit (alignedChannelMatrix Hnear
      (antennaSelectionMatrix (bestAntennaSelection hK hKM Hnear filtersOf))
      (fun k ↦ (filtersOf (bestAntennaSelection hK hKM Hnear filtersOf) k).1)).det)
    (halign : ∀ k : Fin K,
      (Hnear k * antennaSelectionMatrix (bestAntennaSelection hK hKM Hnear filtersOf))ᴴ *ᵥ
        (filtersOf (bestAntennaSelection hK hKM Hnear filtersOf) k).1 =
      (Hfar k * antennaSelectionMatrix (bestAntennaSelection hK hKM Hnear filtersOf))ᴴ *ᵥ
        (filtersOf (bestAntennaSelection hK hKM Hnear filtersOf) k).2) :
    (∀ e : Fin K ↪ Fin M,
      minEffGain hK Hnear filtersOf e ≤
        minEffGain hK Hnear filtersOf (bestAntennaSelection hK hKM Hnear filtersOf)) ∧
    (∀ k : Fin K, ∑ m : Fin M, ‖algorithm1Precoder hK hKM Hnear filtersOf m k‖ ^ 2 = 1) ∧
    (∀ k i : Fin K, k ≠ i →
      projMean (filtersOf (bestAntennaSelection hK hKM Hnear filtersOf) k).1
        (Hnear k) (algorithm1Precoder hK hKM Hnear filtersOf) i = 0 ∧
      projMean (filtersOf (bestAntennaSelection hK hKM Hnear filtersOf) k).2
        (Hfar k) (algorithm1Precoder hK hKM Hnear filtersOf) i = 0) := by
  refine ⟨minEffGain_le_bestAntennaSelection hK hKM Hnear filtersOf, fun k ↦ ?_, fun k i hki ↦ ?_⟩
  · rw [algorithm1Precoder_def]
    exact zfPrecoder_col_norm_sq hG
      (antennaSelectionMatrix_conjTranspose_mul_self _) k
  · rw [algorithm1Precoder_def]
    exact zfPrecoder_zero_interPair_interference hG rfl halign hki

/-! ### 5. Decoupling of the Rate Optimization Problem (eqs. (77)–(78)) -/

/-- Per-pair conditional goodput `R_k (1 - p_{k|H}) + R_{k̃} (1 - p_{k̃|H})` for user pair `k`
(eq. (78)). -/
def pairGoodput {K : ℕ} (pNear : Fin K → ℝ → ℝ → ℝ) (pFar : Fin K → ℝ → ℝ)
    (k : Fin K) (rNear rFar : ℝ) : ℝ :=
  rNear * (1 - pNear k rNear rFar) + rFar * (1 - pFar k rFar)

/-- Evaluation lemma for `pairGoodput`. -/
@[simp]
theorem pairGoodput_apply {K : ℕ} (pNear : Fin K → ℝ → ℝ → ℝ) (pFar : Fin K → ℝ → ℝ)
    (k : Fin K) (rNear rFar : ℝ) :
    pairGoodput pNear pFar k rNear rFar =
      rNear * (1 - pNear k rNear rFar) + rFar * (1 - pFar k rFar) := by rfl

/-- Feasible rate region for the `k`-th 2-variable subproblem (eq. (78)):
`p_{k|H}(R_k, R_{k̃}) ≤ ε`, `p_{k̃|H}(R_{k̃}) ≤ ε`, and `β_k^2 (2^{R_{k̃}} - 1) < 1`. -/
def pairRateFeasible {K : ℕ} (pNear : Fin K → ℝ → ℝ → ℝ) (pFar : Fin K → ℝ → ℝ)
    (βk : Fin K → ℝ) (ε : ℝ) (k : Fin K) : Set (ℝ × ℝ) :=
  {r | pNear k r.1 r.2 ≤ ε ∧ pFar k r.2 ≤ ε ∧ βk k ^ 2 * ((2 : ℝ) ^ r.2 - 1) < 1}

/-- Membership characterization for `pairRateFeasible`. -/
@[simp]
theorem mem_pairRateFeasible {K : ℕ} (pNear : Fin K → ℝ → ℝ → ℝ) (pFar : Fin K → ℝ → ℝ)
    (βk : Fin K → ℝ) (ε : ℝ) (k : Fin K) (r : ℝ × ℝ) :
    r ∈ pairRateFeasible pNear pFar βk ε k ↔
      pNear k r.1 r.2 ≤ ε ∧ pFar k r.2 ≤ ε ∧ βk k ^ 2 * ((2 : ℝ) ^ r.2 - 1) < 1 := by rfl

/-- Joint feasible rate region for all `K` user pairs (eq. (77)). -/
def jointRateFeasible {K : ℕ} (pNear : Fin K → ℝ → ℝ → ℝ) (pFar : Fin K → ℝ → ℝ)
    (βk : Fin K → ℝ) (ε : ℝ) : Set ((Fin K → ℝ) × (Fin K → ℝ)) :=
  {R | ∀ k : Fin K, pNear k (R.1 k) (R.2 k) ≤ ε ∧ pFar k (R.2 k) ≤ ε ∧
    βk k ^ 2 * ((2 : ℝ) ^ (R.2 k) - 1) < 1}

/-- Membership characterization for `jointRateFeasible`. -/
@[simp]
theorem mem_jointRateFeasible {K : ℕ} (pNear : Fin K → ℝ → ℝ → ℝ) (pFar : Fin K → ℝ → ℝ)
    (βk : Fin K → ℝ) (ε : ℝ) (R : (Fin K → ℝ) × (Fin K → ℝ)) :
    R ∈ jointRateFeasible pNear pFar βk ε ↔
      ∀ k : Fin K, pNear k (R.1 k) (R.2 k) ≤ ε ∧ pFar k (R.2 k) ≤ ε ∧
        βk k ^ 2 * ((2 : ℝ) ^ (R.2 k) - 1) < 1 := by rfl

/-- Product decomposition of the joint feasible rate set into per-pair feasible sets
(eqs. (77)–(78)). -/
theorem jointRateFeasible_iff_forall_pairRateFeasible {K : ℕ}
    (pNear : Fin K → ℝ → ℝ → ℝ) (pFar : Fin K → ℝ → ℝ) (βk : Fin K → ℝ) (ε : ℝ)
    (Rnear Rfar : Fin K → ℝ) :
    (Rnear, Rfar) ∈ jointRateFeasible pNear pFar βk ε ↔
      ∀ k : Fin K, (Rnear k, Rfar k) ∈ pairRateFeasible pNear pFar βk ε k := by
  rfl

/-- Decoupling of the optimal conditional goodput value: the supremum of `condGoodput` over the
joint feasible region (eq. (77)) equals the sum of the `K` independent per-pair suprema
(eq. (78)). -/
theorem iSup_condGoodput_eq_sum_pair_iSup {K : ℕ}
    (pNear : Fin K → ℝ → ℝ → ℝ) (pFar : Fin K → ℝ → ℝ) (βk : Fin K → ℝ) (ε : ℝ)
    (hne : ∀ k : Fin K, (pairRateFeasible pNear pFar βk ε k).Nonempty)
    (hbdd : ∀ k : Fin K, BddAbove ((fun r : ℝ × ℝ ↦ pairGoodput pNear pFar k r.1 r.2) ''
      pairRateFeasible pNear pFar βk ε k)) :
    (⨆ R : jointRateFeasible pNear pFar βk ε,
      condGoodput R.1.1 R.1.2 (fun k ↦ pNear k (R.1.1 k) (R.1.2 k)) (fun k ↦ pFar k (R.1.2 k))) =
    ∑ k : Fin K, ⨆ r : pairRateFeasible pNear pFar βk ε k,
      pairGoodput pNear pFar k r.1.1 r.1.2 := by
  have hneSub : ∀ k : Fin K, Nonempty (pairRateFeasible pNear pFar βk ε k) :=
    fun k ↦ (hne k).to_subtype
  have hbddRange : ∀ k : Fin K,
      BddAbove (Set.range fun r : pairRateFeasible pNear pFar βk ε k ↦
        pairGoodput pNear pFar k r.1.1 r.1.2) := by
    intro k
    obtain ⟨M, hM⟩ := hbdd k
    refine ⟨M, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact hM ⟨r.1, r.2, rfl⟩
  have hjointNe : Nonempty (jointRateFeasible pNear pFar βk ε) :=
    ⟨⟨(fun k ↦ (hne k).choose.1, fun k ↦ (hne k).choose.2),
      fun k ↦ (hne k).choose_spec⟩⟩
  have hjointBdd : BddAbove (Set.range fun R : jointRateFeasible pNear pFar βk ε ↦
      condGoodput R.1.1 R.1.2
        (fun k ↦ pNear k (R.1.1 k) (R.1.2 k)) (fun k ↦ pFar k (R.1.2 k))) := by
    refine ⟨∑ k : Fin K, ⨆ r : pairRateFeasible pNear pFar βk ε k,
      pairGoodput pNear pFar k r.1.1 r.1.2, ?_⟩
    rintro _ ⟨R, rfl⟩
    dsimp only
    rw [condGoodput_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact le_ciSup (hbddRange k) ⟨(R.1.1 k, R.1.2 k), R.2 k⟩
  apply le_antisymm
  · refine ciSup_le fun R ↦ ?_
    rw [condGoodput_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact le_ciSup (hbddRange k) ⟨(R.1.1 k, R.1.2 k), R.2 k⟩
  · cases K with
    | zero =>
      simp [condGoodput_def]
    | succ K' =>
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hKpos : (0 : ℝ) < (K' + 1 : ℕ) := by positivity
      set η : ℝ := δ / (K' + 1 : ℕ)
      have hη : 0 < η := div_pos hδ hKpos
      have hex : ∀ k : Fin (K' + 1), ∃ r : pairRateFeasible pNear pFar βk ε k,
          (⨆ r' : pairRateFeasible pNear pFar βk ε k,
            pairGoodput pNear pFar k r'.1.1 r'.1.2) - η <
            pairGoodput pNear pFar k r.1.1 r.1.2 := by
        intro k
        have : Nonempty (pairRateFeasible pNear pFar βk ε k) := hneSub k
        exact exists_lt_of_lt_ciSup (sub_lt_self _ hη)
      let rCho : ∀ k : Fin (K' + 1), pairRateFeasible pNear pFar βk ε k :=
        fun k ↦ (hex k).choose
      let RCho : jointRateFeasible pNear pFar βk ε :=
        ⟨(fun k ↦ (rCho k).1.1, fun k ↦ (rCho k).1.2), fun k ↦ (rCho k).2⟩
      have hsum : ∑ k : Fin (K' + 1),
          (⨆ r' : pairRateFeasible pNear pFar βk ε k,
            pairGoodput pNear pFar k r'.1.1 r'.1.2) ≤
          (∑ k : Fin (K' + 1), pairGoodput pNear pFar k (rCho k).1.1 (rCho k).1.2) + δ := by
        have hstep : ∑ k : Fin (K' + 1),
            (⨆ r' : pairRateFeasible pNear pFar βk ε k,
              pairGoodput pNear pFar k r'.1.1 r'.1.2) ≤
            ∑ k : Fin (K' + 1), (pairGoodput pNear pFar k (rCho k).1.1 (rCho k).1.2 + η) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          linarith [(hex k).choose_spec]
        calc ∑ k : Fin (K' + 1),
              (⨆ r' : pairRateFeasible pNear pFar βk ε k,
                pairGoodput pNear pFar k r'.1.1 r'.1.2)
            ≤ ∑ k : Fin (K' + 1), (pairGoodput pNear pFar k (rCho k).1.1 (rCho k).1.2 + η) := hstep
          _ = (∑ k : Fin (K' + 1), pairGoodput pNear pFar k (rCho k).1.1 (rCho k).1.2) +
              (K' + 1 : ℕ) * η := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
          _ = (∑ k : Fin (K' + 1), pairGoodput pNear pFar k (rCho k).1.1 (rCho k).1.2) + δ := by
                simp only [η]
                rw [mul_div_cancel₀ _ (ne_of_gt hKpos)]
      have hle : (∑ k : Fin (K' + 1), pairGoodput pNear pFar k (rCho k).1.1 (rCho k).1.2) ≤
          ⨆ R : jointRateFeasible pNear pFar βk ε,
            condGoodput R.1.1 R.1.2
              (fun k ↦ pNear k (R.1.1 k) (R.1.2 k)) (fun k ↦ pFar k (R.1.2 k)) := by
        have hcg : condGoodput RCho.1.1 RCho.1.2
            (fun k ↦ pNear k (RCho.1.1 k) (RCho.1.2 k)) (fun k ↦ pFar k (RCho.1.2 k)) =
            ∑ k : Fin (K' + 1), pairGoodput pNear pFar k (rCho k).1.1 (rCho k).1.2 := by
          rw [condGoodput_def]
          rfl
        rw [← hcg]
        exact le_ciSup hjointBdd RCho
      linarith

/-- Decoupling of global maximizers: a feasible rate profile `(Rnear, Rfar)` maximizes the joint
conditional goodput (eq. (77)) if and only if for every user pair `k`, `(Rnear k, Rfar k)`
maximizes the `k`-th 2-variable subproblem (eq. (78)). -/
theorem isMaxOn_condGoodput_iff_forall_pair {K : ℕ}
    (pNear : Fin K → ℝ → ℝ → ℝ) (pFar : Fin K → ℝ → ℝ) (βk : Fin K → ℝ) (ε : ℝ)
    {Rnear Rfar : Fin K → ℝ}
    (hmem : (Rnear, Rfar) ∈ jointRateFeasible pNear pFar βk ε) :
    IsMaxOn (fun R : (Fin K → ℝ) × (Fin K → ℝ) ↦
        condGoodput R.1 R.2 (fun k ↦ pNear k (R.1 k) (R.2 k)) (fun k ↦ pFar k (R.2 k)))
      (jointRateFeasible pNear pFar βk ε) (Rnear, Rfar) ↔
    ∀ k : Fin K, IsMaxOn (fun r : ℝ × ℝ ↦ pairGoodput pNear pFar k r.1 r.2)
      (pairRateFeasible pNear pFar βk ε k) (Rnear k, Rfar k) := by
  classical
  constructor
  · intro hmax k r hr
    let R' : (Fin K → ℝ) × (Fin K → ℝ) :=
      (fun j ↦ if j = k then r.1 else Rnear j, fun j ↦ if j = k then r.2 else Rfar j)
    have hR' : R' ∈ jointRateFeasible pNear pFar βk ε := by
      intro j
      by_cases hjk : j = k
      · subst hjk
        simpa [R'] using hr
      · simpa [R', hjk] using hmem j
    have hle : condGoodput R'.1 R'.2
        (fun j ↦ pNear j (R'.1 j) (R'.2 j)) (fun j ↦ pFar j (R'.2 j)) ≤
        condGoodput Rnear Rfar
          (fun j ↦ pNear j (Rnear j) (Rfar j)) (fun j ↦ pFar j (Rfar j)) := hmax hR'
    rw [condGoodput_def, condGoodput_def] at hle
    have hsumR' : ∑ j : Fin K, (R'.1 j * (1 - pNear j (R'.1 j) (R'.2 j)) +
        R'.2 j * (1 - pFar j (R'.2 j))) =
        pairGoodput pNear pFar k r.1 r.2 +
          ∑ j ∈ Finset.univ.erase k, pairGoodput pNear pFar j (Rnear j) (Rfar j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      congr 1
      · simp [R', pairGoodput_apply]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := Finset.ne_of_mem_erase hj
        simp [R', hjk, pairGoodput_apply]
    have hsumR : ∑ j : Fin K, (Rnear j * (1 - pNear j (Rnear j) (Rfar j)) +
        Rfar j * (1 - pFar j (Rfar j))) =
        pairGoodput pNear pFar k (Rnear k) (Rfar k) +
          ∑ j ∈ Finset.univ.erase k, pairGoodput pNear pFar j (Rnear j) (Rfar j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      rfl
    rw [hsumR', hsumR] at hle
    change pairGoodput pNear pFar k r.1 r.2 ≤ pairGoodput pNear pFar k (Rnear k) (Rfar k)
    linarith
  · intro hmax R hR
    change condGoodput R.1 R.2 (fun k ↦ pNear k (R.1 k) (R.2 k)) (fun k ↦ pFar k (R.2 k)) ≤
      condGoodput Rnear Rfar (fun k ↦ pNear k (Rnear k) (Rfar k)) (fun k ↦ pFar k (Rfar k))
    rw [condGoodput_def, condGoodput_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk : (R.1 k, R.2 k) ∈ pairRateFeasible pNear pFar βk ε k :=
      (jointRateFeasible_iff_forall_pairRateFeasible pNear pFar βk ε R.1 R.2).mp hR k
    exact hmax k hk

/-! ### 6. Joint Non-Vacuity Witness (Table 1 Parameters) -/

/-- Auxiliary `2 × 2` exponential correlation matrix `(9/10)^|i-j|` (Table 1, `N = 2, κ = 0.9`). -/
private def table1Rr : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), (9 / 10 : ℂ); (9 / 10 : ℂ), (1 : ℂ)]

/-- Auxiliary `3 × 3` exponential correlation matrix `(9/10)^|i-j|` (Table 1, `M = 3, κ = 0.9`). -/
private def table1Rt : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(1 : ℂ), (9 / 10 : ℂ), (81 / 100 : ℂ);
     (9 / 10 : ℂ), (1 : ℂ), (9 / 10 : ℂ);
     (81 / 100 : ℂ), (9 / 10 : ℂ), (1 : ℂ)]

/-- `table1Rr` is Hermitian positive definite via the AR(1) Cholesky quadratic form. -/
private theorem table1Rr_posDef : table1Rr.PosDef := by
  have hHerm : table1Rr.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [table1Rr, Matrix.conjTranspose_apply]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ table1Rr *ᵥ x =
      ((‖x 0 + (9 / 10 : ℂ) * x 1‖ ^ 2 + (19 / 100 : ℝ) * ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
    have hn : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = star z * z := fun z ↦ by
      rw [← Complex.ofReal_pow, mul_comm, Complex.star_def, Complex.mul_conj,
        ← Complex.normSq_eq_norm_sq]
    push_cast
    simp [hn, dotProduct, Matrix.mulVec, Fin.sum_univ_two, table1Rr]
    ring
  rw [hquad]
  have hreal : 0 < ‖x 0 + (9 / 10 : ℂ) * x 1‖ ^ 2 + (19 / 100 : ℝ) * ‖x 1‖ ^ 2 := by
    have hne : x 0 + (9 / 10 : ℂ) * x 1 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · simpa [h.2] using h.1
      · exact h.2
    rcases hne with h0 | h1
    · have hpos : 0 < ‖x 0 + (9 / 10 : ℂ) * x 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
      positivity
    · have hpos : 0 < ‖x 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
      positivity
  rw [Complex.lt_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hreal, rfl⟩

/-- `table1Rt` is Hermitian positive definite via the AR(1) Cholesky quadratic form. -/
private theorem table1Rt_posDef : table1Rt.PosDef := by
  have hHerm : table1Rt.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [table1Rt, Matrix.conjTranspose_apply]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ table1Rt *ᵥ x =
      ((‖x 0 + (9 / 10 : ℂ) * x 1 + (81 / 100 : ℂ) * x 2‖ ^ 2 +
        (19 / 100 : ℝ) * ‖x 1 + (9 / 10 : ℂ) * x 2‖ ^ 2 +
        (19 / 100 : ℝ) * ‖x 2‖ ^ 2 : ℝ) : ℂ) := by
    have hn : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = star z * z := fun z ↦ by
      rw [← Complex.ofReal_pow, mul_comm, Complex.star_def, Complex.mul_conj,
        ← Complex.normSq_eq_norm_sq]
    push_cast
    simp [hn, dotProduct, Matrix.mulVec, Fin.sum_univ_three, table1Rt]
    ring
  rw [hquad]
  have hreal : 0 < ‖x 0 + (9 / 10 : ℂ) * x 1 + (81 / 100 : ℂ) * x 2‖ ^ 2 +
      (19 / 100 : ℝ) * ‖x 1 + (9 / 10 : ℂ) * x 2‖ ^ 2 +
      (19 / 100 : ℝ) * ‖x 2‖ ^ 2 := by
    have hne : x 0 + (9 / 10 : ℂ) * x 1 + (81 / 100 : ℂ) * x 2 ≠ 0 ∨
        x 1 + (9 / 10 : ℂ) * x 2 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h
      push Not at h
      rcases h with ⟨h0, h1, h2⟩
      apply hx
      ext i
      fin_cases i
      · have hx1 : x 1 = 0 := by simpa [h2] using h1
        simpa [hx1, h2] using h0
      · simpa [h2] using h1
      · exact h2
    rcases hne with h0 | h1 | h2
    · have hpos : 0 < ‖x 0 + (9 / 10 : ℂ) * x 1 + (81 / 100 : ℂ) * x 2‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr h0)
      positivity
    · have hpos : 0 < ‖x 1 + (9 / 10 : ℂ) * x 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
      positivity
    · have hpos : 0 < ‖x 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h2)
      positivity
  rw [Complex.lt_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hreal, rfl⟩

private theorem table1Rr_eq_toeplitz (i j : Fin 2) :
    table1Rr i j = (((9 / 10 : ℝ) ^ Int.natAbs ((i : ℤ) - j) : ℝ) : ℂ) := by
  fin_cases i <;> fin_cases j <;> simp [table1Rr]

private theorem table1Rt_eq_toeplitz (i j : Fin 3) :
    table1Rt i j = (((9 / 10 : ℝ) ^ Int.natAbs ((i : ℤ) - j) : ℝ) : ℂ) := by
  fin_cases i <;> fin_cases j <;> simp [table1Rt] <;> norm_num

/-- Joint non-vacuity witness instantiating the exact Table 1 simulation parameters
(`M = 3, N = 2, K = 2, α = 7/2, c = 5/4, λ_b = 10⁻⁵, P = 20 dBm = 10⁻¹ W,
ρ_I = 15 dBm = 10^(-3/2) W, σ² = -99 dBm = 10^(-129/10) W, d_k = 20, d_{k̃} = 50,
R_k = 1, R_{k̃} = 1/2, β_k² = 3/10, β_{k̃}² = 7/10`, Toeplitz exponential correlation
matrices `(9/10)^|i-j|` with `κ = 9/10`, `K_{zk} = 20 dB = 100` via `σ_h² = 1/100`,
channel matrices with `‖Ĥ‖_F² = MN = 6`, explicit antenna selection, aligned receiver
filters, and zero-forcing precoder satisfying every standing hypothesis jointly). -/
theorem exists_mimoNoma_table1_witness :
    ∃ (α c lamB P ρI σSq σhSq dNear dFar Rnear Rfar βk βtk : ℝ)
      (R_r : Matrix (Fin 2) (Fin 2) ℂ) (R_t : Matrix (Fin 3) (Fin 3) ℂ)
      (Hnear Hfar : Fin 2 → Matrix (Fin 2) (Fin 3) ℂ)
      (e : Fin 2 ↪ Fin 3)
      (uNear uFar : Fin 2 → Fin 2 → ℂ),
      (2 : ℕ) ≤ min 3 2 ∧
      α = 7 / 2 ∧ 2 < α ∧
      c = voronoiRayleighConst ∧ 0 < c ∧
      lamB = (10 : ℝ) ^ (-5 : ℤ) ∧ 0 < lamB ∧
      P = (10 : ℝ) ^ (-1 : ℤ) ∧ P = 1 / 10 ∧ 0 < P ∧
      ρI = (10 : ℝ) ^ (-3 / 2 : ℝ) ∧ 0 < ρI ∧
      σSq = (10 : ℝ) ^ (-129 / 10 : ℝ) ∧ 0 < σSq ∧
      σhSq = 1 / 100 ∧ 0 < σhSq ∧
      dNear = 20 ∧ 0 < dNear ∧ dFar = 50 ∧ dFar = (5 / 2 : ℝ) * dNear ∧ 0 < dFar ∧
      Rnear = 1 ∧ Rfar = 1 / 2 ∧ Rnear = 2 * Rfar ∧ 0 < Rfar ∧
      βk = Real.sqrt (3 / 10) ∧ βtk = Real.sqrt (7 / 10) ∧
      0 < βk ∧ 0 < βtk ∧ βk ^ 2 = 3 / 10 ∧ βk ^ 2 + βtk ^ 2 = 1 ∧
      βk ^ 2 * ((2 : ℝ) ^ Rfar - 1) < 1 ∧
      (∀ i j : Fin 2, R_r i j = (((9 / 10 : ℝ) ^ Int.natAbs ((i : ℤ) - j) : ℝ) : ℂ)) ∧
      (∀ i j : Fin 3, R_t i j = (((9 / 10 : ℝ) ^ Int.natAbs ((i : ℤ) - j) : ℝ) : ℂ)) ∧
      R_r.PosDef ∧ R_t.PosDef ∧
      (∀ k : Fin 2, frobeniusNormSq (Hnear k) = 6 ∧ frobeniusNormSq (Hfar k) = 6) ∧
      (∀ k : Fin 2, channelKFactor (Hnear k) σhSq R_t R_r = 100 ∧
        channelKFactor (Hfar k) σhSq R_t R_r = 100) ∧
      (antennaSelectionMatrix e)ᴴ * antennaSelectionMatrix e = 1 ∧
      (∀ k : Fin 2, (Hnear k * antennaSelectionMatrix e)ᴴ *ᵥ uNear k =
        (Hfar k * antennaSelectionMatrix e)ᴴ *ᵥ uFar k) ∧
      IsUnit (alignedChannelMatrix Hnear (antennaSelectionMatrix e) uNear).det ∧
      (∀ k : Fin 2, ∑ m : Fin 3,
        ‖zfPrecoder (antennaSelectionMatrix e)
          (alignedChannelMatrix Hnear (antennaSelectionMatrix e) uNear) m k‖ ^ 2 = 1) ∧
      (∀ k i : Fin 2, k ≠ i →
        projMean (uNear k) (Hnear k)
          (zfPrecoder (antennaSelectionMatrix e)
            (alignedChannelMatrix Hnear (antennaSelectionMatrix e) uNear)) i = 0 ∧
        projMean (uFar k) (Hfar k)
          (zfPrecoder (antennaSelectionMatrix e)
            (alignedChannelMatrix Hnear (antennaSelectionMatrix e) uNear)) i = 0) := by
  let Hnear : Fin 2 → Matrix (Fin 2) (Fin 3) ℂ :=
    ![!![(1 : ℂ), 0, 2; 0, 1, 0], !![(0 : ℂ), 1, 2; 1, 0, 0]]
  let Hfar : Fin 2 → Matrix (Fin 2) (Fin 3) ℂ :=
    ![!![(1 : ℂ), 0, 1; 0, 2, 0], !![(0 : ℂ), 1, 1; 2, 0, 0]]
  let e : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by omega)
  let uNear : Fin 2 → Fin 2 → ℂ := fun _ ↦ ![(1 : ℂ), 0]
  let uFar : Fin 2 → Fin 2 → ℂ := fun _ ↦ ![(1 : ℂ), 0]
  have he0 : e 0 = 0 := rfl
  have he1 : e 1 = 1 := rfl
  have halign : ∀ k : Fin 2, (Hnear k * antennaSelectionMatrix e)ᴴ *ᵥ uNear k =
      (Hfar k * antennaSelectionMatrix e)ᴴ *ᵥ uFar k := by
    intro k
    fin_cases k <;> ext j <;> fin_cases j <;>
      simp [Hnear, Hfar, uNear, uFar, he0, he1, Matrix.mulVec, Matrix.vecMul, dotProduct,
        Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hGeq : alignedChannelMatrix Hnear (antennaSelectionMatrix e) uNear = 1 := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [Hnear, uNear, alignedChannelMatrix_apply, he0, he1, Matrix.mulVec, Matrix.vecMul,
        dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hGdet : IsUnit (alignedChannelMatrix Hnear (antennaSelectionMatrix e) uNear).det := by
    rw [hGeq, Matrix.det_one]
    exact isUnit_one
  have hFrob : ∀ k : Fin 2, frobeniusNormSq (Hnear k) = 6 ∧ frobeniusNormSq (Hfar k) = 6 := by
    intro k
    fin_cases k <;>
      simp [Hnear, Hfar, frobeniusNormSq_def, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
  have hTrR : (table1Rr.trace).re = 2 := by
    simp [table1Rr, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hTrT : (table1Rt.trace).re = 3 := by
    simp [table1Rt, Matrix.trace, Fin.sum_univ_three]
    norm_num
  have hKFac : ∀ k : Fin 2, channelKFactor (Hnear k) (1 / 100) table1Rt table1Rr = 100 ∧
      channelKFactor (Hfar k) (1 / 100) table1Rt table1Rr = 100 := by
    intro k
    have hk := hFrob k
    refine ⟨?_, ?_⟩
    · rw [channelKFactor_def, hk.1, hTrT, hTrR]
      norm_num
    · rw [channelKFactor_def, hk.2, hTrT, hTrR]
      norm_num
  have hNoma : (Real.sqrt (3 / 10)) ^ 2 * ((2 : ℝ) ^ (1 / 2 : ℝ) - 1) < 1 := by
    have hpow : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at hpow
    rw [Real.sq_sqrt (by norm_num)]
    linarith
  refine ⟨7 / 2, 5 / 4, (10 : ℝ) ^ (-5 : ℤ), (10 : ℝ) ^ (-1 : ℤ),
    (10 : ℝ) ^ (-3 / 2 : ℝ), (10 : ℝ) ^ (-129 / 10 : ℝ), 1 / 100, 20, 50, 1, 1 / 2,
    Real.sqrt (3 / 10), Real.sqrt (7 / 10), table1Rr, table1Rt, Hnear, Hfar, e, uNear, uFar,
    by decide, rfl, by norm_num, voronoiRayleighConst_def.symm, by norm_num, rfl, by positivity,
    rfl, by norm_num, by positivity, rfl, by positivity, rfl, by positivity, rfl, by norm_num,
    rfl, by norm_num, rfl, by norm_num, by norm_num, rfl, rfl, by norm_num, by norm_num,
    rfl, rfl, Real.sqrt_pos.mpr (by norm_num), Real.sqrt_pos.mpr (by norm_num),
    Real.sq_sqrt (by norm_num),
    (by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num),
    hNoma, table1Rr_eq_toeplitz, table1Rt_eq_toeplitz, table1Rr_posDef, table1Rt_posDef,
    hFrob, hKFac, antennaSelectionMatrix_conjTranspose_mul_self e,
    halign, hGdet, ?_, ?_⟩
  · intro k
    exact zfPrecoder_col_norm_sq hGdet (antennaSelectionMatrix_conjTranspose_mul_self e) k
  · intro k i hki
    exact zfPrecoder_zero_interPair_interference hGdet rfl halign hki

end Papers.arxiv_2209_11390
