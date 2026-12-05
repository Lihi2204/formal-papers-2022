module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua W. Moore, Trevor C. Dale, Thomas E.
   Woolley, "Modelling polarity-driven laminar patterns in bilayer tissues with mixed signalling
   mechanisms", arXiv:2209.06753v1, https://arxiv.org/abs/2209.06753. Original paper copyright (c)
   2022 Joshua W. Moore, Trevor C. Dale, Thomas E. Woolley, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2209_06753.QuotientLaminar

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Bipartite Spectral Symmetry, Rayleigh Bounds, and Regular Bilayer Spectral Gaps

Formalizes bipartite spectral symmetry about the origin, row-stochastic eigenvalue bounds,
non-minimality of the laminar quotient eigenvalue on bipartite bilayers, the non-bipartite
staggered contact bilayer achieving the laminar spectral minimum, block-Hadamard biadjacency
factorization `(fromBlocks 0 X X 0).charpoly = X.charpoly * (-X).charpoly`, and origin spectral
gaps `(lam₂, -lam₂)` for 2D and 3D regular bipartite contact bilayers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2209.06753».exists_signDiag_conj_eq_neg_of_isBipartite`,
  `charpoly_neg_eq_of_isBipartite`, `isRoot_charpoly_neg_iff_of_isBipartite`,
  `mem_spectrum_neg_iff_of_isBipartite`, `one_mem_spectrum_of_mem_rowStochastic`,
  `abs_le_one_of_mem_spectrum_of_mem_rowStochastic`,
  `isGreatest_spectrum_one_of_mem_rowStochastic`,
  `neg_one_mem_spectrum_of_isBipartite_rowStochastic`,
  `isLeast_spectrum_neg_one_of_isBipartite_rowStochastic`,
  `bipartite_laminarEigenvalue_not_isLeast_and_ne_sInf`,
  `bipartite_polarity_laminarEigenvalue_ne_sInf`, `matrixSupportGraph`.
* `Papers.«arxiv-2209.06753».staggeredTwoBlock`, `staggeredContactBilayer`,
  `isConnectivityMatrix_staggeredContactBilayer`, `not_isBipartite_staggeredContactBilayer`,
  `isLeast_spectrum_staggeredContactBilayer`.
* `Papers.«arxiv-2209.06753».charpoly_fromBlocks_offDiag_symm`,
  `spectrum_fromBlocks_offDiag_symm`, `biadj2D`, `biadjEquiv2D`,
  `reindex_biadjEquiv2D_exampleContactBilayer`, `isLeast_spectrum_biadj2D`, `torusBlock`,
  `exampleContactBilayer3D`, `biadj3D`, `biadjEquiv3D`,
  `reindex_biadjEquiv3D_exampleContactBilayer3D`, `isLeast_spectrum_biadj3D`,
  `spectral_gap_of_biadj_least`, `spectral_gap_exampleContactBilayer`,
  `spectral_gap_exampleContactBilayer3D`.

## Source correspondence

* `arXiv:2209.06753v1`, Sec. 3.3 (lines 886–937): Lemma 3.5 (`\label{lemma:bipartite_neq_min}`)
  and staggered contact bilayer spectral minimum.
* `arXiv:2209.06753v1`, Appendix C (`\label{Appendix:spec_gap}`, lines 1292–1427): Lemma C.1
  (`\label{lemma: biadj_lower_bound}`, `\label{eqn:biadj_form}`, `\label{eqn:X2d}`) and
  Theorem C.1 (lines 1421–1426).
-/

public section

namespace Papers.arxiv_2209_06753

open Matrix Polynomial Set
open scoped Kronecker Matrix

/-! ### 1. Bipartite spectral symmetry, row-stochastic extrema, and bipartite non-minimality -/

/-- Eigenvector characterization of real characteristic roots of a square matrix. -/
theorem isRoot_charpoly_iff_exists_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (μ : ℝ) : W.charpoly.IsRoot μ ↔ ∃ v : V → ℝ, v ≠ 0 ∧ W *ᵥ v = μ • v := by
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff,
    ← Matrix.mulVec_injective_iff_isUnit]
  let L : (V → ℝ) →ₗ[ℝ] (V → ℝ) := (algebraMap ℝ (Matrix V V ℝ) μ - W).mulVecLin
  change ¬ Function.Injective L ↔ _; rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; push Not
  refine exists_congr fun v ↦ ⟨fun ⟨hL, hv⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hWv⟩ ↦ ⟨?_, hv⟩⟩
  · exact (sub_eq_zero.mp (by
      simpa [L, Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec]
        using hL)).symm
  · change (algebraMap ℝ (Matrix V V ℝ) μ - W) *ᵥ v = 0
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hWv, sub_self]

/-- Characteristic roots of `-W` are the negations of the characteristic roots of `W`. -/
theorem isRoot_charpoly_neg_iff {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (μ : ℝ) : (-W).charpoly.IsRoot μ ↔ W.charpoly.IsRoot (-μ) := by
  simp only [Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have hmat : Matrix.scalar V μ - (-W) = -(Matrix.scalar V (-μ) - W) := by
    ext u v; by_cases huv : u = v <;> simp [huv, sub_eq_add_neg, add_comm]
  rw [hmat, Matrix.det_neg, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (pow_ne_zero _ (by norm_num)), fun h ↦ Or.inr h⟩

/-- Rayleigh quotient lower-bound criterion for `IsLeast (spectrum ℝ W) μ₀`. -/
theorem isLeast_spectrum_of_rayleigh {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {μ₀ : ℝ} (hmem : μ₀ ∈ spectrum ℝ W)
    (hquad : ∀ x : V → ℝ, μ₀ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (W *ᵥ x)) : IsLeast (spectrum ℝ W) μ₀ := by
  refine ⟨hmem, fun μ hμ ↦ ?_⟩
  obtain ⟨x, hx0, hWx⟩ := (isRoot_charpoly_iff_exists_mulVec W μ).mp
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ)
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := not_forall.mp fun hall ↦ hx0 (funext hall)
  have hxx_pos : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hle := hquad x; rw [hWx, dotProduct_smul, smul_eq_mul] at hle
  exact le_of_mul_le_mul_right hle hxx_pos

/-- Undirected support simple graph of a real square matrix `W`. -/
def matrixSupportGraph {V : Type*} (W : Matrix V V ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (W u v ≠ 0 ∨ W v u ≠ 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem matrixSupportGraph_def {V : Type*} (W : Matrix V V ℝ) :
    (matrixSupportGraph W).Adj = fun u v ↦ u ≠ v ∧ (W u v ≠ 0 ∨ W v u ≠ 0) := by rfl

@[simp] theorem matrixSupportGraph_adj {V : Type*} (W : Matrix V V ℝ) (u v : V) :
    (matrixSupportGraph W).Adj u v ↔ u ≠ v ∧ (W u v ≠ 0 ∨ W v u ≠ 0) := by rfl

/-- Every matrix supported on a bipartite graph is conjugated to `-W` by a `±1` diagonal. -/
theorem exists_signDiag_conj_eq_neg_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {W : Matrix V V ℝ}
    (hsupp : ∀ u v, ¬ G.Adj u v → W u v = 0) :
    ∃ s : V → ℝ, (∀ u, s u = 1 ∨ s u = -1) ∧
      Matrix.diagonal s * Matrix.diagonal s = 1 ∧
      Matrix.diagonal s * W * Matrix.diagonal s = -W := by
  obtain ⟨A, B, hAB⟩ := hG.exists_isBipartiteWith
  classical
  let s : V → ℝ := fun u ↦ if u ∈ A then 1 else -1
  have hs_or : ∀ u, s u = 1 ∨ s u = -1 := fun u ↦ by dsimp [s]; split_ifs <;> simp
  have hs_sq : Matrix.diagonal s * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one using 2; ext u
    rcases hs_or u with h | h <;> simp [h]
  refine ⟨s, hs_or, hs_sq, ?_⟩
  ext u v; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
  by_cases hadj : G.Adj u v
  · rcases hAB.mem_of_adj hadj with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · simp [s, huA, Set.disjoint_right.mp hAB.disjoint hvB]
    · simp [s, Set.disjoint_right.mp hAB.disjoint huB, hvA]
  · simp [hsupp u v hadj]

/-- A matrix supported on a bipartite graph shares the characteristic polynomial of `-W`. -/
theorem charpoly_neg_eq_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsBipartite) {W : Matrix V V ℝ} (hsupp : ∀ u v, ¬ G.Adj u v → W u v = 0) :
    (-W).charpoly = W.charpoly := by
  obtain ⟨s, _, hs_sq, hconj⟩ := exists_signDiag_conj_eq_neg_of_isBipartite hG hsupp
  rw [← hconj, Matrix.charpoly_mul_comm (Matrix.diagonal s * W) (Matrix.diagonal s),
    ← Matrix.mul_assoc, hs_sq, Matrix.one_mul]

/-- Characteristic-root symmetry about the origin for matrices on bipartite graphs. -/
theorem isRoot_charpoly_neg_iff_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {W : Matrix V V ℝ}
    (hsupp : ∀ u v, ¬ G.Adj u v → W u v = 0) (μ : ℝ) :
    W.charpoly.IsRoot (-μ) ↔ W.charpoly.IsRoot μ := by
  rw [← isRoot_charpoly_neg_iff W μ, charpoly_neg_eq_of_isBipartite hG hsupp]

/-- Spectral symmetry `-μ ∈ spectrum ℝ W ↔ μ ∈ spectrum ℝ W` on bipartite graphs. -/
theorem mem_spectrum_neg_iff_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {W : Matrix V V ℝ}
    (hsupp : ∀ u v, ¬ G.Adj u v → W u v = 0) (μ : ℝ) :
    -μ ∈ spectrum ℝ W ↔ μ ∈ spectrum ℝ W := by
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly,
    isRoot_charpoly_neg_iff_of_isBipartite hG hsupp]

/-- Every row-stochastic matrix on a nonempty finite vertex set has eigenvalue `1`. -/
theorem one_mem_spectrum_of_mem_rowStochastic {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {W : Matrix V V ℝ} (hW : W ∈ Matrix.rowStochastic ℝ V) : (1 : ℝ) ∈ spectrum ℝ W := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, isRoot_charpoly_iff_exists_mulVec]
  exact ⟨1, fun h0 ↦ one_ne_zero (congr_fun h0 v₀),
    by rw [(Matrix.mem_rowStochastic.mp hW).2, one_smul]⟩

/-- Every real eigenvalue `μ` of a row-stochastic matrix satisfies `|μ| ≤ 1`. -/
theorem abs_le_one_of_mem_spectrum_of_mem_rowStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : W ∈ Matrix.rowStochastic ℝ V) {μ : ℝ} (hμ : μ ∈ spectrum ℝ W) :
    |μ| ≤ 1 := by
  obtain ⟨hnn, hrow⟩ := Matrix.mem_rowStochastic.mp hW
  obtain ⟨v, hv0, hWv⟩ := (isRoot_charpoly_iff_exists_mulVec W μ).mp
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ)
  obtain ⟨j₀, hj₀⟩ : ∃ j : V, v j ≠ 0 := not_forall.mp fun hall ↦ hv0 (funext hall)
  obtain ⟨i, _, hi_max⟩ :=
    Finset.exists_max_image Finset.univ (fun u ↦ |v u|) ⟨j₀, Finset.mem_univ _⟩
  have hvi_pos : 0 < |v i| := (abs_pos.mpr hj₀).trans_le (hi_max j₀ (Finset.mem_univ j₀))
  have hsum_row : ∑ k : V, W i k = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun hrow i
  have hineq : |μ| * |v i| ≤ |v i| := by
    calc |μ| * |v i| = |(W *ᵥ v) i| := by rw [← abs_mul, hWv, Pi.smul_apply, smul_eq_mul]
      _ = |∑ k : V, W i k * v k| := by rw [Matrix.mulVec, dotProduct]
      _ ≤ ∑ k : V, |W i k * v k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : V, W i k * |v k| :=
          Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hnn i k)]
      _ ≤ ∑ k : V, W i k * |v i| :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hi_max k hk) (hnn i k)
      _ = |v i| := by rw [← Finset.sum_mul, hsum_row, one_mul]
  exact le_of_mul_le_mul_right (by simpa using hineq) hvi_pos

/-- For any row-stochastic matrix on a nonempty finite set, `1` is the greatest eigenvalue. -/
theorem isGreatest_spectrum_one_of_mem_rowStochastic {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {W : Matrix V V ℝ} (hW : W ∈ Matrix.rowStochastic ℝ V) :
    IsGreatest (spectrum ℝ W) 1 :=
  ⟨one_mem_spectrum_of_mem_rowStochastic hW,
    fun μ hμ ↦ (le_abs_self μ).trans (abs_le_one_of_mem_spectrum_of_mem_rowStochastic hW hμ)⟩

/-- Any row-stochastic matrix on a nonempty bipartite graph has `-1` in its spectrum. -/
theorem neg_one_mem_spectrum_of_isBipartite_rowStochastic {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} (hG : G.IsBipartite) {W : Matrix V V ℝ}
    (hW : W ∈ Matrix.rowStochastic ℝ V) (hsupp : ∀ u v, ¬ G.Adj u v → W u v = 0) :
    (-1 : ℝ) ∈ spectrum ℝ W :=
  (mem_spectrum_neg_iff_of_isBipartite hG hsupp 1).mpr (one_mem_spectrum_of_mem_rowStochastic hW)

/-- Any row-stochastic matrix on a nonempty bipartite graph has least real eigenvalue `-1`. -/
theorem isLeast_spectrum_neg_one_of_isBipartite_rowStochastic {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} (hG : G.IsBipartite) {W : Matrix V V ℝ}
    (hW : W ∈ Matrix.rowStochastic ℝ V) (hsupp : ∀ u v, ¬ G.Adj u v → W u v = 0) :
    IsLeast (spectrum ℝ W) (-1) :=
  ⟨neg_one_mem_spectrum_of_isBipartite_rowStochastic hG hW hsupp, fun _ hμ ↦
    neg_le_of_abs_le (abs_le_one_of_mem_spectrum_of_mem_rowStochastic hW hμ)⟩

/-- If `IsLeast s a`, then `sInf s = a`. -/
theorem csInf_eq_of_isLeast {s : Set ℝ} {a : ℝ} (h : IsLeast s a) : sInf s = a :=
  le_antisymm (csInf_le ⟨a, h.2⟩ h.1) (le_csInf ⟨a, h.1⟩ h.2)

/-- On any nonempty bipartite bilayer graph, `laminarEigenvalue a b` (`a, b ∈ (0, 1)`) strictly
exceeds `-1` and cannot be the minimum of `spectrum ℝ W`. -/
theorem bipartite_laminarEigenvalue_not_isLeast_and_ne_sInf {L₁ L₂ : Type*} [Fintype L₁]
    [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] [Nonempty (L₁ ⊕ L₂)]
    {G : SimpleGraph (L₁ ⊕ L₂)} (hG : G.IsBipartite) {W : Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hW : W ∈ Matrix.rowStochastic ℝ (L₁ ⊕ L₂)) (hsupp : ∀ u v, ¬ G.Adj u v → W u v = 0)
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    -1 < laminarEigenvalue a b ∧ ¬ IsLeast (spectrum ℝ W) (laminarEigenvalue a b) ∧
      laminarEigenvalue a b ≠ sInf (spectrum ℝ W) := by
  have hleast := isLeast_spectrum_neg_one_of_isBipartite_rowStochastic hG hW hsupp
  have hlt : -1 < laminarEigenvalue a b := (laminarEigenvalue_mem_Ioo ha hb).1
  exact ⟨hlt, fun hL ↦ not_le_of_gt hlt (hL.2 hleast.1), csInf_eq_of_isLeast hleast ▸ hlt.ne'⟩

/-- Specialization of `bipartite_laminarEigenvalue_not_isLeast_and_ne_sInf` to positive degrees
and positive weights `w₁, w₂ > 0`. -/
theorem bipartite_polarity_laminarEigenvalue_ne_sInf {L₁ L₂ : Type*} [Fintype L₁] [DecidableEq L₁]
    [Fintype L₂] [DecidableEq L₂] [Nonempty (L₁ ⊕ L₂)] {G : SimpleGraph (L₁ ⊕ L₂)}
    (hG : G.IsBipartite) {W : Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hW : W ∈ Matrix.rowStochastic ℝ (L₁ ⊕ L₂)) (hsupp : ∀ u v, ¬ G.Adj u v → W u v = 0)
    {n₁₁ n₂₁ n₁₂ n₂₂ : ℕ} (hn₁₁ : 0 < n₁₁) (hn₂₁ : 0 < n₂₁) (hn₁₂ : 0 < n₁₂) (hn₂₂ : 0 < n₂₂)
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    let lam₂ :=
      laminarEigenvalue (polarityFraction n₁₁ n₂₁ w₁ w₂) (polarityFraction n₁₂ n₂₂ w₁ w₂);
    -1 < lam₂ ∧ ¬ IsLeast (spectrum ℝ W) lam₂ ∧ lam₂ ≠ sInf (spectrum ℝ W) :=
  bipartite_laminarEigenvalue_not_isLeast_and_ne_sInf hG hW hsupp
    (polarityFraction_mem_Ioo hn₁₁ hn₂₁ hw₁ hw₂) (polarityFraction_mem_Ioo hn₁₂ hn₂₂ hw₁ hw₂)

/-! ### 2. Cyclic shifts, cycle-block quadratic forms, and staggered contact bilayers -/

/-- Cyclic index shift `(i.val + k) % m` on `Fin m`. -/
def finShift (m k : ℕ) (i : Fin m) : Fin m := ⟨(i.val + k) % m, Nat.mod_lt _ i.pos⟩

theorem finShift_def (m k : ℕ) (i : Fin m) :
    finShift m k i = ⟨(i.val + k) % m, Nat.mod_lt _ i.pos⟩ := by rfl

@[simp] theorem finShift_val (m k : ℕ) (i : Fin m) :
    (finShift m k i).val = (i.val + k) % m := by rfl

@[simp] theorem finShift_zero (m : ℕ) (i : Fin m) : finShift m 0 i = i := by
  ext; simp [finShift_val, Nat.mod_eq_of_lt i.isLt]

@[simp] theorem finShift_finShift (m a b : ℕ) (i : Fin m) :
    finShift m b (finShift m a i) = finShift m (a + b) i := by
  ext; simp [finShift_val, Nat.mod_add_mod, add_assoc]

@[simp] theorem finShift_self (m : ℕ) (i : Fin m) : finShift m m i = i := by
  ext; simp [finShift_val, Nat.mod_eq_of_lt i.isLt]

/-- Cyclic shift bijection on `Fin m` shifting indices by `+k (mod m)`. -/
def finShiftEquiv (m k : ℕ) : Fin m ≃ Fin m where
  toFun := finShift m k
  invFun := finShift m (m - k % m)
  left_inv i := by
    ext; simp only [finShift_val]; have hk := Nat.mod_lt k i.pos
    rw [Nat.mod_add_mod, show i.val + k + (m - k % m) = (i.val + (m - k % m)) + k by omega,
      ← Nat.add_mod_mod, show i.val + (m - k % m) + k % m = i.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext; simp only [finShift_val]; have hk := Nat.mod_lt k i.pos
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod,
      show i.val + (m - k % m) + k % m = i.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

@[simp] theorem finShiftEquiv_apply (m k : ℕ) (i : Fin m) :
    finShiftEquiv m k i = finShift m k i := by rfl

/-- Shifting a sum over `Fin m` by `finShift m k`. -/
theorem sum_finShift (m k : ℕ) (f : Fin m → ℝ) :
    (∑ i : Fin m, f (finShift m k i)) = ∑ i : Fin m, f i := (finShiftEquiv m k).sum_comp f

/-- Distinctness of cyclic shifts `finShift m a i ≠ finShift m b i` for `a, b < m` (`a ≠ b`). -/
theorem finShift_ne_of_lt {m a b : ℕ} (ha : a < m) (hb : b < m) (hab : a ≠ b) (i : Fin m) :
    finShift m a i ≠ finShift m b i := by
  intro h; have hv := congrArg Fin.val h; simp only [finShift_val] at hv; have hi := i.isLt
  have hmod (k : ℕ) (hk : k < m) :
      (i.val + k) % m = if i.val + k < m then i.val + k else i.val + k - m := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · conv_lhs => rw [show i.val + k = (i.val + k - m) + m by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod a ha, hmod b hb] at hv; split_ifs at hv <;> omega

private lemma finShift_one_eq_iff {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    ((i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) ↔
      j = finShift m 1 i ∨ j = finShift m (m - 1) i := by
  have hi := i.isLt; have hj := j.isLt
  have h1 : (i.val + 1) % m = j.val ↔ j = finShift m 1 i := by
    rw [Fin.ext_iff, finShift_val, eq_comm]
  have h2 : (j.val + 1) % m = i.val ↔ j = finShift m (m - 1) i := by
    rw [Fin.ext_iff, finShift_val]
    have hjm : (j.val + 1) % m = if j.val + 1 < m then j.val + 1 else 0 := by
      split_ifs with h <;> [exact Nat.mod_eq_of_lt h;
        rw [show j.val + 1 = m by omega, Nat.mod_self]]
    have him : (i.val + (m - 1)) % m = if i.val = 0 then m - 1 else i.val - 1 := by
      split_ifs with h
      · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [show i.val + (m - 1) = (i.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    rw [hjm, him]; split_ifs <;> omega
  rw [h1, h2]

/-- Entrywise `cycleBlock` matrix-vector product formula for `3 ≤ m`. -/
theorem cycleBlock_mulVec_apply {m : ℕ} (hm : 3 ≤ m) (w : ℝ) (u : Fin m → ℝ) (i : Fin m) :
    (cycleBlock m w *ᵥ u) i = w * (u (finShift m 1 i) + u (finShift m (m - 1) i)) := by
  have hne := finShift_ne_of_lt (by omega : 1 < m) (by omega : m - 1 < m) (by omega) i
  rw [Matrix.mulVec, dotProduct]
  have hsub : (∑ j : Fin m, cycleBlock m w i j * u j) =
      ∑ j ∈ ({finShift m 1 i, finShift m (m - 1) i} : Finset (Fin m)), w * u j := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hp := (finShift_one_eq_iff hm i j).mpr (by simpa using hj)
      rw [cycleBlock_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hp)]
    · intro j _ hj
      have hn : ¬ ((i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) :=
        fun hp ↦ hj (by simpa using (finShift_one_eq_iff hm i j).mp hp)
      rw [cycleBlock_apply, ite_eq_right_iff.mpr fun hp ↦ False.elim (hn hp), zero_mul]
  rw [hsub, Finset.sum_pair hne, mul_add]

/-- Row sum `∑ j, cycleBlock m w i j = 2 * w` for `3 ≤ m`. -/
theorem sum_cycleBlock_row {m : ℕ} (hm : 3 ≤ m) (w : ℝ) (i : Fin m) :
    (∑ j : Fin m, cycleBlock m w i j) = 2 * w := by
  have h := cycleBlock_mulVec_apply hm w 1 i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at h; linarith

/-- Quadratic form identity for `cycleBlock m w` when `3 ≤ m`. -/
theorem dotProduct_cycleBlock_mulVec {m : ℕ} (hm : 3 ≤ m) (w : ℝ) (u : Fin m → ℝ) :
    u ⬝ᵥ (cycleBlock m w *ᵥ u) = 2 * w * ∑ i : Fin m, u i * u (finShift m 1 i) := by
  have hd (i : Fin m) : finShift m (m - 1) (finShift m 1 i) = i := by
    rw [finShift_finShift, show 1 + (m - 1) = m by omega, finShift_self]
  have hshift : (∑ i : Fin m, u i * u (finShift m (m - 1) i)) =
      ∑ j : Fin m, u j * u (finShift m 1 j) := by
    rw [← sum_finShift m 1 (fun x ↦ u x * u (finShift m (m - 1) x))]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hd j, mul_comm]
  calc u ⬝ᵥ (cycleBlock m w *ᵥ u)
      = ∑ i : Fin m, u i * (w * (u (finShift m 1 i) + u (finShift m (m - 1) i))) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [cycleBlock_mulVec_apply hm]
    _ = w * (∑ i, u i * u (finShift m 1 i)) + w * ∑ i, u i * u (finShift m (m - 1) i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 2 * w * ∑ i : Fin m, u i * u (finShift m 1 i) := by rw [hshift]; ring

/-- Shifted sum-of-squares expansion `∑ (u i + v (finShift m k i))^2`. -/
theorem sum_add_finShift_sq (m k : ℕ) (u v : Fin m → ℝ) :
    (∑ i : Fin m, (u i + v (finShift m k i)) ^ 2) =
      (∑ i : Fin m, u i ^ 2) + (∑ i : Fin m, v i ^ 2) +
        2 * ∑ i : Fin m, u i * v (finShift m k i) := by
  rw [← sum_finShift m k (fun x ↦ v x ^ 2), Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Shifted sum-of-differences-squared expansion `∑ (u i - u (finShift m k i))^2`. -/
theorem sum_sub_finShift_sq (m k : ℕ) (u : Fin m → ℝ) :
    (∑ i : Fin m, (u i - u (finShift m k i)) ^ 2) =
      2 * (∑ i : Fin m, u i ^ 2) - 2 * ∑ i : Fin m, u i * u (finShift m k i) := by
  have hexp : (∑ i : Fin m, (u i - u (finShift m k i)) ^ 2) =
      (∑ i, u i ^ 2) - 2 * (∑ i, u i * u (finShift m k i)) + ∑ i, u (finShift m k i) ^ 2 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, sum_finShift m k (fun x ↦ u x ^ 2)]; ring

/-- Cyclic shift permutation matrix on `Fin m` (`1` iff `j = finShift m k i`). -/
def shiftMat (m k : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if j = finShift m k i then 1 else 0

theorem shiftMat_def (m k : ℕ) :
    shiftMat m k = Matrix.of fun i j ↦ if j = finShift m k i then 1 else 0 := by rfl

@[simp] theorem shiftMat_apply (m k : ℕ) (i j : Fin m) :
    shiftMat m k i j = if j = finShift m k i then 1 else 0 := by rfl

@[simp] theorem shiftMat_mulVec (m k : ℕ) (v : Fin m → ℝ) (i : Fin m) :
    (shiftMat m k *ᵥ v) i = v (finShift m k i) := by simp [Matrix.mulVec, dotProduct]

theorem sum_shiftMat_row (m k : ℕ) (i : Fin m) :
    (∑ j : Fin m, shiftMat m k i j) = 1 := by simp

theorem sum_shiftMat_col (m k : ℕ) (j : Fin m) :
    (∑ i : Fin m, shiftMat m k i j) = 1 := by
  have hiff (i : Fin m) : (j = finShift m k i) ↔ i = (finShiftEquiv m k).symm j :=
    ⟨fun h ↦ by subst h; exact ((finShiftEquiv m k).symm_apply_apply i).symm,
      fun h ↦ by subst h; exact ((finShiftEquiv m k).apply_symm_apply j).symm⟩
  simp [hiff]

/-- Triangle obstruction `G.Adj a b → G.Adj b c → G.Adj c a → ¬ G.IsBipartite`. -/
theorem not_isBipartite_of_triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : ¬ G.IsBipartite := by
  intro hG; obtain ⟨s, t, hst⟩ := hG.exists_isBipartiteWith
  rcases hst.mem_of_adj hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Set.disjoint_left.mp hst.disjoint ha
      (hst.mem_of_mem_adj (hst.mem_of_mem_adj' hb hbc.symm) hca)
  · exact Set.disjoint_right.mp hst.disjoint ha
      (hst.mem_of_mem_adj' (hst.mem_of_mem_adj hb hbc) hca.symm)

/-- Sufficient condition for `bilayerBlockMatrix (cycleBlock m c₁) B (cycleBlock m c₁)` to belong
to `IsConnectivityMatrix`. -/
theorem isConnectivityMatrix_bilayer_cycle {m : ℕ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    {B : Matrix (Fin m) (Fin m) ℝ} (hB_nn : ∀ i j, 0 ≤ B i j) (hB_diag : ∀ i, 0 < B i i)
    {a : ℝ} (hEq : Matrix.IsEquitablePartition bilayerPartition (reducedBilayerMatrix a a)
      (bilayerBlockMatrix (cycleBlock m c₁) B (cycleBlock m c₁))) :
    IsConnectivityMatrix (bilayerBlockMatrix (cycleBlock m c₁) B (cycleBlock m c₁)) := by
  let M := bilayerBlockMatrix (cycleBlock m c₁) B (cycleBlock m c₁)
  have hM_nn : ∀ u v, 0 ≤ M u v := by
    rintro (i | i) (j | j) <;>
      simp only [M, bilayerBlockMatrix_inl_inl, bilayerBlockMatrix_inl_inr,
        bilayerBlockMatrix_inr_inl, bilayerBlockMatrix_inr_inr]
    · rw [cycleBlock_apply]; split_ifs <;> linarith
    · exact hB_nn i j
    · exact hB_nn j i
    · rw [cycleBlock_apply]; split_ifs <;> linarith
  rw [isConnectivityMatrix_iff]
  refine ⟨Matrix.mem_rowStochastic.mpr ⟨hM_nn, ?_⟩,
    isSymm_bilayerBlockMatrix_iff.mpr ⟨isSymm_cycleBlock _ _, isSymm_cycleBlock _ _⟩, ⟨hM_nn, ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := isEquitablePartition_bilayerPartition_iff.mp hEq; ext (i | j)
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.one_apply, mul_one,
        (h₁ i).1, (h₁ i).2, reducedBilayerMatrix_zero_zero, reducedBilayerMatrix_zero_one]; ring
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.one_apply, mul_one,
        (h₂ j).1, (h₂ j).2, reducedBilayerMatrix_one_zero, reducedBilayerMatrix_one_one]; ring
  · let := Matrix.toQuiver M; rw [Quiver.isSStronglyConnected_iff]
    have stepL (i : Fin m) : 0 < M (Sum.inl i) (Sum.inl (finShift m 1 i)) := by
      simp [M, cycleBlock_apply, finShift_val, hc₁]
    have hLR (j : Fin m) : 0 < M (Sum.inl j) (Sum.inr j) := by simp [M, hB_diag j]
    have hRL (j : Fin m) : 0 < M (Sum.inr j) (Sum.inl j) := by simp [M, hB_diag j]
    have walkL : ∀ (k : ℕ), 0 < k → ∀ (i : Fin m),
        ∃ p : Quiver.Path (Sum.inl i : Fin m ⊕ Fin m) (Sum.inl (finShift m k i)),
          0 < p.length := by
      intro k hk; induction k with
      | zero => omega
      | succ n ih =>
        intro i; cases n with
        | zero => exact ⟨Quiver.Path.nil.cons (PLift.up (stepL i)), by simp⟩
        | succ n' =>
          obtain ⟨p, _⟩ := ih (Nat.succ_pos n') i
          exact (finShift_finShift m (n' + 1) 1 i) ▸ (⟨p.cons (PLift.up (stepL _)), by simp⟩ :
            ∃ q : Quiver.Path (Sum.inl i : Fin m ⊕ Fin m)
              (Sum.inl (finShift m 1 (finShift m (n' + 1) i))), 0 < q.length)
    have connLL (i j : Fin m) :
        ∃ p : Quiver.Path (Sum.inl i : Fin m ⊕ Fin m) (Sum.inl j), 0 < p.length := by
      by_cases hij : i = j
      · subst hij
        exact (congrArg (fun x ↦ ∃ p : Quiver.Path (Sum.inl i : Fin m ⊕ Fin m) (Sum.inl x),
          0 < p.length) (finShift_self m i)).mp (walkL m i.pos i)
      · have hi := i.isLt; have hj := j.isLt
        have hkj : finShift m (j.val + m - i.val) i = j := by
          ext; simp only [finShift_val]
          rw [show i.val + (j.val + m - i.val) = j.val + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hj]
        exact hkj ▸ walkL (j.val + m - i.val) (by omega) i
    rintro (i | i) (j | j)
    · exact connLL i j
    · obtain ⟨p, _⟩ := connLL i j; exact ⟨p.cons (PLift.up (hLR j)), by simp⟩
    · obtain ⟨p, _⟩ := connLL i j
      exact ⟨(Quiver.Path.nil.cons (PLift.up (hRL i))).comp p, by simp⟩
    · obtain ⟨p, _⟩ := connLL i j
      exact ⟨((Quiver.Path.nil.cons (PLift.up (hRL i))).comp p).cons (PLift.up (hLR j)), by simp⟩

/-- Symmetric quadratic-form expansion for `bilayerBlockMatrix A B A`. -/
theorem dotProduct_bilayer_symm {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m ⊕ Fin m → ℝ) :
    let u := fun i ↦ x (Sum.inl i); let v := fun i ↦ x (Sum.inr i)
    x ⬝ᵥ (bilayerBlockMatrix A B A *ᵥ x) =
      u ⬝ᵥ (A *ᵥ u) + v ⬝ᵥ (A *ᵥ v) + 2 * (u ⬝ᵥ (B *ᵥ v)) := by
  intro u v
  have hsym : v ⬝ᵥ (Bᵀ *ᵥ u) = u ⬝ᵥ (B *ᵥ v) := by
    rw [dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hsplit : x = Sum.elim u v := by ext (i | i) <;> rfl
  conv_lhs => rw [hsplit, bilayerBlockMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Pi.add_apply, mul_add, Finset.sum_add_distrib] at hsym ⊢
  rw [hsym]; ring

/-- Pointwise-to-sum bound `∑ (w i - w (finShift m 1 i))^2 ≤ 2 ∑ f i^2 + 2 ∑ g i^2`. -/
theorem sum_sub_sq_le_two_sum_sq {m : ℕ} (w f g : Fin m → ℝ)
    (hfg : ∀ i, (w i - w (finShift m 1 i)) ^ 2 ≤ 2 * f i ^ 2 + 2 * g i ^ 2) :
    (∑ i, (w i - w (finShift m 1 i)) ^ 2) ≤ 2 * (∑ i, f i ^ 2) + 2 * ∑ i, g i ^ 2 := by
  calc (∑ i, (w i - w (finShift m 1 i)) ^ 2)
      ≤ ∑ i, (2 * f i ^ 2 + 2 * g i ^ 2) := Finset.sum_le_sum fun i _ ↦ hfg i
    _ = 2 * (∑ i, f i ^ 2) + 2 * ∑ i, g i ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Staggered two-neighbor interlayer block `B_{i, j} = w` for `j = i` or `j = (i + 1) mod m`. -/
def staggeredTwoBlock (m : ℕ) (w : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if j.val = i.val ∨ (i.val + 1) % m = j.val then w else 0

theorem staggeredTwoBlock_def (m : ℕ) (w : ℝ) : staggeredTwoBlock m w =
    Matrix.of fun i j ↦ if j.val = i.val ∨ (i.val + 1) % m = j.val then w else 0 := by rfl

@[simp] theorem staggeredTwoBlock_apply (m : ℕ) (w : ℝ) (i j : Fin m) :
    staggeredTwoBlock m w i j = if j.val = i.val ∨ (i.val + 1) % m = j.val then w else 0 := by rfl

private lemma staggeredTwoBlock_eq_shiftMat {m : ℕ} (hm : 2 ≤ m) (w : ℝ) :
    staggeredTwoBlock m w = w • (shiftMat m 0 + shiftMat m 1) := by
  ext i j
  simp only [staggeredTwoBlock_apply, Matrix.smul_apply, Matrix.add_apply, shiftMat_apply,
    smul_eq_mul]
  have h0 : j.val = i.val ↔ j = finShift m 0 i := by rw [finShift_zero, Fin.ext_iff]
  have h1 : (i.val + 1) % m = j.val ↔ j = finShift m 1 i := by
    rw [Fin.ext_iff, finShift_val, eq_comm]
  have hne := finShift_ne_of_lt (by omega : 0 < m) (by omega : 1 < m) (by omega) i
  simp only [h0, h1]
  by_cases hj0 : j = finShift m 0 i
  · subst hj0; simp [-finShift_zero, hne]
  · by_cases hj1 : j = finShift m 1 i
    · subst hj1; simp [-finShift_zero, hne.symm]
    · simp [-finShift_zero, hj0, hj1]

/-- Non-bipartite staggered contact bilayer adjacency matrix (`n₁ = 2, n₂ = 2`) on
`Fin m ⊕ Fin m`. -/
noncomputable def staggeredContactBilayer (m : ℕ) (w₁ w₂ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  let s := 2 * w₁ + 2 * w₂
  bilayerBlockMatrix (cycleBlock m (w₁ / s)) (staggeredTwoBlock m (w₂ / s))
    (cycleBlock m (w₁ / s))

theorem staggeredContactBilayer_def (m : ℕ) (w₁ w₂ : ℝ) :
    staggeredContactBilayer m w₁ w₂ =
      bilayerBlockMatrix (cycleBlock m (w₁ / (2 * w₁ + 2 * w₂)))
        (staggeredTwoBlock m (w₂ / (2 * w₁ + 2 * w₂)))
        (cycleBlock m (w₁ / (2 * w₁ + 2 * w₂))) := by rfl

@[simp] theorem isSymm_staggeredContactBilayer (m : ℕ) (w₁ w₂ : ℝ) :
    (staggeredContactBilayer m w₁ w₂).IsSymm := by
  rw [staggeredContactBilayer_def, isSymm_bilayerBlockMatrix_iff]
  exact ⟨isSymm_cycleBlock _ _, isSymm_cycleBlock _ _⟩

/-- Equitable partition of `staggeredContactBilayer m w₁ w₂` with quotient parameter
`w₁ / (w₁ + w₂)` and laminar eigenvalue `(w₁ - w₂) / (w₁ + w₂)`. -/
theorem isEquitablePartition_staggeredContactBilayer {m : ℕ} (hm : 3 ≤ m) {w₁ w₂ : ℝ}
    (hs : w₁ + w₂ ≠ 0) :
    Matrix.IsEquitablePartition bilayerPartition
      (reducedBilayerMatrix (w₁ / (w₁ + w₂)) (w₁ / (w₁ + w₂)))
      (staggeredContactBilayer m w₁ w₂) ∧
      polarityFraction 2 2 w₁ w₂ = w₁ / (w₁ + w₂) ∧
      laminarEigenvalue (w₁ / (w₁ + w₂)) (w₁ / (w₁ + w₂)) = (w₁ - w₂) / (w₁ + w₂) := by
  have hs2 : 2 * w₁ + 2 * w₂ ≠ 0 := fun h ↦ hs (by linarith)
  have hrow2 (w : ℝ) (i : Fin m) : (∑ j : Fin m, staggeredTwoBlock m w i j) = 2 * w := by
    rw [staggeredTwoBlock_eq_shiftMat (by omega : 2 ≤ m)]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_shiftMat_row]; ring
  have hcol2 (w : ℝ) (j : Fin m) : (∑ i : Fin m, staggeredTwoBlock m w i j) = 2 * w := by
    rw [staggeredTwoBlock_eq_shiftMat (by omega : 2 ≤ m)]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_shiftMat_col]; ring
  have h1sub : 1 - w₁ / (w₁ + w₂) = w₂ / (w₁ + w₂) := by rw [one_sub_div hs]; ring
  refine ⟨isEquitablePartition_bilayerPartition_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩,
    by rw [polarityFraction_def]; push_cast; rw [div_eq_div_iff hs2 hs]; ring,
    by rw [laminarEigenvalue_def]; field_simp; ring⟩
  · simp only [staggeredContactBilayer_def, bilayerBlockMatrix_inl_inl,
      bilayerBlockMatrix_inl_inr, sum_cycleBlock_row hm, hrow2, reducedBilayerMatrix_zero_zero,
      reducedBilayerMatrix_zero_one, h1sub]
    constructor <;> rw [mul_div_assoc', div_eq_div_iff hs2 hs] <;> ring
  · simp only [staggeredContactBilayer_def, bilayerBlockMatrix_inr_inl,
      bilayerBlockMatrix_inr_inr, sum_cycleBlock_row hm, hcol2, reducedBilayerMatrix_one_zero,
      reducedBilayerMatrix_one_one, h1sub]
    constructor <;> rw [mul_div_assoc', div_eq_div_iff hs2 hs] <;> ring

/-- For `3 ≤ m` and `0 < w₁, 0 < w₂`, `staggeredContactBilayer m w₁ w₂` is a connectivity
matrix. -/
theorem isConnectivityMatrix_staggeredContactBilayer {m : ℕ} (hm : 3 ≤ m) {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) : IsConnectivityMatrix (staggeredContactBilayer m w₁ w₂) := by
  have hs : 0 < 2 * w₁ + 2 * w₂ := by linarith
  have hEq := (isEquitablePartition_staggeredContactBilayer (w₁ := w₁) (w₂ := w₂) hm
    (by linarith)).1
  rw [staggeredContactBilayer_def] at hEq ⊢
  exact isConnectivityMatrix_bilayer_cycle (div_pos hw₁ hs)
    (fun _ _ ↦ by rw [staggeredTwoBlock_apply]; split_ifs <;> positivity)
    (fun _ ↦ by rw [staggeredTwoBlock_apply]; simp [div_pos hw₂ hs]) hEq

/-- For `3 ≤ m` and `0 < w₁, 0 < w₂`, `staggeredContactBilayer m w₁ w₂` has non-bipartite support
graph. -/
theorem not_isBipartite_staggeredContactBilayer {m : ℕ} (hm : 3 ≤ m) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) : ¬ (matrixSupportGraph (staggeredContactBilayer m w₁ w₂)).IsBipartite := by
  have hs : 0 < 2 * w₁ + 2 * w₂ := by linarith
  refine not_isBipartite_of_triangle (a := (Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin m))
    (b := Sum.inl ⟨1, by omega⟩) (c := Sum.inr ⟨1, by omega⟩) ?_ ?_ ?_
  · rw [matrixSupportGraph_adj]; refine ⟨by simp, Or.inl ?_⟩
    simp [staggeredContactBilayer_def, Nat.mod_eq_of_lt (by omega : 1 < m), (div_pos hw₁ hs).ne']
  · rw [matrixSupportGraph_adj]; refine ⟨by simp, Or.inl ?_⟩
    simp [staggeredContactBilayer_def, (div_pos hw₂ hs).ne']
  · rw [matrixSupportGraph_adj]; refine ⟨by simp, Or.inr ?_⟩
    simp [staggeredContactBilayer_def, Nat.mod_eq_of_lt (by omega : 1 < m), (div_pos hw₂ hs).ne']

/-- For `3 ≤ m`, `0 < w₁`, and `4 * w₁ ≤ w₂`, `spectrum ℝ (staggeredContactBilayer m w₁ w₂)` has
least element `(w₁ - w₂) / (w₁ + w₂)` and greatest element `1`. -/
theorem isLeast_spectrum_staggeredContactBilayer {m : ℕ} (hm : 3 ≤ m) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁)
    (hw₂ : 4 * w₁ ≤ w₂) :
    IsLeast (spectrum ℝ (staggeredContactBilayer m w₁ w₂)) ((w₁ - w₂) / (w₁ + w₂)) ∧
      IsGreatest (spectrum ℝ (staggeredContactBilayer m w₁ w₂)) 1 := by
  have hw₂_pos : 0 < w₂ := by linarith
  have hs : 0 < 2 * w₁ + 2 * w₂ := by linarith
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hEq, _, hlam⟩ := isEquitablePartition_staggeredContactBilayer (w₁ := w₁) (w₂ := w₂) hm
    (by linarith)
  have hstoch := (isConnectivityMatrix_iff.mp
    (isConnectivityMatrix_staggeredContactBilayer hm hw₁ hw₂_pos)).1
  have hmem : (w₁ - w₂) / (w₁ + w₂) ∈ spectrum ℝ (staggeredContactBilayer m w₁ w₂) := by
    rw [← hlam, Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact isRoot_charpoly_laminarEigenvalue hEq
  refine ⟨isLeast_spectrum_of_rayleigh hmem fun x ↦ ?_,
    isGreatest_spectrum_one_of_mem_rowStochastic hstoch⟩
  let u : Fin m → ℝ := fun i ↦ x (Sum.inl i); let v : Fin m → ℝ := fun i ↦ x (Sum.inr i)
  have hquad_exp : (2 * w₁ + 2 * w₂) *
      (x ⬝ᵥ (staggeredContactBilayer m w₁ w₂ *ᵥ x) - ((w₁ - w₂) / (w₁ + w₂)) * (x ⬝ᵥ x)) =
      -w₁ * ((∑ i, (u i - u (finShift m 1 i)) ^ 2) + ∑ i, (v i - v (finShift m 1 i)) ^ 2) +
      w₂ * ((∑ i, (u i + v (finShift m 0 i)) ^ 2) + ∑ i, (u i + v (finShift m 1 i)) ^ 2) := by
    have hxx : x ⬝ᵥ x = (∑ i, u i ^ 2) + ∑ i, v i ^ 2 := by
      simp only [dotProduct, Fintype.sum_sum_type, u, v, sq]
    have hxWx := dotProduct_bilayer_symm (cycleBlock m (w₁ / (2 * w₁ + 2 * w₂)))
      (staggeredTwoBlock m (w₂ / (2 * w₁ + 2 * w₂))) x
    rw [← staggeredContactBilayer_def] at hxWx
    have huB : u ⬝ᵥ (staggeredTwoBlock m (w₂ / (2 * w₁ + 2 * w₂)) *ᵥ v) =
        (w₂ / (2 * w₁ + 2 * w₂)) *
          ((∑ i, u i * v (finShift m 0 i)) + ∑ i, u i * v (finShift m 1 i)) := by
      rw [staggeredTwoBlock_eq_shiftMat (by omega : 2 ≤ m), Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, Matrix.add_mulVec, dotProduct_add]
      simp only [dotProduct, shiftMat_mulVec]
    rw [hxWx, dotProduct_cycleBlock_mulVec hm, dotProduct_cycleBlock_mulVec hm, huB, hxx,
      sum_sub_finShift_sq m 1 u, sum_sub_finShift_sq m 1 v, sum_add_finShift_sq m 0 u v,
      sum_add_finShift_sq m 1 u v]
    have : w₁ + w₂ ≠ 0 := by linarith
    field_simp; ring
  have hub : (∑ i, (u i - u (finShift m 1 i)) ^ 2) ≤
      2 * ((∑ i, (u i + v (finShift m 0 i)) ^ 2) + ∑ i, (u i + v (finShift m 1 i)) ^ 2) := by
    have h := sum_sub_sq_le_two_sum_sq u (fun i ↦ u i + v (finShift m 1 i))
      (fun i ↦ u (finShift m 1 i) + v (finShift m 1 i)) fun i ↦ by
        nlinarith [sq_nonneg ((u i + v (finShift m 1 i)) +
          (u (finShift m 1 i) + v (finShift m 1 i)))]
    rw [sum_finShift m 1 (fun z ↦ (u z + v z) ^ 2)] at h; simp only [finShift_zero]; linarith
  have hvb : (∑ i, (v i - v (finShift m 1 i)) ^ 2) ≤
      2 * ((∑ i, (u i + v (finShift m 0 i)) ^ 2) + ∑ i, (u i + v (finShift m 1 i)) ^ 2) := by
    have h := sum_sub_sq_le_two_sum_sq v (fun i ↦ u i + v (finShift m 0 i))
      (fun i ↦ u i + v (finShift m 1 i)) fun i ↦ by
        rw [finShift_zero]; nlinarith [sq_nonneg ((u i + v i) + (u i + v (finShift m 1 i)))]
    linarith
  have hS_nn : 0 ≤ (∑ i, (u i + v (finShift m 0 i)) ^ 2) + ∑ i, (u i + v (finShift m 1 i)) ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by rw [hquad_exp]; nlinarith) hs)

/-! ### 3. Symmetric biadjacency spectrum and regular bipartite spectral gaps -/

/-- Characteristic polynomial factorization `(fromBlocks 0 X X 0).charpoly =
X.charpoly * (-X).charpoly` via block-Hadamard similarity. -/
theorem charpoly_fromBlocks_offDiag_symm {V : Type*} [Fintype V] [DecidableEq V]
    (X : Matrix V V ℝ) :
    (Matrix.fromBlocks (0 : Matrix V V ℝ) X X 0).charpoly = X.charpoly * (-X).charpoly := by
  let U : Matrix (V ⊕ V) (V ⊕ V) ℝ := Matrix.fromBlocks 1 1 1 (-1)
  let U_inv : Matrix (V ⊕ V) (V ⊕ V) ℝ := (1 / 2 : ℝ) • U
  have hUU : U * U_inv = 1 := by
    dsimp [U, U_inv]; rw [Matrix.mul_smul, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij] <;> norm_num
  have hconj : U_inv * Matrix.fromBlocks 0 X X 0 * U = Matrix.fromBlocks X 0 0 (-X) := by
    dsimp [U, U_inv]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp <;> ring
  have hsim : (U_inv * Matrix.fromBlocks 0 X X 0 * U).charpoly =
      (Matrix.fromBlocks (0 : Matrix V V ℝ) X X 0).charpoly := by
    rw [Matrix.charpoly_mul_comm (U_inv * Matrix.fromBlocks 0 X X 0) U, ← Matrix.mul_assoc, hUU,
      Matrix.one_mul]
  rw [← hsim, hconj, Matrix.charpoly_fromBlocks_zero₁₂]

/-- Real spectrum decomposition `spectrum ℝ (fromBlocks 0 X X 0) =
spectrum ℝ X ∪ (- spectrum ℝ X)`. -/
theorem spectrum_fromBlocks_offDiag_symm {V : Type*} [Fintype V] [DecidableEq V]
    (X : Matrix V V ℝ) :
    spectrum ℝ (Matrix.fromBlocks (0 : Matrix V V ℝ) X X 0) =
      spectrum ℝ X ∪ (Neg.neg '' spectrum ℝ X) := by
  ext μ
  simp only [Set.mem_union, Set.mem_image, neg_eq_iff_eq_neg, exists_eq_right,
    Matrix.mem_spectrum_iff_isRoot_charpoly]
  rw [Polynomial.IsRoot.def, charpoly_fromBlocks_offDiag_symm, Polynomial.eval_mul, mul_eq_zero,
    ← Polynomial.IsRoot.def, ← Polynomial.IsRoot.def, isRoot_charpoly_neg_iff]

private lemma reindex_paritySwap_bilayerBlockMatrix {V : Type*} [DecidableEq V] {P : V → Prop}
    [DecidablePred P] {e : (V ⊕ V) ≃ (V ⊕ V)} (hsym : e.symm = e)
    (hinl : ∀ v, e (Sum.inl v) = if P v then Sum.inl v else Sum.inr v)
    (hinr : ∀ v, e (Sum.inr v) = if P v then Sum.inr v else Sum.inl v)
    {A : Matrix V V ℝ} (hA : ∀ u v, (P u ↔ P v) → A u v = 0) (c : ℝ) :
    Matrix.reindex e e (bilayerBlockMatrix A (c • 1) A) =
      Matrix.fromBlocks 0 (c • 1 + A) (c • 1 + A) 0 := by
  ext (u | u) (v | v) <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hsym, hinl, hinr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
  all_goals
    by_cases hu : P u <;> by_cases hv : P v
    · if huv : u = v then subst huv; simp [hu, hA u u Iff.rfl]
      else simp [hu, hv, huv, Ne.symm huv, hA u v (by simp [hu, hv])]
    · have h1 : u ≠ v := fun h ↦ hv (h ▸ hu)
      simp [hu, hv, h1, h1.symm]
    · have h1 : u ≠ v := fun h ↦ hu (h ▸ hv)
      simp [hu, hv, h1, h1.symm]
    · if huv : u = v then subst huv; simp [hu, hA u u Iff.rfl]
      else simp [hu, hv, huv, Ne.symm huv, hA u v (by simp [hu, hv])]

/-- Symmetric cyclic-tridiagonal biadjacency matrix of the 2D regular bipartite contact
bilayer. -/
noncomputable def biadj2D (q : ℕ) (w₁ w₂ : ℝ) : Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ :=
  (w₂ / (2 * w₁ + w₂)) • (1 : Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ) +
    cycleBlock (2 * q) (w₁ / (2 * w₁ + w₂))

theorem biadj2D_def (q : ℕ) (w₁ w₂ : ℝ) : biadj2D q w₁ w₂ =
    (w₂ / (2 * w₁ + w₂)) • (1 : Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ) +
      cycleBlock (2 * q) (w₁ / (2 * w₁ + w₂)) := by rfl

@[simp] theorem biadj2D_apply (q : ℕ) (w₁ w₂ : ℝ) (i j : Fin (2 * q)) :
    biadj2D q w₁ w₂ i j = (if i = j then w₂ / (2 * w₁ + w₂) else 0) +
      cycleBlock (2 * q) (w₁ / (2 * w₁ + w₂)) i j := by
  by_cases h : i = j <;> simp [biadj2D_def, h]

@[simp] theorem isSymm_biadj2D (q : ℕ) (w₁ w₂ : ℝ) : (biadj2D q w₁ w₂).IsSymm := by
  rw [biadj2D_def]; exact (Matrix.isSymm_one.smul _).add (isSymm_cycleBlock _ _)

/-- Parity-swapping vertex involution reordering `Fin (2 * q) ⊕ Fin (2 * q)` into its two
bipartition independent sets. -/
def biadjEquiv2D (q : ℕ) : (Fin (2 * q) ⊕ Fin (2 * q)) ≃ (Fin (2 * q) ⊕ Fin (2 * q)) where
  toFun u := Sum.casesOn u (fun i ↦ if Even i.val then Sum.inl i else Sum.inr i)
    (fun i ↦ if Even i.val then Sum.inr i else Sum.inl i)
  invFun u := Sum.casesOn u (fun i ↦ if Even i.val then Sum.inl i else Sum.inr i)
    (fun i ↦ if Even i.val then Sum.inr i else Sum.inl i)
  left_inv := by rintro (i | i) <;> by_cases hi : Even i.val <;> simp [hi]
  right_inv := by rintro (i | i) <;> by_cases hi : Even i.val <;> simp [hi]

theorem biadjEquiv2D_def (q : ℕ) : (biadjEquiv2D q : _ → _) =
    fun u ↦ Sum.casesOn u (fun i ↦ if Even i.val then Sum.inl i else Sum.inr i)
      (fun i ↦ if Even i.val then Sum.inr i else Sum.inl i) := by rfl

@[simp] theorem biadjEquiv2D_inl (q : ℕ) (i : Fin (2 * q)) :
    biadjEquiv2D q (Sum.inl i) = if Even i.val then Sum.inl i else Sum.inr i := by rfl

@[simp] theorem biadjEquiv2D_inr (q : ℕ) (i : Fin (2 * q)) :
    biadjEquiv2D q (Sum.inr i) = if Even i.val then Sum.inr i else Sum.inl i := by rfl

@[simp] theorem biadjEquiv2D_symm (q : ℕ) : (biadjEquiv2D q).symm = biadjEquiv2D q := by rfl

private lemma even_mod_two_mul_succ {q a : ℕ} : Even ((a + 1) % (2 * q)) ↔ ¬ Even a := by
  have hdiv := Nat.mod_add_div (a + 1) (2 * q)
  have h2 : 2 ∣ 2 * q * ((a + 1) / (2 * q)) := ⟨q * ((a + 1) / (2 * q)), by ring⟩
  rw [even_iff_two_dvd, even_iff_two_dvd]
  have hsum : 2 ∣ (a + 1) % (2 * q) ↔ 2 ∣ a + 1 := by
    have : a + 1 = (a + 1) % (2 * q) + 2 * q * ((a + 1) / (2 * q)) := by linarith
    exact ⟨fun hd ↦ this ▸ dvd_add hd h2, fun hd ↦ (Nat.dvd_add_left h2).mp (this ▸ hd)⟩
  rw [hsum]; omega

private lemma cycleBlock_eq_zero_of_same_parity {q : ℕ} {w : ℝ} {i j : Fin (2 * q)}
    (hp : Even i.val ↔ Even j.val) : cycleBlock (2 * q) w i j = 0 := by
  have hn : ¬ ((i.val + 1) % (2 * q) = j.val ∨ (j.val + 1) % (2 * q) = i.val) := by
    rintro (h | h)
    · have hmod := even_mod_two_mul_succ (q := q) (a := i.val); rw [h] at hmod; tauto
    · have hmod := even_mod_two_mul_succ (q := q) (a := j.val); rw [h] at hmod; tauto
  rw [cycleBlock_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hn h)]

/-- Reindexing `exampleContactBilayer (2 * q) w₁ w₂` by `biadjEquiv2D q` yields
`fromBlocks 0 (biadj2D q w₁ w₂) (biadj2D q w₁ w₂) 0`. -/
theorem reindex_biadjEquiv2D_exampleContactBilayer (q : ℕ) (w₁ w₂ : ℝ) :
    Matrix.reindex (biadjEquiv2D q) (biadjEquiv2D q) (exampleContactBilayer (2 * q) w₁ w₂) =
      Matrix.fromBlocks 0 (biadj2D q w₁ w₂) (biadj2D q w₁ w₂) 0 := by
  have hci (w : ℝ) : contactInterlayerBlock (2 * q) w = w • 1 := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [exampleContactBilayer_def, hci, biadj2D_def]
  exact reindex_paritySwap_bilayerBlockMatrix (biadjEquiv2D_symm q) (biadjEquiv2D_inl q)
    (biadjEquiv2D_inr q) (fun _ _ ↦ cycleBlock_eq_zero_of_same_parity) _

private lemma neg_one_pow_succ_mod_two_mul {q a : ℕ} :
    (-1 : ℝ) ^ ((a + 1) % (2 * q)) = -((-1 : ℝ) ^ a) := by
  have hmod : Even ((a + 1) % (2 * q)) ↔ ¬ Even a := even_mod_two_mul_succ
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases Nat.not_even_iff_odd.mp (fun he ↦ hmod.mp he ⟨k, rfl⟩) with ⟨l, hl⟩
    rw [hl, pow_add, pow_mul, pow_add]; norm_num; rw [← mul_pow]; norm_num
  · rcases hmod.mpr (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩) with ⟨l, hl⟩
    rw [hl, pow_add, pow_add, pow_mul]; norm_num; rw [← mul_pow]; norm_num

private lemma cycleBlock_mulVec_altSign {q : ℕ} (hq : 2 ≤ q) (w : ℝ) :
    cycleBlock (2 * q) w *ᵥ (fun i : Fin (2 * q) ↦ (-1 : ℝ) ^ i.val) =
      (-2 * w) • (fun i : Fin (2 * q) ↦ (-1 : ℝ) ^ i.val) := by
  ext i; rw [cycleBlock_mulVec_apply (by omega : 3 ≤ 2 * q)]
  have h1 : (-1 : ℝ) ^ (finShift (2 * q) 1 i).val = -((-1 : ℝ) ^ i.val) := by
    rw [finShift_val]; exact neg_one_pow_succ_mod_two_mul
  have h2 : (-1 : ℝ) ^ (finShift (2 * q) (2 * q - 1) i).val = -((-1 : ℝ) ^ i.val) := by
    rw [finShift_val]
    have hstep := neg_one_pow_succ_mod_two_mul (q := q) (a := (i.val + (2 * q - 1)) % (2 * q))
    have hmod_back : (((i.val + (2 * q - 1)) % (2 * q) + 1) % (2 * q)) = i.val := by
      rw [Nat.mod_add_mod, show i.val + (2 * q - 1) + 1 = i.val + 2 * q by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [hmod_back] at hstep; linarith
  rw [h1, h2, Pi.smul_apply, smul_eq_mul]; ring

/-- For `2 ≤ q` and `0 < w₁, 0 < w₂`, `biadj2D q w₁ w₂` has least eigenvalue
`-laminarEigenvalue (polarityFraction 2 1 w₁ w₂) (polarityFraction 2 1 w₁ w₂)`. -/
theorem isLeast_spectrum_biadj2D {q : ℕ} (hq : 2 ≤ q) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    IsLeast (spectrum ℝ (biadj2D q w₁ w₂))
      (-laminarEigenvalue (polarityFraction 2 1 w₁ w₂) (polarityFraction 2 1 w₁ w₂)) := by
  have hs : 0 < 2 * w₁ + w₂ := by linarith
  have hlam : -laminarEigenvalue (polarityFraction 2 1 w₁ w₂) (polarityFraction 2 1 w₁ w₂) =
      (w₂ - 2 * w₁) / (2 * w₁ + w₂) := by
    rw [laminarEigenvalue_def, polarityFraction_def]; push_cast; field_simp [hs.ne']; ring
  rw [hlam]; refine isLeast_spectrum_of_rayleigh ?_ fun y ↦ ?_
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, isRoot_charpoly_iff_exists_mulVec]
    refine ⟨fun i ↦ (-1 : ℝ) ^ i.val, fun h ↦ by simpa using congr_fun h ⟨0, by omega⟩, ?_⟩
    rw [biadj2D_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      cycleBlock_mulVec_altSign hq]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hs.ne']; ring
  · have hexp : y ⬝ᵥ (biadj2D q w₁ w₂ *ᵥ y) - ((w₂ - 2 * w₁) / (2 * w₁ + w₂)) * (y ⬝ᵥ y) =
        (w₁ / (2 * w₁ + w₂)) * ∑ i : Fin (2 * q), (y i + y (finShift (2 * q) 1 i)) ^ 2 := by
      have hyy : y ⬝ᵥ y = ∑ i, y i ^ 2 := by simp [dotProduct, sq]
      rw [biadj2D_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, dotProduct_cycleBlock_mulVec (by omega : 3 ≤ 2 * q), hyy,
        sum_add_finShift_sq (2 * q) 1 y y]
      field_simp [hs.ne']; ring
    linarith [mul_nonneg (div_nonneg hw₁.le hs.le)
      (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        sq_nonneg (y i + y (finShift (2 * q) 1 i)))]

/-- Two-dimensional periodic torus grid block `cycleBlock m₁ w ⊗ₖ 1 + 1 ⊗ₖ cycleBlock m₂ w`. -/
def torusBlock (m₁ m₂ : ℕ) (w : ℝ) : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ :=
  cycleBlock m₁ w ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ) +
    (1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ cycleBlock m₂ w

theorem torusBlock_def (m₁ m₂ : ℕ) (w : ℝ) : torusBlock m₁ m₂ w =
    cycleBlock m₁ w ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ) +
      (1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ cycleBlock m₂ w := by rfl

@[simp] theorem torusBlock_apply (m₁ m₂ : ℕ) (w : ℝ) (p q : Fin m₁ × Fin m₂) :
    torusBlock m₁ m₂ w p q =
      (if p.2 = q.2 then cycleBlock m₁ w p.1 q.1 else 0) +
      (if p.1 = q.1 then cycleBlock m₂ w p.2 q.2 else 0) := by
  rcases p with ⟨i₁, i₂⟩; rcases q with ⟨j₁, j₂⟩
  rw [torusBlock_def, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [Matrix.one_apply, h1, h2]

@[simp] theorem isSymm_torusBlock (m₁ m₂ : ℕ) (w : ℝ) : (torusBlock m₁ m₂ w).IsSymm := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have h1 := congr_fun (congr_fun (isSymm_cycleBlock m₁ w) i₁) j₁
  have h2 := congr_fun (congr_fun (isSymm_cycleBlock m₂ w) i₂) j₂
  simp only [Matrix.transpose_apply] at h1 h2 ⊢
  rw [torusBlock_apply, torusBlock_apply, h1, h2]; simp [eq_comm]

/-- Row-normalised 3D regular toroidal bipartite contact bilayer (`n₁ = 4, n₂ = 1`). -/
noncomputable def exampleContactBilayer3D (q₁ q₂ : ℕ) (w₁ w₂ : ℝ) :
    Matrix ((Fin (2 * q₁) × Fin (2 * q₂)) ⊕ (Fin (2 * q₁) × Fin (2 * q₂)))
      ((Fin (2 * q₁) × Fin (2 * q₂)) ⊕ (Fin (2 * q₁) × Fin (2 * q₂))) ℝ :=
  let s := 4 * w₁ + w₂
  bilayerBlockMatrix (torusBlock (2 * q₁) (2 * q₂) (w₁ / s)) ((w₂ / s) • 1)
    (torusBlock (2 * q₁) (2 * q₂) (w₁ / s))

theorem exampleContactBilayer3D_def (q₁ q₂ : ℕ) (w₁ w₂ : ℝ) :
    exampleContactBilayer3D q₁ q₂ w₁ w₂ =
      bilayerBlockMatrix (torusBlock (2 * q₁) (2 * q₂) (w₁ / (4 * w₁ + w₂)))
        ((w₂ / (4 * w₁ + w₂)) • 1)
        (torusBlock (2 * q₁) (2 * q₂) (w₁ / (4 * w₁ + w₂))) := by rfl

/-- Symmetric biadjacency matrix of the 3D toroidal bipartite contact bilayer. -/
noncomputable def biadj3D (q₁ q₂ : ℕ) (w₁ w₂ : ℝ) :
    Matrix (Fin (2 * q₁) × Fin (2 * q₂)) (Fin (2 * q₁) × Fin (2 * q₂)) ℝ :=
  (w₂ / (4 * w₁ + w₂)) • 1 + torusBlock (2 * q₁) (2 * q₂) (w₁ / (4 * w₁ + w₂))

theorem biadj3D_def (q₁ q₂ : ℕ) (w₁ w₂ : ℝ) : biadj3D q₁ q₂ w₁ w₂ =
    (w₂ / (4 * w₁ + w₂)) • 1 + torusBlock (2 * q₁) (2 * q₂) (w₁ / (4 * w₁ + w₂)) := by rfl

@[simp] theorem biadj3D_apply (q₁ q₂ : ℕ) (w₁ w₂ : ℝ) (p r : Fin (2 * q₁) × Fin (2 * q₂)) :
    biadj3D q₁ q₂ w₁ w₂ p r = (if p = r then w₂ / (4 * w₁ + w₂) else 0) +
      torusBlock (2 * q₁) (2 * q₂) (w₁ / (4 * w₁ + w₂)) p r := by
  by_cases h : p = r <;> simp [biadj3D_def, h]

@[simp] theorem isSymm_biadj3D (q₁ q₂ : ℕ) (w₁ w₂ : ℝ) : (biadj3D q₁ q₂ w₁ w₂).IsSymm := by
  rw [biadj3D_def]; exact (Matrix.isSymm_one.smul _).add (isSymm_torusBlock _ _ _)

/-- Checkerboard parity-swapping involution reordering `exampleContactBilayer3D` into its two
bipartition independent sets. -/
def biadjEquiv3D (q₁ q₂ : ℕ) :
    ((Fin (2 * q₁) × Fin (2 * q₂)) ⊕ (Fin (2 * q₁) × Fin (2 * q₂))) ≃
      ((Fin (2 * q₁) × Fin (2 * q₂)) ⊕ (Fin (2 * q₁) × Fin (2 * q₂))) where
  toFun u := Sum.casesOn u
    (fun p ↦ if Even (p.1.val + p.2.val) then Sum.inl p else Sum.inr p)
    (fun p ↦ if Even (p.1.val + p.2.val) then Sum.inr p else Sum.inl p)
  invFun u := Sum.casesOn u
    (fun p ↦ if Even (p.1.val + p.2.val) then Sum.inl p else Sum.inr p)
    (fun p ↦ if Even (p.1.val + p.2.val) then Sum.inr p else Sum.inl p)
  left_inv := by rintro (p | p) <;> by_cases hp : Even (p.1.val + p.2.val) <;> simp [hp]
  right_inv := by rintro (p | p) <;> by_cases hp : Even (p.1.val + p.2.val) <;> simp [hp]

theorem biadjEquiv3D_def (q₁ q₂ : ℕ) : (biadjEquiv3D q₁ q₂ : _ → _) = fun u ↦ Sum.casesOn u
    (fun p ↦ if Even (p.1.val + p.2.val) then Sum.inl p else Sum.inr p)
    (fun p ↦ if Even (p.1.val + p.2.val) then Sum.inr p else Sum.inl p) := by rfl

@[simp] theorem biadjEquiv3D_inl (q₁ q₂ : ℕ) (p : Fin (2 * q₁) × Fin (2 * q₂)) :
    biadjEquiv3D q₁ q₂ (Sum.inl p) =
      if Even (p.1.val + p.2.val) then Sum.inl p else Sum.inr p := by rfl

@[simp] theorem biadjEquiv3D_inr (q₁ q₂ : ℕ) (p : Fin (2 * q₁) × Fin (2 * q₂)) :
    biadjEquiv3D q₁ q₂ (Sum.inr p) =
      if Even (p.1.val + p.2.val) then Sum.inr p else Sum.inl p := by rfl

@[simp] theorem biadjEquiv3D_symm (q₁ q₂ : ℕ) :
    (biadjEquiv3D q₁ q₂).symm = biadjEquiv3D q₁ q₂ := by rfl

private lemma torusBlock_eq_zero_of_same_parity {q₁ q₂ : ℕ} {w : ℝ}
    {p r : Fin (2 * q₁) × Fin (2 * q₂)}
    (hp : Even (p.1.val + p.2.val) ↔ Even (r.1.val + r.2.val)) :
    torusBlock (2 * q₁) (2 * q₂) w p r = 0 := by
  rw [torusBlock_apply]
  have h1 : (if p.2 = r.2 then cycleBlock (2 * q₁) w p.1 r.1 else 0) = 0 := by
    split_ifs with h2 <;> [skip; rfl]
    rw [h2, Nat.even_add, Nat.even_add] at hp; exact cycleBlock_eq_zero_of_same_parity (by tauto)
  have h2 : (if p.1 = r.1 then cycleBlock (2 * q₂) w p.2 r.2 else 0) = 0 := by
    split_ifs with h1' <;> [skip; rfl]
    rw [h1', Nat.even_add, Nat.even_add] at hp; exact cycleBlock_eq_zero_of_same_parity (by tauto)
  rw [h1, h2, add_zero]

/-- Reindexing `exampleContactBilayer3D q₁ q₂ w₁ w₂` by `biadjEquiv3D q₁ q₂` yields
`fromBlocks 0 (biadj3D q₁ q₂ w₁ w₂) (biadj3D q₁ q₂ w₁ w₂) 0`. -/
theorem reindex_biadjEquiv3D_exampleContactBilayer3D (q₁ q₂ : ℕ) (w₁ w₂ : ℝ) :
    Matrix.reindex (biadjEquiv3D q₁ q₂) (biadjEquiv3D q₁ q₂)
      (exampleContactBilayer3D q₁ q₂ w₁ w₂) =
      Matrix.fromBlocks 0 (biadj3D q₁ q₂ w₁ w₂) (biadj3D q₁ q₂ w₁ w₂) 0 := by
  rw [exampleContactBilayer3D_def, biadj3D_def]
  exact reindex_paritySwap_bilayerBlockMatrix (biadjEquiv3D_symm q₁ q₂) (biadjEquiv3D_inl q₁ q₂)
    (biadjEquiv3D_inr q₁ q₂) (fun _ _ ↦ torusBlock_eq_zero_of_same_parity) _

/-- For `2 ≤ q₁`, `2 ≤ q₂`, and `0 < w₁, 0 < w₂`, `biadj3D q₁ q₂ w₁ w₂` has least eigenvalue
`-laminarEigenvalue (polarityFraction 4 1 w₁ w₂) (polarityFraction 4 1 w₁ w₂)`. -/
theorem isLeast_spectrum_biadj3D {q₁ q₂ : ℕ} (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    IsLeast (spectrum ℝ (biadj3D q₁ q₂ w₁ w₂))
      (-laminarEigenvalue (polarityFraction 4 1 w₁ w₂) (polarityFraction 4 1 w₁ w₂)) := by
  have hs : 0 < 4 * w₁ + w₂ := by linarith
  let c := w₁ / (4 * w₁ + w₂)
  have hc_nn : 0 ≤ c := div_nonneg hw₁.le hs.le
  have hlam : -laminarEigenvalue (polarityFraction 4 1 w₁ w₂) (polarityFraction 4 1 w₁ w₂) =
      (w₂ - 4 * w₁) / (4 * w₁ + w₂) := by
    rw [laminarEigenvalue_def, polarityFraction_def]; push_cast; field_simp [hs.ne']; ring
  have htorus_mul (y : Fin (2 * q₁) × Fin (2 * q₂) → ℝ) (i₁ : Fin (2 * q₁)) (i₂ : Fin (2 * q₂)) :
      (torusBlock (2 * q₁) (2 * q₂) c *ᵥ y) (i₁, i₂) =
        (cycleBlock (2 * q₁) c *ᵥ fun k₁ ↦ y (k₁, i₂)) i₁ +
        (cycleBlock (2 * q₂) c *ᵥ fun k₂ ↦ y (i₁, k₂)) i₂ := by
    rw [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product]
    simp_rw [torusBlock_apply, add_mul, Finset.sum_add_distrib]; congr 1
    · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_eq_single i₂] <;> [simp; (intro k₂ _ hk₂; simp [Ne.symm hk₂]);
        (intro hi₂; exact False.elim (hi₂ (Finset.mem_univ i₂)))]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [Finset.sum_eq_single i₁] <;> [simp; (intro k₁ _ hk₁; simp [Ne.symm hk₁]);
        (intro hi₁; exact False.elim (hi₁ (Finset.mem_univ i₁)))]
  rw [hlam]; refine isLeast_spectrum_of_rayleigh ?_ fun y ↦ ?_
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, isRoot_charpoly_iff_exists_mulVec]
    let v : Fin (2 * q₁) × Fin (2 * q₂) → ℝ := fun p ↦ (-1 : ℝ) ^ (p.1.val + p.2.val)
    refine ⟨v, fun h ↦ by simpa [v] using congr_fun h (⟨0, by omega⟩, ⟨0, by omega⟩), ?_⟩
    ext ⟨i₁, i₂⟩
    have hv1 : (fun k₁ ↦ v (k₁, i₂)) = (-1 : ℝ) ^ i₂.val • fun k₁ ↦ (-1 : ℝ) ^ k₁.val := by
      ext k₁; simp [v, pow_add, mul_comm]
    have hv2 : (fun k₂ ↦ v (i₁, k₂)) = (-1 : ℝ) ^ i₁.val • fun k₂ ↦ (-1 : ℝ) ^ k₂.val := by
      ext k₂; simp [v, pow_add]
    rw [biadj3D_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      htorus_mul, hv1, hv2, Matrix.mulVec_smul, Matrix.mulVec_smul,
      cycleBlock_mulVec_altSign hq₁ c, cycleBlock_mulVec_altSign hq₂ c]
    simp only [Pi.smul_apply, smul_eq_mul, v, c, pow_add]; field_simp [hs.ne']; ring
  · have hcyc_nn {m : ℕ} (hm : 3 ≤ m) (f : Fin m → ℝ) :
        0 ≤ f ⬝ᵥ (cycleBlock m c *ᵥ f) + 2 * c * ∑ i, f i ^ 2 := by
      rw [dotProduct_cycleBlock_mulVec hm, show 2 * c * (∑ i, f i * f (finShift m 1 i)) +
          2 * c * ∑ i, f i ^ 2 = c * ∑ i, (f i + f (finShift m 1 i)) ^ 2 by
        rw [sum_add_finShift_sq m 1 f f]; ring]
      exact mul_nonneg hc_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsum1 := Finset.sum_nonneg fun i₂ (_ : i₂ ∈ Finset.univ) ↦
      hcyc_nn (by omega : 3 ≤ 2 * q₁) (fun k₁ ↦ y (k₁, i₂))
    have hsum2 := Finset.sum_nonneg fun i₁ (_ : i₁ ∈ Finset.univ) ↦
      hcyc_nn (by omega : 3 ≤ 2 * q₂) (fun k₂ ↦ y (i₁, k₂))
    simp only [dotProduct] at hsum1 hsum2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_comm (f := fun i₂ i₁ ↦ y (i₁, i₂) ^ 2)] at hsum1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum2
    have hyy : y ⬝ᵥ y = ∑ i₁, ∑ i₂, y (i₁, i₂) ^ 2 := by
      rw [dotProduct, ← Finset.univ_product_univ, Finset.sum_product]; simp [sq]
    have hyBy : y ⬝ᵥ (biadj3D q₁ q₂ w₁ w₂ *ᵥ y) = (w₂ / (4 * w₁ + w₂)) * (y ⬝ᵥ y) +
        ((∑ i₂, ∑ i₁, y (i₁, i₂) * (cycleBlock (2 * q₁) c *ᵥ fun k₁ ↦ y (k₁, i₂)) i₁) +
          ∑ i₁, ∑ i₂, y (i₁, i₂) * (cycleBlock (2 * q₂) c *ᵥ fun k₂ ↦ y (i₁, k₂)) i₂) := by
      rw [biadj3D_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]; congr 1
      rw [dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
        Finset.sum_comm (f := fun i₂ i₁ ↦
          y (i₁, i₂) * (cycleBlock (2 * q₁) c *ᵥ fun k₁ ↦ y (k₁, i₂)) i₁),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i₁ _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i₂ _ ↦ by rw [htorus_mul, mul_add]
    have h4c : (w₂ - 4 * w₁) / (4 * w₁ + w₂) = w₂ / (4 * w₁ + w₂) - 4 * c := by
      dsimp [c]; field_simp [hs.ne']
    rw [hyBy, h4c, hyy]; linarith

/-- General bipartite spectral-gap theorem: if `W` reindexes to `fromBlocks 0 X X 0` with
`lam₂ < 0` and `IsLeast (spectrum ℝ X) (-lam₂)`, then `0 ∈ Ioo lam₂ (-lam₂)`, `spectrum ℝ W`
contains `lam₂` and `-lam₂`, and no eigenvalue of `W` lies in `(lam₂, -lam₂)`. -/
theorem spectral_gap_of_biadj_least {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] {W : Matrix U U ℝ} {X : Matrix V V ℝ} (e : U ≃ V ⊕ V)
    (hreind : Matrix.reindex e e W = Matrix.fromBlocks 0 X X 0) {lam₂ : ℝ} (hlam : lam₂ < 0)
    (hLeast : IsLeast (spectrum ℝ X) (-lam₂)) :
    (0 : ℝ) ∈ Ioo lam₂ (-lam₂) ∧ lam₂ ∈ spectrum ℝ W ∧ -lam₂ ∈ spectrum ℝ W ∧
      ∀ μ ∈ spectrum ℝ W, μ ∉ Ioo lam₂ (-lam₂) := by
  have hspec : spectrum ℝ W = spectrum ℝ X ∪ (Neg.neg '' spectrum ℝ X) := by
    rw [← spectrum_fromBlocks_offDiag_symm X]; ext μ
    simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, ← hreind, Matrix.charpoly_reindex]
  rw [hspec]; refine ⟨⟨hlam, neg_pos.mpr hlam⟩, Or.inr ⟨-lam₂, hLeast.1, neg_neg lam₂⟩,
    Or.inl hLeast.1, fun μ hμ hmem ↦ ?_⟩
  rcases hμ with hX | ⟨ν, hν, rfl⟩
  · linarith [hLeast.2 hX, hmem.2]
  · linarith [hLeast.2 hν, hmem.1]

/-- Origin spectral gap `(lam₂, -lam₂)` for the 2D regular bipartite contact bilayer whenever
`lam₂ < 0` (equivalently `2 * w₁ < w₂`). -/
theorem spectral_gap_exampleContactBilayer {q : ℕ} (hq : 2 ≤ q) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) :
    let lam₂ := laminarEigenvalue (polarityFraction 2 1 w₁ w₂) (polarityFraction 2 1 w₁ w₂)
    (lam₂ < 0 ↔ 2 * w₁ < w₂) ∧
      (lam₂ < 0 → lam₂ ∈ spectrum ℝ (exampleContactBilayer (2 * q) w₁ w₂) ∧
        -lam₂ ∈ spectrum ℝ (exampleContactBilayer (2 * q) w₁ w₂) ∧
        ∀ μ ∈ spectrum ℝ (exampleContactBilayer (2 * q) w₁ w₂), μ ∉ Ioo lam₂ (-lam₂)) := by
  intro lam₂; have hs : 0 < 2 * w₁ + w₂ := by linarith
  have hlam_eq : lam₂ = (2 * w₁ - w₂) / (2 * w₁ + w₂) := by
    dsimp [lam₂]; rw [laminarEigenvalue_def, polarityFraction_def]; push_cast
    field_simp [hs.ne']; ring
  refine ⟨by rw [hlam_eq, div_lt_iff₀ hs]; constructor <;> intro h <;> linarith,
    fun hlt ↦ (spectral_gap_of_biadj_least (biadjEquiv2D q)
      (reindex_biadjEquiv2D_exampleContactBilayer q w₁ w₂) hlt
      (isLeast_spectrum_biadj2D hq hw₁ hw₂)).2⟩

/-- Origin spectral gap `(lam₂, -lam₂)` for the 3D toroidal bipartite contact bilayer whenever
`lam₂ < 0` (equivalently `4 * w₁ < w₂`). -/
theorem spectral_gap_exampleContactBilayer3D {q₁ q₂ : ℕ} (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂)
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    let lam₂ := laminarEigenvalue (polarityFraction 4 1 w₁ w₂) (polarityFraction 4 1 w₁ w₂)
    (lam₂ < 0 ↔ 4 * w₁ < w₂) ∧
      (lam₂ < 0 → lam₂ ∈ spectrum ℝ (exampleContactBilayer3D q₁ q₂ w₁ w₂) ∧
        -lam₂ ∈ spectrum ℝ (exampleContactBilayer3D q₁ q₂ w₁ w₂) ∧
        ∀ μ ∈ spectrum ℝ (exampleContactBilayer3D q₁ q₂ w₁ w₂), μ ∉ Ioo lam₂ (-lam₂)) := by
  intro lam₂; have hs : 0 < 4 * w₁ + w₂ := by linarith
  have hlam_eq : lam₂ = (4 * w₁ - w₂) / (4 * w₁ + w₂) := by
    dsimp [lam₂]; rw [laminarEigenvalue_def, polarityFraction_def]; push_cast
    field_simp [hs.ne']; ring
  refine ⟨by rw [hlam_eq, div_lt_iff₀ hs]; constructor <;> intro h <;> linarith,
    fun hlt ↦ (spectral_gap_of_biadj_least (biadjEquiv3D q₁ q₂)
      (reindex_biadjEquiv3D_exampleContactBilayer3D q₁ q₂ w₁ w₂) hlt
      (isLeast_spectrum_biadj3D hq₁ hq₂ hw₁ hw₂)).2⟩

end Papers.arxiv_2209_06753
