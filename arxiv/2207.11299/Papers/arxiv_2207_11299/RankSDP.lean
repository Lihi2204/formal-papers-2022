module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Dai, Lek-Heng Lim, "Rank-constrained
   Hyperbolic Programming", arXiv:2207.11299, https://arxiv.org/abs/2207.11299. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MotzkinStraus
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2207_11299.MaxCutComplexity

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-Constrained Semidefinite Programming Foundations & Examples (Section 2)

Formalizes the core definitions, PSD rank-`1` factorization, Examples 2.1–2.3, the rank-increment
block embedding, and the $\tilde{r}$/$\phi(m)$ discrete IVT machinery of Section 2 of Zhen Dai and
Lek-Heng Lim, *"Rank-Constrained Hyperbolic Programming"* (`arXiv:2207.11299`):

- **Example 2.1** (`eq:1`): exact equivalence of weighted Max-Cut and rank-`1` SDP.
- **Example 2.2**: exact equivalence of graph clique number $\omega(G)$ (via the Motzkin–Straus
  theorem from `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MotzkinStraus`), simplex QP,
  homogenized QP, and rank-`1` SDP.
- **Example 2.3**: exact equivalence of graph stability number $\alpha(G)$ and rank-`1` SDP.
- **Rank-increment block embedding** (`rankIncrementBlock`) and the **discrete IVT** for
  $\phi(m)$ (`exists_sdpPhi_constants`) used in `RankSDPComplexity.lean` for Theorem 2.1 and
  Corollary 2.2.

## Main declarations

- `Papers.arxiv_2207_11299.IsSDPFeasible`,
  `Papers.arxiv_2207_11299.IsRankSDPFeasible`,
  `Papers.arxiv_2207_11299.IsRankSDPOptimal`.
- `Papers.arxiv_2207_11299.exists_vecMulVec_self_of_posSemidef_rank_le_one`,
  `Papers.arxiv_2207_11299.maxCutSDPWeight`,
  `Papers.arxiv_2207_11299.isLeast_maxCut_rank1_sdp`.
- `Papers.arxiv_2207_11299.cliqueSDPMatrix`,
  `Papers.arxiv_2207_11299.isLeast_clique_rank1_sdp`,
  `Papers.arxiv_2207_11299.stabilitySDPMatrix`,
  `Papers.arxiv_2207_11299.isLeast_stability_rank1_sdp`.
- `Papers.arxiv_2207_11299.padBlockMatrix`,
  `Papers.arxiv_2207_11299.rankIncrementBlock`,
  `Papers.arxiv_2207_11299.sdpRTilde`,
  `Papers.arxiv_2207_11299.sdpPhi`,
  `Papers.arxiv_2207_11299.exists_sdpPhi_constants`.

## Source correspondence

- `main.tex` (Section 2, lines 125–515).
-/

@[expose] public section

namespace Papers.arxiv_2207_11299

open Matrix
open scoped BigOperators

/-! ### Core SDP definitions and PSD rank-1 factorization -/

/-- Feasibility of a standard-form equality-constrained SDP: `X ≽ 0` (which over `ℝ` includes
symmetry `Xᵀ = X`) and `tr(A_i X) = b_i` for all `i : Fin m`. -/
def IsSDPFeasible {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ ∀ i : Fin m, (A i * X).trace = b i

/-- Feasibility of a rank-constrained SDP with rank bound `r`. -/
def IsRankSDPFeasible {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (r : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsSDPFeasible A b X ∧ X.rank ≤ r

/-- Optimality of `X` for a rank-constrained SDP with objective `tr(C X)`. -/
def IsRankSDPOptimal {m n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (r : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsRankSDPFeasible A b r X ∧
    ∀ Y : Matrix (Fin n) (Fin n) ℝ, IsRankSDPFeasible A b r Y → (C * X).trace ≤ (C * Y).trace

/-- Every rank-1 outer product `v vᵀ` is positive semidefinite. -/
theorem posSemidef_vecMulVec_self {n : ℕ} (v : Fin n → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  have h : Matrix.vecMulVec v v = (Matrix.of fun (_ : Fin 1) j ↦ v j)ᵀ *
      (Matrix.of fun (_ : Fin 1) j ↦ v j) := by
    ext i j
    simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Every rank-1 outer product `v vᵀ` has rank at most `1`. -/
theorem rank_vecMulVec_self_le_one {n : ℕ} (v : Fin n → ℝ) :
    (Matrix.vecMulVec v v).rank ≤ 1 := by
  let B : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ v j
  have h : Matrix.vecMulVec v v = Bᵀ * B := by
    ext i j
    simp [B, Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [h]
  exact (Matrix.rank_mul_le_left Bᵀ B).trans (Matrix.rank_le_width Bᵀ)

/-- Trace identity `tr(A (v vᵀ)) = vᵀ A v`. -/
theorem trace_mul_vecMulVec_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (A * Matrix.vecMulVec v v).trace = v ⬝ᵥ (A *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Every real positive semidefinite matrix of rank at most `1` factors as `v vᵀ`. -/
theorem exists_vecMulVec_self_of_posSemidef_rank_le_one {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (hr : X.rank ≤ 1) :
    ∃ v : Fin n → ℝ, X = Matrix.vecMulVec v v := by
  classical
  let hH := hX.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let eig : Fin n → ℝ := hH.eigenvalues
  have hspec : X = U * Matrix.diagonal eig * Uᵀ := by
    simpa [U, eig, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_mul_star_self hH.eigenvectorUnitary)
  have hUt_mul : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_star_mul_self hH.eigenvectorUnitary)
  have hU_unit : IsUnit U := ⟨⟨U, Uᵀ, hU_mul, hUt_mul⟩, rfl⟩
  have hUt_unit : IsUnit Uᵀ := ⟨⟨Uᵀ, U, hUt_mul, hU_mul⟩, rfl⟩
  have hrank_diag : (Matrix.diagonal eig).rank = X.rank := by
    rw [hspec,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hUt_unit),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_unit)]
  have hcard_eq : (Finset.univ.filter fun i : Fin n ↦ eig i ≠ 0).card =
      (Matrix.diagonal eig).rank := by
    rw [Matrix.rank_diagonal]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i ↦ eig i ≠ 0)
    have hne : (Finset.univ.filter fun i : Fin n ↦ eig i ≠ 0).card =
        Fintype.card {i : Fin n // eig i ≠ 0} := (Fintype.card_subtype _).symm
    have hzero : (Finset.univ.filter fun i : Fin n ↦ ¬ eig i ≠ 0).card =
        Fintype.card {i : Fin n // eig i = 0} := by
      rw [Fintype.card_subtype]
      congr 1; ext i; simp
    have huniv : (Finset.univ : Finset (Fin n)).card = n := by simp
    omega
  have hcard : (Finset.univ.filter fun i : Fin n ↦ eig i ≠ 0).card ≤ 1 := by omega
  by_cases h0 : (Finset.univ.filter fun i : Fin n ↦ eig i ≠ 0).card = 0
  · refine ⟨0, ?_⟩
    have heig0 : eig = 0 := by
      ext i
      by_contra hi
      have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ eig j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [Finset.card_eq_zero.mp h0] at hmem
      exact Finset.notMem_empty i hmem
    have hdz : Matrix.diagonal (0 : Fin n → ℝ) = 0 := Matrix.diagonal_zero
    rw [hspec, heig0, hdz, Matrix.mul_zero, Matrix.zero_mul]
    ext i j; simp [Matrix.vecMulVec_apply]
  · have hcard1 : (Finset.univ.filter fun i : Fin n ↦ eig i ≠ 0).card = 1 := by omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
    have heig_pos : 0 ≤ eig i₀ := Matrix.PosSemidef.eigenvalues_nonneg hX i₀
    have heig_other : ∀ j : Fin n, j ≠ i₀ → eig j = 0 := by
      intro j hj
      by_contra hne
      have : j ∈ ({i₀} : Finset (Fin n)) := hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      exact hj (Finset.mem_singleton.mp this)
    refine ⟨fun j ↦ Real.sqrt (eig i₀) * U j i₀, ?_⟩
    rw [hspec]
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, mul_ite, mul_zero]
    rw [Finset.sum_eq_single i₀]
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsq : Real.sqrt (eig i₀) * Real.sqrt (eig i₀) = eig i₀ := Real.mul_self_sqrt heig_pos
      calc U a i₀ * eig i₀ * U b i₀
          = (Real.sqrt (eig i₀) * Real.sqrt (eig i₀)) * (U a i₀ * U b i₀) := by rw [hsq]; ring
        _ = Real.sqrt (eig i₀) * U a i₀ * (Real.sqrt (eig i₀) * U b i₀) := by ring
    · intro k _ hk
      simp [heig_other k hk]
    · intro h; exact absurd (Finset.mem_univ i₀) h

/-! ### Example 2.1: Weighted Max-Cut as a rank-1 SDP (Eq. `eq:1`) -/

/-- The symmetric weight matrix `W` of Example 2.1 (Eq. `eq:1` / line 394):
`W[i, j] = w(i, j) / 4` for `i ≠ j` and `W[i, i] = -∑_{k ≠ i} w(i, k) / 4`. -/
noncomputable def maxCutSDPWeight {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -(∑ k : Fin n, if k = i then 0 else w i k) / 4 else w i j / 4

/-- Entrywise formula for `maxCutSDPWeight w`. -/
theorem maxCutSDPWeight_apply {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    maxCutSDPWeight w i j =
      if i = j then -(∑ k : Fin n, if k = i then 0 else w i k) / 4 else w i j / 4 := rfl

theorem isSymm_maxCutSDPWeight {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm) :
    (maxCutSDPWeight w).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, maxCutSDPWeight, Matrix.of_apply]
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := Ne.symm h
    have hwji : w j i = w i j := congrFun (congrFun hw i) j
    simp [h, hji, hwji]

/-- Every rank-`1` PSD matrix with unit diagonal factors as `x xᵀ` for a sign vector `x`. -/
theorem exists_signVec_of_posSemidef_diag_one_rank_le_one {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (hdiag : ∀ i : Fin n, X i i = 1)
    (hr : X.rank ≤ 1) : ∃ x : Fin n → ℝ, IsSignVec x ∧ X = Matrix.vecMulVec x x := by
  obtain ⟨x, rfl⟩ := exists_vecMulVec_self_of_posSemidef_rank_le_one hX hr
  refine ⟨x, (isSignVec_iff_sq_eq_one (x := x)).mpr fun i ↦ ?_, rfl⟩
  simpa [Matrix.vecMulVec_apply, sq] using hdiag i

/-- Exact trace identity for Example 2.1: `tr(W (x xᵀ)) = -weightedCutVal w (finsetOfSignVec x)`. -/
theorem trace_maxCutSDPWeight_vecMulVec_self {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : w.IsSymm) {x : Fin n → ℝ} (hx : IsSignVec x) :
    (maxCutSDPWeight w * Matrix.vecMulVec x x).trace =
      -weightedCutVal w (finsetOfSignVec x) := by
  rw [trace_mul_vecMulVec_self, ← quarter_sum_offDiag_mul_one_sub_eq_weightedCutVal hw hx]
  have hsq : ∀ i : Fin n, x i * x i = 1 := fun i ↦ by
    have := (isSignVec_iff_sq_eq_one (x := x)).mp hx i
    rwa [sq] at this
  have hrewrite :
      x ⬝ᵥ (maxCutSDPWeight w *ᵥ x) =
      ∑ i : Fin n, ∑ j : Fin n,
        (if i = j then 0 else w i j) * (x i * x j - 1) / 4 := by
    simp only [dotProduct, Matrix.mulVec, maxCutSDPWeight, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit1 :
        (∑ j : Fin n,
          x i * ((if i = j then -(∑ k : Fin n, if k = i then 0 else w i k) / 4 else w i j / 4) *
            x j)) =
        -(∑ k : Fin n, if k = i then 0 else w i k) / 4 +
          ∑ j : Fin n, (if j = i then 0 else w i j / 4 * (x i * x j)) := by
      have hterm : ∀ j : Fin n,
          x i * ((if i = j then -(∑ k : Fin n, if k = i then 0 else w i k) / 4 else w i j / 4) *
            x j) =
          (if j = i then -(∑ k : Fin n, if k = i then 0 else w i k) / 4 else 0) +
            (if j = i then 0 else w i j / 4 * (x i * x j)) := by
        intro j
        by_cases h : j = i
        · subst h
          simp only [↓reduceIte, add_zero]
          calc x j * (-(∑ k : Fin n, if k = j then 0 else w j k) / 4 * x j)
              = -(∑ k : Fin n, if k = j then 0 else w j k) / 4 * (x j * x j) := by ring
            _ = -(∑ k : Fin n, if k = j then 0 else w j k) / 4 := by rw [hsq j, mul_one]
        · have hij : i ≠ j := Ne.symm h
          simp [h, hij]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsplit1]
    have hsplit2 :
        (∑ j : Fin n, (if i = j then 0 else w i j) * (x i * x j - 1) / 4) =
        (∑ j : Fin n, (if j = i then 0 else w i j / 4 * (x i * x j))) -
          (∑ j : Fin n, if j = i then 0 else w i j) / 4 := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : j = i
      · subst h; simp
      · have hij : i ≠ j := Ne.symm h; simp [h, hij]; ring
    rw [hsplit2]; ring
  rw [hrewrite]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Example 2.1 (`eq:1`)**: the minimum of `tr(W X)` over rank-`1` PSD matrices with unit
diagonal equals `-maxWeightedCut w`, attained at `x xᵀ` for any maximum cut. -/
theorem isLeast_maxCut_rank1_sdp {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm) :
    IsLeast
      {v : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ,
        IsRankSDPFeasible
          (fun i : Fin n ↦ Matrix.single i i (1 : ℝ)) (fun _ ↦ (1 : ℝ)) 1 X ∧
        (maxCutSDPWeight w * X).trace = v}
      (-maxWeightedCut w) := by
  have hdiag_iff : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      (∀ i : Fin n, (Matrix.single i i (1 : ℝ) * X).trace = 1) ↔ ∀ i : Fin n, X i i = 1 := by
    intro X
    refine forall_congr' fun i ↦ ?_
    have htr : (Matrix.single i i (1 : ℝ) * X).trace = X i i := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro a _ hai
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [Ne.symm hai]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [htr]
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hS⟩ := exists_weightedCutVal_eq_maxWeightedCut w
    refine ⟨Matrix.vecMulVec (signVecOfFinset S) (signVecOfFinset S), ?_, ?_⟩
    · refine ⟨⟨posSemidef_vecMulVec_self _, (hdiag_iff _).mpr fun i ↦ ?_⟩,
        rank_vecMulVec_self_le_one _⟩
      have hsq := (isSignVec_iff_sq_eq_one (x := signVecOfFinset S)).mp
        (isSignVec_signVecOfFinset S) i
      simpa only [Matrix.vecMulVec_apply, ← sq] using hsq
    · rw [trace_maxCutSDPWeight_vecMulVec_self hw (isSignVec_signVecOfFinset S),
        finsetOfSignVec_signVecOfFinset, hS]
  · rintro v ⟨X, ⟨⟨hpsd, htr⟩, hr⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ :=
      exists_signVec_of_posSemidef_diag_one_rank_le_one hpsd ((hdiag_iff X).mp htr) hr
    rw [trace_maxCutSDPWeight_vecMulVec_self hw hx]
    exact neg_le_neg (weightedCutVal_le_maxWeightedCut w (finsetOfSignVec x))

/-! ### Examples 2.2 & 2.3: Clique number and stability number as rank-1 SDPs -/

/-- The `(n+1) × (n+1)` objective matrix `A` for the clique-number rank-`1` SDP (Example 2.2). -/
def cliqueSDPMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a b ↦
    if ha : a.1 < n then
      if hb : b.1 < n then
        if G.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ then -1 else 0
      else 0
    else 0

theorem isSymm_cliqueSDPMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (cliqueSDPMatrix G).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, cliqueSDPMatrix, Matrix.of_apply]
  by_cases ha : a.1 < n <;> by_cases hb : b.1 < n <;> simp [ha, hb, G.adj_comm]

/-- Feasibility of the rank-`1` SDP for the clique number (Example 2.2). -/
def IsCliqueRankSDPFeasible {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  X.PosSemidef ∧ X.rank ≤ 1 ∧
    (∀ i : Fin n, 0 ≤ X (Fin.castSucc i) (Fin.last n)) ∧
    (∑ i : Fin n, X (Fin.castSucc i) (Fin.last n)) = 1 ∧
    X (Fin.last n) (Fin.last n) = 1

/-- Feasibility of the homogenized QP in Example 2.2. -/
def IsCliqueHomogQPFeasible {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ t * x i) ∧ (∑ i : Fin n, t * x i) = 1 ∧ t ^ 2 = 1

/-- Trace of `cliqueSDPMatrix G * (v vᵀ)` equals `-xᵀ A_G x` where `x_i = v_i`. -/
theorem trace_cliqueSDPMatrix_vecMulVec_self {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin (n + 1) → ℝ) :
    (cliqueSDPMatrix G * Matrix.vecMulVec v v).trace =
      -((fun i : Fin n ↦ v (Fin.castSucc i)) ⬝ᵥ
        G.adjMatrix ℝ *ᵥ (fun i : Fin n ↦ v (Fin.castSucc i))) := by
  rw [trace_mul_vecMulVec_self]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, cliqueSDPMatrix, Matrix.of_apply,
    SimpleGraph.adjMatrix_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
    Fin.eta, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : G.Adj i j <;> simp [h]

/-- **Example 2.2** (homogenized QP $\leftrightarrow$ simplex QP): every feasible homogenized pair
`(x, t)` has `y = t • x` in the standard simplex with identical objective value. -/
theorem cliqueHomogQP_equiv_simplexQP {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x : Fin n → ℝ} {t : ℝ} (h : IsCliqueHomogQPFeasible x t) :
    (∀ i, 0 ≤ t * x i) ∧ (∑ i, t * x i = 1) ∧
      (fun i ↦ t * x i) ⬝ᵥ G.adjMatrix ℝ *ᵥ (fun i ↦ t * x i) = x ⬝ᵥ G.adjMatrix ℝ *ᵥ x := by
  refine ⟨h.1, h.2.1, ?_⟩
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  calc t * x i * (G.adjMatrix ℝ i j * (t * x j))
      = t ^ 2 * (x i * (G.adjMatrix ℝ i j * x j)) := by ring
    _ = x i * (G.adjMatrix ℝ i j * x j) := by rw [h.2.2, one_mul]

/-- **Example 2.2** (clique number as a rank-`1` SDP): for any nonempty finite graph `G`, the
minimum of `tr(A X)` over `IsCliqueRankSDPFeasible` equals `-(1 - 1 / ω(G))`. -/
theorem isLeast_clique_rank1_sdp {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    IsLeast
      {v : ℝ | ∃ X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        IsCliqueRankSDPFeasible X ∧ (cliqueSDPMatrix G * X).trace = v}
      (-(1 - 1 / (G.cliqueNum : ℝ))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy⟩ := (SimpleGraph.isGreatest_quadraticForm_adjMatrix (K := ℝ) G).1
    let v : Fin (n + 1) → ℝ := Fin.snoc (fun i ↦ y.weights i) 1
    refine ⟨Matrix.vecMulVec v v, ?_, ?_⟩
    · refine ⟨posSemidef_vecMulVec_self v, rank_vecMulVec_self_le_one v, ?_, ?_, ?_⟩
      · intro i
        simp [v, Matrix.vecMulVec_apply, y.weights_nonneg i]
      · simp [v, Matrix.vecMulVec_apply, y.total_of_fintype]
      · simp [v, Matrix.vecMulVec_apply]
    · rw [trace_cliqueSDPMatrix_vecMulVec_self]
      simpa [v] using congrArg Neg.neg hy
  · rintro val ⟨X, ⟨hpsd, hr, hnonneg, hsum, hlast⟩, rfl⟩
    obtain ⟨v, rfl⟩ := exists_vecMulVec_self_of_posSemidef_rank_le_one hpsd hr
    let x : Fin n → ℝ := fun i ↦ v (Fin.castSucc i)
    let t : ℝ := v (Fin.last n)
    have hhom : IsCliqueHomogQPFeasible x t := by
      refine ⟨fun i ↦ ?_, ?_, ?_⟩
      · simpa [x, t, Matrix.vecMulVec_apply, mul_comm] using hnonneg i
      · simpa [x, t, Matrix.vecMulVec_apply, mul_comm] using hsum
      · simpa [t, Matrix.vecMulVec_apply, sq] using hlast
    have hsimp := cliqueHomogQP_equiv_simplexQP G hhom
    let y : Convexity.StdSimplex ℝ (Fin n) :=
      ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ t * x i),
        fun i ↦ by simpa using hsimp.1 i,
        by simpa [Finsupp.sum_fintype] using hsimp.2.1⟩
    have hbound := SimpleGraph.quadraticForm_adjMatrix_le_stdSimplex G y
    rw [trace_cliqueSDPMatrix_vecMulVec_self]
    have hEq : (y.weights : Fin n → ℝ) ⬝ᵥ G.adjMatrix ℝ *ᵥ (y.weights : Fin n → ℝ) =
        x ⬝ᵥ G.adjMatrix ℝ *ᵥ x := by
      simpa [y] using hsimp.2.2
    rw [hEq] at hbound
    exact neg_le_neg hbound

/-- The `(n+1) × (n+1)` objective matrix `B` for the stability-number rank-`1` SDP
(Example 2.3), equal to `cliqueSDPMatrix Gᶜ`. -/
def stabilitySDPMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  cliqueSDPMatrix Gᶜ

theorem isSymm_stabilitySDPMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (stabilitySDPMatrix G).IsSymm :=
  isSymm_cliqueSDPMatrix Gᶜ

/-- **Example 2.3** (stability number as a rank-`1` SDP): for any nonempty finite graph `G`, the
minimum of `tr(B X)` over `IsCliqueRankSDPFeasible` equals `-(1 - 1 / α(G))`. -/
theorem isLeast_stability_rank1_sdp {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    IsLeast
      {v : ℝ | ∃ X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        IsCliqueRankSDPFeasible X ∧ (stabilitySDPMatrix G * X).trace = v}
      (-(1 - 1 / (G.indepNum : ℝ))) := by
  have hind : Gᶜ.cliqueNum = G.indepNum := by
    have h := SimpleGraph.indepNum_compl (G := Gᶜ)
    rw [compl_compl] at h
    exact h.symm
  rw [← hind]
  exact isLeast_clique_rank1_sdp hn Gᶜ

/-! ### Rank-increment block embedding for SDP (Section 2.1, Eq. `pfsdp:2`) -/

/-- Zero-padded block matrix `diag(0_{r'}, W)` of size `(r' + n) × (r' + n)`. -/
def padBlockMatrix {r' n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (r' + n)) (Fin (r' + n)) ℝ :=
  Matrix.of fun a b ↦
    if ha : r' ≤ a.1 then
      if hb : r' ≤ b.1 then W ⟨a.1 - r', by omega⟩ ⟨b.1 - r', by omega⟩ else 0
    else 0

/-- Entrywise formula for `padBlockMatrix W`. -/
theorem padBlockMatrix_apply {r' n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (a b : Fin (r' + n)) :
    padBlockMatrix (r' := r') W a b =
      if ha : r' ≤ a.1 then
        if hb : r' ≤ b.1 then W ⟨a.1 - r', by omega⟩ ⟨b.1 - r', by omega⟩ else 0
      else 0 := rfl

/-- Identity-padded block matrix `diag(I_{r'}, X)` of size `(r' + n) × (r' + n)`. -/
def rankIncrementBlock {r' n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (r' + n)) (Fin (r' + n)) ℝ :=
  Matrix.of fun a b ↦
    if ha : r' ≤ a.1 then
      if hb : r' ≤ b.1 then X ⟨a.1 - r', by omega⟩ ⟨b.1 - r', by omega⟩ else 0
    else if a = b then 1 else 0

/-- Entrywise formula for `rankIncrementBlock X`. -/
theorem rankIncrementBlock_apply {r' n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (a b : Fin (r' + n)) :
    rankIncrementBlock (r' := r') X a b =
      if ha : r' ≤ a.1 then
        if hb : r' ≤ b.1 then X ⟨a.1 - r', by omega⟩ ⟨b.1 - r', by omega⟩ else 0
      else if a = b then 1 else 0 := rfl

theorem isSymm_padBlockMatrix {r' n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) :
    (padBlockMatrix (r' := r') W).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, padBlockMatrix, Matrix.of_apply]
  by_cases ha : r' ≤ a.1 <;> by_cases hb : r' ≤ b.1
  · simp only [ha, hb, ↓reduceDIte]
    exact congrFun (congrFun hW _) _
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

theorem trace_padBlockMatrix_rankIncrementBlock {r' n : ℕ}
    (W X : Matrix (Fin n) (Fin n) ℝ) :
    (padBlockMatrix (r' := r') W * rankIncrementBlock (r' := r') X).trace = (W * X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Fin.sum_univ_add]
  have hleft : (∑ a : Fin r', ∑ b : Fin (r' + n),
      padBlockMatrix (r' := r') W (Fin.castAdd n a) b *
        rankIncrementBlock (r' := r') X b (Fin.castAdd n a)) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    simp [padBlockMatrix]
  rw [hleft, zero_add]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fin.sum_univ_add]
  have hmid : (∑ b : Fin r',
      padBlockMatrix (r' := r') W (Fin.natAdd r' a) (Fin.castAdd n b) *
        rankIncrementBlock (r' := r') X (Fin.castAdd n b) (Fin.natAdd r' a)) = 0 := by
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [padBlockMatrix]
  rw [hmid, zero_add]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [padBlockMatrix, rankIncrementBlock]

theorem posSemidef_rankIncrementBlock_iff {r' n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} :
    (rankIncrementBlock (r' := r') X).PosSemidef ↔ X.PosSemidef := by
  have hsym_iff : (rankIncrementBlock (r' := r') X).IsHermitian ↔ X.IsHermitian := by
    constructor
    · intro h
      ext i j
      have := congrFun (congrFun h (Fin.natAdd r' i)) (Fin.natAdd r' j)
      simpa [rankIncrementBlock, Matrix.conjTranspose_apply] using this
    · intro h
      ext a b
      simp only [Matrix.conjTranspose_apply, star_trivial, rankIncrementBlock, Matrix.of_apply]
      by_cases ha : r' ≤ a.1 <;> by_cases hb : r' ≤ b.1
      · simp only [ha, hb, ↓reduceDIte]
        have := congrFun (congrFun h ⟨b.1 - r', by omega⟩) ⟨a.1 - r', by omega⟩
        simpa [Matrix.conjTranspose_apply] using this.symm
      · simp only [ha, hb, ↓reduceDIte, ite_eq_right_iff, one_ne_zero, imp_false]
        rintro rfl; exact hb ha
      · have hne : a ≠ b := by rintro rfl; exact ha hb
        simp [ha, hb, hne]
      · simp only [ha, hb, ↓reduceDIte]; by_cases hab : a = b <;> simp [hab, eq_comm]
  have hquad : ∀ v : Fin (r' + n) → ℝ,
      v ⬝ᵥ (rankIncrementBlock (r' := r') X *ᵥ v) =
        (∑ i : Fin r', v (Fin.castAdd n i) ^ 2) +
        (fun j : Fin n ↦ v (Fin.natAdd r' j)) ⬝ᵥ (X *ᵥ fun j : Fin n ↦ v (Fin.natAdd r' j)) := by
    intro v
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_add]
      have h1 : (∑ j : Fin r', v (Fin.castAdd n i) *
          (rankIncrementBlock (r' := r') X (Fin.castAdd n i) (Fin.castAdd n j) *
            v (Fin.castAdd n j))) = v (Fin.castAdd n i) ^ 2 := by
        rw [Finset.sum_eq_single i]
        · simp [rankIncrementBlock, sq]
        · intro j _ hji
          have hne : Fin.castAdd n i ≠ Fin.castAdd n j := fun h ↦ hji (Fin.castAdd_inj.mp h).symm
          simp [rankIncrementBlock, hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      have h2 : (∑ j : Fin n, v (Fin.castAdd n i) *
          (rankIncrementBlock (r' := r') X (Fin.castAdd n i) (Fin.natAdd r' j) *
            v (Fin.natAdd r' j))) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : Fin.castAdd n i ≠ Fin.natAdd r' j := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [rankIncrementBlock, hne]
      rw [h1, h2, add_zero]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_add]
      have h1 : (∑ j : Fin r', v (Fin.natAdd r' i) *
          (rankIncrementBlock (r' := r') X (Fin.natAdd r' i) (Fin.castAdd n j) *
            v (Fin.castAdd n j))) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [rankIncrementBlock]
      rw [h1, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [rankIncrementBlock]
  constructor
  · intro h
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsym_iff.mp h.isHermitian, fun u ↦ ?_⟩
    let v : Fin (r' + n) → ℝ := fun a ↦ if ha : r' ≤ a.1 then u ⟨a.1 - r', by omega⟩ else 0
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 v
    have hq := hquad v
    have hzero : (∑ i : Fin r', v (Fin.castAdd n i) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [v]
    have hu : (fun j : Fin n ↦ v (Fin.natAdd r' j)) = u := by
      ext j; simp [v]
    rw [hzero, zero_add, hu] at hq
    simp only [star_trivial] at hv ⊢
    linarith
  · intro h
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsym_iff.mpr h.isHermitian, fun v ↦ ?_⟩
    simp only [star_trivial]
    rw [hquad v]
    have h1 : 0 ≤ ∑ i : Fin r', v (Fin.castAdd n i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h2 : 0 ≤ (fun j : Fin n ↦ v (Fin.natAdd r' j)) ⬝ᵥ
        (X *ᵥ fun j : Fin n ↦ v (Fin.natAdd r' j)) := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2
        (fun j : Fin n ↦ v (Fin.natAdd r' j))
    linarith

theorem rank_rankIncrementBlock {r' n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (rankIncrementBlock (r' := r') X).rank = r' + X.rank := by
  let L₁ : (Fin r' → ℝ) →ₗ[ℝ] (Fin (r' + n) → ℝ) :=
    { toFun := fun u a ↦ if ha : a.1 < r' then u ⟨a.1, ha⟩ else 0
      map_add' := fun u v ↦ by ext a; by_cases ha : a.1 < r' <;> simp [ha]
      map_smul' := fun c u ↦ by ext a; by_cases ha : a.1 < r' <;> simp [ha] }
  let L₂ : (Fin n → ℝ) →ₗ[ℝ] (Fin (r' + n) → ℝ) :=
    { toFun := fun v a ↦ if ha : r' ≤ a.1 then v ⟨a.1 - r', by omega⟩ else 0
      map_add' := fun u v ↦ by ext a; by_cases ha : r' ≤ a.1 <;> simp [ha]
      map_smul' := fun c u ↦ by ext a; by_cases ha : r' ≤ a.1 <;> simp [ha] }
  have hL₁_inj : Function.Injective L₁ := fun u v h ↦ by
    ext i; have := congrFun h (Fin.castAdd n i); simpa [L₁] using this
  have hL₂_inj : Function.Injective L₂ := fun u v h ↦ by
    ext i; have := congrFun h (Fin.natAdd r' i); simpa [L₂] using this
  have hmul : ∀ v : Fin (r' + n) → ℝ,
      (rankIncrementBlock (r' := r') X).mulVecLin v =
        L₁ (fun i ↦ v (Fin.castAdd n i)) + L₂ (X.mulVecLin (fun j ↦ v (Fin.natAdd r' j))) := by
    intro v
    ext a
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.add_apply, L₁, L₂,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fin.sum_univ_add]
    by_cases ha : a.1 < r'
    · have ha' : ¬ r' ≤ a.1 := by omega
      simp only [ha, ha', ↓reduceDIte, add_zero]
      have h2 : (∑ j : Fin n, rankIncrementBlock (r' := r') X a (Fin.natAdd r' j) *
          v (Fin.natAdd r' j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : a ≠ Fin.natAdd r' j := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        simp [rankIncrementBlock, ha', hne]
      rw [h2, add_zero, Finset.sum_eq_single ⟨a.1, ha⟩]
      · simp [rankIncrementBlock, ha']
      · intro i _ hia
        have hne : a ≠ Fin.castAdd n i := fun h ↦ hia (Fin.ext (congrArg Fin.val h).symm)
        simp [rankIncrementBlock, ha', hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have ha' : r' ≤ a.1 := by omega
      simp only [ha, ha', ↓reduceDIte, zero_add]
      have h1 : (∑ i : Fin r', rankIncrementBlock (r' := r') X a (Fin.castAdd n i) *
          v (Fin.castAdd n i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [rankIncrementBlock, ha']
      rw [h1, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [rankIncrementBlock, ha']
  have hrange : LinearMap.range (rankIncrementBlock (r' := r') X).mulVecLin =
      Submodule.map L₁ ⊤ ⊔ Submodule.map L₂ (LinearMap.range X.mulVecLin) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [hmul v]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem Submodule.mem_top)
        (Submodule.mem_map_of_mem ⟨_, rfl⟩)
    · refine sup_le ?_ ?_
      · rintro _ ⟨u, -, rfl⟩
        refine ⟨L₁ u, ?_⟩
        rw [hmul (L₁ u)]
        have h1 : (fun i ↦ L₁ u (Fin.castAdd n i)) = u := by ext i; simp [L₁]
        have h2 : (fun j ↦ L₁ u (Fin.natAdd r' j)) = 0 := by ext j; simp [L₁]
        rw [h1, h2, map_zero, map_zero, add_zero]
      · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        refine ⟨L₂ u, ?_⟩
        rw [hmul (L₂ u)]
        have h1 : (fun i ↦ L₂ u (Fin.castAdd n i)) = 0 := by ext i; simp [L₂]
        have h2 : (fun j ↦ L₂ u (Fin.natAdd r' j)) = u := by ext j; simp [L₂]
        rw [h1, h2, map_zero, zero_add]
  have hdisj : Disjoint (Submodule.map L₁ ⊤) (Submodule.map L₂ (LinearMap.range X.mulVecLin)) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨u, -, rfl⟩ ⟨w, -, hw⟩
    have hu : u = 0 := by
      ext i
      have := congrFun hw (Fin.castAdd n i)
      have hlt : ¬ r' ≤ (i : ℕ) := Nat.not_le_of_lt i.2
      simpa [L₁, L₂, hlt] using this.symm
    simp [hu]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.map L₁ ⊤)
    (Submodule.map L₂ (LinearMap.range X.mulVecLin))
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
  rw [Matrix.rank, hrange, hsup,
    ← (Submodule.equivMapOfInjective L₁ hL₁_inj ⊤).finrank_eq,
    ← (Submodule.equivMapOfInjective L₂ hL₂_inj (LinearMap.range X.mulVecLin)).finrank_eq,
    finrank_top, Module.finrank_pi, Fintype.card_fin]
  rfl

/-- Characterization of symmetric matrices satisfying the diagonal-`1` and upper-row-`0` linear
constraints of Eq. `pfsdp:2`: every such matrix is `rankIncrementBlock r' X`. -/
theorem eq_rankIncrementBlock_of_constraints {r' n : ℕ}
    {X' : Matrix (Fin (r' + n)) (Fin (r' + n)) ℝ} (hsym : X'.IsSymm)
    (hdiag : ∀ p : Fin (r' + n), X' p p = 1)
    (hoff : ∀ (i : Fin (r' + n)) (j : Fin (r' + n)), i.1 < r' → i.1 < j.1 → X' i j = 0) :
    X' = rankIncrementBlock (r' := r') (X'.submatrix (Fin.natAdd r') (Fin.natAdd r')) := by
  ext a b
  simp only [rankIncrementBlock, Matrix.of_apply, Matrix.submatrix_apply]
  by_cases ha : r' ≤ a.1
  · by_cases hb : r' ≤ b.1
    · simp only [ha, hb, ↓reduceDIte]
      congr 1 <;> ext <;> simp [Fin.natAdd] <;> omega
    · simp only [ha, hb, ↓reduceDIte]
      have hsym_ab : X' a b = X' b a := congrFun (congrFun hsym b) a
      rw [hsym_ab]
      exact hoff b a (by omega) (by omega)
  · simp only [ha, ↓reduceDIte]
    by_cases hab : a = b
    · subst hab; simp [hdiag a]
    · simp only [hab, ↓reduceIte]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact hoff a b (by omega) hlt
      · have hsym_ab : X' a b = X' b a := congrFun (congrFun hsym b) a
        rw [hsym_ab]
        exact hoff b a (by omega) hgt

/-! ### Section 2.1: Rank-bound function $\tilde{r}$, $\phi(m)$, and discrete IVT -/

/-- Auxiliary non-decreasing envelope $\tilde{r}(m) = \max(\{1\} \cup \{r(i) \mid M \le i \le m\})$
written purely with list `filter`/`all`/`headD` so `ComputableInPolyTime` follows directly from
`fun_prop`. -/
def sdpRTilde (M : ℕ) (r : ℕ → ℕ) (m : ℕ) : ℕ :=
  let vals : List ℕ := 1 :: ((List.range (m + 1)).filter fun i ↦ decide (M ≤ i)).map r
  (vals.filter fun x ↦ vals.all fun y ↦ decide (y ≤ x)).headD 1

/-- Explicit list-maximum formula for `sdpRTilde M r m`. -/
theorem sdpRTilde_apply (M : ℕ) (r : ℕ → ℕ) (m : ℕ) :
    sdpRTilde M r m =
      (let vals : List ℕ := 1 :: ((List.range (m + 1)).filter fun i ↦ decide (M ≤ i)).map r
       (vals.filter fun x ↦ vals.all fun y ↦ decide (y ≤ x)).headD 1) := rfl

private theorem list_max_spec (l : List ℕ) (a₀ : ℕ) :
    let vals := a₀ :: l
    let res := (vals.filter fun x ↦ vals.all fun y ↦ decide (y ≤ x)).headD a₀
    res ∈ vals ∧ ∀ y ∈ vals, y ≤ res := by
  dsimp only
  have hex : ∀ (s : List ℕ), s ≠ [] → ∃ m ∈ s, ∀ y ∈ s, y ≤ m := by
    intro s
    induction s with
    | nil => intro h; exact absurd rfl h
    | cons b t ih =>
      intro _
      cases t with
      | nil => exact ⟨b, List.mem_cons_self, fun y hy ↦ by simp_all⟩
      | cons c u =>
        obtain ⟨m, hm, hle⟩ := ih (List.cons_ne_nil c u)
        by_cases hbm : b ≤ m
        · refine ⟨m, List.mem_cons_of_mem b hm, fun y hy ↦ ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hbm
          · exact hle y hy'
        · refine ⟨b, List.mem_cons_self, fun y hy ↦ ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_rfl
          · exact (hle y hy').trans (le_of_not_ge hbm)
  obtain ⟨m₀, hm₀, hle₀⟩ := hex (a₀ :: l) (List.cons_ne_nil a₀ l)
  have hmem : m₀ ∈ (a₀ :: l).filter fun x ↦ (a₀ :: l).all fun y ↦ decide (y ≤ x) := by
    rw [List.mem_filter, List.all_eq_true]
    exact ⟨hm₀, fun y hy ↦ decide_eq_true (hle₀ y hy)⟩
  cases hfilt : ((a₀ :: l).filter fun x ↦ (a₀ :: l).all fun y ↦ decide (y ≤ x)) with
  | nil => rw [hfilt] at hmem; cases hmem
  | cons hd tl =>
    have hhd : hd ∈ (a₀ :: l).filter fun x ↦ (a₀ :: l).all fun y ↦ decide (y ≤ x) := by
      rw [hfilt]; exact List.mem_cons_self
    rw [List.mem_filter, List.all_eq_true] at hhd
    exact ⟨hhd.1, fun y hy ↦ of_decide_eq_true (hhd.2 y hy)⟩

theorem one_le_sdpRTilde (M : ℕ) (r : ℕ → ℕ) (m : ℕ) : 1 ≤ sdpRTilde M r m :=
  (list_max_spec _ 1).2 1 List.mem_cons_self

theorem le_sdpRTilde (M : ℕ) (r : ℕ → ℕ) {i m : ℕ} (hMi : M ≤ i) (him : i ≤ m) :
    r i ≤ sdpRTilde M r m := by
  apply (list_max_spec _ 1).2
  refine List.mem_cons_of_mem 1 (List.mem_map.mpr ⟨i, ?_, rfl⟩)
  rw [List.mem_filter, List.mem_range]
  exact ⟨by omega, decide_eq_true hMi⟩

theorem sdpRTilde_mono (M : ℕ) (r : ℕ → ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    sdpRTilde M r m₁ ≤ sdpRTilde M r m₂ := by
  have hmem := (list_max_spec
    (((List.range (m₁ + 1)).filter fun i ↦ decide (M ≤ i)).map r) 1).1
  dsimp only [sdpRTilde]
  rcases List.mem_cons.mp hmem with heq | hmap
  · rw [heq]; exact one_le_sdpRTilde M r m₂
  · rcases List.mem_map.mp hmap with ⟨i, hi, heq⟩
    rw [List.mem_filter, List.mem_range] at hi
    rw [← heq]
    exact le_sdpRTilde M r (of_decide_eq_true hi.2) (by omega)

theorem sdpRTilde_eq_one_or_exists (M : ℕ) (r : ℕ → ℕ) (m : ℕ) :
    sdpRTilde M r m = 1 ∨ ∃ t, M ≤ t ∧ t ≤ m ∧ sdpRTilde M r m = r t := by
  have hmem := (list_max_spec
    (((List.range (m + 1)).filter fun i ↦ decide (M ≤ i)).map r) 1).1
  dsimp only [sdpRTilde]
  rcases List.mem_cons.mp hmem with heq | hmap
  · exact Or.inl heq
  · rcases List.mem_map.mp hmap with ⟨t, ht, heq⟩
    rw [List.mem_filter, List.mem_range] at ht
    exact Or.inr ⟨t, of_decide_eq_true ht.2, by omega, heq.symm⟩

/-- The constraint-to-dimension function
`φ(m) = ⌊(m - r̃(m)(r̃(m) + 1)/2) / r̃(m)⌋ + 1` of Theorem 2.1. -/
def sdpPhi (M : ℕ) (r : ℕ → ℕ) (m : ℕ) : ℕ :=
  let rt := sdpRTilde M r m
  (m - rt * (rt + 1) / 2) / rt + 1

/-- Explicit quotient formula for `sdpPhi M r m`. -/
theorem sdpPhi_apply (M : ℕ) (r : ℕ → ℕ) (m : ℕ) :
    sdpPhi M r m =
      (m - sdpRTilde M r m * (sdpRTilde M r m + 1) / 2) / sdpRTilde M r m + 1 := rfl

theorem sdpPhi_le_succ (M : ℕ) (r : ℕ → ℕ) (m : ℕ) : sdpPhi M r m ≤ m + 1 := by
  dsimp only [sdpPhi]
  have h1 : (m - sdpRTilde M r m * (sdpRTilde M r m + 1) / 2) / sdpRTilde M r m ≤
      m - sdpRTilde M r m * (sdpRTilde M r m + 1) / 2 := Nat.div_le_self _ _
  omega

theorem sdpPhi_step_le (M : ℕ) (r : ℕ → ℕ) {m : ℕ}
    (htri : sdpRTilde M r m * (sdpRTilde M r m + 1) / 2 ≤ m) :
    sdpPhi M r (m + 1) ≤ sdpPhi M r m + 1 := by
  dsimp only [sdpPhi]
  set rt₁ := sdpRTilde M r m
  set rt₂ := sdpRTilde M r (m + 1)
  have hrt₁ : 1 ≤ rt₁ := one_le_sdpRTilde M r m
  have hmono : rt₁ ≤ rt₂ := sdpRTilde_mono M r (Nat.le_succ m)
  have htri_mono : rt₁ * (rt₁ + 1) / 2 ≤ rt₂ * (rt₂ + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hmono (Nat.add_le_add_right hmono 1))
  have hnum : m + 1 - rt₂ * (rt₂ + 1) / 2 ≤ m + 1 - rt₁ * (rt₁ + 1) / 2 :=
    Nat.sub_le_sub_left htri_mono (m + 1)
  have hdiv1 : (m + 1 - rt₂ * (rt₂ + 1) / 2) / rt₂ ≤ (m + 1 - rt₁ * (rt₁ + 1) / 2) / rt₁ :=
    (Nat.div_le_div_right hnum).trans (Nat.div_le_div_left hmono (by omega))
  have hnum_eq : m + 1 - rt₁ * (rt₁ + 1) / 2 = (m - rt₁ * (rt₁ + 1) / 2) + 1 := by omega
  have hdiv2 : ((m - rt₁ * (rt₁ + 1) / 2) + 1) / rt₁ ≤
      (m - rt₁ * (rt₁ + 1) / 2) / rt₁ + 1 := by
    have hle : (m - rt₁ * (rt₁ + 1) / 2) + 1 ≤ (m - rt₁ * (rt₁ + 1) / 2) + rt₁ := by omega
    calc ((m - rt₁ * (rt₁ + 1) / 2) + 1) / rt₁
        ≤ ((m - rt₁ * (rt₁ + 1) / 2) + rt₁) / rt₁ := Nat.div_le_div_right hle
      _ = (m - rt₁ * (rt₁ + 1) / 2) / rt₁ + 1 := Nat.add_div_right _ (by omega)
  rw [hnum_eq] at hdiv1
  omega

/-- Discrete intermediate value theorem for `f : ℕ → ℕ` with unit upward steps. -/
theorem exists_eq_of_unit_step {f : ℕ → ℕ} {a b n : ℕ} (hab : a ≤ b)
    (hstep : ∀ m, a ≤ m → m < b → f (m + 1) ≤ f m + 1) (ha : f a ≤ n) (hb : n ≤ f b) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ f m = n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    exact ⟨a, le_rfl, le_rfl, le_antisymm ha (by simpa using hb)⟩
  | succ d ih =>
    by_cases hle : n ≤ f (a + d)
    · obtain ⟨m, h1, h2, h3⟩ := ih (by omega) (fun m hm1 hm2 ↦ hstep m hm1 (by omega)) hle
      exact ⟨m, h1, by omega, h3⟩
    · have hs := hstep (a + d) (by omega) (by omega)
      have hsucc : a + (d + 1) = a + d + 1 := by omega
      rw [hsucc] at hb
      exact ⟨a + (d + 1), by omega, le_rfl, by rw [hsucc]; omega⟩

/-- Key asymptotic lemma for Theorem 2.1: from `r(m) < 2^{1/2 - ε} √m` for `m ≥ M`, there exist
explicit integer constants `M₁ ≥ max M 1`, `K ≥ 1`, `C ≥ M₁ + 1` giving the full `φ(m)` search
and constraint-count bounds for all `n ≥ C`. -/
theorem exists_sdpPhi_constants {r : ℕ → ℕ}
    (hr_bound : ∃ (M : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ m ≥ M, (r m : ℝ) < (2 : ℝ) ^ ((1 / 2 : ℝ) - ε) * Real.sqrt (m : ℝ)) :
    ∃ (M₁ K C : ℕ), 1 ≤ M₁ ∧ 1 ≤ K ∧ M₁ + 1 ≤ C ∧
      (∀ m ≥ M₁, sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1) / 2 ≤ m) ∧
      (∀ n ≥ C, ∃ m, n - 1 ≤ m ∧ m ≤ (K * n) ^ 2 ∧ sdpPhi M₁ r m = n ∧
        M₁ ≤ m ∧ (n - 1) * r m + r m * (r m + 1) / 2 ≤ m) := by
  let M₀ := Classical.choose hr_bound
  let ε₀ := Classical.choose (Classical.choose_spec hr_bound)
  have hε₀ : 0 < ε₀ := (Classical.choose_spec (Classical.choose_spec hr_bound)).1
  have hr₀ : ∀ m ≥ M₀, (r m : ℝ) < (2 : ℝ) ^ ((1 / 2 : ℝ) - ε₀) * Real.sqrt (m : ℝ) :=
    (Classical.choose_spec (Classical.choose_spec hr_bound)).2
  let ε : ℝ := min (1 / 4 : ℝ) ε₀
  have hε_pos : 0 < ε := lt_min (by norm_num) hε₀
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le₀ : ε ≤ ε₀ := min_le_right _ _
  let c : ℝ := (2 : ℝ) ^ ((1 / 2 : ℝ) - ε)
  have hc_gt_one : (1 : ℝ) < c :=
    Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hc_sq : c ^ 2 = (2 : ℝ) ^ (1 - 2 * ε) := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hc_sq_lt_two : c ^ 2 < 2 := by
    rw [hc_sq]
    have h2 : (2 : ℝ) ^ (1 - 2 * ε) < (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
    simpa using h2
  have hc_pos : 0 < c := by linarith
  have hgap_pos : 0 < 1 - c ^ 2 / 2 := by linarith
  let δ : ℝ := (1 - c ^ 2 / 2) / (2 * c)
  have hδ_pos : 0 < δ := div_pos hgap_pos (by positivity)
  have hM₁_exists : ∃ M₁ : ℕ, max M₀ 1 ≤ M₁ ∧
      ∀ m : ℕ, M₁ ≤ m → c / 2 ≤ (1 - c ^ 2 / 2) / 2 * Real.sqrt (m : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((c / (1 - c ^ 2 / 2)) ^ 2)
    refine ⟨max (max M₀ 1) (N + 1), le_max_left _ _, fun m hm ↦ ?_⟩
    have hmN : ((c / (1 - c ^ 2 / 2)) ^ 2 : ℝ) < (m : ℝ) := by
      have : (N : ℝ) < (m : ℝ) := by exact_mod_cast (show N < m by omega)
      linarith
    have hsqrt : c / (1 - c ^ 2 / 2) < Real.sqrt (m : ℝ) := by
      have hnn : 0 ≤ c / (1 - c ^ 2 / 2) := by positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hmN
    have := (div_lt_iff₀ hgap_pos).mp hsqrt
    linarith
  obtain ⟨M₁, hM₁_ge, hM₁_sqrt⟩ := hM₁_exists
  have hM₁_pos : 1 ≤ M₁ := (le_max_right M₀ 1).trans hM₁_ge
  have hM₁_M₀ : M₀ ≤ M₁ := (le_max_left M₀ 1).trans hM₁_ge
  have hrt_bound : ∀ m ≥ M₁, (sdpRTilde M₁ r m : ℝ) < c * Real.sqrt (m : ℝ) := by
    intro m hm
    rcases sdpRTilde_eq_one_or_exists M₁ r m with h1 | ⟨t, ht1, ht2, heq⟩
    · rw [h1]; push_cast
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        simpa using Real.sqrt_le_sqrt hm1
      nlinarith
    · rw [heq]
      have hpow_le : (2 : ℝ) ^ ((1 / 2 : ℝ) - ε₀) ≤ c :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
      have hsqrt_le : Real.sqrt (t : ℝ) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast ht2)
      have hrt := hr₀ t (hM₁_M₀.trans ht1)
      have hsq_nn : 0 ≤ Real.sqrt (t : ℝ) := Real.sqrt_nonneg _
      nlinarith
  have htri_all : ∀ m ≥ M₁, sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1) / 2 ≤ m := by
    intro m hm
    have hrt_lt := hrt_bound m hm
    have hm_pos : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have hsq_eq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos
    have hsq_nn : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
    have hdiv2 : ((sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1) / 2 : ℕ) : ℝ) ≤
        (sdpRTilde M₁ r m : ℝ) * ((sdpRTilde M₁ r m : ℝ) + 1) / 2 := by
      simpa [Nat.cast_mul, Nat.cast_add] using
        (Nat.cast_div_le (m := sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1)) (n := 2) (α := ℝ))
    have hprod : (sdpRTilde M₁ r m : ℝ) * ((sdpRTilde M₁ r m : ℝ) + 1) / 2 ≤
        c ^ 2 / 2 * (m : ℝ) + c / 2 * Real.sqrt (m : ℝ) := by
      have h1 : (sdpRTilde M₁ r m : ℝ) ≤ c * Real.sqrt (m : ℝ) := le_of_lt hrt_lt
      nlinarith [hsq_eq]
    have h2 : c ^ 2 / 2 * (m : ℝ) + c / 2 * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      have := hM₁_sqrt m hm
      nlinarith [hsq_eq, hsq_nn]
    exact_mod_cast (hdiv2.trans hprod).trans h2
  have hphi_lower : ∀ m ≥ M₁, δ * Real.sqrt (m : ℝ) ≤ (sdpPhi M₁ r m : ℝ) := by
    intro m hm
    have hrt_lt := hrt_bound m hm
    have hrt_pos : (0 : ℝ) < (sdpRTilde M₁ r m : ℝ) := by
      exact_mod_cast (show 0 < sdpRTilde M₁ r m by have := one_le_sdpRTilde M₁ r m; omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hsq_eq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hm_pos)
    have hsq_nn : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
    have htri_le_m : sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1) / 2 ≤ m := htri_all m hm
    have htri_real : ((sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1) / 2 : ℕ) : ℝ) ≤
        c ^ 2 / 2 * (m : ℝ) + c / 2 * Real.sqrt (m : ℝ) := by
      have hdiv2 : ((sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1) / 2 : ℕ) : ℝ) ≤
          (sdpRTilde M₁ r m : ℝ) * ((sdpRTilde M₁ r m : ℝ) + 1) / 2 := by
        simpa [Nat.cast_mul, Nat.cast_add] using
          (Nat.cast_div_le (m := sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1)) (n := 2) (α := ℝ))
      have h1 : (sdpRTilde M₁ r m : ℝ) ≤ c * Real.sqrt (m : ℝ) := le_of_lt hrt_lt
      nlinarith [hsq_eq]
    have hnum_ge : (1 - c ^ 2 / 2) / 2 * (m : ℝ) ≤
        ((m - sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1) / 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub htri_le_m]
      have := hM₁_sqrt m hm
      nlinarith [hsq_eq, hsq_nn]
    have hnat_div :
        ((m - sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1) / 2 : ℕ) : ℝ) /
          (sdpRTilde M₁ r m : ℝ) ≤
        (((m - sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1) / 2) / sdpRTilde M₁ r m + 1 : ℕ) : ℝ) := by
      have hrem : (m - sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1) / 2) <
          ((m - sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1) / 2) / sdpRTilde M₁ r m + 1) *
            sdpRTilde M₁ r m := by
        have := Nat.lt_div_mul_add (a := m - sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1) / 2)
          (show 0 < sdpRTilde M₁ r m by have := one_le_sdpRTilde M₁ r m; omega)
        linarith [Nat.add_mul ((m - sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1) / 2) /
          sdpRTilde M₁ r m) 1 (sdpRTilde M₁ r m)]
      have hrem_r : ((m - sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1) / 2 : ℕ) : ℝ) ≤
          (((m - sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1) / 2) / sdpRTilde M₁ r m + 1 : ℕ) : ℝ) *
            (sdpRTilde M₁ r m : ℝ) := by
        exact_mod_cast le_of_lt hrem
      exact (div_le_iff₀ hrt_pos).mpr hrem_r
    have hquot : δ * Real.sqrt (m : ℝ) ≤
        ((m - sdpRTilde M₁ r m * (sdpRTilde M₁ r m + 1) / 2 : ℕ) : ℝ) /
          (sdpRTilde M₁ r m : ℝ) := by
      rw [le_div_iff₀ hrt_pos]
      have hstep1 : δ * Real.sqrt (m : ℝ) * (sdpRTilde M₁ r m : ℝ) ≤
          δ * Real.sqrt (m : ℝ) * (c * Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hrt_lt) (by positivity)
      have hstep2 : δ * Real.sqrt (m : ℝ) * (c * Real.sqrt (m : ℝ)) =
          (1 - c ^ 2 / 2) / 2 * (m : ℝ) := by
        dsimp only [δ]
        have h2c : (2 * c) ≠ 0 := by positivity
        calc (1 - c ^ 2 / 2) / (2 * c) * Real.sqrt (m : ℝ) * (c * Real.sqrt (m : ℝ))
            = (1 - c ^ 2 / 2) / 2 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * (c / c) := by
              field_simp
          _ = (1 - c ^ 2 / 2) / 2 * (m : ℝ) := by rw [hsq_eq, div_self (ne_of_gt hc_pos), mul_one]
      exact (hstep1.trans_eq hstep2).trans hnum_ge
    simpa [sdpPhi] using hquot.trans hnat_div
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / δ)
  let K : ℕ := max 1 K₀
  have hK_pos : 1 ≤ K := le_max_left 1 K₀
  have hK_δ : (1 : ℝ) ≤ δ * (K : ℝ) := by
    have h1 : 1 / δ < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast le_max_right 1 K₀)
    exact le_of_lt (by rwa [div_lt_iff₀ hδ_pos, mul_comm] at h1)
  let C : ℕ := M₁ + 1
  refine ⟨M₁, K, C, hM₁_pos, hK_pos, le_rfl, htri_all, fun n hn ↦ ?_⟩
  have hstart : sdpPhi M₁ r (n - 1) ≤ n := by
    have := sdpPhi_le_succ M₁ r (n - 1)
    omega
  have hKn : n ≤ K * n := Nat.le_mul_of_pos_left n (by omega)
  have hsq : K * n ≤ (K * n) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
  have hKm_ge_M₁ : M₁ ≤ (K * n) ^ 2 := by omega
  have hend : n ≤ sdpPhi M₁ r ((K * n) ^ 2) := by
    have hlo := hphi_lower ((K * n) ^ 2) hKm_ge_M₁
    have hsqrt_sq : Real.sqrt (((K * n) ^ 2 : ℕ) : ℝ) = ((K * n : ℕ) : ℝ) := by
      push_cast
      exact Real.sqrt_sq (by positivity)
    rw [hsqrt_sq, Nat.cast_mul] at hlo
    have hn_r : (n : ℝ) ≤ δ * ((K : ℝ) * (n : ℝ)) := by
      have : (1 : ℝ) * (n : ℝ) ≤ (δ * (K : ℝ)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hK_δ (by positivity)
      linarith
    exact_mod_cast (hn_r.trans hlo)
  have hle_ab : n - 1 ≤ (K * n) ^ 2 := by omega
  obtain ⟨m, hm_lo, hm_hi, hphi_eq⟩ := exists_eq_of_unit_step hle_ab
    (fun m' hm' _ ↦ sdpPhi_step_le M₁ r (htri_all m' (by omega))) hstart hend
  have hm_M₁ : M₁ ≤ m := by omega
  have hcount : (n - 1) * r m + r m * (r m + 1) / 2 ≤ m := by
    set rt := sdpRTilde M₁ r m
    have hrm_le : r m ≤ rt := le_sdpRTilde M₁ r hm_M₁ le_rfl
    have htri_m : rt * (rt + 1) / 2 ≤ m := htri_all m hm_M₁
    have hdiv_eq : (m - rt * (rt + 1) / 2) / rt = n - 1 := by
      dsimp only [sdpPhi] at hphi_eq
      change (m - rt * (rt + 1) / 2) / rt + 1 = n at hphi_eq
      omega
    have hmul_le : (n - 1) * rt ≤ m - rt * (rt + 1) / 2 := by
      rw [← hdiv_eq]
      exact Nat.div_mul_le_self _ _
    have h1 : (n - 1) * r m ≤ (n - 1) * rt := Nat.mul_le_mul_left _ hrm_le
    have h2 : r m * (r m + 1) / 2 ≤ rt * (rt + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hrm_le (Nat.add_le_add_right hrm_le 1))
    omega
  exact ⟨m, hm_lo, hm_hi, hphi_eq, hm_M₁, hcount⟩

end Papers.arxiv_2207_11299
