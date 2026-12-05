module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zamparo, Massimiliano Semeraro,
   "Large deviations for quadratic functionals of stable Gauss–Markov chains and entropy
   production", arXiv:2204.08059, https://arxiv.org/abs/2204.08059, DOI:
   https://doi.org/10.1063/5.0096315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08059.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Hermitian Block Tridiagonal Quasi-Toeplitz Matrices: Norm Bounds and Schur Reduction

This module develops the foundational spectral, operator-norm, and Schur-complement theory of
Hermitian block tridiagonal quasi-Toeplitz (HQT) matrix sequences `{Q_N}` for `arXiv:2204.08059`
under standard Lean axioms:
- Rayleigh quotient bounds, positive-definiteness criteria, Lipschitz continuity of `rayleighMin`,
  Hermiticity of HQT carriers and matrix symbols, and real-to-complex matrix bridges;
- uniform L2 operator-norm bounds for HQT sequences (`lem_norm`, `lem_norm_of_isHQTSeq`);
- Schur-complement reduction of `Q_N` to its bulk Toeplitz matrix `T_N` and boundary matrix `S_N`
  (`lem_primo_part1`, `lem_primo_part2`, `lem_primo`).

## Main declarations

- `Papers.arxiv_2204_08059.posDef_iff_rayleighMin_pos`,
  `Papers.arxiv_2204_08059.continuous_rayleighMin`,
  `Papers.arxiv_2204_08059.posDef_map_ofRealHom_iff`
- `Papers.arxiv_2204_08059.isHermitian_hqtBulk`,
  `Papers.arxiv_2204_08059.isHermitian_hqtMatrix`,
  `Papers.arxiv_2204_08059.isHermitian_hqtBoundary`,
  `Papers.arxiv_2204_08059.isHermitian_hqtSymbol`,
  `Papers.arxiv_2204_08059.isHermitian_symbolMatrix`
- `Papers.arxiv_2204_08059.lem_norm`, `Papers.arxiv_2204_08059.lem_norm_of_isHQTSeq`
- `Papers.arxiv_2204_08059.lem_primo_part1`, `Papers.arxiv_2204_08059.lem_primo_part2`,
  `Papers.arxiv_2204_08059.lem_primo`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`):
  - Section 2.1: Rayleigh quotient properties, Hermiticity of `T_N`, `Q_N`, `S_N`, `F(θ)`, and
    `F_λ(θ)`, and real-to-complex positive-definiteness and determinant bridges.
  - Section 2.1 & Appendix B: `lem_norm`,
    `lem_norm_of_isHQTSeq`.
  - Section 2.1 & Appendix C: `lem_primo_part1`,
    `lem_primo_part2`, `lem_primo`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory Complex Matrix
open scoped ENNReal NNReal RealInnerProductSpace ComplexOrder MatrixOrder

/-! ### 1. Rayleigh Quotient API, Real-to-Complex Bridges, and Hermiticity -/

section RayleighAndBridges

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    inner ℂ x (A.toEuclideanLin y) = star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  rw [← Matrix.toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.ofLp_toEuclideanCLM, dotProduct_comm]

private lemma abs_re_inner_toEuclideanLin_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : EuclideanSpace ℂ ι) :
    open scoped Matrix.Norms.L2Operator in
    |(inner ℂ z (A.toEuclideanLin z)).re| ≤ ‖A‖ * ‖z‖ ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  calc
    |(inner ℂ z (A.toEuclideanLin z)).re|
      ≤ ‖inner ℂ z (A.toEuclideanLin z)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖z‖ * ‖A.toEuclideanLin z‖ := norm_inner_le_norm z (A.toEuclideanLin z)
    _ = ‖z‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A z‖ := by rw [Matrix.toEuclideanCLM_apply]
    _ ≤ ‖z‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖z‖) := by
      gcongr
      exact (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm z
    _ = ‖A‖ * ‖z‖ ^ 2 := by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      ring

private lemma bddBelow_rayleighSet {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    BddBelow ((fun z : EuclideanSpace ℂ ι ↦ (inner ℂ z (A.toEuclideanLin z)).re / ‖z‖ ^ 2) ''
      {z : EuclideanSpace ℂ ι | z ≠ 0}) := by
  open scoped Matrix.Norms.L2Operator in
  refine ⟨-‖A‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hnorm : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  rw [le_div_iff₀ hnorm]
  have habs := abs_re_inner_toEuclideanLin_le A z
  linarith [abs_le.mp habs]

private lemma nonempty_ne_zero_euclidean {ι : Type*} [Nonempty ι] :
    ({z : EuclideanSpace ℂ ι | z ≠ 0}).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨EuclideanSpace.single i 1, ?_⟩
  intro h
  have h1 : (EuclideanSpace.single i (1 : ℂ)).ofLp i = 0 := by simp [h]
  simp at h1

/-- The Rayleigh infimum `rayleighMin A` bounds `Re⟨z, A z⟩ / ‖z‖^2` from below for any nonzero
vector `z`. -/
theorem rayleighMin_le_div_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {z : EuclideanSpace ℂ ι} (hz : z ≠ 0) :
    rayleighMin A ≤ (inner ℂ z (A.toEuclideanLin z)).re / ‖z‖ ^ 2 := by
  rw [rayleighMin_def]
  exact csInf_le (bddBelow_rayleighSet A) ⟨z, hz, rfl⟩

/-- Homogeneous quadratic lower bound `rayleighMin A * ‖z‖^2 ≤ Re⟨z, A z⟩` for all vectors `z`. -/
theorem rayleighMin_mul_norm_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : EuclideanSpace ℂ ι) :
    rayleighMin A * ‖z‖ ^ 2 ≤ (inner ℂ z (A.toEuclideanLin z)).re := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hnorm : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    exact (le_div_iff₀ hnorm).mp (rayleighMin_le_div_norm_sq hz)

/-- Characterization of lower bounds on `rayleighMin A` when the index type is nonempty. -/
theorem le_rayleighMin_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} {t : ℝ} :
    t ≤ rayleighMin A ↔
      ∀ z : EuclideanSpace ℂ ι, t * ‖z‖ ^ 2 ≤ (inner ℂ z (A.toEuclideanLin z)).re := by
  constructor
  · intro ht z
    exact le_trans (mul_le_mul_of_nonneg_right ht (sq_nonneg ‖z‖)) (rayleighMin_mul_norm_sq_le A z)
  · intro h
    rw [rayleighMin_def]
    refine le_csInf ((nonempty_ne_zero_euclidean (ι := ι)).image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hnorm : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    exact (le_div_iff₀ hnorm).mpr (h z)

private lemma isHermitian_im_dotProduct_eq_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
  have h := hA.star_dotProduct_mulVec_comm x x
  rw [RCLike.star_def] at h
  exact Complex.conj_eq_iff_im.mp h

/-- A Hermitian complex matrix on a nonempty finite index type is positive-definite if and only if
its Rayleigh infimum is strictly positive. -/
theorem posDef_iff_rayleighMin_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.PosDef ↔ 0 < rayleighMin A := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    let S : Set (EuclideanSpace ℂ ι) := Metric.sphere 0 1
    have hS_compact : IsCompact S := isCompact_sphere 0 1
    have hS_nonempty : S.Nonempty := by
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨EuclideanSpace.single i 1, by simp [S]⟩
    let g : EuclideanSpace ℂ ι → ℝ := fun z ↦ (inner ℂ z (A.toEuclideanLin z)).re
    have hg_cont : Continuous g := by
      have hclm : (fun z : EuclideanSpace ℂ ι ↦ A.toEuclideanLin z) =
          ⇑(Matrix.toEuclideanCLM (𝕜 := ℂ) A) :=
        funext fun z ↦ (Matrix.toEuclideanCLM_apply A z).symm
      have hcontA : Continuous fun z : EuclideanSpace ℂ ι ↦ A.toEuclideanLin z := by
        rw [hclm]
        exact (Matrix.toEuclideanCLM (𝕜 := ℂ) A).continuous
      exact Complex.continuous_re.comp (continuous_id.inner hcontA)
    obtain ⟨z₀, hz₀S, hz₀min⟩ := hS_compact.exists_isMinOn hS_nonempty hg_cont.continuousOn
    have hz₀_norm : ‖z₀‖ = 1 := by simpa [S] using hz₀S
    have hz₀_ne : z₀.ofLp ≠ 0 := by
      intro h0
      have hz0 : z₀ = 0 := WithLp.ofLp_injective 2 h0
      rw [hz0, norm_zero] at hz₀_norm
      linarith
    have hgz₀_pos : 0 < g z₀ := by
      have hc := (Complex.pos_iff.mp (hpos hz₀_ne)).1
      simpa [g, inner_toEuclideanLin_eq_dotProduct] using hc
    refine lt_of_lt_of_le hgz₀_pos (le_rayleighMin_iff.mpr fun z ↦ ?_)
    rcases eq_or_ne z 0 with rfl | hz
    · simp [g]
    · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let u : EuclideanSpace ℂ ι := ((‖z‖⁻¹ : ℝ) : ℂ) • z
      have huS : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hle : g z₀ ≤ g u := hz₀min huS
      have hgu : g u = g z / ‖z‖ ^ 2 := by
        simp only [g, u, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
        ring
      rw [hgu, le_div_iff₀ (sq_pos_of_pos hnorm_pos)] at hle
      exact hle
  · intro hray
    refine ⟨hA, fun x hx ↦ ?_⟩
    let z : EuclideanSpace ℂ ι := WithLp.toLp 2 x
    have hz : z ≠ 0 := by
      intro h0
      exact hx (by simpa [z] using congr_arg WithLp.ofLp h0)
    have hpos_re : 0 < (star x ⬝ᵥ (A *ᵥ x)).re := by
      have h1 : 0 < rayleighMin A * ‖z‖ ^ 2 :=
        mul_pos hray (sq_pos_of_pos (norm_pos_iff.mpr hz))
      have h2 := rayleighMin_mul_norm_sq_le A z
      have h3 : (inner ℂ z (A.toEuclideanLin z)).re = (star x ⬝ᵥ (A *ᵥ x)).re := by
        rw [inner_toEuclideanLin_eq_dotProduct]
      linarith
    exact Complex.pos_iff.mpr ⟨hpos_re, (isHermitian_im_dotProduct_eq_zero hA x).symm⟩

/-- Lipschitz bound `|rayleighMin A - rayleighMin B| ≤ ‖A - B‖` in L2 operator norm. -/
theorem abs_rayleighMin_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℂ) :
    open scoped Matrix.Norms.L2Operator in
    |rayleighMin A - rayleighMin B| ≤ ‖A - B‖ := by
  open scoped Matrix.Norms.L2Operator in
  have half : ∀ X Y : Matrix ι ι ℂ, rayleighMin X - rayleighMin Y ≤ ‖X - Y‖ := by
    intro X Y
    have hbound : rayleighMin X - ‖X - Y‖ ≤ rayleighMin Y := by
      rw [le_rayleighMin_iff]
      intro z
      have hX := rayleighMin_mul_norm_sq_le X z
      have hdiff := (abs_le.mp (abs_re_inner_toEuclideanLin_le (X - Y) z)).2
      have hlin : (inner ℂ z ((X - Y).toEuclideanLin z)).re =
          (inner ℂ z (X.toEuclideanLin z)).re - (inner ℂ z (Y.toEuclideanLin z)).re := by
        simp [map_sub, inner_sub_right]
      nlinarith
    linarith
  rw [abs_sub_le_iff]
  exact ⟨half A B, by simpa [norm_sub_rev] using half B A⟩

/-- Continuity of `rayleighMin` on `Matrix ι ι ℂ` for nonempty finite `ι`. -/
theorem continuous_rayleighMin {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Continuous (rayleighMin (ι := ι)) := by
  open scoped Matrix.Norms.L2Operator in
  refine Metric.continuous_iff.mpr fun A ε hε ↦ ⟨ε, hε, fun {B} hB ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (abs_rayleighMin_sub_le A B) (by simpa [dist_eq_norm, norm_sub_rev] using hB)

/-- Complexification preserves matrix symmetry/Hermiticity: `(M.map ofRealHom).IsHermitian` holds
if and only if the real matrix `M` is symmetric. -/
theorem isHermitian_map_ofRealHom_iff_isSymm {ι : Type*} {M : Matrix ι ι ℝ} :
    (M.map Complex.ofRealHom).IsHermitian ↔ M.IsSymm := by
  constructor
  · intro h
    ext i j
    have hij := congr_fun₂ h i j
    simpa [conjTranspose_apply] using hij
  · intro h
    ext i j
    have hij : M j i = M i j := congr_fun₂ h i j
    simp [conjTranspose_apply, hij]

/-- Complexification preserves positive-definiteness of real square matrices. -/
theorem posDef_map_ofRealHom_iff {ι : Type*} [Finite ι] {M : Matrix ι ι ℝ} :
    (M.map Complex.ofRealHom).PosDef ↔ M.PosDef := by
  cases nonempty_fintype ι
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hHerm, hpos⟩
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isHermitian_map_ofRealHom_iff_isSymm.mp hHerm), ?_⟩
    intro x hx
    let z : ι → ℂ := fun i ↦ (x i : ℂ)
    have hz : z ≠ 0 := by
      intro h0
      apply hx
      ext i
      exact Complex.ofReal_injective (by simpa [z] using congr_fun h0 i)
    have hc := (Complex.pos_iff.mp (hpos hz)).1
    have hcalc : (star z ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ z)).re = star x ⬝ᵥ (M *ᵥ x) := by
      simp [z, dotProduct, mulVec, Finset.mul_sum]
    linarith
  · rintro ⟨hHerm, hpos⟩
    have hSymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hHerm
    have hHermC : (M.map Complex.ofRealHom).IsHermitian :=
      isHermitian_map_ofRealHom_iff_isSymm.mpr hSymm
    refine ⟨hHermC, fun z hz ↦ ?_⟩
    let x : ι → ℝ := fun i ↦ (z i).re
    let y : ι → ℝ := fun i ↦ (z i).im
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra hnot
      push Not at hnot
      apply hz
      ext i
      exact Complex.ext (by simpa [x] using congr_fun hnot.1 i)
        (by simpa [y] using congr_fun hnot.2 i)
    have hMpsd : M.PosSemidef := (Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, hpos⟩).posSemidef
    have hterm : ∀ i j : ι,
        (star (z i) * ((M i j : ℂ) * z j)).re =
          x i * (M i j * x j) + y i * (M i j * y j) := by
      intro i j
      simp only [x, y, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hre : (star z ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ z)).re =
        star x ⬝ᵥ (M *ᵥ x) + star y ⬝ᵥ (M *ᵥ y) := by
      simp only [dotProduct, mulVec, map_apply, Complex.ofRealHom_eq_coe, Pi.star_apply,
        star_trivial, Finset.mul_sum, Complex.re_sum, hterm, Finset.sum_add_distrib]
    have hx_nonneg : 0 ≤ star x ⬝ᵥ (M *ᵥ x) := hMpsd.dotProduct_mulVec_nonneg x
    have hy_nonneg : 0 ≤ star y ⬝ᵥ (M *ᵥ y) := hMpsd.dotProduct_mulVec_nonneg y
    have hsum_pos : 0 < star x ⬝ᵥ (M *ᵥ x) + star y ⬝ᵥ (M *ᵥ y) := by
      rcases hxy with hx0 | hy0
      · linarith [hpos hx0]
      · linarith [hpos hy0]
    exact Complex.pos_iff.mpr ⟨by linarith, (isHermitian_im_dotProduct_eq_zero hHermC z).symm⟩

/-- Complexification commutes with matrix determinant. -/
theorem det_map_ofRealHom {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (M.map Complex.ofRealHom).det = (M.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom M).symm

/-- Hermiticity of the bulk block-Toeplitz matrix `hqtBulk D E N` when `D` is Hermitian. -/
theorem isHermitian_hqtBulk {d : ℕ} {D : Matrix (Fin d) (Fin d) ℂ} (hD : D.IsHermitian)
    (E : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    (hqtBulk D E N).IsHermitian := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [conjTranspose_apply, hqtBulk_apply]
  by_cases hij : j.1 = i.1
  · simp only [hij, ↓reduceIte]
    exact congr_fun₂ hD a b
  · have hij' : ¬ i.1 = j.1 := fun h ↦ hij h.symm
    simp only [hij, hij', ↓reduceIte]
    by_cases h1 : j.1 + 1 = i.1
    · have h2 : ¬ i.1 + 1 = j.1 := by omega
      simp only [h1, h2, ↓reduceIte, star_star]
    · by_cases h2 : i.1 + 1 = j.1
      · simp only [h1, h2, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte, star_zero]

/-- Hermiticity of the quasi-Toeplitz matrix `hqtMatrix A D B E N` when `A`, `D`, `B` are
Hermitian. -/
theorem isHermitian_hqtMatrix {d : ℕ} {A D B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hB : B.IsHermitian)
    (E : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    (hqtMatrix A D B E N).IsHermitian := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [conjTranspose_apply, hqtMatrix_apply]
  by_cases h0 : j.1 = 0 ∧ i.1 = 0
  · simp only [h0, and_self, ↓reduceIte]
    exact congr_fun₂ hA a b
  · have h0' : ¬ (i.1 = 0 ∧ j.1 = 0) := fun h ↦ h0 ⟨h.2, h.1⟩
    simp only [h0, h0', ↓reduceIte]
    by_cases hN : j.1 = N + 1 ∧ i.1 = N + 1
    · simp only [hN, and_self, ↓reduceIte]
      exact congr_fun₂ hB a b
    · have hN' : ¬ (i.1 = N + 1 ∧ j.1 = N + 1) := fun h ↦ hN ⟨h.2, h.1⟩
      simp only [hN, hN', ↓reduceIte]
      by_cases hij : j.1 = i.1
      · simp only [hij, ↓reduceIte]
        exact congr_fun₂ hD a b
      · have hij' : ¬ i.1 = j.1 := fun h ↦ hij h.symm
        simp only [hij, hij', ↓reduceIte]
        by_cases h1 : j.1 + 1 = i.1
        · have h2 : ¬ i.1 + 1 = j.1 := by omega
          simp only [h1, h2, ↓reduceIte, star_star]
        · by_cases h2 : i.1 + 1 = j.1
          · simp only [h1, h2, ↓reduceIte]
          · simp only [h1, h2, ↓reduceIte, star_zero]

/-- Hermiticity of the boundary Schur-complement matrix `hqtBoundary A D B E N` when `A`, `D`, `B`
are Hermitian. -/
theorem isHermitian_hqtBoundary {d : ℕ} {A D B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hB : B.IsHermitian)
    (E : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    (hqtBoundary A D B E N).IsHermitian := by
  have hTinv : (hqtBulk D E N)⁻¹.IsHermitian := (isHermitian_hqtBulk hD E N).inv
  rw [hqtBoundary_def, Matrix.isHermitian_fromBlocks_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_conjTranspose, hA.eq, hTinv.eq, Matrix.mul_assoc]
  · simp only [conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose, hTinv.eq,
      Matrix.mul_assoc]
  · simp only [conjTranspose_neg, conjTranspose_mul, hTinv.eq, Matrix.mul_assoc]
  · simp only [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_conjTranspose, hB.eq, hTinv.eq, Matrix.mul_assoc]

private lemma star_exp_I_mul_real (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [RCLike.star_def, ← Complex.exp_conj]
  simp

private lemma star_exp_neg_I_mul_real (θ : ℝ) :
    star (Complex.exp (-Complex.I * (θ : ℂ))) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [RCLike.star_def, ← Complex.exp_conj]
  simp

/-- Hermiticity of the HQT symbol `hqtSymbol D E θ` when `D` is Hermitian. -/
theorem isHermitian_hqtSymbol {d : ℕ} {D : Matrix (Fin d) (Fin d) ℂ} (hD : D.IsHermitian)
    (E : Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    (hqtSymbol D E θ).IsHermitian := by
  rw [Matrix.IsHermitian, hqtSymbol_def]
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_conjTranspose, hD.eq,
    star_exp_I_mul_real, star_exp_neg_I_mul_real]
  abel

/-- Hermiticity of the Gauss–Markov spectral symbol `symbolMatrix S U V lam θ` when `U` is
symmetric. -/
theorem isHermitian_symbolMatrix {d : ℕ} {S U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : U.IsSymm) (lam θ : ℝ) :
    (symbolMatrix S U V lam θ).IsHermitian := by
  have hUc : (toComplexMatrix U).IsHermitian := by
    simpa [toComplexMatrix_def] using isHermitian_map_ofRealHom_iff_isSymm.mpr hU
  rw [Matrix.IsHermitian, symbolMatrix_def]
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_one, conjTranspose_add,
    conjTranspose_smul, conjTranspose_conjTranspose, hUc.eq, star_exp_I_mul_real,
    star_exp_neg_I_mul_real, RCLike.star_def, Complex.conj_ofReal]
  noncomm_ring

end RayleighAndBridges

/-! ### 2. Uniform Operator-Norm Bound for HQT Sequences -/

section NormBound

private def blockSlice {m d : ℕ} (z : EuclideanSpace ℂ (Fin m × Fin d)) (i : Fin m) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun a ↦ z.ofLp (i, a)

private lemma sum_norm_sq_blockSlice {m d : ℕ} (z : EuclideanSpace ℂ (Fin m × Fin d)) :
    ∑ i : Fin m, ‖blockSlice z i‖ ^ 2 = ‖z‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, blockSlice]
  exact (Fintype.sum_prod_type fun p : Fin m × Fin d ↦ ‖z.ofLp p‖ ^ 2).symm

private lemma norm_toEuclideanLin_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (u : EuclideanSpace ℂ (Fin d)) :
    open scoped Matrix.Norms.L2Operator in
    ‖M.toEuclideanLin u‖ ≤ ‖M‖ * ‖u‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm u

private lemma blockSlice_hqtMatrix_zero {d N : ℕ} (hN : 1 ≤ N)
    (A D B E : Matrix (Fin d) (Fin d) ℂ) (z : EuclideanSpace ℂ (Fin (N + 2) × Fin d)) :
    blockSlice ((hqtMatrix A D B E N).toEuclideanLin z) 0 =
      A.toEuclideanLin (blockSlice z 0) +
        Eᴴ.toEuclideanLin (blockSlice z ⟨1, by omega⟩) := by
  ext a
  simp only [blockSlice, ← Matrix.toEuclideanCLM_apply, Matrix.ofLp_toEuclideanCLM,
    WithLp.ofLp_add, Pi.add_apply, mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  let i1 : Fin (N + 2) := ⟨1, by omega⟩
  have hsub : ∀ j : Fin (N + 2), j ≠ 0 → j ≠ i1 →
      ∑ b : Fin d, hqtMatrix A D B E N (0, a) (j, b) * z.ofLp (j, b) = 0 := by
    intro j hj0 hj1
    have hj0' : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    have hj1' : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [hqtMatrix_apply]
    simp only [Fin.val_zero]
    split_ifs <;> first | exact zero_mul _ | omega | tauto
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 2)))]
  have hi1_mem : i1 ∈ Finset.univ.erase (0 : Fin (N + 2)) := by
    simp [i1]
  rw [← Finset.add_sum_erase _ _ hi1_mem]
  have hrest : ∑ j ∈ (Finset.univ.erase 0).erase i1,
      ∑ b : Fin d, hqtMatrix A D B E N (0, a) (j, b) * z.ofLp (j, b) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    exact hsub j hj0 hj1
  rw [hrest, add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [hqtMatrix_apply]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hi1_val : i1.1 = 1 := rfl
    rw [hqtMatrix_apply]
    simp only [Fin.val_zero, hi1_val, conjTranspose_apply]
    split_ifs <;> first | rfl | omega | tauto

private lemma blockSlice_hqtMatrix_interior {d N : ℕ}
    (A D B E : Matrix (Fin d) (Fin d) ℂ) (z : EuclideanSpace ℂ (Fin (N + 2) × Fin d))
    (k : Fin N) :
    blockSlice ((hqtMatrix A D B E N).toEuclideanLin z) k.castSucc.succ =
      E.toEuclideanLin (blockSlice z k.castSucc.castSucc) +
        D.toEuclideanLin (blockSlice z k.castSucc.succ) +
        Eᴴ.toEuclideanLin (blockSlice z k.succ.succ) := by
  ext a
  simp only [blockSlice, ← Matrix.toEuclideanCLM_apply, Matrix.ofLp_toEuclideanCLM,
    WithLp.ofLp_add, Pi.add_apply, mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  let j0 : Fin (N + 2) := k.castSucc.castSucc
  let j1 : Fin (N + 2) := k.castSucc.succ
  let j2 : Fin (N + 2) := k.succ.succ
  have hklt : k.1 < N := k.2
  have hj0_val : j0.1 = k.1 := by simp [j0]
  have hj1_val : j1.1 = k.1 + 1 := by simp [j1]
  have hj2_val : j2.1 = k.1 + 2 := by simp [j2]
  have hj01 : j1 ≠ j0 := by simp [j0, j1, Fin.ext_iff]
  have hj02 : j2 ≠ j0 := by simp [j0, j2, Fin.ext_iff]; omega
  have hj12 : j2 ≠ j1 := by simp [j1, j2, Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj01, Finset.mem_univ j1⟩)]
  rw [← Finset.add_sum_erase _ _
    (Finset.mem_erase.mpr ⟨hj12, Finset.mem_erase.mpr ⟨hj02, Finset.mem_univ j2⟩⟩)]
  have hrest : ∑ j ∈ ((Finset.univ.erase j0).erase j1).erase j2,
      ∑ b : Fin d, hqtMatrix A D B E N (j1, a) (j, b) * z.ofLp (j, b) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have h2 : j.1 ≠ k.1 + 2 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have h1 : j.1 ≠ k.1 + 1 :=
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
    have h0 : j.1 ≠ k.1 :=
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp
        (Finset.mem_erase.mp hj).2).2).1 (Fin.ext h)
    rw [hqtMatrix_apply]
    dsimp only
    rw [hj1_val]
    split_ifs <;> first | exact zero_mul _ | omega | tauto
  rw [hrest, add_zero, ← add_assoc]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hqtMatrix_apply]
      dsimp only
      rw [hj1_val, hj0_val]
      split_ifs <;> first | rfl | omega | tauto
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hqtMatrix_apply]
      dsimp only
      rw [hj1_val]
      split_ifs <;> first | rfl | omega | tauto
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hqtMatrix_apply]
    dsimp only
    rw [hj1_val, hj2_val, conjTranspose_apply]
    split_ifs <;> first | rfl | omega | tauto

private lemma blockSlice_hqtMatrix_last {d N : ℕ} (hN : 1 ≤ N)
    (A D B E : Matrix (Fin d) (Fin d) ℂ) (z : EuclideanSpace ℂ (Fin (N + 2) × Fin d)) :
    blockSlice ((hqtMatrix A D B E N).toEuclideanLin z) (Fin.last (N + 1)) =
      E.toEuclideanLin (blockSlice z (Fin.last N).castSucc) +
        B.toEuclideanLin (blockSlice z (Fin.last (N + 1))) := by
  ext a
  simp only [blockSlice, ← Matrix.toEuclideanCLM_apply, Matrix.ofLp_toEuclideanCLM,
    WithLp.ofLp_add, Pi.add_apply, mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  let j0 : Fin (N + 2) := (Fin.last N).castSucc
  let j1 : Fin (N + 2) := Fin.last (N + 1)
  have hj0_val : j0.1 = N := by simp [j0]
  have hj1_val : j1.1 = N + 1 := by simp [j1]
  have hj01 : j1 ≠ j0 := by simp [j0, j1, Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj01, Finset.mem_univ j1⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1,
      ∑ b : Fin d, hqtMatrix A D B E N (j1, a) (j, b) * z.ofLp (j, b) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have h1 : j.1 ≠ N + 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have h0 : j.1 ≠ N :=
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
    rw [hqtMatrix_apply]
    dsimp only
    rw [hj1_val]
    split_ifs <;> first | exact zero_mul _ | omega | tauto
  rw [hrest, add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hqtMatrix_apply]
    dsimp only
    rw [hj1_val, hj0_val]
    split_ifs <;> first | rfl | omega
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hqtMatrix_apply]
    dsimp only
    rw [hj1_val]
    split_ifs <;> first | rfl | omega | tauto

private theorem lem_norm_aux {d : ℕ} (A D B E : Matrix (Fin d) (Fin d) ℂ)
    {N : ℕ} (hN : 1 ≤ N) :
    open scoped Matrix.Norms.L2Operator in
    ‖hqtMatrix A D B E N‖ ≤
      Real.sqrt (2 * ‖A‖ ^ 2 + 3 * ‖D‖ ^ 2 + 2 * ‖B‖ ^ 2 + 6 * ‖E‖ ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  set C := 2 * ‖A‖ ^ 2 + 3 * ‖D‖ ^ 2 + 2 * ‖B‖ ^ 2 + 6 * ‖E‖ ^ 2
  have hC : 0 ≤ C := by positivity
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (𝕜 := ℂ) (hqtMatrix A D B E N)).opNorm_le_bound
    (Real.sqrt_nonneg C) fun z ↦ ?_
  rw [Matrix.toEuclideanCLM_apply]
  set w := (hqtMatrix A D B E N).toEuclideanLin z
  have hsq : ‖w‖ ^ 2 ≤ C * ‖z‖ ^ 2 := by
    let g : Fin (N + 2) → ℝ := fun i ↦ ‖blockSlice z i‖ ^ 2
    have hg_nonneg : ∀ i, 0 ≤ g i := fun i ↦ sq_nonneg _
    have hg_sum : ∑ i : Fin (N + 2), g i = ‖z‖ ^ 2 := sum_norm_sq_blockSlice z
    have hw_sum : ‖w‖ ^ 2 =
        ‖blockSlice w 0‖ ^ 2 +
          (∑ k : Fin N, ‖blockSlice w k.castSucc.succ‖ ^ 2) +
          ‖blockSlice w (Fin.last (N + 1))‖ ^ 2 := by
      rw [← sum_norm_sq_blockSlice w, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp [Fin.succ_last, add_assoc]
    have hE_adj : ‖Eᴴ‖ = ‖E‖ := Matrix.l2_opNorm_conjTranspose E
    have hw0 : ‖blockSlice w 0‖ ^ 2 ≤
        2 * ‖A‖ ^ 2 * g 0 + 2 * ‖E‖ ^ 2 * g (0 : Fin (N + 1)).succ := by
      have heq : (⟨1, by omega⟩ : Fin (N + 2)) = (0 : Fin (N + 1)).succ := rfl
      rw [blockSlice_hqtMatrix_zero hN A D B E z, heq]
      have h1 := norm_add_le (A.toEuclideanLin (blockSlice z 0))
        (Eᴴ.toEuclideanLin (blockSlice z (0 : Fin (N + 1)).succ))
      have h2 := norm_toEuclideanLin_le A (blockSlice z 0)
      have h3 := norm_toEuclideanLin_le Eᴴ (blockSlice z (0 : Fin (N + 1)).succ)
      rw [hE_adj] at h3
      have htot : ‖A.toEuclideanLin (blockSlice z 0) +
          Eᴴ.toEuclideanLin (blockSlice z (0 : Fin (N + 1)).succ)‖ ≤
          ‖A‖ * ‖blockSlice z 0‖ + ‖E‖ * ‖blockSlice z (0 : Fin (N + 1)).succ‖ :=
        h1.trans (add_le_add h2 h3)
      have hsq1 : ‖A.toEuclideanLin (blockSlice z 0) +
          Eᴴ.toEuclideanLin (blockSlice z (0 : Fin (N + 1)).succ)‖ ^ 2 ≤
          (‖A‖ * ‖blockSlice z 0‖ + ‖E‖ * ‖blockSlice z (0 : Fin (N + 1)).succ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htot 2
      dsimp only [g]
      nlinarith [sq_nonneg (‖A‖ * ‖blockSlice z 0‖ -
        ‖E‖ * ‖blockSlice z (0 : Fin (N + 1)).succ‖)]
    have hw_int : ∀ k : Fin N, ‖blockSlice w k.castSucc.succ‖ ^ 2 ≤
        3 * ‖E‖ ^ 2 * g k.castSucc.castSucc +
          3 * ‖D‖ ^ 2 * g k.castSucc.succ +
          3 * ‖E‖ ^ 2 * g k.succ.succ := by
      intro k
      rw [blockSlice_hqtMatrix_interior A D B E z k]
      set u1 := E.toEuclideanLin (blockSlice z k.castSucc.castSucc)
      set u2 := D.toEuclideanLin (blockSlice z k.castSucc.succ)
      set u3 := Eᴴ.toEuclideanLin (blockSlice z k.succ.succ)
      have h1 : ‖u1 + u2 + u3‖ ≤ ‖u1‖ + ‖u2‖ + ‖u3‖ := by
        linarith [norm_add_le (u1 + u2) u3, norm_add_le u1 u2]
      have hb1 := norm_toEuclideanLin_le E (blockSlice z k.castSucc.castSucc)
      have hb2 := norm_toEuclideanLin_le D (blockSlice z k.castSucc.succ)
      have hb3 := norm_toEuclideanLin_le Eᴴ (blockSlice z k.succ.succ)
      rw [hE_adj] at hb3
      set a1 := ‖E‖ * ‖blockSlice z k.castSucc.castSucc‖
      set a2 := ‖D‖ * ‖blockSlice z k.castSucc.succ‖
      set a3 := ‖E‖ * ‖blockSlice z k.succ.succ‖
      have htot : ‖u1 + u2 + u3‖ ≤ a1 + a2 + a3 := by linarith
      have hsq1 : ‖u1 + u2 + u3‖ ^ 2 ≤ (a1 + a2 + a3) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htot 2
      dsimp only [g, a1, a2, a3] at hsq1 ⊢
      nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a2 - a3), sq_nonneg (a3 - a1)]
    have hw_last : ‖blockSlice w (Fin.last (N + 1))‖ ^ 2 ≤
        2 * ‖E‖ ^ 2 * g (Fin.last N).castSucc + 2 * ‖B‖ ^ 2 * g (Fin.last (N + 1)) := by
      rw [blockSlice_hqtMatrix_last hN A D B E z]
      have h1 := norm_add_le (E.toEuclideanLin (blockSlice z (Fin.last N).castSucc))
        (B.toEuclideanLin (blockSlice z (Fin.last (N + 1))))
      have h2 := norm_toEuclideanLin_le E (blockSlice z (Fin.last N).castSucc)
      have h3 := norm_toEuclideanLin_le B (blockSlice z (Fin.last (N + 1)))
      have htot : ‖E.toEuclideanLin (blockSlice z (Fin.last N).castSucc) +
          B.toEuclideanLin (blockSlice z (Fin.last (N + 1)))‖ ≤
          ‖E‖ * ‖blockSlice z (Fin.last N).castSucc‖ +
            ‖B‖ * ‖blockSlice z (Fin.last (N + 1))‖ :=
        h1.trans (add_le_add h2 h3)
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htot 2
      dsimp only [g]
      nlinarith [sq_nonneg (‖E‖ * ‖blockSlice z (Fin.last N).castSucc‖ -
        ‖B‖ * ‖blockSlice z (Fin.last (N + 1))‖)]
    have hsum_int : ∑ k : Fin N, ‖blockSlice w k.castSucc.succ‖ ^ 2 ≤
        3 * ‖E‖ ^ 2 * (∑ k : Fin N, g k.castSucc.castSucc) +
          3 * ‖D‖ ^ 2 * (∑ k : Fin N, g k.castSucc.succ) +
          3 * ‖E‖ ^ 2 * (∑ k : Fin N, g k.succ.succ) := by
      calc
        ∑ k : Fin N, ‖blockSlice w k.castSucc.succ‖ ^ 2
          ≤ ∑ k : Fin N, (3 * ‖E‖ ^ 2 * g k.castSucc.castSucc +
              3 * ‖D‖ ^ 2 * g k.castSucc.succ + 3 * ‖E‖ ^ 2 * g k.succ.succ) :=
            Finset.sum_le_sum fun k _ ↦ hw_int k
        _ = 3 * ‖E‖ ^ 2 * (∑ k : Fin N, g k.castSucc.castSucc) +
              3 * ‖D‖ ^ 2 * (∑ k : Fin N, g k.castSucc.succ) +
              3 * ‖E‖ ^ 2 * (∑ k : Fin N, g k.succ.succ) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
    have hpart_mid : g 0 + (∑ k : Fin N, g k.castSucc.succ) + g (Fin.last (N + 1)) =
        ‖z‖ ^ 2 := by
      rw [← hg_sum, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp [Fin.succ_last, add_assoc]
    have hpart_sub : (∑ k : Fin N, g k.castSucc.castSucc) + g (Fin.last N).castSucc +
        g (Fin.last (N + 1)) = ‖z‖ ^ 2 := by
      rw [← hg_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hpart_sup : g 0 + g (0 : Fin (N + 1)).succ + (∑ k : Fin N, g k.succ.succ) =
        ‖z‖ ^ 2 := by
      rw [← hg_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
      ring
    have hg0_nn := hg_nonneg 0
    have hgl_nn := hg_nonneg (Fin.last (N + 1))
    have hgs1_nn := hg_nonneg (0 : Fin (N + 1)).succ
    have hgsN_nn := hg_nonneg (Fin.last N).castSucc
    have hg_mid_nn : 0 ≤ ∑ k : Fin N, g k.castSucc.succ :=
      Finset.sum_nonneg fun k _ ↦ hg_nonneg _
    dsimp only [C]
    nlinarith [sq_nonneg ‖A‖, sq_nonneg ‖D‖, sq_nonneg ‖B‖, sq_nonneg ‖E‖]
  calc
    ‖w‖ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
    _ ≤ Real.sqrt (C * ‖z‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt C * ‖z‖ := by
      rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg z)]

/-- Uniform L2 operator-norm bound `‖Q_N‖ ≤ √(2‖A‖² + 3‖D‖² + 2‖B‖² + 6‖E‖²)` for a Hermitian
block tridiagonal quasi-Toeplitz matrix `Q_N = hqtMatrix A D B E N` with `N ≥ 1`. -/
theorem lem_norm {d : ℕ} {A D B E : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hB : B.IsHermitian) {N : ℕ} (hN : 1 ≤ N) :
    open scoped Matrix.Norms.L2Operator in
    ‖hqtMatrix A D B E N‖ ≤
      Real.sqrt (2 * ‖A‖ ^ 2 + 3 * ‖D‖ ^ 2 + 2 * ‖B‖ ^ 2 + 6 * ‖E‖ ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  rw [← hA.eq, ← hD.eq, ← hB.eq]
  simpa [Matrix.l2_opNorm_conjTranspose] using lem_norm_aux Aᴴ Dᴴ Bᴴ E hN

/-- Uniform operator-norm bound along any HQT matrix sequence `{Q_N}_{N ≥ 1}`. -/
theorem lem_norm_of_isHQTSeq {d : ℕ}
    {Q : (N : ℕ) → Matrix (Fin (N + 2) × Fin d) (Fin (N + 2) × Fin d) ℂ}
    (hQ : IsHQTSeq Q) :
    open scoped Matrix.Norms.L2Operator in
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N → ‖Q N‖ ≤ M := by
  open scoped Matrix.Norms.L2Operator in
  rw [isHQTSeq_iff] at hQ
  rcases hQ with ⟨A, D, B, E, hA, hD, hB, hQN⟩
  refine ⟨Real.sqrt (2 * ‖A‖ ^ 2 + 3 * ‖D‖ ^ 2 + 2 * ‖B‖ ^ 2 + 6 * ‖E‖ ^ 2),
    Real.sqrt_nonneg _, fun N hN ↦ ?_⟩
  rw [hQN N hN]
  exact lem_norm hA hD hB hN

end NormBound

/-! ### 3. Block Schur-Complement Decomposition of HQT Matrices -/

section SchurDecomposition

private def hqtSplitEquiv (d N : ℕ) :
    (Fin N × Fin d) ⊕ (Fin d ⊕ Fin d) ≃ Fin (N + 2) × Fin d where
  toFun
    | Sum.inl (k, a) => (⟨k.1 + 1, by omega⟩, a)
    | Sum.inr (Sum.inl a) => (⟨0, by omega⟩, a)
    | Sum.inr (Sum.inr a) => (⟨N + 1, by omega⟩, a)
  invFun p :=
    if hp0 : p.1.1 = 0 then Sum.inr (Sum.inl p.2)
    else if hpN : p.1.1 = N + 1 then Sum.inr (Sum.inr p.2)
    else Sum.inl (⟨p.1.1 - 1, by omega⟩, p.2)
  left_inv x := by
    rcases x with ⟨k, a⟩ | (a | a)
    · dsimp only
      split_ifs <;> simp_all
      omega
    · simp
    · dsimp only
      split_ifs <;> simp_all
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, a⟩
    by_cases hi0 : i = 0
    · subst hi0; simp
    · by_cases hiN : i = N + 1
      · subst hiN; simp
      · simp only [hi0, hiN, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff, and_true]
        omega

@[simp]
private lemma hqtSplitEquiv_inl (d N : ℕ) (k : Fin N) (a : Fin d) :
    hqtSplitEquiv d N (Sum.inl (k, a)) = (⟨k.1 + 1, by omega⟩, a) := rfl

@[simp]
private lemma hqtSplitEquiv_inr_inl (d N : ℕ) (a : Fin d) :
    hqtSplitEquiv d N (Sum.inr (Sum.inl a)) = (⟨0, by omega⟩, a) := rfl

@[simp]
private lemma hqtSplitEquiv_inr_inr (d N : ℕ) (a : Fin d) :
    hqtSplitEquiv d N (Sum.inr (Sum.inr a)) = (⟨N + 1, by omega⟩, a) := rfl

private def hqtOffDiagBlock {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    Matrix (Fin N × Fin d) (Fin d ⊕ Fin d) ℂ :=
  Matrix.fromCols (hqtColEmbed d N * E) ((hqtRowEmbed d N)ᴴ * Eᴴ)

private lemma hqtColEmbed_mul_apply {d N : ℕ} (E : Matrix (Fin d) (Fin d) ℂ)
    (k : Fin N) (a b : Fin d) :
    (hqtColEmbed d N * E) (k, a) b = if k.1 = 0 then E a b else 0 := by
  rw [Matrix.mul_apply]
  by_cases hk : k.1 = 0
  · simp [hqtColEmbed_apply, hk]
  · simp [hqtColEmbed_apply, hk]

private lemma hqtRowEmbed_conjTranspose_mul_apply {d N : ℕ} (E : Matrix (Fin d) (Fin d) ℂ)
    (k : Fin N) (a b : Fin d) :
    ((hqtRowEmbed d N)ᴴ * Eᴴ) (k, a) b = if k.1 + 1 = N then (Eᴴ) a b else 0 := by
  rw [Matrix.mul_apply]
  by_cases hk : k.1 + 1 = N
  · simp [conjTranspose_apply, hqtRowEmbed_apply, hk]
  · simp [conjTranspose_apply, hqtRowEmbed_apply, hk]

private lemma hqtMatrix_submatrix_hqtSplitEquiv {d : ℕ}
    (A D B E : Matrix (Fin d) (Fin d) ℂ) {N : ℕ} (hN : 1 ≤ N) :
    (hqtMatrix A D B E N).submatrix (hqtSplitEquiv d N) (hqtSplitEquiv d N) =
      Matrix.fromBlocks (hqtBulk D E N) (hqtOffDiagBlock E N)
        (hqtOffDiagBlock E N)ᴴ (Matrix.fromBlocks A 0 0 B) := by
  refine Matrix.ext fun x y ↦ ?_
  rcases x with ⟨k, a⟩ | (a | a) <;> rcases y with ⟨l, b⟩ | (b | b)
  · have hk : k.1 < N := k.2
    have hl : l.1 < N := l.2
    rw [submatrix_apply, hqtSplitEquiv_inl, hqtSplitEquiv_inl, fromBlocks_apply₁₁,
      hqtBulk_apply, hqtMatrix_apply]
    dsimp only
    split_ifs <;> first | rfl | omega | tauto
  · have hk : k.1 < N := k.2
    rw [submatrix_apply, hqtSplitEquiv_inl, hqtSplitEquiv_inr_inl, fromBlocks_apply₁₂,
      hqtOffDiagBlock, fromCols_apply_inl, hqtColEmbed_mul_apply, hqtMatrix_apply]
    dsimp only
    split_ifs <;> first | rfl | omega | tauto
  · have hk : k.1 < N := k.2
    rw [submatrix_apply, hqtSplitEquiv_inl, hqtSplitEquiv_inr_inr, fromBlocks_apply₁₂,
      hqtOffDiagBlock, fromCols_apply_inr, hqtRowEmbed_conjTranspose_mul_apply, hqtMatrix_apply]
    dsimp only
    split_ifs <;> first | rfl | omega | tauto
  · have hl : l.1 < N := l.2
    rw [submatrix_apply, hqtSplitEquiv_inr_inl, hqtSplitEquiv_inl, fromBlocks_apply₂₁,
      conjTranspose_apply, hqtOffDiagBlock, fromCols_apply_inl, hqtColEmbed_mul_apply,
      hqtMatrix_apply]
    dsimp only
    by_cases hl0 : l.1 = 0
    · simp only [hl0, ↓reduceIte, conjTranspose_apply]
      split_ifs <;> first | rfl | omega | tauto
    · simp only [hl0, ↓reduceIte, star_zero]
      split_ifs <;> first | rfl | omega | tauto
  · simp [submatrix_apply, hqtMatrix_apply]
  · simp [submatrix_apply, hqtMatrix_apply]
    omega
  · have hl : l.1 < N := l.2
    rw [submatrix_apply, hqtSplitEquiv_inr_inr, hqtSplitEquiv_inl, fromBlocks_apply₂₁,
      conjTranspose_apply, hqtOffDiagBlock, fromCols_apply_inr,
      hqtRowEmbed_conjTranspose_mul_apply, hqtMatrix_apply]
    dsimp only
    by_cases hlN : l.1 + 1 = N
    · simp only [hlN, ↓reduceIte, conjTranspose_apply, star_star]
      split_ifs <;> first | rfl | omega
    · simp only [hlN, ↓reduceIte, star_zero]
      split_ifs <;> first | rfl | omega | tauto
  · simp [submatrix_apply, hqtMatrix_apply]
    omega
  · simp [submatrix_apply, hqtMatrix_apply]

private lemma schur_hqtOffDiagBlock_eq_hqtBoundary {d : ℕ}
    (A D B E : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    Matrix.fromBlocks A 0 0 B -
        (hqtOffDiagBlock E N)ᴴ * (hqtBulk D E N)⁻¹ * hqtOffDiagBlock E N =
      hqtBoundary A D B E N := by
  have hconj : (hqtOffDiagBlock E N)ᴴ =
      Matrix.fromRows (Eᴴ * (hqtColEmbed d N)ᴴ) (E * hqtRowEmbed d N) := by
    ext x p
    rcases x with a | a
    · simp only [conjTranspose_apply, hqtOffDiagBlock, fromCols_apply_inl, fromRows_apply_inl,
        ← conjTranspose_mul]
    · simp only [conjTranspose_apply, hqtOffDiagBlock, fromCols_apply_inr, fromRows_apply_inr,
        ← conjTranspose_mul, star_star]
  rw [hconj, Matrix.fromRows_mul, hqtOffDiagBlock, Matrix.fromRows_mul_fromCols, hqtBoundary_def]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> simp [Matrix.mul_assoc, sub_eq_add_neg]

private lemma rayleighMin_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℂ) :
    rayleighMin (M.submatrix e e) = rayleighMin M := by
  by_cases hα : Nonempty α
  · have hβ : Nonempty β := ⟨e hα.some⟩
    refine le_antisymm ?_ ?_
    · rw [le_rayleighMin_iff]
      intro z
      let w : EuclideanSpace ℂ α := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm z
      have hnorm : ‖w‖ = ‖z‖ := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm).norm_map z
      have hinner : inner ℂ w ((M.submatrix e e).toEuclideanLin w) =
          inner ℂ z (M.toEuclideanLin z) := by
        rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
        simp only [w, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
          Equiv.symm_symm, dotProduct, mulVec, submatrix_apply, Pi.star_apply]
        refine Equiv.sum_comp e (fun i ↦ star (z.ofLp i) * ∑ j : α, M i (e j) * z.ofLp (e j))
          |>.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [Equiv.sum_comp e (fun j ↦ M i j * z.ofLp j)]
      have hle := rayleighMin_mul_norm_sq_le (M.submatrix e e) w
      rwa [hnorm, hinner] at hle
    · have heq : M = (M.submatrix e e).submatrix e.symm e.symm := by
        ext i j; simp
      conv_lhs => rw [heq]
      rw [le_rayleighMin_iff]
      intro z
      let w : EuclideanSpace ℂ β := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e z
      have hnorm : ‖w‖ = ‖z‖ := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).norm_map z
      have hinner : inner ℂ w (M.toEuclideanLin w) =
          inner ℂ z ((M.submatrix e e).toEuclideanLin z) := by
        rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
        simp only [w, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
          dotProduct, mulVec, submatrix_apply, Pi.star_apply]
        refine (Equiv.sum_comp e fun i ↦ star (w.ofLp i) * ∑ j : β, M i j * w.ofLp j).symm.trans ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hwi : w.ofLp (e i) = z.ofLp i := by
          simp [w, LinearIsometryEquiv.piLpCongrLeft_apply]
        rw [hwi, ← Equiv.sum_comp e (fun j ↦ M (e i) j * w.ofLp j)]
        refine congr_arg (star (z.ofLp i) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        have hwj : w.ofLp (e j) = z.ofLp j := by
          simp [w, LinearIsometryEquiv.piLpCongrLeft_apply]
        rw [hwj]
      have hle := rayleighMin_mul_norm_sq_le M w
      rw [hnorm, hinner] at hle
      simpa [← heq] using hle
  · have : IsEmpty α := not_nonempty_iff.mp hα
    have : IsEmpty β := e.symm.isEmpty
    have hset1 : {z : EuclideanSpace ℂ α | z ≠ 0} = ∅ := by
      ext z; simp [Subsingleton.elim z 0]
    have hset2 : {z : EuclideanSpace ℂ β | z ≠ 0} = ∅ := by
      ext z; simp [Subsingleton.elim z 0]
    simp [rayleighMin_def, hset1, hset2]

private lemma rayleighMin_eq_zero_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (A : Matrix ι ι ℂ) : rayleighMin A = 0 := by
  have hset : {z : EuclideanSpace ℂ ι | z ≠ 0} = ∅ := by
    ext z; simp [Subsingleton.elim z 0]
  simp [rayleighMin_def, hset]

private lemma schur_fromBlocks_part1 {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Nonempty m₁] [Nonempty m₂]
    {M₁₁ : Matrix m₁ m₁ ℂ} (hM₁₁ : M₁₁.IsHermitian)
    (M₁₂ : Matrix m₁ m₂ ℂ) (M₂₂ : Matrix m₂ m₂ ℂ)
    {q : ℝ} (hq : 0 < q)
    (hM : q ≤ rayleighMin (Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᴴ M₂₂)) :
    q ≤ rayleighMin M₁₁ ∧ IsUnit M₁₁ ∧ q ≤ rayleighMin (M₂₂ - M₁₂ᴴ * M₁₁⁻¹ * M₁₂) := by
  have h11 : q ≤ rayleighMin M₁₁ := by
    rw [le_rayleighMin_iff]
    intro x
    let z : EuclideanSpace ℂ (m₁ ⊕ m₂) := WithLp.toLp 2 (Sum.elim x.ofLp 0)
    have hnorm : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
      simp [z, EuclideanSpace.norm_sq_eq]
    have hinner : inner ℂ z ((Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᴴ M₂₂).toEuclideanLin z) =
        inner ℂ x (M₁₁.toEuclideanLin x) := by
      rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
      simp [z, Matrix.fromBlocks_mulVec, dotProduct]
    have hle := le_trans (mul_le_mul_of_nonneg_right hM (sq_nonneg ‖z‖))
      (rayleighMin_mul_norm_sq_le (Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᴴ M₂₂) z)
    rwa [hnorm, hinner] at hle
  have hpd11 : M₁₁.PosDef := (posDef_iff_rayleighMin_pos hM₁₁).mpr (lt_of_lt_of_le hq h11)
  have hunit11 : IsUnit M₁₁ := hpd11.isUnit
  refine ⟨h11, hunit11, ?_⟩
  let _ : Invertible M₁₁ := hunit11.invertible
  rw [le_rayleighMin_iff]
  intro y
  let t : m₁ → ℂ := -((M₁₁⁻¹ * M₁₂) *ᵥ y.ofLp)
  let z : EuclideanSpace ℂ (m₁ ⊕ m₂) := WithLp.toLp 2 (Sum.elim t y.ofLp)
  have hnorm : ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    simp only [z, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have ht_nn : 0 ≤ ∑ i : m₁, ‖t i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hinner : inner ℂ z ((Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᴴ M₂₂).toEuclideanLin z) =
      inner ℂ y ((M₂₂ - M₁₂ᴴ * M₁₁⁻¹ * M₁₂).toEuclideanLin y) := by
    rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
    have hschur := Matrix.schur_complement_eq₁₁ M₁₂ M₂₂ t y.ofLp hM₁₁
    have ht0 : t + (M₁₁⁻¹ * M₁₂) *ᵥ y.ofLp = 0 := neg_add_cancel _
    simpa [z, dotProduct_mulVec, ht0] using hschur
  have hle1 : q * ‖y‖ ^ 2 ≤ q * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm hq.le
  have hle2 : q * ‖z‖ ^ 2 ≤
      (inner ℂ z ((Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᴴ M₂₂).toEuclideanLin z)).re :=
    le_trans (mul_le_mul_of_nonneg_right hM (sq_nonneg ‖z‖))
      (rayleighMin_mul_norm_sq_le (Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᴴ M₂₂) z)
  rw [hinner] at hle2
  exact le_trans hle1 hle2

private lemma schur_fromBlocks_part2 {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂]
    {M₁₁ : Matrix m₁ m₁ ℂ} (M₁₂ : Matrix m₁ m₂ ℂ) (M₂₂ : Matrix m₂ m₂ ℂ)
    (hM₁₁ : M₁₁.PosDef) (hS : (M₂₂ - M₁₂ᴴ * M₁₁⁻¹ * M₁₂).PosDef) :
    (Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᴴ M₂₂).PosDef ∧
      (Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᴴ M₂₂).det =
        M₁₁.det * (M₂₂ - M₁₂ᴴ * M₁₁⁻¹ * M₁₂).det := by
  let _ : Invertible M₁₁ := hM₁₁.isUnit.invertible
  have hdet : (Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᴴ M₂₂).det =
      M₁₁.det * (M₂₂ - M₁₂ᴴ * M₁₁⁻¹ * M₁₂).det := by
    simpa [invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₁₁ M₁₁ M₁₂ M₁₂ᴴ M₂₂
  have hpsd : (Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᴴ M₂₂).PosSemidef :=
    (hM₁₁.fromBlocks₁₁ M₁₂ M₂₂).mpr hS.posSemidef
  have hdet1 : M₁₁.det ≠ 0 := ne_of_gt hM₁₁.det_pos
  have hdet2 : (M₂₂ - M₁₂ᴴ * M₁₁⁻¹ * M₁₂).det ≠ 0 := ne_of_gt hS.det_pos
  have hpd : (Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᴴ M₂₂).PosDef :=
    hpsd.posDef_iff_det_ne_zero.mpr (by rw [hdet]; exact mul_ne_zero hdet1 hdet2)
  exact ⟨hpd, hdet⟩

/-- First part of the Schur-complement reduction for HQT matrices: if `rayleighMin Q_N ≥ q > 0`
for `N ≥ 1`, then `rayleighMin T_N ≥ q`, `T_N` is invertible, and `rayleighMin S_N ≥ q`. -/
theorem lem_primo_part1 {d : ℕ} {A D B E : Matrix (Fin d) (Fin d) ℂ}
    (hD : D.IsHermitian) {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 0 < q)
    (hQ : q ≤ rayleighMin (hqtMatrix A D B E N)) :
    q ≤ rayleighMin (hqtBulk D E N) ∧
      IsUnit (hqtBulk D E N) ∧
      q ≤ rayleighMin (hqtBoundary A D B E N) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exfalso
    have : IsEmpty (Fin (N + 2) × Fin 0) := ⟨fun p ↦ Fin.elim0 p.2⟩
    have h0 := rayleighMin_eq_zero_of_isEmpty (hqtMatrix A D B E N)
    linarith
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have : Nonempty (Fin N × Fin d) := inferInstance
    have : Nonempty (Fin d ⊕ Fin d) := inferInstance
    have hsub := rayleighMin_submatrix_equiv (hqtSplitEquiv d N) (hqtMatrix A D B E N)
    rw [hqtMatrix_submatrix_hqtSplitEquiv A D B E hN] at hsub
    have hM : q ≤ rayleighMin (Matrix.fromBlocks (hqtBulk D E N) (hqtOffDiagBlock E N)
        (hqtOffDiagBlock E N)ᴴ (Matrix.fromBlocks A 0 0 B)) := by
      linarith
    have hpart := schur_fromBlocks_part1 (isHermitian_hqtBulk hD E N)
      (hqtOffDiagBlock E N) (Matrix.fromBlocks A 0 0 B) hq hM
    rwa [schur_hqtOffDiagBlock_eq_hqtBoundary] at hpart

/-- Second part of the Schur-complement reduction for HQT matrices: if `T_N ≻ 0` and `S_N ≻ 0`
for `N ≥ 1`, then `Q_N ≻ 0` and `ln det Q_N = ln det T_N + ln det S_N`. -/
theorem lem_primo_part2 {d : ℕ} {A D B E : Matrix (Fin d) (Fin d) ℂ}
    {N : ℕ} (hN : 1 ≤ N)
    (hT : (hqtBulk D E N).PosDef) (hS : (hqtBoundary A D B E N).PosDef) :
    (hqtMatrix A D B E N).PosDef ∧
      Real.log (hqtMatrix A D B E N).det.re =
        Real.log (hqtBulk D E N).det.re + Real.log (hqtBoundary A D B E N).det.re := by
  have hS' : (Matrix.fromBlocks A 0 0 B -
      (hqtOffDiagBlock E N)ᴴ * (hqtBulk D E N)⁻¹ * hqtOffDiagBlock E N).PosDef := by
    rwa [schur_hqtOffDiagBlock_eq_hqtBoundary]
  obtain ⟨hpd_blk, hdet_blk⟩ := schur_fromBlocks_part2 (hqtOffDiagBlock E N)
    (Matrix.fromBlocks A 0 0 B) hT hS'
  rw [schur_hqtOffDiagBlock_eq_hqtBoundary] at hdet_blk
  have hpd_sub : ((hqtMatrix A D B E N).submatrix (hqtSplitEquiv d N) (hqtSplitEquiv d N)).PosDef :=
    by rwa [hqtMatrix_submatrix_hqtSplitEquiv A D B E hN]
  have hQ_pd : (hqtMatrix A D B E N).PosDef := by
    have heq : hqtMatrix A D B E N =
        ((hqtMatrix A D B E N).submatrix (hqtSplitEquiv d N) (hqtSplitEquiv d N)).submatrix
          (hqtSplitEquiv d N).symm (hqtSplitEquiv d N).symm := by
      ext p q; simp
    rw [heq]
    exact hpd_sub.submatrix (hqtSplitEquiv d N).symm.injective
  have hdet_eq : (hqtMatrix A D B E N).det =
      (hqtBulk D E N).det * (hqtBoundary A D B E N).det := by
    rw [← Matrix.det_submatrix_equiv_self (hqtSplitEquiv d N) (hqtMatrix A D B E N),
      hqtMatrix_submatrix_hqtSplitEquiv A D B E hN, hdet_blk]
  have hT_det : 0 < (hqtBulk D E N).det.re ∧ 0 = (hqtBulk D E N).det.im :=
    Complex.pos_iff.mp hT.det_pos
  have hS_det : 0 < (hqtBoundary A D B E N).det.re ∧ 0 = (hqtBoundary A D B E N).det.im :=
    Complex.pos_iff.mp hS.det_pos
  have hre_mul : (hqtMatrix A D B E N).det.re =
      (hqtBulk D E N).det.re * (hqtBoundary A D B E N).det.re := by
    rw [hdet_eq, Complex.mul_re, ← hT_det.2, ← hS_det.2, mul_zero, sub_zero]
  refine ⟨hQ_pd, ?_⟩
  rw [hre_mul, Real.log_mul hT_det.1.ne' hS_det.1.ne']

/-- Combined Schur-complement positivity and log-determinant reduction for HQT matrices `Q_N` in
terms of the bulk Toeplitz matrix `T_N` and boundary matrix `S_N`. -/
theorem lem_primo {d : ℕ} {A D B E : Matrix (Fin d) (Fin d) ℂ}
    (hD : D.IsHermitian) {N : ℕ} (hN : 1 ≤ N) :
    (∀ q : ℝ, 0 < q → q ≤ rayleighMin (hqtMatrix A D B E N) →
      q ≤ rayleighMin (hqtBulk D E N) ∧
        IsUnit (hqtBulk D E N) ∧
        q ≤ rayleighMin (hqtBoundary A D B E N)) ∧
    ((hqtBulk D E N).PosDef → (hqtBoundary A D B E N).PosDef →
      (hqtMatrix A D B E N).PosDef ∧
        Real.log (hqtMatrix A D B E N).det.re =
          Real.log (hqtBulk D E N).det.re + Real.log (hqtBoundary A D B E N).det.re) :=
  ⟨fun _ hq hQ ↦ lem_primo_part1 hD hN hq hQ, lem_primo_part2 hN⟩

end SchurDecomposition

end Papers.arxiv_2204_08059
