module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiu-Yen Kao, Braxton Osting, Jackson C.
   Turner, "Flat tori with large Laplacian eigenvalues in dimensions up to eight",
   arXiv:2202.08351 (v1), https://arxiv.org/abs/2202.08351, DOI:
   https://doi.org/10.1137/22m1478823. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2202_08351.Basic
public import Papers.arxiv_2202_08351.CandidateLatticeData
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Degeneracy of Flat Tori, Eigenvalue Asymptotics, and Successive Minima

Section 4.3 of Kao–Osting–Turner: asymptotic degeneracy of the candidate
flat tori $T^\circ_{k,d}$ as $k \to \infty$ for $2 \le d \le 8$, covering:

1. **Normalized Gram matrix eigenvalue asymptotics**: for
   $\widetilde{G}^\circ_{k,d} = (\det G^\circ_{k,d})^{-1/d} G^\circ_{k,d}$ with ascending
   eigenvalues $\mu^k_1 \le \cdots \le \mu^k_d$, Weyl perturbation on the high/low decomposition
   $G^\circ_{k,d} = \kappa(k)^2 H_d + G^\circ_{0,d}$ yields $\mu^k_i \sim c_i k^{2/d}$ for
   $2 \le i \le d$ and $\mu^k_1 \sim c_1 k^{-2(d-1)/d}$, with exponents $p_1 = -(d - 1)$ and
   $p_2 = \cdots = p_d = 1$ summing to $0$.
2. **Exact successive minima of the dual candidate lattice**: for all $k \ge 1$ and $1 \le d \le 8$,
   $\gamma_1((B^\circ_{k,d})^{-T}) = 2\sqrt{2}$ (attained at $(0, \dots, 0, 1)$), and for
   $2 \le d \le 8$ and $2 \le i \le d$, $\gamma_i((B^\circ_{k,d})^{-T}) = \sqrt{2}\,\kappa(k)$.
3. **Primal shortest vector, transference, and unit-volume scaling**: the transference bound
   $1 \le \gamma_1(B)\,\gamma_d(B^{-T})$, exact cofactor identity
   $(G^\circ_{k,d})^{-1}_{0,0} = \det G^\circ_{k,d-1} / \det G^\circ_{k,d}$ giving
   $\gamma_1(B^\circ_{k,d}) = \Theta(k^{-1})$, and unit-volume scaling
   $\alpha_{k,d} = |\det B^\circ_{k,d}|^{-1/d} = (\det G^\circ_{k,d})^{1/(2d)} =
   \Theta(k^{(d-1)/d})$ yielding $\mathrm{vol}(\alpha_{k,d} T^\circ_{k,d}) = 1$ and
   $\gamma_1(\alpha_{k,d} B^\circ_{k,d}) = \Theta(k^{-1/d})$.

## Main declarations

- **Normalized Gram eigenvalues**: `Papers.arxiv_2202_08351.normCandGram`, `normCandGram_def`,
  `normCandGram_isHermitian`, `normCandGram_posDef`, `det_normCandGram`, `normCandGramEig`,
  `normCandGramEig_def`, `monotone_normCandGramEig`, `normCandGramEig_pos`,
  `prod_normCandGramEig`, `candGramHi`, `candGramHi_def`, `candGram_eq_add_candGramHi`,
  `rescaledCandGram`, `tendsto_rescaledCandGram_eigenvalues₀`, `candDetLeadConst`,
  `tendsto_det_candGram_div_kappa_pow`, `tendsto_normCandGramEig_pos`,
  `tendsto_normCandGramEig_zero`, `isTheta_normCandGramEig_pos`, `isTheta_normCandGramEig_zero`,
  `tendsto_normCandGramEig_zero_nhds_zero`, `tendsto_normCandGramEig_pos_atTop`,
  `sum_degeneracyExponents_eq_zero`.
- **Dual successive minima**: `norm_candDual_lastBasisVec`, `successiveMin_zero_candDual`,
  `successiveMin_pos_candDual`.
- **Primal shortest vector & unit-volume scaling**: `one_le_successiveMin_zero_mul_last_dual`,
  `candBasis_transpose_mul_self`, `candGram_inv_zero_zero`, `successiveMin_zero_candBasis_ge`,
  `successiveMin_zero_candBasis_le`, `isTheta_successiveMin_zero_candBasis`, `unitVolScale`,
  `unitVolScale_def`, `unitVolScale_eq_det_candGram`, `unitVolScale_pos`,
  `unitVolScale_smul_candBasis_det_ne_zero`, `riemannianTotalVolume_unitVolScale_candBasis`,
  `isTheta_unitVolScale`, `successiveMin_smul_euclideanColLattice`,
  `isTheta_successiveMin_zero_unitVolScale_candBasis`.

## Source correspondence

- `main.tex`: all declarations above,
  proved under standard Lean axioms.
-/

public section

open Filter Matrix MeasureTheory Topology UnitAddTorus
open scoped Asymptotics Real InnerProductSpace ComplexOrder Pointwise

namespace Papers.arxiv_2202_08351

section NormalizedGramEigenvalues

/-- Unit-determinant normalized candidate Gram matrix
$(\det G^\circ_{k,d})^{-1/d} G^\circ_{k,d}$. -/
noncomputable def normCandGram (k d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (candGram k d).det ^ (-(1 : ℝ) / d) • candGram k d

/-- Definitional unfolding of `normCandGram`. -/
theorem normCandGram_def (k d : ℕ) :
    normCandGram k d = (candGram k d).det ^ (-(1 : ℝ) / d) • candGram k d := by rfl

/-- `normCandGram k d` is symmetric for all `k, d`. -/
theorem isSymm_normCandGram (k d : ℕ) : (normCandGram k d).IsSymm := by
  rw [normCandGram_def]; exact (isSymm_candGram k d).smul _

/-- `normCandGram k d` is Hermitian for all `k, d`. -/
theorem normCandGram_isHermitian (k d : ℕ) : (normCandGram k d).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_normCandGram k d)

/-- `normCandGram k d` is positive definite for `1 ≤ k` and `1 ≤ d ≤ 8`. -/
theorem normCandGram_posDef {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    (normCandGram k d).PosDef := by
  rw [normCandGram_def]
  exact (candGram_posDef hk hd1 hd8).smul
    (Real.rpow_pos_of_pos (det_candGram_pos hk hd1 hd8) _)

/-- The normalized candidate Gram matrix has determinant `1` for `1 ≤ k`, `1 ≤ d ≤ 8`. -/
theorem det_normCandGram {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    (normCandGram k d).det = 1 := by
  have hpos : 0 < (candGram k d).det := det_candGram_pos hk hd1 hd8
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [normCandGram_def, Matrix.det_smul, Fintype.card_fin, ← Real.rpow_natCast,
    ← Real.rpow_mul hpos.le, show (-(1 : ℝ) / d) * d = -1 by field_simp [hdne],
    Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne']

/-- Ascending eigenvalues $\mu^k_1 \le \cdots \le \mu^k_d$ of `normCandGram k d`. -/
noncomputable def normCandGramEig (k d : ℕ) (i : Fin d) : ℝ :=
  (normCandGram_isHermitian k d).eigenvalues₀ (Fin.rev (i.cast (Fintype.card_fin d).symm))

/-- Definitional unfolding of `normCandGramEig`. -/
theorem normCandGramEig_def (k d : ℕ) (i : Fin d) :
    normCandGramEig k d i =
      (normCandGram_isHermitian k d).eigenvalues₀
        (Fin.rev (i.cast (Fintype.card_fin d).symm)) := by rfl

/-- The eigenvalues `normCandGramEig k d` are listed in nondecreasing order. -/
theorem monotone_normCandGramEig (k d : ℕ) : Monotone (normCandGramEig k d) := fun i j hij ↦ by
  rw [normCandGramEig_def, normCandGramEig_def]
  exact (normCandGram_isHermitian k d).eigenvalues₀_antitone
    (Fin.rev_le_rev.mpr (by simpa using hij))

private lemma eigenvalues₀_smul_of_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (hcA : (c • A).IsHermitian)
    (j : Fin (Fintype.card (Fin d))) :
    hcA.eigenvalues₀ j = c * hA.eigenvalues₀ j := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hcA
  have hsymA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) :=
    finrank_euclideanSpace
  let b := hsymA.eigenvectorBasis hfin
  have hanti : Antitone (fun i ↦ c * hA.eigenvalues₀ i) :=
    fun i₁ i₂ hle ↦ mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hle) hc
  have hvec : ∀ i : Fin (Fintype.card (Fin d)),
      (c • A).toEuclideanLin (b i) = (c * hA.eigenvalues₀ i) • b i := fun i ↦ by
    have hspec : A.toEuclideanLin (b i) = hA.eigenvalues₀ i • b i :=
      hsymA.apply_eigenvectorBasis hfin i
    calc (c • A).toEuclideanLin (b i)
        = (c • A.toEuclideanLin) (b i) := by rw [map_smul]
      _ = c • A.toEuclideanLin (b i) := LinearMap.smul_apply c A.toEuclideanLin (b i)
      _ = c • (hA.eigenvalues₀ i • b i) := by rw [hspec]
      _ = (c * hA.eigenvalues₀ i) • b i := smul_smul c (hA.eigenvalues₀ i) (b i)
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hsym hfin b hanti hvec) j

/-- Every eigenvalue of `normCandGram k d` is strictly positive for `1 ≤ k`, `1 ≤ d ≤ 8`. -/
theorem normCandGramEig_pos {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) (i : Fin d) :
    0 < normCandGramEig k d i := by
  rw [normCandGramEig_def]
  have hpd := normCandGram_posDef hk hd1 hd8
  have h := hpd.eigenvalues_pos
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
      (Fin.rev (i.cast (Fintype.card_fin d).symm)))
  rwa [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] at h

/-- Product of normalized Gram eigenvalues equals `1` for `1 ≤ k`, `1 ≤ d ≤ 8`. -/
theorem prod_normCandGramEig {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    ∏ i : Fin d, normCandGramEig k d i = 1 := by
  have hdet := (normCandGram_isHermitian k d).det_eq_prod_eigenvalues
  rw [det_normCandGram hk hd1 hd8] at hdet
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  let e1 : Fin d ≃ Fin (Fintype.card (Fin d)) :=
    (Fin.castOrderIso hcard.symm).toEquiv.trans Fin.revPerm
  let e2 : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  have hprod : ∏ i : Fin d, normCandGramEig k d i =
      ∏ j : Fin d, (normCandGram_isHermitian k d).eigenvalues j := by
    calc ∏ i : Fin d, normCandGramEig k d i
        = ∏ i : Fin d, (normCandGram_isHermitian k d).eigenvalues₀ (e1 i) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [normCandGramEig_def, e1]
      _ = ∏ j : Fin (Fintype.card (Fin d)), (normCandGram_isHermitian k d).eigenvalues₀ j :=
          Equiv.prod_comp e1 _
      _ = ∏ j : Fin (Fintype.card (Fin d)), (normCandGram_isHermitian k d).eigenvalues (e2 j) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          exact ((normCandGram_isHermitian k d).eigenvalues_apply_equivOfCardEq j).symm
      _ = ∏ j : Fin d, (normCandGram_isHermitian k d).eigenvalues j :=
          Equiv.prod_comp e2 _
  rw [hprod]; simpa using hdet.symm

/-- Leading $\kappa^2$-coefficient matrix $H_d$ in the decomposition
`candGram k d = (kappa k)^2 • candGramHi d + candGram 0 d`. -/
noncomputable def candGramHi (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  if _hd : d ≤ 8 then
    Matrix.of fun i j ↦
      if hi : 8 - d + i.1 < 7 then
        if hj : 8 - d + j.1 < 7 then
          (upperLeftM7 ⟨8 - d + i.1, hi⟩ ⟨8 - d + j.1, hj⟩ : ℝ)
        else 0
      else 0
  else 0

/-- Definitional unfolding of `candGramHi`. -/
theorem candGramHi_def (d : ℕ) : candGramHi d =
    if _hd : d ≤ 8 then
      Matrix.of fun i j ↦
        if hi : 8 - d + i.1 < 7 then
          if hj : 8 - d + j.1 < 7 then
            (upperLeftM7 ⟨8 - d + i.1, hi⟩ ⟨8 - d + j.1, hj⟩ : ℝ)
          else 0
        else 0
    else 0 := by rfl

/-- `candGramHi d` is symmetric. -/
theorem isSymm_candGramHi (d : ℕ) : (candGramHi d).IsSymm := by
  by_cases hd : d ≤ 8
  · ext i j
    simp only [Matrix.transpose_apply, candGramHi_def, hd, ↓reduceDIte, Matrix.of_apply]
    by_cases hi : 8 - d + i.1 < 7 <;> by_cases hj : 8 - d + j.1 < 7 <;>
      simp only [hi, hj, ↓reduceDIte]
    exact congrArg Int.cast (isSymm_upperLeftM7.apply _ _)
  · simp [candGramHi_def, hd]

/-- `candGramHi d` is Hermitian. -/
theorem candGramHi_isHermitian (d : ℕ) : (candGramHi d).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_candGramHi d)

private lemma calGInt_split_zero (K : ℕ) (i j : Fin 8) :
    calGInt K i j =
      (if hi : i.1 < 7 then if hj : j.1 < 7 then (K : ℤ) * upperLeftM7 ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else 0 else 0) + calGInt 0 i j := by
  fin_cases i <;> fin_cases j <;> simp [calGInt_apply, upperLeftM7_apply] <;> ring

/-- High/low decomposition `candGram k d = (kappa k : ℝ)^2 • candGramHi d + candGram 0 d`. -/
theorem candGram_eq_add_candGramHi (k d : ℕ) :
    candGram k d = (kappa k : ℝ) ^ 2 • candGramHi d + candGram 0 d := by
  by_cases hd : d ≤ 8
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, candGram_apply hd, calG_apply,
      candGramHi_def, hd, ↓reduceDIte, Matrix.of_apply, kappa_zero, zero_pow two_ne_zero]
    have h := congrArg (Int.cast : ℤ → ℝ)
      (calGInt_split_zero (kappa k ^ 2) ⟨8 - d + i.1, by omega⟩ ⟨8 - d + j.1, by omega⟩)
    push_cast at h
    rw [h]
    by_cases hi : 8 - d + i.1 < 7 <;> by_cases hj : 8 - d + j.1 < 7 <;> simp [hi, hj]
  · simp [candGram_def, candGramInt_def, candGramHi_def, hd]

private lemma upperLeftM7_real_posDef : (upperLeftM7.map (Int.cast : ℤ → ℝ)).PosDef := by
  have h1 : (calG 1).submatrix Fin.castSucc Fin.castSucc =
      (4 : ℝ) • upperLeftM7.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp only [Matrix.submatrix_apply, calG_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, kappa_one]
    have h := congrArg (Int.cast : ℤ → ℝ)
      (calGInt_split_zero 4 i.castSucc j.castSucc)
    have h0 : calGInt 0 i.castSucc j.castSucc = 0 := by
      fin_cases i <;> fin_cases j <;> simp [calGInt_apply]
    rw [h0, add_zero] at h
    simpa [Fin.val_castSucc, i.isLt, j.isLt] using h
  have hpd4 : ((4 : ℝ) • upperLeftM7.map (Int.cast : ℤ → ℝ)).PosDef := by
    rw [← h1]; exact (calG_posDef le_rfl).submatrix (Fin.castSucc_injective 7)
  have heq : upperLeftM7.map (Int.cast : ℤ → ℝ) =
      (1 / 4 : ℝ) • ((4 : ℝ) • upperLeftM7.map (Int.cast : ℤ → ℝ)) := by
    rw [smul_smul]; norm_num
  rw [heq]; exact hpd4.smul (by norm_num)

private lemma candGramHi_quad_eq {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) (v : Fin d → ℝ) :
    let U : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
      (upperLeftM7.map (Int.cast : ℤ → ℝ)).submatrix
        (fun i : Fin (d - 1) ↦ ⟨8 - d + i.1, by omega⟩)
        (fun j : Fin (d - 1) ↦ ⟨8 - d + j.1, by omega⟩)
    let u : Fin (d - 1) → ℝ := fun i ↦ v ⟨i.1, by omega⟩
    v ⬝ᵥ (candGramHi d *ᵥ v) = u ⬝ᵥ (U *ᵥ u) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  intro U u
  have hlast : ∀ i : Fin (m + 1), candGramHi (m + 1) i (Fin.last m) = 0 := fun i ↦ by
    simp only [candGramHi_def, hd8, ↓reduceDIte, Matrix.of_apply, Fin.val_last]
    split_ifs <;> first | rfl | omega
  have hlastR : ∀ j : Fin (m + 1), candGramHi (m + 1) (Fin.last m) j = 0 := fun j ↦ by
    simp only [candGramHi_def, hd8, ↓reduceDIte, Matrix.of_apply, Fin.val_last]
    split_ifs <;> first | rfl | omega
  simp only [dotProduct, mulVec]
  rw [Fin.sum_univ_castSucc]
  have hterm : ∀ i : Fin m,
      (∑ j : Fin (m + 1), candGramHi (m + 1) i.castSucc j * v j) =
        ∑ j : Fin m, U i j * u j := fun i ↦ by
    rw [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi : 8 - (m + 1) + i.1 < 7 := by omega
    have hj : 8 - (m + 1) + j.1 < 7 := by omega
    dsimp only [U, u]
    simp only [candGramHi_def, hd8, ↓reduceDIte, Matrix.of_apply, Fin.val_castSucc, hi, hj,
      Matrix.submatrix_apply, Matrix.map_apply]
    rfl
  have hrowLast : ∑ j : Fin (m + 1), candGramHi (m + 1) (Fin.last m) j * v j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hlastR, zero_mul]
  simp_rw [hterm, hrowLast, mul_zero, add_zero]
  rfl

/-- `candGramHi d` is positive semidefinite for `1 ≤ d ≤ 8`. -/
theorem candGramHi_posSemidef {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    (candGramHi d).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (candGramHi_isHermitian d) fun v ↦ ?_
  rw [star_trivial, candGramHi_quad_eq hd1 hd8 v]
  let emb : Fin (d - 1) → Fin 7 := fun i ↦ ⟨8 - d + i.1, by omega⟩
  have hinj : Function.Injective emb := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
  have hUpd := upperLeftM7_real_posDef.submatrix hinj
  simpa using hUpd.posSemidef.dotProduct_mulVec_nonneg (fun i : Fin (d - 1) ↦ v ⟨i.1, by omega⟩)

private lemma candGramHi_rank {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    (candGramHi d).rank = d - 1 := by
  have hker_eq : LinearMap.ker (candGramHi d).mulVecLin =
      Submodule.span ℝ {Pi.single (⟨d - 1, by omega⟩ : Fin d) (1 : ℝ)} := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have hquad : v ⬝ᵥ (candGramHi d *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
      rw [candGramHi_quad_eq hd1 hd8 v] at hquad
      let emb : Fin (d - 1) → Fin 7 := fun i ↦ ⟨8 - d + i.1, by omega⟩
      have hinj : Function.Injective emb := fun _ _ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
      have hUpd := upperLeftM7_real_posDef.submatrix hinj
      have hu0 : (fun i : Fin (d - 1) ↦ v ⟨i.1, by omega⟩) = 0 := by
        by_contra hne
        have hpos := hUpd.dotProduct_mulVec_pos hne
        rw [star_trivial] at hpos
        exact hpos.ne' hquad
      have hv_eq : v = v ⟨d - 1, by omega⟩ • Pi.single (⟨d - 1, by omega⟩ : Fin d) (1 : ℝ) := by
        ext i
        have hi_lt : i.1 < d := i.2
        by_cases hi : i.1 < d - 1
        · have hi0 := congrFun hu0 ⟨i.1, hi⟩
          have hne : i ≠ ⟨d - 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simpa [Pi.single_apply, hne] using hi0
        · have heq : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; simp
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i
      simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
      simp only [candGramHi_def, hd8, ↓reduceDIte, Matrix.of_apply]
      split_ifs <;> first | rfl | omega
  have hne_e : (Pi.single (M := fun _ : Fin d ↦ ℝ) ⟨d - 1, by omega⟩ 1 : Fin d → ℝ) ≠ 0 := by
    intro h0; have := congrFun h0 ⟨d - 1, by omega⟩; simp at this
  have hfin_ker : Module.finrank ℝ (LinearMap.ker (candGramHi d).mulVecLin) = 1 := by
    rw [hker_eq, finrank_span_singleton hne_e]
  have hrn := LinearMap.finrank_range_add_finrank_ker (candGramHi d).mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin, hfin_ker] at hrn
  change Module.finrank ℝ (LinearMap.range (candGramHi d).mulVecLin) = d - 1
  omega

/-- The final (smallest) eigenvalue of `candGramHi d` is `0` for `1 ≤ d ≤ 8`. -/
theorem candGramHi_eigenvalues₀_last {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    (candGramHi_isHermitian d).eigenvalues₀ ⟨d - 1, by simp; omega⟩ = 0 :=
  (candGramHi_posSemidef hd1 hd8).eigenvalues₀_eq_zero_of_rank_le
    (le_of_eq (candGramHi_rank hd1 hd8)) _ le_rfl

/-- All top `d - 1` eigenvalues of `candGramHi d` are strictly positive for `1 ≤ d ≤ 8`. -/
theorem candGramHi_eigenvalues₀_pos {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (j : Fin (Fintype.card (Fin d))) (hj : j.1 < d - 1) :
    0 < (candGramHi_isHermitian d).eigenvalues₀ j := by
  have hpsd := candGramHi_posSemidef hd1 hd8
  have hnonneg : 0 ≤ (candGramHi_isHermitian d).eigenvalues₀ j := hpsd.eigenvalues₀_nonneg j
  refine lt_of_le_of_ne hnonneg (Ne.symm fun hzero ↦ ?_)
  have hcard_eq : Fintype.card {i : Fin (Fintype.card (Fin d)) //
      (candGramHi_isHermitian d).eigenvalues₀ i ≠ 0} = d - 1 := by
    rw [← (candGramHi_isHermitian d).rank_eq_card_non_zero_eigenvalues₀, candGramHi_rank hd1 hd8]
  let S : Finset (Fin (Fintype.card (Fin d))) :=
    Finset.univ.filter fun i ↦ (candGramHi_isHermitian d).eigenvalues₀ i ≠ 0
  let T : Finset (Fin (Fintype.card (Fin d))) :=
    Finset.univ.filter fun i ↦ i.1 < d - 1
  have hSsub : S ⊆ T.erase j := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_erase]
    refine ⟨fun hij ↦ hi (hij ▸ hzero), ?_⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra! hge
    have h0 := hpsd.eigenvalues₀_eq_zero_of_rank_le (le_of_eq (candGramHi_rank hd1 hd8)) i hge
    exact hi h0
  have hScard : S.card = d - 1 := by
    simpa [S, Fintype.card_subtype] using hcard_eq
  have hTcard : T.card = d - 1 := by
    have hbij : T = (Finset.univ : Finset (Fin (d - 1))).image
        (fun i : Fin (d - 1) ↦ (⟨i.1, by simp; omega⟩ : Fin (Fintype.card (Fin d)))) := by
      ext i; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
      · rintro ⟨a, rfl⟩; exact a.2
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦
      Fin.ext (by simpa using congrArg Fin.val h)), Finset.card_fin]
  have hjT : j ∈ T := by simp [T, hj]
  have hle : S.card ≤ (T.erase j).card := Finset.card_le_card hSsub
  rw [hScard, Finset.card_erase_of_mem hjT, hTcard] at hle
  omega

/-- Rescaled Gram matrix $\kappa(k)^{-2} G^\circ_{k,d}$. -/
noncomputable def rescaledCandGram (k d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ((kappa k : ℝ) ^ 2)⁻¹ • candGram k d

/-- Definitional unfolding of `rescaledCandGram`. -/
theorem rescaledCandGram_def (k d : ℕ) :
    rescaledCandGram k d = ((kappa k : ℝ) ^ 2)⁻¹ • candGram k d := by rfl

/-- `rescaledCandGram k d` is Hermitian. -/
theorem rescaledCandGram_isHermitian (k d : ℕ) : (rescaledCandGram k d).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr ((isSymm_candGram k d).smul _)

private lemma abs_candGram_zero_le_eight (d : ℕ) (i j : Fin d) :
    |candGram 0 d i j| ≤ 8 := by
  by_cases hd : d ≤ 8
  · rw [candGram_apply hd, calG_apply, kappa_zero, zero_pow two_ne_zero]
    generalize (⟨8 - d + i.1, by omega⟩ : Fin 8) = a
    generalize (⟨8 - d + j.1, by omega⟩ : Fin 8) = b
    fin_cases a <;> fin_cases b <;> norm_num [calGInt_apply]
  · simp [candGram_def, candGramInt_def, hd]

/-- Weyl perturbation bound: the eigenvalues of `rescaledCandGram k d` converge to those of
`candGramHi d` as `k → ∞`. -/
theorem tendsto_rescaledCandGram_eigenvalues₀ {d : ℕ} (hd1 : 1 ≤ d)
    (j : Fin (Fintype.card (Fin d))) :
    Tendsto (fun k : ℕ ↦ (rescaledCandGram_isHermitian k d).eigenvalues₀ j) atTop
      (nhds ((candGramHi_isHermitian d).eigenvalues₀ j)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (8 * (d : ℝ) / ε) + 1)
  refine ⟨max N 1, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
  have hkN : N ≤ k := le_trans (le_max_left N 1) hk
  have hkap_ge : (k : ℝ) ≤ (kappa k : ℝ) := by
    exact_mod_cast (by rw [kappa_def]; omega : k ≤ kappa k)
  have hkap_pos : (0 : ℝ) < (kappa k : ℝ) := by exact_mod_cast kappa_pos_of_pos hk1
  have hK_ne : (kappa k : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hkap_pos.ne'
  set E : Matrix (Fin d) (Fin d) ℝ := ((kappa k : ℝ) ^ 2)⁻¹ • candGram 0 d
  have hE_herm : E.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr ((isSymm_candGram 0 d).smul _)
  have hnegE_herm : (-E).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isSymm_candGram 0 d).smul _).neg
  have hsplit : rescaledCandGram k d = candGramHi d + E := by
    rw [rescaledCandGram_def, candGram_eq_add_candGramHi k d, smul_add, smul_smul,
      inv_mul_cancel₀ hK_ne, one_smul]
  have hback : candGramHi d = rescaledCandGram k d + (-E) := by rw [hsplit, add_neg_cancel_right]
  let z0 : Fin (Fintype.card (Fin d)) := ⟨0, by simp; omega⟩
  have hup : (rescaledCandGram_isHermitian k d).eigenvalues₀ j ≤
      (candGramHi_isHermitian d).eigenvalues₀ j + hE_herm.eigenvalues₀ z0 := by
    have hw := (candGramHi_isHermitian d).eigenvalues₀_add_le hE_herm (i := j) (j := z0) (k := j)
      (by simp [z0])
    have heq : ((candGramHi_isHermitian d).add hE_herm).eigenvalues₀ j =
        (rescaledCandGram_isHermitian k d).eigenvalues₀ j := by
      congr 1; exact hsplit.symm
    rwa [← heq]
  have hlo : (candGramHi_isHermitian d).eigenvalues₀ j ≤
      (rescaledCandGram_isHermitian k d).eigenvalues₀ j + hnegE_herm.eigenvalues₀ z0 := by
    have hw := (rescaledCandGram_isHermitian k d).eigenvalues₀_add_le hnegE_herm
      (i := j) (j := z0) (k := j) (by simp [z0])
    have heq : ((rescaledCandGram_isHermitian k d).add hnegE_herm).eigenvalues₀ j =
        (candGramHi_isHermitian d).eigenvalues₀ j := by
      congr 1; exact hback.symm
    rwa [← heq]
  have hE_entry : ∀ a b : Fin d, ‖E a b‖ ≤ 8 / (kappa k : ℝ) ^ 2 := fun a b ↦ by
    have hinv_nn : (0 : ℝ) ≤ ((kappa k : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    simp only [E, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hinv_nn]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (abs_candGram_zero_le_eight d a b) hinv_nn
  have hnegE_entry : ∀ a b : Fin d, ‖(-E) a b‖ ≤ 8 / (kappa k : ℝ) ^ 2 := fun a b ↦ by
    simpa [Matrix.neg_apply] using hE_entry a b
  have hE_bd : |hE_herm.eigenvalues₀ z0| ≤ (d : ℝ) * (8 / (kappa k : ℝ) ^ 2) := by
    simpa [Fintype.card_fin] using hE_herm.abs_eigenvalues₀_le_of_entry_le hE_entry z0
  have hnegE_bd : |hnegE_herm.eigenvalues₀ z0| ≤ (d : ℝ) * (8 / (kappa k : ℝ) ^ 2) := by
    simpa [Fintype.card_fin] using hnegE_herm.abs_eigenvalues₀_le_of_entry_le hnegE_entry z0
  have habs_le : |(rescaledCandGram_isHermitian k d).eigenvalues₀ j -
      (candGramHi_isHermitian d).eigenvalues₀ j| ≤ (d : ℝ) * (8 / (kappa k : ℝ) ^ 2) := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hE_bd).2, (abs_le.mp hnegE_bd).2]
  have hsqrt_lt : Real.sqrt (8 * (d : ℝ) / ε) < (kappa k : ℝ) := by
    have hkN_r : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
    linarith
  have hsq_lt : 8 * (d : ℝ) / ε < (kappa k : ℝ) ^ 2 := by
    have hnonneg : 0 ≤ 8 * (d : ℝ) / ε := by positivity
    calc 8 * (d : ℝ) / ε = (Real.sqrt (8 * (d : ℝ) / ε)) ^ 2 := (Real.sq_sqrt hnonneg).symm
      _ < (kappa k : ℝ) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (8 * (d : ℝ) / ε)]
  have hlt_eps : (d : ℝ) * (8 / (kappa k : ℝ) ^ 2) < ε := by
    have hK_pos : 0 < (kappa k : ℝ) ^ 2 := sq_pos_of_pos hkap_pos
    rw [div_lt_iff₀ hε] at hsq_lt
    rw [← mul_div_assoc, div_lt_iff₀ hK_pos]
    linarith
  rw [Real.dist_eq]
  exact lt_of_le_of_lt habs_le hlt_eps

/-- Leading determinant coefficient
$P_d = \lim_{k\to\infty} \det G^\circ_{k,d} / \kappa(k)^{2(d-1)}$ for $1 \le d \le 8$:
`8, 16, 24, 32, 32, 32, 24, 16`. -/
def candDetLeadConst : ℕ → ℝ
  | 1 => 8 | 2 => 16 | 3 => 24 | 4 => 32 | 5 => 32 | 6 => 32 | 7 => 24 | 8 => 16 | _ => 0

/-- Definitional unfolding of `candDetLeadConst`. -/
theorem candDetLeadConst_def (d : ℕ) : candDetLeadConst d = match d with
    | 1 => 8 | 2 => 16 | 3 => 24 | 4 => 32 | 5 => 32 | 6 => 32 | 7 => 24 | 8 => 16
    | _ => 0 := by cases d <;> rfl

/-- Positivity of `candDetLeadConst d` for `1 ≤ d ≤ 8`. -/
theorem candDetLeadConst_pos {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) : 0 < candDetLeadConst d := by
  have hc : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [candDetLeadConst_def]

/-- `kappa k / k → 1` as `k → ∞`. -/
theorem tendsto_kappa_div_nat : Tendsto (fun k : ℕ ↦ (kappa k : ℝ) / (k : ℝ)) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k : ℝ)) atTop (nhds 1) by
      simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [le_div_iff₀ hkp, one_mul]
    exact_mod_cast (by rw [kappa_def]; omega : k ≤ kappa k)
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [div_le_iff₀ hkp, add_mul, one_mul, div_mul_cancel₀ _ hkp.ne']
    exact_mod_cast (by rw [kappa_def]; omega : kappa k ≤ k + 1)

private lemma tendsto_inv_kappa_sq :
    Tendsto (fun k : ℕ ↦ ((kappa k : ℝ) ^ 2)⁻¹) atTop (nhds 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) ^ 2)) atTop (nhds 0) := by
    have hsq : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsq
  refine squeeze_zero' (Eventually.of_forall fun k ↦ inv_nonneg.mpr (sq_nonneg _)) ?_ h1
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkle : (k : ℝ) ≤ (kappa k : ℝ) := by exact_mod_cast (by rw [kappa_def]; omega : k ≤ kappa k)
  rw [one_div]
  exact inv_anti₀ (sq_pos_of_pos hkp) (by nlinarith)

/-- Exact determinant asymptotic $\det G^\circ_{k,d} / \kappa(k)^{2(d-1)} \to P_d$ as $k \to \infty$
for $1 \le d \le 8$. -/
theorem tendsto_det_candGram_div_kappa_pow {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    Tendsto (fun k : ℕ ↦ (candGram k d).det / (kappa k : ℝ) ^ (2 * (d - 1))) atTop
      (nhds (candDetLeadConst d)) := by
  have hsub : ∀ a b : ℝ,
      Tendsto (fun k : ℕ ↦ a - b * ((kappa k : ℝ) ^ 2)⁻¹) atTop (nhds a) := fun a b ↦ by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_kappa_sq)
  have hc : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine (tendsto_const_nhds (x := (8 : ℝ))).congr' ?_
    filter_upwards with k; rw [det_candGram_one]; norm_num [candDetLeadConst_def]
  · refine (hsub 16 16).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hne : (kappa k : ℝ) ≠ 0 := by exact_mod_cast (kappa_pos_of_pos hk).ne'
    rw [det_candGram_two hk]; field_simp [hne]; ring
  · refine (hsub 24 32).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hne : (kappa k : ℝ) ≠ 0 := by exact_mod_cast (kappa_pos_of_pos hk).ne'
    rw [det_candGram_three hk]; field_simp [hne]; ring
  · refine (hsub 32 64).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hne : (kappa k : ℝ) ≠ 0 := by exact_mod_cast (kappa_pos_of_pos hk).ne'
    rw [det_candGram_four hk]; field_simp [hne]; ring
  · refine (hsub 32 64).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hne : (kappa k : ℝ) ≠ 0 := by exact_mod_cast (kappa_pos_of_pos hk).ne'
    rw [det_candGram_five hk]; field_simp [hne]; ring
  · refine (hsub 32 80).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hne : (kappa k : ℝ) ≠ 0 := by exact_mod_cast (kappa_pos_of_pos hk).ne'
    rw [det_candGram_six hk]; field_simp [hne]; ring
  · refine (hsub 24 64).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hne : (kappa k : ℝ) ≠ 0 := by exact_mod_cast (kappa_pos_of_pos hk).ne'
    rw [det_candGram_seven hk]; field_simp [hne]; ring
  · refine (hsub 16 48).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hne : (kappa k : ℝ) ≠ 0 := by exact_mod_cast (kappa_pos_of_pos hk).ne'
    rw [det_candGram_eight hk]; field_simp [hne]; ring

private lemma isTheta_of_tendsto_div_pos {f g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ᶠ k in atTop, 0 < g k) (ht : Tendsto (fun k ↦ f k / g k) atTop (nhds c)) :
    f =Θ[atTop] g := by
  have h1 : f =O[atTop] g := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨c + 1, ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
    filter_upwards [hg, Filter.eventually_ge_atTop N] with k hgk hkN
    have hk := hN k hkN
    rw [Real.dist_eq] at hk
    have habs : |f k / g k| ≤ c + 1 := by
      have := abs_sub_abs_le_abs_sub (f k / g k) c
      rw [abs_of_pos hc] at this; linarith
    rw [abs_div, abs_of_pos hgk, div_le_iff₀ hgk] at habs
    simpa [Real.norm_eq_abs, abs_of_pos hgk] using habs
  have h2 : g =O[atTop] f := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 / c, ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (c / 2) (half_pos hc)
    filter_upwards [hg, Filter.eventually_ge_atTop N] with k hgk hkN
    have hk := hN k hkN
    rw [Real.dist_eq, abs_lt] at hk
    have hge : c / 2 ≤ f k / g k := by linarith
    have hfpos : 0 < f k := by
      have : 0 < f k / g k := lt_of_lt_of_le (half_pos hc) hge
      exact (div_pos_iff_of_pos_right hgk).mp this
    rw [le_div_iff₀ hgk] at hge
    have hmul : g k ≤ (2 / c) * f k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    simpa [Real.norm_eq_abs, abs_of_pos hgk, abs_of_pos hfpos] using hmul
  exact ⟨h1, h2⟩

/-- Asymptotic scaling of the upper `d - 1` eigenvalues ($p_2 = \cdots = p_d = 1$):
$\mu^k_i / k^{2/d} \to \alpha_i P_d^{-1/d} > 0$ as $k \to \infty$ for $2 \le d \le 8$ and
$1 \le i < d$ (0-indexed). -/
theorem tendsto_normCandGramEig_pos {d : ℕ} (hd2 : 2 ≤ d) (hd8 : d ≤ 8)
    (i : Fin d) (_hi : 1 ≤ i.1) :
    Tendsto (fun k : ℕ ↦ normCandGramEig k d i / (k : ℝ) ^ ((2 : ℝ) / d)) atTop
      (nhds ((candGramHi_isHermitian d).eigenvalues₀
          (Fin.rev (i.cast (Fintype.card_fin d).symm)) *
        (candDetLeadConst d) ^ (-(1 : ℝ) / d))) := by
  have hd1 : 1 ≤ d := by omega
  let j : Fin (Fintype.card (Fin d)) := Fin.rev (i.cast (Fintype.card_fin d).symm)
  have h1 := tendsto_rescaledCandGram_eigenvalues₀ hd1 j
  have hdet := tendsto_det_candGram_div_kappa_pow hd1 hd8
  have hPpos : 0 < candDetLeadConst d := candDetLeadConst_pos hd1 hd8
  have h2 : Tendsto (fun k : ℕ ↦
      ((candGram k d).det / (kappa k : ℝ) ^ (2 * (d - 1))) ^ (-(1 : ℝ) / d)) atTop
      (nhds ((candDetLeadConst d) ^ (-(1 : ℝ) / d))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hPpos.ne')).tendsto.comp hdet
  have h3 : Tendsto (fun k : ℕ ↦ ((kappa k : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / d)) atTop (nhds 1) := by
    have h3' : Tendsto (fun k : ℕ ↦ ((kappa k : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / d)) atTop
        (nhds ((1 : ℝ) ^ ((2 : ℝ) / d))) :=
      (Real.continuousAt_rpow_const (1 : ℝ) ((2 : ℝ) / d) (Or.inl one_ne_zero)).tendsto.comp
        tendsto_kappa_div_nat
    simpa [Real.one_rpow] using h3'
  have hprod : Tendsto (fun k : ℕ ↦
      (rescaledCandGram_isHermitian k d).eigenvalues₀ j *
        ((candGram k d).det / (kappa k : ℝ) ^ (2 * (d - 1))) ^ (-(1 : ℝ) / d) *
        ((kappa k : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / d)) atTop
      (nhds ((candGramHi_isHermitian d).eigenvalues₀ j *
        (candDetLeadConst d) ^ (-(1 : ℝ) / d))) := by
    simpa [mul_one] using (h1.mul h2).mul h3
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkappos : (0 : ℝ) < (kappa k : ℝ) := by exact_mod_cast kappa_pos_of_pos hk
  have hdetpos : 0 < (candGram k d).det := det_candGram_pos hk hd1 hd8
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hnorm_eq : normCandGram k d =
      ((candGram k d).det ^ (-(1 : ℝ) / d) * (kappa k : ℝ) ^ 2) • rescaledCandGram k d := by
    rw [normCandGram_def, rescaledCandGram_def, smul_smul, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hkappos.ne'), mul_one]
  have heig : normCandGramEig k d i =
      (candGram k d).det ^ (-(1 : ℝ) / d) * (kappa k : ℝ) ^ 2 *
        (rescaledCandGram_isHermitian k d).eigenvalues₀ j := by
    have hsc : 0 ≤ (candGram k d).det ^ (-(1 : ℝ) / d) * (kappa k : ℝ) ^ 2 := by positivity
    have hsm := eigenvalues₀_smul_of_nonneg (rescaledCandGram_isHermitian k d) hsc
      (by rw [← hnorm_eq]; exact normCandGram_isHermitian k d) j
    have heq : (by rw [← hnorm_eq]; exact normCandGram_isHermitian k d :
        (((candGram k d).det ^ (-(1 : ℝ) / d) * (kappa k : ℝ) ^ 2) •
          rescaledCandGram k d).IsHermitian).eigenvalues₀ j = normCandGramEig k d i := by
      rw [normCandGramEig_def]; congr 1; exact hnorm_eq.symm
    rw [← heq, hsm]
  rw [heig]
  have hdiv_rpow : ((candGram k d).det / (kappa k : ℝ) ^ (2 * (d - 1))) ^ (-(1 : ℝ) / d) =
      (candGram k d).det ^ (-(1 : ℝ) / d) /
        ((kappa k : ℝ) ^ (2 * (d - 1))) ^ (-(1 : ℝ) / d) :=
    Real.div_rpow hdetpos.le (pow_nonneg hkappos.le _) _
  have hkap_rpow : ((kappa k : ℝ) ^ (2 * (d - 1))) ^ (-(1 : ℝ) / d) =
      (kappa k : ℝ) ^ (-2 * ((d - 1 : ℕ) : ℝ) / d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hkappos.le]
    congr 1; push_cast; ring
  have hk_div : ((kappa k : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / d) =
      (kappa k : ℝ) ^ ((2 : ℝ) / d) / (k : ℝ) ^ ((2 : ℝ) / d) :=
    Real.div_rpow hkappos.le hkpos.le _
  have hkap_exp : (kappa k : ℝ) ^ (2 : ℝ) =
      (kappa k : ℝ) ^ ((2 : ℝ) / d) / (kappa k : ℝ) ^ (-2 * ((d - 1 : ℕ) : ℝ) / d) := by
    rw [← Real.rpow_sub hkappos]
    congr 1
    have hdsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
    rw [hdsub]; field_simp [hdne]; ring
  rw [hdiv_rpow, hkap_rpow, hk_div]
  have hkap_sq : (kappa k : ℝ) ^ 2 = (kappa k : ℝ) ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast]; norm_cast
  rw [hkap_sq, hkap_exp]
  ring

/-- Positivity of the limiting constant in `tendsto_normCandGramEig_pos`. -/
theorem normCandGramEig_pos_limit_pos {d : ℕ} (hd2 : 2 ≤ d) (hd8 : d ≤ 8)
    (i : Fin d) (hi : 1 ≤ i.1) :
    0 < (candGramHi_isHermitian d).eigenvalues₀
          (Fin.rev (i.cast (Fintype.card_fin d).symm)) *
        (candDetLeadConst d) ^ (-(1 : ℝ) / d) := by
  have hd1 : 1 ≤ d := by omega
  have hj : (Fin.rev (i.cast (Fintype.card_fin d).symm)).1 < d - 1 := by
    simp [Fin.val_rev]; omega
  exact mul_pos (candGramHi_eigenvalues₀_pos hd1 hd8 _ hj)
    (Real.rpow_pos_of_pos (candDetLeadConst_pos hd1 hd8) _)

/-- Exact `Θ`-asymptotic $\mu^k_i = \Theta(k^{2/d})$ for $2 \le d \le 8$ and $1 \le i < d$. -/
theorem isTheta_normCandGramEig_pos {d : ℕ} (hd2 : 2 ≤ d) (hd8 : d ≤ 8)
    (i : Fin d) (hi : 1 ≤ i.1) :
    (fun k : ℕ ↦ normCandGramEig k d i) =Θ[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ ((2 : ℝ) / d)) :=
  isTheta_of_tendsto_div_pos (normCandGramEig_pos_limit_pos hd2 hd8 i hi)
    (by filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        exact Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
    (tendsto_normCandGramEig_pos hd2 hd8 i hi)

/-- Asymptotic scaling of the smallest eigenvalue ($p_1 = -(d - 1)$):
$\mu^k_1 / k^{-2(d-1)/d} \to c_0 > 0$ as $k \to \infty$ for $2 \le d \le 8$. -/
theorem tendsto_normCandGramEig_zero {d : ℕ} (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    ∃ c₀ > 0, Tendsto (fun k : ℕ ↦
        normCandGramEig k d ⟨0, by omega⟩ / (k : ℝ) ^ (-(2 * ((d - 1 : ℕ) : ℝ)) / d))
      atTop (nhds c₀) := by
  have hd1 : 1 ≤ d := by omega
  let S : Finset (Fin d) := Finset.univ.erase ⟨0, by omega⟩
  let limVal : Fin d → ℝ := fun i ↦
    (candGramHi_isHermitian d).eigenvalues₀ (Fin.rev (i.cast (Fintype.card_fin d).symm)) *
      (candDetLeadConst d) ^ (-(1 : ℝ) / d)
  have hS_tend : Tendsto (fun k : ℕ ↦ ∏ i ∈ S, (normCandGramEig k d i /
      (k : ℝ) ^ ((2 : ℝ) / d))) atTop (nhds (∏ i ∈ S, limVal i)) := by
    refine tendsto_finsetProd S fun i hi ↦ ?_
    have hi1 : 1 ≤ i.1 := by
      have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
      have : i.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      omega
    exact tendsto_normCandGramEig_pos hd2 hd8 i hi1
  have hprod_pos : 0 < ∏ i ∈ S, limVal i := Finset.prod_pos fun i hi ↦ by
    have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
    have hi1 : 1 ≤ i.1 := by have : i.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0); omega
    exact normCandGramEig_pos_limit_pos hd2 hd8 i hi1
  refine ⟨(∏ i ∈ S, limVal i)⁻¹, inv_pos.mpr hprod_pos, ?_⟩
  refine (hS_tend.inv₀ hprod_pos.ne').congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hprod1 := prod_normCandGramEig hk hd1 hd8
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))] at hprod1
  have hS_ne : (∏ i ∈ S, normCandGramEig k d i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (normCandGramEig_pos hk hd1 hd8 i).ne'
  have hmu0 : normCandGramEig k d ⟨0, by omega⟩ = (∏ i ∈ S, normCandGramEig k d i)⁻¹ :=
    eq_inv_of_mul_eq_one_left hprod1
  have hScard : S.card = d - 1 := by simp [S]
  have hpow_prod : ∏ _i ∈ S, (k : ℝ) ^ ((2 : ℝ) / d) =
      (k : ℝ) ^ (2 * ((d - 1 : ℕ) : ℝ) / d) := by
    rw [Finset.prod_const, hScard, ← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
    congr 1; ring
  have hneg_pow : ((k : ℝ) ^ (-(2 * ((d - 1 : ℕ) : ℝ)) / d))⁻¹ =
      (k : ℝ) ^ (2 * ((d - 1 : ℕ) : ℝ) / d) := by
    rw [← Real.rpow_neg hkpos.le, neg_div, neg_neg]
  rw [Finset.prod_div_distrib, hpow_prod, inv_div, ← hneg_pow, div_eq_mul_inv, ← hmu0,
    mul_comm, ← div_eq_mul_inv]

/-- Exact `Θ`-asymptotic $\mu^k_1 = \Theta(k^{-2(d-1)/d})$ for $2 \le d \le 8$. -/
theorem isTheta_normCandGramEig_zero {d : ℕ} (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    (fun k : ℕ ↦ normCandGramEig k d ⟨0, by omega⟩) =Θ[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-(2 * ((d - 1 : ℕ) : ℝ)) / d)) := by
  obtain ⟨c₀, hc₀, ht⟩ := tendsto_normCandGramEig_zero hd2 hd8
  exact isTheta_of_tendsto_div_pos hc₀
    (by filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        exact Real.rpow_pos_of_pos (by exact_mod_cast hk) _) ht

/-- The degeneracy exponents $p_1 = -(d - 1)$ and $p_2 = \cdots = p_d = 1$ sum to zero. -/
theorem sum_degeneracyExponents_eq_zero {d : ℕ} (_hd1 : 1 ≤ d) :
    (-((d - 1 : ℕ) : ℝ)) + ∑ _i : Fin (d - 1), (1 : ℝ) = 0 := by
  simp

/-- The smallest normalized Gram eigenvalue tends to `0` as `k → ∞` for `2 ≤ d ≤ 8`. -/
theorem tendsto_normCandGramEig_zero_nhds_zero {d : ℕ} (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    Tendsto (fun k : ℕ ↦ normCandGramEig k d ⟨0, by omega⟩) atTop (nhds 0) := by
  obtain ⟨c₀, _, ht⟩ := tendsto_normCandGramEig_zero hd2 hd8
  have hexp : 0 < (2 * ((d - 1 : ℕ) : ℝ)) / d := by
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hdm : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
    exact div_pos (by linarith) hdpos
  have hpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(2 * ((d - 1 : ℕ) : ℝ)) / d)) atTop (nhds 0) := by
    have hpow' : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-((2 * ((d - 1 : ℕ) : ℝ)) / d)))
        atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
    simpa [neg_div] using hpow'
  have hmul : Tendsto (fun k : ℕ ↦
      (normCandGramEig k d ⟨0, by omega⟩ / (k : ℝ) ^ (-(2 * ((d - 1 : ℕ) : ℝ)) / d)) *
        (k : ℝ) ^ (-(2 * ((d - 1 : ℕ) : ℝ)) / d)) atTop (nhds (c₀ * 0)) := ht.mul hpow
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hp : (k : ℝ) ^ (-(2 * ((d - 1 : ℕ) : ℝ)) / d) ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast hk) _).ne'
  exact div_mul_cancel₀ _ hp

/-- Each upper normalized Gram eigenvalue diverges to `+∞` as `k → ∞` for `2 ≤ d ≤ 8`. -/
theorem tendsto_normCandGramEig_pos_atTop {d : ℕ} (hd2 : 2 ≤ d) (hd8 : d ≤ 8)
    (i : Fin d) (hi : 1 ≤ i.1) :
    Tendsto (fun k : ℕ ↦ normCandGramEig k d i) atTop atTop := by
  have ht := tendsto_normCandGramEig_pos hd2 hd8 i hi
  have hcpos := normCandGramEig_pos_limit_pos hd2 hd8 i hi
  have hpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ ((2 : ℝ) / d)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < (2 : ℝ) / d)).comp tendsto_natCast_atTop_atTop
  have hmul := ht.pos_mul_atTop hcpos hpow
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hp : (k : ℝ) ^ ((2 : ℝ) / d) ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast hk) _).ne'
  exact div_mul_cancel₀ _ hp

end NormalizedGramEigenvalues

section DualSuccessiveMinima

private lemma candBasis_inv_transpose_det_ne_zero {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d)
    (hd8 : d ≤ 8) : ((candBasis k d)⁻¹ᵀ).det ≠ 0 := by
  rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero (candBasis_det_ne_zero hk hd1 hd8)

private lemma candGramInt_last_last {k d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    candGramInt k d ⟨d - 1, by omega⟩ ⟨d - 1, by omega⟩ = 8 := by
  rw [candGramInt_apply hd8]
  have h7 : (⟨8 - d + (d - 1), by omega⟩ : Fin 8) = Fin.last 7 := Fin.ext (by simp; omega)
  rw [h7]; simp [calGInt_apply]

private lemma candGramInt_diag_le {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) (i : Fin d) :
    candGramInt k d i i ≤ 2 * (kappa k : ℤ) ^ 2 := by
  rw [candGramInt_apply hd8]
  have hK4 : (4 : ℤ) ≤ (kappa k : ℤ) ^ 2 := by exact_mod_cast kappa_sq_ge_four_of_pos hk
  generalize (⟨8 - d + i.1, by omega⟩ : Fin 8) = a
  fin_cases a <;> simp [calGInt_apply]; omega

/-- The last dual basis vector `(candBasis k d)⁻¹ᵀ e_{d-1}` has Euclidean norm `2√2`. -/
theorem norm_candDual_lastBasisVec {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    ‖WithLp.toLp 2 ((candBasis k d)⁻¹ᵀ *ᵥ
        fun i : Fin d ↦
          ((Pi.single (M := fun _ : Fin d ↦ ℤ) ⟨d - 1, by omega⟩ (1 : ℤ) i : ℤ) : ℝ))‖ =
      2 * Real.sqrt 2 := by
  have hsq := norm_sq_toLp_candBasis_inv_transpose_mulVec hk hd1 hd8
    (Pi.single (M := fun _ : Fin d ↦ ℤ) ⟨d - 1, by omega⟩ (1 : ℤ))
  have hdot : Pi.single (M := fun _ : Fin d ↦ ℤ) ⟨d - 1, by omega⟩ (1 : ℤ) ⬝ᵥ
      (candGramInt k d *ᵥ Pi.single (M := fun _ : Fin d ↦ ℤ) ⟨d - 1, by omega⟩ (1 : ℤ)) = 8 := by
    simpa [dotProduct, mulVec, Pi.single_apply] using candGramInt_last_last (k := k) hd1 hd8
  rw [hdot, Int.cast_ofNat] at hsq
  have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hnonneg : 0 ≤ 2 * Real.sqrt 2 := by positivity
  nlinarith [norm_nonneg (WithLp.toLp 2 ((candBasis k d)⁻¹ᵀ *ᵥ
    fun i : Fin d ↦
      ((Pi.single (M := fun _ : Fin d ↦ ℤ) ⟨d - 1, by omega⟩ (1 : ℤ) i : ℤ) : ℝ)))]

/-- First successive minimum of the dual candidate lattice:
$\gamma_1((B^\circ_{k,d})^{-T}) = 2\sqrt{2}$ for all $k \ge 1$ and $1 \le d \le 8$. -/
theorem successiveMin_zero_candDual {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    ZLattice.successiveMin ((candBasis k d)⁻¹ᵀ).euclideanColLattice
      (ConvexBody.euclideanUnitBall d) ⟨0, by simp; omega⟩ = 2 * Real.sqrt 2 := by
  have hd_pos : 0 < d := by omega
  have hdet := candBasis_inv_transpose_det_ne_zero hk hd1 hd8
  have : DiscreteTopology ((candBasis k d)⁻¹ᵀ).euclideanColLattice :=
    Matrix.discreteTopology_euclideanColLattice hdet
  have : IsZLattice ℝ ((candBasis k d)⁻¹ᵀ).euclideanColLattice :=
    Matrix.isZLattice_euclideanColLattice hdet
  apply le_antisymm
  · let w : Fin d → ℤ := Pi.single (M := fun _ : Fin d ↦ ℤ) ⟨d - 1, by omega⟩ 1
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((candBasis k d)⁻¹ᵀ *ᵥ fun i ↦ (w i : ℝ))
    have hxL : x ∈ ((candBasis k d)⁻¹ᵀ).euclideanColLattice :=
      (Matrix.mem_euclideanColLattice_iff _ x).mpr ⟨w, rfl⟩
    have hxnorm : ‖x‖ = 2 * Real.sqrt 2 := norm_candDual_lastBasisVec hk hd1 hd8
    have hxne : x ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hxnorm; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [← hxnorm]
    exact ZLattice.successiveMin_zero_euclideanUnitBall_le_norm
      ((candBasis k d)⁻¹ᵀ).euclideanColLattice hd_pos hxL hxne
  · obtain ⟨x, hxL, hxne, hxnorm⟩ := ZLattice.exists_norm_eq_successiveMin_zero_euclideanUnitBall
      (L := ((candBasis k d)⁻¹ᵀ).euclideanColLattice) hd_pos
    obtain ⟨w, rfl⟩ := (Matrix.mem_euclideanColLattice_iff _ x).mp hxL
    have hwne : w ≠ 0 := fun hw0 ↦ hxne (by ext i; simp [hw0, mulVec, dotProduct])
    have hge8 : (8 : ℝ) ≤ ((w ⬝ᵥ (candGramInt k d *ᵥ w) : ℤ) : ℝ) := by
      exact_mod_cast dotProduct_candGramInt_ge_eight hk hd1 hd8 hwne
    rw [← norm_sq_toLp_candBasis_inv_transpose_mulVec hk hd1 hd8 w, hxnorm] at hge8
    have hnonneg : 0 ≤ ZLattice.successiveMin ((candBasis k d)⁻¹ᵀ).euclideanColLattice
        (ConvexBody.euclideanUnitBall d) ⟨0, by simp; omega⟩ :=
      ZLattice.successiveMin_nonneg _ _ _
    have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2, hnonneg, h8]

private lemma inv_transpose_mulVec_injective {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    Function.Injective (fun x : Fin d → ℝ ↦ WithLp.toLp 2 (B *ᵥ x)) := by
  intro x y hxy
  have hmv : B *ᵥ x = B *ᵥ y := congrArg WithLp.ofLp hxy
  have hmul : B⁻¹ *ᵥ (B *ᵥ x) = B⁻¹ *ᵥ (B *ᵥ y) := by rw [hmv]
  rwa [mulVec_mulVec, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB), one_mulVec, one_mulVec] at hmul

/-- Higher successive minima of the dual candidate lattice:
$\gamma_2((B^\circ_{k,d})^{-T}) = \cdots = \gamma_d((B^\circ_{k,d})^{-T}) = \sqrt{2}\,\kappa(k)$
for all $k \ge 1$ and $2 \le d \le 8$. -/
theorem successiveMin_pos_candDual {k d : ℕ} (hk : 1 ≤ k) (hd2 : 2 ≤ d) (hd8 : d ≤ 8)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) (hi : 1 ≤ i.1) :
    ZLattice.successiveMin ((candBasis k d)⁻¹ᵀ).euclideanColLattice
      (ConvexBody.euclideanUnitBall d) i = Real.sqrt 2 * (kappa k : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hdet := candBasis_inv_transpose_det_ne_zero hk hd1 hd8
  have : DiscreteTopology ((candBasis k d)⁻¹ᵀ).euclideanColLattice :=
    Matrix.discreteTopology_euclideanColLattice hdet
  have : IsZLattice ℝ ((candBasis k d)⁻¹ᵀ).euclideanColLattice :=
    Matrix.isZLattice_euclideanColLattice hdet
  have hK0 := ConvexBody.zero_mem_interior_euclideanUnitBall d
  have hkap_pos : (0 : ℝ) < (kappa k : ℝ) := by exact_mod_cast kappa_pos_of_pos hk
  have ht_pos : 0 < Real.sqrt 2 * (kappa k : ℝ) := by positivity
  apply le_antisymm
  · have hi_lt : i.1 < d := by simpa using i.2
    obtain ⟨v, hv_eq⟩ : ∃ v : Fin (i.1 + 1) → EuclideanSpace ℝ (Fin d),
        ∀ j : Fin (i.1 + 1), v j = WithLp.toLp 2 ((candBasis k d)⁻¹ᵀ *ᵥ
          fun r : Fin d ↦
            ((Pi.single (M := fun _ : Fin d ↦ ℤ) ⟨j.1, by omega⟩ (1 : ℤ) r : ℤ) : ℝ)) :=
      ⟨_, fun _ ↦ rfl⟩
    have hv_li : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hlin : ∑ t : Fin (i.1 + 1), c t • v t =
          WithLp.toLp 2 ((candBasis k d)⁻¹ᵀ *ᵥ
            ∑ t : Fin (i.1 + 1), c t • Pi.single (⟨t.1, by omega⟩ : Fin d) (1 : ℝ)) := by
        ext r
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          hv_eq, mulVec, dotProduct, Finset.mul_sum, Pi.single_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        split_ifs <;> simp; ring
      have hzero : WithLp.toLp 2 ((candBasis k d)⁻¹ᵀ *ᵥ
          ∑ t : Fin (i.1 + 1), c t • Pi.single (⟨t.1, by omega⟩ : Fin d) (1 : ℝ)) =
          WithLp.toLp 2 ((candBasis k d)⁻¹ᵀ *ᵥ (0 : Fin d → ℝ)) := by
        rw [← hlin, hc, mulVec_zero]; rfl
      have hsum0 := inv_transpose_mulVec_injective hdet hzero
      have hj := congrFun hsum0 ⟨j.1, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Pi.zero_apply] at hj
      rw [Finset.sum_eq_single j] at hj
      · simpa using hj
      · intro t _ ht
        have hne : (⟨j.1, by omega⟩ : Fin d) ≠ ⟨t.1, by omega⟩ := fun h ↦
          ht (Fin.ext (congrArg Fin.val h).symm)
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    have hvL : ∀ j, v j ∈ ((candBasis k d)⁻¹ᵀ).euclideanColLattice := fun j ↦ by
      rw [hv_eq j]
      exact (Matrix.mem_euclideanColLattice_iff _ _).mpr ⟨Pi.single ⟨j.1, by omega⟩ 1, rfl⟩
    have hvK : ∀ j, v j ∈ (Real.sqrt 2 * (kappa k : ℝ)) •
        (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) := fun j ↦ by
      refine ⟨(Real.sqrt 2 * (kappa k : ℝ))⁻¹ • v j, ?_, smul_inv_smul₀ ht_pos.ne' (v j)⟩
      rw [ConvexBody.coe_euclideanUnitBall, mem_closedBall_zero_iff]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), inv_mul_le_iff₀ ht_pos,
        mul_one]
      have hsq := norm_sq_toLp_candBasis_inv_transpose_mulVec hk hd1 hd8
        (Pi.single (M := fun _ : Fin d ↦ ℤ) ⟨j.1, by omega⟩ (1 : ℤ))
      have hdot : Pi.single (M := fun _ : Fin d ↦ ℤ) ⟨j.1, by omega⟩ (1 : ℤ) ⬝ᵥ
          (candGramInt k d *ᵥ
            Pi.single (M := fun _ : Fin d ↦ ℤ) ⟨j.1, by omega⟩ (1 : ℤ)) =
          candGramInt k d ⟨j.1, by omega⟩ ⟨j.1, by omega⟩ := by
        simp [dotProduct, mulVec, Pi.single_apply]
      rw [hdot] at hsq
      have hle : ((candGramInt k d ⟨j.1, by omega⟩ ⟨j.1, by omega⟩ : ℤ) : ℝ) ≤
          2 * (kappa k : ℝ) ^ 2 := by
        exact_mod_cast candGramInt_diag_le hk hd1 hd8 ⟨j.1, by omega⟩
      have hnorm_v : ‖v j‖ ^ 2 =
          ((candGramInt k d ⟨j.1, by omega⟩ ⟨j.1, by omega⟩ : ℤ) : ℝ) := by
        rw [hv_eq j]; exact hsq
      have hsq_le : ‖v j‖ ^ 2 ≤ (Real.sqrt 2 * (kappa k : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
      nlinarith [norm_nonneg (v j)]
    exact ZLattice.successiveMin_le ht_pos.le hv_li hvL hvK
  · obtain ⟨a, ha_li, ha_mem⟩ :=
      ZLattice.exists_linearIndependent_gauge_eq_successiveMin
        ((candBasis k d)⁻¹ᵀ).euclideanColLattice hK0
    let z0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) := ⟨0, by simp; omega⟩
    obtain ⟨w0, hw0⟩ := (Matrix.mem_euclideanColLattice_iff _ (a z0)).mp (ha_mem z0).1
    obtain ⟨w1, hw1⟩ := (Matrix.mem_euclideanColLattice_iff _ (a i)).mp (ha_mem i).1
    have hpref : (∃ r : Fin (d - 1), w0 ⟨r.1, by omega⟩ ≠ 0) ∨
        (∃ r : Fin (d - 1), w1 ⟨r.1, by omega⟩ ≠ 0) := by
      by_contra hnone
      push Not at hnone
      obtain ⟨h0, h1⟩ := hnone
      have hne_idx : z0 ≠ i := fun h ↦ by
        have := congrArg Fin.val h; simp [z0] at this; omega
      let c0 : ℝ := (w1 ⟨d - 1, by omega⟩ : ℝ)
      let c1 : ℝ := -(w0 ⟨d - 1, by omega⟩ : ℝ)
      have hcomb : c0 • a z0 + c1 • a i = 0 := by
        have hw_comb : c0 • (fun r : Fin d ↦ (w0 r : ℝ)) +
            c1 • (fun r : Fin d ↦ (w1 r : ℝ)) = 0 := by
          ext r
          have hr_lt : r.1 < d := r.2
          by_cases hr : r.1 < d - 1
          · have hr0 := h0 ⟨r.1, hr⟩
            have hr1 := h1 ⟨r.1, hr⟩
            simp [hr0, hr1]
          · have hreq : r = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hreq]; simp [c0, c1]; ring
        rw [← hw0, ← hw1]
        have hlin : c0 • WithLp.toLp 2 ((candBasis k d)⁻¹ᵀ *ᵥ fun r ↦ (w0 r : ℝ)) +
            c1 • WithLp.toLp 2 ((candBasis k d)⁻¹ᵀ *ᵥ fun r ↦ (w1 r : ℝ)) =
            WithLp.toLp 2 ((candBasis k d)⁻¹ᵀ *ᵥ (c0 • (fun r ↦ (w0 r : ℝ)) +
              c1 • (fun r ↦ (w1 r : ℝ)))) := by
          ext r; simp [mulVec_add, mulVec_smul]
        rw [hlin, hw_comb, mulVec_zero]; rfl
      have hc01 : c0 = 0 ∧ c1 = 0 := by
        have hpair : LinearIndependent ℝ ![a z0, a i] := by
          have := ha_li.comp ![z0, i] (fun x y hxy ↦ by
            fin_cases x <;> fin_cases y <;> simp_all [hne_idx.symm])
          convert this using 1; ext t; fin_cases t <;> rfl
        have hlin0 := Fintype.linearIndependent_iff.mp hpair ![c0, c1] (by
          simpa [Fin.sum_univ_two] using hcomb)
        exact ⟨hlin0 0, hlin0 1⟩
      have hw0_zero : w0 = 0 := by
        ext r
        have hr_lt : r.1 < d := r.2
        by_cases hr : r.1 < d - 1
        · exact h0 ⟨r.1, hr⟩
        · have hreq : r = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hreq]
          have : (w0 ⟨d - 1, by omega⟩ : ℝ) = 0 := by linarith [hc01.2]
          exact_mod_cast this
      have ha0 : a z0 = 0 := by
        rw [← hw0, hw0_zero]
        ext r
        simp [mulVec, dotProduct]
      exact ha_li.ne_zero z0 ha0
    have hbound : ∀ (j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) (w : Fin d → ℤ),
        WithLp.toLp 2 ((candBasis k d)⁻¹ᵀ *ᵥ fun r ↦ (w r : ℝ)) = a j →
        (∃ r : Fin (d - 1), w ⟨r.1, by omega⟩ ≠ 0) →
        Real.sqrt 2 * (kappa k : ℝ) ≤
          ZLattice.successiveMin ((candBasis k d)⁻¹ᵀ).euclideanColLattice
            (ConvexBody.euclideanUnitBall d) j := fun j w hw hne ↦ by
      have hge : 2 * (kappa k : ℝ) ^ 2 ≤ ((w ⬝ᵥ (candGramInt k d *ᵥ w) : ℤ) : ℝ) := by
        exact_mod_cast dotProduct_candGramInt_ge hk hd1 hd8 hne
      rw [← norm_sq_toLp_candBasis_inv_transpose_mulVec hk hd1 hd8 w, hw,
        ← ConvexBody.gauge_euclideanUnitBall (a j), (ha_mem j).2] at hge
      have hsq : (Real.sqrt 2 * (kappa k : ℝ)) ^ 2 = 2 * (kappa k : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hnonneg : 0 ≤ ZLattice.successiveMin ((candBasis k d)⁻¹ᵀ).euclideanColLattice
          (ConvexBody.euclideanUnitBall d) j := ZLattice.successiveMin_nonneg _ _ _
      nlinarith
    rcases hpref with h0 | h1
    · exact (hbound z0 w0 hw0 h0).trans
        (ZLattice.monotone_successiveMin _ hK0 (show z0 ≤ i from Nat.zero_le _))
    · exact hbound i w1 hw1 h1

end DualSuccessiveMinima

section PrimalAndUnitVolumeScaling

/-- Transference lower bound: for any invertible $d \times d$ matrix $B$ ($d \ge 1$),
$1 \le \gamma_1(B)\,\gamma_d(B^{-T})$. -/
theorem one_le_successiveMin_zero_mul_last_dual {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    1 ≤ ZLattice.successiveMin B.euclideanColLattice
          (ConvexBody.euclideanUnitBall d) ⟨0, by simp; omega⟩ *
        ZLattice.successiveMin B⁻¹ᵀ.euclideanColLattice
          (ConvexBody.euclideanUnitBall d) ⟨d - 1, by simp; omega⟩ := by
  have hd_pos : 0 < d := by omega
  have hBd : B⁻¹ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hB
  have : DiscreteTopology B.euclideanColLattice := Matrix.discreteTopology_euclideanColLattice hB
  have : IsZLattice ℝ B.euclideanColLattice := Matrix.isZLattice_euclideanColLattice hB
  have : DiscreteTopology B⁻¹ᵀ.euclideanColLattice :=
    Matrix.discreteTopology_euclideanColLattice hBd
  have : IsZLattice ℝ B⁻¹ᵀ.euclideanColLattice := Matrix.isZLattice_euclideanColLattice hBd
  have hK0 := ConvexBody.zero_mem_interior_euclideanUnitBall d
  obtain ⟨x, hxL, hxne, hxnorm⟩ := ZLattice.exists_norm_eq_successiveMin_zero_euclideanUnitBall
    (L := B.euclideanColLattice) hd_pos
  obtain ⟨z, hzx⟩ := (Matrix.mem_euclideanColLattice_iff B x).mp hxL
  obtain ⟨a, ha_li, ha_mem⟩ :=
    ZLattice.exists_linearIndependent_gauge_eq_successiveMin B⁻¹ᵀ.euclideanColLattice hK0
  have hinner_eq : ∀ (j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) (w : Fin d → ℤ),
      WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun r ↦ (w r : ℝ)) = a j →
      ⟪x, a j⟫_ℝ = ((z ⬝ᵥ w : ℤ) : ℝ) := fun j w hw ↦ by
    rw [← hzx, ← hw, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    have hmul : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB)
    have hBB : Bᵀ * B⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hBB, one_mulVec, dotProduct_comm]
    simp [dotProduct]
  have hex : ∃ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))), ⟪x, a j⟫_ℝ ≠ 0 := by
    by_contra hall
    push Not at hall
    have : Nonempty (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :=
      ⟨⟨0, by simp; omega⟩⟩
    have hspan : Submodule.span ℝ (Set.range a) = ⊤ :=
      ha_li.span_eq_top_of_card_eq_finrank (by simp)
    have hx_mem : x ∈ Submodule.span ℝ (Set.range a) := by rw [hspan]; trivial
    have hxx : ⟪x, x⟫_ℝ = 0 := by
      refine Submodule.span_induction (p := fun y _ ↦ ⟪x, y⟫_ℝ = 0)
        (fun y hy ↦ ?_) (inner_zero_right x)
        (fun y₁ y₂ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
        (fun c y _ hy ↦ by rw [inner_smul_right, hy, mul_zero]) hx_mem
      obtain ⟨j, rfl⟩ := hy
      exact hall j
    exact hxne (inner_self_eq_zero.mp hxx)
  obtain ⟨j, hj⟩ := hex
  obtain ⟨w, hw⟩ := (Matrix.mem_euclideanColLattice_iff B⁻¹ᵀ (a j)).mp (ha_mem j).1
  have hint := hinner_eq j w hw
  have hzw_ne : z ⬝ᵥ w ≠ 0 := fun h0 ↦ hj (by rw [hint, h0, Int.cast_zero])
  have hone_le : (1 : ℝ) ≤ |⟪x, a j⟫_ℝ| := by
    rw [hint]; exact_mod_cast Int.one_le_abs hzw_ne
  have hcs : |⟪x, a j⟫_ℝ| ≤ ‖x‖ * ‖a j‖ := abs_real_inner_le_norm x (a j)
  have haj_norm : ‖a j‖ = ZLattice.successiveMin B⁻¹ᵀ.euclideanColLattice
      (ConvexBody.euclideanUnitBall d) j := by
    rw [← ConvexBody.gauge_euclideanUnitBall, (ha_mem j).2]
  have hmono : ZLattice.successiveMin B⁻¹ᵀ.euclideanColLattice
      (ConvexBody.euclideanUnitBall d) j ≤
      ZLattice.successiveMin B⁻¹ᵀ.euclideanColLattice
        (ConvexBody.euclideanUnitBall d) ⟨d - 1, by simp; omega⟩ :=
    ZLattice.monotone_successiveMin _ hK0 (show j ≤ ⟨d - 1, by simp; omega⟩ from by
      change j.1 ≤ d - 1; have := j.2; simp at this; omega)
  have hx0_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
  calc (1 : ℝ) ≤ |⟪x, a j⟫_ℝ| := hone_le
    _ ≤ ‖x‖ * ‖a j‖ := hcs
    _ ≤ ‖x‖ * ZLattice.successiveMin B⁻¹ᵀ.euclideanColLattice
          (ConvexBody.euclideanUnitBall d) ⟨d - 1, by simp; omega⟩ := by
        rw [haj_norm]; exact mul_le_mul_of_nonneg_left hmono hx0_nonneg
    _ = ZLattice.successiveMin B.euclideanColLattice
          (ConvexBody.euclideanUnitBall d) ⟨0, by simp; omega⟩ *
        ZLattice.successiveMin B⁻¹ᵀ.euclideanColLattice
          (ConvexBody.euclideanUnitBall d) ⟨d - 1, by simp; omega⟩ := by rw [hxnorm]

/-- Primal Gram identity `(candBasis k d)ᵀ * candBasis k d = (candGram k d)⁻¹`. -/
theorem candBasis_transpose_mul_self {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    (candBasis k d)ᵀ * candBasis k d = (candGram k d)⁻¹ := by
  have hB := candBasis_det_ne_zero hk hd1 hd8
  have hmul : (candGram k d) * ((candBasis k d)ᵀ * candBasis k d) = 1 := by
    rw [← candBasis_inv_mul_inv_transpose hk hd1 hd8, Matrix.mul_assoc,
      ← Matrix.mul_assoc (candBasis k d)⁻¹ᵀ, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB), Matrix.transpose_one,
      Matrix.one_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB)]
  have hG := (det_candGram_pos hk hd1 hd8).ne'
  calc (candBasis k d)ᵀ * candBasis k d
      = ((candGram k d)⁻¹ * candGram k d) * ((candBasis k d)ᵀ * candBasis k d) := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG), Matrix.one_mul]
    _ = (candGram k d)⁻¹ * (candGram k d * ((candBasis k d)ᵀ * candBasis k d)) := by
        rw [Matrix.mul_assoc]
    _ = (candGram k d)⁻¹ := by rw [hmul, Matrix.mul_one]

/-- Exact `(0, 0)` cofactor identity for the inverse candidate Gram matrix:
`(candGram k d)⁻¹ 0 0 = det (candGram k (d - 1)) / det (candGram k d)` for `2 ≤ d ≤ 8`. -/
theorem candGram_inv_zero_zero {k d : ℕ} (hk : 1 ≤ k) (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    (candGram k d)⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ =
      (candGram k (d - 1)).det / (candGram k d).det := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hGpos : 0 < (candGram k (m + 1)).det := det_candGram_pos hk (by omega) hd8
  have hsub : (candGram k (m + 1)).submatrix Fin.succ Fin.succ = candGram k m := by
    ext i j
    simp only [Matrix.submatrix_apply, candGram_apply hd8, candGram_apply (by omega : m ≤ 8)]
    congr 1 <;> (ext; simp; omega)
  have hadj : (candGram k (m + 1)).adjugate 0 0 = (candGram k m).det := by
    rw [Matrix.adjugate_apply, Matrix.det_succ_row_zero]
    rw [Fin.sum_univ_succ]
    have hrest : ∑ j : Fin m, (-1 : ℝ) ^ (j.succ : ℕ) *
        (candGram k (m + 1)).updateRow 0 (Pi.single 0 1) 0 j.succ *
        ((candGram k (m + 1)).updateRow 0 (Pi.single 0 1) |>.submatrix Fin.succ
          j.succ.succAbove).det = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp [Matrix.updateRow_self, Fin.succ_ne_zero]
    rw [hrest, add_zero]
    have h0sub : ((candGram k (m + 1)).updateRow 0 (Pi.single 0 1)).submatrix
        Fin.succ (Fin.succAbove 0) = (candGram k (m + 1)).submatrix Fin.succ Fin.succ := by
      ext i j
      simp [Fin.succAbove_zero]
    rw [h0sub, hsub]
    simp [Matrix.updateRow_self]
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  change (candGram k (m + 1)).det⁻¹ * (candGram k (m + 1)).adjugate 0 0 =
    (candGram k m).det / (candGram k (m + 1)).det
  rw [hadj, div_eq_inv_mul]

/-- Lower bound on the primal shortest vector length from transference:
`1 / (√2 κ(k)) ≤ γ₁(candBasis k d)` for `1 ≤ k`, `2 ≤ d ≤ 8`. -/
theorem successiveMin_zero_candBasis_ge {k d : ℕ} (hk : 1 ≤ k) (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    1 / (Real.sqrt 2 * (kappa k : ℝ)) ≤
      ZLattice.successiveMin (candBasis k d).euclideanColLattice
        (ConvexBody.euclideanUnitBall d) ⟨0, by simp; omega⟩ := by
  have hd1 : 1 ≤ d := by omega
  have htr := one_le_successiveMin_zero_mul_last_dual hd1 (candBasis_det_ne_zero hk hd1 hd8)
  have hdual := successiveMin_pos_candDual hk hd2 hd8 ⟨d - 1, by simp; omega⟩ (by dsimp; omega)
  rw [hdual] at htr
  have hpos : 0 < Real.sqrt 2 * (kappa k : ℝ) := by
    have : (0 : ℝ) < (kappa k : ℝ) := by exact_mod_cast kappa_pos_of_pos hk
    positivity
  rwa [div_le_iff₀ hpos]

/-- Upper bound on the primal shortest vector length from the first basis column `candBasis k d e₀`:
`γ₁(candBasis k d) ≤ √(det G_{k,d-1} / det G_{k,d})` for `1 ≤ k`, `2 ≤ d ≤ 8`. -/
theorem successiveMin_zero_candBasis_le {k d : ℕ} (hk : 1 ≤ k) (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    ZLattice.successiveMin (candBasis k d).euclideanColLattice
        (ConvexBody.euclideanUnitBall d) ⟨0, by simp; omega⟩ ≤
      Real.sqrt ((candGram k (d - 1)).det / (candGram k d).det) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : 0 < d := by omega
  have hB := candBasis_det_ne_zero hk hd1 hd8
  have : DiscreteTopology (candBasis k d).euclideanColLattice :=
    Matrix.discreteTopology_euclideanColLattice hB
  have : IsZLattice ℝ (candBasis k d).euclideanColLattice :=
    Matrix.isZLattice_euclideanColLattice hB
  let w : Fin d → ℤ := Pi.single (M := fun _ : Fin d ↦ ℤ) ⟨0, hd_pos⟩ 1
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (candBasis k d *ᵥ fun i ↦ (w i : ℝ))
  have hxL : x ∈ (candBasis k d).euclideanColLattice :=
    (Matrix.mem_euclideanColLattice_iff _ x).mpr ⟨w, rfl⟩
  have hxnorm_sq : ‖x‖ ^ 2 = (candGram k (d - 1)).det / (candGram k d).det := by
    have h1 : ‖x‖ ^ 2 = (candBasis k d *ᵥ fun i ↦ (w i : ℝ)) ⬝ᵥ
        (candBasis k d *ᵥ fun i ↦ (w i : ℝ)) := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [x, dotProduct, Real.norm_eq_abs, sq]
    rw [h1, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      candBasis_transpose_mul_self hk hd1 hd8, dotProduct_comm]
    have hdot : (fun i : Fin d ↦ (w i : ℝ)) ⬝ᵥ ((candGram k d)⁻¹ *ᵥ fun i : Fin d ↦ (w i : ℝ)) =
        (candGram k d)⁻¹ ⟨0, hd_pos⟩ ⟨0, hd_pos⟩ := by
      simp [w, dotProduct, mulVec, Pi.single_apply]
    rw [hdot, candGram_inv_zero_zero hk hd2 hd8]
  have hratio_pos : 0 < (candGram k (d - 1)).det / (candGram k d).det :=
    div_pos (det_candGram_pos hk (by omega) (by omega)) (det_candGram_pos hk hd1 hd8)
  have hxnorm : ‖x‖ = Real.sqrt ((candGram k (d - 1)).det / (candGram k d).det) := by
    rw [← hxnorm_sq, Real.sqrt_sq (norm_nonneg x)]
  have hxne : x ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hxnorm
    exact (Real.sqrt_pos.mpr hratio_pos).ne' hxnorm.symm
  rw [← hxnorm]
  exact ZLattice.successiveMin_zero_euclideanUnitBall_le_norm
    (candBasis k d).euclideanColLattice hd_pos hxL hxne

/-- Exact primal shortest-vector asymptotic $\gamma_1(B^\circ_{k,d}) = \Theta(k^{-1})$ as
$k \to \infty$ for $2 \le d \le 8$. -/
theorem isTheta_successiveMin_zero_candBasis {d : ℕ} (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    (fun k : ℕ ↦ ZLattice.successiveMin (candBasis k d).euclideanColLattice
        (ConvexBody.euclideanUnitBall d) ⟨0, by simp; omega⟩) =Θ[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-1 : ℝ)) := by
  have hd1 : 1 ≤ d := by omega
  have hP1 : 0 < candDetLeadConst (d - 1) := candDetLeadConst_pos (by omega) (by omega)
  have hPd : 0 < candDetLeadConst d := candDetLeadConst_pos hd1 hd8
  have hlim_ratio : Tendsto (fun k : ℕ ↦
      Real.sqrt ((candGram k (d - 1)).det / (candGram k d).det) * (k : ℝ)) atTop
      (nhds (Real.sqrt (candDetLeadConst (d - 1) / candDetLeadConst d))) := by
    have hnum := tendsto_det_candGram_div_kappa_pow (d := d - 1) (by omega) (by omega)
    have hden := tendsto_det_candGram_div_kappa_pow hd1 hd8
    have hdiv := hnum.div hden hPd.ne'
    have hsqrt := (Real.continuous_sqrt.tendsto _).comp hdiv
    have hinvk := tendsto_kappa_div_nat.inv₀ one_ne_zero
    have hprod : Tendsto (fun k : ℕ ↦
        Real.sqrt (((candGram k (d - 1)).det / (kappa k : ℝ) ^ (2 * (d - 1 - 1))) /
          ((candGram k d).det / (kappa k : ℝ) ^ (2 * (d - 1)))) *
          ((kappa k : ℝ) / (k : ℝ))⁻¹) atTop
        (nhds (Real.sqrt (candDetLeadConst (d - 1) / candDetLeadConst d))) := by
      simpa [inv_one, mul_one] using hsqrt.mul hinvk
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hkappos : (0 : ℝ) < (kappa k : ℝ) := by exact_mod_cast kappa_pos_of_pos hk
    have hpow : (kappa k : ℝ) ^ (2 * (d - 1)) =
        (kappa k : ℝ) ^ (2 * (d - 1 - 1)) * (kappa k : ℝ) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hinner : ((candGram k (d - 1)).det / (kappa k : ℝ) ^ (2 * (d - 1 - 1))) /
        ((candGram k d).det / (kappa k : ℝ) ^ (2 * (d - 1))) =
        ((candGram k (d - 1)).det / (candGram k d).det) * (kappa k : ℝ) ^ 2 := by
      rw [hpow]; field_simp [hkappos.ne']
    rw [hinner, Real.sqrt_mul (div_nonneg (det_candGram_pos hk (by omega) (by omega)).le
      (det_candGram_pos hk hd1 hd8).le), Real.sqrt_sq hkappos.le, inv_div]
    field_simp [hkappos.ne']
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨Real.sqrt (candDetLeadConst (d - 1) / candDetLeadConst d) + 1, ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_ratio 1 zero_lt_one
    filter_upwards [Filter.eventually_ge_atTop 1, Filter.eventually_ge_atTop N] with k hk hkN
    have hclose := hN k hkN
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [Real.dist_eq, abs_lt] at hclose
    have hle := successiveMin_zero_candBasis_le hk hd2 hd8
    have hnonneg : 0 ≤ ZLattice.successiveMin (candBasis k d).euclideanColLattice
        (ConvexBody.euclideanUnitBall d) ⟨0, by simp; omega⟩ :=
      ZLattice.successiveMin_nonneg _ _ _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg,
      Real.rpow_neg_one, abs_of_pos (inv_pos.mpr hkpos)]
    have hmul : ZLattice.successiveMin (candBasis k d).euclideanColLattice
        (ConvexBody.euclideanUnitBall d) ⟨0, by simp; omega⟩ * (k : ℝ) ≤
        Real.sqrt (candDetLeadConst (d - 1) / candDetLeadConst d) + 1 := by
      calc _ ≤ Real.sqrt ((candGram k (d - 1)).det / (candGram k d).det) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hle hkpos.le
        _ ≤ Real.sqrt (candDetLeadConst (d - 1) / candDetLeadConst d) + 1 := by linarith
    rw [← div_eq_mul_inv, le_div_iff₀ hkpos]
    exact hmul
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2 * Real.sqrt 2, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hkap_le : (kappa k : ℝ) ≤ 2 * (k : ℝ) := by
      exact_mod_cast (by rw [kappa_def]; omega : kappa k ≤ 2 * k)
    have hge := successiveMin_zero_candBasis_ge hk hd2 hd8
    have hnonneg : 0 ≤ ZLattice.successiveMin (candBasis k d).euclideanColLattice
        (ConvexBody.euclideanUnitBall d) ⟨0, by simp; omega⟩ :=
      ZLattice.successiveMin_nonneg _ _ _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg_one,
      abs_of_pos (inv_pos.mpr hkpos), abs_of_nonneg hnonneg]
    have hstep : (k : ℝ)⁻¹ ≤ (2 * Real.sqrt 2) * (1 / (Real.sqrt 2 * (kappa k : ℝ))) := by
      have hkap_pos : (0 : ℝ) < (kappa k : ℝ) := by exact_mod_cast kappa_pos_of_pos hk
      have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [one_div, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hkpos,
        div_mul_eq_mul_div, one_le_div (mul_pos hsq2 hkap_pos)]
      nlinarith
    exact hstep.trans (mul_le_mul_of_nonneg_left hge (by positivity))

/-- Unit-volume rescaling factor $\alpha_{k,d} = |\det B^\circ_{k,d}|^{-1/d}$. -/
noncomputable def unitVolScale (k d : ℕ) : ℝ := |(candBasis k d).det| ^ (-(1 : ℝ) / d)

/-- Definitional unfolding of `unitVolScale`. -/
theorem unitVolScale_def (k d : ℕ) :
    unitVolScale k d = |(candBasis k d).det| ^ (-(1 : ℝ) / d) := by rfl

/-- Exact Gram determinant identity $\alpha_{k,d} = (\det G^\circ_{k,d})^{1/(2d)}$ for
`1 ≤ k`, `1 ≤ d ≤ 8`. -/
theorem unitVolScale_eq_det_candGram {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    unitVolScale k d = (candGram k d).det ^ ((1 : ℝ) / (2 * d)) := by
  have hB := candBasis_det_ne_zero hk hd1 hd8
  have hGpos := det_candGram_pos hk hd1 hd8
  have hsq : |(candBasis k d).det| ^ 2 = (candGram k d).det⁻¹ := by
    have hdet := congrArg Matrix.det (candBasis_inv_mul_inv_transpose hk hd1 hd8)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      ← mul_inv, ← sq, ← sq_abs] at hdet
    exact eq_inv_of_mul_eq_one_left
      (by rw [← hdet, mul_inv_cancel₀ (pow_ne_zero 2 (abs_ne_zero.mpr hB))])
  have habs : |(candBasis k d).det| = (candGram k d).det ^ (-(1 : ℝ) / 2) := by
    have h1 := congrArg (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) hsq
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, ← Real.rpow_neg_one,
      ← Real.rpow_mul hGpos.le] at h1
    simpa [neg_div] using h1
  rw [unitVolScale_def, habs, ← Real.rpow_mul hGpos.le]
  congr 1; ring

/-- Positivity of `unitVolScale k d` for `1 ≤ k`, `1 ≤ d ≤ 8`. -/
theorem unitVolScale_pos {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    0 < unitVolScale k d := by
  rw [unitVolScale_def]
  exact Real.rpow_pos_of_pos (abs_pos.mpr (candBasis_det_ne_zero hk hd1 hd8)) _

/-- Invertibility of the unit-volume rescaled candidate basis `unitVolScale k d • candBasis k d`. -/
theorem unitVolScale_smul_candBasis_det_ne_zero {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d)
    (hd8 : d ≤ 8) : (unitVolScale k d • candBasis k d).det ≠ 0 := by
  rw [Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero d (unitVolScale_pos hk hd1 hd8).ne')
    (candBasis_det_ne_zero hk hd1 hd8)

/-- The unit-volume rescaled candidate flat torus has Riemannian total volume `1`. -/
theorem riemannianTotalVolume_unitVolScale_candBasis {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d)
    (hd8 : d ≤ 8) :
    TauCeti.riemannianTotalVolume (TorusModel d)
      (LatticeFlatTorus (unitVolScale_smul_candBasis_det_ne_zero hk hd1 hd8)) = 1 := by
  rw [riemannianTotalVolume_latticeFlatTorus, Matrix.det_smul, Fintype.card_fin, abs_mul,
    abs_pow, abs_of_pos (unitVolScale_pos hk hd1 hd8), unitVolScale_def,
    ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hBpos : 0 < |(candBasis k d).det| := abs_pos.mpr (candBasis_det_ne_zero hk hd1 hd8)
  rw [show (-(1 : ℝ) / d) * d = -1 by field_simp [hdne], Real.rpow_neg_one,
    inv_mul_cancel₀ hBpos.ne']

/-- Asymptotic scaling $\alpha_{k,d} = \Theta(k^{(d-1)/d})$ as $k \to \infty$ for
$2 \le d \le 8$. -/
theorem isTheta_unitVolScale {d : ℕ} (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    (fun k : ℕ ↦ unitVolScale k d) =Θ[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (((d - 1 : ℕ) : ℝ) / d)) := by
  have hd1 : 1 ≤ d := by omega
  have hPpos := candDetLeadConst_pos hd1 hd8
  have hdet := tendsto_det_candGram_div_kappa_pow hd1 hd8
  have h1 : Tendsto (fun k : ℕ ↦
      ((candGram k d).det / (kappa k : ℝ) ^ (2 * (d - 1))) ^ ((1 : ℝ) / (2 * d))) atTop
      (nhds ((candDetLeadConst d) ^ ((1 : ℝ) / (2 * d)))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hPpos.ne')).tendsto.comp hdet
  have h2 : Tendsto (fun k : ℕ ↦
      ((kappa k : ℝ) / (k : ℝ)) ^ (((d - 1 : ℕ) : ℝ) / d)) atTop (nhds 1) := by
    have h2' : Tendsto (fun k : ℕ ↦
        ((kappa k : ℝ) / (k : ℝ)) ^ (((d - 1 : ℕ) : ℝ) / d)) atTop
        (nhds ((1 : ℝ) ^ (((d - 1 : ℕ) : ℝ) / d))) :=
      (Real.continuousAt_rpow_const (1 : ℝ) (((d - 1 : ℕ) : ℝ) / d)
        (Or.inl one_ne_zero)).tendsto.comp tendsto_kappa_div_nat
    simpa [Real.one_rpow] using h2'
  have hlim : Tendsto (fun k : ℕ ↦ unitVolScale k d / (k : ℝ) ^ (((d - 1 : ℕ) : ℝ) / d)) atTop
      (nhds ((candDetLeadConst d) ^ ((1 : ℝ) / (2 * d)))) := by
    have hprod : Tendsto (fun k : ℕ ↦
        ((candGram k d).det / (kappa k : ℝ) ^ (2 * (d - 1))) ^ ((1 : ℝ) / (2 * d)) *
          ((kappa k : ℝ) / (k : ℝ)) ^ (((d - 1 : ℕ) : ℝ) / d)) atTop
        (nhds ((candDetLeadConst d) ^ ((1 : ℝ) / (2 * d)))) := by
      simpa [mul_one] using h1.mul h2
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hkappos : (0 : ℝ) < (kappa k : ℝ) := by exact_mod_cast kappa_pos_of_pos hk
    have hGpos := det_candGram_pos hk hd1 hd8
    have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    rw [unitVolScale_eq_det_candGram hk hd1 hd8,
      Real.div_rpow hGpos.le (pow_nonneg hkappos.le _) _,
      Real.div_rpow hkappos.le hkpos.le _, ← Real.rpow_natCast (kappa k : ℝ),
      ← Real.rpow_mul hkappos.le]
    have hexp : ((2 * (d - 1) : ℕ) : ℝ) * (1 / (2 * (d : ℝ))) = ((d - 1 : ℕ) : ℝ) / (d : ℝ) := by
      push_cast; field_simp [hdne]
    rw [hexp]
    have hne : (kappa k : ℝ) ^ (((d - 1 : ℕ) : ℝ) / d) ≠ 0 := (Real.rpow_pos_of_pos hkappos _).ne'
    field_simp [hne]
  exact isTheta_of_tendsto_div_pos (Real.rpow_pos_of_pos hPpos _)
    (by filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        exact Real.rpow_pos_of_pos (by exact_mod_cast hk) _) hlim

/-- Positive homogeneity of successive minima under matrix scaling:
$\gamma_i(c B) = c\,\gamma_i(B)$ for $c > 0$. -/
theorem successiveMin_smul_euclideanColLattice {d : ℕ} {c : ℝ} (hc : 0 < c)
    (B : Matrix (Fin d) (Fin d) ℝ) (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    ZLattice.successiveMin (c • B).euclideanColLattice (ConvexBody.euclideanUnitBall d) i =
      c * ZLattice.successiveMin B.euclideanColLattice (ConvexBody.euclideanUnitBall d) i := by
  let f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hf_inj : Function.Injective f := fun x y hxy ↦
    smul_right_injective _ hc.ne' (by simpa [f] using hxy)
  have hmap_L : B.euclideanColLattice.map ((f : _ →ₗ[ℝ] _).restrictScalars ℤ) =
      (c • B).euclideanColLattice := by
    ext x
    simp only [Submodule.mem_map, Matrix.mem_euclideanColLattice_iff]
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      refine ⟨z, ?_⟩
      ext r; simp [f, smul_mulVec]
    · rintro ⟨z, rfl⟩
      refine ⟨WithLp.toLp 2 (B *ᵥ fun j ↦ (z j : ℝ)), ⟨z, rfl⟩, ?_⟩
      ext r; simp [f, smul_mulVec]
  have hmap_K : (ConvexBody.euclideanUnitBall d).map f = c • ConvexBody.euclideanUnitBall d := by
    ext x
    simp only [ConvexBody.coe_map, Set.mem_image, ConvexBody.coe_smul, Set.mem_smul_set]
    rfl
  have h := ZLattice.successiveMin_map B.euclideanColLattice (ConvexBody.euclideanUnitBall d)
    hf_inj (i := i) (j := i) rfl
  rw [hmap_L, hmap_K, ZLattice.successiveMin_smul _ _ hc] at h
  exact (div_eq_iff hc.ne').mp h |>.trans (mul_comm _ _)

/-- Asymptotic shortest vector (injectivity radius) of the unit-volume rescaled candidate torus:
$\gamma_1(\alpha_{k,d} B^\circ_{k,d}) = \Theta(k^{-1/d})$ as $k \to \infty$ for $2 \le d \le 8$. -/
theorem isTheta_successiveMin_zero_unitVolScale_candBasis {d : ℕ} (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    (fun k : ℕ ↦ ZLattice.successiveMin ((unitVolScale k d) • candBasis k d).euclideanColLattice
        (ConvexBody.euclideanUnitBall d) ⟨0, by simp; omega⟩) =Θ[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-(1 : ℝ) / d)) := by
  have hd1 : 1 ≤ d := by omega
  have hmul := (isTheta_unitVolScale hd2 hd8).mul (isTheta_successiveMin_zero_candBasis hd2 hd8)
  have hL : (fun k : ℕ ↦ ZLattice.successiveMin
      ((unitVolScale k d) • candBasis k d).euclideanColLattice
      (ConvexBody.euclideanUnitBall d) ⟨0, by simp; omega⟩) =ᶠ[atTop]
      (fun k : ℕ ↦ unitVolScale k d *
        ZLattice.successiveMin (candBasis k d).euclideanColLattice
          (ConvexBody.euclideanUnitBall d) ⟨0, by simp; omega⟩) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact successiveMin_smul_euclideanColLattice (unitVolScale_pos hk hd1 hd8) (candBasis k d) _
  have hR : (fun k : ℕ ↦ (k : ℝ) ^ (((d - 1 : ℕ) : ℝ) / d) * (k : ℝ) ^ (-1 : ℝ)) =ᶠ[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-(1 : ℝ) / d)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hdsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
    rw [← Real.rpow_add hkpos]
    congr 1; rw [hdsub]; field_simp [hdne]; ring
  exact hL.trans_isTheta (hmul.trans_eventuallyEq hR)

end PrimalAndUnitVolumeScaling

end Papers.arxiv_2202_08351
