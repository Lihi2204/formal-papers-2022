module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoshu Zeng, Roger Ghanem, "Projection
   pursuit adaptation on polynomial chaos expansions", arXiv:2211.13420,
   https://arxiv.org/abs/2211.13420, DOI: https://doi.org/10.1016/j.cma.2022.115845. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2211_13420.BasisAdaptation

/-!
# Classical Gaussian Basis Adaptation (`arXiv:2211.13420`, Section 2.2.2)

Formalization of the first-order pilot PCE, Gaussian sensitivity ranking, and Algorithm 1
(`\label{algo1}`, lines 270–302) of Xiaoshu Zeng and Roger Ghanem, *Projection pursuit adaptation
on polynomial chaos expansions* (`arXiv:2211.13420`, `PPA.tex`):

## Main declarations

- **First-order pilot PCE & Gaussian coefficients**: `Papers.«arxiv-2211.13420».eIdx`,
  `Papers.«arxiv-2211.13420».multiIndexDeg_eIdx`,
  `Papers.«arxiv-2211.13420».eIdx_mem_pceIndexSet_one`,
  `Papers.«arxiv-2211.13420».pceIndexSet_one_cases`,
  `Papers.«arxiv-2211.13420».normHermiteFun_eIdx`,
  `Papers.«arxiv-2211.13420».gaussianCoeffs`,
  `Papers.«arxiv-2211.13420».coeFn_truncatedPCE_one`,
  `Papers.«arxiv-2211.13420».norm_truncatedPCE_one_sq`.
- **Sensitivity ranking, Algorithm 1, and Erratum 1**:
  `Papers.«arxiv-2211.13420».sensitivityPerm`,
  `Papers.«arxiv-2211.13420».antitone_abs_comp_sensitivityPerm`,
  `Papers.«arxiv-2211.13420».classicalRawRows`,
  `Papers.«arxiv-2211.13420».classicalRawMatrix`,
  `Papers.«arxiv-2211.13420».classicalAdaptMatrix`,
  `Papers.«arxiv-2211.13420».linearIndependent_classicalRawRows_iff`,
  `Papers.«arxiv-2211.13420».classicalAdaptMatrix_mul_transpose`,
  `Papers.«arxiv-2211.13420».classicalAdaptMatrix_row_zero`,
  `Papers.«arxiv-2211.13420».norm_classicalAdaptMatrix_row_zero`,
  `Papers.«arxiv-2211.13420».classicalRawMatrix_degenerate_fin2`.
- **Repaired Algorithm 1 and first-order Gaussian concentration**:
  `Papers.«arxiv-2211.13420».repairedClassicalRawRows`,
  `Papers.«arxiv-2211.13420».repairedClassicalRawMatrix`,
  `Papers.«arxiv-2211.13420».repairedClassicalAdaptMatrix`,
  `Papers.«arxiv-2211.13420».linearIndependent_repairedClassicalRawRows_iff`,
  `Papers.«arxiv-2211.13420».repairedClassicalAdaptMatrix_mul_transpose`,
  `Papers.«arxiv-2211.13420».repairedClassicalAdaptMatrix_row_zero`,
  `Papers.«arxiv-2211.13420».norm_repairedClassicalAdaptMatrix_row_zero`,
  `Papers.«arxiv-2211.13420».pceCoeff_rotatedPCE_repairedClassicalAdaptMatrix`,
  `Papers.«arxiv-2211.13420».repairedClassicalAdaptMatrix_fin2`.

## Source correspondence

- `PPA.tex` Section 2.2.2 (lines 270–302): `\eqref{eq:gauss_adapt}`, Algorithm 1 (`\label{algo1}`),
  and first-order Gaussian energy concentration in $\eta_1$ (cf. `\eqref{eq:pilot}` at line 331).

## Formalization notes

- **Algorithm 1 index overlap (`\label{algo1}`)**:
  The printed Algorithm 1 puts `v` in row `0` and unit vectors `e_{π(0)}, ..., e_{π(n-1)}`
  (via `k.castSucc` for `k : Fin n`) in rows `1 .. n`, omitting the least-sensitive
  coordinate `π(n)` and duplicating `e_{π(0)}` whenever `v` is sparse (e.g., `v = ![1, 0]`
  on `Fin 2`, where `π = id` so row `0` and row `1` both equal `e_0`). Thus the raw rows
  are linearly dependent whenever `∃ i, v i = 0`, causing `gramSchmidtNormed` to produce zero
  rows and fail row orthonormality (`A * Aᵀ ≠ 1`). Replacing `k.castSucc` with `k.succ` drops
  the most-sensitive direction `e_{π(0)}` instead, restoring linear independence iff `v ≠ 0`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2211_13420

local notation "γ[" ι "]" =>
  Measure.pi (fun _ : ι ↦ (ProbabilityTheory.gaussianReal 0 1 : Measure ℝ))

private lemma coeFn_sum_smul_lp {ι α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, c i • f i : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, c i * (f i : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert j t hjt ih =>
    simp only [Finset.sum_insert hjt]
    have hadd := Lp.coeFn_add (c j • f j) (∑ m ∈ t, c m • f m)
    have hsmul := Lp.coeFn_smul (c j) (f j)
    filter_upwards [hadd, hsmul, ih] with x hxadd hxsmul hxih
    rw [hxadd, Pi.add_apply, hxsmul, Pi.smul_apply, smul_eq_mul, hxih]

/-! ### Section 1: First-order pilot PCE & Gaussian coefficients -/

/-- The `i`-th first-order multi-index `Pi.single i 1 : Fin d → ℕ`. -/
def eIdx {d : ℕ} (i : Fin d) : Fin d → ℕ := Pi.single i 1

lemma eIdx_def {d : ℕ} (i : Fin d) : eIdx i = Pi.single i 1 := rfl

@[simp, grind =]
lemma eIdx_apply {d : ℕ} (i j : Fin d) : eIdx i j = if j = i then 1 else 0 := by
  simp [eIdx, Pi.single_apply]

lemma eIdx_injective {d : ℕ} : Function.Injective (@eIdx d) := by
  intro i j hij
  have h := congr_fun hij i
  simp only [eIdx_apply, ↓reduceIte] at h
  by_contra hne
  simp [hne] at h

@[simp]
lemma eIdx_inj {d : ℕ} (i j : Fin d) : eIdx i = eIdx j ↔ i = j :=
  eIdx_injective.eq_iff

@[simp]
lemma eIdx_ne_zero {d : ℕ} (i : Fin d) : eIdx i ≠ 0 := by
  intro h
  have hi := congr_fun h i
  simp [eIdx_apply] at hi

/-- Every first-order multi-index `eIdx i` has total degree `1`. -/
@[grind =]
lemma multiIndexDeg_eIdx {d : ℕ} (i : Fin d) :
    ProbabilityTheory.multiIndexDeg (eIdx i) = 1 := by
  rw [ProbabilityTheory.multiIndexDeg_apply]
  simp [eIdx_apply]

/-- Every first-order multi-index `eIdx i` lies in `pceIndexSet d 1`. -/
lemma eIdx_mem_pceIndexSet_one {d : ℕ} (i : Fin d) : eIdx i ∈ pceIndexSet d 1 := by
  rw [mem_pceIndexSet_iff, multiIndexDeg_eIdx]

/-- Any multi-index in `pceIndexSet d 1` is either `0` or a first-order multi-index `eIdx i`. -/
lemma pceIndexSet_one_cases {d : ℕ} {α : Fin d → ℕ} (hα : α ∈ pceIndexSet d 1) :
    α = 0 ∨ ∃ i, α = eIdx i := by
  rw [mem_pceIndexSet_iff] at hα
  by_cases h0 : ProbabilityTheory.multiIndexDeg α = 0
  · left
    ext j
    rw [ProbabilityTheory.multiIndexDeg_apply] at h0
    exact Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j)
  · right
    have h1 : ProbabilityTheory.multiIndexDeg α = 1 := by omega
    rw [ProbabilityTheory.multiIndexDeg_apply] at h1
    have hne : ∃ i, α i ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply h0
      rw [ProbabilityTheory.multiIndexDeg_apply]
      exact Finset.sum_eq_zero (fun i _ ↦ hnone i)
    rcases hne with ⟨i, hi⟩
    refine ⟨i, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      have hle : α j ≤ ∑ m : Fin d, α m :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      rw [h1] at hle
      simp only [eIdx_apply, ↓reduceIte]
      omega
    · have hsum : α i + α j ≤ ∑ m : Fin d, α m := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        exact Nat.add_le_add_left
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
          (α i)
      rw [h1] at hsum
      simp only [eIdx_apply, hji, ↓reduceIte]
      omega

/-- Evaluating the normalized multivariate Hermite polynomial at `eIdx k` yields `x k`. -/
@[simp, grind =]
lemma normHermiteFun_eIdx {d : ℕ} (k : Fin d) (x : Fin d → ℝ) :
    normHermiteFun (eIdx k) x = x k := by
  rw [normHermiteFun_apply]
  have hnum : ∏ j : Fin d, Polynomial.aeval (x j) (Polynomial.hermite (eIdx k j)) = x k := by
    rw [Finset.prod_eq_single k]
    · simp [eIdx_apply]
    · intro j _ hjk
      simp [eIdx_apply, hjk, Polynomial.hermite_zero]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  have hden : ∏ j : Fin d, Real.sqrt (eIdx k j).factorial = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp [eIdx_apply]
    · simp [eIdx_apply, hjk]
  have hdiv :
      (∏ i : Fin d, Polynomial.aeval (x i) (Polynomial.hermite (eIdx k i)) /
          Real.sqrt (eIdx k i).factorial) =
        (∏ i : Fin d, Polynomial.aeval (x i) (Polynomial.hermite (eIdx k i))) /
          (∏ i : Fin d, Real.sqrt (eIdx k i).factorial) :=
    Finset.prod_div_distrib _ _
  rw [hdiv, hnum, hden, div_one]

/-- First-order Gaussian PCE coefficients `(pceCoeff Y (eIdx i))_{i : Fin d}`. -/
def gaussianCoeffs {d : ℕ} (Y : Lp ℝ 2 γ[Fin d]) (i : Fin d) : ℝ :=
  pceCoeff Y (eIdx i)

lemma gaussianCoeffs_def {d : ℕ} (Y : Lp ℝ 2 γ[Fin d]) :
    gaussianCoeffs Y = fun i ↦ pceCoeff Y (eIdx i) := rfl

@[simp, grind =]
lemma gaussianCoeffs_apply {d : ℕ} (Y : Lp ℝ 2 γ[Fin d]) (i : Fin d) :
    gaussianCoeffs Y i = pceCoeff Y (eIdx i) := rfl

lemma pceIndexSet_one_eq_insert_image (d : ℕ) :
    pceIndexSet d 1 = insert 0 ((Finset.univ : Finset (Fin d)).image eIdx) := by
  ext α
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hα
    rcases pceIndexSet_one_cases hα with rfl | ⟨i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · rw [mem_pceIndexSet_iff]
      simp [ProbabilityTheory.multiIndexDeg_apply]
    · exact eIdx_mem_pceIndexSet_one i

/-- The order-1 truncated PCE evaluates a.e. to `c₀ + ∑ i, gaussianCoeffs Y i * x i`. -/
lemma coeFn_truncatedPCE_one {d : ℕ} (Y : Lp ℝ 2 γ[Fin d]) :
    (truncatedPCE 1 Y : (Fin d → ℝ) → ℝ) =ᵐ[γ[Fin d]]
      fun x ↦ pceCoeff Y 0 + ∑ i : Fin d, gaussianCoeffs Y i * x i := by
  have hsum : truncatedPCE 1 Y =
      pceCoeff Y 0 • TauCeti.gaussianHermitePiBasis ℝ (Fin d) 0 +
        ∑ i : Fin d, gaussianCoeffs Y i • TauCeti.gaussianHermitePiBasis ℝ (Fin d) (eIdx i) := by
    rw [truncatedPCE_eq_sum 1 Y, pceIndexSet_one_eq_insert_image]
    have h0_not_mem : (0 : Fin d → ℕ) ∉ (Finset.univ : Finset (Fin d)).image eIdx := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      exact eIdx_ne_zero i hi
    rw [Finset.sum_insert h0_not_mem, Finset.sum_image (fun i _ j _ hij ↦ eIdx_injective hij)]
    rfl
  rw [hsum]
  have hadd := Lp.coeFn_add (pceCoeff Y 0 • TauCeti.gaussianHermitePiBasis ℝ (Fin d) 0)
    (∑ i : Fin d, gaussianCoeffs Y i • TauCeti.gaussianHermitePiBasis ℝ (Fin d) (eIdx i))
  have hsm0 := Lp.coeFn_smul (pceCoeff Y 0) (TauCeti.gaussianHermitePiBasis ℝ (Fin d) 0)
  have hsum_ae := coeFn_sum_smul_lp (Finset.univ : Finset (Fin d)) (gaussianCoeffs Y)
    (fun i ↦ TauCeti.gaussianHermitePiBasis ℝ (Fin d) (eIdx i))
  have hcoord : ∀ᵐ x ∂γ[Fin d], ∀ i : Fin d,
      (TauCeti.gaussianHermitePiBasis ℝ (Fin d) (eIdx i) : (Fin d → ℝ) → ℝ) x = x i :=
    ae_all_iff.mpr fun i ↦ by
      filter_upwards [coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := d) (eIdx i)] with x hx
      rw [hx, normHermiteFun_eIdx]
  filter_upwards [hadd, hsm0, hsum_ae, coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := d) 0,
    hcoord] with x hx1 hx2 hx3 hx0 hxc
  rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hx0, normHermiteFun_zero, mul_one, hx3]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hxc i]

/-- Squared $L^2(\gamma^d)$ norm of the order-1 truncated pilot PCE. -/
lemma norm_truncatedPCE_one_sq {d : ℕ} (Y : Lp ℝ 2 γ[Fin d]) :
    ‖truncatedPCE 1 Y‖ ^ 2 = pceCoeff Y 0 ^ 2 + ∑ i : Fin d, gaussianCoeffs Y i ^ 2 := by
  rw [norm_truncatedPCE_sq, pceIndexSet_one_eq_insert_image]
  have h0_not_mem : (0 : Fin d → ℕ) ∉ (Finset.univ : Finset (Fin d)).image eIdx := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact eIdx_ne_zero i hi
  rw [Finset.sum_insert h0_not_mem, Finset.sum_image (fun i _ j _ hij ↦ eIdx_injective hij)]
  rfl

/-! ### Section 2: Sensitivity ranking, classical Gaussian adaptation & repaired indexing -/

/-- Permutation sorting coordinates by decreasing absolute magnitude `|v i|`. -/
def sensitivityPerm {d : ℕ} (v : Fin d → ℝ) : Equiv.Perm (Fin d) :=
  Tuple.sortDesc (fun i ↦ |v i|)

lemma sensitivityPerm_def {d : ℕ} (v : Fin d → ℝ) :
    sensitivityPerm v = Tuple.sortDesc (fun i ↦ |v i|) := rfl

/-- The magnitudes `|v (sensitivityPerm v i)|` are antitone in `i`. -/
lemma antitone_abs_comp_sensitivityPerm {d : ℕ} (v : Fin d → ℝ) :
    Antitone (fun i ↦ |v (sensitivityPerm v i)|) :=
  Tuple.antitone_sortDesc (fun i ↦ |v i|)

private lemma abs_sensitivityPerm_last_eq_zero_of_exists_zero {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hzero : ∃ i, v i = 0) : v (sensitivityPerm v (Fin.last n)) = 0 := by
  rcases hzero with ⟨i, hi⟩
  have hle : |v (sensitivityPerm v (Fin.last n))| ≤
      |v (sensitivityPerm v ((sensitivityPerm v).symm i))| :=
    antitone_abs_comp_sensitivityPerm v (Fin.le_last _)
  simp only [Equiv.apply_symm_apply, hi, abs_zero] at hle
  exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

private lemma sensitivityPerm_zero_ne_zero_of_ne_zero {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hv : v ≠ 0) : v (sensitivityPerm v 0) ≠ 0 := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  rcases hex with ⟨i, hi⟩
  have hle : |v (sensitivityPerm v ((sensitivityPerm v).symm i))| ≤
      |v (sensitivityPerm v 0)| :=
    antitone_abs_comp_sensitivityPerm v (Fin.zero_le _)
  simp only [Equiv.apply_symm_apply] at hle
  intro h0
  rw [h0, abs_zero] at hle
  exact hi (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

private lemma sensitivityPerm_unit_fin2 {v : Fin 2 → ℝ} (hv : v = ![1, 0]) :
    sensitivityPerm v 0 = 0 ∧ sensitivityPerm v 1 = 1 := by
  have h0 : sensitivityPerm v 0 = 0 := by
    by_contra hne0
    have hval0 : sensitivityPerm v 0 = 1 := Fin.ext (by omega)
    have hval1 : sensitivityPerm v 1 = 0 := by
      by_contra hne1
      have : sensitivityPerm v 1 = 1 := Fin.ext (by omega)
      exact absurd ((sensitivityPerm v).injective (hval0.trans this.symm)) (by decide)
    have hle := antitone_abs_comp_sensitivityPerm v (by decide : (0 : Fin 2) ≤ 1)
    dsimp only at hle
    rw [hval0, hval1, hv] at hle
    norm_num at hle
  have h1 : sensitivityPerm v 1 = 1 := by
    by_contra hne1
    have : sensitivityPerm v 1 = 0 := Fin.ext (by omega)
    exact absurd ((sensitivityPerm v).injective (h0.trans this.symm)) (by decide)
  exact ⟨h0, h1⟩

/-- Unshifted raw adaptation rows: row `0` is `v` and row `k + 1` is `e_{π(k.castSucc)}`. -/
def classicalRawRows {n : ℕ} (v : Fin (n + 1) → ℝ) : Fin (n + 1) → Fin (n + 1) → ℝ :=
  Fin.cases v (fun k ↦ Pi.single (sensitivityPerm v k.castSucc) 1)

lemma classicalRawRows_def {n : ℕ} (v : Fin (n + 1) → ℝ) :
    classicalRawRows v = Fin.cases v (fun k ↦ Pi.single (sensitivityPerm v k.castSucc) 1) := rfl

@[simp, grind =]
lemma classicalRawRows_zero {n : ℕ} (v : Fin (n + 1) → ℝ) :
    classicalRawRows v 0 = v := rfl

@[simp, grind =]
lemma classicalRawRows_succ {n : ℕ} (v : Fin (n + 1) → ℝ) (k : Fin n) :
    classicalRawRows v k.succ = Pi.single (sensitivityPerm v k.castSucc) 1 := rfl

/-- Raw `(n + 1) × (n + 1)` matrix formed from `classicalRawRows v`. -/
def classicalRawMatrix {n : ℕ} (v : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (classicalRawRows v)

lemma classicalRawMatrix_def {n : ℕ} (v : Fin (n + 1) → ℝ) :
    classicalRawMatrix v = Matrix.of (classicalRawRows v) := rfl

@[simp, grind =]
lemma classicalRawMatrix_apply {n : ℕ} (v : Fin (n + 1) → ℝ) (j i : Fin (n + 1)) :
    classicalRawMatrix v j i = classicalRawRows v j i := rfl

/-- Adaptation matrix produced from `classicalRawRows v` via Gram–Schmidt orthonormalization. -/
def classicalAdaptMatrix {n : ℕ} (v : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (fun j i ↦
    InnerProductSpace.gramSchmidtNormed ℝ (fun k ↦ WithLp.toLp 2 (classicalRawRows v k)) j i)

lemma classicalAdaptMatrix_def {n : ℕ} (v : Fin (n + 1) → ℝ) :
    classicalAdaptMatrix v = Matrix.of (fun j i ↦
      InnerProductSpace.gramSchmidtNormed ℝ (fun k ↦ WithLp.toLp 2 (classicalRawRows v k)) j i) :=
  rfl

@[simp, grind =]
lemma classicalAdaptMatrix_apply {n : ℕ} (v : Fin (n + 1) → ℝ) (j i : Fin (n + 1)) :
    classicalAdaptMatrix v j i =
      InnerProductSpace.gramSchmidtNormed ℝ (fun k ↦ WithLp.toLp 2 (classicalRawRows v k)) j i :=
  rfl

/-- The rows `classicalRawRows v` are linearly independent iff every entry of `v` is nonzero. -/
theorem linearIndependent_classicalRawRows_iff {n : ℕ} (v : Fin (n + 1) → ℝ) :
    LinearIndependent ℝ (fun j ↦ WithLp.toLp 2 (classicalRawRows v j)) ↔ ∀ i, v i ≠ 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli
    by_contra hnot
    push Not at hnot
    have hlast : v (sensitivityPerm v (Fin.last n)) = 0 :=
      abs_sensitivityPerm_last_eq_zero_of_exists_zero hnot
    let g : Fin (n + 1) → ℝ := Fin.cases 1 (fun k : Fin n ↦ -v (sensitivityPerm v k.castSucc))
    have hsum : ∑ j : Fin (n + 1), g j • WithLp.toLp 2 (classicalRawRows v j) = 0 := by
      ext r
      have hr : ∑ j : Fin (n + 1), g j * classicalRawRows v j r = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [g, Fin.cases_zero, Fin.cases_succ, classicalRawRows_zero,
          classicalRawRows_succ, one_mul]
        obtain ⟨j, hj⟩ := (sensitivityPerm v).surjective r
        rw [← hj]
        refine Fin.lastCases ?_ (fun m ↦ ?_) j
        · rw [hlast, zero_add]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hne : (sensitivityPerm v) k.castSucc ≠ (sensitivityPerm v) (Fin.last n) :=
            (sensitivityPerm v).injective.ne (Fin.castSucc_lt_last k).ne
          simp [hne.symm]
        · rw [Finset.sum_eq_single m]
          · simp
          · intro k _ hkm
            have hne : (sensitivityPerm v) k.castSucc ≠ (sensitivityPerm v) m.castSucc :=
              (sensitivityPerm v).injective.ne ((Fin.castSucc_injective n).ne hkm)
            simp [hne.symm]
          · intro hm
            exact False.elim (hm (Finset.mem_univ m))
      simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using hr
    have hg0 := hli g hsum 0
    simp [g] at hg0
  · intro hv g hsum
    have hcoord : ∀ r : Fin (n + 1),
        g 0 * v r + ∑ k : Fin n, g k.succ * classicalRawRows v k.succ r = 0 := by
      intro r
      have hr := congr_arg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z r) hsum
      have hr' : ∑ j : Fin (n + 1), g j * classicalRawRows v j r = 0 := by
        simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using hr
      rw [Fin.sum_univ_succ] at hr'
      exact hr'
    have hg0 : g 0 = 0 := by
      have hlast := hcoord (sensitivityPerm v (Fin.last n))
      have hsum0 : ∑ k : Fin n,
          g k.succ * classicalRawRows v k.succ (sensitivityPerm v (Fin.last n)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : sensitivityPerm v k.castSucc ≠ sensitivityPerm v (Fin.last n) :=
          (sensitivityPerm v).injective.ne (Fin.castSucc_lt_last k).ne
        simp [classicalRawRows_succ, hne.symm]
      rw [hsum0, add_zero] at hlast
      exact (mul_eq_zero.mp hlast).resolve_right (hv (sensitivityPerm v (Fin.last n)))
    intro j
    refine Fin.cases hg0 (fun m ↦ ?_) j
    have hm := hcoord (sensitivityPerm v m.castSucc)
    rw [hg0, zero_mul, zero_add] at hm
    rw [Finset.sum_eq_single m] at hm
    · simpa [classicalRawRows_succ] using hm
    · intro k _ hkm
      have hne : sensitivityPerm v k.castSucc ≠ sensitivityPerm v m.castSucc :=
        (sensitivityPerm v).injective.ne ((Fin.castSucc_injective n).ne hkm)
      simp [classicalRawRows_succ, hne.symm]
    · intro hm'
      exact False.elim (hm' (Finset.mem_univ m))

/-- `classicalAdaptMatrix v` is row-orthonormal whenever every entry of `v` is nonzero. -/
theorem classicalAdaptMatrix_mul_transpose {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, v i ≠ 0) :
    classicalAdaptMatrix v * (classicalAdaptMatrix v)ᵀ = 1 := by
  have hortho := InnerProductSpace.gramSchmidtNormed_orthonormal
    ((linearIndependent_classicalRawRows_iff v).mpr hv)
  have heq : (fun j ↦ WithLp.toLp 2 (classicalAdaptMatrix v j)) =
      InnerProductSpace.gramSchmidtNormed ℝ (fun k ↦ WithLp.toLp 2 (classicalRawRows v k)) := by
    ext j i; rfl
  rw [mul_transpose_eq_one_iff_orthonormal, heq]
  exact hortho

private lemma gramSchmidtNormed_row_zero_eq {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (fun i ↦ InnerProductSpace.gramSchmidtNormed ℝ (fun k ↦ WithLp.toLp 2 (f k)) 0 i) =
      (‖WithLp.toLp 2 (f 0)‖)⁻¹ • f 0 := by
  ext i; simp only [Pi.smul_apply, smul_eq_mul]; dsimp only [InnerProductSpace.gramSchmidtNormed]
  have hgs0 :
      InnerProductSpace.gramSchmidt ℝ (fun k ↦ WithLp.toLp 2 (f k)) 0 = WithLp.toLp 2 (f 0) := by
    rw [InnerProductSpace.gramSchmidt_def, show Finset.Iio (0 : Fin (n + 1)) = ∅ by ext k; simp,
      Finset.sum_empty, sub_zero]
  rw [hgs0]; simp

private lemma norm_inv_smul_row_zero {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    ‖WithLp.toLp 2 ((‖WithLp.toLp 2 v‖)⁻¹ • v)‖ = 1 := by
  have hlp :
      WithLp.toLp 2 ((‖WithLp.toLp 2 v‖)⁻¹ • v) = (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v := rfl
  have hv_ne : WithLp.toLp 2 v ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  rw [hlp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]

/-- Row `0` of `classicalAdaptMatrix v` is the normalized direction vector `v / ‖v‖` (for
`v ≠ 0`). -/
theorem classicalAdaptMatrix_row_zero {n : ℕ} (v : Fin (n + 1) → ℝ) :
    classicalAdaptMatrix v 0 = (‖WithLp.toLp 2 v‖)⁻¹ • v :=
  gramSchmidtNormed_row_zero_eq (classicalRawRows v)

/-- When `v ≠ 0`, row `0` of `classicalAdaptMatrix v` has unit Euclidean norm. -/
theorem norm_classicalAdaptMatrix_row_zero {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    ‖WithLp.toLp 2 (classicalAdaptMatrix v 0)‖ = 1 := by
  rw [classicalAdaptMatrix_row_zero]; exact norm_inv_smul_row_zero hv

/-- On `d = 2` with `Y = gaussianHermitePiBasis ℝ (Fin 2) (eIdx 0)`, we have
`v := gaussianCoeffs Y = ![1, 0] ≠ 0`, yet `classicalRawRows v` duplicates row `0` in row `1`,
producing a zero second row in `classicalAdaptMatrix v` and failing `A * Aᵀ = 1`. -/
theorem classicalRawMatrix_degenerate_fin2 :
    let Y : Lp ℝ 2 γ[Fin 2] := TauCeti.gaussianHermitePiBasis ℝ (Fin 2) (eIdx 0)
    let v : Fin 2 → ℝ := gaussianCoeffs Y
    v = ![1, 0] ∧ v ≠ 0 ∧ classicalRawRows v 0 = classicalRawRows v 1 ∧
    ¬ LinearIndependent ℝ (fun j ↦ WithLp.toLp 2 (classicalRawRows v j)) ∧
    classicalAdaptMatrix v 1 = 0 ∧ classicalAdaptMatrix v * (classicalAdaptMatrix v)ᵀ ≠ 1 := by
  intro Y v
  have hv_eq : v = ![1, 0] := by
    ext i; simp only [v, gaussianCoeffs_apply, Y, pceCoeff_eq_inner]
    rw [orthonormal_iff_ite.mp (TauCeti.gaussianHermitePiBasis ℝ (Fin 2)).orthonormal]
    fin_cases i <;> simp [eIdx_inj]
  have hv_ne : v ≠ 0 := by intro h; have h0 := congr_fun h 0; rw [hv_eq] at h0; simp at h0
  have hκ0 : sensitivityPerm v 0 = 0 := (sensitivityPerm_unit_fin2 hv_eq).1
  have hrow_eq : classicalRawRows v 0 = classicalRawRows v 1 := by
    change classicalRawRows v 0 = classicalRawRows v (0 : Fin 1).succ
    rw [classicalRawRows_zero, classicalRawRows_succ, Fin.castSucc_zero, hκ0, hv_eq]
    ext i; fin_cases i <;> simp
  have hnot_li : ¬ LinearIndependent ℝ (fun j ↦ WithLp.toLp 2 (classicalRawRows v j)) := by
    rw [linearIndependent_classicalRawRows_iff]; push Not; exact ⟨1, by rw [hv_eq]; simp⟩
  have hgs0 :
      InnerProductSpace.gramSchmidt ℝ (fun k ↦ WithLp.toLp 2 (classicalRawRows v k)) 0 =
        WithLp.toLp 2 (classicalRawRows v 0) := by
    rw [InnerProductSpace.gramSchmidt_def, show Finset.Iio (0 : Fin 2) = ∅ from by decide,
      Finset.sum_empty, sub_zero]
  have hrow1_zero : classicalAdaptMatrix v 1 = 0 := by
    have hgs1 :
        InnerProductSpace.gramSchmidt ℝ (fun k ↦ WithLp.toLp 2 (classicalRawRows v k)) 1 = 0 := by
      rw [InnerProductSpace.gramSchmidt_def, show Finset.Iio (1 : Fin 2) = {0} from by decide,
        Finset.sum_singleton, hgs0, congrArg (WithLp.toLp 2) hrow_eq.symm,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self _), sub_self]
    ext i; simp only [classicalAdaptMatrix, Matrix.of_apply]
    dsimp only [InnerProductSpace.gramSchmidtNormed]; simp [hgs1]
  have hnot_ortho : classicalAdaptMatrix v * (classicalAdaptMatrix v)ᵀ ≠ 1 := by
    intro h; have h11 := congr_fun (congr_fun h 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hrow1_zero, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, Matrix.one_apply_eq] at h11
    norm_num at h11
  exact ⟨hv_eq, hv_ne, hrow_eq, hnot_li, hrow1_zero, hnot_ortho⟩

/-- Shifted raw adaptation rows: row `0` is `v` and row `k + 1` is `e_{π(k.succ)}`, omitting the
most-sensitive direction `π(0)` instead of `π(n)`. -/
def repairedClassicalRawRows {n : ℕ} (v : Fin (n + 1) → ℝ) : Fin (n + 1) → Fin (n + 1) → ℝ :=
  Fin.cases v (fun k ↦ Pi.single (sensitivityPerm v k.succ) 1)

lemma repairedClassicalRawRows_def {n : ℕ} (v : Fin (n + 1) → ℝ) :
    repairedClassicalRawRows v = Fin.cases v (fun k ↦ Pi.single (sensitivityPerm v k.succ) 1) :=
  rfl

@[simp, grind =]
lemma repairedClassicalRawRows_zero {n : ℕ} (v : Fin (n + 1) → ℝ) :
    repairedClassicalRawRows v 0 = v := rfl

@[simp, grind =]
lemma repairedClassicalRawRows_succ {n : ℕ} (v : Fin (n + 1) → ℝ) (k : Fin n) :
    repairedClassicalRawRows v k.succ = Pi.single (sensitivityPerm v k.succ) 1 := rfl

/-- Raw `(n + 1) × (n + 1)` matrix formed from `repairedClassicalRawRows v`. -/
def repairedClassicalRawMatrix {n : ℕ} (v : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (repairedClassicalRawRows v)

lemma repairedClassicalRawMatrix_def {n : ℕ} (v : Fin (n + 1) → ℝ) :
    repairedClassicalRawMatrix v = Matrix.of (repairedClassicalRawRows v) := rfl

@[simp, grind =]
lemma repairedClassicalRawMatrix_apply {n : ℕ} (v : Fin (n + 1) → ℝ) (j i : Fin (n + 1)) :
    repairedClassicalRawMatrix v j i = repairedClassicalRawRows v j i := rfl

/-- Orthonormalized adaptation matrix produced from `repairedClassicalRawRows v` via Gram–Schmidt.
-/
def repairedClassicalAdaptMatrix {n : ℕ} (v : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (fun j i ↦
    InnerProductSpace.gramSchmidtNormed ℝ
      (fun k ↦ WithLp.toLp 2 (repairedClassicalRawRows v k)) j i)

lemma repairedClassicalAdaptMatrix_def {n : ℕ} (v : Fin (n + 1) → ℝ) :
    repairedClassicalAdaptMatrix v = Matrix.of (fun j i ↦
      InnerProductSpace.gramSchmidtNormed ℝ
        (fun k ↦ WithLp.toLp 2 (repairedClassicalRawRows v k)) j i) := rfl

@[simp, grind =]
lemma repairedClassicalAdaptMatrix_apply {n : ℕ} (v : Fin (n + 1) → ℝ) (j i : Fin (n + 1)) :
    repairedClassicalAdaptMatrix v j i =
      InnerProductSpace.gramSchmidtNormed ℝ
        (fun k ↦ WithLp.toLp 2 (repairedClassicalRawRows v k)) j i := rfl

/-- The rows `repairedClassicalRawRows v` are linearly independent iff `v ≠ 0`. -/
theorem linearIndependent_repairedClassicalRawRows_iff {n : ℕ} (v : Fin (n + 1) → ℝ) :
    LinearIndependent ℝ (fun j ↦ WithLp.toLp 2 (repairedClassicalRawRows v j)) ↔ v ≠ 0 := by
  constructor
  · intro hli hv0; exact hli.ne_zero 0 (by ext i; simp [repairedClassicalRawRows_zero, hv0])
  · intro hv; rw [Fintype.linearIndependent_iff]; intro g hsum
    have hv0 : v (sensitivityPerm v 0) ≠ 0 := sensitivityPerm_zero_ne_zero_of_ne_zero hv
    have hcoord : ∀ r : Fin (n + 1),
        g 0 * v r + ∑ k : Fin n, g k.succ * repairedClassicalRawRows v k.succ r = 0 := fun r ↦ by
      have hr := congr_arg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z r) hsum
      have hr' : ∑ j : Fin (n + 1), g j * repairedClassicalRawRows v j r = 0 := by
        simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using hr
      rwa [Fin.sum_univ_succ] at hr'
    have hg0 : g 0 = 0 := by
      have h0 := hcoord (sensitivityPerm v 0)
      have hsum0 : ∑ k : Fin n,
          g k.succ * repairedClassicalRawRows v k.succ (sensitivityPerm v 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hne : sensitivityPerm v k.succ ≠ sensitivityPerm v 0 :=
            (sensitivityPerm v).injective.ne (Fin.succ_ne_zero k)
          simp [repairedClassicalRawRows_succ, hne.symm]
      rw [hsum0, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hv0
    intro j; refine Fin.cases hg0 (fun m ↦ ?_) j
    have hm := hcoord (sensitivityPerm v m.succ)
    rw [hg0, zero_mul, zero_add] at hm
    rw [Finset.sum_eq_single m] at hm
    · simpa [repairedClassicalRawRows_succ] using hm
    · intro k _ hkm
      have hne : sensitivityPerm v k.succ ≠ sensitivityPerm v m.succ :=
        (sensitivityPerm v).injective.ne ((Fin.succ_injective n).ne hkm)
      simp [repairedClassicalRawRows_succ, hne.symm]
    · exact fun hm' ↦ False.elim (hm' (Finset.mem_univ m))

/-- `repairedClassicalAdaptMatrix v` is row-orthonormal for every nonzero `v`. -/
theorem repairedClassicalAdaptMatrix_mul_transpose {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    repairedClassicalAdaptMatrix v * (repairedClassicalAdaptMatrix v)ᵀ = 1 := by
  have hortho := InnerProductSpace.gramSchmidtNormed_orthonormal
    ((linearIndependent_repairedClassicalRawRows_iff v).mpr hv)
  have heq : (fun j ↦ WithLp.toLp 2 (repairedClassicalAdaptMatrix v j)) =
      InnerProductSpace.gramSchmidtNormed ℝ
        (fun k ↦ WithLp.toLp 2 (repairedClassicalRawRows v k)) := by ext j i; rfl
  rw [mul_transpose_eq_one_iff_orthonormal, heq]
  exact hortho

/-- Row `0` of `repairedClassicalAdaptMatrix v` is the normalized direction vector `v / ‖v‖` (for
`v ≠ 0`). -/
theorem repairedClassicalAdaptMatrix_row_zero {n : ℕ} (v : Fin (n + 1) → ℝ) :
    repairedClassicalAdaptMatrix v 0 = (‖WithLp.toLp 2 v‖)⁻¹ • v :=
  gramSchmidtNormed_row_zero_eq (repairedClassicalRawRows v)

/-- When `v ≠ 0`, row `0` of `repairedClassicalAdaptMatrix v` has unit Euclidean norm. -/
theorem norm_repairedClassicalAdaptMatrix_row_zero {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    ‖WithLp.toLp 2 (repairedClassicalAdaptMatrix v 0)‖ = 1 := by
  rw [repairedClassicalAdaptMatrix_row_zero]
  exact norm_inv_smul_row_zero hv

/-- **First-order Gaussian energy concentration**: when `v := gaussianCoeffs Y ≠ 0` and
`A := repairedClassicalAdaptMatrix v` (`hA : A * Aᵀ = 1`), the first rotated variable `η₁`
captures the entire Euclidean norm `‖v‖₂` of the first-order Gaussian PCE coefficients
(`pceCoeff (rotatedPCE hA Y) (eIdx 0) = ‖WithLp.toLp 2 v‖`), while all remaining first-order
rotated coefficients `pceCoeff (rotatedPCE hA Y) (eIdx k)` (`k ≠ 0`) vanish identically. -/
theorem pceCoeff_rotatedPCE_repairedClassicalAdaptMatrix {n : ℕ} {Y : Lp ℝ 2 γ[Fin (n + 1)]}
    (hv : gaussianCoeffs Y ≠ 0) (k : Fin (n + 1)) :
    pceCoeff (rotatedPCE (repairedClassicalAdaptMatrix_mul_transpose hv) Y) (eIdx k) =
      if k = 0 then ‖WithLp.toLp 2 (gaussianCoeffs Y)‖ else 0 := by
  let v : Fin (n + 1) → ℝ := gaussianCoeffs Y
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := repairedClassicalAdaptMatrix v
  have hA : A * Aᵀ = 1 := repairedClassicalAdaptMatrix_mul_transpose hv
  rw [pceCoeff_rotatedPCE_eq_inner]
  have hrot_basis :
      rotatedHermiteBasis hA (eIdx k) =
        ∑ j : Fin (n + 1), A k j • TauCeti.gaussianHermitePiBasis ℝ (Fin (n + 1)) (eIdx j) := by
    apply Lp.ext
    have hcoord : ∀ j : Fin (n + 1),
        ((TauCeti.gaussianHermitePiBasis ℝ (Fin (n + 1)) (eIdx j) : Lp ℝ 2 γ[Fin (n + 1)]) :
          (Fin (n + 1) → ℝ) → ℝ) =ᵐ[γ[Fin (n + 1)]] fun x ↦ x j := by
      intro j
      filter_upwards [coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := n + 1) (eIdx j)]
        with x hx
      rw [hx, normHermiteFun_eIdx]
    have hfin : ∀ᵐ x ∂γ[Fin (n + 1)], ∀ j : Fin (n + 1),
        (TauCeti.gaussianHermitePiBasis ℝ (Fin (n + 1)) (eIdx j) : (Fin (n + 1) → ℝ) → ℝ) x = x j :=
      ae_all_iff.mpr hcoord
    have hsum_lp := coeFn_sum_smul_lp (Finset.univ : Finset (Fin (n + 1))) (fun j ↦ A k j)
      (fun j ↦ TauCeti.gaussianHermitePiBasis ℝ (Fin (n + 1)) (eIdx j))
    filter_upwards [coeFn_rotatedHermiteBasis_eq hA (eIdx k), hsum_lp, hfin] with x hx1 hx2 hx3
    rw [hx1, hx2, rotatedNormHermiteFun_apply, normHermiteFun_eIdx]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hx3 j]
  rw [hrot_basis, inner_sum]
  have hdot : (∑ j : Fin (n + 1),
      inner ℝ Y (A k j • TauCeti.gaussianHermitePiBasis ℝ (Fin (n + 1)) (eIdx j))) =
      A k ⬝ᵥ v := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, ← pceCoeff_eq_inner]
    rfl
  rw [hdot]
  have hrow0 : A 0 = (‖WithLp.toLp 2 v‖)⁻¹ • v := repairedClassicalAdaptMatrix_row_zero v
  have hv_lp : WithLp.toLp 2 v ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  have hnorm_ne : ‖WithLp.toLp 2 v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_lp
  have hvv : v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, hrow0, smul_dotProduct, smul_eq_mul, hvv]
    dsimp only [v]
    field_simp [hnorm_ne]
  · simp only [hk, ↓reduceIte]
    have hdot0 : A k ⬝ᵥ A 0 = 0 := by
      rw [(mul_transpose_eq_one_iff_dotProduct A).mp hA k 0, ite_eq_right hk]
    have hscaled : (‖WithLp.toLp 2 v‖)⁻¹ * (A k ⬝ᵥ v) = 0 := by
      simpa only [hrow0, dotProduct_smul, smul_eq_mul] using hdot0
    exact (mul_eq_zero.mp hscaled).resolve_left (inv_ne_zero hnorm_ne)

/-- On `![1, 0] : Fin 2 → ℝ`, `repairedClassicalAdaptMatrix` returns the identity matrix `1`. -/
theorem repairedClassicalAdaptMatrix_fin2 :
    repairedClassicalAdaptMatrix (![1, 0] : Fin 2 → ℝ) = 1 := by
  let v : Fin 2 → ℝ := ![1, 0]
  change repairedClassicalAdaptMatrix v = 1
  have hκ1 : sensitivityPerm v 1 = 1 := (sensitivityPerm_unit_fin2 (v := v) rfl).2
  have hf0 : WithLp.toLp 2 (repairedClassicalRawRows v 0) = WithLp.toLp 2 ![1, 0] := rfl
  have hf1 : WithLp.toLp 2 (repairedClassicalRawRows v 1) = WithLp.toLp 2 ![0, 1] := by
    change WithLp.toLp 2 (repairedClassicalRawRows v (0 : Fin 1).succ) = WithLp.toLp 2 ![0, 1]
    rw [repairedClassicalRawRows_succ, show (0 : Fin 1).succ = (1 : Fin 2) from rfl, hκ1]
    ext i
    fin_cases i <;> simp
  have hgs0 :
      InnerProductSpace.gramSchmidt ℝ (fun k ↦ WithLp.toLp 2 (repairedClassicalRawRows v k)) 0 =
        WithLp.toLp 2 ![1, 0] := by
    have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := by decide
    rw [InnerProductSpace.gramSchmidt_def, hIio0, Finset.sum_empty, sub_zero, hf0]
  have hgs1 :
      InnerProductSpace.gramSchmidt ℝ (fun k ↦ WithLp.toLp 2 (repairedClassicalRawRows v k)) 1 =
        WithLp.toLp 2 ![0, 1] := by
    have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by decide
    rw [InnerProductSpace.gramSchmidt_def, hIio1, Finset.sum_singleton, hf1, hgs0]
    have hinner : inner ℝ (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))
        (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)) = 0 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two]
    have horth : (ℝ ∙ WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).starProjection
        (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)) = 0 := by
      rw [Submodule.starProjection_singleton, hinner]
      simp
    rw [horth, sub_zero]
  have hnorm0 : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; norm_num [Fin.sum_univ_two]
  have hnorm1 : ‖WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; norm_num [Fin.sum_univ_two]
  ext j i
  simp only [repairedClassicalAdaptMatrix, Matrix.of_apply]
  dsimp only [InnerProductSpace.gramSchmidtNormed]
  fin_cases j <;> fin_cases i <;> simp [hgs0, hgs1, hnorm0, hnorm1]

end Papers.arxiv_2211_13420

end
