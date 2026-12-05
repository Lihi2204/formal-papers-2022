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

public import Papers.arxiv_2211_13420.BasisAdaptation
public import Papers.arxiv_2211_13420.IsoprobabilisticAndConvergence

/-!
# Reduced-Dimension Adapted PCE and Stopping Criteria (`arXiv:2211.13420`, Section 2.2.2)

Formalization of the $r$-dimensional adapted polynomial chaos expansion (`\eqref{eq:adapted_PCE}`,
`\eqref{eq:project_rotate}`), zero-padded pullback (`\tilde{\bm{\xi}} = \bm{A}^{\mathsf{T}}
[\bm{\eta}_r \; \bm{0}]^{\mathsf{T}}`, line 315), and the PCE-coefficient and Gaussian KDE
stopping criteria (lines 303–324) of Xiaoshu Zeng and Roger Ghanem, *Projection pursuit
adaptation on polynomial chaos expansions* (`arXiv:2211.13420`,
`PPA.tex`):

## Main declarations

- **Reduced $r$-dimensional submatrix & zero-padded pullback**:
  `Papers.«arxiv-2211.13420».subRowMatrix`,
  `Papers.«arxiv-2211.13420».subRowMatrix_mul_transpose`,
  `Papers.«arxiv-2211.13420».measurePreserving_subRowMatrix_mulVec`,
  `Papers.«arxiv-2211.13420».hasLaw_subRowMatrix_mulVec`,
  `Papers.«arxiv-2211.13420».zeroPadVec`,
  `Papers.«arxiv-2211.13420».zeroPadLift`,
  `Papers.«arxiv-2211.13420».zeroPadLift_mulVec_subRowMatrix`,
  `Papers.«arxiv-2211.13420».zeroPadLift_le_rfl`,
  `Papers.«arxiv-2211.13420».zeroPadAdaptedQoI`,
  `Papers.«arxiv-2211.13420».zeroPadAdaptedQoI_comp_subRowMatrix`,
  `Papers.«arxiv-2211.13420».zeroPadAdaptedQoI_full_dim`,
  `Papers.«arxiv-2211.13420».zeroPadMultiIndex`,
  `Papers.«arxiv-2211.13420».normHermiteFun_zeroPadMultiIndex_mulVec`,
  `Papers.«arxiv-2211.13420».rotatedNormHermiteFun_zeroPadLift`,
  `Papers.«arxiv-2211.13420».normHermiteFun_zeroPadMultiIndex_zeroPadVec`,
  `Papers.«arxiv-2211.13420».zeroPadAdaptedQoI_rotatedNormHermiteFun_zeroPadMultiIndex`,
  `Papers.«arxiv-2211.13420».rowOrthonormalL2Isometry_subRowMatrix_truncatedPCE`.
- **Sequential dimension stopping criteria (coefficient lift & Gaussian KDE)**:
  `Papers.«arxiv-2211.13420».liftAdaptedCoeffs`,
  `Papers.«arxiv-2211.13420».pceCoeff_rotatedPCE_pullback_subRowMatrix`,
  `Papers.«arxiv-2211.13420».relL2Diff_liftAdaptedCoeffs_eq`,
  `Papers.«arxiv-2211.13420».relL2Diff_liftAdaptedCoeffs_eq_zero_iff`,
  `Papers.«arxiv-2211.13420».parzenRosenblattKDE_gaussian_pos`,
  `Papers.«arxiv-2211.13420».relL2Diff_kde_stopping_nonneg`,
  `Papers.«arxiv-2211.13420».relL2Diff_kde_stopping_eq_zero_iff`.

## Source correspondence

- `PPA.tex` Section 2.2.2 (lines 303–324): `\eqref{eq:adapted_PCE}`, `\eqref{eq:project_rotate}`,
  zero-padded pullback and reduced adapted QoI $Y^{\bm{A}_r}(\bm{\eta}_r) = Y(\bm{A}^{\mathsf{T}}
  [\bm{\eta}_r \; \bm{0}]^{\mathsf{T}})$ (lines 313–317), and stopping criteria via coefficient
  transfer (line 320) and Gaussian KDE PDF comparison (line 321).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2211_13420

local notation "γ[" ι "]" =>
  Measure.pi (fun _ : ι ↦ (ProbabilityTheory.gaussianReal 0 1 : Measure ℝ))

private lemma coeFn_sum_smul_lp_reduced {ι α : Type*} {m : MeasurableSpace α} {μ : Measure α}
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

/-! ### Section 1: Reduced `r`-dimensional adapted PCE & zero-padded pullback -/

/-- The leading `r` rows of a `d × d` adaptation matrix `A`. -/
def subRowMatrix {r d : ℕ} (h : r ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin r) (Fin d) ℝ :=
  Matrix.of fun i j ↦ A (Fin.castLE h i) j

lemma subRowMatrix_def {r d : ℕ} (h : r ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) :
    subRowMatrix h A = Matrix.of fun i j ↦ A (Fin.castLE h i) j := rfl

@[simp, grind =]
lemma subRowMatrix_apply {r d : ℕ} (h : r ≤ d) (A : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin r) (j : Fin d) : subRowMatrix h A i j = A (Fin.castLE h i) j := rfl

/-- Selecting the first `r` rows of a row-orthonormal `d × d` matrix preserves row
orthonormality. -/
theorem subRowMatrix_mul_transpose {r d : ℕ} (h : r ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) : subRowMatrix h A * (subRowMatrix h A)ᵀ = 1 := by
  ext i j
  have hij := congr_fun (congr_fun hA (Fin.castLE h i)) (Fin.castLE h j)
  simpa [Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective h).eq_iff] using hij

/-- The linear projection `x ↦ subRowMatrix h A *ᵥ x` pushes `γ[Fin d]` forward to
`γ[Fin r]`. -/
theorem measurePreserving_subRowMatrix_mulVec {r d : ℕ} (h : r ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) :
    MeasurePreserving (subRowMatrix h A *ᵥ ·) γ[Fin d] γ[Fin r] :=
  measurePreserving_mulVec_gaussian (subRowMatrix_mul_transpose h hA)

/-- Multiplying a standard `d`-dimensional Gaussian vector `ξ` by `subRowMatrix h A` produces a
standard `r`-dimensional Gaussian vector. -/
theorem hasLaw_subRowMatrix_mulVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r d : ℕ} (h : r ≤ d) {ξ : Ω → Fin d → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hξ : HasLaw ξ γ[Fin d] P) (hA : A * Aᵀ = 1) :
    HasLaw (fun ω ↦ subRowMatrix h A *ᵥ ξ ω) γ[Fin r] P :=
  hasLaw_mulVec_of_rowOrthonormal hξ (subRowMatrix_mul_transpose h hA)

/-- Zero-pad an `r`-dimensional vector `η` to `d` dimensions. -/
def zeroPadVec {r d : ℕ} (η : Fin r → ℝ) (k : Fin d) : ℝ :=
  if hk : k.1 < r then η ⟨k.1, hk⟩ else 0

lemma zeroPadVec_def {r d : ℕ} (η : Fin r → ℝ) :
    zeroPadVec (d := d) η = fun k ↦ if hk : k.1 < r then η ⟨k.1, hk⟩ else 0 := rfl

@[simp, grind =]
lemma zeroPadVec_castLE {r d : ℕ} (h : r ≤ d) (η : Fin r → ℝ) (i : Fin r) :
    zeroPadVec η (Fin.castLE h i) = η i := by
  simp [zeroPadVec]

@[simp, grind =]
lemma zeroPadVec_of_le {r d : ℕ} (η : Fin r → ℝ) {k : Fin d} (hk : r ≤ k.1) :
    zeroPadVec η k = 0 := by
  have hnot : ¬ k.1 < r := by omega
  simp [zeroPadVec, hnot]

/-- Pull back a reduced `r`-dimensional vector `η` to `d` dimensions via `Aᵀ *ᵥ zeroPadVec η`. -/
def zeroPadLift {r d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (η : Fin r → ℝ) :
    Fin d → ℝ :=
  Aᵀ *ᵥ zeroPadVec η

lemma zeroPadLift_def {r d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (η : Fin r → ℝ) :
    zeroPadLift A η = Aᵀ *ᵥ zeroPadVec η := rfl

lemma mulVec_zeroPadLift_eq_zeroPadVec {r d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) (η : Fin r → ℝ) : A *ᵥ zeroPadLift A η = zeroPadVec η := by
  rw [zeroPadLift_def, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

/-- Forward projection `subRowMatrix h A` is a left inverse to `zeroPadLift A`. -/
theorem zeroPadLift_mulVec_subRowMatrix {r d : ℕ} (h : r ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) (η : Fin r → ℝ) :
    subRowMatrix h A *ᵥ zeroPadLift A η = η := by
  ext i
  have hrow : (subRowMatrix h A *ᵥ zeroPadLift A η) i =
      (A *ᵥ zeroPadLift A η) (Fin.castLE h i) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hrow, mulVec_zeroPadLift_eq_zeroPadVec hA η, zeroPadVec_castLE]

/-- At full dimension `r = d`, `zeroPadLift` reduces to `Aᵀ *ᵥ η`. -/
theorem zeroPadLift_le_rfl {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (η : Fin d → ℝ) :
    zeroPadLift A η = Aᵀ *ᵥ η := by
  rw [zeroPadLift_def]
  congr 1
  ext k
  simp [zeroPadVec, k.isLt]

/-- Reduced `r`-dimensional adapted quantity of interest obtained by evaluating `f` at the
zero-padded pullback `zeroPadLift A η`. -/
def zeroPadAdaptedQoI {r d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (f : (Fin d → ℝ) → ℝ)
    (η : Fin r → ℝ) : ℝ :=
  f (zeroPadLift A η)

lemma zeroPadAdaptedQoI_def {r d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (f : (Fin d → ℝ) → ℝ) :
    zeroPadAdaptedQoI (r := r) A f = fun η ↦ f (zeroPadLift A η) := rfl

@[simp, grind =]
lemma zeroPadAdaptedQoI_apply {r d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (f : (Fin d → ℝ) → ℝ)
    (η : Fin r → ℝ) : zeroPadAdaptedQoI A f η = f (zeroPadLift A η) := rfl

/-- When the quantity of interest depends only on the first `r` rotated coordinates
`subRowMatrix h A *ᵥ x`, the zero-padded reduced adapted QoI recovers `g` exactly. -/
theorem zeroPadAdaptedQoI_comp_subRowMatrix {r d : ℕ} (h : r ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) (g : (Fin r → ℝ) → ℝ) (η : Fin r → ℝ) :
    zeroPadAdaptedQoI A (fun x ↦ g (subRowMatrix h A *ᵥ x)) η = g η := by
  rw [zeroPadAdaptedQoI_apply, zeroPadLift_mulVec_subRowMatrix h hA η]

/-- At full dimension `r = d`, the zero-padded reduced adapted QoI equals `f (Aᵀ *ᵥ η)`. -/
theorem zeroPadAdaptedQoI_full_dim {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (f : (Fin d → ℝ) → ℝ)
    (η : Fin d → ℝ) : zeroPadAdaptedQoI A f η = f (Aᵀ *ᵥ η) := by
  rw [zeroPadAdaptedQoI_apply, zeroPadLift_le_rfl]

/-- Zero-pad an `r`-dimensional multi-index `β` to `d` dimensions. -/
def zeroPadMultiIndex {r d : ℕ} (β : Fin r → ℕ) (k : Fin d) : ℕ :=
  if hk : k.1 < r then β ⟨k.1, hk⟩ else 0

lemma zeroPadMultiIndex_def {r d : ℕ} (β : Fin r → ℕ) :
    zeroPadMultiIndex (d := d) β = fun k ↦ if hk : k.1 < r then β ⟨k.1, hk⟩ else 0 := rfl

@[simp, grind =]
lemma zeroPadMultiIndex_castLE {r d : ℕ} (h : r ≤ d) (β : Fin r → ℕ) (i : Fin r) :
    zeroPadMultiIndex β (Fin.castLE h i) = β i := by
  simp [zeroPadMultiIndex]

@[simp, grind =]
lemma zeroPadMultiIndex_of_le {r d : ℕ} (β : Fin r → ℕ) {k : Fin d} (hk : r ≤ k.1) :
    zeroPadMultiIndex β k = 0 := by
  have hnot : ¬ k.1 < r := by omega
  simp [zeroPadMultiIndex, hnot]

lemma zeroPadMultiIndex_injective {r d : ℕ} (h : r ≤ d) :
    Function.Injective (zeroPadMultiIndex (d := d) (r := r)) := by
  intro β₁ β₂ hβ
  ext i
  have hi := congr_fun hβ (Fin.castLE h i)
  simpa [zeroPadMultiIndex_castLE] using hi

/-- Zero-padding preserves multi-index total degree. -/
@[grind =]
lemma multiIndexDeg_zeroPadMultiIndex {r d : ℕ} (h : r ≤ d) (β : Fin r → ℕ) :
    ProbabilityTheory.multiIndexDeg (zeroPadMultiIndex (d := d) β) =
      ProbabilityTheory.multiIndexDeg β := by
  rw [ProbabilityTheory.multiIndexDeg_apply, ProbabilityTheory.multiIndexDeg_apply]
  let e : Fin r ↪ Fin d := Fin.castLEEmb h
  have hprod : ∑ k ∈ Finset.univ.map e, zeroPadMultiIndex (d := d) β k = ∑ i : Fin r, β i := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact zeroPadMultiIndex_castLE h β i
  rw [← hprod]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hkn ↦ ?_
  have hnot : ¬ k.1 < r := by
    intro hk
    apply hkn
    rw [Finset.mem_map]
    exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
  simp [zeroPadMultiIndex, hnot]

/-- Zero-padding preserves membership in `pceIndexSet`. -/
lemma zeroPadMultiIndex_mem_pceIndexSet {r d p : ℕ} (h : r ≤ d) {β : Fin r → ℕ}
    (hβ : β ∈ pceIndexSet r p) : zeroPadMultiIndex (d := d) β ∈ pceIndexSet d p := by
  rw [mem_pceIndexSet_iff] at hβ ⊢
  rwa [multiIndexDeg_zeroPadMultiIndex h]

/-- Evaluating the zero-padded `d`-dimensional Hermite polynomial at `A *ᵥ x` equals the
`r`-dimensional Hermite polynomial at `subRowMatrix h A *ᵥ x`. -/
theorem normHermiteFun_zeroPadMultiIndex_mulVec {r d : ℕ} (h : r ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) (β : Fin r → ℕ) (x : Fin d → ℝ) :
    normHermiteFun (zeroPadMultiIndex (d := d) β) (A *ᵥ x) =
      normHermiteFun β (subRowMatrix h A *ᵥ x) := by
  rw [normHermiteFun_apply, normHermiteFun_apply]
  let e : Fin r ↪ Fin d := Fin.castLEEmb h
  have hnum : ∏ k ∈ Finset.univ.map e,
      Polynomial.aeval ((A *ᵥ x) k) (Polynomial.hermite (zeroPadMultiIndex (d := d) β k)) =
      ∏ i : Fin r,
        Polynomial.aeval ((subRowMatrix h A *ᵥ x) i) (Polynomial.hermite (β i)) := by
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hrow : (A *ᵥ x) (Fin.castLE h i) = (subRowMatrix h A *ᵥ x) i := by
      simp [Matrix.mulVec, dotProduct]
    simp [e, zeroPadMultiIndex_castLE, hrow]
  have hnum_all :
      ∏ k : Fin d,
        Polynomial.aeval ((A *ᵥ x) k) (Polynomial.hermite (zeroPadMultiIndex (d := d) β k)) =
      ∏ k ∈ Finset.univ.map e,
        Polynomial.aeval ((A *ᵥ x) k) (Polynomial.hermite (zeroPadMultiIndex (d := d) β k)) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun k _ hkn ↦ ?_
    have hnot : ¬ k.1 < r := by
      intro hk
      apply hkn
      rw [Finset.mem_map]
      exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [zeroPadMultiIndex, hnot, Polynomial.hermite_zero]
  have hden : ∏ k ∈ Finset.univ.map e, Real.sqrt (zeroPadMultiIndex (d := d) β k).factorial =
      ∏ i : Fin r, Real.sqrt (β i).factorial := by
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [e, zeroPadMultiIndex_castLE]
  have hden_all :
      ∏ k : Fin d, Real.sqrt (zeroPadMultiIndex (d := d) β k).factorial =
      ∏ k ∈ Finset.univ.map e, Real.sqrt (zeroPadMultiIndex (d := d) β k).factorial := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun k _ hkn ↦ ?_
    have hnot : ¬ k.1 < r := by
      intro hk
      apply hkn
      rw [Finset.mem_map]
      exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [zeroPadMultiIndex, hnot]
  rw [Finset.prod_div_distrib _ _, Finset.prod_div_distrib _ _, hnum_all, hnum, hden_all, hden]

/-- Evaluating a rotated Hermite function `rotatedNormHermiteFun A α` along the zero-padded
pullback `zeroPadLift A η` equals evaluating `normHermiteFun α` at `zeroPadVec η`. -/
theorem rotatedNormHermiteFun_zeroPadLift {r d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) (α : Fin d → ℕ) (η : Fin r → ℝ) :
    rotatedNormHermiteFun A α (zeroPadLift A η) = normHermiteFun α (zeroPadVec η) := by
  rw [rotatedNormHermiteFun_apply, mulVec_zeroPadLift_eq_zeroPadVec hA η]

/-- Evaluating `normHermiteFun (zeroPadMultiIndex β)` at `zeroPadVec η` reduces to the
`r`-dimensional normalized Hermite polynomial `normHermiteFun β η`. -/
theorem normHermiteFun_zeroPadMultiIndex_zeroPadVec {r d : ℕ} (h : r ≤ d)
    (β : Fin r → ℕ) (η : Fin r → ℝ) :
    normHermiteFun (zeroPadMultiIndex (d := d) β) (zeroPadVec η) = normHermiteFun β η := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ zeroPadVec η = zeroPadVec η :=
    Matrix.one_mulVec _
  have hsub : subRowMatrix h (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ zeroPadVec η = η := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hmul := normHermiteFun_zeroPadMultiIndex_mulVec h (1 : Matrix (Fin d) (Fin d) ℝ) β
    (zeroPadVec η)
  rwa [h1, hsub] at hmul

/-- Applying `zeroPadAdaptedQoI A` to `rotatedNormHermiteFun A (zeroPadMultiIndex β)` recovers the
`r`-dimensional normalized Hermite function `normHermiteFun β η`. -/
theorem zeroPadAdaptedQoI_rotatedNormHermiteFun_zeroPadMultiIndex {r d : ℕ} (h : r ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) (β : Fin r → ℕ) (η : Fin r → ℝ) :
    zeroPadAdaptedQoI A (rotatedNormHermiteFun A (zeroPadMultiIndex (d := d) β)) η =
      normHermiteFun β η := by
  rw [zeroPadAdaptedQoI_apply, rotatedNormHermiteFun_zeroPadLift hA,
    normHermiteFun_zeroPadMultiIndex_zeroPadVec h]

/-- The $L^2(\gamma^d)$ pullback of an `r`-dimensional truncated PCE `truncatedPCE p Y_r` along
`subRowMatrix h A` expands in the rotated Hermite basis along `zeroPadMultiIndex`. -/
theorem rowOrthonormalL2Isometry_subRowMatrix_truncatedPCE {r d : ℕ} (h : r ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) (p : ℕ) (Y_r : Lp ℝ 2 γ[Fin r]) :
    rowOrthonormalL2Isometry (subRowMatrix_mul_transpose h hA) (truncatedPCE p Y_r) =
      ∑ β ∈ pceIndexSet r p,
        pceCoeff Y_r β • rotatedHermiteBasis hA (zeroPadMultiIndex (d := d) β) := by
  apply Lp.ext
  have hiso := coeFn_rowOrthonormalL2Isometry (subRowMatrix_mul_transpose h hA)
    (truncatedPCE p Y_r)
  have htrunc_ae : (truncatedPCE p Y_r : (Fin r → ℝ) → ℝ) =ᵐ[γ[Fin r]] fun η ↦
      ∑ β ∈ pceIndexSet r p, pceCoeff Y_r β * normHermiteFun β η := by
    rw [truncatedPCE_eq_sum]
    have hsum_lp := coeFn_sum_smul_lp_reduced (pceIndexSet r p) (pceCoeff Y_r)
      (fun β ↦ TauCeti.gaussianHermitePiBasis ℝ (Fin r) β)
    have hbasis : ∀ᵐ η ∂γ[Fin r], ∀ β : Fin r → ℕ,
        (TauCeti.gaussianHermitePiBasis ℝ (Fin r) β : (Fin r → ℝ) → ℝ) η =
          normHermiteFun β η :=
      ae_all_iff.mpr fun β ↦ coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := r) β
    filter_upwards [hsum_lp, hbasis] with η h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [h2 β]
  have hpull := (measurePreserving_subRowMatrix_mulVec h hA).quasiMeasurePreserving.ae_eq_comp
    htrunc_ae
  have hrhs_lp := coeFn_sum_smul_lp_reduced (pceIndexSet r p) (pceCoeff Y_r)
    (fun β ↦ rotatedHermiteBasis hA (zeroPadMultiIndex (d := d) β))
  have hrhs_basis : ∀ᵐ x ∂γ[Fin d], ∀ β : Fin r → ℕ,
      (rotatedHermiteBasis hA (zeroPadMultiIndex (d := d) β) : (Fin d → ℝ) → ℝ) x =
        rotatedNormHermiteFun A (zeroPadMultiIndex (d := d) β) x :=
    ae_all_iff.mpr fun β ↦ coeFn_rotatedHermiteBasis_eq hA (zeroPadMultiIndex (d := d) β)
  filter_upwards [hiso, hpull, hrhs_lp, hrhs_basis] with x hx1 hx2 hx3 hx4
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, hx3]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [hx4 β, rotatedNormHermiteFun_apply, normHermiteFun_zeroPadMultiIndex_mulVec]

/-! ### Section 2: Sequential dimension stopping criteria (coefficient lift & Gaussian KDE) -/

/-- Lift `r`-dimensional PCE coefficients `c` to `d` dimensions (`r ≤ d`) by zero-padding
multi-indices whose coordinates at index `k ≥ r` vanish, and setting all other coefficients to `0`.
-/
def liftAdaptedCoeffs {r d : ℕ} (h : r ≤ d) (c : (Fin r → ℕ) → ℝ) (α : Fin d → ℕ) : ℝ :=
  if ∀ k : Fin d, r ≤ k.1 → α k = 0 then c (fun i ↦ α (Fin.castLE h i)) else 0

lemma liftAdaptedCoeffs_def {r d : ℕ} (h : r ≤ d) (c : (Fin r → ℕ) → ℝ) :
    liftAdaptedCoeffs h c = fun α ↦
      if ∀ k : Fin d, r ≤ k.1 → α k = 0 then c (fun i ↦ α (Fin.castLE h i)) else 0 := rfl

@[simp, grind =]
lemma liftAdaptedCoeffs_zeroPadMultiIndex {r d : ℕ} (h : r ≤ d) (c : (Fin r → ℕ) → ℝ)
    (β : Fin r → ℕ) : liftAdaptedCoeffs h c (zeroPadMultiIndex (d := d) β) = c β := by
  have hvanish : ∀ k : Fin d, r ≤ k.1 → zeroPadMultiIndex (d := d) β k = 0 :=
    fun k hk ↦ zeroPadMultiIndex_of_le β hk
  rw [liftAdaptedCoeffs, ite_eq_left hvanish]
  exact congrArg c (funext fun i ↦ zeroPadMultiIndex_castLE h β i)

lemma liftAdaptedCoeffs_eq_zero_of_exists_nonzero {r d : ℕ} (h : r ≤ d) (c : (Fin r → ℕ) → ℝ)
    {α : Fin d → ℕ} (hpos : ∃ k : Fin d, r ≤ k.1 ∧ α k ≠ 0) :
    liftAdaptedCoeffs h c α = 0 := by
  have hnot : ¬ ∀ k : Fin d, r ≤ k.1 → α k = 0 := fun hall ↦
    let ⟨k, hk, hne⟩ := hpos; hne (hall k hk)
  simp [liftAdaptedCoeffs, hnot]

private lemma exists_zeroPadMultiIndex_of_forall_eq_zero {r d p : ℕ} (h : r ≤ d)
    {α : Fin d → ℕ} (hα : α ∈ pceIndexSet d p) (hzero : ∀ k : Fin d, r ≤ k.1 → α k = 0) :
    ∃ β ∈ pceIndexSet r p, zeroPadMultiIndex (d := d) β = α := by
  let β : Fin r → ℕ := fun i ↦ α (Fin.castLE h i)
  have hβ_eq : zeroPadMultiIndex (d := d) β = α := by
    ext k
    by_cases hk : k.1 < r
    · rw [show k = Fin.castLE h ⟨k.1, hk⟩ from Fin.ext rfl, zeroPadMultiIndex_castLE]
    · rw [zeroPadMultiIndex_of_le β (Nat.le_of_not_lt hk), hzero k (Nat.le_of_not_lt hk)]
  have hβ_mem : β ∈ pceIndexSet r p := by
    rw [mem_pceIndexSet_iff] at hα ⊢
    rwa [← multiIndexDeg_zeroPadMultiIndex h β, hβ_eq]
  exact ⟨β, hβ_mem, hβ_eq⟩

/-- In rotated `d`-dimensional coordinates, the order-`p` PCE coefficients of the pullback of
`truncatedPCE p Y_r` along `subRowMatrix h A` match `liftAdaptedCoeffs h (pceCoeff Y_r)` exactly.
-/
theorem pceCoeff_rotatedPCE_pullback_subRowMatrix {r d : ℕ} (h : r ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) (p : ℕ) (Y_r : Lp ℝ 2 γ[Fin r])
    {α : Fin d → ℕ} (hα : α ∈ pceIndexSet d p) :
    pceCoeff (rotatedPCE hA
        (rowOrthonormalL2Isometry (subRowMatrix_mul_transpose h hA) (truncatedPCE p Y_r))) α =
      liftAdaptedCoeffs h (pceCoeff Y_r) α := by
  classical
  rw [rowOrthonormalL2Isometry_subRowMatrix_truncatedPCE h hA p Y_r, pceCoeff_rotatedPCE_eq_inner,
    sum_inner]
  have hinner : ∀ β,
      inner ℝ (pceCoeff Y_r β • rotatedHermiteBasis hA (zeroPadMultiIndex (d := d) β))
        (rotatedHermiteBasis hA α) =
        if zeroPadMultiIndex (d := d) β = α then pceCoeff Y_r β else 0 := fun β ↦ by
    rw [real_inner_smul_left,
      orthonormal_iff_ite.mp (orthonormal_rotatedHermiteBasis hA)
        (zeroPadMultiIndex (d := d) β) α]
    split_ifs <;> ring
  simp_rw [hinner]
  by_cases hzero : ∀ k : Fin d, r ≤ k.1 → α k = 0
  · obtain ⟨β₀, hβ₀_mem, hα_eq⟩ := exists_zeroPadMultiIndex_of_forall_eq_zero h hα hzero
    rw [Finset.sum_eq_single β₀]
    · rw [← hα_eq, ite_eq_left rfl, liftAdaptedCoeffs_zeroPadMultiIndex]
    · intro β _ hne
      have hne' : zeroPadMultiIndex (d := d) β ≠ α := by
        rw [← hα_eq]
        exact (zeroPadMultiIndex_injective h).ne hne
      simp [hne']
    · intro hnot
      exact False.elim (hnot hβ₀_mem)
  · simp only [liftAdaptedCoeffs, hzero, ↓reduceIte]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    have hne : zeroPadMultiIndex (d := d) β ≠ α := by
      intro heq
      apply hzero
      intro k hk
      rw [← heq, zeroPadMultiIndex_of_le β hk]
    simp [hne]

/-- Exact relative $\ell^2$ difference between lifted `r`-dimensional PCE coefficients
`liftAdaptedCoeffs h c_r` and `r'`-dimensional coefficients `c_r'` over `pceIndexSet r' p`. -/
theorem relL2Diff_liftAdaptedCoeffs_eq {r r' p : ℕ} (h : r ≤ r')
    (c_r : (Fin r → ℕ) → ℝ) (c_r' : (Fin r' → ℕ) → ℝ) :
    relL2Diff (fun α : pceIndexSet r' p ↦ c_r' α.1)
      (fun α : pceIndexSet r' p ↦ liftAdaptedCoeffs h c_r α.1) =
      Real.sqrt
        ((∑ β ∈ pceIndexSet r p, (c_r' (zeroPadMultiIndex (d := r') β) - c_r β) ^ 2) +
          ∑ α ∈ pceIndexSet r' p \ (pceIndexSet r p).image (zeroPadMultiIndex (d := r')),
            (c_r' α) ^ 2) /
        Real.sqrt (∑ α ∈ pceIndexSet r' p, (c_r' α) ^ 2) := by
  classical
  rw [relL2Diff_def, NumericalAnalysis.relativeL2Error_def,
    NumericalAnalysis.l2GridNorm_def, NumericalAnalysis.l2GridNorm_def]
  have hsub : (pceIndexSet r p).image (zeroPadMultiIndex (d := r')) ⊆ pceIndexSet r' p := by
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨β, hβ, rfl⟩
    exact zeroPadMultiIndex_mem_pceIndexSet h hβ
  have hnum_sub :
      (∑ α : pceIndexSet r' p, (c_r' α.1 - liftAdaptedCoeffs h c_r α.1) ^ 2) =
        ∑ α ∈ pceIndexSet r' p, (c_r' α - liftAdaptedCoeffs h c_r α) ^ 2 :=
    Finset.sum_coe_sort (pceIndexSet r' p)
      (fun α ↦ (c_r' α - liftAdaptedCoeffs h c_r α) ^ 2)
  have hden_sub :
      (∑ α : pceIndexSet r' p, (c_r' α.1) ^ 2) = ∑ α ∈ pceIndexSet r' p, (c_r' α) ^ 2 :=
    Finset.sum_coe_sort (pceIndexSet r' p) (fun α ↦ (c_r' α) ^ 2)
  have hsdiff :
      ∑ α ∈ pceIndexSet r' p, (c_r' α - liftAdaptedCoeffs h c_r α) ^ 2 =
        (∑ β ∈ pceIndexSet r p, (c_r' (zeroPadMultiIndex (d := r') β) - c_r β) ^ 2) +
          ∑ α ∈ pceIndexSet r' p \ (pceIndexSet r p).image (zeroPadMultiIndex (d := r')),
            (c_r' α) ^ 2 := by
    rw [← Finset.sum_sdiff hsub, add_comm]
    congr 1
    · rw [Finset.sum_image (fun β₁ _ β₂ _ hij ↦ zeroPadMultiIndex_injective h hij)]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [liftAdaptedCoeffs_zeroPadMultiIndex]
    · refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [Finset.mem_sdiff] at hα
      have hpos : ∃ k : Fin r', r ≤ k.1 ∧ α k ≠ 0 := by
        by_contra hnone
        push Not at hnone
        obtain ⟨β, hβ_mem, hβ_eq⟩ :=
          exists_zeroPadMultiIndex_of_forall_eq_zero h hα.1 fun k hk ↦ hnone k hk
        exact hα.2 (Finset.mem_image.mpr ⟨β, hβ_mem, hβ_eq⟩)
      rw [liftAdaptedCoeffs_eq_zero_of_exists_nonzero h c_r hpos, sub_zero]
  simp only [Pi.sub_apply]
  rw [hnum_sub, hden_sub, hsdiff]

/-- When the `r'`-dimensional coefficient vector is nonzero on `pceIndexSet r' p`, the relative
$\ell^2$ stopping difference vanishes iff `c_r` matches `c_r'` on all zero-padded indices and the
new-direction coefficients of `c_r'` vanish identically. -/
theorem relL2Diff_liftAdaptedCoeffs_eq_zero_iff {r r' p : ℕ} (h : r ≤ r')
    (c_r : (Fin r → ℕ) → ℝ) {c_r' : (Fin r' → ℕ) → ℝ}
    (hne : (fun α : pceIndexSet r' p ↦ c_r' α.1) ≠ 0) :
    relL2Diff (fun α : pceIndexSet r' p ↦ c_r' α.1)
        (fun α : pceIndexSet r' p ↦ liftAdaptedCoeffs h c_r α.1) = 0 ↔
      (∀ β ∈ pceIndexSet r p, c_r β = c_r' (zeroPadMultiIndex (d := r') β)) ∧
        ∀ α ∈ pceIndexSet r' p, (∃ k : Fin r', r ≤ k.1 ∧ α k ≠ 0) → c_r' α = 0 := by
  rw [relL2Diff_eq_zero_iff hne]
  constructor
  · intro heq
    constructor
    · intro β hβ
      have hval := congrFun heq
        ⟨zeroPadMultiIndex (d := r') β, zeroPadMultiIndex_mem_pceIndexSet h hβ⟩
      simpa [liftAdaptedCoeffs_zeroPadMultiIndex] using hval
    · intro α hα hpos
      have hval := congrFun heq ⟨α, hα⟩
      rw [liftAdaptedCoeffs_eq_zero_of_exists_nonzero h c_r hpos] at hval
      exact hval.symm
  · rintro ⟨hmatch, hnew⟩
    ext α
    by_cases hzero : ∀ k : Fin r', r ≤ k.1 → α.1 k = 0
    · obtain ⟨β, hβ_mem, hβ_eq⟩ := exists_zeroPadMultiIndex_of_forall_eq_zero h α.2 hzero
      rw [← hβ_eq, liftAdaptedCoeffs_zeroPadMultiIndex]
      exact hmatch β hβ_mem
    · push Not at hzero
      rw [liftAdaptedCoeffs_eq_zero_of_exists_nonzero h c_r hzero, hnew α.1 α.2 hzero]

/-- On a nonempty finite sample and positive bandwidth `0 < h`, the Gaussian Parzen–Rosenblatt
KDE is strictly positive everywhere on `ℝ`. -/
theorem parzenRosenblattKDE_gaussian_pos {κ : Type*} [Fintype κ] [Nonempty κ] {h : ℝ}
    (hh : 0 < h) (x : κ → ℝ) (t : ℝ) :
    0 < parzenRosenblattKDE (gaussianPDFReal 0 1) h x t := by
  rw [parzenRosenblattKDE_apply]
  have hcard : (0 : ℝ) < ((Fintype.card κ : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hsum : 0 < ∑ i : κ, scaledKernel (gaussianPDFReal 0 1) h (t - x i) := by
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    rw [scaledKernel_apply]
    exact mul_pos (inv_pos.mpr hh) (gaussianPDFReal_pos 0 1 _ one_ne_zero)
  exact mul_pos hcard hsum

/-- Nonnegativity of the KDE-based stopping comparison `relL2Diff` evaluated on a finite grid. -/
theorem relL2Diff_kde_stopping_nonneg {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    (h₁ h₂ : ℝ) (x₁ : κ₁ → ℝ) (x₂ : κ₂ → ℝ) (grid : ι → ℝ) :
    0 ≤ relL2Diff (fun i ↦ parzenRosenblattKDE (gaussianPDFReal 0 1) h₂ x₂ (grid i))
      (fun i ↦ parzenRosenblattKDE (gaussianPDFReal 0 1) h₁ x₁ (grid i)) :=
  relL2Diff_nonneg _ _

/-- On a nonempty grid with nonempty samples and positive bandwidths, the Gaussian KDE stopping
criterion vanishes iff the two KDE curves agree at every grid point. -/
theorem relL2Diff_kde_stopping_eq_zero_iff {ι κ₁ κ₂ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ₁] [Fintype κ₂] [Nonempty κ₂] {h₁ h₂ : ℝ} (hh₂ : 0 < h₂)
    (x₁ : κ₁ → ℝ) (x₂ : κ₂ → ℝ) (grid : ι → ℝ) :
    relL2Diff (fun i ↦ parzenRosenblattKDE (gaussianPDFReal 0 1) h₂ x₂ (grid i))
        (fun i ↦ parzenRosenblattKDE (gaussianPDFReal 0 1) h₁ x₁ (grid i)) = 0 ↔
      ∀ i : ι, parzenRosenblattKDE (gaussianPDFReal 0 1) h₁ x₁ (grid i) =
        parzenRosenblattKDE (gaussianPDFReal 0 1) h₂ x₂ (grid i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : (fun i ↦ parzenRosenblattKDE (gaussianPDFReal 0 1) h₂ x₂ (grid i)) ≠ 0 := by
    intro h0
    have hi0 := congrFun h0 i₀
    exact (parzenRosenblattKDE_gaussian_pos hh₂ x₂ (grid i₀)).ne' hi0
  rw [relL2Diff_eq_zero_iff hne]
  exact ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩

end Papers.arxiv_2211_13420

end
