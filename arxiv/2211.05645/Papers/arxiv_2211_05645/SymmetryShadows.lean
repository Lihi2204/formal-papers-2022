module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Lindberg, Jose Rodriguez, "Invariants
   of SDP exactness in quadratic programming", arXiv:2211.05645,
   https://arxiv.org/abs/2211.05645. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Lindberg and Jose Israel Rodriguez, "Invariants of SDP exactness in quadratic programming",
arXiv:2211.05645 (v2), https://arxiv.org/abs/2211.05645. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05645.IdealGenerators
public import Papers.arxiv_2211_05645.SymmetryOrbits

import Mathlib.Algebra.Order.Star.Real

/-!
# Symmetry of Spectrahedral Shadows and Linear Changes of Variables

This module formalizes the second half of Section 3 (`\label{sec:3}`) of Julia Lindberg and
Jose Israel Rodriguez, "Invariants of SDP exactness in quadratic programming"
(`arXiv:2211.05645v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
linear changes of variables on spectrahedral shadows and SDP exact regions (Theorem 3.2,
`\label{thm:affine_sdp}`), congruence bijections of shadows and orbit decompositions under
subgroup actions (Corollary 3.3), and the two-variable symmetry example (Example 3.4,
`\label{ex:2}`).

## Main declarations

- `Papers.«arxiv-2211.05645».quadMatrix_compLinear_all`,
  `Papers.«arxiv-2211.05645».quadLinear_compLinear_all`,
  `Papers.«arxiv-2211.05645».lagrangianHessian_actPolyLeft`,
  `Papers.«arxiv-2211.05645».lagrangianHessian_compLinear`,
  `Papers.«arxiv-2211.05645».realVariety_actPolyLeft_eq_image`,
  `Papers.«arxiv-2211.05645».realVariety_compLinear_eq_image`: transformation laws for quadratic
  parts, Lagrangian Hessians, and real varieties under linear changes of coordinates.
- `Papers.«arxiv-2211.05645».mem_spectrahedralShadow_actPolyLeft_iff`,
  `Papers.«arxiv-2211.05645».mem_sdpExactRegion_actPolyLeft_iff`,
  `Papers.«arxiv-2211.05645».mem_spectrahedralShadow_compLinear_iff`,
  `Papers.«arxiv-2211.05645».mem_sdpExactRegion_compLinear_iff`,
  `Papers.«arxiv-2211.05645».mem_sdpExactRegion_compLinear_inv_iff`,
  `Papers.«arxiv-2211.05645».affine_sdp_compLinear_erratum`: congruence characterizations of
  spectrahedral shadows and SDP exact regions under `actPolyLeft` and `compLinear`, together with
  the literal `compLinear` counterexample.
- `Papers.«arxiv-2211.05645».spectrahedralShadow_image_eq_of_isSpanInvariant`,
  `Papers.«arxiv-2211.05645».spectrahedralShadowEquivOfIsSpanInvariant`,
  `Papers.«arxiv-2211.05645».sdpExactRegion_eq_biUnion_realOrbit`,
  `Papers.«arxiv-2211.05645».sdpExactRegion_eq_biUnion_groupAction`,
  `Papers.«arxiv-2211.05645».disjoint_iUnion_spectrahedralShadow_realOrbit`,
  `Papers.«arxiv-2211.05645».exists_realOrbit_partition_sdpExactRegion`,
  `Papers.«arxiv-2211.05645».spectrahedralShadow_not_invariant_of_varietyInvariant`: shadow
  bijections under `IsSpanInvariant`, orbit decompositions of `sdpExactRegion`, and a finite-group
  quadratic counterexample showing ideal/variety invariance alone do not preserve shadows.
- `Papers.«arxiv-2211.05645».ex34F`, `Papers.«arxiv-2211.05645».ex34C`,
  `Papers.«arxiv-2211.05645».ex34c`, `Papers.«arxiv-2211.05645».mem_sdpExactRegion_ex34_iff`,
  `Papers.«arxiv-2211.05645».mem_sdpExactRegion_ex34_neg_c1_iff`,
  `Papers.«arxiv-2211.05645».mem_sdpExactRegion_ex34_neg_c12_iff`: exactness locus and coordinate
  reflection symmetries of Example 3.4.

## Source correspondence

Compiled source: `arXiv:2211.05645v2` (`revision1-arxiv.tex`):
- `\label{sec:3}` (Section 3, lines 572–575): `realVariety_actPolyLeft_eq_image`,
  `realVariety_compLinear_eq_image`.
- `\label{thm:affine_sdp}`, `\label{M-QP}` (Theorem 3.2, lines 578–611):
  `lagrangianHessian_actPolyLeft`, `lagrangianHessian_compLinear`,
  `mem_spectrahedralShadow_actPolyLeft_iff`, `mem_sdpExactRegion_actPolyLeft_iff`,
  `mem_spectrahedralShadow_compLinear_iff`, `mem_sdpExactRegion_compLinear_iff`,
  `mem_sdpExactRegion_compLinear_inv_iff`, `affine_sdp_compLinear_erratum`.
- Corollary 3.3 (Section 3, lines 617–620):
  `spectrahedralShadow_image_eq_of_isSpanInvariant`, `spectrahedralShadowEquivOfIsSpanInvariant`,
  `sdpExactRegion_eq_biUnion_realOrbit`, `sdpExactRegion_eq_biUnion_groupAction`,
  `disjoint_iUnion_spectrahedralShadow_realOrbit`, `exists_realOrbit_partition_sdpExactRegion`,
  `spectrahedralShadow_not_invariant_of_varietyInvariant`.
- `\label{ex:2}` (Example 3.4, lines 624–635): `ex34F`, `ex34C`, `ex34c`, `qcqpObj_ex34`,
  `ncard_realOrbit_signGroup_ex34`, `mem_spectrahedralShadow_ex34_pos_one_iff`,
  `mem_spectrahedralShadow_ex34_neg_one_iff`, `mem_sdpExactRegion_ex34_iff`,
  `glInvTransposeCongr_neg_one_ex34`, `mem_sdpExactRegion_ex34_neg_c1_iff`,
  `glInvTransposeCongr_ex34ReflectY_ex34`, `mem_sdpExactRegion_ex34_neg_c12_iff`.

## Formalization notes

- In `arXiv:2211.05645v2`, Section 3, Theorem 3.2 (`\label{thm:affine_sdp}`, lines 572–584 of
  `revision1-arxiv.tex`), the prose defines $M \cdot F = \{f_1(Mx), \dots, f_m(Mx)\}$
  (`compLinear M.val`) and `(M-QCQP)` (`\label{M-QP}`) imposes $f_i(Mx) = 0$, while concluding
  $(M^{-\top} C M^{-1}, M^{-\top} c) \in \mathcal{R}_{M \cdot F}$. The proof
  (`\label{eq:M_inverse}`, lines 588–610) instead substitutes $f_i(M^{-1} x) = 0$
  (`actPolyLeft M`), for which the feasible set is $M \cdot \mathcal{V}_{\mathbb{R}}(F)$ and
  $(M^{-\top} C M^{-1}, M^{-\top} c)$ is the corresponding congruence
  (`mem_sdpExactRegion_actPolyLeft_iff`). Under literal $f_i(Mx)$ (`compLinear M.val`), the valid
  congruence is $(M^\top C M, M^\top c)$ (`mem_sdpExactRegion_compLinear_iff`), whereas
  $(M^{-\top} C M^{-1}, M^{-\top} c)$ does not lie in $\mathcal{R}_{M \cdot F}$ in general
  (`affine_sdp_compLinear_erratum`).
- In `arXiv:2211.05645v2`, Section 3, Corollary 3.3 (lines 546–548 and 617–620 of
  `revision1-arxiv.tex`), a group $\mathfrak{G} \subseteq \mathrm{GL}_n(\mathbb{R})$ is said to act
  on $F$ whenever $F(g \cdot x) = 0$ for all $x \in \mathcal{V}_{\mathbb{C}}(F)$ and
  $g \in \mathfrak{G}$ (`IsComplexVarietyInvariant`), and Corollary 3.3 asserts that $S_x$ and
  $S_{g \cdot x}$ are in bijection via $(C, c) \mapsto (g^{-\top} C g^{-1}, g^{-\top} c)$. Because
  the Lagrangian Hessian depends on the `ℝ`-linear span of the generators rather than solely on the
  variety or ideal, complex-variety invariance (and even ideal invariance) does not suffice for this
  map to preserve $S_x$ (`spectrahedralShadow_not_invariant_of_varietyInvariant`); `ℝ`-linear span
  invariance (`IsSpanInvariant`) yields the stated bijection
  (`spectrahedralShadow_image_eq_of_isSpanInvariant`, `spectrahedralShadowEquivOfIsSpanInvariant`),
  while the orbit-union identity for $\mathcal{R}_F$ holds under `IsRealVarietyInvariant`
  (`sdpExactRegion_eq_biUnion_groupAction`, `exists_realOrbit_partition_sdpExactRegion`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_05645

/-! ### Theorem 3.2: Linear changes of variables on shadows and SDP exact regions -/

section Theorem32

private lemma isHomogeneous_compLinear {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {p : MvPolynomial (Fin n) ℝ} {d : ℕ} (hp : p.IsHomogeneous d) :
    (compLinear M p).IsHomogeneous d := by
  rw [compLinear_def]
  have hg : ∀ i : Fin n,
      (∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j).IsHomogeneous 1 := fun i ↦
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun j _ ↦
      MvPolynomial.isHomogeneous_C_mul_X (M i j) j
  simpa only [one_mul] using hp.aeval _ hg

private lemma compLinear_homogeneousComponent {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (d : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    compLinear M (MvPolynomial.homogeneousComponent d f) =
      MvPolynomial.homogeneousComponent d (compLinear M f) := by
  have hdecomp : compLinear M f =
      ∑ k ∈ Finset.range (f.totalDegree + 1),
        compLinear M (MvPolynomial.homogeneousComponent k f) := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
    rw [map_sum]
  rw [hdecomp, map_sum]
  have hterm : ∀ k : ℕ, MvPolynomial.homogeneousComponent d
        (compLinear M (MvPolynomial.homogeneousComponent k f)) =
      if d = k then compLinear M (MvPolynomial.homogeneousComponent k f) else 0 := fun k ↦
    MvPolynomial.homogeneousComponent_of_mem
      (isHomogeneous_compLinear M (MvPolynomial.homogeneousComponent_isHomogeneous k f))
  simp_rw [hterm]
  by_cases hd : d < f.totalDegree + 1
  · simp [Finset.mem_range, hd]
  · simp [Finset.mem_range, hd, MvPolynomial.homogeneousComponent_eq_zero d f (by omega)]

private lemma homogeneousComponent_one_eq_quadPoly {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.homogeneousComponent 1 f = quadPoly 0 (quadLinear f) 0 := by
  ext d; rw [MvPolynomial.coeff_homogeneousComponent, quadPoly_def]
  simp only [Matrix.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
    MvPolynomial.coeff_sum]
  have hcoeff : ∀ i : Fin n, (MvPolynomial.C (2 * quadLinear f i) * MvPolynomial.X i).coeff d =
      if Finsupp.single i 1 = d then f.coeff (Finsupp.single i 1) else 0 := fun i ↦ by
    rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial, quadLinear_apply]
    split_ifs <;> ring
  simp_rw [hcoeff]
  by_cases hd : d.degree = 1
  · rw [ite_eq_left hd]
    have hmem : d ∈ Set.range (fun a : Fin n ↦ Finsupp.single a 1) := by
      rw [Finsupp.range_single_one]; exact hd
    obtain ⟨i, rfl⟩ := hmem
    simp_rw [Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)]; simp
  · rw [ite_eq_right hd]
    exact (Finset.sum_eq_zero fun i _ ↦
      ite_eq_right fun h ↦ hd (by rw [← h, Finsupp.degree_single])).symm

private lemma quadMatrix_homogeneousComponent_two {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    quadMatrix (MvPolynomial.homogeneousComponent 2 f) = quadMatrix f := by
  ext i j
  simp only [quadMatrix_toMatrix_apply, MvPolynomial.coeff_homogeneousComponent,
    map_add, Finsupp.degree_single, ite_true]

private lemma quadLinear_homogeneousComponent_one {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    quadLinear (MvPolynomial.homogeneousComponent 1 f) = quadLinear f := by
  ext i
  simp only [quadLinear_apply, MvPolynomial.coeff_homogeneousComponent,
    Finsupp.degree_single, ite_true]

/-- General congruence transformation of `quadMatrix` under `compLinear M` for arbitrary
polynomials. -/
theorem quadMatrix_compLinear_all {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    (quadMatrix (compLinear M f)).toMatrix = Mᵀ * (quadMatrix f).toMatrix * M := by
  rw [← quadMatrix_homogeneousComponent_two (compLinear M f),
    ← compLinear_homogeneousComponent, homogeneousComponent_two_eq_quadPoly, compLinear_quadPoly]
  have hsymm : (Mᵀ * (quadMatrix f).toMatrix * M).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (quadMatrix f).transpose_toMatrix, Matrix.mul_assoc]
  let B := Matrix.SymmFrobenius.ofIsSymm (Mᵀ * (quadMatrix f).toMatrix * M) hsymm
  have heq :
      quadPoly (Mᵀ * (quadMatrix f).toMatrix * M) (Mᵀ.mulVec 0) 0 = quadPoly B.toMatrix 0 0 := by
    simp [B]
  rw [heq, quadMatrix_quadPoly]; rfl

/-- General transformation of `quadLinear` under `compLinear M` for arbitrary polynomials. -/
theorem quadLinear_compLinear_all {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    quadLinear (compLinear M f) = Mᵀ.mulVec (quadLinear f) := by
  rw [← quadLinear_homogeneousComponent_one (compLinear M f),
    ← compLinear_homogeneousComponent, homogeneousComponent_one_eq_quadPoly,
    compLinear_quadPoly, Matrix.mul_zero, Matrix.zero_mul, quadLinear_quadPoly]

/-- General congruence transformation of `quadMatrix` under `actPolyLeft M`. -/
theorem quadMatrix_actPolyLeft_all {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    (quadMatrix (actPolyLeft M f)).toMatrix =
      (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).valᵀ * (quadMatrix f).toMatrix *
        (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val := by
  rw [actPolyLeft_def]; exact quadMatrix_compLinear_all _ f

/-- General transformation of `quadLinear` under `actPolyLeft M`. -/
theorem quadLinear_actPolyLeft_all {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    quadLinear (actPolyLeft M f) =
      (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).valᵀ.mulVec (quadLinear f) := by
  rw [actPolyLeft_def]; exact quadLinear_compLinear_all _ f

/-- Transformation of the Lagrangian Hessian under `actPolyLeft M` and `glInvTransposeCongr M`. -/
theorem lagrangianHessian_actPolyLeft {n m : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (F : Fin m → MvPolynomial (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) (lam : Fin m → ℝ) :
    lagrangianHessian (fun i ↦ actPolyLeft M (F i)) (glInvTransposeCongr M C c).1 lam =
      (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).valᵀ * lagrangianHessian F C lam *
        (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val := by
  rw [lagrangianHessian_def, lagrangianHessian_def, glInvTransposeCongr_fst_toMatrix,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [quadMatrix_actPolyLeft_all, Matrix.mul_smul, Matrix.smul_mul]

/-- Transformation of the Lagrangian Hessian under `compLinear M.val` and `glTransposeCongr M`. -/
theorem lagrangianHessian_compLinear {n m : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (F : Fin m → MvPolynomial (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) (lam : Fin m → ℝ) :
    lagrangianHessian (fun i ↦ compLinear M.val (F i)) (glTransposeCongr M C c).1 lam =
      M.valᵀ * lagrangianHessian F C lam * M.val := by
  simpa only [actPolyLeft_def, inv_inv, glInvTransposeCongr_def] using
    lagrangianHessian_actPolyLeft M⁻¹ F C c lam

private lemma gl_mulVec_injective {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    Function.Injective M.val.mulVec := fun u v huv ↦ by
  simpa only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec] using congrArg ((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val.mulVec) huv

private lemma gl_transpose_mul_mul_posDef_iff {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) {H : Matrix (Fin n) (Fin n) ℝ} :
    (M.valᵀ * H * M.val).PosDef ↔ H.PosDef := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.conjTranspose_mul_mul_same (gl_mulVec_injective M⁻¹)
    have heq :
        (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).valᴴ * (M.valᵀ * H * M.val) *
            (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val = H := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      calc (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).valᵀ * (M.valᵀ * H * M.val) *
            (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val
        _ = (M.val * (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val)ᵀ * H *
              (M.val * (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val) := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = H := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one,
              Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at h'
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      h.conjTranspose_mul_mul_same (gl_mulVec_injective M)

/-- Pushforward characterization of the real variety under `actPolyLeft M`. -/
theorem mem_realVariety_actPolyLeft_iff {n m : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (F : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) :
    M.val.mulVec x ∈ realVariety (fun i ↦ actPolyLeft M (F i)) ↔ x ∈ realVariety F := by
  simp only [mem_realVariety_iff, eval_actPolyLeft, Matrix.mulVec_mulVec, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

/-- Real variety under `actPolyLeft M` equals `M • realVariety F`. -/
theorem realVariety_actPolyLeft_eq_image {n m : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (F : Fin m → MvPolynomial (Fin n) ℝ) :
    realVariety (fun i ↦ actPolyLeft M (F i)) = (fun x ↦ M.val.mulVec x) '' realVariety F := by
  ext y
  refine ⟨fun hy ↦ ⟨(M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val.mulVec y, ?_, ?_⟩, ?_⟩
  · rw [← mem_realVariety_actPolyLeft_iff M]
    simpa only [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] using hy
  · dsimp only
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  · rintro ⟨x, hx, rfl⟩; exact (mem_realVariety_actPolyLeft_iff M F x).mpr hx

/-- Real variety under `compLinear M.val` equals `M⁻¹ • realVariety F`. -/
theorem realVariety_compLinear_eq_image {n m : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (F : Fin m → MvPolynomial (Fin n) ℝ) :
    realVariety (fun i ↦ compLinear M.val (F i)) =
      (fun x ↦ (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val.mulVec x) '' realVariety F := by
  simpa only [actPolyLeft_def, inv_inv] using realVariety_actPolyLeft_eq_image M⁻¹ F

/-- Equivalence of spectrahedral shadows under `actPolyLeft M` and `glInvTransposeCongr M`:
`(M⁻ᵀ C M⁻¹, M⁻ᵀ c) ∈ spectrahedralShadow (actPolyLeft M ∘ F) (M x)` iff
`(C, c) ∈ spectrahedralShadow F x`. -/
theorem mem_spectrahedralShadow_actPolyLeft_iff {n m : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (F : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    glInvTransposeCongr M C c ∈
        spectrahedralShadow (fun i ↦ actPolyLeft M (F i)) (M.val.mulVec x) ↔
      (C, c) ∈ spectrahedralShadow F x := by
  rw [mem_spectrahedralShadow_iff, mem_spectrahedralShadow_iff, mem_realVariety_actPolyLeft_iff]
  refine and_congr_right fun _ ↦ exists_congr fun lam ↦ ?_
  rw [lagrangianHessian_actPolyLeft, gl_transpose_mul_mul_posDef_iff M⁻¹]
  refine and_congr_right fun _ ↦ ?_
  have hmul :
      ((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).valᵀ * lagrangianHessian F C lam *
          (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val).mulVec (M.val.mulVec x) =
        (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).valᵀ.mulVec
          ((lagrangianHessian F C lam).mulVec x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (_ * _) _ _, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hstat :
      (glInvTransposeCongr M C c).2 - ∑ i : Fin m, lam i • quadLinear (actPolyLeft M (F i)) +
          ((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).valᵀ * lagrangianHessian F C lam *
            (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val).mulVec (M.val.mulVec x) =
        (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).valᵀ.mulVec
          (c - ∑ i : Fin m, lam i • quadLinear (F i) + (lagrangianHessian F C lam).mulVec x) := by
    rw [glInvTransposeCongr_snd, hmul]; simp_rw [quadLinear_actPolyLeft_all]
    rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_sum]; simp_rw [Matrix.mulVec_smul]
  rw [hstat]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, Matrix.mulVec_zero]⟩
  let MT : Matrix.GeneralLinearGroup (Fin n) ℝ :=
    ⟨(M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).valᵀ, M.valᵀ,
      by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.transpose_one]⟩
  exact (gl_mulVec_injective MT) (h0.trans (Matrix.mulVec_zero _).symm)

/-- Equivalence of SDP exact regions under `actPolyLeft M` and `glInvTransposeCongr M`:
`(M⁻ᵀ C M⁻¹, M⁻ᵀ c) ∈ sdpExactRegion (actPolyLeft M ∘ F) ↔ (C, c) ∈ sdpExactRegion F`. -/
theorem mem_sdpExactRegion_actPolyLeft_iff {n m : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (F : Fin m → MvPolynomial (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    glInvTransposeCongr M C c ∈ sdpExactRegion (fun i ↦ actPolyLeft M (F i)) ↔
      (C, c) ∈ sdpExactRegion F := by
  rw [sdpExactRegion_eq_iUnion_spectrahedralShadow, sdpExactRegion_eq_iUnion_spectrahedralShadow,
    realVariety_actPolyLeft_eq_image]
  simp only [Set.mem_iUnion, Set.mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hmem⟩ ↦
      ⟨x, hx, (mem_spectrahedralShadow_actPolyLeft_iff M F x C c).mp hmem⟩,
    fun ⟨x, hx, hmem⟩ ↦ ⟨M.val.mulVec x, ⟨x, hx, rfl⟩,
      (mem_spectrahedralShadow_actPolyLeft_iff M F x C c).mpr hmem⟩⟩

/-- Equivalence of spectrahedral shadows under `compLinear M.val` and `glTransposeCongr M`:
`(Mᵀ C M, Mᵀ c) ∈ spectrahedralShadow (compLinear M.val ∘ F) (M⁻¹ x)` iff
`(C, c) ∈ spectrahedralShadow F x`. -/
theorem mem_spectrahedralShadow_compLinear_iff {n m : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (F : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    glTransposeCongr M C c ∈
        spectrahedralShadow (fun i ↦ compLinear M.val (F i))
          ((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val.mulVec x) ↔
      (C, c) ∈ spectrahedralShadow F x := by
  simpa only [actPolyLeft_def, inv_inv, glInvTransposeCongr_def] using
    mem_spectrahedralShadow_actPolyLeft_iff M⁻¹ F x C c

/-- Equivalence of SDP exact regions under `compLinear M.val` and `glTransposeCongr M`:
`(Mᵀ C M, Mᵀ c) ∈ sdpExactRegion (compLinear M.val ∘ F) ↔ (C, c) ∈ sdpExactRegion F`. -/
theorem mem_sdpExactRegion_compLinear_iff {n m : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (F : Fin m → MvPolynomial (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    glTransposeCongr M C c ∈ sdpExactRegion (fun i ↦ compLinear M.val (F i)) ↔
      (C, c) ∈ sdpExactRegion F := by
  simpa only [actPolyLeft_def, inv_inv, glInvTransposeCongr_def] using
    mem_sdpExactRegion_actPolyLeft_iff M⁻¹ F C c

/-- Equivalence of SDP exact regions under `compLinear M⁻¹.val` and `glInvTransposeCongr M`:
`(M⁻ᵀ C M⁻¹, M⁻ᵀ c) ∈ sdpExactRegion (compLinear M⁻¹.val ∘ F) ↔ (C, c) ∈ sdpExactRegion F`. -/
theorem mem_sdpExactRegion_compLinear_inv_iff {n m : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (F : Fin m → MvPolynomial (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    glInvTransposeCongr M C c ∈
        sdpExactRegion (fun i ↦
          compLinear (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val (F i)) ↔
      (C, c) ∈ sdpExactRegion F := by
  simpa only [actPolyLeft_def] using mem_sdpExactRegion_actPolyLeft_iff M F C c

private lemma quadMatrix_X0_sq_sub_one :
    (quadMatrix (MvPolynomial.X (0 : Fin 2) ^ 2 - 1 : MvPolynomial (Fin 2) ℝ)).toMatrix =
      !![(1 : ℝ), 0; 0, 0] := by
  have hF0 : (MvPolynomial.X (0 : Fin 2) ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) =
      quadPoly !![(1 : ℝ), 0; 0, 0] 0 (-1) := by
    simp [quadPoly_def, Fin.sum_univ_two, pow_two]; ring
  let Q : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.ofIsSymm
    !![(1 : ℝ), 0; 0, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  rw [hF0]; change (quadMatrix (quadPoly Q.toMatrix 0 (-1))).toMatrix = Q.toMatrix
  rw [quadMatrix_quadPoly]

private lemma quadLinear_X0_sq_sub_one :
    quadLinear (MvPolynomial.X (0 : Fin 2) ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) = 0 := by
  have hF0 : (MvPolynomial.X (0 : Fin 2) ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) =
      quadPoly !![(1 : ℝ), 0; 0, 0] 0 (-1) := by
    simp [quadPoly_def, Fin.sum_univ_two, pow_two]; ring
  rw [hF0, quadLinear_quadPoly]

/-- Counterexample showing that under literal `compLinear M.val (F i)` ($f_i(M x)$) on a quadratic
system `F`, `(C, c) ∈ sdpExactRegion F` does not imply
`glInvTransposeCongr M C c ∈ sdpExactRegion (fun i ↦ compLinear M.val (F i))`. -/
theorem affine_sdp_compLinear_erratum :
    let F : Fin 1 → MvPolynomial (Fin 2) ℝ := ![MvPolynomial.X 0 ^ 2 - 1]
    let C : Matrix.SymmFrobenius (Fin 2) :=
      Matrix.SymmFrobenius.ofIsSymm !![(0 : ℝ), 1; 1, 1]
        (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    let c : Fin 2 → ℝ := ![-3, -2]
    let M : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℝ), 1; 0, 1]
        (by norm_num [Matrix.det_fin_two])
    (∀ i, (F i).totalDegree ≤ 2) ∧ (C, c) ∈ sdpExactRegion F ∧
      glInvTransposeCongr M C c ∉ sdpExactRegion (fun i ↦ compLinear M.val (F i)) := by
  intro F C c M
  have hF0_eq : (F 0 : MvPolynomial (Fin 2) ℝ) = quadPoly !![(1 : ℝ), 0; 0, 0] 0 (-1) := by
    simp [F, quadPoly_def, Fin.sum_univ_two, pow_two]; ring
  have hdeg : ∀ i, (F i).totalDegree ≤ 2 := fun i ↦ by
    rw [Fin.eq_zero i, hF0_eq]; exact totalDegree_quadPoly_le _ _ _
  have hQ0 : (quadMatrix (F 0)).toMatrix = !![(1 : ℝ), 0; 0, 0] := quadMatrix_X0_sq_sub_one
  have hL0 : quadLinear (F 0) = 0 := quadLinear_X0_sq_sub_one
  have hH : lagrangianHessian F C ![-2] = !![(2 : ℝ), 1; 1, 1] := by
    ext i j; rw [lagrangianHessian_apply, Fin.sum_univ_one, hQ0]
    fin_cases i <;> fin_cases j <;> simp [C]
  refine ⟨hdeg, ?_, ?_⟩
  · rw [mem_sdpExactRegion_iff]
    refine ⟨![1, 1], by rw [mem_realVariety_iff, Fin.forall_fin_one]; simp [F], ![-2], ?_, ?_⟩
    · rw [hH]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp))
        fun v hv ↦ ?_
      have hv0 : v 0 ^ 2 + (v 0 + v 1) ^ 2 > 0 := by
        by_contra hle; push Not at hle
        have h1 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1)]
        have h2 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1)]
        exact hv (by ext i; fin_cases i <;> simp [h1, h2])
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial] using by linarith
    · ext i; rw [lagrangianHessian_def, Fin.sum_univ_one, hL0, ← lagrangianHessian_def, hH]
      fin_cases i <;> simp [c] <;> norm_num
  · rw [mem_sdpExactRegion_iff]; rintro ⟨_, _, mu, hpos, _⟩
    have hMinv : (M⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ).val = !![(1 : ℝ), -1; 0, 1] := by
      have h1 : M.val * (M⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ).val = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hM : M.val = !![(1 : ℝ), 1; 0, 1] := rfl
      rw [hM] at h1
      calc (M⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ).val
        _ = !![(1 : ℝ), -1; 0, 1] * (!![(1 : ℝ), 1; 0, 1] *
              (M⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ).val) := by
            rw [← Matrix.mul_assoc, show !![(1 : ℝ), -1; 0, 1] * !![(1 : ℝ), 1; 0, 1] = 1 by
              ext i j; fin_cases i <;> fin_cases j <;> simp, Matrix.one_mul]
        _ = !![(1 : ℝ), -1; 0, 1] := by rw [h1, Matrix.mul_one]
    let v : Fin 2 → ℝ := ![1, -1]
    have hneg := hpos.dotProduct_mulVec_pos
      (fun h0 : v = 0 ↦ by have h00 := congrFun h0 0; simp [v] at h00)
    have hval : star v ⬝ᵥ ((lagrangianHessian (fun i ↦ compLinear M.val (F i))
        (glInvTransposeCongr M C c).1 mu) *ᵥ v) = -3 := by
      rw [lagrangianHessian_def, glInvTransposeCongr_fst_toMatrix, hMinv]
      simp only [Fin.sum_univ_one, Fin.isValue, quadMatrix_compLinear_all, hQ0, star_trivial]
      have hM : M.val = !![(1 : ℝ), 1; 0, 1] := rfl
      rw [hM]; simp [v, C, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]; ring
    linarith

end Theorem32

/-! ### Corollary 3.3: Bijection of shadows and orbit partition under span invariance -/

section Corollary33

/-- Two polynomial systems with equal `ℝ`-linear spans have identical real varieties. -/
theorem realVariety_eq_of_span_eq {n m k : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    {G : Fin k → MvPolynomial (Fin n) ℝ}
    (h : Submodule.span ℝ (Set.range F) = Submodule.span ℝ (Set.range G)) :
    realVariety F = realVariety G := by
  ext x; simp only [mem_realVariety_iff]
  refine ⟨fun hx j ↦ ?_, fun hx i ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (by rw [h]; exact Submodule.subset_span ⟨j, rfl⟩)
    rw [← hc, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by simp [Algebra.smul_def, hx i]
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (by rw [← h]; exact Submodule.subset_span ⟨i, rfl⟩)
    rw [← hc, map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by simp [Algebra.smul_def, hx j]

/-- Under `IsSpanInvariant G F`, `glInvTransposeCongr g` maps `spectrahedralShadow F x` onto
`spectrahedralShadow F (g.val.mulVec x)` for every `g ∈ G`. -/
theorem spectrahedralShadow_image_eq_of_isSpanInvariant {n m : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)}
    {F : Fin m → MvPolynomial (Fin n) ℝ} (hG : IsSpanInvariant G F)
    {g : Matrix.GeneralLinearGroup (Fin n) ℝ} (hg : g ∈ G) (x : Fin n → ℝ) :
    (fun p ↦ glInvTransposeCongr g p.1 p.2) '' spectrahedralShadow F x =
      spectrahedralShadow F (g.val.mulVec x) := by
  have hspan := (isSpanInvariant_iff_span_eq G F).mp hG g hg
  ext ⟨C', c'⟩; refine ⟨?_, ?_⟩
  · rintro ⟨⟨C, c⟩, hmem, hEq⟩
    have hmem' : (C', c') ∈ spectrahedralShadow (fun i ↦ actPolyLeft g (F i)) (g.val.mulVec x) :=
      hEq ▸ (mem_spectrahedralShadow_actPolyLeft_iff g F x C c).mpr hmem
    rwa [← spectrahedralShadow_eq_of_span_eq hspan (g.val.mulVec x)]
  · intro hmem
    refine ⟨glInvTransposeCongr g⁻¹ C' c', ?_, glInvTransposeCongr_inv_right g C' c'⟩
    have hmem' : (C', c') ∈ spectrahedralShadow (fun i ↦ actPolyLeft g (F i)) (g.val.mulVec x) :=
      by rwa [spectrahedralShadow_eq_of_span_eq hspan (g.val.mulVec x)]
    rw [← mem_spectrahedralShadow_actPolyLeft_iff g F x]
    simpa only [glInvTransposeCongr_inv_right g C' c'] using hmem'

/-- Under `IsSpanInvariant G F`, `glInvTransposeCongr g` induces an equivalence between
`spectrahedralShadow F x` and `spectrahedralShadow F (g.val.mulVec x)`. -/
noncomputable def spectrahedralShadowEquivOfIsSpanInvariant {n m : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)}
    {F : Fin m → MvPolynomial (Fin n) ℝ} (hG : IsSpanInvariant G F)
    {g : Matrix.GeneralLinearGroup (Fin n) ℝ} (hg : g ∈ G) (x : Fin n → ℝ) :
    spectrahedralShadow F x ≃ spectrahedralShadow F (g.val.mulVec x) where
  toFun p := ⟨glInvTransposeCongr g p.1.1 p.1.2,
    by rw [← spectrahedralShadow_image_eq_of_isSpanInvariant hG hg x]; exact ⟨p.1, p.2, rfl⟩⟩
  invFun q := ⟨glInvTransposeCongr g⁻¹ q.1.1 q.1.2, by
    have hmem : glInvTransposeCongr g⁻¹ q.1.1 q.1.2 ∈
        spectrahedralShadow F
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val.mulVec (g.val.mulVec x)) := by
      rw [← spectrahedralShadow_image_eq_of_isSpanInvariant hG (G.inv_mem hg)]
      exact ⟨q.1, q.2, rfl⟩
    simpa only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] using hmem⟩
  left_inv p := Subtype.ext (glInvTransposeCongr_inv_left g p.1.1 p.1.2)
  right_inv q := Subtype.ext (glInvTransposeCongr_inv_right g q.1.1 q.1.2)

/-- Underlying pair of `spectrahedralShadowEquivOfIsSpanInvariant hG hg x p`. -/
@[simp] lemma spectrahedralShadowEquivOfIsSpanInvariant_coe_apply {n m : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)}
    {F : Fin m → MvPolynomial (Fin n) ℝ} (hG : IsSpanInvariant G F)
    {g : Matrix.GeneralLinearGroup (Fin n) ℝ} (hg : g ∈ G) (x : Fin n → ℝ)
    (p : spectrahedralShadow F x) :
    (spectrahedralShadowEquivOfIsSpanInvariant hG hg x p :
      Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) = glInvTransposeCongr g p.1.1 p.1.2 := (rfl)

/-- Underlying pair of `(spectrahedralShadowEquivOfIsSpanInvariant hG hg x).symm q`. -/
@[simp] lemma spectrahedralShadowEquivOfIsSpanInvariant_symm_coe_apply {n m : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)}
    {F : Fin m → MvPolynomial (Fin n) ℝ} (hG : IsSpanInvariant G F)
    {g : Matrix.GeneralLinearGroup (Fin n) ℝ} (hg : g ∈ G) (x : Fin n → ℝ)
    (q : spectrahedralShadow F (g.val.mulVec x)) :
    ((spectrahedralShadowEquivOfIsSpanInvariant hG hg x).symm q :
      Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) = glInvTransposeCongr g⁻¹ q.1.1 q.1.2 := (rfl)

/-- For any set `R` whose `G`-orbits cover `realVariety F`,
`sdpExactRegion F = ⋃ x ∈ R, ⋃ y ∈ realOrbit G F x, spectrahedralShadow F y`. -/
theorem sdpExactRegion_eq_biUnion_realOrbit {n m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)) (F : Fin m → MvPolynomial (Fin n) ℝ)
    (R : Set (Fin n → ℝ)) (hR_cover : realVariety F = ⋃ x ∈ R, realOrbit G F x) :
    sdpExactRegion F = ⋃ x ∈ R, ⋃ y ∈ realOrbit G F x, spectrahedralShadow F y := by
  rw [sdpExactRegion_eq_iUnion_spectrahedralShadow]
  ext p; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨y, hy, hp⟩ ↦ ?_, fun ⟨_, _, y, hxy, hp⟩ ↦ ⟨y, (mem_realOrbit_iff.mp hxy).1, hp⟩⟩
  have hy' : y ∈ ⋃ x ∈ R, realOrbit G F x := hR_cover ▸ hy
  simp only [Set.mem_iUnion] at hy'
  rcases hy' with ⟨x, hxR, hxy⟩; exact ⟨x, hxR, y, hxy, hp⟩

/-- Orbit-action union version of `sdpExactRegion_eq_biUnion_realOrbit` under
`IsRealVarietyInvariant G F`. -/
theorem sdpExactRegion_eq_biUnion_groupAction {n m : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)}
    {F : Fin m → MvPolynomial (Fin n) ℝ} (hG : IsRealVarietyInvariant G F)
    (R : Set (Fin n → ℝ)) (hR_sub : R ⊆ realVariety F)
    (hR_cover : realVariety F = ⋃ x ∈ R, realOrbit G F x) :
    sdpExactRegion F = ⋃ x ∈ R, ⋃ g ∈ G, spectrahedralShadow F (g.val.mulVec x) := by
  rw [sdpExactRegion_eq_biUnion_realOrbit G F R hR_cover]
  ext p; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨x, hxR, y, hxy, hp⟩ ↦ ?_, fun ⟨x, hxR, g, hg, hp⟩ ↦ ?_⟩
  · obtain ⟨g, hg, rfl⟩ := (mem_realOrbit_of_invariant hG (hR_sub hxR)).mp hxy
    exact ⟨x, hxR, g, hg, hp⟩
  · exact ⟨x, hxR, g.val.mulVec x,
      (mem_realOrbit_of_invariant hG (hR_sub hxR)).mpr ⟨g, hg, rfl⟩, hp⟩

/-- For quadratic systems (`∀ i, (F i).totalDegree ≤ 2`), orbit-union shadows over disjoint real
orbits are disjoint. -/
theorem disjoint_iUnion_spectrahedralShadow_realOrbit {n m : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)}
    {F : Fin m → MvPolynomial (Fin n) ℝ} (hF : ∀ i, (F i).totalDegree ≤ 2)
    {x₁ x₂ : Fin n → ℝ} (hdisj : Disjoint (realOrbit G F x₁) (realOrbit G F x₂)) :
    Disjoint (⋃ y ∈ realOrbit G F x₁, spectrahedralShadow F y)
      (⋃ y ∈ realOrbit G F x₂, spectrahedralShadow F y) := by
  rw [Set.disjoint_left]; intro p hp₁ hp₂; simp only [Set.mem_iUnion] at hp₁ hp₂
  rcases hp₁ with ⟨y₁, hy₁, hpy₁⟩; rcases hp₂ with ⟨y₂, hy₂, hpy₂⟩
  exact Set.disjoint_left.mp
    (spectrahedralShadow_disjoint hF fun h ↦ Set.disjoint_left.mp hdisj hy₁ (by rw [h]; exact hy₂))
    hpy₁ hpy₂

/-- Under `IsRealVarietyInvariant G F` for a quadratic system `F`, there exists a set of real
orbit representatives `R ⊆ realVariety F` with pairwise disjoint orbits partitioning
`sdpExactRegion F` into pairwise disjoint orbit-unions
`⋃ g ∈ G, spectrahedralShadow F (g.val.mulVec x)`. -/
theorem exists_realOrbit_partition_sdpExactRegion {n m : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)}
    {F : Fin m → MvPolynomial (Fin n) ℝ} (hG : IsRealVarietyInvariant G F)
    (hF : ∀ i, (F i).totalDegree ≤ 2) :
    ∃ R ⊆ realVariety F,
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → Disjoint (realOrbit G F x) (realOrbit G F y)) ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y →
        Disjoint (⋃ g ∈ G, spectrahedralShadow F (g.val.mulVec x))
          (⋃ g ∈ G, spectrahedralShadow F (g.val.mulVec y))) ∧
      sdpExactRegion F = ⋃ x ∈ R, ⋃ g ∈ G, spectrahedralShadow F (g.val.mulVec x) := by
  obtain ⟨R, hRsub, _, hdisj, hcov⟩ := exists_realOrbit_representatives G F
  have horb_eq : ∀ x ∈ R,
      (⋃ g ∈ G, spectrahedralShadow F (g.val.mulVec x)) =
        ⋃ y ∈ realOrbit G F x, spectrahedralShadow F y := fun x hxR ↦ by
    ext p; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨g, hg, hp⟩ ↦
        ⟨g.val.mulVec x, (mem_realOrbit_of_invariant hG (hRsub hxR)).mpr ⟨g, hg, rfl⟩, hp⟩,
      fun ⟨y, hy, hp⟩ ↦ by
        obtain ⟨g, hg, rfl⟩ := (mem_realOrbit_of_invariant hG (hRsub hxR)).mp hy
        exact ⟨g, hg, hp⟩⟩
  refine ⟨R, hRsub, hdisj, fun x hx y hy hxy ↦ ?_,
    sdpExactRegion_eq_biUnion_groupAction hG R hRsub hcov⟩
  rw [horb_eq x hx, horb_eq y hy]
  exact disjoint_iUnion_spectrahedralShadow_realOrbit hF (hdisj x hx y hy hxy)

/-- Counterexample showing that for a quadratic system `F` and a finite subgroup `G ≤ GL_n(ℝ)`,
ideal, complex-variety, and real-variety invariance do not suffice for `glInvTransposeCongr g` to
preserve `spectrahedralShadow F`. -/
theorem spectrahedralShadow_not_invariant_of_varietyInvariant :
    let F : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      ![MvPolynomial.X 0 ^ 2 - 1, MvPolynomial.X 0 * MvPolynomial.X 1 - 1]
    let g : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℝ), 1; 1, 0]
        (by norm_num [Matrix.det_fin_two])
    let G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ) := Subgroup.closure {g}
    let C : Matrix.SymmFrobenius (Fin 2) :=
      Matrix.SymmFrobenius.ofIsSymm !![(0 : ℝ), 0; 0, 1]
        (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    let c : Fin 2 → ℝ := ![-1, -1]
    let x : Fin 2 → ℝ := ![1, 1]
    (G : Set (Matrix.GeneralLinearGroup (Fin 2) ℝ)).Finite ∧
      (∀ i, (F i).totalDegree ≤ 2) ∧
      IsIdealInvariant G F ∧ IsComplexVarietyInvariant G F ∧ IsRealVarietyInvariant G F ∧
      g ∈ G ∧ (C, c) ∈ spectrahedralShadow F x ∧
      glInvTransposeCongr g C c ∉ spectrahedralShadow F (g.val.mulVec x) := by
  intro F g G C c x
  have hg_sq : g * g = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
  have hg_inv : g⁻¹ = g := inv_eq_of_mul_eq_one_left hg_sq
  have hmem_pair : ∀ h ∈ G, h = 1 ∨ h = g := fun h hh ↦
    Subgroup.closure_induction (fun _ hk ↦ Or.inr (Set.mem_singleton_iff.mp hk)) (Or.inl rfl)
      (by rintro a b _ _ (rfl | rfl) (rfl | rfl) <;>
        [exact Or.inl (mul_one 1); exact Or.inr (one_mul g);
         exact Or.inr (mul_one g); exact Or.inl hg_sq])
      (by rintro a _ (rfl | rfl) <;> [exact Or.inl inv_one; exact Or.inr hg_inv]) hh
  have hG_fin : (G : Set (Matrix.GeneralLinearGroup (Fin 2) ℝ)).Finite :=
    Set.Finite.subset (Set.toFinite ({1, g} : Set (Matrix.GeneralLinearGroup (Fin 2) ℝ)))
      fun h hh ↦ hmem_pair h hh
  have hg_ideal : ∀ i : Fin 2, actPolyLeft g (F i) ∈ polyIdeal F := by
    have h01 : MvPolynomial.X 1 ^ 2 - 1 ∈ polyIdeal F := by
      refine mem_polyIdeal_iff_exists_fin.mpr
        ⟨![-(MvPolynomial.X 1 ^ 2), MvPolynomial.X 0 * MvPolynomial.X 1 + 1], ?_⟩
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, F]; ring
    have h10 : MvPolynomial.X 1 * MvPolynomial.X 0 - 1 ∈ polyIdeal F := by
      rw [mul_comm (MvPolynomial.X 1) (MvPolynomial.X 0)]; exact mem_polyIdeal_self F 1
    have hact0 : actPolyLeft g (F 0) = MvPolynomial.X 1 ^ 2 - 1 := by
      simp [F, actPolyLeft_def, hg_inv, g, compLinear_X, Fin.sum_univ_two]
    have hact1 : actPolyLeft g (F 1) = MvPolynomial.X 1 * MvPolynomial.X 0 - 1 := by
      simp [F, actPolyLeft_def, hg_inv, g, compLinear_X, Fin.sum_univ_two]
    intro i; fin_cases i
    · change actPolyLeft g (F 0) ∈ polyIdeal F; rw [hact0]; exact h01
    · change actPolyLeft g (F 1) ∈ polyIdeal F; rw [hact1]; exact h10
  have hG_ideal : IsIdealInvariant G F := (isIdealInvariant_def G F).mpr fun h hh i ↦ by
    rcases hmem_pair h hh with rfl | rfl
    · rw [actPolyLeft_one]; exact mem_polyIdeal_self F i
    · exact hg_ideal i
  have hF0_eq : F 0 = quadPoly !![(1 : ℝ), 0; 0, 0] 0 (-1) := by
    simp [F, quadPoly_def, Fin.sum_univ_two, pow_two]; ring
  have hF1_eq : F 1 = quadPoly !![(0 : ℝ), 1 / 2; 1 / 2, 0] 0 (-1) := by
    rw [quadPoly_def]
    simp only [F, Matrix.cons_val_one, Fin.sum_univ_two, Pi.zero_apply, mul_zero, map_zero,
      zero_mul, Finset.sum_const_zero, add_zero, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val', zero_add, map_neg, map_one]
    have h12 :
        (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) + MvPolynomial.C (1 / 2 : ℝ) =
          1 := by
      rw [← map_add]; norm_num
    linear_combination -(MvPolynomial.X 0 * MvPolynomial.X 1) * h12
  have hdeg : ∀ i, (F i).totalDegree ≤ 2 := fun i ↦ by
    fin_cases i
    · change (F 0).totalDegree ≤ 2; rw [hF0_eq]; exact totalDegree_quadPoly_le _ _ _
    · change (F 1).totalDegree ≤ 2; rw [hF1_eq]; exact totalDegree_quadPoly_le _ _ _
  have hQ0 : (quadMatrix (F 0)).toMatrix = !![(1 : ℝ), 0; 0, 0] := quadMatrix_X0_sq_sub_one
  have hQ1 : (quadMatrix (F 1)).toMatrix = !![(0 : ℝ), 1 / 2; 1 / 2, 0] := by
    let Q : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.ofIsSymm
      !![(0 : ℝ), 1 / 2; 1 / 2, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    rw [hF1_eq]; change (quadMatrix (quadPoly Q.toMatrix 0 (-1))).toMatrix = Q.toMatrix
    rw [quadMatrix_quadPoly]
  have hL0 : quadLinear (F 0) = 0 := quadLinear_X0_sq_sub_one
  have hL1 : quadLinear (F 1) = 0 := by rw [hF1_eq, quadLinear_quadPoly]
  refine ⟨hG_fin, hdeg, hG_ideal, hG_ideal.isComplexVarietyInvariant,
    hG_ideal.isComplexVarietyInvariant.isRealVarietyInvariant,
    Subgroup.subset_closure (Set.mem_singleton g), ?_, ?_⟩
  · rw [mem_spectrahedralShadow_iff]
    have hH : lagrangianHessian F C ![-1, 0] = 1 := by
      ext i j; rw [lagrangianHessian_apply, Fin.sum_univ_two, hQ0, hQ1]
      fin_cases i <;> fin_cases j <;> simp [C]
    refine ⟨by rw [mem_realVariety_iff]; intro i; fin_cases i <;> simp [F, x],
      ![-1, 0], by rw [hH]; exact Matrix.PosDef.one, ?_⟩
    ext i; rw [hH, Fin.sum_univ_two, hL0, hL1]; fin_cases i <;> simp [c, x]
  · rw [mem_spectrahedralShadow_iff]; rintro ⟨_, lam, hpos, _⟩
    have hdiag : lagrangianHessian F (glInvTransposeCongr g C c).1 lam 1 1 = 0 := by
      rw [lagrangianHessian_apply, Fin.sum_univ_two, hQ0, hQ1, glInvTransposeCongr_fst_toMatrix,
        hg_inv]
      have hgval : g.val = !![(0 : ℝ), 1; 1, 0] := rfl
      simp [hgval, C, Matrix.mul_apply, Fin.sum_univ_two]
    have hpos_diag := hpos.diag_pos (i := (1 : Fin 2))
    rw [hdiag] at hpos_diag; exact lt_irrefl (0 : ℝ) hpos_diag

end Corollary33

/-! ### Example 3.4: Exactness region and symmetries for `min x₂² + c₁₂ x₁x₂ + 2 c₁ x₁, x₁² = 1`
-/

section Example34

/-- Single-equation constraint system `![X 0 ^ 2 - 1]` in two real variables. -/
noncomputable def ex34F : Fin 1 → MvPolynomial (Fin 2) ℝ := ![MvPolynomial.X 0 ^ 2 - 1]

/-- Definitional formula for `ex34F`. -/
lemma ex34F_def : ex34F = ![MvPolynomial.X 0 ^ 2 - 1] := (rfl)

/-- Entry `0` of `ex34F` equals `X 0 ^ 2 - 1`. -/
@[simp] lemma ex34F_zero : ex34F 0 = MvPolynomial.X 0 ^ 2 - 1 := (rfl)

/-- Symmetric objective matrix `[[0, c12 / 2], [c12 / 2, 1]]` for `x₂² + c12 x₁ x₂`. -/
noncomputable def ex34C (c12 : ℝ) : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.ofIsSymm !![(0 : ℝ), c12 / 2; c12 / 2, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)

/-- Underlying matrix of `ex34C c12`. -/
@[simp] lemma ex34C_toMatrix (c12 : ℝ) :
    (ex34C c12).toMatrix = !![(0 : ℝ), c12 / 2; c12 / 2, 1] := (rfl)

/-- Linear objective vector `![c1, 0]` for `2 c1 x₁`. -/
def ex34c (c1 : ℝ) : Fin 2 → ℝ := ![c1, 0]

/-- Definitional formula for `ex34c`. -/
lemma ex34c_def (c1 : ℝ) : ex34c c1 = ![c1, 0] := (rfl)

/-- Coordinate `0` of `ex34c c1` is `c1`. -/
@[simp] lemma ex34c_zero (c1 : ℝ) : ex34c c1 0 = c1 := (rfl)

/-- Coordinate `1` of `ex34c c1` is `0`. -/
@[simp] lemma ex34c_one (c1 : ℝ) : ex34c c1 1 = 0 := (rfl)

/-- The QCQP objective `qcqpObj (ex34C c12) (ex34c c1) x` equals
`x 1 ^ 2 + c12 * x 0 * x 1 + 2 * c1 * x 0`. -/
theorem qcqpObj_ex34 (c12 c1 : ℝ) (x : Fin 2 → ℝ) :
    qcqpObj (ex34C c12) (ex34c c1) x = x 1 ^ 2 + c12 * x 0 * x 1 + 2 * c1 * x 0 := by
  rw [qcqpObj_def]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

/-- Membership in `realVariety ex34F` is `x 0 = 1 ∨ x 0 = -1`. -/
theorem mem_realVariety_ex34_iff (x : Fin 2 → ℝ) :
    x ∈ realVariety ex34F ↔ x 0 = 1 ∨ x 0 = -1 := by
  rw [mem_realVariety_iff, Fin.forall_fin_one]
  simp only [ex34F_zero, map_sub, map_pow, MvPolynomial.eval_X, map_one, sub_eq_zero]
  exact sq_eq_one_iff

/-- `ex34F` equals `exSymF (diag(1, 0))`. -/
theorem ex34F_eq_exSymF :
    ex34F = exSymF (Matrix.SymmFrobenius.ofIsSymm !![(1 : ℝ), 0; 0, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)) := by
  ext i; rw [Fin.eq_zero i]
  simp [ex34F_zero, exSymF_zero, quadPoly_def, Fin.sum_univ_two, pow_two]; ring

/-- `signGroup 2` is linear-span invariant on `ex34F`. -/
theorem isSpanInvariant_signGroup_ex34 : IsSpanInvariant (signGroup 2) ex34F := by
  rw [ex34F_eq_exSymF]; exact isSpanInvariant_signGroup_exSymF _

/-- Every `x ∈ realVariety ex34F` has `x ≠ -x` and real orbit of cardinality `2`. -/
theorem ncard_realOrbit_signGroup_ex34 {x : Fin 2 → ℝ} (hx : x ∈ realVariety ex34F) :
    x ≠ -x ∧ (realOrbit (signGroup 2) ex34F x).ncard = 2 := by
  have hne : x ≠ -x := fun h ↦ by
    have h0 := congrFun h 0; rw [Pi.neg_apply] at h0
    rcases (mem_realVariety_ex34_iff x).mp hx with hx0 | hx0 <;> linarith
  have horb : realOrbit (signGroup 2) ex34F x = {x, -x} := by
    ext y
    rw [mem_realOrbit_of_invariant isSpanInvariant_signGroup_ex34.isRealVarietyInvariant hx]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hg, rfl⟩
      rcases mem_signGroup_iff.mp hg with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (Set.mem_singleton_iff.mpr (by
          rw [Units.val_neg, Units.val_one, Matrix.neg_mulVec, Matrix.one_mulVec]))
    · rintro (rfl | rfl)
      · exact ⟨1, mem_signGroup_iff.mpr (Or.inl rfl), by simp⟩
      · exact ⟨-1, mem_signGroup_iff.mpr (Or.inr rfl), by
          rw [Units.val_neg, Units.val_one, Matrix.neg_mulVec, Matrix.one_mulVec]⟩
  rw [horb]; exact ⟨hne, Set.ncard_pair hne⟩

private lemma posDef_ex34_hessian_iff (c12 lam0 : ℝ) :
    (lagrangianHessian ex34F (ex34C c12) ![lam0]).PosDef ↔ lam0 < -(c12 ^ 2 / 4) := by
  have hH : lagrangianHessian ex34F (ex34C c12) ![lam0] = !![-lam0, c12 / 2; c12 / 2, 1] := by
    ext i j; rw [lagrangianHessian_apply, Fin.sum_univ_one, ex34F_zero, quadMatrix_X0_sq_sub_one]
    fin_cases i <;> fin_cases j <;> simp
  rw [hH]; refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
  · let v : Fin 2 → ℝ := ![1, -c12 / 2]
    have hvp := hpos.dotProduct_mulVec_pos
      (fun h0 : v = 0 ↦ by have h00 := congrFun h0 0; simp [v] at h00)
    have hcalc : star v ⬝ᵥ (!![-lam0, c12 / 2; c12 / 2, 1] *ᵥ v) = -lam0 - c12 ^ 2 / 4 := by
      simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial]; ring
    linarith
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp))
      fun v hv ↦ ?_
    have hquad : star v ⬝ᵥ (!![-lam0, c12 / 2; c12 / 2, 1] *ᵥ v) =
        (-lam0 - c12 ^ 2 / 4) * v 0 ^ 2 + (v 1 + c12 / 2 * v 0) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial]; ring
    rw [hquad]
    have hcoeff : 0 < -lam0 - c12 ^ 2 / 4 := by linarith
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> assumption)
      rw [hv0]; nlinarith [sq_pos_iff.mpr hv1]
    · have h1 : 0 < (-lam0 - c12 ^ 2 / 4) * v 0 ^ 2 := mul_pos hcoeff (sq_pos_iff.mpr hv0)
      linarith [sq_nonneg (v 1 + c12 / 2 * v 0)]

private lemma mem_spectrahedralShadow_ex34_pm_iff (c12 c1 s y : ℝ) (hs : s ^ 2 = 1) :
    (ex34C c12, ex34c c1) ∈ spectrahedralShadow ex34F ![s, y] ↔
      y = -(c12 / 2) * s ∧ 0 < -(s * c1) := by
  rw [mem_spectrahedralShadow_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨_, lam, hpos, hstat⟩
    have hlam : lam = ![lam 0] := by ext i; fin_cases i; rfl
    have hlt := (posDef_ex34_hessian_iff c12 (lam 0)).mp (hlam ▸ hpos)
    have h0 := congrFun hstat 0
    have h1 := congrFun hstat 1
    simp only [Pi.add_apply, Fin.sum_univ_one, Fin.isValue, ex34F_zero, quadLinear_X0_sq_sub_one,
      smul_zero, sub_zero, lagrangianHessian_def, quadMatrix_X0_sq_sub_one, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.sub_apply, ex34C_toMatrix, Matrix.smul_apply,
      smul_eq_mul, ex34c_zero, ex34c_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, Matrix.cons_val', Pi.zero_apply] at h0 h1
    have hy : y = -(c12 / 2) * s := by linarith
    refine ⟨hy, ?_⟩
    rw [hy] at h0
    have heq : s * c1 = -(-lam 0 - c12 ^ 2 / 4) * s ^ 2 := by linear_combination s * h0
    rw [hs, mul_one] at heq; linarith
  · rintro ⟨rfl, hsc⟩
    refine ⟨(mem_realVariety_ex34_iff _).mpr (sq_eq_one_iff.mp hs),
      ![s * c1 - c12 ^ 2 / 4], by rw [posDef_ex34_hessian_iff]; linarith, ?_⟩
    ext i
    simp_rw [lagrangianHessian_def, Fin.sum_univ_one, ex34F_zero, quadMatrix_X0_sq_sub_one,
      quadLinear_X0_sq_sub_one]
    fin_cases i
    · simp; linear_combination -c1 * hs
    · simp; ring

/-- Exact characterization of the spectrahedral shadow of `![1, y]` for `ex34F`. -/
theorem mem_spectrahedralShadow_ex34_pos_one_iff (c12 c1 y : ℝ) :
    (ex34C c12, ex34c c1) ∈ spectrahedralShadow ex34F ![1, y] ↔ y = -c12 / 2 ∧ c1 < 0 := by
  simpa [neg_div] using mem_spectrahedralShadow_ex34_pm_iff c12 c1 1 y (by norm_num)

/-- Exact characterization of the spectrahedral shadow of `![-1, y]` for `ex34F`. -/
theorem mem_spectrahedralShadow_ex34_neg_one_iff (c12 c1 y : ℝ) :
    (ex34C c12, ex34c c1) ∈ spectrahedralShadow ex34F ![-1, y] ↔ y = c12 / 2 ∧ 0 < c1 := by
  simpa using mem_spectrahedralShadow_ex34_pm_iff c12 c1 (-1) y (by norm_num)

/-- Membership `(ex34C c12, ex34c c1) ∈ sdpExactRegion ex34F` holds if and only if `c1 ≠ 0`. -/
theorem mem_sdpExactRegion_ex34_iff (c12 c1 : ℝ) :
    (ex34C c12, ex34c c1) ∈ sdpExactRegion ex34F ↔ c1 ≠ 0 := by
  rw [sdpExactRegion_eq_iUnion_spectrahedralShadow]
  simp only [Set.mem_iUnion, mem_realVariety_ex34_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx0 | hx0, hmem⟩
    · have hx : x = ![1, x 1] := by ext i; fin_cases i <;> simp [hx0]
      rw [hx, mem_spectrahedralShadow_ex34_pos_one_iff] at hmem; exact ne_of_lt hmem.2
    · have hx : x = ![-1, x 1] := by ext i; fin_cases i <;> simp [hx0]
      rw [hx, mem_spectrahedralShadow_ex34_neg_one_iff] at hmem; exact ne_of_gt hmem.2
  · intro hc1; rcases lt_or_gt_of_ne hc1 with hlt | hgt
    · exact ⟨![1, -c12 / 2], Or.inl rfl,
        (mem_spectrahedralShadow_ex34_pos_one_iff c12 c1 (-c12 / 2)).mpr ⟨rfl, hlt⟩⟩
    · exact ⟨![-1, c12 / 2], Or.inr rfl,
        (mem_spectrahedralShadow_ex34_neg_one_iff c12 c1 (c12 / 2)).mpr ⟨rfl, hgt⟩⟩

/-- Action of `-1 ∈ signGroup 2` on `(ex34C c12, ex34c c1)` negates `c1` while fixing `c12`. -/
theorem glInvTransposeCongr_neg_one_ex34 (c12 c1 : ℝ) :
    glInvTransposeCongr (-1 : Matrix.GeneralLinearGroup (Fin 2) ℝ) (ex34C c12) (ex34c c1) =
      (ex34C c12, ex34c (-c1)) := by
  have hval : ((-1 : Matrix.GeneralLinearGroup (Fin 2) ℝ)⁻¹).val =
      -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [inv_neg]
  refine Prod.ext (Matrix.SymmFrobenius.toMatrix_injective ?_) ?_
  · rw [glInvTransposeCongr_fst_toMatrix, hval]
    simp
  · rw [glInvTransposeCongr_snd, hval, Matrix.transpose_neg, Matrix.transpose_one,
      Matrix.neg_mulVec, Matrix.one_mulVec]
    ext i; fin_cases i <;> simp

/-- Symmetry of `(ex34C c12, ex34c c1) ∈ sdpExactRegion ex34F` under `c1 ↔ -c1`, induced by
`-1 ∈ signGroup 2`. -/
theorem mem_sdpExactRegion_ex34_neg_c1_iff (c12 c1 : ℝ) :
    (ex34C c12, ex34c (-c1)) ∈ sdpExactRegion ex34F ↔
      (ex34C c12, ex34c c1) ∈ sdpExactRegion ex34F := by
  have hF : (fun i ↦ actPolyLeft (-1 : Matrix.GeneralLinearGroup (Fin 2) ℝ) (ex34F i)) =
      ex34F := by
    ext i; rw [Fin.eq_zero i, ex34F_eq_exSymF, exSymF_zero, actPolyLeft_quadPoly]; simp
  calc ((ex34C c12, ex34c (-c1)) ∈ sdpExactRegion ex34F)
    _ ↔ glInvTransposeCongr (-1 : Matrix.GeneralLinearGroup (Fin 2) ℝ) (ex34C c12) (ex34c c1) ∈
          sdpExactRegion (fun i ↦ actPolyLeft (-1 : Matrix.GeneralLinearGroup (Fin 2) ℝ)
            (ex34F i)) := by rw [glInvTransposeCongr_neg_one_ex34, hF]
    _ ↔ (ex34C c12, ex34c c1) ∈ sdpExactRegion ex34F := mem_sdpExactRegion_actPolyLeft_iff _ _ _ _

/-- Reflection `diag(1, -1) ∈ GL_2(ℝ)` swapping the sign of the second coordinate. -/
noncomputable def ex34ReflectY : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℝ), 0; 0, -1]
    (by norm_num [Matrix.det_fin_two])

private lemma ex34ReflectY_inv_val :
    (ex34ReflectY⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ).val = !![(1 : ℝ), 0; 0, -1] := by
  have hsq : ex34ReflectY * ex34ReflectY = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [ex34ReflectY, Matrix.mul_apply, Fin.sum_univ_two]
  exact congrArg Units.val (inv_eq_of_mul_eq_one_left hsq)

/-- `ex34ReflectY` fixes `ex34F` pointwise. -/
theorem actPolyLeft_ex34ReflectY_ex34F (i : Fin 1) :
    actPolyLeft ex34ReflectY (ex34F i) = ex34F i := by
  rw [Fin.eq_zero i, ex34F_zero, map_sub, map_pow, actPolyLeft_X, map_one,
    ex34ReflectY_inv_val]
  simp [Fin.sum_univ_two]

/-- Action of `ex34ReflectY` on `(ex34C c12, ex34c c1)` negates `c12` while fixing `c1`. -/
theorem glInvTransposeCongr_ex34ReflectY_ex34 (c12 c1 : ℝ) :
    glInvTransposeCongr ex34ReflectY (ex34C c12) (ex34c c1) = (ex34C (-c12), ex34c c1) := by
  refine Prod.ext (Matrix.SymmFrobenius.toMatrix_injective ?_) ?_
  · rw [glInvTransposeCongr_fst_toMatrix, ex34ReflectY_inv_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, neg_div]
  · rw [glInvTransposeCongr_snd, ex34ReflectY_inv_val]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Symmetry of `(ex34C c12, ex34c c1) ∈ sdpExactRegion ex34F` under `c12 ↔ -c12`, induced by
`ex34ReflectY`. -/
theorem mem_sdpExactRegion_ex34_neg_c12_iff (c12 c1 : ℝ) :
    (ex34C (-c12), ex34c c1) ∈ sdpExactRegion ex34F ↔
      (ex34C c12, ex34c c1) ∈ sdpExactRegion ex34F := by
  have hF : (fun i ↦ actPolyLeft ex34ReflectY (ex34F i)) = ex34F :=
    funext actPolyLeft_ex34ReflectY_ex34F
  calc ((ex34C (-c12), ex34c c1) ∈ sdpExactRegion ex34F)
    _ ↔ glInvTransposeCongr ex34ReflectY (ex34C c12) (ex34c c1) ∈
          sdpExactRegion (fun i ↦ actPolyLeft ex34ReflectY (ex34F i)) := by
        rw [glInvTransposeCongr_ex34ReflectY_ex34, hF]
    _ ↔ (ex34C c12, ex34c c1) ∈ sdpExactRegion ex34F := mem_sdpExactRegion_actPolyLeft_iff _ _ _ _

end Example34

end Papers.arxiv_2211_05645
