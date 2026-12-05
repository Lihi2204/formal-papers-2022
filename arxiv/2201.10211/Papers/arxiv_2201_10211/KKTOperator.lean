module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Jacek Gondzio, and
   Dionysios S. Kalogerias, "An active-set method for sparse approximations. Part I: Separable
   $\ell_1$ terms", arXiv:2201.10211v2, https://arxiv.org/abs/2201.10211. Original paper copyright
   (c) 2022-2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and
   proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2201_10211.ProblemFormulation
public import PaperLib.Optimization.MonotoneOperator.PolyhedralMultifunction

import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality

/-!
# Saddle KKT Operator, Maximal Monotonicity, Polyhedral Subregularity, and Attainment

This module formalizes under standard Lean axioms the primal-dual saddle KKT monotone operator
$T_\ell$, its Fenchel–Moreau conjugate-subgradient reciprocity with the extended box indicator,
maximal monotonicity, polyhedral multifunctionality and Robinson local metric subregularity error
bounds, and the quadratic-program polyhedral KKT attainment lemma for primal-feasible bounded
problems.

## Main declarations

- **Saddle KKT operator & maximal monotonicity**: `kktOperator`, `kktOperator_def`,
  `mem_kktOperator_iff`, `mem_subdifferential_fenchelConjugate_extendedBox_iff`,
  `mem_kktOperator_iff_charIndicator`, `mem_zeroSet_kktOperator_iff`,
  `isMaximalMonotone_kktOperator`.
- **Polyhedrality & Robinson error bounds**: `isConvexPolyhedron_extendedBox`,
  `isPolyhedralMultifunction_subdifferential_l1RegEReal`, `isPolyhedralMultifunction_kktOperator`,
  `exists_error_bound_kktOperator`, `exists_infDist_error_bound_kktOperator`.
- **Polyhedral KKT attainment**: `exists_kkt_of_primalFeasible_of_bddBelow`.

## Source correspondence

Anchored to `SSN_PMM_report.tex` (`arXiv:2201.10211v2`):
- Section 2.2 (`(2.10)`–`(2.12)` and Lemma 2.1): `kktOperator`,
  `mem_subdifferential_fenchelConjugate_extendedBox_iff`, `isMaximalMonotone_kktOperator`,
  `isPolyhedralMultifunction_kktOperator`, `exists_error_bound_kktOperator`,
  `exists_infDist_error_bound_kktOperator`.

Consistent with `(2.11)` and Proposition 1, `kktOperator` places the primal residual in the first
slot and `A x - b` in the second slot; see `Papers/arxiv_2201_10211/ProblemDuality.lean` for the
counterexample showing the literally swapped labels in `(2.10)` fail monotonicity.
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2201_10211
/-! ### Saddle KKT Operator, Maximal Monotonicity, Polyhedrality, and Strong Duality -/

section KKTOperatorAndStrongDuality

variable {n m : ℕ}

/-- Primal-dual saddle KKT operator $T_\ell : \mathbb{R}^{2n+m} \rightrightarrows \mathbb{R}^{2n+m}$
mapping `(x, y, z)` to triples `(u', v', w')` with `u' ∈ Q x + c - Aᵀ y + z + ∂g(x)`,
`v' = A x - b`, and `w' + x ∈ ∂ δ_K^*(z)`. -/
def kktOperator (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (p : PrimalDualTriple n m) : Set (PrimalDualTriple n m) :=
  {q | tripleX q - (Q.toEuclideanLin (tripleX p) + c - Aᵀ.toEuclideanLin (tripleY p) + tripleZ p) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) (tripleX p) ∧
      tripleY q = A.toEuclideanLin (tripleX p) - b ∧
      tripleZ q + tripleX p ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
            (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)))
          (tripleZ p)}

theorem kktOperator_def (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (p : PrimalDualTriple n m) :
    kktOperator c Q D l u A b p =
      {q | tripleX q -
            (Q.toEuclideanLin (tripleX p) + c - Aᵀ.toEuclideanLin (tripleY p) + tripleZ p) ∈
            TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
              (l1RegEReal D) (tripleX p) ∧
          tripleY q = A.toEuclideanLin (tripleX p) - b ∧
          tripleZ q + tripleX p ∈
            TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
              (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
                (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)))
              (tripleZ p)} := rfl

@[simp, grind =] theorem mem_kktOperator_iff {c : EuclideanSpace ℝ (Fin n)}
    {Q D : Matrix (Fin n) (Fin n) ℝ} {l u : Fin n → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {p q : PrimalDualTriple n m} :
    q ∈ kktOperator c Q D l u A b p ↔
      tripleX q -
          (Q.toEuclideanLin (tripleX p) + c - Aᵀ.toEuclideanLin (tripleY p) + tripleZ p) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) (tripleX p) ∧
      tripleY q = A.toEuclideanLin (tripleX p) - b ∧
      tripleZ q + tripleX p ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
            (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)))
          (tripleZ p) := Iff.rfl

/-- Fenchel–Moreau conjugate-subgradient reciprocity for the extended box indicator:
$w' + x \in \partial \delta_{\mathcal{K}}^*(z) \iff z \in \partial \delta_{\mathcal{K}}(x + w')$. -/
theorem mem_subdifferential_fenchelConjugate_extendedBox_iff (l u : Fin n → EReal)
    (x z w' : EuclideanSpace ℝ (Fin n)) :
    w' + x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
          (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u))) z ↔
      z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) (x + w') := by
  have hbiconj := congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr
      (BoxProjection.convex_extendedBox l u))
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr
      (BoxProjection.isClosed_extendedBox l u))
    (VariationalAnalysis.charIndicator_ne_bot _)) (x + w')
  rw [add_comm w' x]
  simpa only [flip_innerₗ] using TauCeti.mem_subdifferential_fenchelConjugate_iff
    (innerₗ (EuclideanSpace ℝ (Fin n))) (by simpa only [flip_innerₗ] using hbiconj)

/-- Equivalent primal-indicator formulation of `kktOperator` via `z ∈ ∂ δ_K(x + w')`. -/
theorem mem_kktOperator_iff_charIndicator {c : EuclideanSpace ℝ (Fin n)}
    {Q D : Matrix (Fin n) (Fin n) ℝ} {l u : Fin n → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {p q : PrimalDualTriple n m} :
    q ∈ kktOperator c Q D l u A b p ↔
      tripleX q -
          (Q.toEuclideanLin (tripleX p) + c - Aᵀ.toEuclideanLin (tripleY p) + tripleZ p) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) (tripleX p) ∧
      tripleY q = A.toEuclideanLin (tripleX p) - b ∧
      tripleZ p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u))
        (tripleX p + tripleZ q) := by
  rw [mem_kktOperator_iff, mem_subdifferential_fenchelConjugate_extendedBox_iff]

/-- Zero-set membership characterization for `kktOperator`. -/
theorem mem_zeroSet_kktOperator_iff {c : EuclideanSpace ℝ (Fin n)}
    {Q D : Matrix (Fin n) (Fin n) ℝ} {l u : Fin n → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {p : PrimalDualTriple n m} :
    p ∈ MonotoneOperator.zeroSet (kktOperator c Q D l u A b) ↔
      -(Q.toEuclideanLin (tripleX p) + c - Aᵀ.toEuclideanLin (tripleY p) + tripleZ p) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) (tripleX p) ∧
      A.toEuclideanLin (tripleX p) = b ∧
      tripleZ p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) (tripleX p) := by
  rw [MonotoneOperator.mem_zeroSet_iff, mem_kktOperator_iff_charIndicator]
  simp only [tripleX_zero, zero_sub, tripleY_zero, tripleZ_zero, add_zero]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun h ↦ by rw [← zero_add b, h]; abel, fun h ↦ by rw [h, sub_self]⟩

private def prodSetOp2 {E₁ E₂ : Type*} (A₁ : E₁ → Set E₁) (A₂ : E₂ → Set E₂)
    (x : WithLp 2 (E₁ × E₂)) : Set (WithLp 2 (E₁ × E₂)) :=
  {u | u.ofLp.1 ∈ A₁ x.ofLp.1 ∧ u.ofLp.2 ∈ A₂ x.ofLp.2}

private lemma isMaximalMonotone_prodSetOp2 {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {A₁ : E₁ → Set E₁} {A₂ : E₂ → Set E₂}
    (h₁ : MonotoneOperator.IsMaximalMonotone A₁) (h₂ : MonotoneOperator.IsMaximalMonotone A₂) :
    MonotoneOperator.IsMaximalMonotone (prodSetOp2 A₁ A₂) := by
  rw [MonotoneOperator.isMaximalMonotone_iff_surjective_id_add]
  refine ⟨fun x y u v hu hv ↦ ?_, fun y ↦ ?_⟩
  · simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    exact add_nonneg (h₁.isSetMonotone hu.1 hv.1) (h₂.isSetMonotone hu.2 hv.2)
  · obtain ⟨x₁, hx₁⟩ := h₁.surjective_id_add y.ofLp.1
    obtain ⟨x₂, hx₂⟩ := h₂.surjective_id_add y.ofLp.2
    exact ⟨WithLp.toLp 2 (x₁, x₂), hx₁, hx₂⟩

/-- Maximal monotonicity of `kktOperator c Q D l u A b` for positive semidefinite `Q` and nonempty
extended box `IsExtendedBox l u`. -/
theorem isMaximalMonotone_kktOperator (c : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (D : Matrix (Fin n) (Fin n) ℝ)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    MonotoneOperator.IsMaximalMonotone (kktOperator c Q D l u A b) := by
  let Qclm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Q.toEuclideanLin.toContinuousLinearMap
  have hQ_mono : ∀ x, 0 ≤ ⟪x, Qclm x⟫_ℝ := inner_posSemidef_nonneg hQ
  have hM₁ : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.shiftValOp
        (MonotoneOperator.opAdd
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D))
          (MonotoneOperator.ofFun Qclm)) c) :=
    ((MonotoneOperator.isMaximalMonotone_subdifferential (isProperPotential_l1RegEReal D)
      (convex_epigraph_l1RegEReal D) (lowerSemicontinuous_l1RegEReal D)).add_continuousLinearMap
      hQ_mono).shiftValOp c
  have hM₂ : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.shiftValOp
        (MonotoneOperator.ofFun (0 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))) (-b)) :=
    MonotoneOperator.isMaximalMonotone_zero.shiftValOp (-b)
  obtain ⟨k₀, hk₀⟩ := BoxProjection.nonempty_extendedBox_iff.mpr hBox
  have hK_prop : VariationalAnalysis.IsProperPotential
      (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) :=
    ⟨VariationalAnalysis.charIndicator_ne_bot _, k₀, by simp [hk₀]⟩
  obtain ⟨hKs_prop, hKs_conv, hKs_lsc⟩ := VariationalAnalysis.fenchelConjugate_innerₗ_regularity
    hK_prop (VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr
      (BoxProjection.convex_extendedBox l u))
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr
      (BoxProjection.isClosed_extendedBox l u))
  have hM₃ := MonotoneOperator.isMaximalMonotone_subdifferential hKs_prop hKs_conv hKs_lsc
  have hD_op := isMaximalMonotone_prodSetOp2 hM₁ (isMaximalMonotone_prodSetOp2 hM₂ hM₃)
  let Aclm := A.toEuclideanLin.toContinuousLinearMap
  let ATclm := Aᵀ.toEuclideanLin.toContinuousLinearMap
  let eOut := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
    (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)))
  let eIn := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
    (EuclideanSpace ℝ (Fin n))
  let S : PrimalDualTriple n m →L[ℝ] PrimalDualTriple n m :=
    eOut.symm.toContinuousLinearMap.comp <|
      ((-ATclm.comp (tripleYCLM n m) + tripleZCLM n m)).prod <|
        eIn.symm.toContinuousLinearMap.comp <|
          (Aclm.comp (tripleXCLM n m)).prod (-tripleXCLM n m)
  have hS_apply (p : PrimalDualTriple n m) :
      S p = mkTriple (-Aᵀ.toEuclideanLin (tripleY p) + tripleZ p)
        (A.toEuclideanLin (tripleX p)) (-tripleX p) := rfl
  have hS_skew (p : PrimalDualTriple n m) : 0 ≤ ⟪p, S p⟫_ℝ := by
    rw [← mkTriple_eta p, hS_apply, inner_mkTriple]
    simp only [tripleX_mkTriple, tripleY_mkTriple, tripleZ_mkTriple, inner_add_right,
      inner_neg_right, ← inner_toEuclideanLin_transpose,
      real_inner_comm (tripleY p) (A.toEuclideanLin (tripleX p)),
      real_inner_comm (tripleZ p) (tripleX p)]
    linarith
  let M₁ := MonotoneOperator.shiftValOp
    (MonotoneOperator.opAdd
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D))
      (MonotoneOperator.ofFun Qclm)) c
  let M₂ := MonotoneOperator.shiftValOp
    (MonotoneOperator.ofFun (0 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))) (-b)
  let M₃ := TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
    (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)))
  have heq : kktOperator c Q D l u A b =
      MonotoneOperator.opAdd (prodSetOp2 M₁ (prodSetOp2 M₂ M₃)) (MonotoneOperator.ofFun S) := by
    funext p; ext q
    simp only [mem_kktOperator_iff, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨q - S p, ⟨?_, ?_, ?_⟩, S p, rfl, sub_add_cancel q (S p)⟩
      · change tripleX (q - S p) ∈ M₁ (tripleX p)
        rw [MonotoneOperator.mem_shiftValOp_iff_sub, MonotoneOperator.mem_opAdd_iff]
        refine ⟨tripleX q -
            (Q.toEuclideanLin (tripleX p) + c - Aᵀ.toEuclideanLin (tripleY p) + tripleZ p),
          h1, Q.toEuclideanLin (tripleX p), rfl, ?_⟩
        simp only [tripleX_sub, hS_apply, tripleX_mkTriple]; abel
      · change tripleY (q - S p) ∈ M₂ (tripleY p)
        rw [MonotoneOperator.mem_shiftValOp_iff_sub, MonotoneOperator.mem_ofFun_iff, Pi.zero_apply]
        simp only [tripleY_sub, hS_apply, tripleY_mkTriple, h2]; abel
      · change tripleZ (q - S p) ∈ M₃ (tripleZ p)
        simpa only [tripleZ_sub, hS_apply, tripleZ_mkTriple, sub_neg_eq_add] using h3
    · rintro ⟨r, ⟨hr1, hr2, hr3⟩, _, rfl, rfl⟩
      change tripleX r ∈ M₁ (tripleX p) at hr1
      change tripleY r ∈ M₂ (tripleY p) at hr2
      change tripleZ r ∈ M₃ (tripleZ p) at hr3
      rw [MonotoneOperator.mem_shiftValOp_iff_sub, MonotoneOperator.mem_opAdd_iff] at hr1
      obtain ⟨s, hs, _, hQ_eq, hr1_eq⟩ := hr1
      rw [MonotoneOperator.mem_ofFun_iff] at hQ_eq
      rw [MonotoneOperator.mem_shiftValOp_iff_sub, MonotoneOperator.mem_ofFun_iff,
        Pi.zero_apply] at hr2
      refine ⟨?_, ?_, ?_⟩
      · convert hs using 1
        simp only [tripleX_add, hS_apply, tripleX_mkTriple]
        have hQ_eq' : _ = Q.toEuclideanLin (tripleX p) := hQ_eq
        rw [hQ_eq'] at hr1_eq
        have : s = tripleX r - c - Q.toEuclideanLin (tripleX p) := by
          rw [← hr1_eq]; abel
        rw [this]; abel
      · simp only [tripleY_add, hS_apply, tripleY_mkTriple]
        have : tripleY r = -b := by rw [← zero_add (-b), ← hr2]; abel
        rw [this]; abel
      · convert hr3 using 1
        simp only [tripleZ_add, hS_apply, tripleZ_mkTriple]; abel
  rw [heq]
  exact hD_op.add_continuousLinearMap hS_skew

private lemma isConvexPolyhedron_extendedCoord (i : Fin n) (a b : EReal) :
    TauCeti.IsConvexPolyhedron
      {x : EuclideanSpace ℝ (Fin n) | x i ∈ BoxProjection.extendedScalarInterval a b} := by
  let coord : EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ :=
    (EuclideanSpace.proj i).toContinuousAffineMap
  have hlow : TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin n) | a ≤ (x i : EReal)} := by
    cases a with
    | bot =>
      convert TauCeti.isConvexPolyhedron_univ using 1; ext x; simp
    | top =>
      convert TauCeti.isConvexPolyhedron_empty using 1; ext x; simp [EReal.coe_ne_top]
    | coe r =>
      convert TauCeti.isConvexPolyhedron_setOf_le
        (ContinuousAffineMap.const ℝ _ r - coord) using 1
      ext x; simp [coord, EReal.coe_le_coe_iff]
  have hhigh : TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin n) | (x i : EReal) ≤ b} := by
    cases b with
    | bot =>
      convert TauCeti.isConvexPolyhedron_empty using 1; ext x; simp [EReal.coe_ne_bot]
    | top =>
      convert TauCeti.isConvexPolyhedron_univ using 1; ext x; simp
    | coe s =>
      convert TauCeti.isConvexPolyhedron_setOf_le
        (coord - ContinuousAffineMap.const ℝ _ s) using 1
      ext x; simp [coord, EReal.coe_le_coe_iff]
  convert hlow.inter hhigh using 1
  ext x
  simp [BoxProjection.mem_extendedScalarInterval_iff]

/-- Every extended-real coordinate hyperrectangle `BoxProjection.extendedBox l u` in
`EuclideanSpace ℝ (Fin n)` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_extendedBox (l u : Fin n → EReal) :
    TauCeti.IsConvexPolyhedron (BoxProjection.extendedBox l u) := by
  have hfin : ∀ s : Finset (Fin n), TauCeti.IsConvexPolyhedron
      {x : EuclideanSpace ℝ (Fin n) | ∀ i ∈ s,
        x i ∈ BoxProjection.extendedScalarInterval (l i) (u i)} := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      convert TauCeti.isConvexPolyhedron_univ using 1; ext x; simp
    | @insert i s _ ih =>
      convert (isConvexPolyhedron_extendedCoord i (l i) (u i)).inter ih using 1
      ext x; simp
  convert hfin Finset.univ using 1
  ext x; simp

private lemma charIndicator_eq_indicatorEReal {E : Type*} (S : Set E) :
    VariationalAnalysis.charIndicator S = MonotoneOperator.indicatorEReal S := by
  funext x; by_cases hx : x ∈ S <;> simp [hx]

/-- For positive semidefinite diagonal `D`, the convex subdifferential of `l1RegEReal D` is a
polyhedral multifunction. -/
theorem isPolyhedralMultifunction_subdifferential_l1RegEReal {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) :
    MonotoneOperator.IsPolyhedralMultifunction
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D)) := by
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    {u | ∀ i : Fin n, -D i i ≤ u i ∧ u i ≤ D i i}
  have hB_poly : TauCeti.IsConvexPolyhedron B :=
    TauCeti.isConvexPolyhedron_box (fun i ↦ -D i i) (fun i ↦ D i i)
  have hconj : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) =
      MonotoneOperator.indicatorEReal B := by
    funext w
    rw [fenchelConjugate_l1RegEReal hD_psd hD_diag w, ← charIndicator_eq_indicatorEReal]
    congr 1; ext u; simp [B, abs_le]
  have hdual_poly : MonotoneOperator.IsPolyhedralMultifunction
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D))) := by
    rw [hconj]
    exact MonotoneOperator.isPolyhedralMultifunction_subdifferential_indicatorEReal hB_poly
  have hbiconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (convex_epigraph_l1RegEReal D) (lowerSemicontinuous_l1RegEReal D)
    (isProperPotential_l1RegEReal D).ne_bot
  have hinv : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) =
      MonotoneOperator.opInv
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D))) := by
    funext x; ext w
    rw [MonotoneOperator.mem_opInv_iff]
    have hx := congrFun hbiconj x
    exact (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ (EuclideanSpace ℝ (Fin n)))
      (by simpa only [flip_innerₗ] using hx)).symm.trans (by simp [flip_innerₗ])
  rw [hinv]
  exact hdual_poly.opInv

/-- For positive semidefinite diagonal `D`, the primal-dual saddle KKT operator `kktOperator` is a
polyhedral multifunction. -/
theorem isPolyhedralMultifunction_kktOperator (c : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    MonotoneOperator.IsPolyhedralMultifunction (kktOperator c Q D l u A b) := by
  classical
  obtain ⟨sg, hsg, hgr_g⟩ := isPolyhedralMultifunction_subdifferential_l1RegEReal hD_psd hD_diag
  have hK_poly : MonotoneOperator.IsPolyhedralMultifunction
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u))) := by
    rw [charIndicator_eq_indicatorEReal]
    exact MonotoneOperator.isPolyhedralMultifunction_subdifferential_indicatorEReal
      (isConvexPolyhedron_extendedBox l u)
  obtain ⟨sk, hsk, hgr_k⟩ := hK_poly
  let Z := PrimalDualTriple n m
  let c₁ := ContinuousLinearMap.fst ℝ Z Z
  let c₂ := ContinuousLinearMap.snd ℝ Z Z
  let x₁ := (tripleXCLM n m).comp c₁
  let y₁ := (tripleYCLM n m).comp c₁
  let z₁ := (tripleZCLM n m).comp c₁
  let x₂ := (tripleXCLM n m).comp c₂
  let y₂ := (tripleYCLM n m).comp c₂
  let z₂ := (tripleZCLM n m).comp c₂
  let Qclm := Q.toEuclideanLin.toContinuousLinearMap
  let Aclm := A.toEuclideanLin.toContinuousLinearMap
  let ATclm := Aᵀ.toEuclideanLin.toContinuousLinearMap
  let resG : Z × Z →ᴬ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (x₂ - Qclm.comp x₁ + ATclm.comp y₁ - z₁).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (Z × Z) c
  let mapG : Z × Z →ᴬ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    ContinuousAffineMap.prod x₁.toContinuousAffineMap resG
  let eqY : Z × Z →ᴬ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (y₂ - Aclm.comp x₁).toContinuousAffineMap + ContinuousAffineMap.const ℝ (Z × Z) b
  let mapK : Z × Z →ᴬ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    ((x₁ + z₂).prod z₁).toContinuousAffineMap
  have hzero_poly : TauCeti.IsConvexPolyhedron ({0} : Set (EuclideanSpace ℝ (Fin m))) := by
    simpa [Set.inter_def] using TauCeti.isConvexPolyhedron_inter_affine
      TauCeti.isConvexPolyhedron_univ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) 0
  let P₀ : Set (Z × Z) := eqY ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin m)))
  have hP₀ : TauCeti.IsConvexPolyhedron P₀ := hzero_poly.preimage eqY
  refine ⟨(sg ×ˢ sk).image (fun GK ↦ P₀ ∩ mapG ⁻¹' GK.1 ∩ mapK ⁻¹' GK.2), fun R hR ↦ ?_, ?_⟩
  · obtain ⟨⟨G, K⟩, hGK, rfl⟩ := Finset.mem_image.mp hR
    rw [Finset.mem_product] at hGK
    exact (hP₀.inter ((hsg G hGK.1).preimage mapG)).inter ((hsk K hGK.2).preimage mapK)
  · ext ⟨p, q⟩
    have hmG : mapG (p, q) ∈ MonotoneOperator.graph
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D)) ↔
        ∃ G ∈ sg, mapG (p, q) ∈ G := by rw [hgr_g]; simp
    have hmK : mapK (p, q) ∈ MonotoneOperator.graph
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u))) ↔
        ∃ K ∈ sk, mapK (p, q) ∈ K := by rw [hgr_k]; simp
    have hmapG_eq : mapG (p, q) =
        (tripleX p, tripleX q -
          (Q.toEuclideanLin (tripleX p) + c - Aᵀ.toEuclideanLin (tripleY p) + tripleZ p)) := by
      ext
      · rfl
      · simp [mapG, resG, x₁, y₁, z₁, x₂, c₁, c₂, Qclm, ATclm]; abel
    have heqY_iff : (p, q) ∈ P₀ ↔ tripleY q = A.toEuclideanLin (tripleX p) - b := by
      change tripleY q - A.toEuclideanLin (tripleX p) + b = 0 ↔ _
      exact ⟨fun h ↦ by rw [← zero_add (A.toEuclideanLin (tripleX p) - b), ← h]; abel,
        fun h ↦ by rw [h]; abel⟩
    have hmapK_eq : mapK (p, q) = (tripleX p + tripleZ q, tripleZ p) := rfl
    rw [MonotoneOperator.mem_graph_iff, mem_kktOperator_iff_charIndicator]
    simp only [Finset.mem_image, Finset.mem_product, Set.mem_iUnion, exists_prop, Prod.exists]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨G, hG, hGm⟩ := hmG.mp (by rw [MonotoneOperator.mem_graph_iff, hmapG_eq]; exact h1)
      obtain ⟨K, hK, hKm⟩ := hmK.mp (by rw [MonotoneOperator.mem_graph_iff, hmapK_eq]; exact h3)
      exact ⟨_, ⟨G, K, ⟨hG, hK⟩, rfl⟩, ⟨⟨heqY_iff.mpr h2, hGm⟩, hKm⟩⟩
    · rintro ⟨_, ⟨G, K, ⟨hG, hK⟩, rfl⟩, ⟨⟨h2, hGm⟩, hKm⟩⟩
      have h1 := hmG.mpr ⟨G, hG, hGm⟩
      have h3 := hmK.mpr ⟨K, hK, hKm⟩
      rw [MonotoneOperator.mem_graph_iff, hmapG_eq] at h1
      rw [MonotoneOperator.mem_graph_iff, hmapK_eq] at h3
      exact ⟨h1, heqY_iff.mp h2, h3⟩

/-- **Polyhedral local metric subregularity of `kktOperator`** (elementwise form): for every
`r > 0`, there exists `κ > 0` such that `dist(p, T_ℓ⁻¹(0)) ≤ κ ‖q‖` whenever
`dist(p, T_ℓ⁻¹(0)) ≤ r` and `q ∈ T_ℓ(p)`. -/
theorem exists_error_bound_kktOperator (c : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {r : ℝ} (hr : 0 < r) :
    ∃ κ > 0, ∀ p : PrimalDualTriple n m,
      Metric.infDist p (MonotoneOperator.zeroSet (kktOperator c Q D l u A b)) ≤ r →
      ∀ q ∈ kktOperator c Q D l u A b p,
        Metric.infDist p (MonotoneOperator.zeroSet (kktOperator c Q D l u A b)) ≤ κ * ‖q‖ :=
  MonotoneOperator.exists_metricSubregularity_of_isPolyhedralMultifunction
    (isPolyhedralMultifunction_kktOperator c Q hD_psd hD_diag l u A b) hr.le

/-- **Polyhedral local metric subregularity of `kktOperator`** (infimal-distance form): for every
`r > 0`, there exists `κ > 0` such that `dist(p, T_ℓ⁻¹(0)) ≤ κ dist(0, T_ℓ(p))` whenever
`dist(p, T_ℓ⁻¹(0)) ≤ r` and `T_ℓ(p)` is nonempty. -/
theorem exists_infDist_error_bound_kktOperator (c : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {r : ℝ} (hr : 0 < r) :
    ∃ κ > 0, ∀ p : PrimalDualTriple n m,
      Metric.infDist p (MonotoneOperator.zeroSet (kktOperator c Q D l u A b)) ≤ r →
      (kktOperator c Q D l u A b p).Nonempty →
      Metric.infDist p (MonotoneOperator.zeroSet (kktOperator c Q D l u A b)) ≤
        κ * Metric.infDist 0 (kktOperator c Q D l u A b p) :=
  MonotoneOperator.exists_infDist_metricSubregularity_of_isPolyhedralMultifunction
    (isPolyhedralMultifunction_kktOperator c Q hD_psd hD_diag l u A b) hr.le

/-- Polyhedral KKT attainment for primal-feasible instances whose objective is bounded below on
the feasible region. -/
theorem exists_kkt_of_primalFeasible_of_bddBelow (c : EuclideanSpace ℝ (Fin n))
    {Q D : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    {l u : Fin n → EReal} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hPrimal : IsPrimalFeasible l u A b)
    (hBdd : ∃ M : ℝ, ∀ x ∈ BoxProjection.extendedBox l u, A.toEuclideanLin x = b →
      M ≤ quadSmoothObj c Q x + l1Reg D x) :
    ∃ x y z, mkTriple x y z ∈ MonotoneOperator.zeroSet (kktOperator c Q D l u A b) := by
  let E := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  let p₁ : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap
  let X : Set E := p₁.toContinuousAffineMap ⁻¹' (BoxProjection.extendedBox l u)
  have hX : TauCeti.IsConvexPolyhedron X :=
    (isConvexPolyhedron_extendedBox l u).preimage p₁.toContinuousAffineMap
  let ι := (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n)
  let bN := EuclideanSpace.basisFun (Fin n) ℝ
  let bM := EuclideanSpace.basisFun (Fin m) ℝ
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  let c_ineq : ι → E := fun k ↦ match k with
    | Sum.inl (Sum.inl j) => WithLp.toLp 2 (Aᵀ.toEuclideanLin (bM j), 0)
    | Sum.inl (Sum.inr j) => WithLp.toLp 2 (-Aᵀ.toEuclideanLin (bM j), 0)
    | Sum.inr (Sum.inl i) => WithLp.toLp 2 (D i i • bN i, -bN i)
    | Sum.inr (Sum.inr i) => WithLp.toLp 2 (-D i i • bN i, -bN i)
  let d_ineq : ι → ℝ := fun k ↦ match k with
    | Sum.inl (Sum.inl j) => b j
    | Sum.inl (Sum.inr j) => -b j
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr _) => 0
  let S : Set E := X ∩ {v : E | ∀ k : ι, ⟪c_ineq k, v⟫_ℝ ≤ d_ineq k}
  have hS_poly : TauCeti.IsConvexPolyhedron S :=
    hX.inter (TauCeti.isConvexPolyhedron_halfspaceInter c_ineq d_ineq)
  have hinner_Aj (j : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
      ⟪Aᵀ.toEuclideanLin (bM j), x⟫_ℝ = (A.toEuclideanLin x) j := by
    rw [real_inner_comm, ← inner_toEuclideanLin_transpose, real_inner_comm,
      EuclideanSpace.basisFun_inner]
  have hmem_S_iff (v : E) : v ∈ S ↔ v.ofLp.1 ∈ BoxProjection.extendedBox l u ∧
      A.toEuclideanLin v.ofLp.1 = b ∧ ∀ i : Fin n, D i i * |v.ofLp.1 i| ≤ v.ofLp.2 i := by
    simp only [S, X, Set.mem_inter_iff, Set.mem_preimage,
      ContinuousLinearMap.coe_toContinuousAffineMap, p₁, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    simp only [ι, Sum.forall, c_ineq, d_ineq]
    have hinner_d (w s : EuclideanSpace ℝ (Fin n)) :
        ⟪WithLp.toLp 2 (w, s), v⟫_ℝ = ⟪w, v.ofLp.1⟫_ℝ + ⟪s, v.ofLp.2⟫_ℝ :=
      WithLp.prod_inner_apply _ _
    simp only [hinner_d, inner_zero_left, add_zero, inner_neg_left, real_inner_smul_left,
      hinner_Aj]
    have hbn : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)), ⟪bN i, x⟫_ℝ = x i :=
      fun i x ↦ EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Fin n) x i
    simp_rw [hbn]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      refine ⟨?_, fun i ↦ ?_⟩
      · ext j; exact le_antisymm (h1 j) (by linarith [h2 j])
      · rcases le_or_gt 0 (v.ofLp.1 i) with hnn | hneg
        · rw [abs_of_nonneg hnn]; linarith [h3 i]
        · rw [abs_of_neg hneg]; linarith [h4 i]
    · rintro ⟨heq, habs⟩
      refine ⟨⟨fun j ↦ (congrArg (fun u ↦ u j) heq).le, fun j ↦ ?_⟩, ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
      · have hj := congrArg (fun u ↦ u j) heq
        linarith
      · have hmul : D i i * v.ofLp.1 i ≤ D i i * |v.ofLp.1 i| :=
          mul_le_mul_of_nonneg_left (le_abs_self (v.ofLp.1 i)) (hD_psd.diag_nonneg (i := i))
        have hi := habs i
        linarith
      · have hmul : -(D i i * v.ofLp.1 i) ≤ D i i * |v.ofLp.1 i| := by
          have := mul_le_mul_of_nonneg_left (neg_le_abs (v.ofLp.1 i)) (hD_psd.diag_nonneg (i := i))
          linarith
        have hi := habs i
        linarith
  obtain ⟨x₀, hx₀_box, hx₀_eq⟩ := hPrimal
  have hS_ne : S.Nonempty := ⟨WithLp.toLp 2 (x₀, WithLp.toLp 2 fun i ↦ D i i * |x₀ i|),
    (hmem_S_iff _).mpr ⟨hx₀_box, hx₀_eq, fun _ ↦ le_rfl⟩⟩
  let F : E → ℝ := fun v ↦ quadSmoothObj c Q v.ofLp.1 + ⟪ones, v.ofLp.2⟫_ℝ
  have hones_inner (t : EuclideanSpace ℝ (Fin n)) : ⟪ones, t⟫_ℝ = ∑ i : Fin n, t i := by
    simp [ones, PiLp.inner_apply]
  obtain ⟨M₀, hM₀⟩ := hBdd
  have hF_bdd : BddBelow (F '' S) := by
    refine ⟨M₀, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hv_box, hv_eq, hv_abs⟩ := (hmem_S_iff v).mp hv
    have hsum_le : l1Reg D v.ofLp.1 ≤ ⟪ones, v.ofLp.2⟫_ℝ := by
      rw [l1Reg_eq_sum_diag hD_psd hD_diag, hones_inner]
      exact Finset.sum_le_sum fun i _ ↦ hv_abs i
    have hM := hM₀ v.ofLp.1 hv_box hv_eq
    change M₀ ≤ quadSmoothObj c Q v.ofLp.1 + ⟪ones, v.ofLp.2⟫_ℝ
    linarith
  let B_E : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ (1 / 2 : ℝ) * ⟪u.ofLp.1, Q.toEuclideanLin v.ofLp.1⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by
            rw [WithLp.ofLp_add, Prod.fst_add, map_add, inner_add_right, mul_add]
          map_smul' := fun r v ↦ by
            rw [WithLp.ofLp_smul, Prod.smul_fst, map_smul, real_inner_smul_right, RingHom.id_apply,
              smul_eq_mul]
            exact mul_left_comm (1 / 2 : ℝ) r _ }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [WithLp.ofLp_add, Prod.fst_add, inner_add_left, mul_add]
      map_smul' := fun r u ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul]
        rw [WithLp.ofLp_smul, Prod.smul_fst, real_inner_smul_left]
        exact mul_left_comm (1 / 2 : ℝ) r _ }
  let ℓ_E : E →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ⟪c, v.ofLp.1⟫_ℝ + ⟪ones, v.ofLp.2⟫_ℝ
      map_add' := fun v₁ v₂ ↦ by
        rw [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, inner_add_right, inner_add_right]; ring
      map_smul' := fun r v ↦ by
        change ⟪c, (r • v).ofLp.1⟫_ℝ + ⟪ones, (r • v).ofLp.2⟫_ℝ =
          (RingHom.id ℝ) r • (⟪c, v.ofLp.1⟫_ℝ + ⟪ones, v.ofLp.2⟫_ℝ)
        have h1 : (r • v).ofLp.1 = r • v.ofLp.1 := rfl
        have h2 : (r • v).ofLp.2 = r • v.ofLp.2 := rfl
        rw [h1, h2, real_inner_smul_right, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]
        ring }
  have hF_quad : (fun v : E ↦ B_E v v + ℓ_E v + 0) = F := by
    ext v; simp only [B_E, ℓ_E, F, quadSmoothObj_def, LinearMap.coe_mk, AddHom.coe_mk, add_zero]
    ring
  rw [← hF_quad] at hF_bdd
  obtain ⟨vStar, hvStar_S, hvStar_min⟩ :=
    Optimization.exists_isMinOn_quad_of_isConvexPolyhedron hS_poly hS_ne B_E ℓ_E 0 hF_bdd
  rw [hF_quad] at hvStar_min
  set xStar := vStar.ofLp.1
  set tStar := vStar.ofLp.2
  obtain ⟨hxStar_box, hxStar_eq, hxStar_abs⟩ := (hmem_S_iff vStar).mp hvStar_S
  have hF_grad : HasGradientAt F (WithLp.toLp 2 (c + Q.toEuclideanLin xStar, ones)) vStar := by
    rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    let Qclm := Q.toEuclideanLin.toContinuousLinearMap
    let C : ℝ := (1 / 2 : ℝ) * ‖Qclm‖ + 1
    have hC : 0 < C := by positivity
    filter_upwards [Metric.ball_mem_nhds vStar (div_pos hε hC)] with w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hrem : F w - F vStar -
        ⟪WithLp.toLp 2 (c + Q.toEuclideanLin xStar, ones), w - vStar⟫_ℝ =
        (1 / 2 : ℝ) * ⟪w.ofLp.1 - xStar, Q.toEuclideanLin (w.ofLp.1 - xStar)⟫_ℝ := by
      rw [WithLp.prod_inner_apply]
      dsimp only [F, xStar]
      have ht := quadSmoothObj_taylor hQ c vStar.ofLp.1 w.ofLp.1
      have hlin2 : ⟪ones, w.ofLp.2⟫_ℝ - ⟪ones, vStar.ofLp.2⟫_ℝ -
          ⟪ones, (w - vStar).ofLp.2⟫_ℝ = 0 := by
        rw [WithLp.ofLp_sub, Prod.snd_sub, inner_sub_right]; ring
      change quadSmoothObj c Q w.ofLp.1 + ⟪ones, w.ofLp.2⟫_ℝ -
          (quadSmoothObj c Q vStar.ofLp.1 + ⟪ones, vStar.ofLp.2⟫_ℝ) -
          (⟪c + Q.toEuclideanLin vStar.ofLp.1, w.ofLp.1 - vStar.ofLp.1⟫_ℝ +
            ⟪ones, (w - vStar).ofLp.2⟫_ℝ) = _
      linarith
    rw [Real.norm_eq_abs, hrem, abs_of_nonneg
      (mul_nonneg (by norm_num) (inner_posSemidef_nonneg hQ _))]
    have hnorm1 : ‖w.ofLp.1 - xStar‖ ^ 2 ≤ ‖w - vStar‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(w - vStar).ofLp.1‖ ^ 2 ≤ ‖(w - vStar).ofLp.1‖ ^ 2 + ‖(w - vStar).ofLp.2‖ ^ 2
      linarith [sq_nonneg ‖(w - vStar).ofLp.2‖]
    have hcs : ⟪w.ofLp.1 - xStar, Q.toEuclideanLin (w.ofLp.1 - xStar)⟫_ℝ ≤
        ‖Qclm‖ * ‖w - vStar‖ ^ 2 := by
      calc ⟪w.ofLp.1 - xStar, Q.toEuclideanLin (w.ofLp.1 - xStar)⟫_ℝ
          ≤ ‖w.ofLp.1 - xStar‖ * ‖Qclm (w.ofLp.1 - xStar)‖ := real_inner_le_norm _ _
        _ ≤ ‖w.ofLp.1 - xStar‖ * (‖Qclm‖ * ‖w.ofLp.1 - xStar‖) :=
            mul_le_mul_of_nonneg_left (Qclm.le_opNorm _) (norm_nonneg _)
        _ = ‖Qclm‖ * ‖w.ofLp.1 - xStar‖ ^ 2 := by ring
        _ ≤ ‖Qclm‖ * ‖w - vStar‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm1 (norm_nonneg Qclm)
    calc (1 / 2 : ℝ) * ⟪w.ofLp.1 - xStar, Q.toEuclideanLin (w.ofLp.1 - xStar)⟫_ℝ
        ≤ (1 / 2 : ℝ) * (‖Qclm‖ * ‖w - vStar‖ ^ 2) := by linarith
      _ ≤ (C * ‖w - vStar‖) * ‖w - vStar‖ := by
          have : (1 / 2 : ℝ) * ‖Qclm‖ ≤ C := by dsimp [C]; linarith
          nlinarith [sq_nonneg ‖w - vStar‖]
      _ ≤ ε * ‖w - vStar‖ := mul_le_mul_of_nonneg_right ((lt_div_iff₀' hC).mp hw).le (norm_nonneg _)
  obtain ⟨μ, hμ_nn, hμ_comp, hμ_vi, -⟩ :=
    VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron hX c_ineq d_ineq hvStar_S
      hvStar_min.isLocalMinOn hF_grad
  let yStar : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun j ↦ μ (Sum.inl (Sum.inr j)) - μ (Sum.inl (Sum.inl j))
  let sStar : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ (μ (Sum.inr (Sum.inl i)) - μ (Sum.inr (Sum.inr i))) * D i i
  let zStar : EuclideanSpace ℝ (Fin n) :=
    -(c + Q.toEuclideanLin xStar - Aᵀ.toEuclideanLin yStar + sStar)
  have hsum_fst : (∑ k : ι, μ k • c_ineq k).ofLp.1 = -Aᵀ.toEuclideanLin yStar + sStar := by
    rw [WithLp.ofLp_sum, Prod.fst_sum]
    simp only [ι, Fintype.sum_sum_type, c_ineq]
    have hfst_smul (k : ℝ) (u w : EuclideanSpace ℝ (Fin n)) :
        (k • WithLp.toLp 2 (u, w)).ofLp.1 = k • u := rfl
    simp only [hfst_smul]
    have hA_part : (∑ j : Fin m, μ (Sum.inl (Sum.inl j)) • Aᵀ.toEuclideanLin (bM j)) +
        ∑ j : Fin m, μ (Sum.inl (Sum.inr j)) • -Aᵀ.toEuclideanLin (bM j) =
        -Aᵀ.toEuclideanLin yStar := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∑ j : Fin m, (μ (Sum.inl (Sum.inl j)) • Aᵀ.toEuclideanLin (bM j) +
          μ (Sum.inl (Sum.inr j)) • -Aᵀ.toEuclideanLin (bM j)) =
          -Aᵀ.toEuclideanLin (∑ j : Fin m, yStar j • bM j) := by
        rw [map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]
        simp only [yStar]
        change μ (Sum.inl (Sum.inl j)) • Aᵀ.toEuclideanLin (bM j) +
          μ (Sum.inl (Sum.inr j)) • -Aᵀ.toEuclideanLin (bM j) =
          -((μ (Sum.inl (Sum.inr j)) - μ (Sum.inl (Sum.inl j))) • Aᵀ.toEuclideanLin (bM j))
        module
      rw [h1]
      have hrepr : ∑ j : Fin m, yStar j • bM j = yStar := bM.sum_repr yStar
      rw [hrepr]
    have hD_part : (∑ i : Fin n, μ (Sum.inr (Sum.inl i)) • (D i i • bN i)) +
        ∑ i : Fin n, μ (Sum.inr (Sum.inr i)) • (-D i i • bN i) = sStar := by
      rw [← Finset.sum_add_distrib]
      have h2 : ∑ i : Fin n, (μ (Sum.inr (Sum.inl i)) • (D i i • bN i) +
          μ (Sum.inr (Sum.inr i)) • (-D i i • bN i)) = ∑ i : Fin n, sStar i • bN i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change μ (Sum.inr (Sum.inl i)) • (D i i • bN i) +
          μ (Sum.inr (Sum.inr i)) • (-D i i • bN i) =
          ((μ (Sum.inr (Sum.inl i)) - μ (Sum.inr (Sum.inr i))) * D i i) • bN i
        module
      rw [h2]
      exact bN.sum_repr sStar
    rw [hA_part, hD_part]
  have hsum_snd (i : Fin n) :
      ((WithLp.toLp 2 (c + Q.toEuclideanLin xStar, ones) + ∑ k : ι, μ k • c_ineq k).ofLp.2) i =
        1 - μ (Sum.inr (Sum.inl i)) - μ (Sum.inr (Sum.inr i)) := by
    rw [WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_toLp, WithLp.ofLp_sum, Prod.snd_sum,
      PiLp.add_apply]
    change 1 + ((∑ k : ι, (μ k • c_ineq k).ofLp.2) : EuclideanSpace ℝ (Fin n)) i = _
    simp only [ι, Fintype.sum_sum_type, c_ineq]
    have hsnd_smul (k : ℝ) (u w : EuclideanSpace ℝ (Fin n)) :
        (k • WithLp.toLp 2 (u, w)).ofLp.2 = k • w := rfl
    simp only [hsnd_smul, smul_zero, Finset.sum_const_zero, add_zero, zero_add, smul_neg,
      PiLp.add_apply]
    have hsum_neg_bN (f : Fin n → ℝ) :
        ((∑ k : Fin n, -(f k • bN k) : EuclideanSpace ℝ (Fin n))) i = -f i := by
      have hcoord (v : EuclideanSpace ℝ (Fin n)) : v i = ⟪bN i, v⟫_ℝ := by
        have h := EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Fin n) v i
        exact h.symm
      rw [hcoord, inner_sum]
      simp only [inner_neg_right, real_inner_smul_right]
      rw [Finset.sum_neg_distrib, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [bN.inner_eq_ite, ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hji), mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum_neg_bN (fun k ↦ μ (Sum.inr (Sum.inl k))),
      hsum_neg_bN (fun k ↦ μ (Sum.inr (Sum.inr k)))]
    ring
  have hlam_sum (i : Fin n) : μ (Sum.inr (Sum.inl i)) + μ (Sum.inr (Sum.inr i)) = 1 := by
    have htest (r : ℝ) : 0 ≤ (1 - μ (Sum.inr (Sum.inl i)) - μ (Sum.inr (Sum.inr i))) * r := by
      let yv : E := WithLp.toLp 2 (xStar, tStar + r • bN i)
      have hyv : yv ∈ X := hxStar_box
      have hvi := hμ_vi yv hyv
      rw [WithLp.prod_inner_apply] at hvi
      have hsub1 : (yv - vStar).ofLp.1 = 0 := sub_self xStar
      have hsub2 : (yv - vStar).ofLp.2 = r • bN i := by
        change (tStar + r • bN i) - tStar = r • bN i
        abel
      rw [hsub1, hsub2, inner_zero_right, zero_add, real_inner_smul_right, real_inner_comm,
        EuclideanSpace.basisFun_inner, hsum_snd i] at hvi
      linarith
    linarith [htest 1, htest (-1)]
  have hsStar_sub : sStar ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) xStar := by
    rw [mem_subdifferential_l1RegEReal_iff hD_psd hD_diag]
    intro i
    have hd : 0 ≤ D i i := hD_psd.diag_nonneg
    have hlam_p : 0 ≤ μ (Sum.inr (Sum.inl i)) := hμ_nn _
    have hlam_m : 0 ≤ μ (Sum.inr (Sum.inr i)) := hμ_nn _
    have hsum1 := hlam_sum i
    have habs_s : |sStar i| ≤ D i i := by
      change |(μ (Sum.inr (Sum.inl i)) - μ (Sum.inr (Sum.inr i))) * D i i| ≤ D i i
      rw [abs_mul, abs_of_nonneg hd]
      have hle1 : |μ (Sum.inr (Sum.inl i)) - μ (Sum.inr (Sum.inr i))| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    have hc1 := hμ_comp (Sum.inr (Sum.inl i))
    have hc2 := hμ_comp (Sum.inr (Sum.inr i))
    have hinner_d (w s : EuclideanSpace ℝ (Fin n)) :
        ⟪WithLp.toLp 2 (w, s), vStar⟫_ℝ = ⟪w, xStar⟫_ℝ + ⟪s, tStar⟫_ℝ :=
      WithLp.prod_inner_apply _ _
    simp only [c_ineq, d_ineq, hinner_d, real_inner_smul_left, inner_neg_left,
      sub_zero] at hc1 hc2
    have hbn : ∀ (k : Fin n) (x : EuclideanSpace ℝ (Fin n)), ⟪bN k, x⟫_ℝ = x k :=
      fun k x ↦ EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Fin n) x k
    simp_rw [hbn] at hc1 hc2
    have hprod_eq : sStar i * xStar i = tStar i := by
      change ((μ (Sum.inr (Sum.inl i)) - μ (Sum.inr (Sum.inr i))) * D i i) * xStar i = tStar i
      have hsum_c : μ (Sum.inr (Sum.inl i)) * (D i i * xStar i + -tStar i) +
          μ (Sum.inr (Sum.inr i)) * (-D i i * xStar i + -tStar i) = 0 := by linarith
      linear_combination hsum_c + tStar i * hsum1
    have hprod_le : sStar i * xStar i ≤ D i i * |xStar i| := by
      calc sStar i * xStar i ≤ |sStar i * xStar i| := le_abs_self _
        _ = |sStar i| * |xStar i| := abs_mul _ _
        _ ≤ D i i * |xStar i| := mul_le_mul_of_nonneg_right habs_s (abs_nonneg _)
    exact ⟨habs_s, le_antisymm hprod_le (by linarith [hxStar_abs i])⟩
  have hzStar_sub : zStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) xStar := by
    rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
    refine ⟨hxStar_box, fun k hk ↦ ?_⟩
    let yv : E := WithLp.toLp 2 (k, tStar)
    have hyv : yv ∈ X := hk
    have hvi := hμ_vi yv hyv
    rw [WithLp.prod_inner_apply] at hvi
    have hsub1 : (yv - vStar).ofLp.1 = k - xStar := rfl
    have hsub2 : (yv - vStar).ofLp.2 = 0 := sub_self tStar
    have hfst_tot : (WithLp.toLp 2 (c + Q.toEuclideanLin xStar, ones) +
        ∑ j : ι, μ j • c_ineq j).ofLp.1 = -zStar := by
      change (c + Q.toEuclideanLin xStar) + (∑ j : ι, μ j • c_ineq j).ofLp.1 = -zStar
      rw [hsum_fst]
      dsimp only [zStar]
      abel
    rw [hsub1, hsub2, inner_zero_right, add_zero, hfst_tot, inner_neg_left] at hvi
    rw [innerₗ_apply_apply]
    linarith [real_inner_comm (k - xStar) zStar]
  refine ⟨xStar, yStar, zStar, mem_zeroSet_kktOperator_iff.mpr ⟨?_, hxStar_eq, hzStar_sub⟩⟩
  simp only [tripleX_mkTriple, tripleY_mkTriple, tripleZ_mkTriple]
  convert hsStar_sub using 1
  dsimp only [zStar]; abel


end KKTOperatorAndStrongDuality

end Papers.arxiv_2201_10211
