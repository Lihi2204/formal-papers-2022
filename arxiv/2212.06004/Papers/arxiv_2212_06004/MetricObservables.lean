module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabet Edvardsson, J Lukas K König,
   Marcus Stålhammar, "Biorthogonal Renormalization", arXiv:2212.06004 (v1),
   https://arxiv.org/abs/2212.06004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06004.BasisIndependentMetric

/-!
# Metric Observables, C*-Algebra Structure, and Associated Vectors (`arXiv:2212.06004v1`)

Formalization of Section `\label{sec:opalg}` and the mathematical associated-vector and
pseudo-Hermiticity results of Section `\label{sec:discussion}` in *Biorthogonal Renormalization*
(`arXiv:2212.06004v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_06004.conjIotaAlgEquiv`,
  `Papers.arxiv_2212_06004.metricStateFunctional`,
  `Papers.arxiv_2212_06004.norm_metricAmended_eq_one_iff`,
  `Papers.arxiv_2212_06004.metricStateFunctional_conjIota_eq_metricExpectation`: `ℂ`-algebra
  isomorphism to `MetricAmended G hG →L[ℂ] MetricAmended G hG`, vector state functionals, and
  coincidence with `metricExpectation` on unit vectors.
* `Papers.arxiv_2212_06004.inner_metricAdjoint_right`,
  `Papers.arxiv_2212_06004.isMetricSelfAdjoint_tfae`,
  `Papers.arxiv_2212_06004.im_eigenvalue_eq_zero_of_isMetricSelfAdjoint`,
  `Papers.arxiv_2212_06004.im_metricExpectation_eq_zero_of_isMetricSelfAdjoint`,
  `Papers.arxiv_2212_06004.isMetricSelfAdjoint_one_iff`,
  `Papers.arxiv_2212_06004.metricStateFunctional_cStar_properties`: `G`-adjoint,
  `G`-self-adjoint observables, reality of eigenvalues/expectations, Hermitian limit `G = 1`, and
  `C^*`-algebra / unit-state properties.
* `Papers.arxiv_2212_06004.isMetricSelfAdjoint_iff_isHermitian_matrix_of_isSymmetric`,
  `Papers.arxiv_2212_06004.inner_right_basisIndepMetric_orthonormal`,
  `Papers.arxiv_2212_06004.isMetricSelfAdjoint_iff_isHermitian_matrix`,
  `Papers.arxiv_2212_06004.inner_right_basisIndepMetric_apply_of_unit`: basis-independent
  extension of biorthogonal Hermiticity to `G`-Hermitian matrices.
* `Papers.arxiv_2212_06004.basisIndepMetric_apply_expansion`,
  `Papers.arxiv_2212_06004.isMetricSelfAdjoint_of_real_eigenvalues`,
  `Papers.arxiv_2212_06004.isMetricSelfAdjoint_basisIndepMetric_of_real_eigenvalues`:
  scale-independent associated vector `G α`, recovery of `associatedVector L α`, and
  pseudo-Hermiticity from real eigenvalues.

## Source correspondence

Cites `main-IOP.tex` (`arXiv:2212.06004v1`):
* `\label{sec:opalg}` (lines 366–386, Eqs. `\label{eq:addef}`–`\label{eq:saO}`).
* `\label{sec:discussion}` (lines 480–489, Eq. 482).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_06004

open Complex ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

section ObservablesAndCStarAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Canonical `ℂ`-algebra isomorphism identifying `H →L[ℂ] H` with
`MetricAmended G hG →L[ℂ] MetricAmended G hG` (`main-IOP.tex`, lines 384–386). -/
noncomputable def conjIotaAlgEquiv (G : H →L[ℂ] H) (hG : IsStrictlyPositive G) :
    (H →L[ℂ] H) ≃ₐ[ℂ] (MetricAmended G hG →L[ℂ] MetricAmended G hG) where
  toFun := MetricAmended.conjIota G hG
  invFun B :=
    (MetricAmended.iota (Θ := G) (hΘ := hG) : MetricAmended G hG →L[ℂ] H).comp
      (B.comp ((MetricAmended.iota (Θ := G) (hΘ := hG)).symm : H →L[ℂ] MetricAmended G hG))
  left_inv A := by ext x; simp
  right_inv B := by ext u; simp
  map_mul' A B := MetricAmended.conjIota_comp G hG A B
  map_add' A B := by ext u; simp
  commutes' c := by ext u; simp [Algebra.algebraMap_eq_smul_one]

/-- Definitional equation for `conjIotaAlgEquiv`. -/
theorem conjIotaAlgEquiv_def (G : H →L[ℂ] H) (hG : IsStrictlyPositive G) :
    (conjIotaAlgEquiv G hG : (H →L[ℂ] H) →
      (MetricAmended G hG →L[ℂ] MetricAmended G hG)) = MetricAmended.conjIota G hG := by
  ext A u; rw [conjIotaAlgEquiv]; rfl

/-- Forward evaluation of `conjIotaAlgEquiv`. -/
@[simp, grind =]
theorem conjIotaAlgEquiv_apply (G : H →L[ℂ] H) (hG : IsStrictlyPositive G) (A : H →L[ℂ] H) :
    conjIotaAlgEquiv G hG A = MetricAmended.conjIota G hG A := by
  rw [conjIotaAlgEquiv]; rfl

/-- Inverse evaluation of `conjIotaAlgEquiv`. -/
@[simp, grind =]
theorem conjIotaAlgEquiv_symm_apply (G : H →L[ℂ] H) (hG : IsStrictlyPositive G)
    (B : MetricAmended G hG →L[ℂ] MetricAmended G hG) (x : H) :
    (conjIotaAlgEquiv G hG).symm B x = (B ⟨x⟩).val := by
  rw [conjIotaAlgEquiv]; simp

/-- Vector state functional `A ↦ ⟪u, A u⟫_ℂ` on `MetricAmended G hG →L[ℂ] MetricAmended G hG`
(`main-IOP.tex`, lines 385–386). -/
noncomputable def metricStateFunctional (G : H →L[ℂ] H) (hG : IsStrictlyPositive G)
    (u : MetricAmended G hG) :
    StrongDual ℂ (MetricAmended G hG →L[ℂ] MetricAmended G hG) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ ⟪u, A u⟫_ℂ
      map_add' := fun A B ↦ by simp [inner_add_right]
      map_smul' := fun c A ↦ by simp [inner_smul_right] }
    (‖u‖ ^ 2)
    fun A ↦ by
      calc ‖⟪u, A u⟫_ℂ‖
          ≤ ‖u‖ * ‖A u‖ := norm_inner_le_norm u (A u)
        _ ≤ ‖u‖ * (‖A‖ * ‖u‖) := mul_le_mul_of_nonneg_left (A.le_opNorm u) (norm_nonneg u)
        _ = ‖u‖ ^ 2 * ‖A‖ := by ring

/-- Definitional equation for `metricStateFunctional`. -/
theorem metricStateFunctional_def (G : H →L[ℂ] H) (hG : IsStrictlyPositive G)
    (u : MetricAmended G hG) :
    (metricStateFunctional G hG u :
      (MetricAmended G hG →L[ℂ] MetricAmended G hG) → ℂ) = fun A ↦ ⟪u, A u⟫_ℂ := by
  ext A; rw [metricStateFunctional]; rfl

/-- Pointwise evaluation of `metricStateFunctional`. -/
@[simp, grind =]
theorem metricStateFunctional_apply (G : H →L[ℂ] H) (hG : IsStrictlyPositive G)
    (u : MetricAmended G hG) (A : MetricAmended G hG →L[ℂ] MetricAmended G hG) :
    metricStateFunctional G hG u A = ⟪u, A u⟫_ℂ := by
  rw [metricStateFunctional]; rfl

/-- Unit-norm vectors `⟨α⟩` in `MetricAmended G hG` are characterized by `⟪α, G α⟫_ℂ = 1`. -/
theorem norm_metricAmended_eq_one_iff {G : H →L[ℂ] H} (hG : IsStrictlyPositive G) (α : H) :
    ‖(⟨α⟩ : MetricAmended G hG)‖ = 1 ↔ ⟪α, G α⟫_ℂ = 1 := by
  rw [← MetricAmended.inner_def (Θ := G) (hΘ := hG) ⟨α⟩ ⟨α⟩]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [inner_self_eq_norm_sq_to_K, h]; simp
  · have hsq : ‖(⟨α⟩ : MetricAmended G hG)‖ ^ 2 = 1 := by
      rw [MetricAmended.norm_sq_eq, ← MetricAmended.inner_def (Θ := G) (hΘ := hG) ⟨α⟩ ⟨α⟩, h]; simp
    exact (sq_eq_one_iff.mp hsq).resolve_right fun hneg ↦ by
      linarith [norm_nonneg (⟨α⟩ : MetricAmended G hG)]

/-- On a `G`-unit vector `‖(⟨α⟩ : MetricAmended G hG)‖ = 1`, the vector state functional
`metricStateFunctional G hG ⟨α⟩` evaluated at `MetricAmended.conjIota G hG Q` equals
`metricExpectation G α Q` (`main-IOP.tex`, lines 385–386). -/
theorem metricStateFunctional_conjIota_eq_metricExpectation {G : H →L[ℂ] H}
    (hG : IsStrictlyPositive G) {α : H} (hα : ‖(⟨α⟩ : MetricAmended G hG)‖ = 1)
    (Q : H →L[ℂ] H) :
    metricStateFunctional G hG ⟨α⟩ (MetricAmended.conjIota G hG Q) =
      metricExpectation G α Q := by
  have hden : ⟪α, G α⟫_ℂ = 1 := (norm_metricAmended_eq_one_iff hG α).mp hα
  rw [metricStateFunctional_apply, MetricAmended.inner_def, MetricAmended.val_conjIota,
    metricExpectation_def, hden, div_one]

section CompleteObservables

variable [CompleteSpace H]

/-- Defining `G`-adjointness identity (`\label{eq:addef}`, `main-IOP.tex`, Eq. 372) and
conjugation compatibility with the Hilbert-space adjoint on `MetricAmended G hG`. -/
theorem inner_metricAdjoint_right {G : H →L[ℂ] H} (hG : IsStrictlyPositive G)
    (Q : H →L[ℂ] H) (α β : H) :
    ⟪α, G (metricAdjoint hG Q β)⟫_ℂ = ⟪Q α, G β⟫_ℂ ∧
      MetricAmended.conjIota G hG (metricAdjoint hG Q) =
        (MetricAmended.conjIota G hG Q).adjoint := by
  have hadj : ∀ x y : H, ⟪x, G (metricAdjoint hG Q y)⟫_ℂ = ⟪Q x, G y⟫_ℂ := fun x y ↦ by
    rw [metricAdjoint_apply, apply_metricInv_self hG, ContinuousLinearMap.adjoint_inner_right]
  refine ⟨hadj α β, ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ ?_⟩
  rw [MetricAmended.inner_def, MetricAmended.val_conjIota, hadj v.val u.val,
    ContinuousLinearMap.adjoint_inner_right, MetricAmended.inner_def,
    MetricAmended.val_conjIota]

/-- Threefold characterization of `G`-self-adjoint observables (`\label{eq:saO}`,
`main-IOP.tex`, Eq. 380). -/
theorem isMetricSelfAdjoint_tfae {G : H →L[ℂ] H} (hG : IsStrictlyPositive G) (Q : H →L[ℂ] H) :
    List.TFAE [Q = metricAdjoint hG Q, IsMetricSelfAdjoint G Q,
      IsSelfAdjoint (MetricAmended.conjIota G hG Q)] := by
  tfae_have 1 ↔ 2 := by
    rw [isMetricSelfAdjoint_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · conv_lhs => rw [h, metricAdjoint_def]
      rw [← ContinuousLinearMap.comp_assoc, comp_metricInv hG, ContinuousLinearMap.id_comp]
    · rw [metricAdjoint_def, ← h, ← ContinuousLinearMap.comp_assoc, metricInv_comp hG,
        ContinuousLinearMap.id_comp]
  tfae_have 2 ↔ 3 := by
    rw [MetricAmended.isSelfAdjoint_conjIota_iff G hG Q, isMetricSelfAdjoint_iff, eq_comm]
  tfae_finish

/-- Every eigenvalue of a `G`-self-adjoint operator has zero imaginary part (`main-IOP.tex`,
lines 369, 488). -/
theorem im_eigenvalue_eq_zero_of_isMetricSelfAdjoint {G : H →L[ℂ] H} (hG : IsStrictlyPositive G)
    {Q : H →L[ℂ] H} (hQ : IsMetricSelfAdjoint G Q) {v : H} (hv : v ≠ 0) {μ : ℂ}
    (heig : Q v = μ • v) :
    μ.im = 0 := by
  have h1 : ⟪v, G (Q v)⟫_ℂ = μ * ⟪v, G v⟫_ℂ := by rw [heig, map_smul, inner_smul_right]
  have h2 : ⟪v, G (Q v)⟫_ℂ = star μ * ⟪v, G v⟫_ℂ := by
    have hcomp : G (Q v) = Q.adjoint (G v) :=
      DFunLike.congr_fun (isMetricSelfAdjoint_iff.mp hQ) v
    rw [hcomp, ContinuousLinearMap.adjoint_inner_right, heig, inner_smul_left, starRingEnd_apply]
  have hne : ⟪v, G v⟫_ℂ ≠ 0 := by
    change ⟪(⟨v⟩ : MetricAmended G hG), ⟨v⟩⟫_ℂ ≠ 0
    exact inner_self_ne_zero.mpr fun h ↦ hv (congrArg MetricAmended.val h)
  have him := congrArg Complex.im (mul_right_cancel₀ hne (h2.symm.trans h1))
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Every expectation value `metricExpectation G α Q` (`α ≠ 0`) of a `G`-self-adjoint operator
is real with positive denominator (`main-IOP.tex`, lines 369, 384). -/
theorem im_metricExpectation_eq_zero_of_isMetricSelfAdjoint {G : H →L[ℂ] H}
    (hG : IsStrictlyPositive G) {Q : H →L[ℂ] H} (hQ : IsMetricSelfAdjoint G Q)
    {α : H} (hα : α ≠ 0) :
    (metricExpectation G α Q).im = 0 ∧ 0 < (⟪α, G α⟫_ℂ).re := by
  have hden_real : (⟪α, G α⟫_ℂ).im = 0 := by
    have hsym : ⟪α, G α⟫_ℂ = star ⟪α, G α⟫_ℂ := by
      rw [← starRingEnd_apply, inner_conj_symm]
      exact (hG.isSymmetric.apply_clm α α).symm
    have h := congrArg Complex.im hsym
    rw [Complex.star_def, Complex.conj_im] at h
    linarith
  have hnum_real : (⟪α, G (Q α)⟫_ℂ).im = 0 := by
    have hcomp : G (Q α) = Q.adjoint (G α) :=
      DFunLike.congr_fun (isMetricSelfAdjoint_iff.mp hQ) α
    have hsym : ⟪α, G (Q α)⟫_ℂ = star ⟪α, G (Q α)⟫_ℂ := by
      calc ⟪α, G (Q α)⟫_ℂ
          = ⟪α, Q.adjoint (G α)⟫_ℂ := by rw [hcomp]
        _ = ⟪Q α, G α⟫_ℂ := ContinuousLinearMap.adjoint_inner_right Q α (G α)
        _ = ⟪G (Q α), α⟫_ℂ := (hG.isSymmetric.apply_clm (Q α) α).symm
        _ = star ⟪α, G (Q α)⟫_ℂ := by rw [← starRingEnd_apply, inner_conj_symm]
    have h := congrArg Complex.im hsym
    rw [Complex.star_def, Complex.conj_im] at h
    linarith
  have hα_ma : (⟨α⟩ : MetricAmended G hG) ≠ 0 := fun h ↦ hα (congrArg MetricAmended.val h)
  have hden_pos : 0 < (⟪α, G α⟫_ℂ).re := by
    have hsq : 0 < ‖(⟨α⟩ : MetricAmended G hG)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα_ma)
    rwa [MetricAmended.norm_sq_eq] at hsq
  have hnum_eq : ⟪α, G (Q α)⟫_ℂ = ((⟪α, G (Q α)⟫_ℂ).re : ℂ) :=
    Complex.ext rfl (by simp [hnum_real])
  have hden_eq : ⟪α, G α⟫_ℂ = ((⟪α, G α⟫_ℂ).re : ℂ) := Complex.ext rfl (by simp [hden_real])
  refine ⟨?_, hden_pos⟩
  rw [metricExpectation_def, hnum_eq, hden_eq, ← Complex.ofReal_div, Complex.ofReal_im]

/-- Hermitian limit of `G`-self-adjointness (`main-IOP.tex`, line 382): for `G = 1`,
`IsMetricSelfAdjoint 1 Q ↔ IsSelfAdjoint Q`. -/
theorem isMetricSelfAdjoint_one_iff (Q : H →L[ℂ] H) :
    IsMetricSelfAdjoint (1 : H →L[ℂ] H) Q ↔ IsSelfAdjoint Q := by
  rw [isMetricSelfAdjoint_iff, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.isSelfAdjoint_iff', eq_comm]

/-- `C^*`-algebra properties on `MetricAmended G hG →L[ℂ] MetricAmended G hG` and positivity,
normalization, and unit norm of `metricStateFunctional` (`main-IOP.tex`, lines 384–386). -/
theorem metricStateFunctional_cStar_properties {G : H →L[ℂ] H} (hG : IsStrictlyPositive G)
    {u : MetricAmended G hG} (hu : ‖u‖ = 1)
    (A : MetricAmended G hG →L[ℂ] MetricAmended G hG) :
    ‖A.adjoint * A‖ = ‖A‖ * ‖A‖ ∧
      (IsSelfAdjoint A ↔ A.adjoint = A) ∧
      0 ≤ (metricStateFunctional G hG u (A.adjoint * A)).re ∧
      (metricStateFunctional G hG u (A.adjoint * A)).im = 0 ∧
      metricStateFunctional G hG u 1 = 1 ∧
      ‖metricStateFunctional G hG u A‖ ≤ ‖A‖ ∧
      ‖metricStateFunctional G hG u‖ = 1 := by
  have hcstar : ‖A.adjoint * A‖ = ‖A‖ * ‖A‖ := by
    simpa [ContinuousLinearMap.star_eq_adjoint] using CStarRing.norm_star_mul_self (x := A)
  have hpos : 0 ≤ (metricStateFunctional G hG u (A.adjoint * A)).re ∧
      (metricStateFunctional G hG u (A.adjoint * A)).im = 0 := by
    rw [metricStateFunctional_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    exact ⟨by norm_cast; exact sq_nonneg _, by norm_cast⟩
  have hone : metricStateFunctional G hG u 1 = 1 := by
    rw [metricStateFunctional_apply, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hu]
    simp
  have hle : ∀ B : MetricAmended G hG →L[ℂ] MetricAmended G hG,
      ‖metricStateFunctional G hG u B‖ ≤ ‖B‖ := fun B ↦ by
    rw [metricStateFunctional_apply]
    calc ‖⟪u, B u⟫_ℂ‖
        ≤ ‖u‖ * ‖B u‖ := norm_inner_le_norm u (B u)
      _ ≤ ‖u‖ * (‖B‖ * ‖u‖) := mul_le_mul_of_nonneg_left (B.le_opNorm u) (norm_nonneg u)
      _ = ‖B‖ := by rw [hu]; ring
  have : Nontrivial (MetricAmended G hG) := ⟨⟨u, 0, fun h ↦ by simp [h] at hu⟩⟩
  have hnorm_le : ‖metricStateFunctional G hG u‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ by simpa [one_mul] using hle B
  have hnorm_ge : 1 ≤ ‖metricStateFunctional G hG u‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖metricStateFunctional G hG u 1‖ := by rw [hone]
      _ ≤ ‖metricStateFunctional G hG u‖ *
          ‖(1 : MetricAmended G hG →L[ℂ] MetricAmended G hG)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖metricStateFunctional G hG u‖ := by rw [norm_one, mul_one]
  exact ⟨hcstar, ContinuousLinearMap.isSelfAdjoint_iff', hpos.1, hpos.2, hone, hle A,
    le_antisymm hnorm_le hnorm_ge⟩

section FiniteObservables

variable {ι : Type*} [Finite ι]

/-- Matrix characterization of `G`-self-adjointness for any symmetric operator `G` and
biorthogonal pair `(R, L)`: `IsMetricSelfAdjoint G Q` holds iff the matrix
`(m, n) ↦ ⟪R m, G (Q (R n))⟫_ℂ` is Hermitian (`main-IOP.tex`, line 382). -/
theorem isMetricSelfAdjoint_iff_isHermitian_matrix_of_isSymmetric {R L : ι → H}
    (hpair : IsBiorthogonalPair R L) {G : H →L[ℂ] H} (hG : (G : H →ₗ[ℂ] H).IsSymmetric)
    (Q : H →L[ℂ] H) :
    IsMetricSelfAdjoint G Q ↔
      Matrix.IsHermitian (fun m n ↦ ⟪R m, G (Q (R n))⟫_ℂ) := by
  rw [isMetricSelfAdjoint_iff]
  have hadj_entry : ∀ m n, starRingEnd ℂ ⟪R n, G (Q (R m))⟫_ℂ =
      ⟪R m, Q.adjoint (G (R n))⟫_ℂ := fun m n ↦ by
    rw [inner_conj_symm, hG.apply_clm (Q (R m)) (R n),
      ← ContinuousLinearMap.adjoint_inner_right]
  refine ⟨fun hQ ↦ Matrix.IsHermitian.ext fun m n ↦ ?_, fun hH ↦ ?_⟩
  · change starRingEnd ℂ ⟪R n, G (Q (R m))⟫_ℂ = ⟪R m, G (Q (R n))⟫_ℂ
    rw [hadj_entry m n, ← ContinuousLinearMap.comp_apply Q.adjoint G (R n), ← hQ,
      ContinuousLinearMap.comp_apply]
  · refine hpair.clm_ext_inner_right fun m n ↦ ?_
    have hmn := hH.apply m n
    change starRingEnd ℂ ⟪R n, G (Q (R m))⟫_ℂ = ⟪R m, G (Q (R n))⟫_ℂ at hmn
    rw [hadj_entry m n] at hmn
    exact hmn.symm

end FiniteObservables

section IndexedCompleteObservables

variable {ι : Type*} [Fintype ι]

/-- Basis-independent extension of biorthogonal Hermiticity (`main-IOP.tex`, line 382): for any
`IsBiorthogonalPair R L`, `IsMetricSelfAdjoint (basisIndepMetric R L) Q` holds iff the
`G`-matrix `(m, n) ↦ ⟪R m, basisIndepMetric R L (Q (R n))⟫_ℂ` is Hermitian. -/
theorem isMetricSelfAdjoint_iff_isHermitian_matrix {R L : ι → H}
    (hpair : IsBiorthogonalPair R L) (Q : H →L[ℂ] H) :
    IsMetricSelfAdjoint (basisIndepMetric R L) Q ↔
      Matrix.IsHermitian (fun m n ↦ ⟪R m, basisIndepMetric R L (Q (R n))⟫_ℂ) := by
  refine isMetricSelfAdjoint_iff_isHermitian_matrix_of_isSymmetric hpair ?_ Q
  rw [basisIndepMetric_def, isSymmetric_weightedGramOperator_iff hpair]
  exact fun _ ↦ Complex.ofReal_im _

end IndexedCompleteObservables

end CompleteObservables

section IndexedBasisIndepInner

variable {ι : Type*} [Fintype ι]

/-- When all right eigenvectors have unit norm (`‖R n‖ = 1`), `R` is orthonormal with respect
to `basisIndepMetric R L` (`main-IOP.tex`, Eq. 345). -/
theorem inner_right_basisIndepMetric_orthonormal [DecidableEq ι] {R L : ι → H}
    (hpair : IsBiorthogonalPair R L) (hunit : ∀ n, ‖R n‖ = 1) (m n : ι) :
    ⟪R m, basisIndepMetric R L (R n)⟫_ℂ = if m = n then 1 else 0 := by
  split_ifs with hmn
  · subst hmn
    rw [inner_right_basisIndepMetric_self hpair m, hunit m]
    norm_num
  · exact inner_right_basisIndepMetric_ne hpair hmn

/-- Under normalized biorthogonality `IsBiorthogonal ℂ L R` and unit norms `‖R n‖ = 1`, the
`basisIndepMetric` matrix reduces to `⟪L m, Q (R n)⟫_ℂ` (`main-IOP.tex`, line 382). -/
theorem inner_right_basisIndepMetric_apply_of_unit {R L : ι → H}
    (hbio : IsBiorthogonal ℂ L R) (hunit : ∀ n, ‖R n‖ = 1) (Q : H →L[ℂ] H) (m n : ι) :
    ⟪R m, basisIndepMetric R L (Q (R n))⟫_ℂ = ⟪L m, Q (R n)⟫_ℂ := by
  rw [basisIndepMetric_def, inner_weightedGramOperator_right, Finset.sum_eq_single m]
  · have h1 : ⟪R m, L m⟫_ℂ = 1 := by rw [← inner_conj_symm, hbio.inner_self m, map_one]
    simp [hunit m, hbio.inner_self m, h1]
  · intro k _ hkm
    have h0 : ⟪R m, L k⟫_ℂ = 0 := by rw [← inner_conj_symm, hbio.inner_ne hkm, map_zero]
    rw [h0, mul_zero, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ m)).elim

end IndexedBasisIndepInner

end ObservablesAndCStarAlgebra

section AssociatedVectorSection4

variable {H ι : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Scale-independent associated vector formula (`main-IOP.tex`, Eq. 482), symmetry
`⟪G α, β⟫_ℂ = ⟪α, G β⟫_ℂ`, rescaling invariance, and recovery of `associatedVector L α` when
`‖R n‖ = 1` and `⟪R n, L n⟫_ℂ = 1`. -/
theorem basisIndepMetric_apply_expansion {R L : ι → H} (hpair : IsBiorthogonalPair R L)
    (c : ι → ℂ) {α : H} (hα : α = ∑ n, (c n / ((‖R n‖ : ℝ) : ℂ)) • R n) (β : H)
    {a b : ι → ℂ} (ha : ∀ n, a n ≠ 0) (hb : ∀ n, b n ≠ 0) :
    basisIndepMetric R L α = ∑ n, (c n * ((‖R n‖ : ℝ) : ℂ) / ⟪R n, L n⟫_ℂ) • L n ∧
      ⟪basisIndepMetric R L α, β⟫_ℂ = ⟪α, basisIndepMetric R L β⟫_ℂ ∧
      basisIndepMetric (fun n ↦ a n • R n) (fun n ↦ b n • L n) α = basisIndepMetric R L α ∧
      ((∀ n, ‖R n‖ = 1 ∧ ⟪R n, L n⟫_ℂ = 1) → basisIndepMetric R L α = associatedVector L α) := by
  refine ⟨?_, ?_, ?_, fun hunit ↦ ?_⟩
  · rw [hα, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, basisIndepMetric_apply, Finset.sum_eq_single n]
    · rw [smul_smul]; congr 1
      have hnorm : ((‖R n‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hpair.right_ne_zero n)).ne'
      have hns : (Complex.normSq ⟪L n, R n⟫_ℂ : ℂ) = ⟪R n, L n⟫_ℂ * ⟪L n, R n⟫_ℂ := by
        rw [Complex.normSq_eq_conj_mul_self, inner_conj_symm]
      rw [Complex.ofReal_div, Complex.ofReal_pow, hns]
      field_simp [hnorm, hpair.inner_right_left_ne_zero n, hpair.inner_self_ne_zero n]
    · intro m _ hmn; rw [hpair.inner_ne hmn, mul_zero, zero_smul]
    · intro hn; exact (hn (Finset.mem_univ n)).elim
  · rw [basisIndepMetric_apply, sum_inner, basisIndepMetric_def, inner_weightedGramOperator_right]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_smul_left, map_mul, Complex.conj_ofReal, inner_conj_symm]
  · rw [basisIndepMetric_rescale R L ha hb]
  · rw [associatedVector_eq_frameOp, ← weightedGramOperator_one]
    congr 1; rw [basisIndepMetric_def]; congr 1; ext n
    have h2 : ⟪L n, R n⟫_ℂ = 1 := by rw [← inner_conj_symm, (hunit n).2, map_one]
    simp [(hunit n).1, h2]

section PseudoHermiticity

variable [CompleteSpace H]

/-- Pseudo-Hermiticity (`main-IOP.tex`, line 488): if `H_op` has right eigenvectors `R` with real
eigenvalues `(E n).im = 0` and `(R, L)` is an `IsBiorthogonalPair`, then
`IsMetricSelfAdjoint (weightedGramOperator L g) H_op` for any real weights `(g n).im = 0`. -/
theorem isMetricSelfAdjoint_of_real_eigenvalues {R L : ι → H} (hpair : IsBiorthogonalPair R L)
    (H_op : H →L[ℂ] H) {E : ι → ℂ} (hE : ∀ n, (E n).im = 0) (hR : ∀ n, H_op (R n) = E n • R n)
    {g : ι → ℂ} (hg : ∀ n, (g n).im = 0) :
    IsMetricSelfAdjoint (weightedGramOperator L g) H_op := by
  have hsym : (weightedGramOperator L g : H →ₗ[ℂ] H).IsSymmetric :=
    (isSymmetric_weightedGramOperator_iff hpair g).mpr hg
  rw [isMetricSelfAdjoint_iff_isHermitian_matrix_of_isSymmetric hpair hsym]
  refine Matrix.IsHermitian.ext fun m n ↦ ?_
  change starRingEnd ℂ ⟪R n, weightedGramOperator L g (H_op (R m))⟫_ℂ =
    ⟪R m, weightedGramOperator L g (H_op (R n))⟫_ℂ
  rw [hR m, hR n, map_smul, map_smul, inner_smul_right, inner_smul_right, map_mul,
    Complex.conj_eq_iff_im.mpr (hE m)]
  by_cases hmn : m = n
  · subst hmn
    have hconj : starRingEnd ℂ ⟪R m, weightedGramOperator L g (R m)⟫_ℂ =
        ⟪R m, weightedGramOperator L g (R m)⟫_ℂ := by
      rw [inner_conj_symm, hsym.apply_clm (R m) (R m)]
    rw [hconj]
  · rw [inner_right_weightedGram_ne hpair g (Ne.symm hmn), inner_right_weightedGram_ne hpair g hmn,
      map_zero, mul_zero, mul_zero]

/-- Pseudo-Hermiticity for `basisIndepMetric R L` (`main-IOP.tex`, line 488): if `H_op` has right
eigenvectors `R` with real eigenvalues `(E n).im = 0` and `(R, L)` is an `IsBiorthogonalPair`,
then `IsMetricSelfAdjoint (basisIndepMetric R L) H_op`. -/
theorem isMetricSelfAdjoint_basisIndepMetric_of_real_eigenvalues {R L : ι → H}
    (hpair : IsBiorthogonalPair R L) (H_op : H →L[ℂ] H) {E : ι → ℂ}
    (hE : ∀ n, (E n).im = 0) (hR : ∀ n, H_op (R n) = E n • R n) :
    IsMetricSelfAdjoint (basisIndepMetric R L) H_op := by
  rw [basisIndepMetric_def]
  exact isMetricSelfAdjoint_of_real_eigenvalues hpair H_op hE hR fun _ ↦ Complex.ofReal_im _

end PseudoHermiticity

end AssociatedVectorSection4

end Papers.arxiv_2212_06004

end
