module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Casazza, Ian Campbell, Tin T.
   Tran, "The core of a Grassmannian frame", arXiv:2202.07062v1, https://arxiv.org/abs/2202.07062,
   DOI: https://doi.org/10.1007/s00041-023-09998-y. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07062.CoreTheory

/-!
# Maximum Largest-Eigenvalue Grassmannian Spanning Theorem

Formalization of the compactness existence and eigenvector spanning theorems for
largest-eigenvalue-maximizing Grassmannian frames from Section 4 of Casazza, Campbell, and Tran,
*The core of a Grassmannian frame* (`main.tex`,
`arXiv:2202.07062v1`, lines 411–432).

## Main declarations

* Frame-operator norm and continuity (`Papers.arxiv_2202_07062`):
  `opNorm_frameOp_eq_max_eigenvalue`, `continuous_frameOp`, `frameOp_comp_equiv`,
  `eigenvalues_frameOp_le_of_isGrassmannian_card_eq`.
* Largest-eigenvalue maximizer existence and spanning (`Papers.arxiv_2202_07062`):
  `exists_max_eigenvalue_isGrassmannian`, `eigenvector_mem_span_insert_alphaNeighbors`,
  `eigenvector_mem_span_insert_alphaNeighbors_of_max_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.07062v1`, Section 4,
lines 411–432):
* Maximum largest-eigenvalue spanning theorem (lines 411–432):
  `exists_max_eigenvalue_isGrassmannian`, `eigenvector_mem_span_insert_alphaNeighbors`,
  `eigenvector_mem_span_insert_alphaNeighbors_of_max_le`.

## Formalization Notes

None (in the proof on lines 418–431, line 427 prints `= \lambda_1^2` for `= \lambda_1` at the end
of `\sum_{x \in X} |\langle x, e_1 \rangle|^2`, and flipping only `z` to match the sign of
`\langle x, e_1 \rangle` on line 420 suffices without changing `X`; no theorem statement
adjustment is required).
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace

namespace Papers.arxiv_2202_07062

open FiniteFrame PaperLib.FiniteFrame

/-! ### Maximum Largest-Eigenvalue Grassmannian Spanning Theorem -/

section MaxEigenvalueSpanning

/-- For any finite family `Φ : ι → E` in a positive-dimensional finite-dimensional space `E`,
the operator norm of `frameOp ℝ Φ` equals its largest eigenvalue. -/
theorem opNorm_frameOp_eq_max_eigenvalue {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] (hd : 0 < finrank ℝ E)
    (Φ : ι → E) :
    ‖frameOp ℝ Φ‖ = (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl ⟨0, hd⟩ := by
  have hcomp : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let hS := isSelfAdjoint_frameOp (𝕜 := ℝ) Φ
  let lam := hS.isSymmetric.eigenvalues rfl
  have hnonneg : ∀ j : Fin (finrank ℝ E), 0 ≤ lam j := fun j ↦ by
    let v := hS.isSymmetric.eigenvectorBasis rfl j
    have hv : ⟪(frameOp ℝ Φ : E →ₗ[ℝ] E) v, v⟫_ℝ = lam j := by
      rw [hS.isSymmetric.apply_eigenvectorBasis rfl j, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, (hS.isSymmetric.eigenvectorBasis rfl).orthonormal.norm_eq_one j,
        one_pow, mul_one]
      exact rfl
    rw [← hv]
    change 0 ≤ RCLike.re ⟪frameOp ℝ Φ v, v⟫_ℝ
    rw [re_inner_frameOp_self]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hant : Antitone lam := hS.isSymmetric.eigenvalues_antitone rfl
  rw [hS.opNorm_eq_sup'_abs_eigenvalues rfl hd]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]; intro j _
    rw [abs_of_nonneg (hnonneg j)]; exact hant (Fin.mk_le_mk.mpr (Nat.zero_le j.val))
  · have hmem := Finset.le_sup' (fun j : Fin (finrank ℝ E) ↦ |lam j|) (Finset.mem_univ ⟨0, hd⟩)
    rwa [abs_of_nonneg (hnonneg ⟨0, hd⟩)] at hmem

/-- The frame-operator map `Φ ↦ frameOp ℝ Φ` is continuous on `ι → E`. -/
theorem continuous_frameOp {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] :
    Continuous (frameOp ℝ : (ι → E) → (E →L[ℝ] E)) := by
  rw [Metric.continuous_iff]
  intro Φ ε hε
  let M : ℝ := ∑ i : ι, (2 * ‖Φ i‖ + 1)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ by positivity
  let δ : ℝ := min 1 (ε / (2 * (M + 1)))
  refine ⟨δ, lt_min zero_lt_one (div_pos hε (by positivity)), fun Ψ hdist ↦ ?_⟩
  have hnorm_diff : ∀ i : ι, ‖Ψ i - Φ i‖ < δ := fun i ↦
    (norm_le_pi_norm (Ψ - Φ) i).trans_lt (by simpa [dist_eq_norm] using hdist)
  have hnorm_Ψ : ∀ i : ι, ‖Ψ i‖ ≤ ‖Φ i‖ + 1 := fun i ↦ by
    have h1 : ‖Ψ i‖ ≤ ‖Ψ i - Φ i‖ + ‖Φ i‖ := by
      simpa only [sub_add_cancel] using norm_add_le (Ψ i - Φ i) (Φ i)
    linarith [hnorm_diff i, min_le_left 1 (ε / (2 * (M + 1)))]
  have hop : ‖frameOp ℝ Ψ - frameOp ℝ Φ‖ ≤ ∑ i : ι, (‖Ψ i‖ + ‖Φ i‖) * ‖Ψ i - Φ i‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ by positivity)
      fun x ↦ ?_
    have hsub : (frameOp ℝ Ψ - frameOp ℝ Φ) x =
        ∑ i : ι, (⟪Ψ i - Φ i, x⟫_ℝ • Ψ i + ⟪Φ i, x⟫_ℝ • (Ψ i - Φ i)) := by
      rw [sub_apply, frameOp_apply, frameOp_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [inner_sub_left, sub_smul, smul_sub]; abel
    rw [hsub, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_add_le _ _).trans ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hcs1 := abs_real_inner_le_norm (Ψ i - Φ i) x
    have hcs2 := abs_real_inner_le_norm (Φ i) x
    nlinarith [norm_nonneg (Ψ i), norm_nonneg (Ψ i - Φ i)]
  have hle_M : ∑ i : ι, (‖Ψ i‖ + ‖Φ i‖) * ‖Ψ i - Φ i‖ ≤ M * δ := by
    calc ∑ i : ι, (‖Ψ i‖ + ‖Φ i‖) * ‖Ψ i - Φ i‖
        ≤ ∑ i : ι, (2 * ‖Φ i‖ + 1) * δ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul (by linarith [hnorm_Ψ i]) (hnorm_diff i).le (norm_nonneg _) (by positivity)
      _ = M * δ := by rw [← Finset.sum_mul]
  rw [dist_eq_norm]
  have hlt : M / (2 * (M + 1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  calc ‖frameOp ℝ Ψ - frameOp ℝ Φ‖ ≤ M * δ := hop.trans hle_M
    _ ≤ M * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_nn
    _ = (M / (2 * (M + 1))) * ε := by ring
    _ < 1 * ε := mul_lt_mul_of_pos_right hlt hε
    _ = ε := one_mul ε

/-- The continuous frame operator is invariant under index reparametrization along an equivalence
`σ : ι' ≃ ι`. -/
theorem frameOp_comp_equiv {𝕜 E ι ι' : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] [Fintype ι'] (σ : ι' ≃ ι) (Φ : ι → E) :
    frameOp 𝕜 (Φ ∘ σ) = frameOp 𝕜 Φ := by
  ext x
  simp only [frameOp_apply, Function.comp_apply]
  exact Equiv.sum_comp σ fun i ↦ ⟪Φ i, x⟫_𝕜 • Φ i

/-- Eigenvalue maximality among Grassmannian frames transfers across index types of equal
cardinality. -/
theorem eigenvalues_frameOp_le_of_isGrassmannian_card_eq {E ι₁ ι₂ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι₁] [Fintype ι₂] (hd : 0 < finrank ℝ E)
    {Φ : ι₁ → E} (hΦ_max : ∀ Θ : ι₁ → E, IsGrassmannian ℝ Θ →
      (isSymmetric_frameOp (𝕜 := ℝ) Θ).eigenvalues rfl ⟨0, hd⟩ ≤
        (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl ⟨0, hd⟩)
    (hcard : Fintype.card ι₂ = Fintype.card ι₁) {Ψ : ι₂ → E} (hΨ : IsGrassmannian ℝ Ψ)
    (j : Fin (finrank ℝ E)) :
    (isSymmetric_frameOp (𝕜 := ℝ) Ψ).eigenvalues rfl j ≤
      (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl ⟨0, hd⟩ := by
  let σ : ι₁ ≃ ι₂ := (Fintype.equivOfCardEq hcard).symm
  have hcomp : IsGrassmannian ℝ (Ψ ∘ σ) := (isGrassmannian_comp_equiv_iff σ Ψ).mpr hΨ
  have heig_eq : (isSymmetric_frameOp (𝕜 := ℝ) (Ψ ∘ σ)).eigenvalues rfl =
      (isSymmetric_frameOp (𝕜 := ℝ) Ψ).eigenvalues rfl := by
    have hcongr : (frameOp ℝ (Ψ ∘ σ) : E →ₗ[ℝ] E) = (frameOp ℝ Ψ : E →ₗ[ℝ] E) :=
      congrArg ContinuousLinearMap.toLinearMap (frameOp_comp_equiv σ Ψ)
    exact LinearMap.IsSymmetric.eigenvalues_congr hcongr _ _ rfl
  have hant : Antitone ((isSymmetric_frameOp (𝕜 := ℝ) Ψ).eigenvalues rfl) :=
    (isSymmetric_frameOp (𝕜 := ℝ) Ψ).eigenvalues_antitone rfl
  have hj0 : (⟨0, hd⟩ : Fin (finrank ℝ E)) ≤ j := Fin.mk_le_mk.mpr (Nat.zero_le j.val)
  have h2 := hΦ_max (Ψ ∘ σ) hcomp
  rw [heig_eq] at h2
  exact (hant hj0).trans h2

/-- **Existence of a largest-eigenvalue-maximizing Grassmannian frame.** Whenever
`1 ≤ finrank ℝ E ≤ m`, there exists a Grassmannian frame `Φ : Fin m → E` maximizing `‖frameOp ℝ Φ‖`
(and hence the largest eigenvalue of `frameOp ℝ Φ`) among all Grassmannian frames `Fin m → E`. -/
theorem exists_max_eigenvalue_isGrassmannian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
    (hd : 1 ≤ finrank ℝ E) (hdm : finrank ℝ E ≤ m) :
    ∃ Φ : Fin m → E, IsGrassmannian ℝ Φ ∧
      (∀ Ψ : Fin m → E, IsGrassmannian ℝ Ψ → ‖frameOp ℝ Ψ‖ ≤ ‖frameOp ℝ Φ‖) ∧
      (∀ Ψ : Fin m → E, IsGrassmannian ℝ Ψ → ∀ j : Fin (finrank ℝ E),
        (isSymmetric_frameOp (𝕜 := ℝ) Ψ).eigenvalues rfl j ≤
          (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl ⟨0, hd⟩) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let U : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  let G : Set (Fin m → E) := {Φ | IsGrassmannian ℝ Φ}
  have hG_eq : G = (Set.univ.pi fun _ : Fin m ↦ Metric.sphere (0 : E) 1) ∩
      {Φ : Fin m → E | coherence ℝ Φ = grassmannianAngle ℝ m (finrank ℝ E)} := by
    ext Φ
    simp only [G, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      Metric.mem_sphere, dist_zero_right, forall_true_left]
    rw [isGrassmannian_iff_isUnitNorm_min hd (by simpa using hdm), isUnitNorm_iff]
    constructor
    · rintro ⟨hu, hmin⟩
      refine ⟨hu, le_antisymm ?_ ?_⟩
      · obtain ⟨Θ, hΘ⟩ := exists_isGrassmannian_euclideanSpace ℝ hd hdm
        have hcohΘ := ((isGrassmannian_iff_coherence_eq_grassmannianAngle
          (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (finrank ℝ E))) (ι := Fin m)
          (by simpa using hd) (by simpa using hdm) Θ).mp hΘ).2
        simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hcohΘ
        have hU_unit : IsUnitNorm (fun i ↦ U.symm (Θ i)) :=
          (isUnitNorm_comp_linearIsometryEquiv_iff U.symm Θ).mpr hΘ.isUnitNormFrame.isUnitNorm
        have hle := hmin (fun i ↦ U.symm (Θ i)) hU_unit
        rwa [coherence_comp_linearIsometryEquiv U.symm, hcohΘ] at hle
      · rw [grassmannianAngle_eq_sInf_isUnitNorm ℝ hd hdm]
        exact csInf_le ⟨0, fun _ ⟨Θ, _, hΘ⟩ ↦ hΘ ▸ coherence_nonneg Θ⟩
          ⟨fun i ↦ U (Φ i), (isUnitNorm_comp_linearIsometryEquiv_iff U Φ).mpr
            (isUnitNorm_iff.mpr hu), coherence_comp_linearIsometryEquiv U Φ⟩
    · rintro ⟨hu, hcoh⟩
      refine ⟨hu, fun Ψ hΨ ↦ ?_⟩
      rw [hcoh, grassmannianAngle_eq_sInf_isUnitNorm ℝ hd hdm,
        ← coherence_comp_linearIsometryEquiv U Ψ]
      exact csInf_le ⟨0, fun _ ⟨Θ, _, hΘ⟩ ↦ hΘ ▸ coherence_nonneg Θ⟩
        ⟨fun i ↦ U (Ψ i), (isUnitNorm_comp_linearIsometryEquiv_iff U Ψ).mpr hΨ, rfl⟩
  have hG_comp : IsCompact G := by
    rw [hG_eq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : E) 1).inter_right
      (isClosed_eq (continuous_coherence (𝕜 := ℝ)) continuous_const)
  have hG_ne : G.Nonempty := by
    obtain ⟨Φ, hΦ⟩ := exists_isGrassmannian (𝕜 := ℝ) (E := E) (ι := Fin m) hd (by simpa using hdm)
    exact ⟨Φ, hΦ⟩
  obtain ⟨Φ, hΦG, hΦ_max⟩ := hG_comp.exists_isMaxOn hG_ne
    (continuous_norm.comp continuous_frameOp).continuousOn
  refine ⟨Φ, hΦG, fun Ψ hΨ ↦ hΦ_max hΨ, fun Ψ hΨ j ↦ ?_⟩
  have hant : Antitone ((isSymmetric_frameOp (𝕜 := ℝ) Ψ).eigenvalues rfl) :=
    (isSymmetric_frameOp (𝕜 := ℝ) Ψ).eigenvalues_antitone rfl
  have hle0 := hant (Fin.mk_le_mk.mpr (Nat.zero_le j.val) :
    (⟨0, hd⟩ : Fin (finrank ℝ E)) ≤ j)
  have hnorm_le : ‖frameOp ℝ Ψ‖ ≤ ‖frameOp ℝ Φ‖ := hΦ_max hΨ
  rw [opNorm_frameOp_eq_max_eigenvalue hd Ψ, opNorm_frameOp_eq_max_eigenvalue hd Φ] at hnorm_le
  exact hle0.trans hnorm_le

private lemma exists_unit_orthogonal_and_inner_sign {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Submodule ℝ E) {e₀ x : E}
    (he_not : e₀ ∉ S) :
    ∃ z : E, ‖z‖ = 1 ∧ (∀ v ∈ S, ⟪z, v⟫_ℝ = 0) ∧ ⟪z, e₀⟫_ℝ ≠ 0 ∧ 0 ≤ ⟪x, e₀⟫_ℝ * ⟪z, e₀⟫_ℝ := by
  have hcomp : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let w₀ : E := e₀ - S.starProjection e₀
  have hw₀_orth : w₀ ∈ Sᗮ := S.sub_starProjection_mem_orthogonal e₀
  have hPe₀_mem : S.starProjection e₀ ∈ S := (S.orthogonalProjectionOnto e₀).2
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ he_not ((sub_eq_zero.mp h0).symm ▸ hPe₀_mem)
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  have hw₀_ip : ⟪w₀, e₀⟫_ℝ = ‖w₀‖ ^ 2 := by
    have hsplit : e₀ = S.starProjection e₀ + w₀ := by dsimp [w₀]; abel
    have horth_proj : ⟪w₀, S.starProjection e₀⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact (S.mem_orthogonal w₀).mp hw₀_orth _ hPe₀_mem
    calc ⟪w₀, e₀⟫_ℝ
        = ⟪w₀, S.starProjection e₀ + w₀⟫_ℝ := by conv_lhs => rw [hsplit]
      _ = ⟪w₀, S.starProjection e₀⟫_ℝ + ⟪w₀, w₀⟫_ℝ := inner_add_right _ _ _
      _ = ‖w₀‖ ^ 2 := by rw [horth_proj, zero_add, real_inner_self_eq_norm_sq]
  let z₀ : E := ‖w₀‖⁻¹ • w₀
  have hz₀_norm : ‖z₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw₀_pos), inv_mul_cancel₀ hw₀_pos.ne']
  have hz₀_orth : z₀ ∈ Sᗮ := Sᗮ.smul_mem _ hw₀_orth
  have hz₀_ip : 0 < ⟪z₀, e₀⟫_ℝ := by
    rw [inner_smul_left, RCLike.conj_to_real, hw₀_ip]
    have heq : ‖w₀‖⁻¹ * ‖w₀‖ ^ 2 = ‖w₀‖ := by field_simp [hw₀_pos.ne']
    rwa [heq]
  by_cases ha : 0 ≤ ⟪x, e₀⟫_ℝ
  · refine ⟨z₀, hz₀_norm, fun v hv ↦ ?_, hz₀_ip.ne', mul_nonneg ha hz₀_ip.le⟩
    rw [real_inner_comm]; exact (S.mem_orthogonal z₀).mp hz₀_orth v hv
  · refine ⟨-z₀, by simpa using hz₀_norm, fun v hv ↦ ?_, ?_, ?_⟩
    · rw [inner_neg_left, real_inner_comm, (S.mem_orthogonal z₀).mp hz₀_orth v hv, neg_zero]
    · rw [inner_neg_left]; linarith
    · rw [inner_neg_left]
      exact mul_nonneg_of_nonpos_of_nonpos (not_le.mp ha).le (by linarith)

private lemma exists_strict_perturbation_of_not_mem_span {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] {X : Finset E}
    (hX_unit : ∀ y ∈ X, ‖y‖ = 1) (hcoh_pos : 0 < setCoherence X) {x e₀ : E} (hx : x ∈ X)
    (he₀_norm : ‖e₀‖ = 1)
    (he_not : e₀ ∉ Submodule.span ℝ (insert x (alphaNeighbors X (setCoherence X) x) : Set E)) :
    ∃ x' : E, ‖x'‖ = 1 ∧ (∀ y ∈ X.erase x, ‖⟪x', y⟫_ℝ‖ < setCoherence X) ∧
      ‖⟪x, e₀⟫_ℝ‖ ^ 2 < ‖⟪x', e₀⟫_ℝ‖ ^ 2 := by
  set α : ℝ := setCoherence X
  set F : Finset E := insert x (alphaNeighbors X α x)
  set S : Submodule ℝ E := Submodule.span ℝ (F : Set E)
  have he_notS : e₀ ∉ S := by simpa only [S, F, α, Finset.coe_insert] using he_not
  obtain ⟨z, hz_norm, hz_orth, hb_ne, hab_nn⟩ := exists_unit_orthogonal_and_inner_sign S he_notS
  set a : ℝ := ⟪x, e₀⟫_ℝ
  set b : ℝ := ⟪z, e₀⟫_ℝ
  have hxz : ⟪x, z⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hz_orth x (Submodule.subset_span (Finset.mem_insert_self x _))
  let A : Finset E := X.filter fun y ↦ y ≠ x ∧ ‖⟪x, y⟫_ℝ‖ < α
  have hδ : ∃ δ : ℝ, 0 ≤ δ ∧ δ < α ∧ ∀ y ∈ A, ‖⟪x, y⟫_ℝ‖ ≤ δ := by
    by_cases hA : A.Nonempty
    · refine ⟨A.sup' hA fun y ↦ ‖⟪x, y⟫_ℝ‖, ?_, ?_,
        fun y hy ↦ Finset.le_sup' (fun w ↦ ‖⟪x, w⟫_ℝ‖) hy⟩
      · obtain ⟨y₀, hy₀⟩ := hA
        exact (norm_nonneg _).trans (Finset.le_sup' (fun y ↦ ‖⟪x, y⟫_ℝ‖) hy₀)
      · exact (Finset.sup'_lt_iff hA).mpr fun y hy ↦ (Finset.mem_filter.mp hy).2.2
    · exact ⟨0, le_rfl, hcoh_pos, fun y hy ↦ False.elim (hA ⟨y, hy⟩)⟩
  obtain ⟨δ, _, hδα, hA_le⟩ := hδ
  let ε : ℝ := if a = 0 then (α - δ) / 2 else min ((α - δ) / 2) (a * b)
  have hε_pos : 0 < ε := by
    dsimp [ε]; split_ifs with ha0
    · linarith
    · exact lt_min (by linarith) (lt_of_le_of_ne hab_nn (Ne.symm (mul_ne_zero ha0 hb_ne)))
  have hε_gap : ε < α - δ := by
    dsimp [ε]; split_ifs
    · linarith
    · exact (min_le_left _ _).trans_lt (by linarith)
  let r : ℝ := ‖x + ε • z‖
  have hr_sq : r ^ 2 = 1 + ε ^ 2 := by
    dsimp [r]
    rw [norm_add_sq_real, inner_smul_right, hxz, mul_zero, mul_zero, add_zero, hX_unit x hx,
      one_pow, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, hz_norm, mul_one]
  have hr_gt_one : 1 < r := by
    have hr_sq_gt : 1 < r ^ 2 := by nlinarith [sq_pos_of_pos hε_pos]
    nlinarith [norm_nonneg (x + ε • z)]
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  let x' : E := r⁻¹ • (x + ε • z)
  have hx'_norm : ‖x'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
  refine ⟨x', hx'_norm, fun y hy ↦ ?_, ?_⟩
  · obtain ⟨hyx, hyX⟩ := Finset.mem_erase.mp hy
    have hxy_le : ‖⟪x, y⟫_ℝ‖ ≤ α := norm_inner_le_setCoherence hx hyX hyx.symm
    have hx'_ip : ⟪x', y⟫_ℝ = r⁻¹ * (⟪x, y⟫_ℝ + ε * ⟪z, y⟫_ℝ) := by
      dsimp [x']
      rw [inner_smul_left, RCLike.conj_to_real, inner_add_left, inner_smul_left,
        RCLike.conj_to_real]
    have hr_inv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt_one
    rcases eq_or_lt_of_le hxy_le with hxy_eq | hxy_lt
    · have hyF : y ∈ F := Finset.mem_insert_of_mem (mem_alphaNeighbors_iff.mpr ⟨hyX, hxy_eq⟩)
      rw [hx'_ip, hz_orth y (Submodule.subset_span hyF), mul_zero, add_zero, norm_mul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), hxy_eq]
      exact mul_lt_of_lt_one_left hcoh_pos hr_inv_lt
    · have hy_le_δ : ‖⟪x, y⟫_ℝ‖ ≤ δ := hA_le y (Finset.mem_filter.mpr ⟨hyX, hyx, hxy_lt⟩)
      have hzy_le : ‖⟪z, y⟫_ℝ‖ ≤ 1 := by
        simpa [hz_norm, hX_unit y hyX, mul_one] using norm_inner_le_norm (𝕜 := ℝ) z y
      have hnum_le : ‖⟪x, y⟫_ℝ + ε * ⟪z, y⟫_ℝ‖ ≤ α := by
        have htri : ‖⟪x, y⟫_ℝ + ε * ⟪z, y⟫_ℝ‖ ≤ ‖⟪x, y⟫_ℝ‖ + ε * ‖⟪z, y⟫_ℝ‖ := by
          simpa only [norm_mul, Real.norm_eq_abs ε, abs_of_pos hε_pos] using
            norm_add_le ⟪x, y⟫_ℝ (ε * ⟪z, y⟫_ℝ)
        linarith [mul_le_mul_of_nonneg_left hzy_le hε_pos.le]
      rw [hx'_ip, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      exact (mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hr_pos.le)).trans_lt
        (mul_lt_of_lt_one_left hcoh_pos hr_inv_lt)
  · have hx'_e : ⟪x', e₀⟫_ℝ = r⁻¹ * (a + ε * b) := by
      dsimp [x', a, b]; rw [inner_smul_left, RCLike.conj_to_real, inner_add_left,
        inner_smul_left, RCLike.conj_to_real]
    rw [hx'_e, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, inv_pow, hr_sq,
      lt_inv_mul_iff₀ (by positivity : 0 < 1 + ε ^ 2)]
    have ha_sq : a ^ 2 ≤ 1 := by
      have hcs : |a| ≤ 1 := by
        simpa [hX_unit x hx, he₀_norm, mul_one] using abs_real_inner_le_norm x e₀
      nlinarith [abs_nonneg a, sq_abs a]
    have hdiff_pos : 0 < 2 * (a * b) + ε * (b ^ 2 - a ^ 2) := by
      by_cases ha0 : a = 0
      · rw [ha0, zero_mul, mul_zero, zero_add]; nlinarith [sq_pos_of_ne_zero hb_ne]
      · have hε_ab : ε ≤ a * b := by
          dsimp [ε]; rw [ite_eq_right (fun h ↦ ha0 h)]; exact min_le_right _ _
        have hab_pos : 0 < a * b := lt_of_le_of_ne hab_nn (Ne.symm (mul_ne_zero ha0 hb_ne))
        nlinarith [sq_nonneg b]
    nlinarith

private lemma max_eigenvalue_le_of_orthonormalBasis_antitone {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (hd : 0 < finrank ℝ E) (Φ : ι → E) (e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (lam : Fin (finrank ℝ E) → ℝ) (hAnt : Antitone lam)
    (heig : ∀ j : Fin (finrank ℝ E), frameOp ℝ Φ (e j) = lam j • e j) :
    (isSymmetric_frameOp (𝕜 := ℝ) Φ).eigenvalues rfl ⟨0, hd⟩ ≤ lam ⟨0, hd⟩ := by
  let hsymX := isSymmetric_frameOp (𝕜 := ℝ) Φ
  let v : E := hsymX.eigenvectorBasis rfl ⟨0, hd⟩
  have hv_norm : ‖v‖ = 1 := (hsymX.eigenvectorBasis rfl).orthonormal.norm_eq_one ⟨0, hd⟩
  have hTv : frameOp ℝ Φ v = ∑ j, (lam j * ⟪e j, v⟫_ℝ) • e j := by
    conv_lhs => rw [← e.sum_repr' v]
    simp_rw [map_sum, map_smul, heig, smul_smul, mul_comm]
  have hv_eig : hsymX.eigenvalues rfl ⟨0, hd⟩ = ⟪frameOp ℝ Φ v, v⟫_ℝ := by
    change _ = ⟪(frameOp ℝ Φ : E →ₗ[ℝ] E) v, v⟫_ℝ
    rw [hsymX.apply_eigenvectorBasis rfl ⟨0, hd⟩, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    rfl
  rw [hv_eig, hTv, sum_inner]
  calc ∑ j, ⟪(lam j * ⟪e j, v⟫_ℝ) • e j, v⟫_ℝ
      = ∑ j, lam j * ‖⟪e j, v⟫_ℝ‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
        rw [inner_smul_left, RCLike.conj_to_real, Real.norm_eq_abs, sq_abs, mul_assoc, sq]
    _ ≤ ∑ j, lam ⟨0, hd⟩ * ‖⟪e j, v⟫_ℝ‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hAnt (Fin.mk_le_mk.mpr (Nat.zero_le j.val))) (sq_nonneg _)
    _ = lam ⟨0, hd⟩ := by
        rw [← Finset.mul_sum, e.sum_sq_norm_inner_right v, hv_norm, one_pow, mul_one]

/-- **Maximum largest-eigenvalue spanning theorem.** If a Grassmannian finite set `X` has
largest frame-operator eigenvalue maximal among all Grassmannian frames on `X → E` and `e ⟨0, hd⟩`
is an eigenvector for the largest eigenvalue `lam ⟨0, hd⟩`, then for every `x ∈ X`, `e ⟨0, hd⟩`
lies in `Submodule.span ℝ (insert x (alphaNeighbors X (setCoherence X) x) : Set E)`. -/
theorem eigenvector_mem_span_insert_alphaNeighbors {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Finset E}
    (hX : IsGrassmannian ℝ (Subtype.val : X → E)) (hd : 0 < finrank ℝ E)
    (e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (lam : Fin (finrank ℝ E) → ℝ)
    (hAnt : Antitone lam)
    (heig : ∀ j : Fin (finrank ℝ E),
      frameOp ℝ (Subtype.val : X → E) (e j) = lam j • e j)
    (hmax : ∀ Ψ : X → E, IsGrassmannian ℝ Ψ → ∀ j : Fin (finrank ℝ E),
      (isSymmetric_frameOp (𝕜 := ℝ) Ψ).eigenvalues rfl j ≤
        (isSymmetric_frameOp (𝕜 := ℝ) (Subtype.val : X → E)).eigenvalues rfl ⟨0, hd⟩) :
    ∀ x ∈ X,
      e ⟨0, hd⟩ ∈ Submodule.span ℝ (insert x (alphaNeighbors X (setCoherence X) x) : Set E) := by
  classical
  have hX_max_le : (isSymmetric_frameOp (𝕜 := ℝ) (Subtype.val : X → E)).eigenvalues rfl ⟨0, hd⟩ ≤
      lam ⟨0, hd⟩ :=
    max_eigenvalue_le_of_orthonormalBasis_antitone hd (Subtype.val : X → E) e lam hAnt heig
  set e₀ : E := e ⟨0, hd⟩
  have he₀_norm : ‖e₀‖ = 1 := e.orthonormal.norm_eq_one ⟨0, hd⟩
  have hX_unit : ∀ y ∈ X, ‖y‖ = 1 := fun y hy ↦ hX.isUnitNormFrame.isUnitNorm.norm_eq ⟨y, hy⟩
  intro x hx
  by_cases hd2 : 2 ≤ finrank ℝ E
  · rcases eq_or_lt_of_le (setCoherence_nonneg X) with hcoh0 | hcoh_pos
    · have hspan_top : Submodule.span ℝ (X : Set E) = ⊤ := by
        have htop := isFrame_iff_span_range_eq_top.mp hX.isUnitNormFrame.isFrame
        simpa only [Subtype.range_coe_subtype, Finset.setOfPred_mem] using htop
      have hsub : (X : Set E) ⊆ insert x (alphaNeighbors X (setCoherence X) x : Set E) := by
        intro y hy
        by_cases hyx : y = x
        · rw [hyx]; exact Set.mem_insert x _
        · refine Set.mem_insert_of_mem x (Finset.mem_coe.mpr (mem_alphaNeighbors_iff.mpr ⟨hy, ?_⟩))
          have hle := norm_inner_le_setCoherence hx hy (Ne.symm hyx)
          have h0 : setCoherence X = 0 := hcoh0.symm
          rw [h0] at hle ⊢
          exact le_antisymm hle (norm_nonneg _)
      rw [top_unique (hspan_top.symm.trans_le (Submodule.span_mono hsub))]
      trivial
    · by_contra he_not
      obtain ⟨x', hx'_norm, hx'_lt, hx'_gt⟩ :=
        exists_strict_perturbation_of_not_mem_span hX_unit hcoh_pos hx he₀_norm he_not
      let Y : Finset E := insert x' (X.erase x)
      have hcoh_le : setCoherence X ≤ 1 := setCoherence_le_one hX_unit
      have hx'_not_er : x' ∉ X.erase x :=
        not_mem_erase_of_forall_norm_inner_lt hcoh_le hx'_norm hx'_lt
      have hY_card : Y.card = X.card :=
        insert_erase_card_eq_of_forall_norm_inner_lt hcoh_le hx hx'_norm hx'_lt
      have hY_unit : ∀ y ∈ Y, ‖y‖ = 1 := fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy_er
        · exact hx'_norm
        · exact hX_unit y (Finset.erase_subset x X hy_er)
      have hY_coh_le : setCoherence Y ≤ setCoherence X := by
        refine (setCoherence_le_iff (setCoherence_nonneg X)).mpr fun u hu v hv huv ↦ ?_
        rcases Finset.mem_insert.mp hu with rfl | hu_er
        · exact (hx'_lt v ((Finset.mem_insert.mp hv).resolve_left huv.symm)).le
        · rcases Finset.mem_insert.mp hv with rfl | hv_er
          · rw [norm_inner_symm]; exact (hx'_lt u hu_er).le
          · exact norm_inner_le_setCoherence (Finset.erase_subset x X hu_er)
              (Finset.erase_subset x X hv_er) huv
      obtain ⟨hY_grass, _⟩ :=
        isGrassmannian_subtype_of_card_eq_of_setCoherence_le hX hY_unit hY_card hY_coh_le
      let σ : X ≃ Y :=
        Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hY_card.symm)
      let Ψ : X → E := Subtype.val ∘ σ
      have hΨ_grass : IsGrassmannian ℝ Ψ :=
        (isGrassmannian_comp_equiv_iff σ (Subtype.val : Y → E)).mpr hY_grass
      have hX_eval : ∑ y ∈ X, ‖⟪y, e₀⟫_ℝ‖ ^ 2 = lam ⟨0, hd⟩ := by
        have h1 : ∑ y ∈ X, ‖⟪y, e₀⟫_ℝ‖ ^ 2 = ⟪frameOp ℝ (Subtype.val : X → E) e₀, e₀⟫_ℝ := by
          change ∑ y ∈ X, ‖⟪y, e₀⟫_ℝ‖ ^ 2 = RCLike.re ⟪frameOp ℝ (Subtype.val : X → E) e₀, e₀⟫_ℝ
          rw [re_inner_frameOp_self]
          exact (Finset.sum_coe_sort X (fun y ↦ ‖⟪y, e₀⟫_ℝ‖ ^ 2)).symm
        rw [h1, show e₀ = e ⟨0, hd⟩ from rfl, heig ⟨0, hd⟩, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one ⟨0, hd⟩, one_pow, mul_one]
      have hY_eval : lam ⟨0, hd⟩ < ∑ y ∈ Y, ‖⟪y, e₀⟫_ℝ‖ ^ 2 := by
        rw [← hX_eval, ← Finset.add_sum_erase X (fun y ↦ ‖⟪y, e₀⟫_ℝ‖ ^ 2) hx,
          Finset.sum_insert hx'_not_er]
        simpa only [Real.norm_eq_abs] using
          add_lt_add_left hx'_gt (∑ y ∈ X.erase x, ‖⟪y, e₀⟫_ℝ‖ ^ 2)
      have hΨ_eval : ∑ y ∈ Y, ‖⟪y, e₀⟫_ℝ‖ ^ 2 = ⟪frameOp ℝ Ψ e₀, e₀⟫_ℝ := by
        change ∑ y ∈ Y, ‖⟪y, e₀⟫_ℝ‖ ^ 2 = RCLike.re ⟪frameOp ℝ Ψ e₀, e₀⟫_ℝ
        rw [re_inner_frameOp_self]
        calc ∑ y ∈ Y, ‖⟪y, e₀⟫_ℝ‖ ^ 2
            = ∑ y : Y, ‖⟪y.1, e₀⟫_ℝ‖ ^ 2 := (Finset.sum_coe_sort Y _).symm
          _ = ∑ i : X, ‖⟪(σ i).1, e₀⟫_ℝ‖ ^ 2 :=
              (Equiv.sum_comp σ (fun y : Y ↦ ‖⟪y.1, e₀⟫_ℝ‖ ^ 2)).symm
      have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (frameOp ℝ Ψ e₀) e₀)
      have h2 := mul_le_mul_of_nonneg_right ((frameOp ℝ Ψ).le_opNorm e₀) (norm_nonneg e₀)
      rw [he₀_norm, mul_one] at h1
      rw [he₀_norm, mul_one, mul_one, opNorm_frameOp_eq_max_eigenvalue hd Ψ] at h2
      linarith [hmax Ψ hΨ_grass ⟨0, hd⟩]
  · have hd1 : finrank ℝ E = 1 := by omega
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hX_unit x hx]; exact one_ne_zero)
    have hspan1 : Submodule.span ℝ {x} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hx_ne, hd1])
    have hsub : ({x} : Set E) ⊆ insert x (alphaNeighbors X (setCoherence X) x : Set E) :=
      Set.singleton_subset_iff.mpr (Set.mem_insert x _)
    rw [top_unique (hspan1.symm.trans_le (Submodule.span_mono hsub))]
    trivial

/-- Variant of `eigenvector_mem_span_insert_alphaNeighbors` stating the maximality hypothesis
directly against `lam ⟨0, hd⟩` (as in the source statement). -/
theorem eigenvector_mem_span_insert_alphaNeighbors_of_max_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Finset E}
    (hX : IsGrassmannian ℝ (Subtype.val : X → E)) (hd : 0 < finrank ℝ E)
    (e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (lam : Fin (finrank ℝ E) → ℝ)
    (hAnt : Antitone lam)
    (heig : ∀ j : Fin (finrank ℝ E),
      frameOp ℝ (Subtype.val : X → E) (e j) = lam j • e j)
    (hmax : ∀ Ψ : X → E, IsGrassmannian ℝ Ψ → ∀ j : Fin (finrank ℝ E),
      (isSymmetric_frameOp (𝕜 := ℝ) Ψ).eigenvalues rfl j ≤ lam ⟨0, hd⟩) :
    ∀ x ∈ X,
      e ⟨0, hd⟩ ∈ Submodule.span ℝ (insert x (alphaNeighbors X (setCoherence X) x) : Set E) := by
  have hle_eig : lam ⟨0, hd⟩ ≤
      (isSymmetric_frameOp (𝕜 := ℝ) (Subtype.val : X → E)).eigenvalues rfl ⟨0, hd⟩ := by
    have he0_norm : ‖e ⟨0, hd⟩‖ = 1 := e.orthonormal.norm_eq_one ⟨0, hd⟩
    have h1 : lam ⟨0, hd⟩ = ⟪frameOp ℝ (Subtype.val : X → E) (e ⟨0, hd⟩), e ⟨0, hd⟩⟫_ℝ := by
      rw [heig ⟨0, hd⟩, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        he0_norm, one_pow, mul_one]
    have h2 : ⟪frameOp ℝ (Subtype.val : X → E) (e ⟨0, hd⟩), e ⟨0, hd⟩⟫_ℝ ≤
        ‖frameOp ℝ (Subtype.val : X → E)‖ := by
      have hcs := (le_abs_self _).trans (abs_real_inner_le_norm
        (frameOp ℝ (Subtype.val : X → E) (e ⟨0, hd⟩)) (e ⟨0, hd⟩))
      have hop := (frameOp ℝ (Subtype.val : X → E)).le_opNorm (e ⟨0, hd⟩)
      rw [he0_norm, mul_one] at hcs hop
      exact hcs.trans hop
    rw [opNorm_frameOp_eq_max_eigenvalue hd] at h2
    exact h1 ▸ h2
  exact eigenvector_mem_span_insert_alphaNeighbors hX hd e lam hAnt heig
    fun Ψ hΨ j ↦ (hmax Ψ hΨ j).trans hle_eig

end MaxEigenvalueSpanning

end Papers.arxiv_2202_07062
